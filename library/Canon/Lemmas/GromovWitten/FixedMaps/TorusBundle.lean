/-
Sums of curve bundles over a product of moduli spaces of stable curves, with an action of a torus.
-/
import Canon.Lemmas.GromovWitten.CurveBundle.VectorLimit
import Canon.Lemmas.GromovWitten.FixedMaps.VertexEuler

/-!
# Torus bundles over products of moduli spaces

The stable maps that a torus fixes and that have one shape form a product of moduli spaces of stable
curves.  The torus acts on the bundles over this space that make up its virtual normal bundle.  Such
a bundle is a finite sum of curve bundles, each pulled back from one factor of the product, and the
torus acts on each summand with a weight.

## Main definitions

* `GromovWitten.FixedMaps.TorusBundle`: the bundles, with their fibres `TorusBundle.fibre`.
* `GromovWitten.FixedMaps.TorusBundle.torusAction`: the action of the torus.
* `GromovWitten.FixedMaps.TorusBundle.TendsToVector`: converging vectors.
* `GromovWitten.FixedMaps.TorusBundle.restrict`, `TorusBundle.moving`: sums of some summands.
* `GromovWitten.FixedMaps.TorusBundle.single`, `TorusBundle.line`: one curve bundle and a trivial
  line with a weight.
* `GromovWitten.FixedMaps.TorusBundle.sum`, `TorusBundle.pi`: direct sums.
* `GromovWitten.FixedMaps.TorusBundle.eulerClass`: the equivariant Euler class.
-/

open Finset FurtherNotions StableMappingClass.Moduli

noncomputable section

namespace GromovWitten.FixedMaps

open StableNodalCurve (Moduli)

/-- A **torus bundle** over a product of moduli spaces of stable curves: a finite sum of curve
bundles, each pulled back from one factor, with the weight of a torus on each summand. -/
structure TorusBundle {V : Type} (g n : V → ℕ) where
  /-- The summands. -/
  index : Type
  [fintype : Fintype index]
  /-- The factor from which a summand is pulled back. -/
  vertex : index → V
  /-- The coordinates of the fibres of a summand. -/
  coord : index → Type
  [fintypeCoord : ∀ i, Fintype (coord i)]
  /-- The curve bundle that is pulled back. -/
  bundle : ∀ i, CurveBundle (g (vertex i)) (n (vertex i)) fun _ : coord i => 1
  /-- The weight of the torus on a summand. -/
  weight : index → ℂ

namespace TorusBundle

variable {V : Type} {g n : V → ℕ} (B : TorusBundle g n)

instance : Fintype B.index :=
  B.fintype

instance (i : B.index) : Fintype (B.coord i) :=
  B.fintypeCoord i

variable {C C' : ∀ v, StableNodalCurve (g v) (n v)}

variable (C) in
/-- The fibre over a family of curves. -/
abbrev fibre : Type :=
  ∀ i, (B.bundle i).fibre (C (B.vertex i))

variable (C) in
/-- The torus on a fibre. -/
def torusAction : Module.End ℂ (B.fibre C) :=
  LinearMap.pi fun i => B.weight i • LinearMap.proj i

/-- The linear isomorphism of the fibres that isomorphisms of the curves give. -/
def map (e : ∀ v, RiemannSurface.Biholomorph (C v).carrier (C' v).carrier)
    (he : ∀ v, IsNodalIso (C v) (C' v) (e v)) : B.fibre C ≃ₗ[ℂ] B.fibre C' :=
  .piCongrRight fun i => (B.bundle i).map (e (B.vertex i)) (he (B.vertex i))

/-- The sum of some of the summands. -/
def restrict (p : B.index → Prop) : TorusBundle g n :=
  have := Fintype.ofFinite {i // p i}
  { index := {i // p i}
    vertex := fun i => B.vertex i
    coord := fun i => B.coord i
    bundle := fun i => B.bundle i
    weight := fun i => B.weight i }

/-- The part that the torus moves: the summands with a weight that is not `0`. -/
abbrev moving : TorusBundle g n :=
  B.restrict fun i => B.weight i ≠ 0

section restrict

variable (C) (p : B.index → Prop)

open Classical in
/-- The vectors of the sum of some of the summands, as vectors of the whole bundle. -/
def extend : (B.restrict p).fibre C →ₗ[ℂ] B.fibre C :=
  LinearMap.pi fun i => if h : p i then
    LinearMap.proj (φ := fun i : {i // p i} => (B.bundle i).fibre (C (B.vertex i))) ⟨i, h⟩ else 0

/-- The part of a vector in some of the summands. -/
def project : B.fibre C →ₗ[ℂ] (B.restrict p).fibre C :=
  LinearMap.pi fun i : {i // p i} => LinearMap.proj i.1

variable {C p} {B}

theorem extend_of_pos {i : B.index} (h : p i) (x : (B.restrict p).fibre C) :
    B.extend C p x i = x ⟨i, h⟩ :=
  LinearMap.congr_fun (dif_pos h) x

theorem extend_of_neg {i : B.index} (h : ¬ p i) (x : (B.restrict p).fibre C) :
    B.extend C p x i = 0 :=
  LinearMap.congr_fun (dif_neg h) x

theorem project_extend (x : (B.restrict p).fibre C) : B.project C p (B.extend C p x) = x :=
  funext fun i => extend_of_pos i.2 x

theorem extend_project {x : B.fibre C} (hx : ∀ i, ¬ p i → x i = 0) :
    B.extend C p (B.project C p x) = x := by
  refine funext fun i => ?_
  by_cases hi : p i
  · exact extend_of_pos hi _
  · exact (extend_of_neg hi _).trans (hx i hi).symm

theorem extend_map (e : ∀ v, RiemannSurface.Biholomorph (C v).carrier (C' v).carrier)
    (he : ∀ v, IsNodalIso (C v) (C' v) (e v)) (x : (B.restrict p).fibre C) :
    B.extend C' p ((B.restrict p).map e he x) = B.map e he (B.extend C p x) := by
  refine funext fun i => ?_
  change _ = (B.bundle i).map _ _ (B.extend C p x i)
  by_cases hi : p i
  · rw [extend_of_pos hi, extend_of_pos hi]
    rfl
  · rw [extend_of_neg hi, extend_of_neg hi, map_zero]

end restrict

/-- Vectors `x k` over curves that tend to the curves `C v` by the maps `h v` **tend to the vector**
`x₀`: all their summands do so. -/
def TendsToVector {D : ℕ → ∀ v, StableNodalCurve (g v) (n v)}
    (h : ∀ v k, (C v).carrier → (D k v).carrier) (x : ∀ k, B.fibre (D k)) (x₀ : B.fibre C) : Prop :=
  ∀ i, (B.bundle i).TendsToVector (h (B.vertex i)) (fun k => x k i) (x₀ i)

variable {B} in
/-- Vectors of the sum of some of the summands converge when they do so in the whole bundle. -/
theorem tendsToVector_extend_iff {D : ℕ → ∀ v, StableNodalCurve (g v) (n v)}
    {h : ∀ v k, (C v).carrier → (D k v).carrier} {p : B.index → Prop}
    {x : ∀ k, (B.restrict p).fibre (D k)} {x₀ : (B.restrict p).fibre C} :
    B.TendsToVector h (fun k => B.extend (D k) p (x k)) (B.extend C p x₀) ↔
      (B.restrict p).TendsToVector h x x₀ := by
  refine ⟨fun H i => ?_, fun H i => ?_⟩
  · have := H i.1
    simp only [extend_of_pos i.2] at this
    exact this
  · by_cases hi : p i
    · simp only [extend_of_pos hi]
      exact H ⟨i, hi⟩
    · simp only [extend_of_neg hi]
      intro E F hN a ha q h' H φ hφ e he γ hγ hl
      simp only [map_zero]
      exact tendsto_const_nhds

/-- A curve bundle of one factor, with a weight. -/
def single (v : V) {ι : Type} [Fintype ι] (E : CurveBundle (g v) (n v) fun _ : ι => 1) (a : ℂ) :
    TorusBundle g n where
  index := Unit
  vertex _ := v
  coord _ := ι
  bundle _ := E
  weight _ := a

/-- A trivial line with a weight. -/
abbrev line (v : V) (a : ℂ) : TorusBundle g n :=
  single v (.trivial (g v) (n v) fun _ : Unit => 1) a

/-- The direct sum of a finite family of torus bundles. -/
def pi {κ : Type} [Fintype κ] (B : κ → TorusBundle g n) : TorusBundle g n where
  index := Σ k, (B k).index
  vertex i := (B i.1).vertex i.2
  coord i := (B i.1).coord i.2
  bundle i := (B i.1).bundle i.2
  weight i := (B i.1).weight i.2

/-- The direct sum of two torus bundles. -/
def sum (B B' : TorusBundle g n) : TorusBundle g n :=
  pi fun b : Bool => bif b then B' else B

/-- The **equivariant Euler class** of a torus bundle: the product of those of its summands. -/
def eulerClass (hg : ∀ v, 2 < 2 * g v + n v) : evenRing (∀ v, Moduli (g v) (n v)) :=
  ∏ i, evenPullback ⟨fun x => x (B.vertex i), continuous_apply _⟩
    ((B.bundle i).eulerAt (hg (B.vertex i)) (B.weight i))

variable (hg : ∀ v, 2 < 2 * g v + n v)

theorem eulerClass_single (v : V) {ι : Type} [Fintype ι]
    (E : CurveBundle (g v) (n v) fun _ : ι => 1) (a : ℂ) : (single v E a).eulerClass hg =
      evenPullback ⟨fun x => x v, continuous_apply _⟩ (E.eulerAt (hg v) a) :=
  Fintype.prod_unique (ι := Unit) _

theorem eulerClass_line (v : V) (a : ℂ) :
    (line v a : TorusBundle g n).eulerClass hg = algebraMap ℂ _ a := by
  rw [eulerClass_single, CurveBundle.eulerAt_trivial, Fintype.card_unit, pow_one, AlgHom.commutes]

theorem eulerClass_pi {κ : Type} [Fintype κ] (B : κ → TorusBundle g n) :
    (pi B).eulerClass hg = ∏ k, (B k).eulerClass hg :=
  Fintype.prod_sigma _

theorem eulerClass_sum (B B' : TorusBundle g n) :
    (B.sum B').eulerClass hg = B.eulerClass hg * B'.eulerClass hg := by
  rw [sum, eulerClass_pi, Fintype.prod_bool, mul_comm]
  rfl

open Classical in
/-- The Euler class of a sum of some of the summands. -/
theorem eulerClass_restrict (p : B.index → Prop) : (B.restrict p).eulerClass hg =
    ∏ i, if p i then evenPullback ⟨fun x => x (B.vertex i), continuous_apply _⟩
      ((B.bundle i).eulerAt (hg (B.vertex i)) (B.weight i)) else 1 := by
  rw [← prod_filter, prod_subtype {i | p i} (p := p) (by simp)]
  rfl

theorem eulerClass_moving_pi {κ : Type} [Fintype κ] (B : κ → TorusBundle g n) :
    (pi B).moving.eulerClass hg = ∏ k, (B k).moving.eulerClass hg := by
  simp only [eulerClass_restrict]
  exact Fintype.prod_sigma _

theorem eulerClass_moving_sum (B B' : TorusBundle g n) :
    (B.sum B').moving.eulerClass hg = B.moving.eulerClass hg * B'.moving.eulerClass hg := by
  rw [sum, eulerClass_moving_pi, Fintype.prod_bool, mul_comm]
  rfl

open Classical in
theorem eulerClass_moving_line (v : V) (a : ℂ) : (line v a : TorusBundle g n).moving.eulerClass hg =
    algebraMap ℂ _ (if a = 0 then 1 else a) := by
  rw [eulerClass_restrict]
  refine (Fintype.prod_unique (ι := Unit) _).trans ?_
  by_cases ha : a = 0
  · exact (if_neg (not_not.2 ha)).trans (by rw [if_pos ha, map_one])
  · exact (if_pos ha).trans (by rw [if_neg ha, ← eulerClass_line hg v a, eulerClass_single]; rfl)

end TorusBundle

end GromovWitten.FixedMaps
