import Canon.AlgebraicTopology.Spectrum.EInfinityRing.OperadOverL
import Canon.AlgebraicTopology.Spectrum.LSpectrum.LSpace
import Canon.Lemmas.FoundationalLemmas.SAlgebra.CofreeSpectrum
import Canon.Lemmas.FoundationalLemmas.SphereLSpectrum.HomExt

/-!
# The cofree spectrum on a monoid with zero as an `𝕃`-spectrum

On the spectrum `V ↦ (V^⊥ → M)` of a monoid with zero `M` (`SAlgebra/CofreeSpectrum`) a linear
isometry `k` acts by extending a function by zero off the image of `k`, so this is an `𝕃`-spectrum
for every linear isometries monad `𝕃`. It has a product
`μ_g(f, f') (g (a, a')) = f a * f' a'`, zero off the image of `g`.

## Main results

* `FoundationalLemmas.CofreeMonoid.algebra`: the `𝕃`-spectrum.
* `FoundationalLemmas.CofreeMonoid.mul`: the product.
* `FoundationalLemmas.CofreeMonoid.mulFamily`: the products `c(g) * μ_g` for a function `c` on
  `ℒ(2)`, as one map `ℒ(2) ⋉ (E ∧ E) → E`.
-/

universe u w

open CategoryTheory OnePoint Topology CoordinateFree FoundationalLemmas.SphereLSpectrum

noncomputable section

namespace FoundationalLemmas.CofreeMonoid

open CoordinateFree.IndexingSet (mapIsometry imageLevel piLevel)
open WithLp (toLp)

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]

variable (U) in
/-- The linear isometries from `n` copies of `U` into `U`. -/
abbrev Isometries (n : ℕ) : Type u := LinearIsometrySpace (PiLp 2 fun _ : Fin n => U) U

variable {M : Type w} [MonoidWithZero M]

/-! ### The action -/

/-- An isometry carries `V^⊥` onto the part of `(kV)^⊥` in its image. -/
theorem mem_orthogonal_map_iff (k : U →ₗᵢ[ℝ] U) (V : allLevels U) (z : U) :
    k z ∈ (mapIsometry k V).1ᗮ ↔ z ∈ V.1ᗮ := by
  constructor
  · intro hz v hv
    exact (k.inner_map_map v z).symm.trans (hz _ (Submodule.mem_map_of_mem hv))
  · rintro hz _ ⟨v, hv, rfl⟩
    exact (k.inner_map_map v z).trans (hz v hv)

/-- Extension by zero off the image of an isometry. -/
def push (k : U →ₗᵢ[ℝ] U) {V : allLevels U} (f : Level M V) : Level M (mapIsometry k V) where
  val := Function.extend k f.val 0
  eq_zero x hx := by
    by_cases h : ∃ z, k z = x
    · obtain ⟨z, rfl⟩ := h
      rw [k.injective.extend_apply]
      exact f.eq_zero z fun hz => hx ((mem_orthogonal_map_iff k V z).2 hz)
    · exact extend_eq_zero _ h

/-- The twisted map `L(1) ⋉ E → E` of the action. -/
def twisted : TwistedHom (ContinuousMap.id (LinearIsometrySpace U U))
    (spectrum (U := U) M).obj (spectrum (U := U) M).obj where
  hom k :=
    { map := fun V => ⟨fun f => push k.toLinearIsometry f, continuous_top⟩
      map_base := fun V => Level.ext (funext fun x => by
        change Function.extend k.toLinearIsometry (0 : U → M) 0 x = 0
        by_cases h : ∃ z, k.toLinearIsometry z = x
        · obtain ⟨z, rfl⟩ := h
          rw [k.toLinearIsometry.injective.extend_apply]
          rfl
        · exact extend_eq_zero _ h)
      map_structureMap := fun V W h p => by
        obtain ⟨f, a⟩ := p
        change Level M V at f
        let k' := k.toLinearIsometry
        induction a using OnePoint.rec with
        | infty =>
          refine Level.ext (funext fun x => ?_)
          change Function.extend k' (0 : U → M) 0 x = 0
          by_cases hx : ∃ z, k' z = x
          · obtain ⟨z, rfl⟩ := hx
            rw [k'.injective.extend_apply]
            rfl
          · exact extend_eq_zero _ hx
        | coe a =>
          refine Level.ext (funext fun x => ?_)
          change Function.extend k' (f.shift W a.1).val 0 x =
            ((push k' f).shift (mapIsometry k' W) (k' a.1)).val x
          by_cases hx : ∃ z, k' z = x
          · obtain ⟨z, rfl⟩ := hx
            rw [k'.injective.extend_apply]
            by_cases hz : z ∈ W.1ᗮ
            · rw [Level.shift_val_of_mem _ hz,
                Level.shift_val_of_mem _ ((mem_orthogonal_map_iff k' W z).2 hz), ← map_add]
              exact (k'.injective.extend_apply _ _ _).symm
            · rw [Level.shift_val_of_notMem _ hz,
                Level.shift_val_of_notMem _ fun h' => hz ((mem_orthogonal_map_iff k' W z).1 h')]
          · rw [extend_eq_zero _ hx]
            by_cases hxW : x ∈ (mapIsometry k' W).1ᗮ
            · rw [Level.shift_val_of_mem _ hxW]
              change _ = Function.extend k' f.val 0 _
              refine (extend_eq_zero _ ?_).symm
              rintro ⟨y, hy⟩
              exact hx ⟨y - a.1, by rw [map_sub, hy, add_sub_cancel_left]⟩
            · exact (Level.shift_val_of_notMem _ hxW).symm }
  continuous_thom _ _ _ _ _ := continuous_top

variable (𝕃 : LinearIsometriesMonad.{u, max u w} U)

/-- The structure map `𝕃E → E`. -/
def action : 𝕃.toMonad.obj (spectrum M) ⟶ spectrum M := twistedHomStructure 𝕃 twisted

/-- The structure map on the generators `ι_k f`. -/
theorem action_ι (k : LinearIsometrySpace U U) (V : allLevels U) (f : Level M V) :
    (action 𝕃).hom.map (mapIsometry k.toLinearIsometry V) (((𝕃.ι (spectrum M)).hom k).map V f) =
      push k.toLinearIsometry f :=
  twistedHomStructure_ι 𝕃 twisted k V f

omit [NormedAddCommGroup U] [InnerProductSpace ℝ U] in
/-- Extending along two injections in turn is extending along their composite. -/
theorem extend_extend {α β γ : Type*} {g : β → γ} (hg : g.Injective) {h : α → β}
    (hh : h.Injective) (f : α → M) :
    Function.extend g (Function.extend h f 0) 0 = Function.extend (g ∘ h) f 0 := by
  funext x
  by_cases hx : ∃ b, g b = x
  · obtain ⟨b, rfl⟩ := hx
    rw [hg.extend_apply]
    by_cases hb : ∃ a, h a = b
    · obtain ⟨a, rfl⟩ := hb
      rw [hh.extend_apply]
      exact ((hg.comp hh).extend_apply f 0 a).symm
    · exact (extend_eq_zero f hb).trans
        (extend_eq_zero f fun ⟨a, ha⟩ => hb ⟨a, hg ha⟩).symm
  · rw [extend_eq_zero _ hx, extend_eq_zero _ fun ⟨a, ha⟩ => hx ⟨_, ha⟩]

/-- The isometries act on the cofree spectrum. -/
theorem isAction_twisted : IsAction (X := spectrum (U := U) M) twisted where
  id_apply V (f : Level M V) := Level.heq_of_val (Subtype.ext (Submodule.map_id V.1))
    (funext fun x => (LinearIsometry.id : U →ₗᵢ[ℝ] U).injective.extend_apply f.val 0 x)
  comp_apply g h V (f : Level M V) :=
    Level.heq_of_val (Subtype.ext (Submodule.map_comp _ _ V.1).symm)
      (extend_extend g.toLinearIsometry.injective h.toLinearIsometry.injective f.val)

variable (M) in
/-- The cofree spectrum on `M` as an `𝕃`-spectrum. -/
def algebra : LSpectrum 𝕃 := ofTwisted 𝕃 (isAction_twisted (M := M))

/-! ### The product and the unit -/

/-- An isometry `g` of `U ⊕ U` carries `V₀^⊥ ⊕ V₁^⊥` onto the part of `(g (V₀ ⊕ V₁))^⊥` in its
image. -/
theorem mem_orthogonal_imageLevel_iff {n : ℕ} (g : Isometries U n) (V : Fin n → allLevels U)
    (x : PiLp 2 fun _ : Fin n => U) :
    g.toLinearIsometry x ∈ (imageLevel g V).1ᗮ ↔ ∀ i, x i ∈ (V i).1ᗮ := by
  classical
  constructor
  · intro hx i v hv
    have hmem : toLp 2 (Pi.single (M := fun _ : Fin n => U) i v) ∈ (piLevel V).1 := by
      refine ⟨fun j => ⟨Pi.single (M := fun _ : Fin n => U) i v j, ?_⟩, rfl⟩
      rcases eq_or_ne j i with rfl | hj
      · simpa using hv
      · simp [hj]
    have h := (g.toLinearIsometry.inner_map_map _ x).symm.trans
      (hx _ (Submodule.mem_map_of_mem hmem))
    rw [PiLp.inner_apply, Finset.sum_eq_single i (fun j _ hj => by simp [hj])
      (fun hi => absurd (Finset.mem_univ i) hi)] at h
    simpa using h
  · rintro hx _ ⟨_, ⟨y, rfl⟩, rfl⟩
    refine (g.toLinearIsometry.inner_map_map _ x).trans ?_
    rw [PiLp.inner_apply]
    exact Finset.sum_eq_zero fun i _ => hx i _ (y i).2

/-- The function `(a, a') ↦ f a * f' a'` on `U ⊕ U`. -/
def pairMul (f f' : U → M) : PiLp 2 (fun _ : Fin 2 => U) → M := fun x => f (x 0) * f' (x 1)

/-- The product `μ_g(f, f')` of two functions, as a function at the level `g (V₀ ⊕ V₁)`. -/
def mulLevel (g : Isometries U 2) (V : Fin 2 → allLevels U) (W : allLevels U) (hW : W.1 =
    (imageLevel g V).1)
    (f : ∀ i, Level M (V i)) : Level M W where
  val := Function.extend g.toLinearIsometry (pairMul (f 0).val (f 1).val) 0
  eq_zero x hx := by
    by_cases h : ∃ y, g.toLinearIsometry y = x
    · obtain ⟨y, rfl⟩ := h
      rw [g.toLinearIsometry.injective.extend_apply]
      by_cases h₀ : y 0 ∈ (V 0).1ᗮ
      · by_cases h₁ : y 1 ∈ (V 1).1ᗮ
        · exact absurd (hW ▸ (mem_orthogonal_imageLevel_iff g V y).2
            (Fin.forall_fin_two.2 ⟨h₀, h₁⟩)) hx
        · simp [pairMul, (f 1).eq_zero _ h₁]
      · simp [pairMul, (f 0).eq_zero _ h₀]
    · exact extend_eq_zero _ h

variable (M) in
/-- The product `μ_g : g ⋉ (E ∧ E) → E`. -/
def mul (g : Isometries U 2) :
    InternalSmashHom g (fun _ => (spectrum (U := U) M).obj) (spectrum (U := U) M).obj where
  map V W hW := ⟨fun f => mulLevel g V W hW f, continuous_top⟩
  map_base V W hW f i hi := by
    refine Level.ext (funext fun x => ?_)
    change Function.extend g.toLinearIsometry (pairMul (f 0).val (f 1).val) 0 x = 0
    by_cases h : ∃ y, g.toLinearIsometry y = x
    · obtain ⟨y, rfl⟩ := h
      rw [g.toLinearIsometry.injective.extend_apply]
      fin_cases i
      · exact (congrArg (fun z : Level M (V 0) => z.val (y 0) * (f 1).val (y 1)) hi).trans
          (zero_mul _)
      · exact (congrArg (fun z : Level M (V 1) => (f 0).val (y 0) * z.val (y 1)) hi).trans
          (mul_zero _)
    · exact extend_eq_zero _ h
  map_structureMap V V' hV W W' h h' hW f a b hb := by
    refine Level.ext (funext fun x => ?_)
    change Function.extend g.toLinearIsometry
        (pairMul ((f 0).shift (V' 0) (a 0).1).val ((f 1).shift (V' 1) (a 1).1).val) 0 x =
      ((mulLevel g V W h f).shift W' b.1).val x
    have hb' : b.1 = g.toLinearIsometry (toLp 2 fun i => (a i : U)) := hb
    by_cases hx : ∃ y, g.toLinearIsometry y = x
    · obtain ⟨y, rfl⟩ := hx
      rw [g.toLinearIsometry.injective.extend_apply]
      by_cases hy : ∀ i, y i ∈ (V' i).1ᗮ
      · rw [Level.shift_val_of_mem _ (h'.symm ▸ (mem_orthogonal_imageLevel_iff g V' y).2 hy)]
        change _ = Function.extend g.toLinearIsometry (pairMul (f 0).val (f 1).val) (0 : U → M) _
        rw [hb', ← map_add, g.toLinearIsometry.injective.extend_apply]
        exact congrArg₂ (· * ·) (Level.shift_val_of_mem _ (hy 0))
          (Level.shift_val_of_mem _ (hy 1))
      · rw [Level.shift_val_of_notMem _ fun hm => hy
          ((mem_orthogonal_imageLevel_iff g V' y).1 (h' ▸ hm))]
        rcases not_and_or.1 (fun hh => hy (Fin.forall_fin_two.2 hh)) with h₀ | h₁
        · exact (congrArg (· * _) (Level.shift_val_of_notMem _ h₀)).trans (zero_mul _)
        · exact (congrArg (_ * ·) (Level.shift_val_of_notMem _ h₁)).trans (mul_zero _)
    · rw [extend_eq_zero _ hx]
      by_cases hxW : x ∈ W'.1ᗮ
      · rw [Level.shift_val_of_mem _ hxW]
        refine (extend_eq_zero _ ?_).symm
        rintro ⟨y, hy⟩
        exact hx ⟨y - toLp 2 fun i => (a i : U), by rw [map_sub, hy, hb', add_sub_cancel_left]⟩
      · exact (Level.shift_val_of_notMem _ hxW).symm

/-- The value of `μ_g(f, f')` at a point of the image of `g`. -/
theorem mul_val (g : Isometries U 2) (V : Fin 2 → allLevels U) (W : allLevels U) (hW)
    (f : ∀ i, Level M (V i)) (y : PiLp 2 fun _ : Fin 2 => U) :
    Level.val ((mul M g).map V W hW f) (g.toLinearIsometry y) = (f 0).val (y 0) * (f 1).val (y 1) :=
  g.toLinearIsometry.injective.extend_apply _ _ _

/-- `k μ_g(f, f') = μ_{k ∘ g}(f, f')`. -/
theorem push_mul (k : LinearIsometrySpace U U) (g : Isometries U 2) (V : Fin 2 → allLevels U)
    (W : allLevels U) (hW hW') (f : ∀ i, Level M (V i)) :
    push k.toLinearIsometry ((mul M g).map V W hW f) =
      (mul M ⟨k.toLinearIsometry.comp g.toLinearIsometry⟩).map V
        (mapIsometry k.toLinearIsometry W) hW' f :=
  Level.ext (extend_extend k.toLinearIsometry.injective g.toLinearIsometry.injective _)

/-! ### Multiples of the product -/

/-- The multiple `a * f` of a function. -/
def Level.scale (a : M) {V : allLevels U} (f : Level M V) : Level M V where
  val x := a * f.val x
  eq_zero x hx := by rw [f.eq_zero x hx, mul_zero]

/-- The structure maps commute with multiples. -/
theorem scale_structureMap (a : M) {V W : allLevels U} (h : V.1 ≤ W.1) (f : Level M V)
    (b : OnePoint ↥(W.1 ⊓ V.1ᗮ)) :
    Level.scale a ((prespectrum M).structureMap V W h (f, b)) =
      (prespectrum M).structureMap V W h (f.scale a, b) := by
  refine Level.ext (funext fun z => ?_)
  induction b using OnePoint.rec with
  | infty => exact mul_zero a
  | coe b =>
    change a * (f.shift W b.1).val z = ((f.scale a).shift W b.1).val z
    by_cases hz : z ∈ W.1ᗮ
    · rw [Level.shift_val_of_mem _ hz, Level.shift_val_of_mem _ hz]
      rfl
    · rw [Level.shift_val_of_notMem _ hz, Level.shift_val_of_notMem _ hz, mul_zero]

open ComplementaryLemmas in
/-- The multiples `c(g) * μ_g` of the products, for any function `c` on `ℒ(2)`, as a map
`ℒ(2) ⋉ (E ∧ E) → E`. -/
def mulFamily (c : Isometries U 2 → M) :
    SmashFamily (ContinuousMap.id (Isometries U 2))
      (fun _ => (spectrum (U := U) M).obj) (spectrum (U := U) M).obj where
  map g V W hW f := Level.scale (c g) ((mul M g).map V W hW f)
  map_base g V W hW f i hi :=
    (congrArg (Level.scale (c g)) ((mul M g).map_base V W hW f i hi)).trans
      (Level.ext (funext fun _ => mul_zero _))
  map_structureMap g V V' hV W W' hW hW' h f a b hb :=
    (congrArg (Level.scale (c g))
      ((mul M g).map_structureMap V V' hV W W' hW hW' h f a b hb)).trans
      (scale_structureMap (c g) h _ _)
  continuous_map _ _ _ _ _ _ _ _ _ := continuous_top

/-- The value of `c(g) * μ_g(f, f')` at a point of the image of `g`. -/
theorem mulFamily_val (c : Isometries U 2 → M) (g : Isometries U 2) (V : Fin 2 → allLevels U)
    (W : allLevels U) (hW) (f : ∀ i, Level M (V i)) (y : PiLp 2 fun _ : Fin 2 => U) :
    Level.val ((mulFamily c).map g V W hW f) (g.toLinearIsometry y) =
      c g * ((f 0).val (y 0) * (f 1).val (y 1)) :=
  congrArg (c g * ·) (mul_val g V W hW f y)

/-- An isometry carries `a * f` to `a * k f`. -/
theorem push_scale (k : U →ₗᵢ[ℝ] U) (a : M) {V : allLevels U} (f : Level M V) :
    push k (f.scale a) = (push k f).scale a := by
  refine Level.ext (funext fun x => ?_)
  change Function.extend k (fun z => a * f.val z) 0 x = a * Function.extend k f.val 0 x
  by_cases hx : ∃ z, k z = x
  · obtain ⟨z, rfl⟩ := hx
    rw [k.injective.extend_apply, k.injective.extend_apply]
  · rw [extend_eq_zero _ hx, extend_eq_zero _ hx, mul_zero]

/-- The family `c(g) * μ_g` is equivariant under `k` if `c (k ∘ g) = c g`. -/
theorem push_mulFamily (c : Isometries U 2 → M) (k : LinearIsometrySpace U U)
    (g : Isometries U 2) (V : Fin 2 → allLevels U) (W : allLevels U) (hW hW')
    (f : ∀ i, Level M (V i)) (hc : c ⟨k.toLinearIsometry.comp g.toLinearIsometry⟩ = c g) :
    push k.toLinearIsometry ((mulFamily c).map g V W hW f) =
      (mulFamily c).map ⟨k.toLinearIsometry.comp g.toLinearIsometry⟩ V
        (mapIsometry k.toLinearIsometry W) hW' f :=
  (push_scale _ _ _).trans
    (congrArg₂ (fun a (z : Level M (mapIsometry k.toLinearIsometry W)) => z.scale a) hc.symm
      (push_mul k g V W hW hW' f))

end FoundationalLemmas.CofreeMonoid
