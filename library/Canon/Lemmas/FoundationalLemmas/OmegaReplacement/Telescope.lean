import Canon.AlgebraicTopology.StableHomotopy.Spectrum
import Canon.Topology.PointedTop
import Mathlib.Topology.CompactOpen

/-!
# The telescope of the iterated loop spaces of a spectrum

The Ω-spectrum replacement `LX` of a spectrum `X` has as `n`-th space a homotopy colimit of the
spaces `Ω^k X_{n+k}`.  Here it is the telescope, in the topology in which a map into it is
continuous when its height is continuous and, for every `k`, so is its image in `Ω^k X_{n+k}` on
the open part of height below `k + 1`.  In this topology every compact family has bounded height
and products with a parameter space need no separation or local compactness hypothesis.

## Main definitions

* `iterLoop X k n`: the pointed space `Ω^k X_{n+k}`; `bond X k n`: the map to `Ω^{k+1} X_{n+k+1}`.
* `iterMap f k n`: the map of iterated loop spaces of a map of spectra.
* `Telescope X n`: the telescope, with `Telescope.continuous_iff`.
-/

universe u

open CategoryTheory
open scoped unitInterval

noncomputable section

namespace FoundationalLemmas.OmegaReplacement

section PointedLoops

variable {A B : PointedTop.{u}}

/-- The loop space of a pointed space, pointed by the constant loop. -/
abbrev loopsOf (A : PointedTop.{u}) : PointedTop.{u} where
  carrier := Path A.base A.base
  base := Path.refl A.base

/-- The map of loop spaces of a pointed map. -/
def loopsMap (f : C(A.carrier, B.carrier)) (hf : f A.base = B.base) :
    C((loopsOf A).carrier, (loopsOf B).carrier) :=
  ⟨fun p : Path A.base A.base => (p.map f.continuous).cast hf.symm hf.symm,
    continuous_induced_rng.2 ((ContinuousMap.continuous_postcomp f).comp continuous_induced_dom)⟩

/-- The map of loop spaces of a pointed map is pointed. -/
theorem loopsMap_base (f : C(A.carrier, B.carrier)) (hf : f A.base = B.base) :
    loopsMap f hf (loopsOf A).base = (loopsOf B).base :=
  Path.ext (funext fun _ => hf)

end PointedLoops

variable (X : SequentialSpectrum.{u})

/-- The pointed space `Ω^k X_{n+k}`, built by `Ω^{k+1} X_{n+k+1} = Ω (Ω^k X_{(n+1)+k})`. -/
def iterLoop : ℕ → ℕ → PointedTop.{u}
  | 0, n => ⟨X.space n, X.base n⟩
  | k + 1, n => loopsOf (iterLoop k (n + 1))

variable {X}

/-- The value at a time of an element of `Ω^{k+1} X_{n+k+1}`, seen as a loop in
`Ω^k X_{(n+1)+k}`. -/
def evalLoop {k n : ℕ} (y : (iterLoop X (k + 1) n).carrier) (t : I) :
    (iterLoop X k (n + 1)).carrier :=
  (show Path (iterLoop X k (n + 1)).base (iterLoop X k (n + 1)).base from y) t

/-- Evaluation of loops is continuous in the loop and the time. -/
theorem continuous_evalLoop (k n : ℕ) :
    Continuous fun p : (iterLoop X (k + 1) n).carrier × I => evalLoop p.1 p.2 := by
  show Continuous fun p : Path (iterLoop X k (n + 1)).base (iterLoop X k (n + 1)).base × I =>
    p.1 p.2
  exact continuous_eval

/-- A loop starts at the base point. -/
@[simp]
theorem evalLoop_zero {k n : ℕ} (y : (iterLoop X (k + 1) n).carrier) :
    evalLoop y 0 = (iterLoop X k (n + 1)).base :=
  Path.source _

/-- A loop ends at the base point. -/
@[simp]
theorem evalLoop_one {k n : ℕ} (y : (iterLoop X (k + 1) n).carrier) :
    evalLoop y 1 = (iterLoop X k (n + 1)).base :=
  Path.target _

/-- The base loop is constant. -/
@[simp]
theorem evalLoop_base {k n : ℕ} (t : I) :
    evalLoop (iterLoop X (k + 1) n).base t = (iterLoop X k (n + 1)).base := rfl

/-- Two elements of `Ω^{k+1} X_{n+k+1}` are equal when they agree at every time. -/
theorem evalLoop_ext {k n : ℕ} {y z : (iterLoop X (k + 1) n).carrier}
    (h : ∀ t, evalLoop y t = evalLoop z t) : y = z :=
  Path.ext (funext h)

variable (X)

/-- The adjoint `X_n → Ω X_{n+1}` of the structure map. -/
def adjoint (n : ℕ) : C((iterLoop X 0 n).carrier, (iterLoop X 1 n).carrier) :=
  ⟨fun x : X.space n =>
    ({ toContinuousMap := ⟨fun t => X.structMap n (t, x), (X.structMap n).continuous.comp
        (continuous_id.prodMk continuous_const)⟩
       source' := X.structMap_zero n x
       target' := X.structMap_one n x } : Path (X.base (n + 1)) (X.base (n + 1))),
    Path.continuous_uncurry_iff.1
      ((X.structMap n).continuous.comp (continuous_snd.prodMk continuous_fst))⟩

/-- The bonding map `Ω^k X_{n+k} → Ω^{k+1} X_{n+k+1}`, the loops of the previous one, bundled with
its preservation of the base point. -/
def bondAux : ∀ k n, {f : C((iterLoop X k n).carrier, (iterLoop X (k + 1) n).carrier) //
    f (iterLoop X k n).base = (iterLoop X (k + 1) n).base}
  | 0, n => ⟨adjoint X n, evalLoop_ext fun t => X.structMap_base n t⟩
  | k + 1, n => ⟨loopsMap (bondAux k (n + 1)).1 (bondAux k (n + 1)).2, loopsMap_base _ _⟩

/-- The bonding map `Ω^k X_{n+k} → Ω^{k+1} X_{n+k+1}`. -/
def bond (k n : ℕ) : C((iterLoop X k n).carrier, (iterLoop X (k + 1) n).carrier) :=
  (bondAux X k n).1

/-- The bonding maps are pointed. -/
@[simp]
theorem bond_base (k n : ℕ) : bond X k n (iterLoop X k n).base = (iterLoop X (k + 1) n).base :=
  (bondAux X k n).2

/-- The bonding maps of positive stages are taken pointwise. -/
theorem evalLoop_bond (k n : ℕ) (y : (iterLoop X (k + 1) n).carrier) (t : I) :
    evalLoop (bond X (k + 1) n y) t = bond X k (n + 1) (evalLoop y t) := rfl

/-- The composite of bonding maps `X_n → Ω^k X_{n+k}`. -/
def bondFromZero (n : ℕ) : ∀ k, C((iterLoop X 0 n).carrier, (iterLoop X k n).carrier)
  | 0 => ContinuousMap.id _
  | k + 1 => (bond X k n).comp (bondFromZero n k)

/-- The composites of bonding maps are pointed. -/
theorem bondFromZero_base (n : ℕ) :
    ∀ k, bondFromZero X n k (X.base n) = (iterLoop X k n).base
  | 0 => rfl
  | k + 1 => (congrArg (bond X k n) (bondFromZero_base n k)).trans (bond_base X k n)

/-- The composites of bonding maps commute with the structure maps. -/
theorem bondFromZero_structMap (n : ℕ) (t : I) (x : X.space n) :
    ∀ k, bondFromZero X (n + 1) k (X.structMap n (t, x)) =
      evalLoop (bondFromZero X n (k + 1) x) t
  | 0 => rfl
  | k + 1 => (congrArg (bond X k (n + 1)) (bondFromZero_structMap n t x k)).trans rfl

variable {X} {Y Z : SequentialSpectrum.{u}}

/-- The map of iterated loop spaces of a map of spectra, bundled with its preservation of the
base point. -/
def iterMapAux (f : X ⟶ Y) : ∀ k n, {g : C((iterLoop X k n).carrier, (iterLoop Y k n).carrier) //
    g (iterLoop X k n).base = (iterLoop Y k n).base}
  | 0, n => ⟨SequentialSpectrum.Hom.app f n, f.app_base n⟩
  | k + 1, n => ⟨loopsMap (iterMapAux f k (n + 1)).1 (iterMapAux f k (n + 1)).2,
      loopsMap_base _ _⟩

/-- The map `Ω^k X_{n+k} → Ω^k Y_{n+k}` of a map of spectra. -/
def iterMap (f : X ⟶ Y) (k n : ℕ) : C((iterLoop X k n).carrier, (iterLoop Y k n).carrier) :=
  (iterMapAux f k n).1

/-- The maps of iterated loop spaces are pointed. -/
@[simp]
theorem iterMap_base (f : X ⟶ Y) (k n : ℕ) :
    iterMap f k n (iterLoop X k n).base = (iterLoop Y k n).base :=
  (iterMapAux f k n).2

/-- The maps of iterated loop spaces commute with the bonding maps. -/
theorem iterMap_bond (f : X ⟶ Y) : ∀ k n (y : (iterLoop X k n).carrier),
    iterMap f (k + 1) n (bond X k n y) = bond Y k n (iterMap f k n y)
  | 0, n, y => evalLoop_ext fun t => f.app_structMap n t y
  | k + 1, n, y => evalLoop_ext fun t => iterMap_bond f k (n + 1) (evalLoop y t)

/-- The maps of iterated loop spaces commute with the composites of bonding maps. -/
theorem iterMap_bondFromZero (f : X ⟶ Y) (n : ℕ) (x : X.space n) :
    ∀ k, iterMap f k n (bondFromZero X n k x) =
      bondFromZero Y n k (SequentialSpectrum.Hom.app f n x)
  | 0 => rfl
  | k + 1 => (iterMap_bond f k n _).trans (congrArg (bond Y k n) (iterMap_bondFromZero f n x k))

/-- The map of iterated loop spaces of the identity is the identity. -/
theorem iterMap_id : ∀ k n (y : (iterLoop X k n).carrier), iterMap (𝟙 X) k n y = y
  | 0, _, _ => rfl
  | k + 1, n, y => evalLoop_ext fun t => iterMap_id k (n + 1) (evalLoop y t)

/-- The map of iterated loop spaces of a composite is the composite. -/
theorem iterMap_comp (f : X ⟶ Y) (g : Y ⟶ Z) : ∀ k n (y : (iterLoop X k n).carrier),
    iterMap (f ≫ g) k n y = iterMap g k n (iterMap f k n y)
  | 0, _, _ => rfl
  | k + 1, n, y => evalLoop_ext fun t => iterMap_comp f g k (n + 1) (evalLoop y t)

/-- A family of maps of spectra that is continuous in a parameter at every level is continuous in
the parameter on iterated loop spaces. -/
theorem continuous_iterMap_family {P : Type*} [TopologicalSpace P] (F : P → (X ⟶ Y))
    (hF : ∀ n, Continuous fun q : P × X.space n => SequentialSpectrum.Hom.app (F q.1) n q.2) :
    ∀ k n, Continuous fun q : P × (iterLoop X k n).carrier => iterMap (F q.1) k n q.2
  | 0, n => hF n
  | k + 1, n => Path.continuous_uncurry_iff.1
      ((continuous_iterMap_family F hF k (n + 1)).comp
        ((continuous_fst.comp continuous_fst).prodMk
          ((continuous_evalLoop k n).comp
            ((continuous_snd.comp continuous_fst).prodMk continuous_snd))))

variable (X)

/-- A point of the telescope of `Ω^k X_{n+k}`: a height `h ≥ 0` and, for every `k` with
`h < k + 1`, an element of `Ω^k X_{n+k}`, the family being compatible with the bonding maps. -/
def Telescope (n : ℕ) : Type u :=
  {p : (h : ℝ) × ∀ k : ℕ, h < k + 1 → (iterLoop X k n).carrier //
    0 ≤ p.1 ∧ ∀ (k : ℕ) (h : p.1 < k + 1) (h' : p.1 < (k + 1 : ℕ) + 1),
      bond X k n (p.2 k h) = p.2 (k + 1) h'}

namespace Telescope

variable {X} {n : ℕ}

/-- The point with the given height and images in the stages. -/
abbrev mk (height : ℝ) (height_nonneg : 0 ≤ height)
    (pt : ∀ k : ℕ, height < k + 1 → (iterLoop X k n).carrier)
    (compat : ∀ (k : ℕ) (h : height < k + 1) (h' : height < (k + 1 : ℕ) + 1),
      bond X k n (pt k h) = pt (k + 1) h') : Telescope X n :=
  ⟨⟨height, pt⟩, height_nonneg, compat⟩

/-- The height in the telescope. -/
abbrev height (p : Telescope X n) : ℝ := p.1.1

/-- The height is not negative. -/
theorem height_nonneg (p : Telescope X n) : 0 ≤ p.height := p.2.1

/-- The image in the stage `k`, above the height. -/
abbrev pt (p : Telescope X n) (k : ℕ) (h : p.height < k + 1) : (iterLoop X k n).carrier :=
  p.1.2 k h

/-- The images agree along the bonding maps. -/
theorem compat (p : Telescope X n) (k : ℕ) (h : p.height < k + 1)
    (h' : p.height < (k + 1 : ℕ) + 1) : bond X k n (p.pt k h) = p.pt (k + 1) h' :=
  p.2.2 k h h'

/-- Two points of the telescope are equal when their heights and their images in all stages
agree. -/
theorem ext_of {p q : Telescope X n} (h : p.height = q.height)
    (h' : ∀ k hp hq, p.pt k hp = q.pt k hq) : p = q := by
  obtain ⟨⟨a, f⟩, _⟩ := p
  obtain ⟨⟨b, g⟩, _⟩ := q
  obtain rfl : a = b := h
  obtain rfl : f = g := funext fun k => funext fun hk => h' k hk hk
  rfl

/-- The image in a stage depends only on the point. -/
theorem pt_congr {p q : Telescope X n} (h : p = q) (k : ℕ) (hp : p.height < k + 1) :
    p.pt k hp = q.pt k (h ▸ hp) := by
  subst h
  rfl

/-- The topology of the telescope: the coarsest for which the height is continuous, the parts of
height below `k + 1` are open and the images in the stages are continuous on them. -/
instance topologicalSpace : TopologicalSpace (Telescope X n) :=
  TopologicalSpace.induced height inferInstance ⊓
    TopologicalSpace.generateFrom
      {S | ∃ (k : ℕ) (V : Set (iterLoop X k n).carrier), IsOpen V ∧
        S = {p : Telescope X n | ∃ h : p.height < (k : ℝ) + 1, p.pt k h ∈ V}}

/-- The height is continuous. -/
theorem continuous_height : Continuous (height : Telescope X n → ℝ) :=
  continuous_le_dom (show topologicalSpace (X := X) (n := n) ≤ _ from inf_le_left)
    continuous_induced_dom

/-- The image in the stage `k` is continuous on the part of height below `k + 1`. -/
theorem continuous_pt (k : ℕ) :
    Continuous fun p : {p : Telescope X n // p.height < k + 1} => p.1.pt k p.2 := by
  refine continuous_def.2 fun V hV => ?_
  have hS : IsOpen {p : Telescope X n | ∃ h : p.height < k + 1, p.pt k h ∈ V} := by
    refine (show topologicalSpace ≤ _ from inf_le_right) _ ?_
    exact TopologicalSpace.GenerateOpen.basic _ ⟨k, V, hV, rfl⟩
  convert hS.preimage continuous_subtype_val using 1
  ext p
  exact ⟨fun h => ⟨p.2, h⟩, fun ⟨_, h⟩ => h⟩

/-- The image in the stage `k` of a continuous family of height below `k + 1` is continuous. -/
theorem continuous_pt_comp {W : Type*} [TopologicalSpace W] {g : W → Telescope X n}
    (hg : Continuous g) (k : ℕ) (h : ∀ w, (g w).height < k + 1) :
    Continuous fun w => (g w).pt k (h w) :=
  (continuous_pt k).comp (hg.subtype_mk h)

/-- A map to the telescope is continuous if and only if its height is continuous and, for every
`k`, so is its image in the stage `k` on the part where the height is below `k + 1`. -/
theorem continuous_iff {W : Type*} [TopologicalSpace W] {g : W → Telescope X n} :
    Continuous g ↔ Continuous (fun w => (g w).height) ∧
      ∀ k : ℕ, Continuous fun w : {w // (g w).height < k + 1} => (g w.1).pt k w.2 := by
  refine ⟨fun hg => ⟨continuous_height.comp hg, fun k =>
    continuous_pt_comp (hg.comp continuous_subtype_val) k fun w => w.2⟩, fun ⟨hh, hp⟩ =>
    ?_⟩
  unfold topologicalSpace
  refine continuous_inf_rng.2
    ⟨(continuous_induced_rng (f := height) (g := g)).2 hh, continuous_generateFrom_iff.2 ?_⟩
  rintro _ ⟨k, V, hV, rfl⟩
  have h := (isOpen_lt hh continuous_const).isOpenMap_subtype_val _ (hV.preimage (hp k))
  convert h using 1
  ext w
  exact ⟨fun ⟨hw, hv⟩ => ⟨⟨w, hw⟩, hv, rfl⟩, fun ⟨⟨_, hw⟩, hv, e⟩ => e ▸ ⟨hw, hv⟩⟩

/-- The base point of the telescope: height `0` and base points in all stages. -/
def base (X : SequentialSpectrum.{u}) (n : ℕ) : Telescope X n :=
  mk 0 le_rfl (fun k _ => (iterLoop X k n).base) fun k _ _ => bond_base X k n

variable (X n) in
/-- The inclusion of `X_n` at height `0`. -/
def unit : C(X.space n, Telescope X n) :=
  ⟨fun x => mk 0 le_rfl (fun k _ => bondFromZero X n k x) fun _ _ _ => rfl,
    continuous_iff.2 ⟨continuous_const, fun k =>
      (bondFromZero X n k).continuous.comp continuous_subtype_val⟩⟩

/-- The inclusion at height `0` is pointed. -/
theorem unit_base : unit X n (X.base n) = base X n :=
  ext_of rfl fun k _ _ => bondFromZero_base X n k

/-- A point of height `0` comes from `X_n`. -/
theorem unit_pt_zero (p : Telescope X n) (h : p.height = 0) :
    unit X n (p.pt 0 (by simp [h])) = p := by
  refine ext_of h.symm fun k _ hp => ?_
  induction k with
  | zero => rfl
  | succ k ih =>
    have hk : p.height < k + 1 := by rw [h]; positivity
    have hk' : (0 : ℝ) < k + 1 := by positivity
    exact (congrArg (bond X k n) (ih hk' hk)).trans (p.compat k hk hp)

/-- The map of telescopes of a map of spectra. -/
def map (f : X ⟶ Y) : C(Telescope X n, Telescope Y n) :=
  ⟨fun p => mk p.height p.height_nonneg (fun k h => iterMap f k n (p.pt k h)) fun k h h' =>
      (iterMap_bond f k n (p.pt k h)).symm.trans (congrArg _ (p.compat k h h')),
    continuous_iff.2 ⟨continuous_height, fun k => (iterMap f k n).continuous.comp
      (continuous_pt k)⟩⟩

/-- The map of telescopes is pointed. -/
theorem map_base (f : X ⟶ Y) : map f (base X n) = base Y n :=
  ext_of rfl fun k _ _ => iterMap_base f k n

end Telescope

end FoundationalLemmas.OmegaReplacement

end
