/-
How functionals and vectors of degree zero are carried by chain maps of foam complexes.
-/
import Canon.FoamCategories.Lasagna.LinkHomology
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Values of chain maps at a colouring

After the coefficients are extended to a field `K` that holds the symmetric polynomials, let each
complex have in homological degree zero a functional `e` that kills boundaries and a vector `z`
that is a cycle.  A chain map carries the functional with the factor `w` when on cycles the
functional after it is `w` times the one before, and carries the vector with the factor `w` when it
sends the vector to `w` times the vector up to a boundary.  Both properties compose, pass to
homotopic maps and to homotopy inverses, and fix the scalar by which two maps differ.

## Main definitions

* `FloerLinks.Monochrome.CarriesFunctional`, `FloerLinks.Monochrome.CarriesVector`.
* `FloerLinks.Monochrome.HomotopicInZero`: homotopic in homological degree zero.

## Main results

* `FloerLinks.Monochrome.CarriesFunctional.inverse`,
  `FloerLinks.Monochrome.CarriesVector.inverse`: homotopy inverses.
* `FloerLinks.Monochrome.value_eq_of_vector_functional`: the value of a composite.
* `FloerLinks.Monochrome.eq_one_of_homotopicInZero`: maps with one value that is not zero
  differ by no scalar other than one.
-/

namespace FloerLinks.Monochrome

open GlFoam FoamCat TensorProduct

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

section Extend

variable {R A B C D : Type*} (S : Type*) [CommRing R] [CommRing S] [Algebra R S] [AddCommGroup A]
  [Module R A] [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C] [AddCommGroup D]
  [Module R D]

/-- Extension of a commuting square at a point. -/
theorem baseChange_square {a : A →ₗ[R] B} {b : B →ₗ[R] D} {a' : A →ₗ[R] C} {b' : C →ₗ[R] D}
    (h : b.comp a = b'.comp a') (v : S ⊗[R] A) :
    b.baseChange S (a.baseChange S v) = b'.baseChange S (a'.baseChange S v) := by
  rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, h, LinearMap.baseChange_comp,
    LinearMap.comp_apply]

/-- Extension of the equation of a homotopy at a point that the second map kills. -/
theorem baseChange_homotopy {f g : A →ₗ[R] B} {h₀ : A →ₗ[R] C} {d₀ : C →ₗ[R] B} {d₁ : A →ₗ[R] D}
    {h₁ : D →ₗ[R] B} (e : f - g = d₀.comp h₀ + h₁.comp d₁) {v : S ⊗[R] A}
    (hv : d₁.baseChange S v = 0) :
    d₀.baseChange S (h₀.baseChange S v) = f.baseChange S v - g.baseChange S v := by
  have e' := LinearMap.congr_fun (congrArg (LinearMap.baseChange S) e) v
  rw [LinearMap.baseChange_sub, LinearMap.baseChange_add, LinearMap.baseChange_comp,
    LinearMap.baseChange_comp, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply,
    LinearMap.comp_apply, hv, map_zero, add_zero] at e'
  exact e'.symm

/-- Extension of a multiple. -/
theorem baseChange_smul_apply (f : A →ₗ[R] B) (r : R) (v : S ⊗[R] A) :
    (r • f).baseChange S v = algebraMap R S r • f.baseChange S v := by
  rw [LinearMap.baseChange_smul, LinearMap.smul_apply, algebraMap_smul]

end Extend

variable {N : ℕ} (K : Type) [CommRing K] [Algebra (SymPoly N ℤ) K]

/-- The chains of a diagram with the coefficients extended. -/
abbrev ExtendedChain (D : DrawnDiagram) (i : ℤ) : Type :=
  K ⊗[SymPoly N ℤ] D.Chain N ℤ i

/-- The differential of the extended chains. -/
noncomputable def extendedDifferential (D : DrawnDiagram) (i i' : ℤ) :
    ExtendedChain (N := N) K D i →ₗ[K] ExtendedChain (N := N) K D i' :=
  (D.differential N ℤ i i').baseChange K

variable {K} {X Y Z : DrawnDiagram} {d d' : ℤ}

/-- Two maps of chains of degree zero are homotopic there. -/
def HomotopicInZero (f g : X.Chain N ℤ 0 →ₗ[SymPoly N ℤ] Y.Chain N ℤ 0) : Prop :=
  ∃ (h : X.Chain N ℤ 0 →ₗ[SymPoly N ℤ] Y.Chain N ℤ (-1))
    (h' : X.Chain N ℤ 1 →ₗ[SymPoly N ℤ] Y.Chain N ℤ 0),
    f - g = (Y.differential N ℤ (-1) 0).comp h + h'.comp (X.differential N ℤ 0 1)

/-- The first of two homotopy inverse maps, followed by the second, is homotopic to the identity. -/
theorem homotopicInZero_of_isHomotopyInverse {f : GradedChainMap N X Y 0}
    {g : GradedChainMap N Y X 0} (h : f.IsHomotopyInverse g) :
    HomotopicInZero ((g.toFun 0).comp (f.toFun 0)) LinearMap.id := by
  obtain ⟨⟨h, -, -, e⟩, -⟩ := h
  exact ⟨h 0 (-1), h 1 0, by simpa using e 0⟩

/-- Being inverse up to homotopy is symmetric. -/
theorem isHomotopyInverse_symm {f : GradedChainMap N X Y 0} {g : GradedChainMap N Y X 0}
    (h : f.IsHomotopyInverse g) : g.IsHomotopyInverse f :=
  ⟨h.2, h.1⟩

variable (K) in
/-- The extension of a map of chains of degree zero. -/
noncomputable def extendedMap (f : X.Chain N ℤ 0 →ₗ[SymPoly N ℤ] Y.Chain N ℤ 0) :
    ExtendedChain (N := N) K X 0 →ₗ[K] ExtendedChain (N := N) K Y 0 :=
  f.baseChange K

/-- Extension respects composites. -/
theorem extendedMap_comp (f : X.Chain N ℤ 0 →ₗ[SymPoly N ℤ] Y.Chain N ℤ 0)
    (g : Y.Chain N ℤ 0 →ₗ[SymPoly N ℤ] Z.Chain N ℤ 0) (v : ExtendedChain (N := N) K X 0) :
    extendedMap K (g.comp f) v = extendedMap K g (extendedMap K f v) := by
  rw [extendedMap, LinearMap.baseChange_comp]
  rfl

/-- The extension of the identity. -/
theorem extendedMap_id (v : ExtendedChain (N := N) K X 0) :
    extendedMap K LinearMap.id v = v := by
  rw [extendedMap, LinearMap.baseChange_id]
  rfl

/-- The extension of a chain map sends cycles to cycles. -/
theorem extendedMap_cycle (f : GradedChainMap N X Y d) {v : ExtendedChain (N := N) K X 0}
    (hv : extendedDifferential K X 0 1 v = 0) :
    extendedDifferential K Y 0 1 (extendedMap K (f.toFun 0) v) = 0 := by
  exact (baseChange_square K (f.comm 0 1) v).trans
    ((congrArg ((f.toFun 1).baseChange K) hv).trans (map_zero _))

set_option maxHeartbeats 800000 in
/-- The extension of a chain map sends boundaries to boundaries. -/
theorem extendedMap_boundary (f : GradedChainMap N X Y d) {v : ExtendedChain (N := N) K X 0}
    (hv : v ∈ LinearMap.range (extendedDifferential K X (-1) 0)) :
    extendedMap K (f.toFun 0) v ∈ LinearMap.range (extendedDifferential K Y (-1) 0) := by
  obtain ⟨b, rfl⟩ := hv
  exact ⟨(f.toFun (-1)).baseChange K b, baseChange_square K (f.comm (-1) 0) b⟩

/-- Homotopic maps agree on cycles up to boundaries. -/
theorem HomotopicInZero.sub_mem {f g : X.Chain N ℤ 0 →ₗ[SymPoly N ℤ] Y.Chain N ℤ 0}
    (h : HomotopicInZero f g) {v : ExtendedChain (N := N) K X 0}
    (hv : extendedDifferential K X 0 1 v = 0) :
    extendedMap K f v - extendedMap K g v ∈
      LinearMap.range (extendedDifferential K Y (-1) 0) := by
  obtain ⟨h₀, h₁, e⟩ := h
  exact ⟨h₀.baseChange K v, baseChange_homotopy K e hv⟩

/-- A functional that kills boundaries gives equal values on chains that differ by a boundary. -/
theorem eq_of_sub_mem {e : ExtendedChain (N := N) K X 0 →ₗ[K] K}
    (he : e.comp (extendedDifferential K X (-1) 0) = 0) {u v : ExtendedChain (N := N) K X 0}
    (h : u - v ∈ LinearMap.range (extendedDifferential K X (-1) 0)) : e u = e v := by
  obtain ⟨b, hb⟩ := h
  rw [← sub_eq_zero, ← map_sub, ← hb]
  exact LinearMap.congr_fun he b

/-- The map carries the functional `e` to `e'` with the factor `w` on cycles. -/
def CarriesFunctional (e : ExtendedChain (N := N) K X 0 →ₗ[K] K)
    (e' : ExtendedChain (N := N) K Y 0 →ₗ[K] K)
    (f : X.Chain N ℤ 0 →ₗ[SymPoly N ℤ] Y.Chain N ℤ 0) (w : K) : Prop :=
  ∀ v, extendedDifferential K X 0 1 v = 0 → e' (extendedMap K f v) = w * e v

/-- The map carries the vector `z` to `w` times `z'` up to a boundary. -/
def CarriesVector (z : ExtendedChain (N := N) K X 0) (z' : ExtendedChain (N := N) K Y 0)
    (f : X.Chain N ℤ 0 →ₗ[SymPoly N ℤ] Y.Chain N ℤ 0) (w : K) : Prop :=
  extendedMap K f z - w • z' ∈ LinearMap.range (extendedDifferential K Y (-1) 0)

variable {e : ExtendedChain (N := N) K X 0 →ₗ[K] K} {e' : ExtendedChain (N := N) K Y 0 →ₗ[K] K}
  {e'' : ExtendedChain (N := N) K Z 0 →ₗ[K] K} {z : ExtendedChain (N := N) K X 0}
  {z' : ExtendedChain (N := N) K Y 0} {z'' : ExtendedChain (N := N) K Z 0} {w w' u : K}

/-- An equality on all chains gives the relation on cycles. -/
theorem CarriesFunctional.of_forall {f : X.Chain N ℤ 0 →ₗ[SymPoly N ℤ] Y.Chain N ℤ 0}
    (h : ∀ v, e' (extendedMap K f v) = w * e v) : CarriesFunctional e e' f w :=
  fun v _ => h v

/-- An equality gives the relation up to boundaries. -/
theorem CarriesVector.of_eq {f : X.Chain N ℤ 0 →ₗ[SymPoly N ℤ] Y.Chain N ℤ 0}
    (h : extendedMap K f z = w • z') : CarriesVector z z' f w := by
  unfold CarriesVector
  rw [h, sub_self]
  exact zero_mem _

/-- Carrying functionals composes. -/
theorem CarriesFunctional.comp {f : GradedChainMap N X Y d}
    {g : Y.Chain N ℤ 0 →ₗ[SymPoly N ℤ] Z.Chain N ℤ 0}
    (hf : CarriesFunctional e e' (f.toFun 0) w) (hg : CarriesFunctional e' e'' g w') :
    CarriesFunctional e e'' (g.comp (f.toFun 0)) (w' * w) := fun v hv => by
  rw [extendedMap_comp, hg _ (extendedMap_cycle f hv), hf v hv, mul_assoc]

/-- Carrying vectors composes. -/
theorem CarriesVector.comp {f : X.Chain N ℤ 0 →ₗ[SymPoly N ℤ] Y.Chain N ℤ 0}
    {g : GradedChainMap N Y Z d}
    (hf : CarriesVector z z' f w) (hg : CarriesVector z' z'' (g.toFun 0) w') :
    CarriesVector z z'' ((g.toFun 0).comp f) (w' * w) := by
  unfold CarriesVector at hf hg ⊢
  have h := add_mem (extendedMap_boundary g hf) (Submodule.smul_mem _ w hg)
  rw [map_sub, map_smul, smul_sub, smul_smul, sub_add_sub_cancel, mul_comm w w'] at h
  rwa [extendedMap_comp]

/-- Carrying functionals passes to homotopic maps. -/
theorem CarriesFunctional.of_homotopicInZero
    {f g : X.Chain N ℤ 0 →ₗ[SymPoly N ℤ] Y.Chain N ℤ 0}
    (he' : e'.comp (extendedDifferential K Y (-1) 0) = 0) (h : HomotopicInZero f g)
    (hg : CarriesFunctional e e' g w) : CarriesFunctional e e' f w := fun v hv => by
  rw [eq_of_sub_mem he' (h.sub_mem hv), hg v hv]

/-- Carrying vectors passes to homotopic maps. -/
theorem CarriesVector.of_homotopicInZero {f g : X.Chain N ℤ 0 →ₗ[SymPoly N ℤ] Y.Chain N ℤ 0}
    (hz : extendedDifferential K X 0 1 z = 0) (h : HomotopicInZero f g)
    (hg : CarriesVector z z' g w) : CarriesVector z z' f w := by
  unfold CarriesVector at hg ⊢
  have h' := add_mem (h.sub_mem hz) hg
  rwa [sub_add_sub_cancel] at h'

/-- A homotopy inverse carries the functional back with the inverse factor. -/
theorem CarriesFunctional.inverse {f : GradedChainMap N X Y 0} {g : GradedChainMap N Y X 0}
    (he' : e'.comp (extendedDifferential K Y (-1) 0) = 0) (h : f.IsHomotopyInverse g)
    (hf : CarriesFunctional e e' (f.toFun 0) w) (hw : u * w = 1) :
    CarriesFunctional e' e (g.toFun 0) u := fun v hv => by
  have h' := eq_of_sub_mem he'
    ((homotopicInZero_of_isHomotopyInverse (isHomotopyInverse_symm h)).sub_mem hv)
  rw [extendedMap_comp, extendedMap_id, hf _ (extendedMap_cycle g hv)] at h'
  rw [← h', ← mul_assoc, hw, one_mul]

/-- A homotopy inverse carries the vector back with the inverse factor. -/
theorem CarriesVector.inverse {f : GradedChainMap N X Y 0} {g : GradedChainMap N Y X 0}
    (hz : extendedDifferential K X 0 1 z = 0) (h : f.IsHomotopyInverse g)
    (hf : CarriesVector z z' (f.toFun 0) w) (hw : u * w = 1) :
    CarriesVector z' z (g.toFun 0) u := by
  unfold CarriesVector at hf ⊢
  have h₁ := Submodule.smul_mem _ u (extendedMap_boundary g hf)
  have h₂ := Submodule.smul_mem _ u ((homotopicInZero_of_isHomotopyInverse h).sub_mem hz)
  rw [map_sub, map_smul, smul_sub, smul_smul, hw, one_smul] at h₁
  rw [extendedMap_comp, extendedMap_id, smul_sub] at h₂
  have h₃ := sub_mem h₂ h₁
  rwa [sub_sub_sub_cancel_left] at h₃

/-- **The value of a composite** of a map that carries the vector and one that carries the
functional is the product of the factors and of the value between. -/
theorem value_eq_of_vector_functional {f : GradedChainMap N X Y d}
    {g : Y.Chain N ℤ 0 →ₗ[SymPoly N ℤ] Z.Chain N ℤ 0}
    (he' : e'.comp (extendedDifferential K Y (-1) 0) = 0)
    (hz : extendedDifferential K X 0 1 z = 0) (hf : CarriesVector z z' (f.toFun 0) w)
    (hg : CarriesFunctional e' e'' g w') :
    e'' (extendedMap K (g.comp (f.toFun 0)) z) = w' * w * e' z' := by
  rw [extendedMap_comp, hg _ (extendedMap_cycle f hz), eq_of_sub_mem he' hf, map_smul,
    smul_eq_mul, mul_assoc]

/-- The value of a map that carries the functional. -/
theorem CarriesFunctional.value {f : X.Chain N ℤ 0 →ₗ[SymPoly N ℤ] Y.Chain N ℤ 0}
    (hz : extendedDifferential K X 0 1 z = 0) (hf : CarriesFunctional e e' f w) :
    e' (extendedMap K f z) = w * e z :=
  hf z hz

/-- The value of a map that carries the vector. -/
theorem CarriesVector.value {f : X.Chain N ℤ 0 →ₗ[SymPoly N ℤ] Y.Chain N ℤ 0}
    (he' : e'.comp (extendedDifferential K Y (-1) 0) = 0) (hf : CarriesVector z z' f w) :
    e' (extendedMap K f z) = w * e' z' := by
  rw [eq_of_sub_mem he' hf, map_smul, smul_eq_mul]

set_option maxHeartbeats 800000 in
/-- **The scalar is one.**  Of two maps with one value that is not zero, if one is homotopic to a
multiple of the other, the multiple is one. -/
theorem eq_one_of_homotopicInZero [IsDomain K]
    (hinj : Function.Injective (algebraMap (SymPoly N ℤ) K))
    {f g : X.Chain N ℤ 0 →ₗ[SymPoly N ℤ] Y.Chain N ℤ 0}
    {s : SymPoly N ℤ} (he' : e'.comp (extendedDifferential K Y (-1) 0) = 0)
    (hz : extendedDifferential K X 0 1 z = 0) (h : HomotopicInZero f (s • g))
    (hfg : e' (extendedMap K f z) = e' (extendedMap K g z))
    (hne : e' (extendedMap K g z) ≠ 0) : s = 1 := by
  have h' := eq_of_sub_mem he' (h.sub_mem hz)
  rw [show extendedMap K (s • g) z = algebraMap (SymPoly N ℤ) K s • extendedMap K g z from
    baseChange_smul_apply K g s z, map_smul, smul_eq_mul, hfg] at h'
  refine hinj ?_
  rw [map_one]
  exact (mul_right_cancel₀ hne (by rw [one_mul, ← h'] : (1 : K) * _ = _)).symm

end FloerLinks.Monochrome
