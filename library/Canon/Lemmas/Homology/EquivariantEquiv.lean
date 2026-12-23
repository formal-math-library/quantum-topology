/-
Equivalences of the homology of based differential modules that respect gradings and operators.
-/
import Canon.Lemmas.Homology.GradedCancellation

/-!
# Graded equivalences of homology over operators

Let `d` be an endomorphism of the functions on a set `G` of generators, each with a degree, and
`T j` endomorphisms of the same module; the same for `G'`, `d'` and `T'`.  The predicate
`Cancellation.HomologyEquivOver` says that chain maps in the two directions exist that carry
elements supported in one degree to elements supported in that degree, are inverse to each other
on homology, and intertwine `T j` with `T' j` on homology.

## Main results

* `Cancellation.HomologyEquivOver.refl`, `.symm`, `.trans`: it is an equivalence relation.
* `Cancellation.HomologyEquivOver.exists_linearEquiv`: it gives a linear equivalence of the
  homologies that carries classes of homogeneous cycles onto classes of homogeneous cycles of the
  same degree and intertwines the operators.
* `Cancellation.homologyEquivOver_scale`: a renaming of the generators with unit factors.
-/

open LinearMap

namespace Cancellation

variable {R : Type*} [CommRing R] {G G' G'' ι J : Type*}

/-- The function `x` vanishes outside the generators of degree `γ`. -/
def SupportedIn (deg : G → ι) (γ : ι) (x : G → R) : Prop :=
  ∀ g, x g ≠ 0 → deg g = γ

/-- The endomorphism `T` carries cycles of `d` to cycles and boundaries to boundaries. -/
def RespectsHomology (d T : (G → R) →ₗ[R] (G → R)) : Prop :=
  (∀ z, d z = 0 → d (T z) = 0) ∧ ∀ y, T (d y) ∈ range d

/-- An endomorphism that commutes with `d` up to a scalar factor respects its homology. -/
theorem respectsHomology_of_comm {d T : (G → R) →ₗ[R] (G → R)} (c : R)
    (h : ∀ x, T (d x) = c • d (T x)) (hc : IsUnit c) : RespectsHomology d T :=
  ⟨fun z hz => by
    have e := h z
    rw [hz, map_zero, eq_comm] at e
    exact (IsUnit.smul_eq_zero hc).1 e,
  fun y => ⟨c • T y, by rw [map_smul, h]⟩⟩

/-- The differential modules `(G → R, d)` and `(G' → R, d')` have the same homology, compatibly
with the degrees of the generators and with the operators `T` and `T'`: chain maps in the two
directions preserve the degrees, are inverse to each other on cycles up to boundaries, and
intertwine the operators on cycles up to boundaries. -/
def HomologyEquivOver (d : (G → R) →ₗ[R] (G → R)) (deg : G → ι)
    (T : J → (G → R) →ₗ[R] (G → R)) (d' : (G' → R) →ₗ[R] (G' → R)) (deg' : G' → ι)
    (T' : J → (G' → R) →ₗ[R] (G' → R)) : Prop :=
  ∃ (f : (G → R) →ₗ[R] (G' → R)) (g : (G' → R) →ₗ[R] (G → R)),
    (∀ x, f (d x) = d' (f x)) ∧ (∀ y, g (d' y) = d (g y)) ∧
    (∀ z, d z = 0 → g (f z) - z ∈ range d) ∧ (∀ z, d' z = 0 → f (g z) - z ∈ range d') ∧
    (∀ γ x, SupportedIn deg γ x → SupportedIn deg' γ (f x)) ∧
    (∀ γ y, SupportedIn deg' γ y → SupportedIn deg γ (g y)) ∧
    ∀ j z, d z = 0 → f (T j z) - T' j (f z) ∈ range d'

variable {d : (G → R) →ₗ[R] (G → R)} {deg : G → ι} {T : J → (G → R) →ₗ[R] (G → R)}
  {d' : (G' → R) →ₗ[R] (G' → R)} {deg' : G' → ι} {T' : J → (G' → R) →ₗ[R] (G' → R)}
  {d'' : (G'' → R) →ₗ[R] (G'' → R)} {deg'' : G'' → ι} {T'' : J → (G'' → R) →ₗ[R] (G'' → R)}

/-- Every differential module is equivalent to itself. -/
theorem HomologyEquivOver.refl (d : (G → R) →ₗ[R] (G → R)) (deg : G → ι)
    (T : J → (G → R) →ₗ[R] (G → R)) : HomologyEquivOver d deg T d deg T :=
  ⟨LinearMap.id, LinearMap.id, fun _ => rfl, fun _ => rfl, fun z _ => by simp,
    fun z _ => by simp, fun _ _ h => h, fun _ _ h => h, fun j z _ => by simp⟩

/-- The relation is symmetric, for operators that respect homology. -/
theorem HomologyEquivOver.symm (h : HomologyEquivOver d deg T d' deg' T')
    (hT : ∀ j, RespectsHomology d (T j)) (hT' : ∀ j, RespectsHomology d' (T' j)) :
    HomologyEquivOver d' deg' T' d deg T := by
  obtain ⟨f, g, hf, hg, hgf, hfg, hF, hG, hj⟩ := h
  refine ⟨g, f, hg, hf, hfg, hgf, hG, hF, fun j z hz => ?_⟩
  have hgz : d (g z) = 0 := by rw [← hg, hz, map_zero]
  obtain ⟨a, ha⟩ := hfg z hz
  obtain ⟨b, hb⟩ := hj j (g z) hgz
  obtain ⟨c, hc⟩ := (hT' j).2 a
  obtain ⟨u, hu⟩ := hgf (T j (g z)) ((hT j).1 _ hgz)
  refine ⟨u - g b - g c, ?_⟩
  have e1 : T' j z = f (T j (g z)) - d' b - d' c := by
    rw [hb, hc, ha, map_sub]
    abel
  rw [map_sub, map_sub, hu, e1, map_sub, map_sub, hg, hg]
  abel

/-- The relation is transitive. -/
theorem HomologyEquivOver.trans (h : HomologyEquivOver d deg T d' deg' T')
    (h' : HomologyEquivOver d' deg' T' d'' deg'' T'') :
    HomologyEquivOver d deg T d'' deg'' T'' := by
  obtain ⟨f, g, hf, hg, hgf, hfg, hF, hG, hj⟩ := h
  obtain ⟨f', g', hf', hg', hgf', hfg', hF', hG', hj'⟩ := h'
  refine ⟨f' ∘ₗ f, g ∘ₗ g', fun x => by simp [hf, hf'], fun y => by simp [hg, hg'],
    fun z hz => ?_, fun z hz => ?_, fun γ x hx => hF' γ _ (hF γ x hx),
    fun γ y hy => hG γ _ (hG' γ y hy), fun j z hz => ?_⟩
  · obtain ⟨a, ha⟩ := hgf z hz
    obtain ⟨b, hb⟩ := hgf' (f z) (by rw [← hf, hz, map_zero])
    refine ⟨g b + a, ?_⟩
    rw [map_add, ← hg, hb, ha, map_sub, coe_comp, coe_comp, Function.comp_apply,
      Function.comp_apply]
    abel
  · obtain ⟨a, ha⟩ := hfg' z hz
    obtain ⟨b, hb⟩ := hfg (g' z) (by rw [← hg', hz, map_zero])
    refine ⟨f' b + a, ?_⟩
    rw [map_add, ← hf', hb, ha, map_sub, coe_comp, coe_comp, Function.comp_apply,
      Function.comp_apply]
    abel
  · obtain ⟨a, ha⟩ := hj j z hz
    obtain ⟨b, hb⟩ := hj' j (f z) (by rw [← hf, hz, map_zero])
    refine ⟨f' a + b, ?_⟩
    rw [map_add, ← hf', ha, hb, map_sub, coe_comp, Function.comp_apply, Function.comp_apply]
    abel

/-- **The equivalence of homologies.**  It carries the classes of cycles supported in one degree
exactly onto such classes and intertwines the operators. -/
theorem HomologyEquivOver.exists_linearEquiv (h : HomologyEquivOver d deg T d' deg' T') :
    ∃ Φ : (ker d ⧸ (range d).submoduleOf (ker d)) ≃ₗ[R]
        (ker d' ⧸ (range d').submoduleOf (ker d')),
      (∀ γ c, (∃ z : ker d, SupportedIn deg γ (z : G → R) ∧ Submodule.Quotient.mk z = c) ↔
        ∃ y : ker d', SupportedIn deg' γ (y : G' → R) ∧ Submodule.Quotient.mk y = Φ c) ∧
      ∀ (j : J) (z : ker d) (y : ker d') (hz : d (T j z) = 0) (hy : d' (T' j y) = 0),
        (∀ a, T' j (d' a) ∈ range d') → Φ (Submodule.Quotient.mk z) = Submodule.Quotient.mk y →
          Φ (Submodule.Quotient.mk ⟨T j z, hz⟩) = Submodule.Quotient.mk ⟨T' j y, hy⟩ := by
  obtain ⟨f, g, hf, hg, hgf, hfg, hF, hG, hj⟩ := h
  refine ⟨homologyEquiv d d d' d' f g (fun x hx => by rw [← hf, hx, map_zero])
    (fun a => LinearMap.mem_range.2 ⟨f a, (hf a).symm⟩) (fun y hy => by rw [← hg, hy, map_zero])
    (fun a => LinearMap.mem_range.2 ⟨g a, (hg a).symm⟩) hgf hfg, fun γ c => ⟨?_, ?_⟩, ?_⟩
  · rintro ⟨⟨z, hz⟩, hs, rfl⟩
    exact ⟨⟨f z, by rw [mem_ker, ← hf, hz, map_zero]⟩, hF γ z hs, rfl⟩
  · rintro ⟨⟨y, hy⟩, hs, hyc⟩
    obtain ⟨⟨z, hz⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ c
    refine ⟨⟨g y, by rw [mem_ker, ← hg, hy, map_zero]⟩, hG γ y hs, ?_⟩
    rw [Submodule.Quotient.eq]
    have hfz : d' (f z) = 0 := by rw [← hf, hz, map_zero]
    have hyc1 : (Submodule.Quotient.mk ⟨y, hy⟩ : ker d' ⧸ (range d').submoduleOf (ker d')) =
        Submodule.Quotient.mk ⟨f z, hfz⟩ := hyc
    have hyc' : y - f z ∈ range d' :=
      (Submodule.Quotient.eq ((range d').submoduleOf (ker d'))).1 hyc1
    obtain ⟨a, ha⟩ := hyc'
    obtain ⟨b, hb⟩ := hgf z hz
    refine ⟨g a + b, ?_⟩
    show d (g a + b) = g y - z
    rw [map_add, ← hg, ha, hb, map_sub]
    abel
  · rintro j ⟨z, hz⟩ ⟨y, hy⟩ hz' hy' hR hzy
    have hfz : d' (f z) = 0 := by rw [← hf, hz, map_zero]
    have hzy1 : (Submodule.Quotient.mk ⟨f z, hfz⟩ : ker d' ⧸ (range d').submoduleOf (ker d')) =
        Submodule.Quotient.mk ⟨y, hy⟩ := hzy
    show (Submodule.Quotient.mk ⟨f (T j z), by rw [LinearMap.mem_ker, ← hf, hz', map_zero]⟩ :
      ker d' ⧸ (range d').submoduleOf (ker d')) = Submodule.Quotient.mk ⟨T' j y, hy'⟩
    rw [Submodule.Quotient.eq]
    show f (T j z) - T' j y ∈ range d'
    have e : f z - y ∈ range d' :=
      (Submodule.Quotient.eq ((range d').submoduleOf (ker d'))).1 hzy1
    obtain ⟨a, ha⟩ := e
    have h1 := hR a
    rw [ha, map_sub] at h1
    have h2 := add_mem (hj j z hz) h1
    rwa [sub_add_sub_cancel] at h2

/-- **Renaming the generators.**  A bijection of the generators with unit factors that preserves
the degrees and carries the matrices of the differential and of the operators into each other
gives an equivalence. -/
theorem homologyEquivOver_scale [Fintype G] [Fintype G'] (A : Matrix G G R) (B : Matrix G' G' R)
    (T : J → Matrix G G R) (T' : J → Matrix G' G' R) (β : G' ≃ G) (s : G' → Rˣ)
    (hA : ∀ x y, A (β x) (β y) * (s y : R) = (s x : R) * B x y)
    (hT : ∀ j x y, T j (β x) (β y) * (s y : R) = (s x : R) * T' j x y)
    (deg : G → ι) (deg' : G' → ι) (hdeg : ∀ x, deg (β x) = deg' x) :
    HomologyEquivOver A.vecMulLinear deg (fun j => (T j).vecMulLinear) B.vecMulLinear deg'
      (fun j => (T' j).vecMulLinear) := by
  have key : ∀ (M : Matrix G G R) (N : Matrix G' G' R),
      (∀ x y, M (β x) (β y) * (s y : R) = (s x : R) * N x y) →
      ∀ x, scaleEquiv β s (M.vecMulLinear x) = N.vecMulLinear (scaleEquiv β s x) := by
    intro M N hMN x
    funext y
    simp only [scaleEquiv_apply, Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct]
    rw [← Equiv.sum_comp β, Finset.sum_mul]
    exact Finset.sum_congr rfl fun u _ => by rw [mul_assoc, hMN u y, ← mul_assoc]
  refine ⟨(scaleEquiv β s).toLinearMap, (scaleEquiv β s).symm.toLinearMap, key A B hA,
    fun y => ?_, fun z _ => by simp, fun z _ => ?_, fun γ x hx g hg => ?_,
    fun γ y hy g hg => ?_, fun j z _ => ?_⟩
  · apply (scaleEquiv β s).injective
    rw [LinearEquiv.coe_coe, key A B hA, LinearEquiv.apply_symm_apply,
      LinearEquiv.apply_symm_apply]
  · rw [LinearEquiv.coe_coe, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, sub_self]
    exact zero_mem _
  · rw [← hdeg]
    exact hx _ (left_ne_zero_of_mul hg)
  · have h := hy _ (left_ne_zero_of_mul hg)
    rwa [← hdeg, Equiv.apply_symm_apply] at h
  · rw [LinearEquiv.coe_coe, key (T j) (T' j) (hT j), sub_self]
    exact zero_mem _

end Cancellation
