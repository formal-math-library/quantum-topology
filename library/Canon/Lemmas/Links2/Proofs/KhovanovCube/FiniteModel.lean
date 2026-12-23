/-
Finite models of cube complexes.
-/
import Canon.Lemmas.Links2.Proofs.KhovanovCube.Hom
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.Finiteness.Basic

/-!
# Finite models of cube complexes

The modules at the vertices of a cubically filtered complex may have any dimension.  If the homology
of every vertex has finite dimension, the complex has a finite-dimensional subcomplex with the same
homology at the vertices and the same total homology.  It is built vertex by vertex, from the
components of the differential that come from the smaller vertices and from a contraction of the
vertex onto its homology.

## Main statement

* `Published2.Links.KhovanovCube.exists_finite_model`: such a subcomplex, for a complex that has the
  reduced Khovanov complex as its first page.
-/

open FloerAnalysis HeegaardFloer Submodule

namespace Published2.Links.KhovanovCube

/-- An element `a` of square zero with a quasi-inverse has one that is a quasi-inverse in both
directions and has square zero. -/
theorem exists_quasiInverse {R : Type*} [Ring R] {a b : R} (ha : a * a = 0) (hb : a * b * a = a) :
    ∃ c, a * c * a = a ∧ c * a * c = c ∧ c * c = 0 := by
  rw [mul_assoc] at hb
  have hb' : ∀ x, a * (b * (a * x)) = a * x := fun x => by rw [← mul_assoc b, ← mul_assoc a, hb]
  refine ⟨b * a * b - b * a * b * b * a, ?_, ?_, ?_⟩ <;>
    simp only [mul_sub, sub_mul, mul_assoc, hb, hb', ha, mul_zero, sub_zero, sub_self]

section Single

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] {δ h : V →ₗ[ZMod 2] V}

/-- A differential over a field has a contraction onto its homology. -/
theorem exists_contraction (hδ : δ ∘ₗ δ = 0) : ∃ h : V →ₗ[ZMod 2] V,
    (∀ x, δ (h (δ x)) = δ x) ∧ (∀ x, h (δ (h x)) = h x) ∧ ∀ x, h (h x) = 0 := by
  obtain ⟨σ, hσ⟩ :=
    δ.rangeRestrict.exists_rightInverse_of_surjective (LinearMap.range_rangeRestrict δ)
  obtain ⟨b, hb⟩ := LinearMap.exists_extend σ
  have h1 : ∀ x, δ (b (δ x)) = δ x := fun x => by
    have h2 : b (δ x) = σ ⟨δ x, x, rfl⟩ := LinearMap.congr_fun hb ⟨δ x, x, rfl⟩
    rw [h2]
    exact congrArg Subtype.val (LinearMap.congr_fun hσ ⟨δ x, x, rfl⟩)
  obtain ⟨c, h2, h3, h4⟩ := exists_quasiInverse (R := Module.End (ZMod 2) V) (a := δ) (b := b) hδ
    (LinearMap.ext h1)
  exact ⟨c, LinearMap.congr_fun h2, LinearMap.congr_fun h3, LinearMap.congr_fun h4⟩

variable (δ h) in
/-- The projection onto the homology that belongs to a contraction. -/
def harmonic : V →ₗ[ZMod 2] V := LinearMap.id - δ ∘ₗ h - h ∘ₗ δ

variable (δ h) in
/-- The subcomplex that a subspace generates together with the homology. -/
def generated (S : Submodule (ZMod 2) V) : Submodule (ZMod 2) V :=
  LinearMap.range (harmonic δ h) ⊔ (map h (S ⊔ map δ S) ⊔ map δ (map h (S ⊔ map δ S)))

/-- The value of the projection. -/
theorem harmonic_apply (x : V) : harmonic δ h x = x - δ (h x) - h (δ x) := rfl

variable (hδ : δ ∘ₗ δ = 0) (h1 : ∀ x, δ (h (δ x)) = δ x) (h2 : ∀ x, h (δ (h x)) = h x)
  (h3 : ∀ x, h (h x) = 0) (S : Submodule (ZMod 2) V)

/-- The subspace is contained in the subcomplex. -/
theorem le_generated : S ≤ generated δ h S := fun x hx => by
  have hx' : x = harmonic δ h x + (h (δ x) + δ (h x)) := by
    rw [harmonic_apply]
    abel
  rw [hx']
  exact add_mem_sup ⟨x, rfl⟩ (add_mem_sup ⟨δ x, mem_sup_right ⟨x, hx, rfl⟩, rfl⟩
    ⟨h x, ⟨x, mem_sup_left hx, rfl⟩, rfl⟩)

include hδ h1 in
/-- The differential preserves the subcomplex. -/
theorem map_generated_le : map δ (generated δ h S) ≤ generated δ h S := by
  have hsq : ∀ x, δ (δ x) = 0 := LinearMap.congr_fun hδ
  rw [generated, Submodule.map_sup, Submodule.map_sup]
  refine sup_le ?_ (sup_le (le_sup_of_le_right le_sup_right) ?_)
  · rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
    rw [harmonic_apply, map_sub, map_sub, hsq, h1, sub_zero, sub_self]
    exact zero_mem _
  · rintro _ ⟨_, ⟨x, -, rfl⟩, rfl⟩
    rw [hsq]
    exact zero_mem _

include h2 h3 in
/-- An element whose boundary lies in the subcomplex differs from one of the subcomplex by a
boundary. -/
theorem sub_mem_generated {x : V} (hx : δ x ∈ generated δ h S) :
    x - δ (h x) ∈ generated δ h S := by
  have hh : map h (generated δ h S) ≤ generated δ h S := by
    rw [generated, Submodule.map_sup, Submodule.map_sup]
    refine sup_le ?_ (sup_le ?_ ?_)
    · rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
      rw [harmonic_apply, map_sub, map_sub, h2, h3, sub_zero, sub_self]
      exact zero_mem _
    · rintro _ ⟨_, ⟨x, -, rfl⟩, rfl⟩
      rw [h3]
      exact zero_mem _
    · rintro _ ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩
      rw [h2]
      exact mem_sup_right (mem_sup_left ⟨x, hx, rfl⟩)
  have hx' : x - δ (h x) = harmonic δ h x + h (δ x) := by
    rw [harmonic_apply]
    abel
  rw [hx']
  exact add_mem (mem_sup_left ⟨x, rfl⟩) (hh ⟨δ x, hx, rfl⟩)

include hδ h1 h2 h3 in
/-- The subcomplex is finite-dimensional if the subspace and the homology are. -/
theorem finite_generated [Module.Finite (ZMod 2) (differentialHomology δ)]
    [Module.Finite (ZMod 2) S] : Module.Finite (ZMod 2) (generated δ h S) := by
  have hsq : ∀ x, δ (δ x) = 0 := LinearMap.congr_fun hδ
  have hker : LinearMap.range (harmonic δ h) ≤ LinearMap.ker δ := by
    rintro _ ⟨x, rfl⟩
    rw [LinearMap.mem_ker, harmonic_apply, map_sub, map_sub, hsq, h1, sub_zero, sub_self]
  have : Module.Finite (ZMod 2) (LinearMap.range (harmonic δ h)) := by
    refine Module.Finite.of_injective (homologyMk δ ∘ₗ inclusion hker)
      ((injective_iff_map_eq_zero _).2 ?_)
    rintro ⟨_, x, rfl⟩ hx
    obtain ⟨w, hw⟩ := homologyMk_eq_zero_iff.1 hx
    change δ w = harmonic δ h x at hw
    refine Subtype.ext (?_ : harmonic δ h x = 0)
    have e1 : harmonic δ h (harmonic δ h x) = harmonic δ h x := by
      rw [harmonic_apply (δ := δ) (h := h) (harmonic δ h x), LinearMap.mem_ker.1 (hker ⟨x, rfl⟩),
        harmonic_apply, map_sub h, map_sub h, h2, h3, sub_self, sub_zero, map_zero, map_zero,
        sub_zero, sub_zero]
    rw [← e1, ← hw, harmonic_apply, h1, hsq, map_zero, sub_zero, sub_self]
  unfold generated
  infer_instance

end Single

variable {n : ℕ}

/-- A cube complex whose vertices have finite-dimensional homology has finite-dimensional subspaces
that the differential preserves and that carry the homology of every vertex. -/
theorem exists_finite_family (C : KhovanovCube.CubeComplex.{0, 0} (ZMod 2) n)
    (hC : ∀ I, Module.Finite (ZMod 2) (C.VertexHomology I)) :
    ∃ F : ∀ I, Submodule (ZMod 2) (C.X I), (∀ I, Module.Finite (ZMod 2) (F I)) ∧
      (∀ I J, map (C.d I J) (F I) ≤ F J) ∧
      ∀ I x, C.d I I x ∈ F I → ∃ y, x - C.d I I y ∈ F I := by
  choose h h1 h2 h3 using fun I => exists_contraction (d_comp_d_self C I)
  let F : ∀ I, Submodule (ZMod 2) (C.X I) := wellFounded_lt.fix fun I ih =>
    generated (C.d I I) (h I) (⨆ J : {J // J < I}, map (C.d J I) (ih J.1 J.2))
  have hF : ∀ I, F I = generated (C.d I I) (h I) (⨆ J : {J // J < I}, map (C.d J I) (F J.1)) :=
    fun I => wellFounded_lt.fix_eq _ I
  refine ⟨F, fun I => ?_, fun I J => ?_, fun I x hx => ⟨h I x, ?_⟩⟩
  · refine wellFounded_lt.induction (C := fun I => Module.Finite (ZMod 2) (F I)) I fun I ih => ?_
    have : ∀ J : {J // J < I}, Module.Finite (ZMod 2) (F J.1) := fun J => ih J.1 J.2
    have : Module.Finite (ZMod 2) (differentialHomology (C.d I I)) := hC I
    rw [hF]
    exact finite_generated (d_comp_d_self C I) (h1 I) (h2 I) (h3 I) _
  · rcases eq_or_ne I J with rfl | hIJ
    · rw [hF]
      exact map_generated_le (d_comp_d_self C I) (h1 I) _
    · by_cases hle : I ≤ J
      · rw [hF J]
        exact (le_iSup (fun K : {K // K < J} => map (C.d K J) (F K.1))
          ⟨I, lt_of_le_of_ne hle hIJ⟩).trans (le_generated _)
      · rw [C.d_eq_zero I J hle, Submodule.map_zero]
        exact bot_le
  · rw [hF] at hx ⊢
    exact sub_mem_generated (h2 I) (h3 I) _ hx

/-- The subcomplex of subspaces that the differential preserves. -/
def subComplex (C : KhovanovCube.CubeComplex.{0, 0} (ZMod 2) n)
    (F : ∀ I, Submodule (ZMod 2) (C.X I)) (hF : ∀ I J, map (C.d I J) (F I) ≤ F J) :
    KhovanovCube.CubeComplex.{0, 0} (ZMod 2) n where
  X I := F I
  d I J := (C.d I J).restrict fun x hx => hF I J ⟨x, hx, rfl⟩
  d_eq_zero I J h := LinearMap.ext fun x =>
    Subtype.ext (LinearMap.congr_fun (C.d_eq_zero I J h) x.1)
  sum_d_comp_d I K := LinearMap.ext fun x => Subtype.ext (by
    have := LinearMap.congr_fun (C.sum_d_comp_d I K) x.1
    rw [LinearMap.sum_apply] at this ⊢
    rw [AddSubmonoidClass.coe_finsetSum]
    exact this)

/-- **Finite models.**  A cube complex with the reduced Khovanov complex as its first page may be
replaced by one with finite-dimensional vertices, the same first page and the same homology. -/
theorem exists_finite_model {D : Diagram.PD} {p : D.Edge}
    {C : KhovanovCube.CubeComplex.{0, 0} (ZMod 2) D.numCrossings}
    (h : KhovanovCube.HasKhovanovPage D p C) :
    ∃ C' : KhovanovCube.CubeComplex.{0, 0} (ZMod 2) D.numCrossings,
      (∀ I, Module.Finite (ZMod 2) (C'.X I)) ∧ KhovanovCube.HasKhovanovPage D p C' ∧
        Nonempty (C'.Homology ≃ₗ[ZMod 2] C.Homology) := by
  have hfin : ∀ I, Module.Finite (ZMod 2) (C.VertexHomology I) := fun I => by
    obtain ⟨ψ, -⟩ := h
    have : Module.Finite (ZMod 2) (ReducedCube.VertexModule (ZMod 2) D p I) :=
      (inferInstance : Module.Finite (ZMod 2)
        ({ℓ : D.Circle I → Bool // ℓ (D.circleOf I p) = false} → ZMod 2))
    exact Module.Finite.equiv (ψ I).symm
  obtain ⟨F, h1, h2, h3⟩ := exists_finite_family C hfin
  have hg : ∀ I J, C.d I J ∘ₗ (F I).subtype = (F J).subtype ∘ₗ (subComplex C F h2).d I J :=
    fun I J => rfl
  have hrel : ∀ I x, C.d I I x ∈ LinearMap.range (F I).subtype →
      ∃ y, x - C.d I I y ∈ LinearMap.range (F I).subtype := by
    simpa only [range_subtype] using h3
  exact ⟨subComplex C F h2, h1, hasKhovanovPage_of_hom hg (fun I => Subtype.val_injective) hrel h,
    ⟨homologyEquivOfHom hg (fun I => Subtype.val_injective) hrel⟩⟩

end Published2.Links.KhovanovCube
