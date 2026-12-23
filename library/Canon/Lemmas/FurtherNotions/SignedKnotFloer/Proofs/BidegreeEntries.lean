/-
Lemmas only: the groups of the bidegrees under a bijection of the generators, and for two systems of
orientations.
-/
import Canon.Lemmas.FloerApplications.Signs.Marked.Proofs.SystemChange
import Canon.Lemmas.FurtherNotions.SignedKnotFloer.HomogeneousMap
import Canon.Lemmas.FurtherNotions.SignedKnotFloer.Proofs.Bidegrees

/-!
# The groups of the bidegrees and the entries of the signed count

The signed count of the rigid discs that meet neither kind of points lowers the degree by one and
keeps the level.  So a bijection of the generators of two diagrams that keeps the pairs and carries
the signed counts to themselves, up to signs of the generators, gives isomorphic groups of all
pairs.  Two systems of orientations on a rigid diagram are an example.

## Main results

* `FurtherNotions.SignedKnotFloer.IsBigrading.blockedDifferential_single_mem`: the bidegree of the
  signed count.
* `FurtherNotions.SignedKnotFloer.nonempty_bidegreeGroup_addEquiv_of_entries`: counts that agree up to
  signs.
* `FurtherNotions.SignedKnotFloer.nonempty_bidegreeGroup_addEquiv_system`: independence of the system.
-/

open Set HeegaardFloer FloerAnalysis FloerAnalysis.BP FarFloer FarFloer.Signs Finsupp
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.SignedKnotFloer

section Diagram

variable {D : PointedDiagram} {z : Finset D.Surface} {N : D.Generator → ℤ × ℤ}

/-- A class of index one that meets neither kind of points lowers the degree by one and keeps the
level. -/
theorem IsBigrading.eq_sub_of_isBlockedClass (hN : IsBigrading D z N) {x y : D.Generator}
    {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
      (x : SymmetricProductSpace D.Surface D.d) y} (hφ : IsBlockedClass D z x y φ) :
    N y = N x - (1, 0) := by
  obtain ⟨μ, hμ, -⟩ := DiagramClasses.existsUnique_hasClassMaslovIndex D.isCurveFamily_lower
    D.isCurveFamily_upper D.crosses φ
  obtain rfl := hφ.1 μ hμ
  have h₁ := hN.degree x y 1 ⟨φ, 1, fun _ => 0, hμ, fun i => (hφ.2.1 i 0).2 rfl, by
    simp [maslovDifference]⟩
  have h₂ := hN.level x y φ 0 0 (fun i => (hφ.2.1 i 0).2 rfl) fun p hp => (hφ.2.2 p hp 0).2 rfl
  ext
  · simp only [Prod.fst_sub]
    omega
  · simp only [Prod.snd_sub, sub_zero]
    simpa using (sub_eq_zero.1 (by simpa using h₂)).symm

/-- **The signed count** of the rigid discs that meet neither kind of points lowers the degree by
one and keeps the level. -/
theorem IsBigrading.blockedDifferential_single_mem (hN : IsBigrading D z N)
    {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))}
    (o : CoherentOrientation 𝒥 (torus (range ∘ D.lower)) (torus (range ∘ D.upper)))
    (J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))
    (x : D.Generator) :
    blockedDifferential z o J (single x 1) ∈ supported ℤ ℤ {y | N y = N x - (1, 0)} := by
  intro y hy
  rw [Finset.mem_coe, mem_support_iff, blockedDifferential_single_apply] at hy
  by_contra hne
  exact hy (finsum_eq_zero_of_forall_eq_zero fun φ =>
    if_neg fun hφ => hne (hN.eq_sub_of_isBlockedClass hφ))

end Diagram

section Entries

variable {P Q : MarkedDiagram}
  {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin P.1.d → ℂ) (SymmetricProductSpace P.1.Surface P.1.d))}
  {𝒥' : Set (EndomorphismPath 𝓘(ℝ, Fin Q.1.d → ℂ) (SymmetricProductSpace Q.1.Surface Q.1.d))}
  {o : CoherentOrientation 𝒥 (torus (range ∘ P.1.lower)) (torus (range ∘ P.1.upper))}
  {o' : CoherentOrientation 𝒥' (torus (range ∘ Q.1.lower)) (torus (range ∘ Q.1.upper))}
  {J : EndomorphismPath 𝓘(ℝ, Fin P.1.d → ℂ) (SymmetricProductSpace P.1.Surface P.1.d)}
  {J' : EndomorphismPath 𝓘(ℝ, Fin Q.1.d → ℂ) (SymmetricProductSpace Q.1.Surface Q.1.d)}
  {N : P.1.Generator → ℤ × ℤ} {N' : Q.1.Generator → ℤ × ℤ}

/-- **Counts that agree up to signs.**  A bijection of the generators that keeps the pairs and
carries the signed counts to themselves times signs of the generators gives isomorphic groups of all
pairs. -/
theorem nonempty_bidegreeGroup_addEquiv_of_entries (hN : IsBigrading P.1 P.2 N)
    (hN' : IsBigrading Q.1 Q.2 N') (e : P.1.Generator ≃ Q.1.Generator) (s : P.1.Generator → ℤˣ)
    (he : ∀ x, N' (e x) = N x)
    (hcount : ∀ x y, o'.signedCount J' (e x) (e y) (IsBlockedClass Q.1 Q.2 (e x) (e y)) =
      (s x * s y : ℤˣ) * o.signedCount J x y (IsBlockedClass P.1 P.2 x y)) (b : ℤ × ℤ) :
    Nonempty (bidegreeGroup P.1 P.2 o J N b ≃+ bidegreeGroup Q.1 Q.2 o' J' N' b) := by
  let f : (P.1.Generator →₀ ℤ) ≃ₗ[ℤ] (Q.1.Generator →₀ ℤ) :=
    Finsupp.basisSingleOne.equiv (Finsupp.basisSingleOne.unitsSMul fun y => s (e.symm y)) e
  have hf : ∀ x, f (single x 1) = (s x : ℤ) • single (e x) 1 := fun x => by
    have h := Finsupp.basisSingleOne.equiv_apply x
      (Finsupp.basisSingleOne.unitsSMul fun y => s (e.symm y)) e
    simpa [Units.smul_def, Module.Basis.unitsSMul_apply] using h
  have happ : ∀ v y, f v (e y) = s y * v y := fun v y => by
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add p q hp hq => simp only [map_add, Finsupp.add_apply, hp, hq, mul_add]
    | single x a =>
      rw [← smul_single_one x a, map_smul, hf]
      rcases eq_or_ne x y with rfl | h
      · simp [mul_comm]
      · simp [h]
  have hcomm : f.toLinearMap ∘ₗ blockedDifferential P.2 o J =
      blockedDifferential Q.2 o' J' ∘ₗ f.toLinearMap := by
    refine lhom_ext' fun x => LinearMap.ext_ring (Finsupp.ext fun y' => ?_)
    obtain ⟨y, rfl⟩ := e.surjective y'
    simp only [LinearMap.comp_apply, lsingle_apply, LinearEquiv.coe_coe]
    rw [happ, hf, map_smul, Finsupp.smul_apply, blockedDifferential_single_apply,
      blockedDifferential_single_apply, hcount, smul_eq_mul, Units.val_mul, mul_assoc,
      ← mul_assoc (s x : ℤ), ← Units.val_mul, Int.units_mul_self, Units.val_one, one_mul]
  have hc := LinearMap.congr_fun hcomm
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at hc
  obtain ⟨h⟩ := nonempty_supportedHomology_linearEquiv_of_homogeneous
    (hN.blockedDifferential_single_mem o J) (hN'.blockedDifferential_single_mem o' J') (c := 0)
    (f := f.toLinearMap) (fun x => by
      rw [LinearEquiv.coe_coe, hf]
      exact Submodule.smul_mem _ _ (single_mem_supported ℤ _ (by simp [he])))
    hcomm (fun a _ ⟨u, hu⟩ => ⟨f.symm u, f.injective ((hc _).trans (by simpa using hu))⟩)
    (fun c hcc => ⟨f.symm c, f.injective ((hc _).trans (by simpa using hcc)), by simp⟩) b
  rw [add_zero] at h
  exact ⟨h.toAddEquiv⟩

end Entries

/-- **The system does not matter** on a rigid diagram. -/
theorem nonempty_bidegreeGroup_addEquiv_system {P : MarkedDiagram} (hR : IsRigid P.1 P.2)
    {A : AnalyticData P.1}
    (o o' : CoherentOrientation {J | A.IsPath J} (torus (range ∘ P.1.lower))
      (torus (range ∘ P.1.upper)))
    (J : EndomorphismPath 𝓘(ℝ, Fin P.1.d → ℂ) (SymmetricProductSpace P.1.Surface P.1.d))
    {N : P.1.Generator → ℤ × ℤ} (hN : IsBigrading P.1 P.2 N) (b : ℤ × ℤ) :
    Nonempty (bidegreeGroup P.1 P.2 o J N b ≃+ bidegreeGroup P.1 P.2 o' J N b) := by
  obtain ⟨s, hs⟩ := exists_signs_signedCount_eq o o' hR
  exact nonempty_bidegreeGroup_addEquiv_of_entries hN hN (Equiv.refl _) s (fun _ => rfl) (hs J) b

end FurtherNotions.SignedKnotFloer

end
