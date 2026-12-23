/-
The homology of the hat complex is the sum of its bigraded parts.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.GradingTransfer
import Mathlib.Algebra.DirectSum.Module

/-!
# The bigraded parts of the homology of the hat complex

The differential of the hat complex of a link lowers the Maslov grading by one and keeps the
Alexander multi-grading.  So the homology of the complex, the cycles modulo the boundaries, is the
direct sum of its parts in all bidegrees.

## Main results

* `HeegaardFloer.exists_bigradedHomology_equiv`: the homology of a bigraded complex.
* `HeegaardFloer.exists_hatLinkHomology_equiv`: the homology of the hat complex.
-/

open scoped Manifold ContDiff DirectSum

open FloerAnalysis FloerAnalysis.MinusLaws

noncomputable section

namespace HeegaardFloer

section Bigraded

variable {G : Type*} {l : ℕ} {M : G → ℤ} {A : G → Fin l → ℚ}
  {δ : (G →₀ ZMod 2) →ₗ[ZMod 2] (G →₀ ZMod 2)}

open Classical in
/-- **The homology of a bigraded complex is the direct sum of its parts** in all bidegrees. -/
theorem exists_bigradedHomology_equiv
    (hδ : ∀ x y, δ (Finsupp.single x 1) y ≠ 0 → M y = M x - 1 ∧ A y = A x) :
    ∃ E : (⨁ p : ℤ × (Fin l → ℚ), bigradedHomology δ M A p.1 p.2) ≃ₗ[ZMod 2]
        differentialHomology δ,
      ∀ (p : ℤ × (Fin l → ℚ)) (c : ↥(bigradedPiece M A p.1 p.2 ⊓ LinearMap.ker δ)),
        E (DirectSum.lof (ZMod 2) _ (fun p => bigradedHomology δ M A p.1 p.2) p
          (Submodule.Quotient.mk c)) = homologyMk δ ⟨c, c.2.2⟩ := by
  let ι (p : ℤ × (Fin l → ℚ)) : bigradedHomology δ M A p.1 p.2 →ₗ[ZMod 2] differentialHomology δ :=
    Submodule.mapQ _ _ (Submodule.inclusion inf_le_right) fun c hc => LinearMap.map_le_range hc
  have hcyc (p : ℤ × (Fin l → ℚ)) (c : LinearMap.ker δ) :
      δ (c.1.filter fun x => M x = p.1 ∧ A x = p.2) = 0 := by
    have h := map_filter_bidegree hδ c.1 (p.1 - 1) p.2
    rw [sub_add_cancel] at h
    rw [h, show δ c = 0 from c.2, Finsupp.filter_zero]
  let π (p : ℤ × (Fin l → ℚ)) : differentialHomology δ →ₗ[ZMod 2] bigradedHomology δ M A p.1 p.2 :=
    Submodule.mapQ _ _
      { toFun := fun c => ⟨_, filter_mem_bigradedPiece c.1 p.1 p.2, hcyc p c⟩
        map_add' := fun c c' => Subtype.ext (Finsupp.filter_add ..)
        map_smul' := fun t c => Subtype.ext (Finsupp.filter_smul ..) } fun c ⟨u, hu⟩ =>
      ⟨_, filter_mem_bigradedPiece u (p.1 + 1) p.2, (map_filter_bidegree hδ u p.1 p.2).trans
        (congrArg _ hu)⟩
  have hπ (p : ℤ × (Fin l → ℚ)) :
      π p ∘ₗ DirectSum.toModule (ZMod 2) _ _ ι = DirectSum.component (ZMod 2) _ _ p := by
    refine DirectSum.linearMap_ext _ fun i => LinearMap.ext fun c => ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, DirectSum.toModule_lof]
    obtain rfl | hip := eq_or_ne i p
    · rw [DirectSum.component.lof_self]
      obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ c
      exact congrArg Submodule.Quotient.mk (Subtype.ext (filter_eq_of_mem_bigradedPiece c.2.1))
    · rw [DirectSum.component.of, dif_neg hip]
      obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ c
      refine congrArg Submodule.Quotient.mk (Subtype.ext ((Finsupp.filter_eq_zero_iff _ _).2
        fun x hx => ?_))
      by_contra h0
      have h1 := (Finsupp.mem_supported _ _).1 c.2.1 (Finsupp.mem_support_iff.2 h0)
      exact hip (Prod.ext (h1.1.symm.trans hx.1) (h1.2.symm.trans hx.2))
  refine ⟨LinearEquiv.ofBijective (DirectSum.toModule (ZMod 2) _ _ ι) ⟨?_, ?_⟩, fun p c => ?_⟩
  · refine (injective_iff_map_eq_zero _).2 fun v hv => DFinsupp.ext fun p => ?_
    have h := LinearMap.congr_fun (hπ p) v
    rw [LinearMap.comp_apply, hv, map_zero] at h
    exact h.symm
  · intro c
    obtain ⟨z, rfl⟩ := homologyMk_surjective δ c
    refine ⟨∑ p ∈ z.1.support.image fun x => (M x, A x), DirectSum.lof (ZMod 2) _ _ p
      (π p (homologyMk δ z)), ?_⟩
    rw [map_sum]
    simp only [DirectSum.toModule_lof]
    refine (map_sum (homologyMk δ) (fun p => ⟨_, hcyc p z⟩) _).symm.trans
      (congrArg _ (Subtype.ext (Finsupp.ext fun x => ?_)))
    rw [AddSubmonoidClass.coe_finsetSum, Finsupp.finsetSum_apply]
    simp only [Finsupp.filter_apply]
    by_cases hx : z.1 x = 0
    · simp [hx]
    · rw [Finset.sum_eq_single (M x, A x) (fun p _ hp => if_neg fun e => hp (Prod.ext e.1.symm
        e.2.symm)) (fun hm => absurd (Finset.mem_image_of_mem _ (Finsupp.mem_support_iff.2 hx)) hm),
        if_pos ⟨rfl, rfl⟩]
  · exact DirectSum.toModule_lof ..

end Bigraded

section Model

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d l r : ℕ}
  {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]
  {q : (Fin d → S) → X} {a b : Fin d → Set S} {w z : Fin l → S}
  {J : ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
  {comp : Fin l → Fin r} {M : ↥(torus.model q a ∩ torus.model q b) → ℤ}
  {A : ↥(torus.model q a ∩ torus.model q b) → Fin r → ℚ}

/-- The differential of the hat complex lowers the Maslov grading by one and keeps the Alexander
multi-grading. -/
theorem IsGrading.of_hatFloerDifferential_ne_zero (h : IsGrading.model q a b w z J comp M A)
    {x y : ↥(torus.model q a ∩ torus.model q b)}
    (hxy : hatFloerDifferential q a b w z J (Finsupp.single x 1) y ≠ 0) :
    M y = M x - 1 ∧ A y = A x := by
  rw [hatFloerDifferential, Finsupp.linearCombination_single, one_smul] at hxy
  obtain ⟨φ, hφ, ⟨-, hp⟩, -⟩ := HatDifferential.exists_class_of_diskCount_ne_zero fun h0 =>
    hxy (finsum_induction (fun f : _ →₀ ZMod 2 => f y = 0) rfl
      (fun f g hf hg => by rw [Finsupp.add_apply, hf, hg, add_zero]) fun y' => by
        obtain rfl | hy := eq_or_ne y' y
        · exact Finsupp.single_eq_same.trans h0
        · exact Finsupp.single_eq_of_ne hy.symm)
  have h1 := h.1 x y φ 1 (fun _ => 0) hφ fun i => ((hp i).1 0).2 rfl
  refine ⟨by simp only [maslovDifference, Finset.sum_const_zero] at h1; omega, funext fun j => ?_⟩
  have h2 := h.2.1 x y φ j (fun _ => 0) (fun _ => 0) (fun i _ => ((hp i).1 0).2 rfl)
    fun i _ => ((hp i).2 0).2 rfl
  simp only [alexanderDifference, Int.cast_zero, sub_self, Finset.sum_const_zero] at h2
  exact (sub_eq_zero.1 h2).symm

end Model

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d l r : ℕ} {a b : Fin d → Set S} {w z : Fin l → S}
  {J : ℝ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
  {comp : Fin l → Fin r} {M : ↥(torus a ∩ torus b) → ℤ} {A : ↥(torus a ∩ torus b) → Fin r → ℚ}

open Classical in
/-- **The homology of the hat complex is the direct sum of its parts** in all bidegrees. -/
theorem exists_hatLinkHomology_equiv (h : IsGrading a b w z J comp M A) :
    ∃ E : (⨁ p : ℤ × (Fin r → ℚ), hatLinkHomology a b w z J h p.1 p.2) ≃ₗ[ZMod 2]
        differentialHomology (hatFloerDifferential SymmetricProductSpace.mk a b w z J),
      ∀ (p : ℤ × (Fin r → ℚ)) (c : ↥(bigradedPiece M A p.1 p.2 ⊓
          LinearMap.ker (hatFloerDifferential SymmetricProductSpace.mk a b w z J))),
        E (DirectSum.lof (ZMod 2) _ (fun p => hatLinkHomology a b w z J h p.1 p.2) p
          (Submodule.Quotient.mk c)) = homologyMk
            (hatFloerDifferential SymmetricProductSpace.mk a b w z J) ⟨c.1, c.2.2⟩ :=
  exists_bigradedHomology_equiv fun _ _ => IsGrading.of_hatFloerDifferential_ne_zero h

end HeegaardFloer
