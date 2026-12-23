/-
The periodic domains of a triple as the relations among the classes of its circles.
-/
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Maslov.TripleSignature
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Periodic.DegreeBoundary
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Periodic.IntersectionForm

/-!
# The classes of the circles of a triple

With the classes of circles as functionals on the maps to the circle, the boundaries of triply
periodic domains of a triple with a class of triangles are the integral relations among the
classes of its circles.  So the real relations are spanned by boundaries, the signature of the
triple is minus the Maslov index of the three spans, and a rational triple of classes with sum
zero has a multiple that is a periodic domain, which translates the class.

## Main results

* `FloerTheory.AbsoluteGrading.haveBoundaryRelations_circleClass`: boundaries give all relations.
* `FloerTheory.AbsoluteGrading.isTripleSignature_iff_maslov_systemSpan`: the signature.
* `FloerTheory.AbsoluteGrading.exists_periodicBoundary_of_sum_eq_zero`: multiples of rational
  triples are periodic domains, with translates.
* `FloerTheory.AbsoluteGrading.IsIntersectionForm.sum_apply`: the value of the intersection pairing.
-/

open scoped Manifold ContDiff
open Set Function Module Bruschlinsky HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
  LinearMap.BilinForm Matrix

noncomputable section

namespace FloerTheory.AbsoluteGrading

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ}
  {a b c : Fin d → Circle → S} {z : S}

omit [RiemannSurface S] in
/-- An integral combination of classes of circles is the functional of that combination. -/
theorem sum_smul_circleClass_apply (K : Type*) [Field K] {g : Fin d → Circle → S}
    (hg : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (g i)) (j : Fin d → ℤ) (u : H1 S) :
    (∑ i, (j i : K) • circleClass K (circleMap (hg i))) u =
      ((circleSum g (fun i => (hg i).isEmbedding.continuous) j u : ℤ) : K) := by
  simp [circleSum, LinearMap.sum_apply]

/-- **The intersection pairing through the classes.**  The value of the form on the classes of two
combinations of crossing circles is the sum of the intersection numbers. -/
theorem IsIntersectionForm.sum_apply {K : Type*} [Field K] [CompactSpace S]
    {Q : LinearMap.BilinForm K (H1 S →ₗ[ℤ] K)} (hQ : IsIntersectionForm K Q)
    (hb : IsAttachingFamily b z) (hc : IsAttachingFamily c z) (hbc : IsTransversePair b c)
    (j k : Fin d → ℤ) :
    Q (∑ i, (j i : K) • circleClass K (circleMap (hb.1 i)))
        (∑ i, (k i : K) • circleClass K (circleMap (hc.1 i))) =
      ((∑ i, ∑ l, j i * k l * algebraicIntersection (b i) (c l) : ℤ) : K) := by
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
    Finset.mul_sum, Int.cast_sum, Int.cast_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
  rw [hQ.apply_eq_algebraicIntersection (hb.1 i) (hc.1 l) (hbc i l)]
  ring

variable [Nonempty S] {x y v : SymmetricProductSpace S d}

/-- A relation among the circles that holds on every class of maps is a boundary, with a translate
of any class of triangles. -/
theorem exists_periodicBoundary_of_forall (hT : IsPointedTriple a b c z) (hd : 0 < d)
    (ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y v)
    {ja jb jc : Fin d → ℤ}
    (h : ∀ u, circleSum a (fun i => (hT.2.1.1 i).isEmbedding.continuous) ja u +
      circleSum b (fun i => (hT.2.2.1.1 i).isEmbedding.continuous) jb u +
      circleSum c (fun i => (hT.2.2.2.1.1 i).isEmbedding.continuous) jc u = 0) :
    ∃ P ψ', HasPeriodicBoundary a b c z P ja jb jc ∧ IsTranslatedBy ψ ψ' P :=
  exists_periodicBoundary_translate hT hd ψ (LinearMap.ext fun u => h u)

/-- **Boundaries give all relations** among the classes of the circles of a triple with a class
of triangles. -/
theorem haveBoundaryRelations_circleClass (hT : IsPointedTriple a b c z) (hd : 0 < d)
    (ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y v) :
    HaveBoundaryRelations a b c z (fun i => circleClass ℝ (circleMap (hT.2.1.1 i)))
      (fun i => circleClass ℝ (circleMap (hT.2.2.1.1 i)))
      (fun i => circleClass ℝ (circleMap (hT.2.2.2.1.1 i))) := by
  classical
  refine ⟨fun P ja jb jc hP => LinearMap.ext fun u => ?_, fun r s t hrst => ?_⟩
  · have h := LinearMap.congr_fun (sum_smul_degree_eq_zero hT hP) u
    simp only [LinearMap.add_apply, sum_smul_circleClass_apply, LinearMap.zero_apply] at h ⊢
    rw [← Int.cast_add, ← Int.cast_add]
    exact_mod_cast h
  · obtain ⟨hfin, -, -⟩ := hT.1.finrank_H1
    obtain ⟨n, gen, hgen⟩ := Module.Finite.exists_fin (R := ℤ) (M := H1 S)
    let A : Matrix (Fin n) (Fin d ⊕ Fin d ⊕ Fin d) ℤ := Matrix.of fun k =>
      Sum.elim (fun i => degree (circleMap (hT.2.1.1 i)) (gen k))
        (Sum.elim (fun i => degree (circleMap (hT.2.2.1.1 i)) (gen k))
          fun i => degree (circleMap (hT.2.2.2.1.1 i)) (gen k))
    have hA : A.map (Int.cast : ℤ → ℝ) *ᵥ Sum.elim r (Sum.elim s t) = 0 := funext fun k => by
      have h := LinearMap.congr_fun hrst (gen k)
      simp [LinearMap.sum_apply] at h
      simp [A, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, mul_comm _ (r _), mul_comm _ (s _),
        mul_comm _ (t _), ← add_assoc]
      exact h
    let π : (Fin d ⊕ Fin d ⊕ Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ) × (Fin d → ℝ) :=
      (LinearMap.funLeft ℝ ℝ (Sum.inr ∘ Sum.inl)).prod (LinearMap.funLeft ℝ ℝ (Sum.inr ∘ Sum.inr))
    have hπ : π (Sum.elim r (Sum.elim s t)) = (s, t) := rfl
    rw [← hπ]
    refine (Submodule.span_mono ?_) (Submodule.apply_mem_span_image_of_mem_span π
      (mem_span_intCast_of_mulVec_eq_zero A hA))
    rintro _ ⟨_, ⟨m, hm, rfl⟩, rfl⟩
    obtain ⟨P, ψ', hP, -⟩ := exists_periodicBoundary_of_forall hT hd ψ
      (ja := fun i => m (Sum.inl i)) (jb := fun i => m (Sum.inr (Sum.inl i)))
      (jc := fun i => m (Sum.inr (Sum.inr i))) fun u => by
        have key : circleSum a (fun i => (hT.2.1.1 i).isEmbedding.continuous)
              (fun i => m (Sum.inl i)) +
            circleSum b (fun i => (hT.2.2.1.1 i).isEmbedding.continuous)
              (fun i => m (Sum.inr (Sum.inl i))) +
            circleSum c (fun i => (hT.2.2.2.1.1 i).isEmbedding.continuous)
              (fun i => m (Sum.inr (Sum.inr i))) = 0 := by
          refine LinearMap.ext_on_range hgen fun k => ?_
          have h := congrFun (show A *ᵥ m = 0 from hm) k
          simpa [A, circleSum, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, mul_comm,
            LinearMap.sum_apply, add_assoc] using h
        exact LinearMap.congr_fun key u
    exact ⟨P, _, _, _, hP, rfl⟩

/-- **The signature of a triple** with a class of triangles is minus the Maslov index of the spans
of the classes of its three systems. -/
theorem isTripleSignature_iff_maslov_systemSpan [CompactSpace S]
    [FiniteDimensional ℝ (H1 S →ₗ[ℤ] ℝ)] {Q : LinearMap.BilinForm ℝ (H1 S →ₗ[ℤ] ℝ)}
    (hQ : IsIntersectionForm ℝ Q) (halt : Q.IsAlt) (hT : IsPointedTriple a b c z) (hd : 0 < d)
    (ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y v)
    {σ : ℤ} :
    IsTripleSignature a b c z σ ↔
      σ = -maslovIndexB Q (systemSpan ℝ hT.2.1) (systemSpan ℝ hT.2.2.1)
        (systemSpan ℝ hT.2.2.2.1) := by
  obtain ⟨-, ha, hb, hc, -, -, hbc, -⟩ := id hT
  have hiso : ∀ {g : Fin d → Circle → S} (hg : IsAttachingFamily g z) i j,
      Q (circleClass ℝ (circleMap (hg.1 i))) (circleClass ℝ (circleMap (hg.1 j))) = 0 :=
    fun hg i j => hQ.systemSpan_isotropic hg _ (Submodule.subset_span ⟨i, rfl⟩) _
      (Submodule.subset_span ⟨j, rfl⟩)
  exact isTripleSignature_iff_eq_neg_maslovIndexB hT halt (hiso ha) (hiso hb) (hiso hc)
    (fun i j => hQ.apply_eq_algebraicIntersection (hb.1 i) (hc.1 j) (hbc i j))
    (haveBoundaryRelations_circleClass hT hd ψ)

/-- **A rational triple of classes with sum zero** has a non-zero multiple that is the boundary
of a periodic domain, by which some class of triangles is translated. -/
theorem exists_periodicBoundary_of_sum_eq_zero (hT : IsPointedTriple a b c z) (hd : 0 < d)
    (ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y v)
    {A B C : H1 S →ₗ[ℤ] ℚ} (hA : A ∈ systemSpan ℚ hT.2.1) (hB : B ∈ systemSpan ℚ hT.2.2.1)
    (hC : C ∈ systemSpan ℚ hT.2.2.2.1) (h : A + B + C = 0) :
    ∃ (m : ℤ) (ja jb jc : Fin d → ℤ) (P : S → ℤ), m ≠ 0 ∧
      (m : ℚ) • A = ∑ i, (ja i : ℚ) • circleClass ℚ (circleMap (hT.2.1.1 i)) ∧
      (m : ℚ) • B = ∑ i, (jb i : ℚ) • circleClass ℚ (circleMap (hT.2.2.1.1 i)) ∧
      (m : ℚ) • C = ∑ i, (jc i : ℚ) • circleClass ℚ (circleMap (hT.2.2.2.1.1 i)) ∧
      HasPeriodicBoundary a b c z P ja jb jc ∧ ∃ ψ', IsTranslatedBy ψ ψ' P := by
  obtain ⟨ra, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 hA
  obtain ⟨rb, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 hB
  obtain ⟨rc, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 hC
  obtain ⟨m, hm⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ)
    (Sum.elim ra (Sum.elim rb rc))
  choose k hk using hm
  have hk' : ∀ i, (k i : ℚ) = (m : ℤ) * Sum.elim ra (Sum.elim rb rc) i := fun i => by
    simpa [zsmul_eq_mul] using hk i
  have hscale : ∀ {g : Fin d → Circle → S} (hg : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞
      (g i)) {r : Fin d → ℚ} {j : Fin d → ℤ}, (∀ i, (j i : ℚ) = (m : ℤ) * r i) →
      ((m : ℤ) : ℚ) • ∑ i, r i • circleClass ℚ (circleMap (hg i)) =
        ∑ i, (j i : ℚ) • circleClass ℚ (circleMap (hg i)) := fun hg r j hj => by
    simp [Finset.smul_sum, smul_smul, hj]
  have ea := hscale hT.2.1.1 (fun i => hk' (Sum.inl i))
  have eb := hscale hT.2.2.1.1 (fun i => hk' (Sum.inr (Sum.inl i)))
  have ec := hscale hT.2.2.2.1.1 (fun i => hk' (Sum.inr (Sum.inr i)))
  simp only [Sum.elim_inl, Sum.elim_inr] at ea eb ec
  obtain ⟨P, ψ', hP, hψ'⟩ := exists_periodicBoundary_of_forall hT hd ψ
    (ja := fun i => k (Sum.inl i)) (jb := fun i => k (Sum.inr (Sum.inl i)))
    (jc := fun i => k (Sum.inr (Sum.inr i))) fun u => by
      have h0 := congrArg (fun φ => ((m : ℤ) : ℚ) • φ) h
      simp only [smul_add, smul_zero] at h0
      rw [ea, eb, ec] at h0
      have h' := LinearMap.congr_fun h0 u
      simp only [LinearMap.add_apply, sum_smul_circleClass_apply, LinearMap.zero_apply] at h'
      exact_mod_cast h'
  exact ⟨m, _, _, _, P, nonZeroDivisors.coe_ne_zero m, ea, eb, ec, hP, ψ', hψ'⟩

end FloerTheory.AbsoluteGrading
