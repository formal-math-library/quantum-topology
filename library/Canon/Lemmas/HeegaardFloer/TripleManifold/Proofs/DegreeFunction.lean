/-
Linear functions on the second homology of the four-manifold of a triple as degrees.
-/
import Canon.Lemmas.HeegaardFloer.TripleManifold.Proofs.DomainHomology

/-!
# Linear functions on the second homology as degrees

A linear function on the second homology of the four-manifold of a pointed Heegaard triple is given
by two maps of the surface to the circle: its value at a two-cycle is the sum of the degrees of
these maps along the circles of the second and the third family in the boundary of the cycle.

## Main result

* `FloerAnalysis.TripleManifold.exists_eq_sum_degree`: the two maps.
-/

open Set Topology Function AlgebraicTopology HeegaardFloer Bruschlinsky
open FloerTheory.AbsoluteGrading FloerTheory.CobordismDegree

noncomputable section

namespace FloerAnalysis.TripleManifold

/-- A functional that vanishes on the kernel of a map extends along it, if the image is the kernel
of a map to a group without torsion. -/
private theorem exists_comp_eq_of_range_eq_ker {C W F : Type*} [AddCommGroup C] [AddCommGroup W]
    [AddCommGroup F] [Module.Finite ℤ W] [Module.IsTorsionFree ℤ F] {J : C →ₗ[ℤ] W}
    {T : W →ₗ[ℤ] F} (h : LinearMap.range J = LinearMap.ker T) {ε : C →ₗ[ℤ] ℤ}
    (hε : LinearMap.ker J ≤ LinearMap.ker ε) : ∃ m : W →ₗ[ℤ] ℤ, ∀ x, m (J x) = ε x := by
  obtain ⟨s, hs⟩ := Module.projective_lifting_property T.rangeRestrict LinearMap.id
    T.surjective_rangeRestrict
  let r : W →ₗ[ℤ] LinearMap.range J := (LinearMap.id - s ∘ₗ T.rangeRestrict).codRestrict _
    fun w => by
      rw [h, LinearMap.mem_ker, LinearMap.sub_apply, map_sub, sub_eq_zero]
      exact (congrArg Subtype.val (LinearMap.congr_fun hs (T.rangeRestrict w))).symm
  refine ⟨(LinearMap.ker J).liftQ ε hε ∘ₗ J.quotKerEquivRange.symm ∘ₗ r, fun x => ?_⟩
  have h1 : r (J x) = J.quotKerEquivRange (Submodule.Quotient.mk x) := Subtype.ext (by
    have h2 : T.rangeRestrict (J x) = 0 := Subtype.ext (h.le ⟨x, rfl⟩)
    simp [r, h2])
  simp [h1]

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ}
  {a b c : Fin d → Circle → S} {z : S} {ι : Fin 3 → S → Manifold3.handlebody d} {X : Type}
  [TopologicalSpace X] [T2Space X] [ChartedSpace (EuclideanHalfSpace 4) X] {h : Space ι ≃ₜ X}

/-- **A linear function on the second homology** is given by the degrees of two maps along the
circles of the second and the third family. -/
theorem exists_eq_sum_degree (hT : IsPointedTriple a b c z)
    (hι : ∀ i, IsHandlebodyOf (![a, b, c] i) (ι i)) (ε : H₂ X →+ ℤ) :
    ∃ t t' : C(S, Circle), ∀ {ζ : singularChain X 2} {j : Fin 3 → Fin d → ℤ},
      HasCircleBoundary h (circles hT) ζ j → ε (twoClass ζ) =
        ∑ i, j 1 i * Circle.degree (t.comp (circles hT 1 i)) +
          ∑ i, j 2 i * Circle.degree (t'.comp (circles hT 2 i)) := by
  have := hT.1.compactSpace
  obtain ⟨J, hJ⟩ := exists_linearMap_hasCircleBoundary (h := h) hT hι
  let T : (Fin 3 → Fin d → ℤ) →ₗ[ℤ] (H1 S →ₗ[ℤ] ℤ) :=
    ∑ i, ∑ k, (LinearMap.toSpanSingleton ℤ _ (degree (circles hT i k))) ∘ₗ
      LinearMap.proj k ∘ₗ LinearMap.proj i
  have hTj (j) (w : H1 S) : T j w = ∑ i, ∑ k, j i k * degree (circles hT i k) w := by
    simp [T, LinearMap.sum_apply]
  have h0 {ζ : singularChain X 2} {j : Fin 3 → Fin d → ℤ}
      (hj : HasCircleBoundary h (circles hT) ζ j) (w : H1 S) :
      ∑ i, ∑ k, j i k * degree (circles hT i k) w = 0 := by
    obtain ⟨p, -, -, hp, -⟩ := hj
    have h1 := sum_degree_eq_zero_of_boundary hT.1 (ι := Fin 3 × Fin d)
      (hp.trans (Fintype.sum_prod_type fun x : Fin 3 × Fin d =>
        j x.1 x.2 • loopChain (circles hT x.1 x.2)).symm) w
    rwa [Fintype.sum_prod_type] at h1
  have hJj {ζ : singularChain X 2} {j : Fin 3 → Fin d → ℤ}
      (hj : HasCircleBoundary h (circles hT) ζ j) :
      J ⟨ζ, mem_relativeCycles_empty hj.boundary_eq_zero⟩ = j := (hJ _).unique hT hι hj
  have hJT : LinearMap.range J = LinearMap.ker T := by
    refine le_antisymm ?_ fun j hj => ?_
    · rintro _ ⟨ζ, rfl⟩
      exact LinearMap.ext fun w => (hTj _ w).trans (h0 (hJ ζ) w)
    · obtain ⟨P, hP⟩ := exists_periodicBoundary hT (ja := j 0) (jb := j 1) (jc := j 2)
        (LinearMap.ext fun w => by
          have h1 := (hTj j w).symm.trans (LinearMap.congr_fun hj w)
          rw [Fin.sum_univ_three] at h1
          simp only [LinearMap.add_apply, circleSum, LinearMap.sum_apply, LinearMap.smul_apply,
            smul_eq_mul]
          exact h1)
      obtain ⟨p, u, -, v, -, w, -, -, hζ⟩ := exists_isDomainCycle (h := h) hT hι hP
      exact ⟨_, hJj (hζ.hasCircleBoundary_circles hT hι)⟩
  obtain ⟨m, hm⟩ := exists_comp_eq_of_range_eq_ker hJT
    (ε := (ε.comp (intCycleClass X 2).toAddMonoidHom).toIntLinearMap) fun ζ hζ => by
      have h1 : HasCircleBoundary h (circles hT) (0 : singularChain X 2) 0 :=
        ⟨0, 0, 0, by simp, by simp, by simp, by simp⟩
      have h2 : intCycleClass X 2 ζ = intCycleClass X 2 0 := by
        rw [intCycleClass_apply, intCycleClass_apply]
        exact (twoClass_eq_iff hT hι (hJ ζ) h1).2 hζ
      exact (congrArg ε (h2.trans (map_zero _))).trans (map_zero ε)
  choose v hv using fun i => exists_dual_maps (isAttachingFamily hT i)
  let W (i : Fin 3) : H1 S := ∑ k, m (Pi.single i (Pi.single k 1)) • cls (v i k)
  have hW (i k) : degree (circles hT i k) (W i) = m (Pi.single i (Pi.single k 1)) := by
    have h1 (k') : Circle.degree ((v i k').comp (circles hT i k)) = if k' = k then 1 else 0 :=
      hv i k' k
    simp [W, degree_cls, h1]
  obtain ⟨t, ht⟩ := cls_surjective (W 1 - W 0)
  obtain ⟨t', ht'⟩ := cls_surjective (W 2 - W 0)
  refine ⟨t, t', fun {ζ j} hj => ?_⟩
  have h1 := hm ⟨ζ, mem_relativeCycles_empty hj.boundary_eq_zero⟩
  have h2 : j = ∑ i, ∑ k, j i k • Pi.single i (Pi.single k 1) := by
    ext i k
    simp [Finset.sum_apply, Pi.single_apply, ite_apply, -zsmul_eq_mul]
  have h3 : m j = ∑ i, ∑ k, j i k * degree (circles hT i k) (W i) := by
    conv_lhs => rw [h2]
    simp only [map_sum, map_smul, hW, smul_eq_mul]
  have h4 := h0 hj (W 0)
  rw [hJj hj, h3] at h1
  simp only [← degree_cls, ht, ht', map_sub, mul_sub, Finset.sum_sub_distrib]
  rw [Fin.sum_univ_three] at h1 h4
  have h5 : ε (intCycleClass X 2 ⟨ζ, mem_relativeCycles_empty hj.boundary_eq_zero⟩) =
      ε (twoClass ζ) := by rw [intCycleClass_apply]
  exact h5.symm.trans (h1.symm.trans (by linarith))

end FloerAnalysis.TripleManifold
