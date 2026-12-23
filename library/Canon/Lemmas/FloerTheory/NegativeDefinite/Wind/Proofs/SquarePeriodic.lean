/-
A periodic domain with nonzero square on the triple of a two-handle.
-/
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Periodic.TripleClasses
import Canon.Lemmas.FloerTheory.GradingAgreement.Proofs.Intersection
import Canon.Lemmas.NegativeDefiniteFilling.SpinC.IntersectionSymmetry
import Canon.Lemmas.Surface.FirstCohomologyRank

/-!
# The two-handle has a class of nonzero square

Let the first family of a pointed triple pair nondegenerately with each of the others, and let
all crossings of the second and third families but those of their last circles cancel.  The
circles of the first two families then are a rational basis of the first homology, so a multiple
of the last circle of the third family completes to the boundary of a triply periodic domain.  Its
coefficient at the last circle of the second family is not zero, as the first and third families
are independent, so its square is not zero (Ozsváth and Szabó, Section 9 of *Holomorphic disks
and three-manifold invariants: properties and applications*).

## Main results

* `FloerTheory.NegativeDefinite.finrank_hom_rat_le`: rational functionals are at most the rank.
* `FloerTheory.NegativeDefinite.linearIndependent_circleClass_sum`: the circles of a pair.
* `FloerTheory.NegativeDefinite.exists_periodic_square_ne_zero`: the domain.
-/

open scoped Manifold Matrix
open Set Function Module HeegaardFloer HeegaardFloer.CurveFamily Manifold3 FloerAnalysis
  FloerTheory.AbsoluteGrading Bruschlinsky Matrix

noncomputable section

namespace FloerTheory.NegativeDefinite

/-- Rational functionals on a finitely generated group have at most its rank as dimension. -/
theorem finrank_hom_rat_le {G : Type*} [AddCommGroup G] [Module.Finite ℤ G] :
    FiniteDimensional ℚ (G →ₗ[ℤ] ℚ) ∧ finrank ℚ (G →ₗ[ℤ] ℚ) ≤ finrank ℤ G := by
  obtain ⟨x, hx⟩ := exists_linearIndependent_of_le_finrank (R := ℤ) (M := G) le_rfl
  set E : (G →ₗ[ℤ] ℚ) →ₗ[ℚ] (Fin (finrank ℤ G) → ℚ) :=
    { toFun := fun φ i => φ (x i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hE : Injective E := by
    rw [injective_iff_map_eq_zero]
    intro φ hφ
    refine LinearMap.ext fun y => ?_
    have hq : finrank ℤ (G ⧸ Submodule.span ℤ (range x)) = 0 := by
      have h := Submodule.finrank_quotient_add_finrank (Submodule.span ℤ (range x))
      rw [finrank_span_eq_card hx, Fintype.card_fin] at h
      omega
    obtain ⟨m, hm, hmy⟩ := finrank_eq_zero_iff.1 hq (Submodule.Quotient.mk y)
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at hmy
    obtain ⟨r, hr⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1 hmy
    have h0 : m • φ y = 0 := by
      rw [← map_zsmul, ← hr, map_sum]
      exact Finset.sum_eq_zero fun i _ => by
        rw [map_zsmul, show φ (x i) = 0 from congrFun hφ i, smul_zero]
    exact (smul_eq_zero.1 h0).resolve_left hm
  exact ⟨FiniteDimensional.of_injective E hE,
    (LinearMap.finrank_le_finrank_of_injective hE).trans (finrank_fin_fun ℚ).le⟩

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S]
  {d : ℕ} {a b c : Fin d → Circle → S} {z : S}

omit [CompactSpace S] in
/-- The degrees of the circles of a system on the dual class of one of its circles vanish. -/
theorem degree_dual_system (ha : IsAttachingFamily a z) {i : Fin d} {u : H1 S}
    (hu : IsDualClass (a i) u) (hu0 : degree (circleMap (ha.1 i)) u = 0) (j : Fin d) :
    degree (circleMap (ha.1 j)) u = 0 := by
  rcases eq_or_ne i j with rfl | hij
  · exact hu0
  · have hdis := ha.isCurveFamily.disjoint hij
    rw [hu _ (ha.1 j) fun s t e => absurd ⟨t, e.symm⟩
      (Set.disjoint_left.1 hdis (mem_range_self s))]
    exact algebraicIntersection_eq_zero_of_disjoint hdis

/-- **The circles of two systems with nondegenerate intersection matrix are independent.** -/
theorem linearIndependent_circleClass_sum (ha : IsAttachingFamily a z)
    (hb : IsAttachingFamily b z) (hab : IsTransversePair a b)
    (hdet : (Matrix.of fun i j => algebraicIntersection (a i) (b j)).det ≠ 0) :
    LinearIndependent ℚ (Sum.elim (fun i => circleClass ℚ (circleMap (ha.1 i)))
      fun i => circleClass ℚ (circleMap (hb.1 i))) := by
  classical
  set M : Matrix (Fin d) (Fin d) ℚ :=
    (Matrix.of fun i j => algebraicIntersection (a i) (b j)).map (Int.cast : ℤ → ℚ) with hM
  have hdet' : M.det ≠ 0 := by
    rw [hM, show (Matrix.of fun i j => algebraicIntersection (a i) (b j)).map (Int.cast : ℤ → ℚ) =
      (Int.castRingHom ℚ).mapMatrix (Matrix.of fun i j => algebraicIntersection (a i) (b j)) from
        rfl, ← RingHom.map_det]
    exact Int.cast_ne_zero.2 hdet
  rw [Fintype.linearIndependent_iff]
  intro r hr
  choose ua hua hua0 using fun i => exists_isDualClass (ha.1 i)
  choose ub hub hub0 using fun i => exists_isDualClass (hb.1 i)
  have hb' : M *ᵥ (fun j => r (Sum.inr j)) = 0 := funext fun i => by
    have h := LinearMap.congr_fun hr (ua i)
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, LinearMap.add_apply,
      LinearMap.sum_apply, LinearMap.smul_apply, circleClass_apply, LinearMap.zero_apply,
      degree_dual_system ha (hua i) (hua0 i), hua i _ (hb.1 _) (hab i _), Int.cast_zero,
      smul_eq_mul] at h
    simpa [hM, Matrix.mulVec, dotProduct, mul_comm] using h
  have hr0 : ∀ j, r (Sum.inr j) = 0 := congrFun (eq_zero_of_mulVec_eq_zero hdet' hb')
  have hba := GradingAgreement.isTransversePair_comm hab
  have ha' : (fun j => r (Sum.inl j)) ᵥ* M = 0 := funext fun i => by
    have h := LinearMap.congr_fun hr (ub i)
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, LinearMap.add_apply,
      LinearMap.sum_apply, LinearMap.smul_apply, circleClass_apply, LinearMap.zero_apply,
      hr0, hub i _ (ha.1 _) (hba i _), algebraicIntersection_swap (a _) (b i), Int.cast_neg,
      zero_mul, Finset.sum_const_zero, add_zero, smul_eq_mul, mul_neg,
      Finset.sum_neg_distrib, neg_eq_zero] at h
    simpa [hM, Matrix.vecMul, dotProduct] using h
  rintro (j | j)
  exacts [congrFun (eq_zero_of_vecMul_eq_zero hdet' ha') j, hr0 j]

/-- **A periodic domain with nonzero square.** -/
theorem exists_periodic_square_ne_zero [Nonempty S] {x y v : SymmetricProductSpace S d}
    (hT : IsPointedTriple a b c z)
    (hab : (Matrix.of fun i j => algebraicIntersection (a i) (b j)).det ≠ 0)
    (hac : (Matrix.of fun i j => algebraicIntersection (a i) (c j)).det ≠ 0) {l : Fin d}
    (hbc : ∀ i j, (i ≠ l ∨ j ≠ l) → algebraicIntersection (b i) (c j) = 0)
    (hl : algebraicIntersection (b l) (c l) ≠ 0)
    (ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y v) :
    ∃ P qP, HasIntersectionPairing a b c z P P qP ∧ qP ≠ 0 := by
  classical
  obtain ⟨-, ha, hb, hc, tab, tac, tbc, htri⟩ := id hT
  obtain ⟨hfin, -, hrk⟩ := hT.1.finrank_H1
  obtain ⟨hfd, hle⟩ := finrank_hom_rat_le (G := H1 S)
  have hli := linearIndependent_circleClass_sum ha hb tab hab
  -- the circles of the first two families span
  have htop : systemSpan ℚ ha ⊔ systemSpan ℚ hb = ⊤ := by
    rw [systemSpan, systemSpan, ← Submodule.span_union, ← Sum.elim_range]
    refine Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _) ?_)
    rw [finrank_span_eq_card hli, Fintype.card_sum, Fintype.card_fin]
    have := hrk rfl
    omega
  set C := circleClass ℚ (circleMap (hc.1 l))
  obtain ⟨A, hA, B, hB, hAB⟩ := Submodule.mem_sup.1 (htop.symm ▸ (Submodule.mem_top (x := C)))
  obtain ⟨m, ja, jb, jc, P, hm, -, -, hC, hP, -⟩ := exists_periodicBoundary_of_sum_eq_zero hT
    l.pos ψ (neg_mem hA) (neg_mem hB) (Submodule.subset_span ⟨l, rfl⟩ : C ∈ systemSpan ℚ hc)
    (by rw [← neg_add, hAB, neg_add_cancel])
  -- the coefficient at the last circle of the third family
  obtain ⟨ub, hub, -⟩ := exists_isDualClass (hb.1 l)
  have hjc : m = jc l := by
    have h := LinearMap.congr_fun hC ub
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, C, circleClass_apply, smul_eq_mul,
      hub _ (hc.1 _) (tbc l _)] at h
    rw [Finset.sum_eq_single_of_mem l (Finset.mem_univ _) fun j _ hj => by
      rw [hbc l j (Or.inr hj), Int.cast_zero, mul_zero]] at h
    exact_mod_cast mul_right_cancel₀ (Int.cast_ne_zero.2 hl) h
  -- the coefficient at the last circle of the second family
  obtain ⟨hcon, -, hja, hjb, hjc'⟩ := id hP
  have hb₀ : jb l ≠ 0 := fun h0 => by
    have fa := ha.isCurveFamily
    have fb := hb.isCurveFamily
    have fc := hc.isCurveFamily
    have hba := (GradingAgreement.isTransversePair_comm tab).crosses
    have hca := (GradingAgreement.isTransversePair_comm tac).crosses
    have hcb := (GradingAgreement.isTransversePair_comm tbc).crosses
    have rC : ∀ i, ∑ j, ja j * algebraicIntersection (c i) (a j) +
        ∑ j, jb j * algebraicIntersection (c i) (b j) = 0 := by
      have e : offTriple c a b = offTriple a b c := by
        simp only [offTriple, union_comm (circleSet c), union_assoc]
      refine CurveBalance.boundary_balance fc fa fb hca hcb ?_ (e ▸ hcon) (fun j => ?_) fun j => ?_
      · rw [inter_assoc, inter_comm]; exact htri
      · rw [union_comm (circleSet c)]; exact hja j
      · rw [union_comm (circleSet c)]; exact hjb j
    have h1 : ja ᵥ* (Matrix.of fun i j => algebraicIntersection (a i) (c j)) = 0 :=
      funext fun i => by
      have h := rC i
      have hb' : ∑ j, jb j * algebraicIntersection (c i) (b j) = 0 := by
        refine Finset.sum_eq_zero fun j _ => ?_
        rcases eq_or_ne j l with rfl | hj
        · rw [h0, zero_mul]
        · rw [algebraicIntersection_swap (b j) (c i), hbc j i (Or.inl hj), neg_zero, mul_zero]
      simp only [hb', add_zero, algebraicIntersection_swap (a _) (c i), mul_neg,
        Finset.sum_neg_distrib, neg_eq_zero] at h
      simpa [Matrix.vecMul, dotProduct] using h
    have hja0 := eq_zero_of_vecMul_eq_zero hac h1
    have rB : ∑ j, ja j * algebraicIntersection (b l) (a j) +
        ∑ j, jc j * algebraicIntersection (b l) (c j) = 0 := by
      have e : offTriple b a c = offTriple a b c := by
        simp only [offTriple, union_comm (circleSet b) (circleSet a)]
      refine CurveBalance.boundary_balance fb fa fc hba tbc.crosses ?_ (e ▸ hcon) hja
        (fun j => ?_) l
      · rw [inter_comm (circleSet b)]; exact htri
      · rw [union_comm (circleSet b)]; exact hjc' j
    rw [Finset.sum_eq_zero fun j _ => by rw [congrFun hja0 j, Pi.zero_apply, zero_mul],
      zero_add,
      Finset.sum_eq_single_of_mem l (Finset.mem_univ _) fun j _ hj => by
        rw [hbc l j (Or.inr hj), mul_zero]] at rB
    exact mul_ne_zero (hjc ▸ hm) hl rB
  refine ⟨P, _, ⟨ja, jb, jc, ja, jb, jc, hP, hP, rfl⟩, ?_⟩
  rw [Finset.sum_eq_single_of_mem l (Finset.mem_univ _) fun i _ hi =>
      Finset.sum_eq_zero fun j _ => by rw [hbc i j (Or.inl hi), mul_zero],
    Finset.sum_eq_single_of_mem l (Finset.mem_univ _) fun j _ hj => by
      rw [hbc l j (Or.inr hj), mul_zero]]
  exact mul_ne_zero (mul_ne_zero hb₀ (hjc ▸ hm)) hl

end FloerTheory.NegativeDefinite

end
