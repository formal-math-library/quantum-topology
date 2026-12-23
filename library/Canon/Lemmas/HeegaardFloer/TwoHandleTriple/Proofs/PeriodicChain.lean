/-
Triply periodic domains are the two-chains of the surface bounded by the circles.
-/
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Periodic.NullBoundary
import Canon.Lemmas.HeegaardFloer.TwoHandleTriple.Proofs.JumpChain

/-!
# Triply periodic domains as two-chains

For a pointed triple on a closed Riemann surface the triply periodic domains are the multiplicities
of the singular two-chains of the surface whose boundary is a combination of circles of the three
families and which have multiplicity zero at the basepoint.

## Main results

* `FloerAnalysis.isTriplyPeriodicDomain_iff_exists_twoChain`: the statement above.
-/

open AlgebraicTopology FloerTheory.NegativeDefinite HeegaardFloer Manifold Set Topology
open scoped Manifold

noncomputable section

namespace FloerAnalysis

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ}

/-- The boundary of a domain depends only on its values off the circles. -/
theorem hasPeriodicBoundary_of_eqOn {a b c : Fin d → Circle → S} {z : S} {P Q : S → ℤ}
    {ja jb jc : Fin d → ℤ} (hG : IsArrangement (Sum.elim (Sum.elim a b) c))
    (hQ : HasPeriodicBoundary a b c z Q ja jb jc)
    (hl : ∀ p ∉ ⋃ i, range (Sum.elim (Sum.elim a b) c i), ∀ᶠ z in 𝓝 p, Q z = Q p)
    (h : EqOn P Q (offTriple a b c)) (hz : P z = 0) : HasPeriodicBoundary a b c z P ja jb jc := by
  have key (k θ) (hk : ∀ k', k' ≠ k → Sum.elim (Sum.elim a b) c k (Circle.exp θ) ∉
      range (Sum.elim (Sum.elim a b) c k')) :
      HasJump P (Sum.elim (Sum.elim a b) c k) θ (Sum.elim (Sum.elim ja jb) jc k) := by
    obtain ⟨-, -, -, hoff⟩ := hG.exists_jump hl k (θ := θ) (by
      rintro ⟨i, j, hij, hi, hj⟩
      by_cases hik : i = k
      exacts [hk j (fun e => hij (hik.trans e.symm)) hj, hk i hik hi])
    filter_upwards [hasJump_triple hQ k θ hk, hoff] with ε h1 h2
    rw [h (notMem_iUnion_triple_iff.1 h2.1), h (notMem_iUnion_triple_iff.1 h2.2), h1]
  refine ⟨fun x hx y hy => by rw [h hx, h (connectedComponentIn_subset _ _ hy), hQ.1 x hx y hy], hz,
    fun i => ?_, fun i => ?_, fun i => ?_⟩
  · refine FloerTheory.AbsoluteGrading.hasCircleJump_of_forall_hasJump fun θ hθ =>
      key (.inl (.inl i)) θ ?_
    rintro ((j | j) | j) hj hm
    exacts [hθ (.inr (mem_iUnion₂.2 ⟨j, fun e => hj (by rw [e]), hm⟩)),
      hθ (.inl (.inl (mem_iUnion.2 ⟨j, hm⟩))), hθ (.inl (.inr (mem_iUnion.2 ⟨j, hm⟩)))]
  · refine FloerTheory.AbsoluteGrading.hasCircleJump_of_forall_hasJump fun θ hθ =>
      key (.inl (.inr i)) θ ?_
    rintro ((j | j) | j) hj hm
    exacts [hθ (.inl (.inl (mem_iUnion.2 ⟨j, hm⟩))),
      hθ (.inr (mem_iUnion₂.2 ⟨j, fun e => hj (by rw [e]), hm⟩)),
      hθ (.inl (.inr (mem_iUnion.2 ⟨j, hm⟩)))]
  · refine FloerTheory.AbsoluteGrading.hasCircleJump_of_forall_hasJump fun θ hθ =>
      key (.inr i) θ ?_
    rintro ((j | j) | j) hj hm
    exacts [hθ (.inl (.inl (mem_iUnion.2 ⟨j, hm⟩))), hθ (.inl (.inr (mem_iUnion.2 ⟨j, hm⟩))),
      hθ (.inr (mem_iUnion₂.2 ⟨j, fun e => hj (by rw [e]), hm⟩))]

omit [ChartedSpace ℂ S] [RiemannSurface S] in
/-- A combination of closed curves of a closed surface that bounds has degree zero on the maps to
the circle. -/
theorem sum_degree_eq_zero_of_boundary (hS : Surface.IsOfType S d 0 0) {ι : Type*} [Fintype ι]
    {c : ι → C(Circle, S)} {n : ι → ℤ} {w : singularChain S 2}
    (hw : singularChainBoundary S 2 w = ∑ i, n i • loopChain (c i)) (u : Bruschlinsky.H1 S) :
    ∑ i, n i * Bruschlinsky.degree (c i) u = 0 := by
  obtain ⟨φ, hφ⟩ := FloerTheory.CobordismDegree.exists_oneCocycle (K := ℚ) hS (LinearMap.applyₗ' ℚ u)
  have h0 : singularCoboundary ℚ S ℚ 1 φ.1 = 0 := by
    have := (singularCocycles_one_eq ℚ S ℚ).ge
      ((SingularCochain.mem_oneCocyclesSubmodule ℚ).2 φ.2)
    exact LinearMap.mem_ker.1 this
  have h : Finsupp.linearCombination ℤ φ.1 (singularChainBoundary S 2 w) = 0 := by
    rw [← linearCombination_singularCoboundary_eq (R := ℚ) 1 φ.1 w, h0]
    simp
  have hv i : Finsupp.linearCombination ℤ φ.1 (loopChain (c i)) = Bruschlinsky.degree (c i) u := by
    rw [FloerTheory.CobordismDegree.loopChain_eq_single, Finsupp.linearCombination_single, one_smul,
      hφ]
    simp [FloerTheory.AbsoluteGrading.circleClass]
  rw [hw, map_sum] at h
  simp only [map_zsmul, hv, zsmul_eq_mul] at h
  exact_mod_cast h

/-- **Triply periodic domains as two-chains.** For the complex orientation of the surface, that of
the frames `(1, i)`, and a fundamental cycle `ζ` of it, the triply periodic domains of a pointed
triple are, off the circles, the multiplicities of the two-chains of the surface whose boundary is a
combination of circles of the three families and which have multiplicity zero at the basepoint. -/
theorem isTriplyPeriodicDomain_iff_exists_twoChain {o : Manifold.Orientation 𝓘(ℝ, ℂ) S}
    (ho : ∀ x, o.toFun x =
      (Complex.basisOneI.reindex (finCongr Complex.finrank_real_complex.symm)).orientation)
    {ζ : singularChain S 2} (hζ : IsFundamentalCycle o ζ) {a b c : Fin d → C(Circle, S)} {z : S}
    (hT : IsPointedTriple (fun i => a i) (fun i => b i) (fun i => c i) z) {P : S → ℤ} :
    IsTriplyPeriodicDomain (fun i => a i) (fun i => b i) (fun i => c i) z P ↔
      P z = 0 ∧ ∃ (w : singularChain S 2) (ja jb jc : Fin d → ℤ),
        singularChainBoundary S 2 w = ∑ i, ja i • loopChain (a i) + ∑ i, jb i • loopChain (b i) +
          ∑ i, jc i • loopChain (c i) ∧
        ∀ x ∈ offTriple (fun i => a i) (fun i => b i) (fun i => c i),
          HomologousRel {x}ᶜ w (P x • ζ) := by
  have := hT.1.compactSpace
  have := hT.1.connectedSpace
  obtain ⟨-, ha, hb, hc, hab, hac, hbc, -⟩ := id hT
  have hcr {g g' : Fin d → Circle → S} (h : IsTransversePair g g') : CurveFamily.Crosses g g' :=
    fun i j s t e h0 => h i j s t e (by simp [crossingSign, h0])
  have ha' := Diag.isCurveFamily_of_isSmoothEmbedding ha.1 ha.2.1
  have hb' := Diag.isCurveFamily_of_isSmoothEmbedding hb.1 hb.2.1
  have hc' := Diag.isCurveFamily_of_isSmoothEmbedding hc.1 hc.2.1
  have hG := isArrangement_triple ha' hb' hc' (hcr hab) (hcr hac) (hcr hbc)
  let γ : (Fin d ⊕ Fin d) ⊕ Fin d → C(Circle, S) := Sum.elim (Sum.elim a b) c
  have hγ : Sum.elim (Sum.elim (fun i => ⇑(a i)) fun i => ⇑(b i)) (fun i => ⇑(c i)) =
      fun k => ⇑(γ k) := funext (by rintro ((i | i) | i) <;> rfl)
  have hoff x : x ∉ (⋃ k, range (γ k)) ↔
      x ∈ offTriple (fun i => ⇑(a i)) (fun i => ⇑(b i)) fun i => ⇑(c i) := by
    rw [← notMem_iUnion_triple_iff, hγ]
  have hz : z ∈ offTriple (fun i => ⇑(a i)) (fun i => ⇑(b i)) fun i => ⇑(c i) := by
    rintro ((h | h) | h)
    exacts [ha.2.2.2 h, hb.2.2.2 h, hc.2.2.2 h]
  have key {Q : S → ℤ} {ja jb jc : Fin d → ℤ} (hQ : HasPeriodicBoundary (fun i => ⇑(a i))
      (fun i => ⇑(b i)) (fun i => ⇑(c i)) z Q ja jb jc) :
      ∃ w : singularChain S 2, singularChainBoundary S 2 w = ∑ i, ja i • loopChain (a i) +
        ∑ i, jb i • loopChain (b i) + ∑ i, jc i • loopChain (c i) ∧ ∀ x ∈ offTriple
          (fun i => ⇑(a i)) (fun i => ⇑(b i)) fun i => ⇑(c i), HomologousRel {x}ᶜ w (Q x • ζ) := by
    obtain ⟨w, hw, hwx⟩ := exists_chain_of_hasJump ho hζ (c := γ) (hγ ▸ hG) (g := Q)
      (A := Sum.elim (Sum.elim ja jb) jc)
      (fun p hp => eventually_eq_triple ha' hb' hc' hQ (by rwa [hγ]))
      (fun k θ hk => by
        have := hasJump_triple hQ k θ (by rwa [hγ])
        rwa [hγ] at this) ((hoff z).2 hz)
    refine ⟨w, hw.trans ?_, fun x hx => hwx x ((hoff x).2 hx)⟩
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    rfl
  constructor
  · rintro ⟨ja, jb, jc, hP⟩
    obtain ⟨w, hw, hwx⟩ := key hP
    exact ⟨hP.2.1, w, ja, jb, jc, hw, hwx⟩
  · rintro ⟨h0, w, ja, jb, jc, hw, hwx⟩
    have hj := sum_degree_eq_zero_of_boundary hT.1 (c := γ) (n := Sum.elim (Sum.elim ja jb) jc)
      (w := w) (by
        rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
        exact hw)
    obtain ⟨Q, hQ⟩ := FloerTheory.AbsoluteGrading.exists_periodicBoundary hT (ja := ja) (jb := jb)
      (jc := jc) (LinearMap.ext fun u => by
        have := hj u
        rw [Fintype.sum_sum_type, Fintype.sum_sum_type] at this
        simp only [FloerTheory.AbsoluteGrading.circleSum, LinearMap.add_apply, LinearMap.sum_apply,
          LinearMap.smul_apply, LinearMap.zero_apply, smul_eq_mul]
        exact this)
    obtain ⟨w', hw', hwx'⟩ := key hQ
    refine ⟨ja, jb, jc, hasPeriodicBoundary_of_eqOn hG hQ
      (fun p hp => eventually_eq_triple ha' hb' hc' hQ hp) (fun x hx => ?_) h0⟩
    have h := (hwx x hx).symm.trans ((homologousRel_of_boundary_eq hζ (hw.trans hw'.symm) (z := z)
      ((hwx z hz).trans (by rw [h0, ← hQ.2.1]; exact (hwx' z hz).symm)) x).trans (hwx' x hx))
    by_contra hne
    refine IsLocalCycleAt.zsmul_not_homologousRel_zero Complex.finrank_real_complex
      BoundarylessManifold.isInteriorPoint (hζ.2.2 x BoundarylessManifold.isInteriorPoint)
      (sub_ne_zero.2 hne) ?_
    have := h.add (.refl _ (-(Q x • ζ)))
    rwa [add_neg_cancel, ← sub_eq_add_neg, ← sub_smul] at this

end FloerAnalysis
