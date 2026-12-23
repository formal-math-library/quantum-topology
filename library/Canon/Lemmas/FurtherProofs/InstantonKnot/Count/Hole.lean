/-
Families of equations whose terms are switched off where the metric moves.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.GluedFamily
import Canon.Lemmas.FurtherProofs.InstantonKnot.Framed.PerturbationCut

/-!
# Holes in perturbations

In a family of metrics and perturbations the metric only moves where there is no perturbation.  So
the perturbation is first switched off near a compact set, there the metric moves, and then the
perturbation is switched on again.

## Main result

* `FurtherProofs.InstantonKnot.Family.IsOver.exists_hole`: the family.
-/

open scoped Manifold ContDiff Topology
open Set Manifold Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot.Family

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [SigmaCompactSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ : Type*}
  {N : κ → SliceDatum J} {ε : κ → ℝ} {W : F.Ends N ε} {Q : Perturbation F} {P : Family F Unit}

/-- **The metric moves in a hole of the perturbation.**  The perturbation of a datum is multiplied
with `1 - c t` near the compact set `S`, where `χ` is one.  The metric only moves on `S` and while
`c` is one. -/
theorem IsOver.exists_hole (hP : P.IsOver W Q) {S : Set M} (hS : IsCompact S) {G : ℝ → T.Stretch}
    (hG : MetricFrame.IsSmoothFamily G) (hGp : ∀ t x, ((G t).toFun x).PosDef)
    (hGP : ∀ t, ∀ x ∉ S, (G t).toFun x = (P.metric ()).toFun x) {χ : M → ℝ}
    (hχ : ContMDiff I 𝓘(ℝ) ∞ χ) (hχc : HasCompactSupport χ) (hχS : ∀ x ∈ S, χ =ᶠ[𝓝 x] 1)
    (hχQ : Disjoint (tsupport χ) Q.support) {c : ℝ → ℝ} (hc : ContDiff ℝ ∞ c)
    (hcG : ∀ t, c =ᶠ[𝓝 t] 1 ∨ ∀ᶠ s in 𝓝 t, G s = G t) :
    ∃ R : Family F ℝ, R.IsOver W Q ∧ ∀ t, R.metric t = G t ∧
      ∀ A x, R.term t A x = P.term () A x - c t • χ x • P.term () A x := by
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  -- the part of the perturbations off the hole
  obtain ⟨K, hK, hPK⟩ := exists_compact_superset P.isCompact_core
  obtain ⟨ψ, hψ0, hψ1, -⟩ := exists_contMDiffMap_zero_one_of_isClosed (n := ⊤) I
    isOpen_interior.isClosed_compl P.isCompact_core.isClosed
      (disjoint_left.2 fun x hx hx' => hx (hPK hx'))
  have hψc : HasCompactSupport ψ := hK.of_isClosed_subset (isClosed_tsupport _)
    (closure_minimal (fun x hx => by
      by_contra h
      exact hx (hψ0 fun h' => h (interior_subset h'))) hK.isClosed)
  have hχψ : HasCompactSupport fun x => (1 - χ x) * ψ x := hψc.mul_left
  choose L hL _ hLs hLc hLl using fun m => (P.localTerm m).exists_cut
    ((contMDiff_const.sub hχ).mul (ψ.contMDiff.of_le (by simp))) hχψ
  choose L' hL' _ hLs' hLc' hLl' using fun m => (P.localTerm m).exists_cut hχ hχc
  have hSc {x : M} (hx : x ∉ S) : ∀ᶠ y in 𝓝 x, y ∉ S := hS.isClosed.isOpen_compl.mem_nhds hx
  have hSQ {x : M} (hx : x ∈ S) : ∀ᶠ y in 𝓝 x, y ∉ Q.support := (hχS x hx).mono fun y hy h =>
    hχQ.notMem_of_mem_left (subset_tsupport χ (by simp [hy])) h
  let R : Family F ℝ :=
    { metric := G
      isSmoothFamily_metric := hG
      core := P.core ∪ S
      isCompact_core := P.isCompact_core.union hS
      metric_eq_one := fun t {x} hx =>
        (hGP t x fun h => hx (.inr h)).trans (P.metric_eq_one () fun h => hx (.inl h))
      fixedTerm := Q
      Index := P.Index ⊕ P.Index
      localTerm := Sum.elim L L'
      hasCompactDomain := Sum.rec hLc hLc'
      support_subset := Sum.rec
        (fun m x hx => .inl (P.support_subset m ((hLs m).subset hx).1))
        fun m x hx => .inl (P.support_subset m ((hLs' m).subset hx).1)
      coefficient := Sum.elim (fun m _ => P.coefficient m ()) fun m t =>
        (1 - c t) * P.coefficient m ()
      contDiff_coefficient := Sum.rec (fun _ => contDiff_const) fun _ =>
        (contDiff_const.sub hc).mul contDiff_const
      isSeparated := fun t x => by
        rcases hcG t with h | h
        swap
        · exact .inl ((h.prod_inl_nhds x).mono fun z hz =>
            congrArg (fun G : T.Stretch => G.toFun z.2) hz)
        by_cases hx : x ∈ S
        swap
        · exact .inl (((hSc hx).prod_inr_nhds t).mono fun z hz =>
            (hGP _ _ hz).trans (hGP _ _ hz).symm)
        refine .inr ?_
        have h1 : ∀ᶠ y in 𝓝 x, y ∉ tsupport fun x => (1 - χ x) * ψ x := by
          refine (isClosed_tsupport _).isOpen_compl.mem_nhds
            (notMem_tsupport_iff_eventuallyEq.2 ((hχS x hx).mono fun y hy => ?_))
          simp [hy]
        filter_upwards [(hSQ hx).prod_inr_nhds t, h1.prod_inr_nhds t, h.prod_inl_nhds x]
          with z h2 h3 h4
        exact ⟨h2, Sum.rec (fun m => .inr fun h => h3 ((hLs m).subset h).2)
          fun m => .inl (by simp [h4])⟩ }
  refine ⟨R, ⟨⟨hGp, ?_, ?_⟩, rfl, fun t x hx => ?_⟩, fun t => ⟨rfl, fun A x => ?_⟩⟩
  · have h := hP.isAdapted
    rwa [IsAdapted, hP.fixedTerm_eq] at h
  · obtain ⟨r, h1, h2⟩ := hP.exists_isLocalOver
    rw [hP.fixedTerm_eq] at h1
    exact ⟨r, h1, Sum.rec (fun m => hLl m _ (h2 m)) fun m => hLl' m _ (h2 m)⟩
  · have h1 : x ∉ S := fun h =>
      (mem_closure_iff_frequently.1 hx).and_eventually (hSQ h) |>.exists.elim fun y hy => hy.2 hy.1
    filter_upwards [hSc h1, hP.eventually_eq_one () hx] with y hy hy'
    exact (hGP t y hy).trans hy'
  · have h1 : R.term t A x = Q.toFun A x + ∑ m : P.Index ⊕ P.Index,
      R.coefficient m t • (R.localTerm m).toFun A x := rfl
    have h2 : χ x • Q.toFun A x = 0 := by
      by_cases hx : x ∈ tsupport χ
      · rw [Q.eq_zero (hχQ.notMem_of_mem_left hx), smul_zero]
      · rw [image_eq_zero_of_notMem_tsupport hx, zero_smul]
    have h3 (m : P.Index) : ψ x • (P.localTerm m).toFun A x = (P.localTerm m).toFun A x := by
      by_cases hx : x ∈ P.core
      · exact (congrArg (· • _) (hψ1 hx)).trans (one_smul ℝ _)
      · rw [(P.localTerm m).eq_zero fun h => hx (P.support_subset m h), smul_zero]
    have h4 (m : P.Index) : R.coefficient (.inl m) t • (R.localTerm (.inl m)).toFun A x +
        R.coefficient (.inr m) t • (R.localTerm (.inr m)).toFun A x =
          (1 - c t * χ x) • P.coefficient m () • (P.localTerm m).toFun A x := by
      show P.coefficient m () • (L m).toFun A x +
        ((1 - c t) * P.coefficient m ()) • (L' m).toFun A x = _
      rw [hL, hL', Pi.mul_apply, mul_smul (1 - χ x), h3]
      module
    rw [h1, Fintype.sum_sum_type, ← Finset.sum_add_distrib, Finset.sum_congr rfl fun m _ => h4 m,
      ← Finset.smul_sum, term, hP.fixedTerm_eq, smul_add (χ x), h2]
    module

end FurtherProofs.InstantonKnot.Family
