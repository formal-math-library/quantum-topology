/-
Isotopy of the curve diagrams of the proofs, and of the official transverse multicurves.
-/
import Canon.Lemmas.Links2.Proofs.MarkedSurface.CurveDiagram
import Canon.Lemmas.Links2.Proofs.MarkedSurface.DiagramFamily

/-!
# Isotopy of curve diagrams and of transverse multicurves

An official isotopy of transverse multicurves moves their curves, each with its parametrisation, to
curves that are the curves of the second one up to the direction.  So does a smooth family that
joins two curve diagrams of the proofs.  Hence isotopic diagrams are officially isotopic; conversely
an official isotopy whose curves are inner curves at all times is an isotopy of diagrams.

## Main results

* `Published2.Links.MarkedSurface.isIsotopic_map_iff`: the official isotopy, for numbered curves.
* `Published2.Links.MarkedSurface.isIsotopic_toTransverseMulticurve`: isotopic diagrams are
  officially isotopic.
* `Published2.Links.MarkedSurface.isIsotopic_of_isInnerCurve`: official isotopies through inner
  curves.
-/

noncomputable section

open Set Skein Skein.HomotopicMulticurves
open scoped Manifold ContDiff

namespace Published2.Links.MarkedSurface

open Canon.MarkedSurface (CurveDiagram paramDomain innerDomain endParam)

variable {S : Canon.MarkedSurface} [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)]

open Classical in
/-- The official isotopy of two multicurves, for numbered curves. -/
theorem isIsotopic_map_iff {n m : ℕ}
    {c : Fin n → MarkedCurve (𝓡∂ 2) S.carrier (S.marked : Set S.carrier)}
    {c' : Fin m → MarkedCurve (𝓡∂ 2) S.carrier (S.marked : Set S.carrier)}
    {h : Skein.IsTransverseMulticurve (Finset.univ.val.map c)}
    {h' : Skein.IsTransverseMulticurve (Finset.univ.val.map c')} :
    TransverseMulticurve.IsIsotopic ⟨_, h⟩ ⟨_, h'⟩ ↔
      ∃ (e : Fin n ≃ Fin m) (G : Fin n → unitInterval →
          MarkedCurve (𝓡∂ 2) S.carrier (S.marked : Set S.carrier)),
        (∀ i, MarkedCurve.IsRegularHomotopy (G i) ∧ G i 0 = c i ∧
          ((G i 1).toFun = (c' (e i)).toFun ∨
            (G i 1).toFun = fun t => (c' (e i)).toFun (1 - t))) ∧
        ∀ s, Skein.IsTransverseMulticurve (Finset.univ.val.map fun i => G i s) := by
  constructor
  · rintro ⟨e, F, hF, hT⟩
    refine ⟨((memberEquiv c).trans e).trans (memberEquiv c').symm, fun i => F (memberEquiv c i),
      fun i => ?_, fun s => ?_⟩
    · obtain ⟨h1, h2, h3⟩ := hF (memberEquiv c i)
      refine ⟨h1, h2.trans (memberEquiv_fst c i), ?_⟩
      have he : c' ((((memberEquiv c).trans e).trans (memberEquiv c').symm) i) =
          (e (memberEquiv c i)).1 := by
        rw [← memberEquiv_fst c']
        simp
      rwa [he]
    · have h := hT s
      rw [← Multiset.map_univ_val_equiv (memberEquiv c), Multiset.map_map] at h
      exact h
  · rintro ⟨e, G, hG, hT⟩
    refine ⟨((memberEquiv c).symm.trans e).trans (memberEquiv c'),
      fun x => G ((memberEquiv c).symm x), fun x => ?_, fun s => ?_⟩
    · obtain ⟨h1, h2, h3⟩ := hG ((memberEquiv c).symm x)
      refine ⟨h1, h2.trans ?_, ?_⟩
      · rw [← memberEquiv_fst c]; simp
      · simpa using h3
    · have h := hT s
      rw [← Multiset.map_univ_val_equiv (memberEquiv c).symm, Multiset.map_map] at h
      exact h

/-- The points of a curve are its points at its parameters. -/
theorem range_toFun (c : MarkedCurve (𝓡∂ 2) S.carrier (S.marked : Set S.carrier)) :
    range c.toFun = c.toFun '' paramDomain (!c.loop) := by
  refine Subset.antisymm (range_subset_iff.2 fun t => ?_) (image_subset_range _ _)
  cases hc : c.loop
  · exact ⟨_, (projIcc (0 : ℝ) 1 zero_le_one t).2, (c.2.2.1 hc t).symm⟩
  · exact ⟨t, trivial, rfl⟩

omit [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)] in
/-- Curves that agree at their parameters, up to the direction, are the same official curve up to
the direction. -/
theorem officialCurve_eq {a r : Bool} {γ γ' : ℝ → S.carrier}
    (h : ∀ t ∈ paramDomain a, γ t = γ' (bif r then 1 - t else t)) :
    officialCurve a γ = fun t => officialCurve a γ' (bif r then 1 - t else t) := by
  funext t
  cases a
  · exact h t trivial
  · have h1 : γ (projIcc 0 1 zero_le_one t) =
        γ' (bif r then 1 - (projIcc 0 1 zero_le_one t : ℝ) else projIcc 0 1 zero_le_one t) :=
      h _ (projIcc (0 : ℝ) 1 zero_le_one t).2
    refine h1.trans (congrArg γ' ?_)
    cases r
    · rfl
    · simp only [cond_true, coe_projIcc, min_def, max_def]
      split_ifs <;> linarith

/-- **Isotopic diagrams are officially isotopic.** -/
theorem isIsotopic_toTransverseMulticurve {D D' : CurveDiagram S} (h : D.IsIsotopic D') :
    (toTransverseMulticurve D).IsIsotopic (toTransverseMulticurve D') := by
  obtain ⟨e, r, Φ, hΦ, H⟩ := isIsotopic_iff_isJoined.1 h
  have hF := isFamilyFrom_iff.2 ⟨hΦ, fun i t ht => ((H i).2 t ht).1⟩
  let X : unitInterval → CurveDiagram S := fun s =>
    ⟨D.numCurves, D.isArc, fun i => Φ i s, hΦ.isTransverse s⟩
  have hX : ∀ i s, EqOn (toMarkedCurve (X s) i).toFun (Φ i s) (paramDomain (D.isArc i)) :=
    fun i s => eqOn_officialCurve (D.isArc i) (Φ i s)
  refine isIsotopic_map_iff.2 ⟨e, fun i s => toMarkedCurve (X s) i, fun i => ⟨⟨fun s => rfl, ?_,
    fun hi s => ?_⟩, ?_, ?_⟩, fun s => (isTransverseMulticurve_toMarkedCurve (X s)).1⟩
  · rw [show MarkedCurve.domain (toMarkedCurve (X 0) i).loop = paramDomain (D.isArc i) by
      rw [← Export.paramDomain_eq_domain]; exact congrArg paramDomain (Bool.not_not _)]
    refine ((hΦ.contMDiffOn i).mono (prod_mono_left (subset_univ _))).congr fun p hp => ?_
    rw [hX i _ hp.2, projIcc_of_mem _ hp.1]
  · have hi : D.isArc i = true := by
      simpa using (show (!D.isArc i) = false from hi)
    have hend : ∀ b s, (toMarkedCurve (X s) i).toFun (endParam b) = D.curve i (endParam b) :=
      fun b s => by
        rw [hX i s (hi ▸ Canon.MarkedSurface.endParam_mem_paramDomain b)]
        exact hF.apply_endParam hi b s
    exact ⟨(hend false s).trans (hend false 0).symm, (hend true s).trans (hend true 0).symm⟩
  · exact Subtype.ext (Prod.ext rfl (officialCurve_eq (r := false) fun t ht => ((H i).2 t ht).1))
  · have h1 := officialCurve_eq fun t ht => ((H i).2 t ht).2
    have h2 : (toMarkedCurve D' (e i)).toFun = officialCurve (D.isArc i) (D'.curve (e i)) :=
      (H i).1 ▸ rfl
    rw [h2]
    cases hr : r i
    · exact .inl (h1.trans (by rw [hr]; rfl))
    · exact .inr (h1.trans (by rw [hr]; rfl))

/-- **An official isotopy through inner curves is an isotopy of diagrams.** -/
theorem isIsotopic_of_isInnerCurve {D D' : CurveDiagram S} (e : Fin D.numCurves ≃ Fin D'.numCurves)
    (G : Fin D.numCurves → unitInterval → MarkedCurve (𝓡∂ 2) S.carrier (S.marked : Set S.carrier))
    (hG : ∀ i, MarkedCurve.IsRegularHomotopy (G i) ∧ G i 0 = toMarkedCurve D i ∧
      ((G i 1).toFun = (toMarkedCurve D' (e i)).toFun ∨
        (G i 1).toFun = fun t => (toMarkedCurve D' (e i)).toFun (1 - t)))
    (hT : ∀ s, Skein.IsTransverseMulticurve (Finset.univ.val.map fun i => G i s))
    (hI : ∀ i s, IsInnerCurve (G i s)) : D.IsIsotopic D' := by
  have hσ : ∀ s, Real.smoothTransition s ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩
  let p : ℝ → unitInterval := fun s => ⟨Real.smoothTransition s, hσ s⟩
  have hl : ∀ i s, (!(G i s).loop) = D.isArc i := fun i s => by
    rw [(hG i).1.1 s, (hG i).2.1]
    exact Bool.not_not _
  have hp0 : p 0 = 0 := Subtype.ext Real.smoothTransition.zero
  have hp1 : p 1 = 1 := Subtype.ext Real.smoothTransition.one
  refine .rel _ _ ⟨fun i s => (G i (p s)).toFun, isFamilyFrom_iff.2 ⟨⟨fun i => ?_, fun s => ?_⟩,
    fun i t ht => ?_⟩, ?_⟩
  · have h := (hG i).1.2.1
    rw [← Export.paramDomain_eq_domain, hl] at h
    have hc : ContDiff ℝ ∞ fun x : ℝ × ℝ => (Real.smoothTransition x.1, x.2) :=
      (Real.smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd
    refine (h.comp hc.contMDiff.contMDiffOn fun x hx => ⟨hσ x.1, hx.2⟩).congr fun x _ => ?_
    show _ = (G i (projIcc 0 1 zero_le_one (Real.smoothTransition x.1))).toFun x.2
    rw [projIcc_of_mem _ (hσ x.1)]
  · have h := (isTransverseMulticurve_iff fun i => G i (p s)).2 ⟨hT _, fun i => hI i _⟩
    simpa only [hl] using h
  · simp only [hp0, (hG i).2.1]
    exact eqOn_officialCurve _ _ ht
  · refine iUnion_congr_of_surjective e e.surjective fun i => ?_
    have h1 : range (toMarkedCurve D' (e i)).toFun = range (G i 1).toFun := by
      rcases (hG i).2.2 with h | h
      · rw [h]
      · rw [h]
        exact ((Equiv.subLeft (1 : ℝ)).surjective.range_comp _).symm
    show _ = (G i (p 1)).toFun '' _
    rw [hp1, ← hl i 1, ← range_toFun, ← h1, range_toMarkedCurve]

end Published2.Links.MarkedSurface
