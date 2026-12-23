/-
Official multicurves, pushed off the boundary inside a box.
-/
import Canon.Lemmas.Links2.Proofs.MarkedSurface.PushedCurve
import Canon.Lemmas.Links2.Proofs.MarkedSurface.TransverseMulticurve

/-!
# Pushed multicurves

The push off the boundary inside a box carries official curves to official curves, homotopies to
homotopies and transverse multicurves to transverse multicurves.

## Main definitions and results

* `Published2.Links.MarkedSurface.pushedCurve`: a pushed curve.
* `Published2.Links.MarkedSurface.isRegularHomotopy_pushedCurve`: pushed homotopies.
* `Published2.Links.MarkedSurface.isTransverseMulticurve_pushedCurve`: pushed multicurves.
-/

noncomputable section

open Set Filter Topology Skein Skein.HomotopicMulticurves
open scoped Manifold ContDiff

namespace Published2.Links.MarkedSurface

open Canon.MarkedSurface (BoundaryBox paramDomain innerDomain endParam endVelocity
  curveVelocityWithin)

variable {S : Canon.MarkedSurface} [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)]
  {p : S.carrier} {B : BoundaryBox S p} {b : Bool}

section Curve

variable (c : MarkedCurve (𝓡∂ 2) S.carrier (S.marked : Set S.carrier))

/-- A curve is smooth at its parameters. -/
theorem contMDiffOn_toFun : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ c.toFun (paramDomain (!c.loop)) := by
  rw [Export.paramDomain_eq_domain]
  exact c.2.2.2.1

/-- A curve meets the marked points at its ends only. -/
theorem toFun_notMem : ∀ t ∈ innerDomain (!c.loop), c.toFun t ∉ S.marked := fun t ht =>
  c.2.2.2.2.2.2 t (Export.mem_innerDomain_iff.1 ht)

/-- The ends of an arc are marked points. -/
theorem toFun_endParam_mem (h : (!c.loop) = true) (β : Bool) : c.toFun (endParam β) ∈ S.marked := by
  have h' : c.loop = false := by simpa using h
  cases β
  exacts [(c.2.2.2.2.2.1 h').1, (c.2.2.2.2.2.1 h').2]

/-- **A pushed curve.** -/
def pushedCurve (hB : IsMarkedBox B b) (u : ℝ) :
    MarkedCurve (𝓡∂ 2) S.carrier (S.marked : Set S.carrier) :=
  ⟨(c.loop, fun t => boxPush B b u (c.toFun t)), fun h t =>
    congrArg (boxPush B b u) (c.2.1 h t), fun h t => congrArg (boxPush B b u) (c.2.2.1 h t), by
      have h := contMDiffOn_pushed_apply hB (contMDiffOn_toFun c) (toFun_notMem c)
        (fun t ht => curveVelocityWithin_ne_zero c ht) u
      rwa [Export.paramDomain_eq_domain] at h, fun t ht h0 => by
      rw [← Export.paramDomain_eq_domain] at ht h0
      exact curveVelocityWithin_pushed_ne_zero hB (contMDiffOn_toFun c) (toFun_notMem c)
        (fun t ht => curveVelocityWithin_ne_zero c ht) (toFun_endParam_mem c) u ht
        (DFunLike.congr_fun h0 (1 : ℝ)),
    fun h => ⟨(hB.boxPush_mem_iff u).2 (c.2.2.2.2.2.1 h).1,
      (hB.boxPush_mem_iff u).2 (c.2.2.2.2.2.1 h).2⟩,
    fun t ht => mt (hB.boxPush_mem_iff u).1 (c.2.2.2.2.2.2 t ht)⟩

end Curve

/-- **Pushed homotopies.**  The amount of the push may depend on the time. -/
theorem isRegularHomotopy_pushedCurve (hB : IsMarkedBox B b)
    {F : unitInterval → MarkedCurve (𝓡∂ 2) S.carrier (S.marked : Set S.carrier)}
    (hF : MarkedCurve.IsRegularHomotopy F) {u : ℝ → ℝ} (hu : ContDiff ℝ ∞ u) :
    MarkedCurve.IsRegularHomotopy fun s => pushedCurve (F s) hB (u s) := by
  obtain ⟨hl, hsm, hend⟩ := hF
  have hloop : ∀ s, (!(F s).loop) = !(F 0).loop := fun s => by rw [hl s]
  have hI : ∀ s ∈ Icc (0 : ℝ) 1, ((projIcc 0 1 zero_le_one s : unitInterval) : ℝ) = s :=
    fun s hs => by rw [projIcc_of_mem _ hs]
  refine ⟨hl, ?_, fun h s => ?_⟩
  · let γ : ℝ × ℝ → S.carrier := fun q => (F (projIcc 0 1 zero_le_one q.1)).toFun q.2
    have hγ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ γ (Icc 0 1 ×ˢ paramDomain (!(F 0).loop)) := by
      rw [Export.paramDomain_eq_domain]
      exact hsm
    have hin : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ innerDomain (!(F 0).loop), γ (s, t) ∉ S.marked :=
      fun s _ t ht => toFun_notMem (F (projIcc 0 1 zero_le_one s)) t (by rwa [hloop])
    have hends : (!(F 0).loop) = true → ∀ β, ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1,
        γ (s, endParam β) = γ (s', endParam β) := fun h β s _ s' _ => by
      have h' := hend (by simpa using h)
      cases β
      exacts [(h' _).1.trans (h' _).1.symm, (h' _).2.trans (h' _).2.symm]
    have hv : (!(F 0).loop) = true → ∀ s ∈ Icc (0 : ℝ) 1, ∀ β,
        endVelocity S (fun t => γ (s, t)) β ≠ 0 := fun h s _ β =>
      endVelocity_ne_zero_of_velocity (a := !(F (projIcc 0 1 zero_le_one s)).loop)
        (fun t ht => curveVelocityWithin_ne_zero _ ht) ((hloop _).trans h) β
    have h := contMDiffOn_pushed hB (convex_Icc 0 1) (uniqueDiffOn_Icc zero_lt_one) hγ hin hends
      hv hu
    rw [Export.paramDomain_eq_domain] at h
    refine h.congr fun q hq => ?_
    show boxPush B b (u (projIcc 0 1 zero_le_one q.1)) _ = _
    rw [hI _ hq.1]
  · have hm := fun s => (F s).2.2.2.2.2.1 ((hl s).trans h)
    exact ⟨(hB.boxPush_eq (hm s).1 _).trans ((hend h s).1.trans (hB.boxPush_eq (hm 0).1 _).symm),
      (hB.boxPush_eq (hm s).2 _).trans ((hend h s).2.trans (hB.boxPush_eq (hm 0).2 _).symm)⟩

open Classical in
/-- The official condition on a numbered family of curves, in terms of the numbers. -/
theorem isTransverseMulticurve_map_iff {n : ℕ}
    {c : Fin n → MarkedCurve (𝓡∂ 2) S.carrier (S.marked : Set S.carrier)} :
    Skein.IsTransverseMulticurve (Finset.univ.val.map c) ↔ ∀ x : S.carrier,
      (∀ i j s t, s ∈ MarkedCurve.params (c i).loop → t ∈ MarkedCurve.params (c j).loop →
        (c i).toFun s = x → (c j).toFun t = x → (i, s) ≠ (j, t) →
        (x ∈ S.marked → ¬SameRay ℝ ((c i).outward s) ((c j).outward t)) ∧
        (x ∉ S.marked → Submodule.span ℝ {(c i).outward s} ≠ Submodule.span ℝ {(c j).outward t})) ∧
      (x ∉ S.marked → {q : Fin n × ℝ | q.2 ∈ MarkedCurve.params (c q.1).loop ∧
        (c q.1).toFun q.2 = x}.encard ≤ 2) := by
  let φ : Fin n × ℝ ≃ Multiset.ToType (Finset.univ.val.map c) × ℝ :=
    (memberEquiv c).prodCongr (Equiv.refl ℝ)
  refine forall_congr' fun x => ?_
  have hφ : ∀ q : Fin n × ℝ, φ q ∈ multicurveStrands (Finset.univ.val.map c) x ↔
      q.2 ∈ MarkedCurve.params (c q.1).loop ∧ (c q.1).toFun q.2 = x := fun q =>
    mem_multicurveStrands_iff c
  refine and_congr ⟨fun h i j s t hs ht hs' ht' hne => ?_, fun h q hq q' hq' hne => ?_⟩
    (imp_congr_right fun _ => ?_)
  · have h1 := h _ ((hφ (i, s)).2 ⟨hs, hs'⟩) _ ((hφ (j, t)).2 ⟨ht, ht'⟩) (φ.injective.ne hne)
    simpa [φ] using h1
  · obtain ⟨⟨i, s⟩, rfl⟩ := φ.surjective q
    obtain ⟨⟨j, t⟩, rfl⟩ := φ.surjective q'
    obtain ⟨hs, hs'⟩ := (hφ (i, s)).1 hq
    obtain ⟨ht, ht'⟩ := (hφ (j, t)).1 hq'
    have h1 := h i j s t hs ht hs' ht' fun e => hne (congrArg φ e)
    simpa [φ] using h1
  · rw [← φ.injective.encard_image, ← φ.image_preimage (multicurveStrands _ x)]
    simp only [preimage, hφ]

/-- The vector along which a pushed curve leaves a point that is not marked. -/
theorem outward_pushedCurve (hB : IsMarkedBox B b) (u : ℝ)
    {c : MarkedCurve (𝓡∂ 2) S.carrier (S.marked : Set S.carrier)} {t : ℝ}
    (ht : t ∈ MarkedCurve.params c.loop) (hm : c.toFun t ∉ S.marked) :
    (pushedCurve c hB u).outward t =
      Canon.differential (𝓡∂ 2) (𝓡∂ 2) (boxPush B b u) (c.toFun t) (c.outward t) := by
  obtain ⟨hi, h1⟩ := mem_innerDomain_of_notMem c ht hm
  rw [outward_of_ne _ h1, outward_of_ne _ h1]
  exact curveVelocityWithin_pushed hB (contMDiffOn_toFun c) u
    (Canon.MarkedSurface.innerDomain_subset _ hi) hm

/-- **Pushed multicurves stay transverse.** -/
theorem isTransverseMulticurve_pushedCurve (hB : IsMarkedBox B b) (u : ℝ) {n : ℕ}
    {c : Fin n → MarkedCurve (𝓡∂ 2) S.carrier (S.marked : Set S.carrier)}
    (h : Skein.IsTransverseMulticurve (Finset.univ.val.map c)) :
    Skein.IsTransverseMulticurve (Finset.univ.val.map fun i => pushedCurve (c i) hB u) := by
  rw [isTransverseMulticurve_map_iff] at h ⊢
  intro x
  refine ⟨fun i j s t hs ht hs' ht' hne => ?_, fun hx => ?_⟩
  · set y := (c i).toFun s with hy
    have hy' : (c j).toFun t = y := injective_boxPush (ht'.trans hs'.symm)
    have hxy : x ∈ S.marked ↔ y ∈ S.marked := hs' ▸ hB.boxPush_mem_iff u
    obtain ⟨h1, h2⟩ := (h y).1 i j s t hs ht rfl hy' hne
    rw [hxy]
    refine ⟨fun hm hr => h1 hm ?_, fun hm hr => h2 hm ?_⟩
    · have hm' : (c j).toFun t ∈ S.marked := hy'.symm ▸ hm
      obtain ⟨hi, β, rfl⟩ := exists_eq_endParam (c i) hs hm
      obtain ⟨hj, β', rfl⟩ := exists_eq_endParam (c j) ht hm'
      have hne : ∀ (c : MarkedCurve (𝓡∂ 2) S.carrier (S.marked : Set S.carrier)) (β : Bool),
          c.loop = false → endVelocity S c.toFun β ≠ 0 := fun c β hc =>
        endVelocity_ne_zero_of_velocity (fun t (ht : t ∈ paramDomain (!c.loop)) =>
          curveVelocityWithin_ne_zero c ht) (by simp [hc]) β
      rw [outward_endParam (pushedCurve (c i) hB u) hi,
        outward_endParam (pushedCurve (c j) hB u) hj] at hr
      obtain ⟨r, hr0, hr⟩ := hr.exists_pos_right (hne (pushedCurve (c i) hB u) β hi)
        (hne (pushedCurve (c j) hB u) β' hj)
      have key : ∀ c : MarkedCurve (𝓡∂ 2) S.carrier (S.marked : Set S.carrier), c.loop = false →
          ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ c.toFun (paramDomain true) ∧
            (∀ t ∈ innerDomain true, c.toFun t ∉ S.marked) ∧
            ∀ t ∈ paramDomain true, curveVelocityWithin S true c.toFun t ≠ 0 := fun c hc => by
        have h1 := contMDiffOn_toFun c
        have h2 := toFun_notMem c
        have h3 := fun t (ht : t ∈ paramDomain (!c.loop)) => curveVelocityWithin_ne_zero c ht
        rw [hc] at h1 h2 h3
        exact ⟨h1, h2, h3⟩
      obtain ⟨k1, k2, k3⟩ := key (c i) hi
      obtain ⟨l1, l2, l3⟩ := key (c j) hj
      rw [outward_endParam _ hi, outward_endParam _ hj,
        endVelocity_eq_smul_of_pushed hB k1 k2 k3 l1 l2 l3 hm hy'.symm hr0 hr]
      exact SameRay.sameRay_pos_smul_left _ hr0
    · rw [outward_pushedCurve (c := c i) hB u hs hm,
        outward_pushedCurve (c := c j) hB u ht (hy'.symm ▸ hm), hy', ← hy] at hr
      refine Submodule.map_injective_of_injective
        (f := (Canon.differential (𝓡∂ 2) (𝓡∂ 2) (boxPush B b u) y).toLinearMap)
        (injective_mfderiv_boxPush (hB.coord_ne hm) u) ?_
      rw [Submodule.map_span, Submodule.map_span, image_singleton, image_singleton]
      exact hr
  · by_cases hr : x ∈ range (boxPush B b u)
    · obtain ⟨y, rfl⟩ := hr
      have h1 := (h y).2 (mt (hB.boxPush_mem_iff u).2 hx)
      refine le_of_eq_of_le (congrArg encard ?_) h1
      ext q
      exact and_congr_right fun _ => injective_boxPush.eq_iff
    · refine le_of_eq_of_le (encard_eq_zero.2 (eq_empty_of_forall_notMem fun q hq => hr ?_))
        zero_le
      exact ⟨_, hq.2⟩

end Published2.Links.MarkedSurface
