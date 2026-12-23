/-
Official homotopies of links as families of links of the proofs.
-/
import Canon.Lemmas.Links2.Proofs.MarkedSurface.CarriedHeight
import Canon.Lemmas.Links2.Proofs.MarkedSurface.IsotopyIff
import Canon.Lemmas.Links2.Proofs.MarkedSurface.LinkFamily
import Canon.Other.Proofs.Lemmas.Analysis.SmoothTransition

/-!
# Homotopies of links

An official homotopy of links moves the curves and keeps the order of the strands along the common
points.  Heights in this order can be chosen continuously in the time, and the curves can be pushed
off the boundary of the surface in between.  So the official homotopies are the families of links of
the proofs, up to the directions of the curves, which do not matter officially.

## Main definitions and results

* `Published2.Links.MarkedSurface.IsDiagramFamily.linkFamily`: a family of diagrams with heights.
* `Published2.Links.MarkedSurface.turnLink`: a link with some curves run backwards.
* `Published2.Links.MarkedSurface.homotopic_iff_exists_linkFamily`: homotopies are families.
-/

noncomputable section

open Set Filter Skein Skein.HomotopicMulticurves
open scoped Manifold ContDiff Topology

namespace Published2.Links.MarkedSurface

open Canon.MarkedSurface (CurveDiagram Link LinkFamily paramDomain innerDomain endParam)

variable {S : Canon.MarkedSurface} {n : ℕ} {a : Fin n → Bool} {Φ : Fin n → ℝ → ℝ → S.carrier}
  {i j : Fin n} {g : Fin n → ℝ → ℝ} {s t u : ℝ}

/-- Each common point of two curves can be followed at all times, and its strands are ordered as
they were at the time `0`. -/
theorem exists_isCommonPath (h : IsDiagramFamily a Φ) (hper : ∀ i, a i = false → (g i).Periodic 1)
    (hg : ∀ i j q, IsCrossing a Φ i j 0 q → g i q.1 ≠ g j q.2) (hs : s ∈ Icc (0 : ℝ) 1)
    {c : Fin n → C(ℝ, ℝ)} (hc : c ∈ carriedHeights a Φ g s) (ht : t ∈ paramDomain (a i))
    (hu : u ∈ paramDomain (a j)) (he : Φ i s t = Φ j s u) :
    ∃ τ υ, IsCommonPath a Φ i j (Icc 0 1) τ υ ∧ τ s = t ∧ υ s = u ∧
      (c j u ≤ c i t ↔ g j (υ 0) ≤ g i (τ 0)) := by
  have hmem : (s, t, u) ∈ univ ×ˢ paramDomain (a i) ×ˢ paramDomain (a j) := ⟨trivial, ht, hu⟩
  rcases h.eventually_cases (q := (t, u)) ⟨ht, hu⟩ he with
    ⟨rfl, k, hk, H⟩ | ⟨hi, hj, b, d, -, H⟩ | H
  · obtain rfl : u = t + k := H.self_of_nhdsWithin hmem he
    exact ⟨fun _ => t, fun _ => t + k, ⟨continuousOn_const, continuousOn_const, fun _ _ => ht,
      fun _ _ => hu, fun s _ => (apply_add_int ((h.isTransverse s).1 i) hk t).symm⟩, rfl, rfl,
      iff_of_true (apply_add_int (hc.1 i) hk t).le (apply_add_int (hper i) hk t).le⟩
  · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (H.self_of_nhdsWithin hmem he)
    have hend := fun {i} (hi : a i = true) b s' => Canon.MarkedSurface.family_end_eq
      h.contMDiffOn_prod h.isTransverse hi b s' s
    exact ⟨fun _ => endParam b, fun _ => endParam d, ⟨continuousOn_const, continuousOn_const,
      fun _ _ => ht, fun _ _ => hu,
      fun s' _ => (hend hi b s').trans (he.trans (hend hj d s').symm)⟩,
      rfl, rfl, by rw [hc.2.1 i hi, hc.2.1 j hj]⟩
  · rcases (H.self_of_nhdsWithin hmem he).carriedOver h hg hs with h' | h'
    · have hlt := hc.2.2 i j _ h'
      obtain ⟨σ, hσ, e, h'⟩ := h'
      exact ⟨fun s => (σ s).1, fun s => (σ s).2, ⟨hσ.continuousOn.fst, hσ.continuousOn.snd,
        fun s hs => Canon.MarkedSurface.innerDomain_subset _ (hσ.isCrossing s hs).1,
        fun s hs => Canon.MarkedSurface.innerDomain_subset _ (hσ.isCrossing s hs).2.1,
        fun s hs => (hσ.isCrossing s hs).2.2.1⟩, congrArg Prod.fst e, congrArg Prod.snd e,
        iff_of_true hlt.le h'.le⟩
    · have hlt := hc.2.2 j i _ h'
      obtain ⟨σ, hσ, e, h'⟩ := h'
      exact ⟨fun s => (σ s).2, fun s => (σ s).1, ⟨hσ.continuousOn.snd, hσ.continuousOn.fst,
        fun s hs => Canon.MarkedSurface.innerDomain_subset _ (hσ.isCrossing s hs).2.1,
        fun s hs => Canon.MarkedSurface.innerDomain_subset _ (hσ.isCrossing s hs).1,
        fun s hs => (hσ.isCrossing s hs).2.2.1.symm⟩, congrArg Prod.snd e, congrArg Prod.fst e,
        iff_of_false hlt.not_ge h'.not_ge⟩

/-- The family of links with the curves of a family of diagrams and heights carried along it. -/
def IsDiagramFamily.linkFamily (h : IsDiagramFamily a Φ)
    (hg : ∀ i j q, IsCrossing a Φ i j 0 q → g i q.1 ≠ g j q.2)
    (hΦ : ∀ i s, Φ i (projIcc 0 1 zero_le_one s) = Φ i s) (H : C(unitInterval, Fin n → C(ℝ, ℝ)))
    (hH : ∀ s : unitInterval, H s ∈ carriedHeights a Φ g s) : LinkFamily S where
  numCurves := n
  isArc := a
  curve := Φ
  height i s t := H (projIcc 0 1 zero_le_one s) i t
  isTransverse := h.isTransverse
  continuous_height i s := (H (projIcc 0 1 zero_le_one s) i).continuous
  periodic_height i s hi := (hH _).1 i hi
  height_ne s i j t ht u hu he hne := by
    have hc : IsCrossing a Φ i j (projIcc 0 1 zero_le_one s) (t, u) :=
      ⟨ht, hu, by rw [hΦ, hΦ]; exact he, hne⟩
    rcases hc.carriedOver h hg (projIcc (0 : ℝ) 1 zero_le_one s).2 with h' | h'
    exacts [((hH _).2.2 i j _ h').ne', ((hH _).2.2 j i _ h').ne]
  contMDiffOn := h.contMDiffOn
  continuousOn_height i := (((continuous_apply i).comp (H.continuous.comp
    (continuous_projIcc.comp continuous_fst))).eval continuous_snd).continuousOn
  height_end_lt_iff s s' i j b d hi hj he := by
    rw [(hH _).2.1 i hi, (hH _).2.1 i hi, (hH _).2.1 j hj, (hH _).2.1 j hj]

/-- The smooth step as a change of the times of a homotopy. -/
def timeChange : unitInterval ≃o unitInterval :=
  StrictMono.orderIsoOfSurjective (fun s => (⟨Real.smoothTransition s,
      Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩ : unitInterval))
    (fun s t h => Canon.smoothTransition_strictMonoOn s.2 t.2 h) fun s =>
    mem_range_of_exists_le_of_exists_ge
      ((Real.smoothTransition.continuous.comp continuous_subtype_val).subtype_mk _)
      ⟨0, Real.smoothTransition.zero.trans_le s.2.1⟩ ⟨1, s.2.2.trans Real.smoothTransition.one.ge⟩

/-- The change of times keeps the first time. -/
theorem timeChange_zero : timeChange 0 = 0 := Subtype.ext Real.smoothTransition.zero

/-- The change of times keeps the last time. -/
theorem timeChange_one : timeChange 1 = 1 := Subtype.ext Real.smoothTransition.one

variable [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)]

/-- An official isotopy through inner curves is a family of diagrams. -/
theorem isDiagramFamily_timeChange {n : ℕ} {a : Fin n → Bool}
    {G : Fin n → unitInterval → MarkedCurve (𝓡∂ 2) S.carrier (S.marked : Set S.carrier)}
    (hG : IsCurveIsotopy G) (ha : ∀ i, (!(G i 0).loop) = a i) (hI : ∀ i s, IsInnerCurve (G i s)) :
    IsDiagramFamily a fun i s => (G i (timeChange (projIcc 0 1 zero_le_one s))).toFun := by
  have hl : ∀ i s, (!(G i s).loop) = a i := fun i s => by rw [(hG.1 i).1 s, ha]
  refine ⟨fun i => ?_, fun s => ?_⟩
  · have h := (hG.1 i).2.1
    rw [← Export.paramDomain_eq_domain, ha] at h
    have hc : ContDiff ℝ ∞ fun x : ℝ × ℝ => (Real.smoothTransition x.1, x.2) :=
      (Real.smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd
    refine (h.comp hc.contMDiff.contMDiffOn fun x hx =>
      ⟨⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩, hx.2⟩).congr fun x _ => ?_
    refine congrArg (fun s => (G i s).toFun x.2) (Subtype.ext ?_)
    rw [projIcc_of_mem _ ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩]
    exact Real.smoothTransition.projIcc
  · have h := (isTransverseMulticurve_iff fun i => G i (timeChange (projIcc 0 1 zero_le_one s))).2
      ⟨hG.2 _, fun i => hI i _⟩
    simpa only [hl] using h

/-- An official curve is its official parametrisation. -/
theorem officialCurve_toFun (c : MarkedCurve (𝓡∂ 2) S.carrier (S.marked : Set S.carrier)) :
    officialCurve (!c.loop) c.toFun = c.toFun := funext fun t => by
  show officialCurve (!c.loop) c.toFun t = c.toFun t
  cases hi : c.loop
  exacts [(c.2.2.1 hi t).symm, rfl]

/-- **An official homotopy through inner curves is a family of links.** -/
theorem exists_linkFamily_of_isInnerCurve {L L' : Link S} (e : Fin L.numCurves ≃ Fin L'.numCurves)
    {G : Fin L.numCurves → unitInterval → MarkedCurve (𝓡∂ 2) S.carrier (S.marked : Set S.carrier)}
    (hG : IsCurveIsotopy G) (hI : ∀ i s, IsInnerCurve (G i s))
    (hG0 : ∀ i, G i 0 = toMarkedCurve L.toCurveDiagram i)
    (hG1 : ∀ i, G i 1 = toMarkedCurve L'.toCurveDiagram (e i))
    (hO : ∀ i j, ∀ t u : C(unitInterval, ℝ), (∀ s, t s ∈ paramDomain (L.isArc i) ∧
        u s ∈ paramDomain (L.isArc j) ∧ (G i s).toFun (t s) = (G j s).toFun (u s)) →
      (L.height j (u 0) ≤ L.height i (t 0) ↔ L'.height (e j) (u 1) ≤ L'.height (e i) (t 1))) :
    ∃ F : LinkFamily S, toMulticurveLink (F.link 0) = toMulticurveLink L ∧
      toMulticurveLink (F.link 1) = toMulticurveLink L' := by
  have ha : ∀ i, (!(G i 0).loop) = L.isArc i := fun i => by
    rw [hG0]
    exact Bool.not_not _
  have hl : ∀ i s, (!(G i s).loop) = L.isArc i := fun i s => by rw [(hG.1 i).1 s, ha]
  have hΦ := isDiagramFamily_timeChange hG ha hI
  set Φ := fun i s => (G i (timeChange (projIcc 0 1 zero_le_one s))).toFun with hΦdef
  have h0 : ∀ i, Φ i 0 = (toMarkedCurve L.toCurveDiagram i).toFun := fun i => by
    rw [← hG0]
    exact congrArg (fun s => (G i s).toFun) (by rw [projIcc_left]; exact timeChange_zero)
  have hg : ∀ i j q, IsCrossing L.isArc Φ i j 0 q → L.height i q.1 ≠ L.height j q.2 :=
    fun i j q hq => L.height_ne i j _ hq.1 _ hq.2.1 (by
      have h := hq.2.2.1
      rw [h0, h0] at h
      exact (eqOn_officialCurve _ _ (Canon.MarkedSurface.innerDomain_subset _ hq.1)).symm.trans
        (h.trans (eqOn_officialCurve _ _ (Canon.MarkedSurface.innerDomain_subset _ hq.2.1))))
      hq.2.2.2
  obtain ⟨H, hH⟩ := hΦ.exists_carriedHeights L.periodic_height hg
  let F := hΦ.linkFamily hg (fun i s => by simp only [hΦdef, projIcc_val]) H hH
  have hF : ∀ s i, (toMarkedCurve (F.link s).toCurveDiagram i).toFun = Φ i s ∧
      toMarkedCurve (F.link s).toCurveDiagram i = G i (timeChange (projIcc 0 1 zero_le_one s)) :=
    fun s i => by
      have h : officialCurve (L.isArc i) (Φ i s) = Φ i s := by
        rw [← hl i (timeChange (projIcc 0 1 zero_le_one s))]
        exact officialCurve_toFun _
      exact ⟨h, Subtype.ext (Prod.ext (by
        rw [← Bool.not_not (G i _).1.1]
        exact congrArg not (hl i _).symm) h)⟩
  refine ⟨F, toMulticurveLink_eq_iff.2 ⟨Equiv.refl _, fun i => ?_, fun i t ht j u hu he => ?_⟩,
    toMulticurveLink_eq_iff.2 ⟨e, fun i => ?_, fun i t ht j u hu he => ?_⟩⟩
  · rw [(hF 0 i).2, projIcc_left]
    exact (hG0 i).symm.trans (congrArg (G i) timeChange_zero.symm)
  · obtain ⟨τ, υ, -, rfl, rfl, h⟩ := exists_isCommonPath hΦ L.periodic_height hg
      ⟨le_rfl, zero_le_one⟩ (hH 0) (params_subset _ ht) (params_subset _ hu) he
    show _ ↔ H (projIcc 0 1 zero_le_one 0) j _ ≤ H (projIcc 0 1 zero_le_one 0) i _
    rw [projIcc_left]
    exact h.symm
  · rw [(hF 1 i).2, projIcc_right]
    exact (hG1 i).symm.trans (congrArg (G i) timeChange_one.symm)
  · obtain ⟨τ, υ, hp, rfl, rfl, h⟩ := exists_isCommonPath hΦ L.periodic_height hg
      ⟨zero_le_one, le_rfl⟩ (hH 1) (params_subset _ ht) (params_subset _ hu) he
    show _ ↔ H (projIcc 0 1 zero_le_one 1) j _ ≤ H (projIcc 0 1 zero_le_one 1) i _
    rw [projIcc_right]
    have hc : ∀ {f : ℝ → ℝ}, ContinuousOn f (Icc 0 1) →
        Continuous fun s : unitInterval => f (timeChange.symm s) := fun hf =>
      (continuousOn_iff_continuous_domRestrict.1 hf).comp timeChange.symm.continuous
    have hs : ∀ i s, Φ i (timeChange.symm s) = (G i s).toFun := fun i s => by
      simp only [hΦdef, projIcc_val, OrderIso.apply_symm_apply]
    have key := hO i j ⟨_, hc hp.continuousOn_left⟩ ⟨_, hc hp.continuousOn_right⟩ fun s =>
      ⟨hp.mem_left _ (timeChange.symm s).2, hp.mem_right _ (timeChange.symm s).2,
        (congrFun (hs i s) _).symm.trans ((hp.apply_eq _ (timeChange.symm s).2).trans
          (congrFun (hs j s) _))⟩
    simp only [ContinuousMap.coe_mk, timeChange.symm_apply_eq.2 timeChange_zero.symm,
      timeChange.symm_apply_eq.2 timeChange_one.symm] at key
    exact key.symm.trans h.symm

omit [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)] in
/-- The link with some of its curves run backwards. -/
def turnLink (L : Link S) (r : Fin L.numCurves → Bool) : Link S where
  numCurves := L.numCurves
  isArc := L.isArc
  curve i t := L.curve i (bif r i then 1 - t else t)
  isTransverse := isTransverseMulticurve_comp L.isTransverse fun i => isParamChange_turn _ _
  height i t := L.height i (bif r i then 1 - t else t)
  continuous_height i := by
    cases r i
    exacts [L.continuous_height i,
      (L.continuous_height i).comp (continuous_const.sub continuous_id)]
  periodic_height i hi t := by
    cases r i
    exacts [L.periodic_height i hi t, by
      simpa [sub_sub] using ((L.periodic_height i hi).sub_eq (1 - t))]
  height_ne i j t ht u hu he hne := L.height_ne i j _
    ((isParamChange_turn (L.isArc i) (r i)).mapsTo_innerDomain ht) _
    ((isParamChange_turn (L.isArc j) (r j)).mapsTo_innerDomain hu) he fun ⟨hij, hk⟩ =>
      hne ⟨hij, by
        subst hij
        exact (isParamChange_turn (L.isArc i) (r i)).exists_eq_add_int ht hu hk⟩

/-- The official curves of the turned link. -/
theorem toFun_turnLink (L : Link S) (r : Fin L.numCurves → Bool) (i : Fin L.numCurves) :
    (toMarkedCurve (turnLink L r).toCurveDiagram i).toFun = fun t =>
      (toMarkedCurve L.toCurveDiagram i).toFun (MulticurveLink.revParam (r i) t) := by
  refine (officialCurve_eq (a := L.isArc i) (r := r i) fun t _ => rfl).trans (funext fun t => ?_)
  cases hr : r i <;> simp [MulticurveLink.revParam, toMarkedCurve, MarkedCurve.toFun]

omit [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)] in
/-- The heights of the turned link. -/
theorem height_turnLink (L : Link S) (r : Fin L.numCurves → Bool) (i : Fin L.numCurves) (t : ℝ) :
    (turnLink L r).height i t = L.height i (MulticurveLink.revParam (r i) t) := by
  show L.height i _ = _
  cases r i <;> rfl

/-- An official homotopy gives a family of links, up to the directions of its last curves. -/
theorem exists_linkFamily_of_homotopic {L L' : Link S}
    (h : (toMulticurveLink L).Homotopic (toMulticurveLink L')) :
    ∃ (F : LinkFamily S) (r : Fin L'.numCurves → Bool),
      toMulticurveLink (F.link 0) = toMulticurveLink L ∧
      toMulticurveLink (F.link 1) = toMulticurveLink (turnLink L' r) := by
  obtain ⟨e₀, G₀, rev₀, h⟩ := homotopic_iff.1 h
  set e := (linkCurve L).trans (e₀.trans (linkCurve L').symm) with he
  obtain ⟨hG, hT, hO⟩ := (isLinkHomotopy_iff (e := e) (G := fun i => G₀ (linkCurve L i))
    (rev := fun i => rev₀ (linkCurve L i))).1 (by
      convert h using 2
      · ext x
        simp [he]
      · simp
      · simp)
  obtain ⟨P, hP⟩ := exists_isPush_boundary S
  have hP' := hP.isCurveIsotopy (u := fun s => s * (1 - s)) ⟨fun i => (hG i).1, hT⟩
    (contDiff_id.mul (contDiff_const.sub contDiff_id))
  let r : Fin L'.numCurves → Bool := fun k => rev₀ (linkCurve L (e.symm k))
  have hr : ∀ i, r (e i) = rev₀ (linkCurve L i) := fun i => by simp only [r, e.symm_apply_apply]
  have h1 : ∀ i, G₀ (linkCurve L i) 1 = toMarkedCurve (turnLink L' r).toCurveDiagram (e i) :=
    fun i => by
      have hl := loop_eq_of_toFun_eq (hG i).2.2
      exact Subtype.ext (Prod.ext hl ((hG i).2.2.trans
        ((toFun_turnLink L' r (e i)).trans (by rw [hr])).symm))
  have hP0 : ∀ i, P (((0 : unitInterval) : ℝ) * (1 - (0 : unitInterval))) (G₀ (linkCurve L i) 0) =
      toMarkedCurve L.toCurveDiagram i := fun i => by
    rw [Set.Icc.coe_zero, zero_mul, hP.time_zero]
    exact (hG i).2.1
  have hP1 : ∀ i, P (((1 : unitInterval) : ℝ) * (1 - (1 : unitInterval))) (G₀ (linkCurve L i) 1) =
      toMarkedCurve (turnLink L' r).toCurveDiagram (e i) := fun i => by
    rw [Set.Icc.coe_one, sub_self, mul_zero, hP.time_zero]
    exact h1 i
  refine (exists_linkFamily_of_isInnerCurve (L' := turnLink L' r) e hP' (fun i s => ?_) hP0 hP1
    fun i j t u h => ?_).imp fun F hF => ⟨r, hF⟩
  · rcases s.2.1.eq_or_lt with hs | hs
    · obtain rfl : s = 0 := Subtype.ext hs.symm
      rw [hP0]
      exact (isTransverseMulticurve_toMarkedCurve L.toCurveDiagram).2 i
    · rcases s.2.2.eq_or_lt with hs' | hs'
      · obtain rfl : s = 1 := Subtype.ext hs'
        rw [hP1]
        exact (isTransverseMulticurve_toMarkedCurve (turnLink L' r).toCurveDiagram).2 (e i)
      · exact hP.isInnerCurve _ (mul_pos hs (sub_pos.2 hs'))
  · refine (hO i j t u fun s => ⟨(h s).1, (h s).2.1, hP.toFun_eq_iff.1 (h s).2.2⟩).trans ?_
    have ht := fun i t => (congrArg (fun b => L'.height (e i) (MulticurveLink.revParam b t))
      (hr i)).symm.trans (height_turnLink L' r (e i) t).symm
    exact iff_of_eq (congrArg₂ (· ≤ ·) (ht j (u 1)) (ht i (t 1)))

/-- **Families of links are the official homotopies.**  Two links are officially homotopic exactly
if a family of links leads from the first to the second, up to the directions of its curves. -/
theorem homotopic_iff_exists_linkFamily {L L' : Link S} :
    (toMulticurveLink L).Homotopic (toMulticurveLink L') ↔
      ∃ (F : LinkFamily S) (r : Fin L'.numCurves → Bool),
        toMulticurveLink (F.link 0) = toMulticurveLink L ∧
        toMulticurveLink (F.link 1) = toMulticurveLink (turnLink L' r) := by
  refine ⟨exists_linkFamily_of_homotopic, fun ⟨F, r, h0, h1⟩ => ?_⟩
  obtain ⟨e, he, hh⟩ := toMulticurveLink_eq_iff.1 h1
  have hF := isDiagramFamily_linkFamily F
  rw [← h0]
  refine homotopic_iff.2 ⟨_, _, _, (isLinkHomotopy_iff (L := F.link 0) (L' := L') (e := e)
    (rev := fun i => r (e i))).2 ⟨fun i => ⟨isRegularHomotopy_toMarkedCurve hF i, rfl,
      (congrArg MarkedCurve.toFun (he i)).symm.trans (toFun_turnLink L' r (e i))⟩,
      fun s => (isTransverseMulticurve_toMarkedCurve (F.link s).toCurveDiagram).1,
      fun i j t u h => (height_le_iff_of_toFun_eq F h).trans ?_⟩⟩
  have hA : ∀ i, (turnLink L' r).isArc (e i) = (F.link 1).isArc i := fun i =>
    Bool.not_inj (congrArg MarkedCurve.loop (he i))
  have hn : ∀ i t, t ∈ paramDomain ((F.link 1).isArc i) →
      (turnLink L' r).height (e i) (MulticurveLink.normParam (!(F.link 1).isArc i) t) =
        L'.height (e i) (MulticurveLink.revParam (r (e i)) t) := fun i t ht => by
    have h := (normParam_apply (turnLink L' r) (i := e i) (t := t) (by rwa [hA])).2.2
    rw [hA] at h
    exact h.trans (height_turnLink L' r (e i) t)
  obtain ⟨ht, hu, he'⟩ := h 1
  obtain ⟨h1, h2, h3⟩ := normParam_apply (F.link 1) ht
  obtain ⟨h4, h5, h6⟩ := normParam_apply (F.link 1) hu
  have hc := fun i => eqOn_officialCurve (F.isArc i) (F.curve i 1)
  have key := hh i _ h1 j _ h4
    (h2.trans (((hc i ht).symm.trans (he'.trans (hc j hu))).trans h5.symm))
  rw [h3, h6] at key
  exact key.symm.trans (iff_of_eq (congrArg₂ (· ≤ ·) (hn j _ hu) (hn i _ ht)))

end Published2.Links.MarkedSurface
