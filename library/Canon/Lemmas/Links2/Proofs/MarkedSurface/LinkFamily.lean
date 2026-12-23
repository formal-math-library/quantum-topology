/-
Families of links in the proofs, and official homotopies of links.
-/
import Canon.Lemmas.Links2.Proofs.MarkedSurface.CommonPath
import Canon.Lemmas.Links2.Proofs.MarkedSurface.MulticurveLink
import Canon.Other.Proofs.Lemmas.Skein.MullerTrace.LinkFamily

/-!
# Families of links

The proofs move a link in the thickened surface by a family of curves with heights
(`Canon.MarkedSurface.LinkFamily`).  Officially the curves alone are moved, and the order of the
heights is compared along the common points (`Skein.MulticurveLink.Homotopic`).  A family of links
is an official homotopy from its first to its last link (`isLinkHomotopy_linkFamily`).  That all
official homotopies arise in this way is proved in `LinkHomotopy`.
-/

noncomputable section

open Set Filter Skein Skein.HomotopicMulticurves
open scoped Manifold ContDiff Topology

namespace Published2.Links.MarkedSurface

open Canon.MarkedSurface (CurveDiagram Link LinkFamily paramDomain innerDomain endParam)

variable {S : Canon.MarkedSurface}

/-- The curves of a family of links form a family of diagrams. -/
theorem isDiagramFamily_linkFamily (F : LinkFamily S) : IsDiagramFamily F.isArc F.curve :=
  ⟨F.contMDiffOn, F.isTransverse⟩

/-- Along a common point of two strands the order of the heights does not change. -/
theorem height_le_iff_of_isCommonPath {F : LinkFamily S} {i j : Fin F.numCurves} {I : Set ℝ}
    {τ υ : ℝ → ℝ} (hp : IsCommonPath F.isArc F.curve i j I τ υ) (hI : IsPreconnected I) {s s' : ℝ}
    (hs : s ∈ I) (hs' : s' ∈ I) : F.height j s (υ s) ≤ F.height i s (τ s) ↔
      F.height j s' (υ s') ≤ F.height i s' (τ s') := by
  refine hI.induction₂ (fun s s' => F.height j s (υ s) ≤ F.height i s (τ s) ↔
    F.height j s' (υ s') ≤ F.height i s' (τ s')) (fun s₀ hs₀ => ?_)
    (fun _ _ _ _ _ _ h h' => h.trans h') (fun _ _ _ _ h => h.symm) hs hs'
  rcases hp.eventually (isDiagramFamily_linkFamily F) hs₀ with
    ⟨rfl, k, hk, h⟩ | ⟨hi, hj, c, d, -, h⟩ | h
  · have key : ∀ s, υ s = τ s + k → F.height i s (υ s) ≤ F.height i s (τ s) := fun s h => by
      rw [h, apply_add_int (F.periodic_height i s) hk]
    exact h.mono fun s h' => iff_of_true (key _ (h.self_of_nhdsWithin hs₀)) (key s h')
  · obtain ⟨hc, hd⟩ := Prod.ext_iff.1 (h.self_of_nhdsWithin hs₀)
    have he := hp.apply_eq s₀ hs₀
    rw [show τ s₀ = endParam c from hc, show υ s₀ = endParam d from hd] at he ⊢
    refine h.mono fun s h' => ?_
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h'
    rw [show τ s = endParam c from h1, show υ s = endParam d from h2, ← not_lt, ← not_lt,
      F.height_end_lt_iff s₀ s i j c d hi hj he]
  · obtain ⟨h1, h2, h3, h4⟩ := h.self_of_nhdsWithin hs₀
    have hne := F.height_ne s₀ i j _ h1 _ h2 h3 h4
    have hmem : ∀ᶠ s in 𝓝[I] s₀, s ∈ I := eventually_mem_nhdsWithin
    have hid : Tendsto (fun s : ℝ => s) (𝓝[I] s₀) (𝓝 s₀) := tendsto_id'.2 nhdsWithin_le_nhds
    have hti := (F.continuousOn_height i (s₀, τ s₀) ⟨trivial, hp.mem_left s₀ hs₀⟩).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨hid.prodMk_nhds (hp.continuousOn_left s₀ hs₀).tendsto,
        hmem.mono fun s hs => ⟨trivial, hp.mem_left s hs⟩⟩)
    have htj := (F.continuousOn_height j (s₀, υ s₀) ⟨trivial, hp.mem_right s₀ hs₀⟩).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨hid.prodMk_nhds (hp.continuousOn_right s₀ hs₀).tendsto,
        hmem.mono fun s hs => ⟨trivial, hp.mem_right s hs⟩⟩)
    rcases hne.lt_or_gt with h | h
    · exact (hti.eventually_lt htj h).mono fun s h' => iff_of_false h.not_ge h'.not_ge
    · exact (htj.eventually_lt hti h).mono fun s h' => iff_of_true h.le h'.le

variable [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)] {L L' : Link S}

open MulticurveLink (strandAt normParam revParam)

omit [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)] in
/-- The counted parameter of a strand: the curve and the heights have the same values there. -/
theorem normParam_apply (L : Link S) {i : Fin L.numCurves} {t : ℝ}
    (ht : t ∈ paramDomain (L.isArc i)) :
    normParam (!L.isArc i) t ∈ MarkedCurve.params (!L.isArc i) ∧
      L.curve i (normParam (!L.isArc i) t) = L.curve i t ∧
      L.height i (normParam (!L.isArc i) t) = L.height i t := by
  cases hi : L.isArc i
  · refine ⟨by simp [MarkedCurve.params, normParam, Int.fract_nonneg, Int.fract_lt_one], ?_, ?_⟩
    · have h := (L.isTransverse.periodic hi).sub_int_mul_eq ⌊t⌋ (x := t)
      rwa [mul_one] at h
    · have h := (L.periodic_height i hi).sub_int_mul_eq ⌊t⌋ (x := t)
      rwa [mul_one] at h
  · rw [hi] at ht
    exact ⟨ht, rfl, rfl⟩

open Classical in
/-- The curves of a link of the proofs as the members of the official link. -/
def linkCurve (L : Link S) : Fin L.numCurves ≃ (toMulticurveLink L).curves :=
  memberEquiv (toMarkedCurve L.toCurveDiagram)

open Classical in
/-- A member of the official link is the official curve with its number. -/
theorem linkCurve_fst (L : Link S) (i : Fin L.numCurves) :
    (linkCurve L i).1 = toMarkedCurve L.toCurveDiagram i :=
  memberEquiv_fst _ i

open Classical in
/-- Of two strands through one point the first is officially at or above the second exactly if it is
not lower. -/
theorem over_strandAt_iff {i j : Fin L.numCurves} {t u : ℝ} (ht : t ∈ paramDomain (L.isArc i))
    (hu : u ∈ paramDomain (L.isArc j)) (he : L.curve i t = L.curve j u) :
    (toMulticurveLink L).Over (strandAt (linkCurve L i) t) (strandAt (linkCurve L j) u) ↔
      L.height j u ≤ L.height i t := by
  have hl : ∀ i t, strandAt (linkCurve L i) t = (linkCurve L i, normParam (!L.isArc i) t) :=
    fun i t => by
      rw [strandAt, linkCurve_fst]
      rfl
  obtain ⟨h1, h2, h3⟩ := normParam_apply L ht
  obtain ⟨h4, h5, h6⟩ := normParam_apply L hu
  rw [hl, hl]
  refine over_toMulticurveLink_iff.trans ?_
  rw [and_iff_right h1, and_iff_right h4, h2, h5, and_iff_right he, h3, h6]

open Classical in
/-- The bijection `e` of the curves, the homotopies `G` of the curves and the reversals `rev` form
an official homotopy from the link `X` to the link `Y`. -/
def IsLinkHomotopy (X Y : MulticurveLink (𝓡∂ 2) (S.marked : Set S.carrier))
    (e : X.curves ≃ Y.curves)
    (G : X.curves → unitInterval → MarkedCurve (𝓡∂ 2) S.carrier (S.marked : Set S.carrier))
    (rev : X.curves → Bool) : Prop :=
  (∀ x, MarkedCurve.IsRegularHomotopy (G x) ∧ G x 0 = x.1 ∧
    (G x 1).toFun = fun t => (e x).1.toFun (revParam (rev x) t)) ∧
  (∀ s, Skein.IsTransverseMulticurve (Finset.univ.val.map fun x => G x s)) ∧
  ∀ x y, ∀ t u : C(unitInterval, ℝ),
    (∀ s, t s ∈ MarkedCurve.domain x.1.loop ∧ u s ∈ MarkedCurve.domain y.1.loop ∧
      (G x s).toFun (t s) = (G y s).toFun (u s)) →
    (X.Over (strandAt x (t 0)) (strandAt y (u 0)) ↔
      Y.Over (strandAt (e x) (revParam (rev x) (t 1))) (strandAt (e y) (revParam (rev y) (u 1))))

/-- Links are officially homotopic exactly if there is such a homotopy. -/
theorem homotopic_iff {X Y : MulticurveLink (𝓡∂ 2) (S.marked : Set S.carrier)} :
    X.Homotopic Y ↔ ∃ e G rev, IsLinkHomotopy X Y e G rev := Iff.rfl

/-- Curves with the same values, up to the direction, are both loops or both arcs. -/
theorem loop_eq_of_toFun_eq {x y : MarkedCurve (𝓡∂ 2) S.carrier (S.marked : Set S.carrier)}
    {r : Bool} (h : x.toFun = fun t => y.toFun (revParam r t)) : x.loop = y.loop := by
  have hr : revParam r (revParam r 0) = 0 := by cases r <;> simp [revParam]
  cases hx : x.loop <;> cases hy : y.loop
  · rfl
  · exact absurd ((x.2.2.2.2.2.1 hx).1) (by
      rw [show x.1.2 0 = _ from congrFun h 0]
      exact y.2.2.2.2.2.2 _ (.inl hy))
  · refine absurd ((y.2.2.2.2.2.1 hy).1) ?_
    have := x.2.2.2.2.2.2 (revParam r 0) (.inl hx)
    rw [show x.1.2 (revParam r 0) = _ from congrFun h _, hr] at this
    exact this
  · rfl

open Classical in
/-- The official homotopies of the links of the proofs, for numbered curves. -/
theorem isLinkHomotopy_iff {e : Fin L.numCurves ≃ Fin L'.numCurves}
    {G : Fin L.numCurves → unitInterval → MarkedCurve (𝓡∂ 2) S.carrier (S.marked : Set S.carrier)}
    {rev : Fin L.numCurves → Bool} :
    IsLinkHomotopy (toMulticurveLink L) (toMulticurveLink L')
        ((linkCurve L).symm.trans (e.trans (linkCurve L'))) (fun x => G ((linkCurve L).symm x))
        (fun x => rev ((linkCurve L).symm x)) ↔
      (∀ i, MarkedCurve.IsRegularHomotopy (G i) ∧ G i 0 = toMarkedCurve L.toCurveDiagram i ∧
        (G i 1).toFun =
          fun t => (toMarkedCurve L'.toCurveDiagram (e i)).toFun (revParam (rev i) t)) ∧
      (∀ s, Skein.IsTransverseMulticurve (Finset.univ.val.map fun i => G i s)) ∧
      ∀ i j, ∀ t u : C(unitInterval, ℝ), (∀ s, t s ∈ paramDomain (L.isArc i) ∧
          u s ∈ paramDomain (L.isArc j) ∧ (G i s).toFun (t s) = (G j s).toFun (u s)) →
        (L.height j (u 0) ≤ L.height i (t 0) ↔ L'.height (e j) (revParam (rev j) (u 1)) ≤
          L'.height (e i) (revParam (rev i) (t 1))) := by
  have hdom : ∀ (L : Link S) i, MarkedCurve.domain (toMarkedCurve L.toCurveDiagram i).loop =
      paramDomain (L.isArc i) := fun L i => by
    rw [← Export.paramDomain_eq_domain]
    exact congrArg paramDomain (Bool.not_not _)
  refine (and_congr_left' ?_).trans (and_congr_right fun hG => and_congr ?_ ?_)
  · refine (linkCurve L).forall_congr_right.symm.trans (forall_congr' fun i => ?_)
    simp only [Equiv.trans_apply, Equiv.symm_apply_apply, linkCurve_fst]
  · refine forall_congr' fun s => iff_of_eq (congrArg _ ?_)
    rw [← Multiset.map_univ_val_equiv (linkCurve L).symm, Multiset.map_map]
    rfl
  · refine (linkCurve L).forall_congr_right.symm.trans (forall_congr' fun i => ?_)
    refine (linkCurve L).forall_congr_right.symm.trans (forall_congr' fun j => ?_)
    refine forall_congr' fun t => forall_congr' fun u => ?_
    simp only [Equiv.trans_apply, Equiv.symm_apply_apply, linkCurve_fst, hdom]
    refine forall_congr' fun h => ?_
    have h0 : ∀ i, EqOn (G i 0).toFun (L.curve i) (paramDomain (L.isArc i)) := fun i => by
      rw [(hG i).2.1]
      exact eqOn_officialCurve _ _
    have hA : ∀ i, L'.isArc (e i) = L.isArc i := fun i => by
      have h1 := loop_eq_of_toFun_eq (hG i).2.2
      rw [(hG i).1.1, (hG i).2.1] at h1
      exact (Bool.not_inj h1).symm
    have h1 : ∀ i, ∀ t ∈ paramDomain (L.isArc i),
        revParam (rev i) t ∈ paramDomain (L'.isArc (e i)) ∧
          (G i 1).toFun t = L'.curve (e i) (revParam (rev i) t) := fun i t ht => by
      have hr : revParam (rev i) t ∈ paramDomain (L'.isArc (e i)) := by
        rw [hA]
        cases hi : L.isArc i
        · trivial
        · rw [hi] at ht
          cases rev i
          exacts [ht, ⟨sub_nonneg.2 ht.2, sub_le_self 1 ht.1⟩]
      refine ⟨hr, (congrFun (hG i).2.2 t).trans (eqOn_officialCurve _ _ hr)⟩
    obtain ⟨ht0, hu0, he0⟩ := h 0
    obtain ⟨ht1, hu1, he1⟩ := h 1
    rw [over_strandAt_iff ht0 hu0 ((h0 i ht0).symm.trans (he0.trans (h0 j hu0))),
      over_strandAt_iff (h1 i _ ht1).1 (h1 j _ hu1).1
        ((h1 i _ ht1).2.symm.trans (he1.trans (h1 j _ hu1).2))]

/-- The curves of a smooth family of diagrams move by official homotopies. -/
theorem isRegularHomotopy_toMarkedCurve {n : ℕ} {a : Fin n → Bool} {Φ : Fin n → ℝ → ℝ → S.carrier}
    (h : IsDiagramFamily a Φ) (i : Fin n) : MarkedCurve.IsRegularHomotopy fun s : unitInterval =>
      toMarkedCurve (⟨n, a, fun i => Φ i s, h.isTransverse s⟩ : CurveDiagram S) i := by
  let X : unitInterval → CurveDiagram S := fun s => ⟨n, a, fun i => Φ i s, h.isTransverse s⟩
  have hX : ∀ s, EqOn (toMarkedCurve (X s) i).toFun (Φ i s) (paramDomain (a i)) :=
    fun s => eqOn_officialCurve (a i) (Φ i s)
  refine ⟨fun s => rfl, ?_, fun hi s => ?_⟩
  · rw [show MarkedCurve.domain (toMarkedCurve (X 0) i).loop = paramDomain (a i) by
      rw [← Export.paramDomain_eq_domain]; exact congrArg paramDomain (Bool.not_not _)]
    refine ((h.contMDiffOn i).mono (prod_mono_left (subset_univ _))).congr fun p hp => ?_
    rw [hX _ hp.2, projIcc_of_mem _ hp.1]
  · have hi : a i = true := by simpa using (show (!a i) = false from hi)
    have hend : ∀ b s, (toMarkedCurve (X s) i).toFun (endParam b) = Φ i 0 (endParam b) := fun b s =>
      (hX s (hi ▸ Canon.MarkedSurface.endParam_mem_paramDomain b)).trans
        (Canon.MarkedSurface.family_end_eq h.contMDiffOn_prod h.isTransverse hi b s 0)
    exact ⟨(hend false s).trans (hend false 0).symm, (hend true s).trans (hend true 0).symm⟩

omit [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)] in
/-- A continuous pair of parameters on the unit interval follows a common point. -/
theorem isCommonPath_projIcc {n : ℕ} {a : Fin n → Bool} {Φ : Fin n → ℝ → ℝ → S.carrier}
    {i j : Fin n} {t u : C(unitInterval, ℝ)} (h : ∀ s : unitInterval, t s ∈ paramDomain (a i) ∧
      u s ∈ paramDomain (a j) ∧ Φ i s (t s) = Φ j s (u s)) :
    IsCommonPath a Φ i j (Icc 0 1) (fun s => t (projIcc 0 1 zero_le_one s))
      fun s => u (projIcc 0 1 zero_le_one s) where
  continuousOn_left := (t.continuous.comp continuous_projIcc).continuousOn
  continuousOn_right := (u.continuous.comp continuous_projIcc).continuousOn
  mem_left s _ := (h _).1
  mem_right s _ := (h _).2.1
  apply_eq s hs := by
    rw [projIcc_of_mem _ hs]
    exact (h ⟨s, hs⟩).2.2

/-- During a family of links the order of the heights at a common point of the official curves does
not change. -/
theorem height_le_iff_of_toFun_eq (F : LinkFamily S) {i j : Fin F.numCurves}
    {t u : C(unitInterval, ℝ)} (h : ∀ s : unitInterval, t s ∈ paramDomain (F.isArc i) ∧
      u s ∈ paramDomain (F.isArc j) ∧ (toMarkedCurve (F.link s).toCurveDiagram i).toFun (t s) =
        (toMarkedCurve (F.link s).toCurveDiagram j).toFun (u s)) :
    F.height j 0 (u 0) ≤ F.height i 0 (t 0) ↔ F.height j 1 (u 1) ≤ F.height i 1 (t 1) := by
  have h1 := fun i (s : unitInterval) => eqOn_officialCurve (F.isArc i) (F.curve i s)
  have := height_le_iff_of_isCommonPath (isCommonPath_projIcc (Φ := F.curve) (t := t) (u := u)
    fun s => ⟨(h s).1, (h s).2.1, (h1 i s (h s).1).symm.trans ((h s).2.2.trans (h1 j s (h s).2.1))⟩)
    isPreconnected_Icc (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
  simp only [projIcc_left, projIcc_right] at this
  exact this

/-- **A family of links is an official homotopy** from its link at the time `0` to that at the time
`1`. -/
theorem isLinkHomotopy_linkFamily (F : LinkFamily S) : IsLinkHomotopy
    (toMulticurveLink (F.link 0)) (toMulticurveLink (F.link 1))
    ((linkCurve (F.link 0)).symm.trans
      ((Equiv.refl (Fin F.numCurves)).trans (linkCurve (F.link 1))))
    (fun x s => toMarkedCurve (F.link s).toCurveDiagram ((linkCurve (F.link 0)).symm x))
    fun _ => false :=
  (isLinkHomotopy_iff (L := F.link 0) (L' := F.link 1) (rev := fun _ => false)).2
    ⟨fun i => ⟨isRegularHomotopy_toMarkedCurve (isDiagramFamily_linkFamily F) i, rfl, rfl⟩,
      fun s => (isTransverseMulticurve_toMarkedCurve (F.link s).toCurveDiagram).1,
      fun _ _ _ _ => height_le_iff_of_toFun_eq F⟩

end Published2.Links.MarkedSurface
