/-
A bend off a knot stabilises every diagram placed at the side.
-/
import Canon.Bridge.Proofs.Heegaard.Stable.BendNode
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.ClearBend
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.PlacedMove
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.SurfaceOfSide
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MOV.Proofs.BendDiscs
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MOV.Proofs.StabilisedFamilies

/-!
# Bends stabilise placed diagrams

On the surface of a bend the carried circles, together with the two ovals, make a pointed diagram
placed at the bend, and this diagram is a stabilisation of the one placed at the side. A bend off
a knot is first moved, keeping the knot, off the circles, so it stabilises every diagram placed
at the side for the knot.

## Main results

* `FloerAnalysis.MOV.exists_stabilisation`: the stabilisation at a bend off the diagram;
* `FloerAnalysis.MOV.exists_isKnotPlaced_stabilisation`: a bend off a knot stabilises.
-/

noncomputable section

open Set Metric Filter Function
open scoped Manifold ContDiff Topology

namespace FurtherProofs.RationalSurgery.FloerAnalysis.MOV

open _root_.FloerAnalysis _root_.FloerAnalysis.MOV
open FurtherProofs.RationalSurgery
open Canon Canon.BirthModel _root_.Bridge.Stable BendLevel

variable {M : Canon.ClosedOrientedManifold 3}

/-- A product neighbourhood of the frontier of a set to which a low side is moved by flows, with
the set at the negative heights. -/
private theorem exists_collar {N : SplittingNode M} {U : Set M.carrier}
    (hU : IsFlowMovable 3 N.middle.lowSide U) :
    ∃ C : N.middle.surface.carrier × ℝ → M.carrier,
      IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ C ∧ Injective C ∧
        (∀ p t, C (p, t) ∈ U ↔ t < 0) ∧ range (Diag.level C) = frontier U := by
  induction hU with
  | refl =>
    refine ⟨N.middle.collar, N.middle.isLocalDiffeomorph, N.middle.injective, fun p t => ?_, ?_⟩
    · refine ⟨fun h => ?_, fun h => .inr ⟨(p, t), ⟨mem_univ _, h⟩, rfl⟩⟩
      rcases h with h | ⟨⟨q, r⟩, ⟨-, hr⟩, he⟩
      · have : N.middle.collar (p, t) ∈ (N.flow.lowGraph ∪ N.flow.highGraph)ᶜ :=
          N.middle.range_eq ▸ mem_range_self _
        exact absurd (Or.inl h) this
      · obtain ⟨-, rfl⟩ := Prod.ext_iff.1 (N.middle.injective he)
        exact hr
    · rw [N.middle.closure_lowSide.1]
      ext x
      simp [Diag.level]
  | @tail A B _ hAB ih =>
    obtain ⟨ψ, Y, hY, hψ, rfl⟩ := hAB
    obtain ⟨C, hC, hinj, hmem, hr⟩ := ih
    set h := hψ.timeDiffeo 1
    refine ⟨h ∘ C, h.isLocalDiffeomorph_diffeomorph_comp_iff.2 hC, h.injective.comp hinj,
      fun p t => h.injective.mem_set_image.trans (hmem p t), ?_⟩
    rw [show ψ 1 '' A = h '' A from rfl,
      show frontier (h '' A) = h '' frontier A from (h.toHomeomorph.image_frontier A).symm, ← hr]
    exact range_comp h (Diag.level C)

/-- Outside the chart of a bend a crossing out of the side is one out of the bend. -/
theorem CrossesOut.of_isBendChart {K : Circle → M.carrier} (hK : Continuous K)
    {U V : Set M.carrier} {ψ : OpenPartialHomeomorph M.carrier Space}
    (h : IsBendChart (range K) U V ψ) {p : M.carrier} (hp : CrossesOut K U p) :
    CrossesOut K V p ∧ ∀ᶠ y in 𝓝 p, (y ∈ V ↔ y ∈ U) ∧ (y ∈ closure V ↔ y ∈ closure U) := by
  obtain ⟨θ, hθ, hev⟩ := hp
  have hout : p ∈ ψ.source → 46 < ‖ψ p‖ := fun hs =>
    absurd ⟨_, hθ⟩ (disjoint_left.1 h.2.2.2.2 hs)
  have hagree : ∀ᶠ y in 𝓝 p, (y ∈ V ↔ y ∈ U) ∧ (y ∈ closure V ↔ y ∈ closure U) :=
    (h.eventually_mem_iff hout).eventually_nhds.mono fun y hy =>
      ⟨hy.self_of_nhds, by simp only [mem_closure_iff_frequently]; exact frequently_congr hy⟩
  refine ⟨⟨θ, hθ, ?_⟩, hagree⟩
  have hlim : ∀ σ : ℝ, Tendsto (fun u => K (Circle.exp (θ + σ * u))) (𝓝[>] (0 : ℝ)) (𝓝 p) :=
    fun σ => ((show Continuous fun u : ℝ => K (Circle.exp (θ + σ * u)) by fun_prop).tendsto' 0 p
      (by simpa using hθ)).mono_left nhdsWithin_le_nhds
  filter_upwards [hev, (hlim 1).eventually hagree, (hlim (-1)).eventually hagree] with u hu h1 h2
  simp only [one_mul, neg_one_mul, ← sub_eq_add_neg] at h1 h2
  exact ⟨fun hc => hu.1 (h1.2.1 hc), h2.1.2 hu.2⟩

/-- Outside the chart of a bend a crossing into the side is one into the bend. -/
theorem CrossesIn.of_isBendChart {K : Circle → M.carrier} (hK : Continuous K)
    {U V : Set M.carrier} {ψ : OpenPartialHomeomorph M.carrier Space}
    (h : IsBendChart (range K) U V ψ) {p : M.carrier} (hp : CrossesIn K U p) :
    CrossesIn K V p := by
  obtain ⟨θ, hθ, hev⟩ := hp
  have hout : p ∈ ψ.source → 46 < ‖ψ p‖ := fun hs =>
    absurd ⟨_, hθ⟩ (disjoint_left.1 h.2.2.2.2 hs)
  have hagree : ∀ᶠ y in 𝓝 p, (y ∈ V ↔ y ∈ U) ∧ (y ∈ closure V ↔ y ∈ closure U) :=
    (h.eventually_mem_iff hout).eventually_nhds.mono fun y hy =>
      ⟨hy.self_of_nhds, by simp only [mem_closure_iff_frequently]; exact frequently_congr hy⟩
  refine ⟨θ, hθ, ?_⟩
  have hlim : ∀ σ : ℝ, Tendsto (fun u => K (Circle.exp (θ + σ * u))) (𝓝[>] (0 : ℝ)) (𝓝 p) :=
    fun σ => ((show Continuous fun u : ℝ => K (Circle.exp (θ + σ * u)) by fun_prop).tendsto' 0 p
      (by simpa using hθ)).mono_left nhdsWithin_le_nhds
  filter_upwards [hev, (hlim 1).eventually hagree, (hlim (-1)).eventually hagree] with u hu h1 h2
  simp only [one_mul, neg_one_mul, ← sub_eq_add_neg] at h1 h2
  exact ⟨h1.1.2 hu.1, fun hc => hu.2 (h2.2.1 hc)⟩

/-- A bend in a chart off the circles and marks of a placed diagram stabilises it at the centre
of the chart, leaving the rest of the surface in place; the new circles are the ovals. -/
theorem exists_stabilisation [ConnectedSpace M.carrier] {N : SplittingNode M}
    {K U V : Set M.carrier}
    {ψ : OpenPartialHomeomorph M.carrier Space} (hU : IsFlowMovable 3 N.middle.lowSide U)
    (h : IsBendChart K U V ψ) {P : PointedDiagram} {z : Set P.Surface}
    {e : P.Surface → M.carrier} (hP : IsPlaced P K U e)
    (hl : ∀ i, Disjoint ψ.source (range (e ∘ P.lower i)))
    (hu : ∀ j, Disjoint ψ.source (range (e ∘ P.upper j)))
    (hw : Disjoint ψ.source (e '' (range P.w ∪ z))) :
    ∃ (Q : PointedDiagram) (e' : Q.Surface → M.carrier) (q : P.Surface)
      (φ : OpenPartialHomeomorph P.Surface Q.Surface),
      e q = ψ.symm 0 ∧ Q.k = P.k ∧ IsPlaced Q K V e' ∧ P.IsStabilisationAt z Q (φ '' z) q ∧
        P.IsStabilisationMap Q q φ ∧
        range Q.w = φ '' range P.w ∧
        (∀ x, (e x ∈ ψ.source → 71 ≤ ‖ψ (e x)‖) → x ∈ φ.source ∧ e' (φ x) = e x) ∧
        ∃ i j, range (e' ∘ Q.lower i) = ψ.symm '' range (ovalLoop 1 1) ∧
          range (e' ∘ Q.upper j) = ψ.symm '' range (ovalLoop (-1) 2) := by
  have hflat : IsFlatSide U := (isFlatSide_lowSide N).of_isFlowMovable hU
  -- the surface of the bend
  obtain ⟨C₁, hC₁, hC₁inj, -, hC₁r⟩ := exists_collar hU
  have hι : Topology.IsEmbedding (Diag.level C₁) :=
    (Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap hC₁.contMDiff.continuous hC₁inj
      hC₁.isOpenMap).isEmbedding.comp (isEmbedding_prodMkLeft (0 : ℝ))
  have hgen : P.genus = N.genus := P.isOfType.genus_unique
    (Surface.IsOfType.of_homeomorph (isOfType_middle N)
      ((hι.toHomeomorph.trans (Homeomorph.setCongr (hC₁r.trans hP.range_eq.symm))).trans
        hP.isEmbedding.toHomeomorph.symm))
  obtain ⟨N', hN', hVN⟩ := IsBend.exists_node hU (⟨ψ, h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩ : IsBend U V)
  obtain ⟨S, i₁, i₂, i₃, i₄, e', hS, hemb, hsm, himm, hr, hor⟩ :=
    exists_surface (IsFlowMovable.symm hVN)
  have := hS.compactSpace
  obtain ⟨q, φ, a, b, c, hq, hsrc, htgt, hφ, hφ', hor', hae, hbe, hea, heb, hab, hX, hba, hfix⟩ :=
    exists_bendIdentification hflat h hP.isEmbedding hP.contMDiff hP.injective_mfderiv hP.range_eq
      hP.oriented hemb hsm himm hr hor
  have hsrc' : ∀ x, x ≠ q → x ∈ φ.source := fun x hx => hsrc ▸ hx
  have hq0 : ψ.symm 0 ∈ ψ.source := ψ.map_target (h.2.1 (mem_closedBall_self (by norm_num)))
  -- the old circles and marks are off the centre
  have hlq : ∀ i u, P.lower i u ≠ q := fun i u e0 =>
    disjoint_left.1 (hl i) hq0 ⟨u, by rw [comp_apply, e0, hq]⟩
  have huq : ∀ i u, P.upper i u ≠ q := fun i u e0 =>
    disjoint_left.1 (hu i) hq0 ⟨u, by rw [comp_apply, e0, hq]⟩
  have hwq : ∀ x ∈ range P.w ∪ z, x ≠ q := fun x hx e0 =>
    disjoint_left.1 hw hq0 ⟨x, hx, by rw [e0, hq]⟩
  have hqc : q ∉ (⋃ i, range (P.lower i)) ∪ (⋃ j, range (P.upper j)) ∪ range P.w ∪ z := by
    simp only [mem_union, mem_iUnion, mem_range, not_or, not_exists]
    exact ⟨⟨⟨hlq, huq⟩, fun m hm => hwq _ (.inl ⟨m, hm⟩) rfl⟩, fun hm => hwq q (.inr hm) rfl⟩
  -- the stabilised diagram
  have := hemb.t2Space
  have hwne : ∀ m, P.w m ≠ q := fun m => hwq _ (.inl (mem_range_self m))
  let lo : Fin (P.d + 1) → Circle → S := Fin.cons a fun i => φ ∘ P.lower i
  let up : Fin (P.d + 1) → Circle → S := Fin.cons b fun j => φ ∘ P.upper j
  have hlo : INV.IsPointedFamily (φ ∘ P.w) lo := isPointedFamily_stabilised hφ hor' hsrc htgt hae
    hba (INV.isPointedFamily_lower P) (fun hm => hqc (.inl (.inl (.inl hm)))) hwne
  have hup : INV.IsPointedFamily (φ ∘ P.w) up := isPointedFamily_stabilised hφ hor' hsrc
    (B := range a) (by rw [htgt, union_comm]) hbe
    (by
      rw [htgt, union_comm]
      exact sdiff_subset_closure_compl hae.contMDiff
        (isCompact_range hbe.contMDiff.continuous).isClosed)
    (INV.isPointedFamily_upper P) (fun hm => hqc (.inl (.inl (.inr hm)))) hwne
  let Q : PointedDiagram :=
    { genus := P.genus + 1
      k := P.k
      d := P.d + 1
      d_add_one := by have := P.d_add_one; omega
      d_pos := Nat.succ_pos _
      Surface := S
      isOfType := by rw [hgen, ← hN']; exact hS
      lower := lo
      upper := up
      w := φ ∘ P.w
      lower_isSmoothEmbedding := hlo.isSmoothEmbedding
      upper_isSmoothEmbedding := hup.isSmoothEmbedding
      lower_disjoint := hlo.disjoint
      upper_disjoint := hup.disjoint
      transverse := crosses_stabilised hφ hor' htgt hX
        (fun i => (P.lower_isSmoothEmbedding i).contMDiff)
        (fun j => (P.upper_isSmoothEmbedding j).contMDiff) (fun i u => hsrc' _ (hlq i u))
        (fun j u => hsrc' _ (huq j u)) P.transverse
      w_injective := fun m m' hmm =>
        P.w_injective (φ.injOn (hsrc' _ (hwne m)) (hsrc' _ (hwne m')) hmm)
      w_notMem := fun m h => h.elim (hlo.notMem m) (hup.notMem m)
      lower_component := hlo.component
      upper_component := hup.component }
  have hlor : range (range ∘ lo) = insert (range a) (range fun i => range (φ ∘ P.lower i)) := by
    rw [Fin.comp_cons]
    exact Fin.range_cons _ _
  have hupr : range (range ∘ up) = insert (range b) (range fun j => range (φ ∘ P.upper j)) := by
    rw [Fin.comp_cons]
    exact Fin.range_cons _ _
  refine ⟨Q, e', q, φ, hq, rfl,
    { isEmbedding := hemb
      contMDiff := hsm
      injective_mfderiv := himm
      range_eq := hr
      oriented := hor
      lower_null := Fin.cases ?_ fun i => ?_
      upper_null := Fin.cases ?_ fun j => ?_ }, ?_,
    ⟨0, 0, c, fun hm => hqc (.inl hm), hab, hsrc, htgt, hφ, hφ', hor', hlor, hupr⟩,
    range_comp φ P.w, hfix, 0, 0,
    (congrArg range (funext hea)).trans (range_comp ψ.symm _),
    (congrArg range (funext heb)).trans (range_comp ψ.symm _)⟩
  · obtain ⟨F, hF, hFb⟩ := exists_disc_oval_lower h
    exact ⟨F, hF, fun ζ u hu => (hFb ζ u hu).trans (hea u).symm⟩
  · obtain ⟨F, hF, hFb⟩ := exists_disc_lower h _ (hl i) (hP.lower_null i)
    exact ⟨F, hF, fun ζ u hu => (hFb ζ u hu).trans
      (hfix _ fun hs => absurd ⟨u, rfl⟩ (disjoint_left.1 (hl i) hs)).2.symm⟩
  · obtain ⟨F, hF, hFb⟩ := exists_disc_oval_upper h
    exact ⟨F, hF, fun ζ u hu => (hFb ζ u hu).trans (heb u).symm⟩
  · obtain ⟨F, hF, hFb⟩ := exists_disc_upper h _ (hu j) (hP.upper_null j)
    exact ⟨F, hF, fun ζ u hu' => (hFb ζ u hu').trans
      (hfix _ fun hs => absurd ⟨u, rfl⟩ (disjoint_left.1 (hu j) hs)).2.symm⟩
  · exact ⟨0, 0, c, φ, hqc, hab, hsrc, htgt, hφ, hφ', hor', hlor, hupr,
      (range_comp φ P.w).symm, rfl⟩

/-- A diagram placed at the bent side, equal to the given one off the chart of the bend, is
placed there for the knot, with the marks carried along. -/
theorem IsKnotPlaced.of_isBendChart {K : Circle → M.carrier} (hK : Continuous K)
    {U V : Set M.carrier} {ψ : OpenPartialHomeomorph M.carrier Space}
    (hψ : IsBendChart (range K) U V ψ) {P Q : PointedDiagram} {y : Set P.Surface}
    {e : P.Surface → M.carrier} (hP : IsKnotPlaced P y K U e) {e' : Q.Surface → M.carrier}
    {φ : P.Surface → Q.Surface} (hk : Q.k = P.k) (hQ : IsPlaced Q (range K) V e')
    (hQw : range Q.w = φ '' range P.w) (hfix : ∀ x, e x ∉ ψ.source → e' (φ x) = e x) :
    IsKnotPlaced Q (φ '' y) K V e' := by
  have hmark : ∀ x ∈ range P.w ∪ y, e' (φ x) = e x := fun x hx => hfix x fun hs =>
    disjoint_left.1 hψ.2.2.2.2 hs ((hP.inter_eq.ge (mem_image_of_mem e hx)).1)
  refine
    { toIsPlaced := hQ
      k_eq_one := hk.trans hP.k_eq_one
      subsingleton := hP.subsingleton.image φ
      crossesOut := fun i => by
        obtain ⟨x, hx, hxi⟩ := hQw.le (mem_range_self i)
        obtain ⟨m, rfl⟩ := hx
        rw [← hxi, hmark _ (.inl (mem_range_self m))]
        exact ((hP.crossesOut m).of_isBendChart hK hψ).1
      crossesIn := by
        rintro - ⟨x, hx, rfl⟩
        rw [hmark x (.inr hx)]
        exact (hP.crossesIn x hx).of_isBendChart hK hψ
      inter_eq := ?_ }
  rw [hQw, ← image_union, image_image, image_congr (g := e) hmark, ← hP.inter_eq]
  ext x
  simp only [mem_inter_iff, and_congr_right_iff]
  exact fun hx => hψ.mem_frontier_iff fun hs => absurd hx (disjoint_left.1 hψ.2.2.2.2 hs)

/-- A bend off a knot of a side stabilises every diagram placed at that side for the knot. -/
theorem exists_isKnotPlaced_stabilisation [ConnectedSpace M.carrier] {K : Circle → M.carrier}
    (hK : Topology.IsEmbedding K)
    {U V : Set M.carrier} (hU : IsKnotSide K U) (hb : IsBendOff (range K) U V)
    (P : PointedDiagram) (y : Set P.Surface) (e : P.Surface → M.carrier)
    (hP : IsKnotPlaced P y K U e) :
    ∃ (Q : PointedDiagram) (y' : Set Q.Surface) (e' : Q.Surface → M.carrier),
      IsKnotPlaced Q y' K V e' ∧ P.IsStabilisation y Q y' := by
  obtain ⟨V', ψ, hψ, hl, hu, hm, -⟩ := exists_clearBend hK hU hb hP
  obtain ⟨N, -, hN⟩ := hU
  have hw : Disjoint ψ.source (e '' (range P.w ∪ y)) := by
    rw [← hP.inter_eq]
    exact hψ.2.2.2.2.mono_right inter_subset_left
  obtain ⟨Q, e', q, φ, -, hk, hQ, hst, -, hQw, hfix, -⟩ :=
    exists_stabilisation hN.isFlowMovable hψ hP.toIsPlaced hl hu hw
  have hplaced := hP.of_isBendChart hK.continuous hψ hk hQ hQw fun x hx =>
    (hfix x fun hs => absurd hs hx).2
  obtain ⟨e'', he''⟩ := hplaced.move hK hm
  exact ⟨Q, _, e'', he'', (PointedDiagram.isStabilisation_iff P y Q _).2 ⟨q, hst⟩⟩

end FurtherProofs.RationalSurgery.FloerAnalysis.MOV

end
