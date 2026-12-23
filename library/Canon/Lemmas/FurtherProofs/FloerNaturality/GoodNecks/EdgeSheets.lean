/-
Discs of the split path with a sheet singled out near an edge of the strip.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.LiftHolomorphic
import Canon.Lemmas.FurtherProofs.FloerNaturality.GoodNecks.CarriedTwice
import Canon.Lemmas.FurtherProofs.FloerNaturality.GoodNecks.FullBlock
import Canon.Lemmas.FurtherProofs.FloerNaturality.GoodNecks.ModelSheets
import Canon.Lemmas.FurtherProofs.FloerNaturality.GoodNecks.StripSheet

/-!
# Sheets singled out near the edge

A disc of the split path may have, near the edge `s = 0` of the strip, a sheet in the piece of the
torus that is singled out: by a functional that it carries, or since the other points are constant.
Then this sheet is singled out everywhere, and it is constant at the crossing of the two coordinate
circles of the torus.

## Main results

* `FurtherProofs.FloerNaturality.forall_isCarried_crossing`: a functional carried near the edge.
* `FurtherProofs.FloerNaturality.forall_eq_of_constantOthers`: other points constant near the
  edge.
-/

open MeasureTheory Set Filter Topology SymmetricProductSpace HeegaardFloer Metric
open FloerAnalysis FloerAnalysis.GLUB FloerAnalysis.TR FloerAnalysis.Stab
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

/-- A disc with values in a closed set off finitely many points of the strip has all its values in
it. -/
theorem forall_mem_of_openStrip {X : Type*} [TopologicalSpace X]
    {u : C(closedBall (0 : ℂ) 1, X)} {E : Set (ℝ × ℝ)} (hE : E.Finite) {C : Set X}
    (hC : IsClosed C) (h : ∀ q ∈ openStrip \ E, stripForm u q ∈ C) (z : closedBall (0 : ℂ) 1) :
    u z ∈ C := by
  set xy := Complex.equivRealProdCLM
  set F : Set ℂ := (fun q => stripMap (xy.symm q)) '' E
  have hF : F.Finite := hE.image _
  have hm : MapsTo (diskExtension u) (ball 0 1 ∩ Fᶜ) C := fun z hz => by
    have hz1 := mem_ball_zero_iff.1 hz.1
    have hs : stripMap (xy.symm (xy (stripInv z))) = z := by
      rw [ContinuousLinearEquiv.symm_apply_apply, stripMap_stripInv hz1]
    have h1 := h (xy (stripInv z)) ⟨⟨⟨re_stripInv_pos hz1, re_stripInv_lt_one hz1⟩, mem_univ _⟩,
      fun hE' => hz.2 ⟨_, hE', hs⟩⟩
    rwa [StripDisc.stripForm_eq, hs] at h1
  have hcl : closedBall (0 : ℂ) 1 ⊆ closure (ball 0 1 ∩ Fᶜ) := by
    rw [← closure_ball _ one_ne_zero]
    exact closure_minimal ((hF.countable.dense_compl ℝ).open_subset_closure_inter isOpen_ball)
      isClosed_closure
  have hsub : closure (ball 0 1 ∩ Fᶜ) ⊆ closedBall (0 : ℂ) 1 :=
    closure_minimal (inter_subset_left.trans ball_subset_closedBall) isClosed_closedBall
  have h2 := hm.closure_of_continuousOn
    ((HeegaardFloer.MultiplicityUnique.continuousOn_diskExtension u).mono hsub) (hcl z.2)
  rwa [hC.closure_eq, diskExtension, dif_pos z.2] at h2

/-- The times of a disc with a repeated point are finitely many. -/
theorem exists_finite_nodup {D : PointedDiagram} {A : AnalyticData D} {J : A.PathsOf}
    {x y : D.Generator} {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : IsDisc A J x y u) :
    ∃ E : Set (ℝ × ℝ), E.Finite ∧ ∀ q ∈ openStrip \ E, (points (stripForm u q)).Nodup :=
  ⟨_, finite_repeated_times A J.2 (φ := Quot.mk _ ⟨u, hu.1⟩) ⟨J.2.1, hu.1, rfl, hu.2⟩,
    fun _ hq => not_not.1 fun hn => hq.2 ⟨hq.1, hn⟩⟩

section Local

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] {m : ℕ}
  {J : EndomorphismPath 𝓘(ℝ, Fin (m + 1) → ℂ) (SymmetricProductSpace S (m + 1))}
  {u : ℝ × ℝ → SymmetricProductSpace S (m + 1)}
  {φ : OpenPartialHomeomorph (SymmetricProductSpace S m) (Fin m → ℂ)}
  {ψ : OpenPartialHomeomorph S ℂ}
  {K : ℝ × (Fin m → ℂ) × ℂ → (Fin m → ℂ) →L[ℝ] (Fin m → ℂ)}
  {v : ℝ × ℝ → SymmetricProductSpace S m} {b : ℝ × ℝ → S} {O : Set (ℝ × ℝ)}

/-- A reading singles out its sheet. -/
theorem IsSheetReading.exists_sheet (h : IsSheetReading J u φ ψ K v b O)
    (heq : ∀ q ∈ O, flatDeriv (E := Fin (m + 1) → ℂ) u q (1, 0) +
      flatPath J q.1 (u q) (flatDeriv u q (0, 1)) = 0) {q : ℝ × ℝ} (hq : q ∈ O)
    {R : ℝ × ℝ → S → Prop} (hR : ∀ᶠ q' in 𝓝 q, (R q' (b q') ↔ R q (b q))) :
    ∃ b' : ℝ × ℝ → S, ContinuousAt b' q ∧ b' q = b q ∧
      ((∀ᶠ q' in 𝓝 q, b' q' = b q) ∨ 𝓝 (b q) ≤ map b' (𝓝 q)) ∧
      ∃ M ∈ 𝓝 (b q), ∀ᶠ q' in 𝓝 q, b' q' ∈ points (u q') ∧
        (∀ e' ∈ M, e' ∈ points (u q') → e' = b' q') ∧ (R q' (b' q') ↔ R q (b q)) := by
  have hO := h.isReading.isOpen.mem_nhds hq
  refine ⟨b, h.continuousOn.2.continuousAt hO, rfl, h.eventually_eq_or_nhds_le_map heq hq,
    ψ.source, ψ.open_source.mem_nhds (h.mem q hq).2.1, ?_⟩
  filter_upwards [hO, hR] with q' hq' hR'
  obtain ⟨h1, h2, h3⟩ := h.mem q' hq'
  rw [← h3, points_appendPoint]
  exact ⟨Multiset.mem_cons_self _ _, fun e' he' hp => (Multiset.mem_cons.1 hp).resolve_right
    (h.isBlockChart.notMem _ h1 _ he'), hR'⟩

end Local

section Model

variable {D : PointedDiagram} {c : BoundaryCoordinates D.Surface 1}

/-- The piece of the torus lies on the torus side. -/
theorem torusBand_subset_torusSide {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    (c : BoundaryCoordinates X 1) : torusBand c ⊆ torusSide c :=
  image_mono fun _ hy h => hy.2 (image_mono (closedBall_subset_closedBall (by norm_num)) h)

variable {hc : (c.coord 0).target = ball 0 4}
  {hdis : Disjoint (c.coord 0).source
    (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper ∪ range D.w)}
  {A' : AnalyticData (modelDiagram D c hc hdis)} {J' : A'.PathsOf}
  {x y : (modelDiagram D c hc hdis).Generator}
  {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace (ModelSurface c) (D.d + 1))}
  {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {Φ : (ℝ × ℝ) × (Fin (D.d + 1) → ℂ) → SymmetricProductSpace (ModelSurface c) (D.d + 1)}
  {Ψ : (ℝ × ℝ) × SymmetricProductSpace (ModelSurface c) (D.d + 1) → Fin (D.d + 1) → ℂ}
  {V : Set ((ℝ × ℝ) × (Fin (D.d + 1) → ℂ))}
  {W : Set ((ℝ × ℝ) × SymmetricProductSpace (ModelSurface c) (D.d + 1))}
  {ρ R : ℝ} {ξ : StripSections (D.d + 1) p}
  {l : Lp (Fin (D.d + 1) → ℂ) p (volume.restrict strip) →L[ℝ] ℝ}

/-- **A functional carried near the edge is carried by the crossing.** -/
theorem forall_isCarried_crossing (hp : 2 < p) (hp' : p ≠ ⊤) {A : AnalyticData D}
    (hAV : ∀ x : SymmetricProductSpace D.Surface D.d, (∃ a ∈ points x, a ∉ oldCore c) →
      x ∈ A.nearDiagonal) {χ : ModelSurface c → ℝ} (hχ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ χ)
    (hχI : ∀ e, χ e ∈ Icc (0 : ℝ) 1) (hχ0 : ∀ e ∉ torusCore c, χ e = 0) {J : A.PathsOf}
    (hP : J'.1 = splitPath (oldPiece c) (isOpen_torusBand c) (disjoint_oldPiece_torusBand c) χ J.1)
    (hu : IsDisc A' J' x y u)
    (hΦ : IsDiscChart (X := SymmetricProductSpace (ModelSurface c) (D.d + 1))
      (lowerTorus (modelDiagram D c hc hdis)) (upperTorus (modelDiagram D c hc hdis))
      x.1 y.1 Φ Ψ V W ρ R) (hsec : IsSectionOf Φ ρ ξ u)
    (hl : ∀ ξ', l (linearisation Φ (splitPath (oldPiece c) (isOpen_torusBand c)
      (disjoint_oldPiece_torusBand c) χ J.1) ξ ξ') = 0) (hl0 : l ≠ 0) {E : Set (ℝ × ℝ)}
    (hE : E.Finite) (hnd : ∀ q ∈ openStrip \ E, (points (stripForm u q)).Nodup)
    (hedge : ∀ δ > (0 : ℝ), ∃ q ∈ openStrip, q.1 < δ ∧ ∃ e ∈ torusBand c,
      e ∈ points (stripForm u q) ∧ IsCarried Φ (CR.rep ξ) (stripForm u) l q e) :
    ∀ q ∈ openStrip \ E, newMap c (AngleTorus.mk 1 1) ∈ points (stripForm u q) ∧
      IsCarried Φ (CR.rep ξ) (stripForm u) l q (newMap c (AngleTorus.mk 1 1)) := by
  have hs := IsOpenStripSolution.of_isHolomorphicDisk J'.2.1 hu.1 hu.2
  have hsm : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin (D.d + 1) → ℂ) ∞
      (M' := SymmetricProductSpace (ModelSurface c) (D.d + 1)) (stripForm u) openStrip := hs.smooth
  have hread := fun q (hq : q ∈ openStrip \ E) e (he : e ∈ points (stripForm u q)) heT =>
    exists_isSheetReading_of_nodup hc hAV hχ hχI hχ0 J hsm hq.1 (hnd q hq) he heT
  generalize splitPath (oldPiece c) (isOpen_torusBand c) (disjoint_oldPiece_torusBand c) χ J.1 = P
    at hP hl hread
  subst hP
  have key := fun q hq => forall_constantSheet_strip hu.1 hE (R := fun q e =>
    e ∈ points (stripForm u q) ∧ e ∈ torusSide c ∧
      IsCarried Φ (CR.rep ξ) (stripForm u) l q e) (fun q hq e h => ⟨h.1, h.2.1⟩)
      (fun q hq e e' h h' => ?_) (fun q hq e he heT => ?_) (fun δ hδ => ?_) (q := q) hq
  · exact fun q hq => ⟨(key q hq).1, (key q hq).2.2⟩
  · obtain ⟨φ, ψ, K, O, v, b, hr, hqO, rfl, -⟩ := hread q hq e h.1 h.2.1
    by_contra hne
    have h1 := h'.1
    rw [← (hr.mem q hqO).2.2, points_appendPoint, Multiset.mem_cons] at h1
    exact hl0 (eq_zero_of_killsBlock (D := modelDiagram D c hc hdis) hp hp' hu hΦ hsec hl hq.1
      (hr.killsBlock_of_isCarried hΦ hsec hqO h.2.2 (h1.resolve_left (Ne.symm hne)) h'.2.2))
  · obtain ⟨φ, ψ, K, O, v, b, hr, hqO, rfl, -⟩ := hread q hq e he heT
    refine hr.exists_sheet (R := fun q e => e ∈ points (stripForm u q) ∧ e ∈ torusSide c ∧
      IsCarried Φ (CR.rep ξ) (stripForm u) l q e) (fun q hq =>
        flat_equation_of_isHolomorphicDisk J'.2.1.1 hu.2 (hr.isReading.subset hq).1) hqO ?_
    have hO := hr.isReading.isOpen.mem_nhds hqO
    filter_upwards [hO, eventually_isCarried_iff hp hp' rfl hu hΦ hsec hl hr hqO,
      (hr.continuousOn.2.continuousAt hO).preimage_mem_nhds ((isOpen_torusSide c hc).mem_nhds heT)]
      with q' h1 h2 h3
    have h4 : b q' ∈ points (stripForm u q') := by
      rw [← (hr.mem q' h1).2.2, points_appendPoint]
      exact Multiset.mem_cons_self _ _
    exact and_congr (iff_of_true h4 he) (and_congr (iff_of_true h3 heT) h2)
  · obtain ⟨q, hq, hqδ, e, he, h1, h2⟩ := hedge δ hδ
    exact ⟨q, hq, hqδ, e, he, h1, torusBand_subset_torusSide c he, h2⟩

/-- **A disc with constant old points near the edge is constant.** -/
theorem forall_eq_of_constantOthers {A : AnalyticData D}
    (hAV : ∀ x : SymmetricProductSpace D.Surface D.d, (∃ a ∈ points x, a ∉ oldCore c) →
      x ∈ A.nearDiagonal) {χ : ModelSurface c → ℝ} (hχ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ χ)
    (hχI : ∀ e, χ e ∈ Icc (0 : ℝ) 1) (hχ0 : ∀ e ∉ torusCore c, χ e = 0) {J : A.PathsOf}
    (hP : J'.1 = splitPath (oldPiece c) (isOpen_torusBand c) (disjoint_oldPiece_torusBand c) χ J.1)
    (hu : IsDisc A' J' x y u) {E : Set (ℝ × ℝ)}
    (hE : E.Finite) (hnd : ∀ q ∈ openStrip \ E, (points (stripForm u q)).Nodup)
    {x' : SymmetricProductSpace (ModelSurface c) D.d} {δ : ℝ} (hδ : 0 < δ)
    (hedge : ∀ q ∈ openStrip, q.1 < δ → ∃ e ∈ torusBand c, appendPoint (x', e) = stripForm u q)
    (z : closedBall (0 : ℂ) 1) : u z = appendPoint (x', newMap c (AngleTorus.mk 1 1)) := by
  have hs := IsOpenStripSolution.of_isHolomorphicDisk J'.2.1 hu.1 hu.2
  have hsm : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin (D.d + 1) → ℂ) ∞
      (M' := SymmetricProductSpace (ModelSurface c) (D.d + 1)) (stripForm u) openStrip := hs.smooth
  have hread := fun q (hq : q ∈ openStrip \ E) e (he : e ∈ points (stripForm u q)) heT =>
    exists_isSheetReading_of_nodup hc hAV hχ hχI hχ0 J hsm hq.1 (hnd q hq) he heT
  generalize splitPath (oldPiece c) (isOpen_torusBand c) (disjoint_oldPiece_torusBand c) χ J.1 = P
    at hP hread
  subst hP
  have hmem : ∀ {q : ℝ × ℝ} {e : ModelSurface c}, appendPoint (x', e) = stripForm u q →
      e ∈ points (stripForm u q) := fun h => by
    rw [← h, points_appendPoint]
    exact Multiset.mem_cons_self _ _
  have key := fun q hq => forall_constantSheet_strip hu.1 hE (R := fun q e =>
    e ∈ torusSide c ∧ appendPoint (x', e) = stripForm u q ∧
      ∀ᶠ q' in 𝓝 q, ∃ e', appendPoint (x', e') = stripForm u q') (fun q hq e h => ⟨hmem h.2.1, h.1⟩)
      (fun q hq e e' h h' => ?_) (fun q hq e he heT => ?_) (fun δ' hδ' => ?_) (q := q) hq
  · refine forall_mem_of_openStrip hE isClosed_singleton (fun q hq => ?_) z
    exact (key q hq).2.1.symm
  · have h1 := congrArg points (h.2.1.trans h'.2.1.symm)
    rw [points_appendPoint, points_appendPoint] at h1
    exact (Multiset.cons_inj_left _).1 h1
  · obtain ⟨φ, ψ, K, O, v, b, hr, hqO, rfl, -⟩ := hread q hq e he heT
    refine hr.exists_sheet (R := fun q e => e ∈ torusSide c ∧ appendPoint (x', e) = stripForm u q ∧
      ∀ᶠ q' in 𝓝 q, ∃ e', appendPoint (x', e') = stripForm u q') (fun q hq =>
        flat_equation_of_isHolomorphicDisk J'.2.1.1 hu.2 (hr.isReading.subset hq).1) hqO ?_
    have hopen := hr.isReading.isOpen
    have hO := hopen.mem_nhds hqO
    -- the others are constant where the disc has the sheet and they are so nearby
    have hiff : ∀ q' ∈ O, b q' ∈ torusSide c → ((b q' ∈ torusSide c ∧
        appendPoint (x', b q') = stripForm u q' ∧
          ∀ᶠ q'' in 𝓝 q', ∃ e', appendPoint (x', e') = stripForm u q'') ↔
        ∀ᶠ q'' in 𝓝 q', v q'' = x') := fun q' hq' hT => by
      refine ⟨fun ⟨_, h1, h2⟩ => ?_, fun h => ⟨hT, ?_, ?_⟩⟩
      · have h3 := congrArg points ((hr.mem q' hq').2.2.trans h1.symm)
        rw [points_appendPoint, points_appendPoint, Multiset.cons_inj_right] at h3
        have hx' : x' ∈ φ.source :=
          (SymmetricProductSpace.ext h3 : v q' = x') ▸ (hr.mem q' hq').1
        filter_upwards [h2, hopen.mem_nhds hq'] with q'' ⟨e', he'⟩ hq''
        obtain ⟨-, h5, h6⟩ := hr.mem q'' hq''
        have h7 := congrArg points (h6.trans he'.symm)
        rw [points_appendPoint, points_appendPoint] at h7
        have h8 : b q'' = e' := (Multiset.mem_cons.1
          (h7 ▸ Multiset.mem_cons_self _ _)).resolve_right (hr.isBlockChart.notMem _ hx' _ h5)
        rw [h8, Multiset.cons_inj_right] at h7
        exact SymmetricProductSpace.ext h7
      · rw [← h.self_of_nhds]
        exact (hr.mem q' hq').2.2
      · filter_upwards [h, hopen.mem_nhds hq'] with q'' h1 h2
        exact ⟨b q'', h1 ▸ (hr.mem q'' h2).2.2⟩
    obtain ⟨r, hr0, hrO⟩ := Metric.mem_nhds_iff.1 (inter_mem hO
      ((hr.continuousOn.2.continuousAt hO).preimage_mem_nhds
        ((isOpen_torusSide c hc).mem_nhds heT)))
    have hspread := fun {q₁} (hq₁ : q₁ ∈ ball q r) h₁ {q₂} (hq₂ : q₂ ∈ ball q r) =>
      hr.others_eq_of_isPreconnected (fun q hq => J'.2.1.1 q.1
        (Ioo_subset_Icc_self (hr.isReading.subset hq).1) _) (fun q hq =>
        flat_equation_of_isHolomorphicDisk J'.2.1.1 hu.2 (hr.isReading.subset hq).1)
        (hrO.trans inter_subset_left) (convex_ball q r).isPreconnected hq₁ (x := x') h₁ hq₂
    filter_upwards [ball_mem_nhds q hr0] with q' hq'
    rw [hiff q' (hrO hq').1 (hrO hq').2, hiff q hqO heT]
    exact ⟨fun h => hspread hq' h (mem_ball_self hr0), fun h => hspread (mem_ball_self hr0) h hq'⟩
  · have h0 : 0 < min (min δ δ') 1 := lt_min (lt_min hδ hδ') one_pos
    have hq : ((min (min δ δ') 1 / 2, 0) : ℝ × ℝ) ∈ openStrip :=
      ⟨⟨half_pos h0, (half_lt_self h0).trans_le (min_le_right _ _)⟩, mem_univ _⟩
    have hlt := (half_lt_self h0).trans_le (min_le_left _ _)
    obtain ⟨e, he, h1⟩ := hedge _ hq (hlt.trans_le (min_le_left _ _))
    refine ⟨_, hq, hlt.trans_le (min_le_right _ _), e, he, torusBand_subset_torusSide c he, h1, ?_⟩
    filter_upwards [isOpen_openStrip.mem_nhds hq, (isOpen_lt continuous_fst
      continuous_const).mem_nhds (hlt.trans_le (min_le_left _ _))] with q' h2 h3
    exact (hedge q' h2 h3).imp fun e' h => h.2

end Model

end FurtherProofs.FloerNaturality

end
