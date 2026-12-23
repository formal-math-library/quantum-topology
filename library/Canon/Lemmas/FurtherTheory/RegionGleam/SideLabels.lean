/-
The labels of side lifts in two charts.
-/
import Canon.Lemmas.FurtherTheory.RegionGleam.SideLift
import Canon.Lemmas.FurtherTheory.RegionGleam.SideMatching

/-!
# Labels in two charts

Two labelled lifts of pairs of distinct points over a connected set agree throughout or are
exchanged throughout.  At a boundary point of the surface the side lifts in two sheet charts agree
when the sides are matched by `1` and are exchanged when they are matched by `-1`.

## Main results

* `FurtherTheory.RegionGleam.eq_or_swap`: agreement or exchange.
* `FurtherTheory.RegionGleam.IsSheetChart.exists_labels`: the labels at a boundary point.
-/

noncomputable section

open Set Metric Filter Topology Geometry Geometry.SimplicialComplex

namespace FurtherTheory.RegionGleam

open HandleCalculus HandleCalculus.LineField

/-- Two continuous labellings of pairs of distinct points over a preconnected set agree throughout
or are exchanged throughout. -/
theorem eq_or_swap {T F : Type*} [TopologicalSpace T] [TopologicalSpace F] [T2Space F] {S : Set T}
    (hS : IsPreconnected S) {α β α' β' : T → F} (hα : ContinuousOn α S) (hβ : ContinuousOn β S)
    (hα' : ContinuousOn α' S) (he : ∀ x ∈ S, s(α' x, β' x) = s(α x, β x))
    (hd : ∀ x ∈ S, α x ≠ β x) :
    (∀ x ∈ S, α' x = α x ∧ β' x = β x) ∨ ∀ x ∈ S, α' x = β x ∧ β' x = α x := by
  have hcase : ∀ x ∈ S, α' x = α x ∧ β' x = β x ∨ α' x = β x ∧ β' x = α x := fun x hx =>
    Sym2.eq_iff.1 (he x hx)
  by_contra hcon
  rw [not_or] at hcon
  push Not at hcon
  obtain ⟨⟨x, hx, hx'⟩, y, hy, hy'⟩ := hcon
  have hxβ : α' x = β x := by
    rcases hcase x hx with h | h
    · exact absurd h.2 (hx' h.1)
    · exact h.1
  have hyα : α' y = α y := by
    rcases hcase y hy with h | h
    · exact h.1
    · exact absurd h.2 (hy' h.1)
  have : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.1 hS
  let P : Set S := {z | α' z = α z}
  have hP : IsClosed P := isClosed_eq hα'.domRestrict hα.domRestrict
  have hQ : IsClosed {z : S | α' z = β z} := isClosed_eq hα'.domRestrict hβ.domRestrict
  have hPc : Pᶜ = {z : S | α' z = β z} := by
    ext z
    refine ⟨fun h => (hcase z z.2).elim (fun e => absurd e.1 h) And.left, fun e h => ?_⟩
    exact hd z z.2 ((show α' z = α z from h).symm.trans e)
  rcases isClopen_iff.1 (⟨hP, by rw [← isClosed_compl_iff, hPc]; exact hQ⟩ : IsClopen P) with
    h | h
  · exact (eq_empty_iff_forall_notMem.1 h ⟨y, hy⟩) hyα
  · exact hd x hx ((show α' x = α x from (eq_univ_iff_forall.1 h ⟨x, hx⟩)).symm.trans hxβ)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E] {k : ℕ}
  {W : SimplicialComplex ℝ E} {ω : W.Orientation 4} {X : Set E} {x₀ : E}
  {C : SimplicialComplex ℝ (Fin k → ℝ)} {f : (Fin k → ℝ) → E} {y : Fin k → ℝ}
  {P : (Fin k → ℝ) → ℝ → Sym2 E}
  {g g' : (Fin 4 → ℝ) → E} {κ κ' : Fin 3} {O O' : Set E} {N N' M M' : Set (Fin k → ℝ)}

/-- On the boundary away from a vertex the second label lies on the first graph. -/
theorem sideCoord_eq_zero_of_inModel {u : ℂ} {r : ℝ}
    (hball : ∀ q : Fin 4 → ℝ, planeCoord q ∈ ball u r →
      (spacePart q ∈ sideModel κ ↔ |q 2| = -sideFun κ (planeCoord q)))
    {q : Fin 4 → ℝ} (hq : planeCoord q ∈ ball u r) (h : InModel κ q)
    (h0 : sideCoord κ (-1) q ≠ 0) : sideCoord κ 1 q = 0 := by
  have e := (hball q hq).1 h.2
  refine sideCoord_eq_zero_iff.2 ⟨?_, h.1⟩
  have h2 : q 2 ≠ -1 * sideFun κ (planeCoord q) := fun e' =>
    h0 (sideCoord_eq_zero_iff.2 ⟨e', h.1⟩)
  rcases abs_choice (q 2) with a | a <;> rw [a] at e
  · exact absurd (by linarith) h2
  · linarith

/-- **Labels at a boundary point.**  Side lifts of the pairs in two sheet charts carry the same
labels when the sides are matched by `1` and opposite ones when they are matched by `-1`. -/
theorem IsSheetChart.exists_labels (hc : IsSheetChart ω X C f g κ O N)
    (hc' : IsSheetChart ω X C f g' κ' O' N') (h : IsCutSurface X (regionAt X x₀) C f)
    {ε ε' : ℝ} {a b a' b' : (Fin k → ℝ) × ℝ → Fin 4 → ℝ} (hl : IsSideLift C f P g κ M ε a b)
    (hl' : IsSideLift C f P g' κ' M' ε' a' b') (hM : M ∈ 𝓝[C.space] y) (hM' : M' ∈ 𝓝[C.space] y)
    (hy : y ∈ N) (hy' : y ∈ N') (hb : y ∈ (C.boundary 2).space) {η : ℝ}
    (hη : η = 1 ∨ η = -1) (hmatch : SidesMatch g g' κ κ' (sheetParam g f y) η) {δ₀ : ℝ}
    (hδ₀ : 0 < δ₀) (hd : ∀ᶠ z in 𝓝[C.space] y, ∀ s ∈ Ioc (0 : ℝ) δ₀, ¬(P z s).IsDiag) :
    ∃ δ > (0 : ℝ), ∀ s ∈ Ioc (0 : ℝ) δ,
      (η = 1 ∧ g' (a' (y, s)) = g (a (y, s)) ∧ g' (b' (y, s)) = g (b (y, s))) ∨
        (η = -1 ∧ g' (a' (y, s)) = g (b (y, s)) ∧ g' (b' (y, s)) = g (a (y, s))) := by
  obtain ⟨hm, -⟩ := hc.transition_param hc' hy hy'
  set u := sheetParam g f y
  have hyC : y ∈ C.space := hc.subset hy
  have hyM : y ∈ M := mem_of_mem_nhdsWithin hyC hM
  -- where the graphs correspond
  obtain ⟨U, hUsub, hU, hU0⟩ := _root_.mem_nhds_iff.1
    (((hc.patch.isOpen_overlap hc'.patch).eventually_mem hm).and (hmatch 1 abs_one))
  -- the lifts stay there
  have hev : ∀ᶠ p in 𝓝[M ×ˢ Icc 0 ε] (y, (0 : ℝ)), a p ∈ U ∧ b p ∈ U := by
    have hy0 : (y, (0 : ℝ)) ∈ M ×ˢ Icc 0 ε := ⟨hyM, left_mem_Icc.2 hl.pos.le⟩
    exact ((hl.continuousOn_fst _ hy0).eventually_mem ((hl.zero y hyM).1 ▸ hU.mem_nhds hU0)).and
      ((hl.continuousOn_snd _ hy0).eventually_mem ((hl.zero y hyM).2 ▸ hU.mem_nhds hU0))
  rw [nhdsWithin_prod_eq] at hev
  obtain ⟨pa, hpa, pb, hpb, hab⟩ := eventually_prod_iff.1 hev
  obtain ⟨ρ, hρ, hρsub⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hpb)
  set δ := min (min ε ε') (min δ₀ (ρ / 2))
  have hδ : 0 < δ := lt_min (lt_min hl.pos hl'.pos) (lt_min hδ₀ (half_pos hρ))
  have hδε : δ ≤ ε ∧ δ ≤ ε' ∧ δ ≤ δ₀ ∧ δ ≤ ρ / 2 := by
    simp [δ]
  have hsI : ∀ s ∈ Ioc (0 : ℝ) δ, s ∈ Ioc 0 ε ∧ s ∈ Ioc 0 ε' ∧ s ∈ Ioc 0 δ₀ ∧ pb s := fun s hs =>
    ⟨⟨hs.1, hs.2.trans hδε.1⟩, ⟨hs.1, hs.2.trans hδε.2.1⟩, ⟨hs.1, hs.2.trans hδε.2.2.1⟩,
      hρsub (by rw [Real.dist_eq, sub_zero, abs_of_pos hs.1]; linarith [hs.2, hδε.2.2.2])
        ⟨hs.1.le, hs.2.trans hδε.1⟩⟩
  obtain ⟨M₀, hM₀, hsub, hconn⟩ := hc.exists_nhds_boundary h hy
    (U := {z | z ∈ M ∧ z ∈ M' ∧ pa z ∧ ∀ s ∈ Ioc (0 : ℝ) δ₀, ¬(P z s).IsDiag}) <| by
      have h1 : ∀ᶠ z in 𝓝[C.space] y, pa z :=
        (nhdsWithin_le_of_mem hM : 𝓝[C.space] y ≤ 𝓝[M] y) hpa
      exact Eventually.and hM (Eventually.and hM' (h1.and hd))
  set S := (M₀ ∩ (C.boundary 2).space) ×ˢ Ioc (0 : ℝ) δ
  have hSl : ∀ p ∈ S, p.1 ∈ M ∧ p.1 ∈ M' ∧ a p ∈ U ∧ b p ∈ U := fun p hp => by
    obtain ⟨hzM, hzM', hza, -⟩ := (hsub hp.1.1).2
    exact ⟨hzM, hzM', hab hza (hsI _ hp.2).2.2.2⟩
  have hSM : S ⊆ M ×ˢ Icc 0 ε ∧ S ⊆ M' ×ˢ Icc 0 ε' := ⟨fun p hp =>
    ⟨(hSl p hp).1, Ioc_subset_Icc_self (hsI _ hp.2).1⟩, fun p hp =>
    ⟨(hSl p hp).2.1, Ioc_subset_Icc_self (hsI _ hp.2).2.1⟩⟩
  have hgc : ∀ {g : (Fin 4 → ℝ) → E} {κ : Fin 3} {O : Set E} {M : Set (Fin k → ℝ)} {ε : ℝ}
      {c : (Fin k → ℝ) × ℝ → Fin 4 → ℝ}, IsSidePatch ω X g κ O → ContinuousOn c (M ×ˢ Icc 0 ε) →
      (∀ z ∈ M, ∀ s ∈ Icc (0 : ℝ) ε, ‖c (z, s)‖ ≤ 1 / 4) →
        ContinuousOn (fun p => g (c p)) (M ×ˢ Icc 0 ε) := fun hp hcc hn =>
    hp.isPositive.1.continuousOn.comp hcc fun p hpm => closedBall_zero_one_eq ▸
      mem_closedBall_zero_iff.2 ((hn p.1 hpm.1 p.2 hpm.2).trans (by norm_num))
  have hcases := eq_or_swap (hconn.prod (isPreconnected_Ioc : IsPreconnected (Ioc (0 : ℝ) δ)))
    (α := fun p => g (a p)) (β := fun p => g (b p)) (α' := fun p => g' (a' p))
    (β' := fun p => g' (b' p))
    ((hgc hc.patch hl.continuousOn_fst fun z hz s hs => (hl.norm_le z hz s hs).1).mono hSM.1)
    ((hgc hc.patch hl.continuousOn_snd fun z hz s hs => (hl.norm_le z hz s hs).2).mono hSM.1)
    ((hgc hc'.patch hl'.continuousOn_fst fun z hz s hs => (hl'.norm_le z hz s hs).1).mono hSM.2)
    (fun p hp => by
      rw [← hl'.eq p.1 (hSl p hp).2.1 p.2 (hsI _ hp.2).2.1,
        ← hl.eq p.1 (hSl p hp).1 p.2 (hsI _ hp.2).1])
    fun p hp e => (hsub hp.1.1).2.2.2.2 p.2 (hsI _ hp.2).2.2.1 <| by
      rw [hl.eq p.1 (hSl p hp).1 p.2 (hsI _ hp.2).1]
      exact Sym2.mk_isDiag_iff.2 e
  -- a point other than a vertex decides
  obtain ⟨z, hz, hzv⟩ : ∃ z ∈ M₀ ∩ (C.boundary 2).space, κ = 2 → sheetParam g f z ≠ 0 := by
    by_cases hcase : κ = 2 ∧ u = 0
    · obtain ⟨hκ2, hu0⟩ := hcase
      subst hκ2
      obtain ⟨r, hr, hcov⟩ := hc.exists_preimage h hy hM₀
      have hv : ((r / 2 : ℝ) : ℂ) ∈ ball (sheetParam g f y) r := by
        rw [show sheetParam g f y = 0 from hu0, mem_ball_zero_iff, Complex.norm_real,
          Real.norm_of_nonneg (half_pos hr).le]
        linarith
      have hφ : sideFun 2 ((r / 2 : ℝ) : ℂ) = 0 :=
        (sideFun_eq_zero_iff 2 _).2 (.inr (.inr ⟨rfl, by simpa using (half_pos hr).le, by simp⟩))
      obtain ⟨w, hw, hwe⟩ := hcov _ hv hφ
      refine ⟨w, ⟨hw.2, (hc.mem_boundary_iff h hw.1).2 ?_⟩, fun _ => ?_⟩
      · rw [hwe]; simp [sheetCore]
      · rw [hwe]; exact_mod_cast (half_pos hr).ne'
    · exact ⟨y, ⟨mem_of_mem_nhdsWithin hyC hM₀, hb⟩, fun hκ hu => hcase ⟨hκ, hu⟩⟩
  have hzN : z ∈ N := (hsub hz.1).1
  obtain ⟨r, hr, -, hball⟩ := exists_ball_frontier (hc.param_spec hzN).2.2.1
    ((hc.mem_boundary_iff h hzN).1 hz.2) hzv
  have hzM : z ∈ M := (hsub hz.1).2.1
  have hpre : ∀ᶠ s in 𝓝[Icc 0 ε] (0 : ℝ), planeCoord (b (z, s)) ∈ ball (sheetParam g f z) r := by
    refine ((continuous_planeCoord.comp_continuousOn (hl.continuousOn_snd.comp
      (continuous_const.prodMk continuous_id).continuousOn fun s hs => ⟨hzM, hs⟩)) 0
        (left_mem_Icc.2 hl.pos.le)).eventually_mem (isOpen_ball.mem_nhds ?_)
    simp [(hl.zero z hzM).2, hr]
  obtain ⟨ρ', hρ', hρ's⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hpre)
  set s₀ := min δ (ρ' / 2)
  have hs₀ : s₀ ∈ Ioc 0 δ := ⟨lt_min hδ (half_pos hρ'), min_le_left _ _⟩
  have hp₀ : (z, s₀) ∈ S := ⟨hz, hs₀⟩
  have hzero : sideCoord κ 1 (b (z, s₀)) = 0 :=
    sideCoord_eq_zero_of_inModel hball (hρ's (by
      rw [Real.dist_eq, sub_zero, abs_of_pos hs₀.1]; linarith [min_le_right δ (ρ' / 2)])
      ⟨hs₀.1.le, hs₀.2.trans hδε.1⟩)
      (hl.boundary z hzM hz.2 s₀ (hsI _ hs₀).1).2 (hl.ne z hzM s₀ (hsI _ hs₀).1).2
  obtain ⟨hov, hiff⟩ := hUsub (hSl _ hp₀).2.2.2
  have hzero' := hiff.1 hzero
  have hne' := hl'.ne z (hSl _ hp₀).2.1 s₀ (hsI _ hs₀).2.1
  have hcoord : ∀ c', ‖c'‖ ≤ 1 / 4 → g' c' = g (b (z, s₀)) →
      c' = sideTransition g g' (b (z, s₀)) := fun c' hn e => by
    rw [sideTransition, ← e, hc'.patch.coord_apply (closedBall_zero_one_eq ▸
      mem_closedBall_zero_iff.2 (hn.trans (by norm_num)))]
  have hnb := hl'.norm_le z (hSl _ hp₀).2.1 s₀ (Ioc_subset_Icc_self (hsI _ hs₀).2.1)
  have hyS : ∀ s ∈ Ioc (0 : ℝ) δ, (y, s) ∈ S := fun s hs =>
    ⟨⟨mem_of_mem_nhdsWithin hyC hM₀, hb⟩, hs⟩
  refine ⟨δ, hδ, fun s hs => ?_⟩
  rcases hη with rfl | rfl
  · rcases hcases with hsame | hswap
    · exact .inl ⟨rfl, hsame _ (hyS s hs)⟩
    · refine absurd ?_ hne'.1
      rw [hcoord _ hnb.1 (hswap _ hp₀).1]
      simpa using hzero'
  · rcases hcases with hsame | hswap
    · refine absurd ?_ hne'.2
      rw [hcoord _ hnb.2 (hsame _ hp₀).2]
      simpa using hzero'
    · exact .inr ⟨rfl, hswap _ (hyS s hs)⟩

end FurtherTheory.RegionGleam

end
