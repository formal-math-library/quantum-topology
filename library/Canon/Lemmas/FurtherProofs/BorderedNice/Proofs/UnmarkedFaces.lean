/-
The unmarked faces of a stage of bigons and squares at the collar.
-/
import Canon.Lemmas.FurtherProofs.BorderedNice.Proofs.Side
import Canon.Lemmas.FurtherProofs.BorderedNice.Proofs.LineMaps

/-!
# Unmarked faces at the collar

An edge of a lower circle from the collar into an unmarked region ends on a free circle, as every
arc has a crossing with one.  So when the unmarked faces of a polygonal based stage are bigons
and squares, such a face with a corner on the collar is a square with two corners there.

## Main results

* `FurtherProofs.BorderedNice.IsBased.notMem_collar_edgeStep`: the edge.
* `FurtherProofs.BorderedNice.IsBased.unmarked_corners`: the count.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Topology HeegaardFloer Manifold3
open BorderedFloer BorderedFloer.Gluing FloerTheory.BorderedUniqueness.Nice
open Canon.Floer.Heegaard Canon.Floer.Heegaard.Nice Canon.Floer.Heegaard.CurveSystem

noncomputable section

namespace FurtherProofs.BorderedNice

attribute [local implicit_reducible] cappedFrame CurveFrame.toSquareMap

variable {k : ℕ} {Z : PointedMatchedCircle k} {C : AnalyticBorderedDiagram Z.reverse}
  {H : AnalyticBorderedDiagram Z} {ρ : ℝ}
  {b₀ : Fin H.genus → Circle → Capped C H} {γ : Fin C.genus → Circle → Capped C H} {n : ℕ}
  {w : Fin n → Capped C H} {b : Fin H.genus → Circle → Capped C H}

/-- On a face of at most two pairs the two edge involutions commute. -/
theorem sA_sB_eq_of_half_le_two (M : SquareMap) {x : M.Dart} (hx : M.half x ≤ 2) :
    M.sA (M.sB x) = M.sB (M.sA x) := by
  have hpos := M.half_pos x
  have hrot := M.rot_iterate_half x
  rcases (show M.half x = 1 ∨ M.half x = 2 by omega) with e | e <;> rw [e] at hrot
  · have h1 : M.sB (M.sA x) = x := hrot
    have h2 : M.sA x = M.sB x := by rw [← M.sB_sB (M.sA x), h1]
    rw [h1, ← h2, M.sA_sA]
  · have h1 : M.sB (M.sA (M.sB (M.sA x))) = x := hrot
    have h2 : M.sA (M.sB (M.sA x)) = M.sB x := by rw [← M.sB_sB (M.sA (M.sB (M.sA x))), h1]
    rw [← h2, M.sA_sA]

/-- The α-circles of the cap miss the collar. -/
theorem lowerIndex_ne_of_collar {i : Fin (curveCount C H)} {u : Circle}
    (h : collar C H u ∈ range (lowerFamily C H i)) (j) : lowerIndex C H i ≠ .inl (.inl j) := by
  intro hj
  rw [lowerFamily, hj] at h
  obtain ⟨s, hs⟩ := h
  exact left_outside_mem_capSide C H (notMem_disc C (alpha_notMem C j s)
    (Metric.ball_subset_ball (by norm_num))) (.inr ⟨u, hs.symm⟩)

/-- A lower circle through a point of the collar is connected on the side of the diagram. -/
theorem isPreconnected_lower_inter_outer {i : Fin (curveCount C H)} {u : Circle}
    (h : collar C H u ∈ range (lowerFamily C H i)) :
    IsPreconnected (range (lowerFamily C H i) ∩ outer C H) := by
  have hne := lowerIndex_ne_of_collar h
  unfold lowerFamily at h ⊢
  revert h hne
  generalize lowerIndex C H i = x
  intro h hne
  rcases x with (a | a) | a
  · exact absurd rfl (hne a)
  · obtain ⟨s, hs⟩ := h
    refine absurd ((halfCircle_spec H u).1) ?_
    rw [← (right C H).injOn (mem_piece' C H (notMem_disc H (alpha_notMem H a s)
      (Metric.ball_subset_ball (by norm_num)))) (mem_piece' C H (halfCircle_spec H u).2.2) hs]
    exact alpha_notMem H a s
  · show IsPreconnected (range (gluedArcCircle C H a) ∩ outer C H)
    rw [range_gluedArcCircle]
    exact isPreconnected_gluedArc_inter_outer C H a

namespace IsBased

variable (h : IsBased γ w b₀ b ρ)
  (G : (stageSystem γ b (stageBase C H ρ w)).CurveFrame (cappedFrame C H).orientation)
include h

omit G in
/-- A crossing is on a circle of the cap exactly when it is off the side of the diagram. -/
theorem crossing_mem_cap_iff (d : (stageSystem γ b (stageBase C H ρ w)).crossings) :
    (d : Capped C H) ∈ ⋃ l, range (γ l) ↔ (d : Capped C H) ∉ outer C H := by
  refine ⟨fun hc => Set.disjoint_left.1 h.isFreeSystem.isCapSystem.disjoint_outer hc,
    fun ho => ?_⟩
  rcases (betaUnion_stageSystem (stageBase C H ρ w)).subset d.2.2 with hc | hc
  · exact hc
  · obtain ⟨j, t, ht⟩ := mem_iUnion.1 hc
    exact absurd (ht ▸ h.isFreeSystem.mem_outer j t) ho

/-- A corner of an unmarked region on a circle of the cap is on the collar. -/
theorem mem_collar_of_unmarked {d : (stageSystem γ b (stageBase C H ρ w)).Dart}
    (hR : ∀ l, stageBase C H ρ w l ∉
      (stageSystem γ b (stageBase C H ρ w)).regionSet (dartRegion G.isTransverse d))
    (hd : (d.1 : Capped C H) ∈ ⋃ l, range (γ l)) : (d.1 : Capped C H) ∈ range (collar C H) :=
  (closure_outer_subset C H (closure_mono ((h.regionSet_subset_workSet hR).trans sdiff_subset)
    (mem_closure_regionSet_dartRegion G.isTransverse d))).resolve_left
      ((h.crossing_mem_cap_iff d.1).1 hd)

/-- An edge of a lower circle from the collar into an unmarked region ends off the collar. -/
theorem notMem_collar_edgeStep {d : (stageSystem γ b (stageBase C H ρ w)).Dart}
    (hR : ∀ l, stageBase C H ρ w l ∉
      (stageSystem γ b (stageBase C H ρ w)).regionSet (dartRegion G.isTransverse d))
    (hd : (d.1 : Capped C H) ∈ ⋃ l, range (γ l)) :
    ((G.edgeStep true d).1 : Capped C H) ∉ ⋃ l, range (γ l) := by
  intro hd'
  replace hd' := h.mem_collar_of_unmarked G
    (fun l hl => hR l (CurveFrame.dartRegion_edgeStep true d ▸ hl)) hd'
  replace hd := h.mem_collar_of_unmarked G hR hd
  obtain ⟨i, t, t', σ, v, hlt, hfree, hdt, hdt'⟩ :=
    CurveFrame.joined_edgeStep (F := G) true d
  obtain ⟨a, c, hac, hfree', hca, hcc, hmid⟩ : ∃ a c : ℝ, a < c ∧
      (∀ x ∈ Ioo a c, x ∉ G.times true i) ∧ G.core true i a ∈ range (collar C H) ∧
      G.core true i c ∈ range (collar C H) ∧ ∃ x ∈ Ioo a c,
        G.core true i x ∈ closure ((stageSystem γ b (stageBase C H ρ w)).regionSet
          (dartRegion G.isTransverse d)) := by
    obtain ⟨x, hx1, hx2, hx⟩ := hdt.exists_sideMem hlt
    have hcl : G.core true i x ∈ closure ((stageSystem γ b (stageBase C H ρ w)).regionSet
        (dartRegion G.isTransverse d)) := by
      have hc : Continuous fun w : ℝ => G.band true i (x, sgn v * w) :=
        (G.continuous_band true i).comp
          (continuous_const.prodMk (continuous_const.mul continuous_id))
      refine mem_closure_of_tendsto (b := 𝓝[>] (0 : ℝ)) ?_ hx
      refine (hc.tendsto' 0 _ ?_).mono_left nhdsWithin_le_nhds
      simp
    cases σ
    · simp only [sgn_false] at hlt hx1 hx2
      refine ⟨t', t, by linarith, fun y hy => hfree y ?_ ?_, hdt'.1 ▸ hd', hdt.1 ▸ hd,
        x, ⟨by linarith, by linarith⟩, hcl⟩ <;>
        simp only [sgn_false] <;> linarith [hy.1, hy.2]
    · simp only [sgn_true] at hlt hx1 hx2
      refine ⟨t, t', by linarith, fun y hy => hfree y ?_ ?_, hdt.1 ▸ hd, hdt'.1 ▸ hd',
        x, ⟨by linarith, by linarith⟩, hcl⟩ <;>
        simp only [sgn_true] <;> linarith [hy.1, hy.2]
  obtain ⟨x, hx, hxcl⟩ := hmid
  have hperiod : ∀ y, G.core true i (y + 1) = G.core true i y := fun y => by
    simpa using G.band_add_int true i y 0 1
  -- the middle point is on the side of the diagram
  have hxo : G.core true i x ∈ outer C H := by
    by_contra hno
    have hncol : G.core true i x ∉ range (collar C H) := fun hc => hfree' x hx
      ⟨G.core_mem_circleUnion true i x,
        (betaUnion_stageSystem (stageBase C H ρ w)).symm.subset
          (.inl (h.isFreeSystem.isCapSystem.range_collar_subset hc))⟩
    obtain ⟨z, hz, hzR⟩ := mem_closure_iff.1 hxcl _ (isOpen_capSide C H) fun hc => hc.elim hno hncol
    exact hz (.inl (h.regionSet_subset_workSet hR hzR).1)
  have hc1 : c ≤ a + 1 := not_lt.1 fun hlt' => by
    refine hfree' (a + 1) ⟨by linarith, hlt'⟩ ?_
    show G.core true i (a + 1) ∈ (stageSystem γ b (stageBase C H ρ w)).crossings
    rw [hperiod]
    exact ⟨G.core_mem_circleUnion true i a,
      (betaUnion_stageSystem (stageBase C H ρ w)).symm.subset
        (.inl (h.isFreeSystem.isCapSystem.range_collar_subset hca))⟩
  have hcont : Continuous fun y => G.core true i y :=
    (G.continuous_band true i).comp (Continuous.prodMk_left 0)
  have hne : ∀ {y}, G.core true i y ∈ outer C H → y ≠ a ∧ y ≠ c := fun {y} hy => by
    constructor <;> rintro rfl
    · obtain ⟨u, hu⟩ := hca
      exact collar_notMem_outer C H u (hu ▸ hy)
    · obtain ⟨u, hu⟩ := hcc
      exact collar_notMem_outer C H u (hu ▸ hy)
  set K := (stageSystem γ b (stageBase C H ρ w)).alpha i ∩ outer C H with hK
  obtain ⟨u, hu⟩ : ∃ u, collar C H u ∈ range (lowerFamily C H i) := by
    obtain ⟨u, hu⟩ := hca
    refine ⟨u, ?_⟩
    show collar C H u ∈ (stageSystem γ b (stageBase C H ρ w)).alpha i
    rw [hu]
    exact G.core_mem_circle true i a
  have hpre : IsPreconnected K := isPreconnected_lower_inter_outer hu
  set K₁ := (fun y => G.core true i y) '' Icc a c with hK₁
  set K₂ := (fun y => G.core true i y) '' Icc c (a + 1) with hK₂
  have hcover : K ⊆ K₁ ∪ K₂ := by
    rintro z ⟨hz, -⟩
    change z ∈ (stageSystem γ b (stageBase C H ρ w)).circle true i at hz
    rw [← G.range_core true i] at hz
    obtain ⟨y, rfl⟩ := hz
    have he : G.core true i y = G.core true i (a + Int.fract (y - a)) := by
      have := G.band_add_int true i (a + Int.fract (y - a)) 0 ⌊y - a⌋
      rw [show a + Int.fract (y - a) + (⌊y - a⌋ : ℝ) = y by
        rw [add_assoc, Int.fract_add_floor]; ring] at this
      exact this
    have h0 := Int.fract_nonneg (y - a)
    have h1 := Int.fract_lt_one (y - a)
    change G.core true i y ∈ _
    rcases le_total (a + Int.fract (y - a)) c with hle | hle
    · exact .inl ⟨_, ⟨by linarith, hle⟩, he.symm⟩
    · exact .inr ⟨_, ⟨hle, by linarith⟩, he.symm⟩
  have hdis : K ∩ (K₁ ∩ K₂) = ∅ := by
    refine eq_empty_of_forall_notMem ?_
    rintro z ⟨⟨-, hzo⟩, ⟨y, hy, hyz⟩, ⟨y', hy', hyz'⟩⟩
    obtain ⟨-, n, hn⟩ := G.eq_of_core_eq (hyz.trans hyz'.symm)
    obtain ⟨hya, hyc⟩ := hne (hyz ▸ hzo)
    obtain ⟨hya', hyc'⟩ := hne (hyz' ▸ hzo)
    have hy'' : y' ≠ a + 1 := fun e => by
      have hyo : G.core true i y' ∈ outer C H := (show G.core true i y' = z from hyz').symm ▸ hzo
      rw [e, hperiod] at hyo
      exact (hne hyo).1 rfl
    have h0 : (0 : ℝ) < n := by
      rcases lt_or_eq_of_le hy.2 with hlt' | hlt'
      · linarith [hy'.1]
      · exact absurd hlt' hyc
    have h1 : (n : ℝ) < 1 := by
      rcases lt_or_eq_of_le hy'.2 with hlt' | hlt'
      · linarith [hy.1]
      · exact absurd hlt' hy''
    have : (0 : ℤ) < n ∧ n < 1 := ⟨by exact_mod_cast h0, by exact_mod_cast h1⟩
    omega
  have hmem : G.core true i x ∈ K ∩ K₁ :=
    ⟨⟨G.core_mem_circle true i x, hxo⟩, x, Ioo_subset_Icc_self hx, rfl⟩
  have hsub : K ⊆ K₁ := by
    rcases isPreconnected_iff_subset_of_disjoint_closed.1 hpre K₁ K₂
      (isCompact_Icc.image hcont).isClosed (isCompact_Icc.image hcont).isClosed hcover hdis
      with hs | hs
    · exact hs
    · exact absurd (show G.core true i x ∈ K ∩ (K₁ ∩ K₂) from
        ⟨hmem.1, hmem.2, hs hmem.1⟩) (hdis ▸ notMem_empty _)
  obtain ⟨p, hp, j, hj⟩ := h.isCrossed.lower i (lowerIndex_ne_of_collar hu)
  obtain ⟨t, rfl⟩ := hj
  obtain ⟨y, hy, hyp⟩ := hsub ⟨hp, h.isFreeSystem.mem_outer j t⟩
  obtain ⟨hya, hyc⟩ := hne (hyp ▸ h.isFreeSystem.mem_outer j t)
  refine hfree' y ⟨hy.1.lt_of_ne hya.symm, hy.2.lt_of_ne hyc⟩ ?_
  show G.core true i y ∈ (stageSystem γ b (stageBase C H ρ w)).crossings
  rw [show G.core true i y = b j t from hyp]
  exact ⟨(mem_iUnion.2 ⟨i, hp⟩),
    (betaUnion_stageSystem (stageBase C H ρ w)).symm.subset
      (.inr (mem_iUnion.2 ⟨j, mem_range_self t⟩))⟩

/-- The darts of an unmarked region of a polygonal stage of bigons and squares: two or four are
on the side of the diagram, and two if one is on the collar, all at two crossings. -/
theorem unmarked_corners (hp : IsPolygonal γ w b ρ)
    (hhalf : ∀ x, ¬ G.toSquareMap.marked x → G.toSquareMap.half x ≤ 2)
    {R : (stageSystem γ b (stageBase C H ρ w)).Region}
    (hR : ∀ l, stageBase C H ρ w l ∉ (stageSystem γ b (stageBase C H ρ w)).regionSet R) :
    ∃ n : ℕ, (n = 2 ∨ n = 4) ∧ {d : (stageSystem γ b (stageBase C H ρ w)).Dart |
        dartRegion G.isTransverse d = R ∧ (d.1 : Capped C H) ∈ outer C H}.encard = n ∧
      ∀ d, dartRegion G.isTransverse d = R → (d.1 : Capped C H) ∈ ⋃ l, range (γ l) →
        n = 2 ∧ ∃ p, ∀ d', dartRegion G.isTransverse d' = R →
          (d'.1 : Capped C H) ∈ ⋃ l, range (γ l) → d'.1 = d.1 ∨ d'.1 = p := by
  set M := G.toSquareMap
  obtain ⟨d₀, hd₀⟩ := G.exists_dartRegion_eq_of_isDisc (hp R hR) (h.times_nonempty G)
  -- the darts of the region around one of them
  have hface : ∀ x, dartRegion G.isTransverse x = R →
      M.sA (M.sB x) = M.sB (M.sA x) ∧ ∀ y, dartRegion G.isTransverse y = R ↔
        (y = x ∨ y = M.sA x) ∨ y = M.sB x ∨ y = M.sA (M.sB x) := by
    intro x hx
    have hun : ¬ M.marked x := fun ⟨l, hl⟩ => hR l (hx ▸ hl)
    have hcomm := sA_sB_eq_of_half_le_two M (hhalf x hun)
    refine ⟨hcomm, fun y => ⟨fun hy => ?_, ?_⟩⟩
    · refine ((G.sameFace_of_isDisc (hx.symm ▸ hp R hR) (hy.trans hx.symm)).mem_iff
        (T := {z | (z = x ∨ z = M.sA x) ∨ z = M.sB x ∨ z = M.sA (M.sB x)}) fun a z hz => ?_).1
        (.inl (.inl rfl))
      cases a
      · show (M.sB z = x ∨ M.sB z = M.sA x) ∨ M.sB z = M.sB x ∨ M.sB z = M.sA (M.sB x)
        rcases hz with (rfl | rfl) | rfl | rfl
        · exact .inr (.inl rfl)
        · exact .inr (.inr hcomm.symm)
        · exact .inl (.inl (M.sB_sB x))
        · exact .inl (.inr (by rw [hcomm, M.sB_sB]))
      · show (M.sA z = x ∨ M.sA z = M.sA x) ∨ M.sA z = M.sB x ∨ M.sA z = M.sA (M.sB x)
        rcases hz with (rfl | rfl) | rfl | rfl
        · exact .inl (.inr rfl)
        · exact .inl (.inl (M.sA_sA x))
        · exact .inr (.inr rfl)
        · exact .inr (.inl (M.sA_sA _))
    · rintro ((rfl | rfl) | rfl | rfl)
      exacts [hx, (CurveFrame.dartRegion_edgeStep _ _).trans hx,
        (CurveFrame.dartRegion_edgeStep _ _).trans hx,
        (CurveFrame.dartRegion_edgeStep _ _).trans
          ((CurveFrame.dartRegion_edgeStep _ _).trans hx)]
  have hsB : ∀ x, ((M.sB x).1 : Capped C H) ∈ ⋃ l, range (γ l) ↔
      (x.1 : Capped C H) ∈ ⋃ l, range (γ l) := fun x => by
    obtain ⟨i, hi, hi'⟩ := FarFloer.Sutured.exists_circle_edgeStep G false x
    exact h.mem_cap_iff hi' hi
  have hiff := h.crossing_mem_cap_iff
  -- two or four darts from one of them
  have hcard : ∀ x, (M.sA x = M.sB x ∧ ({x, M.sA x} : Set M.Dart).encard = 2) ∨
      ({x, M.sA x, M.sB x, M.sA (M.sB x)} : Set M.Dart).encard = 4 := fun x => by
    have h01 : x ≠ M.sA x := (M.sA_ne_self x).symm
    by_cases h12 : M.sA x = M.sB x
    · exact .inl ⟨h12, encard_pair h01⟩
    have h02 : x ≠ M.sB x := (M.sB_ne_self x).symm
    have h03 : x ≠ M.sA (M.sB x) := fun e => h12 (by conv_lhs => rw [e, M.sA_sA])
    have h13 : M.sA x ≠ M.sA (M.sB x) := M.sA_injective.ne h02
    have h23 : M.sB x ≠ M.sA (M.sB x) := (M.sA_ne_self _).symm
    refine .inr ?_
    rw [encard_insert_of_notMem (by simp [h01, h02, h03]),
      encard_insert_of_notMem (by simp [h12, h13]), encard_pair h23]
    norm_num
  by_cases hcol : ∃ x, dartRegion G.isTransverse x = R ∧ (x.1 : Capped C H) ∈ ⋃ l, range (γ l)
  · -- a square with two corners on the collar
    obtain ⟨x, hx, hxc⟩ := hcol
    have hA : ∀ y, dartRegion G.isTransverse y = R → (y.1 : Capped C H) ∈ ⋃ l, range (γ l) →
        ((M.sA y).1 : Capped C H) ∉ ⋃ l, range (γ l) := fun y hy hyc =>
      h.notMem_collar_edgeStep G (hy.symm ▸ hR) hyc
    obtain ⟨hcomm, hmem⟩ := hface x hx
    have hxA := hA x hx hxc
    have hxB : ((M.sB x).1 : Capped C H) ∈ ⋃ l, range (γ l) := (hsB x).2 hxc
    have hxAB : ((M.sA (M.sB x)).1 : Capped C H) ∉ ⋃ l, range (γ l) :=
      hA _ ((hmem _).2 (.inr (.inl rfl))) hxB
    have hne : M.sA x ≠ M.sA (M.sB x) := M.sA_injective.ne (M.sB_ne_self x).symm
    refine ⟨2, .inl rfl, ?_, fun d hd hdc => ⟨rfl, ?_⟩⟩
    · refine (congrArg encard ?_).trans ((encard_pair hne).trans Nat.cast_ofNat.symm)
      ext y
      refine ⟨fun ⟨hy, hyo⟩ => ?_, ?_⟩
      · rcases (hmem y).1 hy with (rfl | rfl) | rfl | rfl
        exacts [absurd hyo ((hiff _).1 hxc), .inl rfl, absurd hyo ((hiff _).1 hxB), .inr rfl]
      · rintro (rfl | rfl)
        · exact ⟨(hmem _).2 (.inl (.inr rfl)), not_not.1 fun ho => hxA ((hiff _).2 ho)⟩
        · exact ⟨(hmem _).2 (.inr (.inr rfl)), not_not.1 fun ho => hxAB ((hiff _).2 ho)⟩
    · refine ⟨(M.sB d).1, fun d' hd' hdc' => ?_⟩
      have hdA := hA d hd hdc
      have hdB : ((M.sB d).1 : Capped C H) ∈ ⋃ l, range (γ l) := (hsB d).2 hdc
      have hdAB := hA _ (((hface d hd).2 _).2 (.inr (.inl rfl))) hdB
      rcases ((hface d hd).2 d').1 hd' with (rfl | rfl) | rfl | rfl
      exacts [.inl rfl, absurd hdc' hdA, .inr rfl, absurd hdc' hdAB]
  · push Not at hcol
    obtain ⟨hcomm, hmem⟩ := hface d₀ hd₀
    have hset : {d : (stageSystem γ b (stageBase C H ρ w)).Dart |
        dartRegion G.isTransverse d = R ∧ (d.1 : Capped C H) ∈ outer C H} =
          {d₀, M.sA d₀, M.sB d₀, M.sA (M.sB d₀)} := by
      ext y
      refine ⟨fun hy => ?_, fun hy => ?_⟩
      · rcases (hmem y).1 hy.1 with (rfl | rfl) | rfl | rfl
        exacts [.inl rfl, .inr (.inl rfl), .inr (.inr (.inl rfl)), .inr (.inr (.inr rfl))]
      · have hy' : dartRegion G.isTransverse y = R := by
          rcases hy with rfl | rfl | rfl | rfl
          exacts [(hmem _).2 (.inl (.inl rfl)), (hmem _).2 (.inl (.inr rfl)),
            (hmem _).2 (.inr (.inl rfl)), (hmem _).2 (.inr (.inr rfl))]
        exact ⟨hy', not_not.1 fun ho => hcol y hy' ((hiff _).2 ho)⟩
    rcases hcard d₀ with ⟨he, h2⟩ | h4
    · refine ⟨2, .inl rfl, ?_, fun d hd hdc => absurd hdc (hcol d hd)⟩
      refine hset ▸ (congrArg encard ?_).trans (h2.trans Nat.cast_ofNat.symm)
      rw [← he, M.sA_sA]
      ext y
      simp only [mem_insert_iff, mem_singleton_iff]
      tauto
    · exact ⟨4, .inr rfl, hset ▸ h4.trans Nat.cast_ofNat.symm,
        fun d hd hdc => absurd hdc (hcol d hd)⟩

end IsBased

end FurtherProofs.BorderedNice
