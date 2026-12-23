/-
The ribbons of a picture that show one core run through the feet of the handles.
-/
import Canon.Lemmas.FurtherNotions.KirbyRoute.CoreOrder
import Canon.Lemmas.FurtherNotions.KirbyRoute.Route
import Canon.Lemmas.RibbonGraph.EvalLaws.FigureCorrespondence

/-!
# The route of a core in a picture

A core of a family of bands that runs over the handles of a handlebody is cut into ribbons in the
picture.  These ribbons run through the feet of the handles.

## Main results

* `FurtherNotions.RelativeHandlebody.OneHandlebody.Shows.exists_route`: the ribbons that show a core are
  a curve through the feet of the handles.
-/

open Set Function RibbonGraphB FurtherNotions.KirbyRoute
open CategoryTheory (Category MonoidalCategory RightRigidCategory)

noncomputable section

namespace FurtherNotions.RelativeHandlebody.OneHandlebody

variable {C : Type*} [Category C] [MonoidalCategory C] [RightRigidCategory C] {A B : Boundary C}
  {s t n N : ℕ} {V : OneHandlebody s t} {c : AttachingMap → ℝ}
  {g : Fin n → ℝ × ℝ → V.region.Front} {X : Set (ℝ × ℝ × ℝ)} {D : Diagram A B}

/-- The bases at a coupon belong to its legs. -/
theorem mem_legs_of_isBaseAt {w : Fin D.graph.coupons} {top : Bool}
    {b : Fin D.graph.ribbons × Bool} {x : ℝ} (h : D.IsBaseAt w top b x) :
    b ∈ D.graph.legs w top := by
  obtain ⟨e, top', h1, h2, h3⟩ := D.strand_plaque b.1 w _ _ (Diagram.level_mem b.2)
    (Diagram.mem_unitSquare_level h.2.1 top) h.2.2
  obtain rfl := Diagram.level_inj h3
  rwa [← Diagram.level_inj h2] at h1

/-- A core that meets a coupon meets the other coupon of the handle at the corresponding point. -/
theorem IsStraight.mem_corePoint_not (hg : V.IsStraight (cutRadius c) g) {φ : AttachingMap}
    (hφ : φ ∈ V.region.feet) {e top : Bool} {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) {i : Fin n} {y : ℝ}
    (h : V.footSquare (cutRadius c) φ e (x, level top) ∈ V.corePoint g i y) :
    V.footSquare (cutRadius c) φ (!e) (1 - x, level top) ∈ V.corePoint g i y := by
  have hr := hg.isCut.mem φ hφ e
  have hr0 : 0 < cutRadius c φ e := by linarith [hr.1]
  obtain ⟨p, hp, h2⟩ := h
  obtain rfl := V.injective_toCube h2
  refine ⟨_, (hg.isPicturePoint_invert hφ ((norm_couponSquare_eq_iff hr0 e
    (Diagram.mem_unitSquare_level hx top)).2 ⟨top, rfl⟩) hp).1, ?_⟩
  rw [invert_couponSquare hr0, ← cutRadius_not, footSquare]

namespace Shows

/-- Legs of the two coupons of a handle at corresponding points. -/
theorem exists_isBaseAt (hD : V.Shows (cutRadius c) g X D) (hg : V.IsStraight (cutRadius c) g)
    {φ : AttachingMap} (hφ : φ ∈ V.region.feet) {e : Bool} {w w' : Fin D.graph.coupons}
    (hw : EqOn (D.plaque w) (V.footSquare (cutRadius c) φ e) unitSquare)
    (hw' : EqOn (D.plaque w') (V.footSquare (cutRadius c) φ (!e)) unitSquare) {top : Bool}
    {b : Fin D.graph.ribbons × Bool} {x : ℝ} (h : D.IsBaseAt w top b x) :
    ∃ b', D.IsBaseAt w' top b' (1 - x) := by
  obtain ⟨-, hx, h1⟩ := h
  have hx' : 1 - x ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  obtain ⟨p, τ, ν, hp, h2, -⟩ := hD.exists_isPicturePoint b.1 _ (Diagram.level_mem b.2)
  obtain rfl := V.injective_toCube ((h2.trans h1).trans (hw (Diagram.mem_unitSquare_level hx top)))
  obtain ⟨τ', ν', h3⟩ := hg.isPicturePoint_opposite hφ hx ⟨τ, ν, hp⟩
  have hq := Diagram.mem_unitSquare_level hx' top
  obtain ⟨r, σ, hσ, h4⟩ := hD.exists_strand_eq _ _ _ h3 (hD.footSquare_notMem φ hφ (!e) _ hq)
  have h5 := h4.symm.trans (hw' hq).symm
  obtain ⟨e', top', h6, rfl, h7⟩ := D.strand_plaque r w' σ _ hσ hq h5
  obtain rfl := Diagram.level_inj h7
  exact ⟨(r, e'), D.annular_eq_false_of_mem_legs h6, hx', h5⟩

/-- **The route of a core.**  The ribbons of a picture that show one core form a curve that runs
through the feet of the handles, if the core is cut at one more place, with parameter `x₀`. -/
theorem exists_route (hD : V.Shows (cutRadius c) g X D) (hg : V.IsStraight (cutRadius c) g)
    (hup : ∀ φ ∈ V.region.feet, IsUpright φ) {ι : Fin N → AttachingMap} (hι : Injective ι)
    (hf : ∀ j, ι j ∈ V.region.feet) {i : Fin n} {x₀ : ℝ}
    (h0 : ∀ r, ∀ σ ∈ Icc (0 : ℝ) 1, D.strand r σ ∈ V.corePoint g i x₀ →
      ∃ e w top, σ = level e ∧ (r, e) ∈ D.graph.legs w top)
    (h1 : ∀ j e top, ∀ x ∈ Ioo (0 : ℝ) 1,
      V.footSquare (cutRadius c) (ι j) e (x, level top) ∉ V.corePoint g i x₀) :
    ∃ R : Route D.graph N, R.arcs = {r | D.strand r '' Icc 0 1 ⊆ V.coreSet g i} ∧ ∀ j e,
      EqOn (D.plaque (R.foot (j, e))) (V.footSquare (cutRadius c) (ι j) e) unitSquare := by
  have hρ := hg.isCut
  choose w hw using fun x : Fin N × Bool => hD.exists_plaque_eq (ι x.1) (hf x.1) x.2
  have hwinj : Injective w := by
    rintro ⟨j, e⟩ ⟨j', e'⟩ h
    have hq := Diagram.mem_unitSquare_level (x := 1 / 2) ⟨by norm_num, by norm_num⟩ true
    have h2 : ∀ j e, couponSquare (cutRadius c (ι j) e) e (1 / 2, level true) ∈
        Metric.closedBall (0 : Space) 2 := fun j e => by
      have h3 := hρ.mem _ (hf j) e
      rw [mem_closedBall_zero_iff,
        (norm_couponSquare_eq_iff (by linarith [h3.1]) e hq).2 ⟨true, rfl⟩]
      exact h3.2.le
    obtain ⟨h3, rfl, -⟩ := V.region.isFeet.injective _ (hf j) _ (hf j') e e' _ (h2 j e) _ (h2 j' e')
      (V.injective_toCube ((hw (j, e) hq).symm.trans ((congrArg (D.plaque · _) h).trans
        (hw (j', e') hq))))
    rw [hι h3]
  have hth : ∀ b, ∃ b', ∀ j top x, D.IsBaseAt (w (j, false)) top b x →
      D.IsBaseAt (w (j, true)) top b' (1 - x) := by
    intro b
    by_cases h : ∃ j top x, D.IsBaseAt (w (j, false)) top b x
    · obtain ⟨j, top, x, h⟩ := h
      obtain ⟨b', h'⟩ := hD.exists_isBaseAt hg (hf j) (hw (j, false)) (hw (j, true)) h
      refine ⟨b', fun j' top' x' h2 => ?_⟩
      obtain ⟨h3, h4⟩ := D.plaque_injective _ _ _ _ (Diagram.mem_unitSquare_level h2.2.1 _)
        (Diagram.mem_unitSquare_level h.2.1 _) (h2.2.2.symm.trans h.2.2)
      obtain ⟨rfl, h5⟩ := Prod.ext_iff.1 h4
      obtain rfl := Diagram.level_inj h5
      obtain rfl : j' = j := congrArg Prod.fst (hwinj h3)
      exact h'
    · exact ⟨b, fun j top x h' => absurd ⟨j, top, x, h'⟩ h⟩
  choose through hth using hth
  have hleg : ∀ {v top b}, b ∈ D.graph.legs v top → ∃ x, D.IsBaseAt v top b x := by
    intro v top b hb
    obtain ⟨x, hx, h⟩ := D.exists_isLegAt hb
    exact ⟨x, D.annular_eq_false_of_mem_legs hb, hx, h.1⟩
  have hcore : ∀ {j top b x}, D.IsBaseAt (w (j, false)) top b x → ∀ i' y,
      (D.strand b.1 (level b.2) ∈ V.corePoint g i' y ↔
      D.strand (through b).1 (level (through b).2) ∈ V.corePoint g i' y) := by
    intro j top b x h i' y
    have h' := hth b j top x h
    have hx' := h'.2.1
    rw [h.2.2, h'.2.2, hw (j, false) (Diagram.mem_unitSquare_level h.2.1 top),
      hw (j, true) (Diagram.mem_unitSquare_level hx' top)]
    refine ⟨hg.mem_corePoint_not (hf j) h.2.1, fun h2 => ?_⟩
    have h3 := hg.mem_corePoint_not (hf j) hx' h2
    rwa [sub_sub_cancel] at h3
  have harcs : ∀ {b : Fin D.graph.ribbons × Bool} {y : ℝ},
      D.strand b.1 (level b.2) ∈ V.corePoint g i y → D.strand b.1 '' Icc 0 1 ⊆ V.coreSet g i := by
    rintro b y ⟨p, hp, h⟩
    exact (hD.subset_or_disjoint hg hup i b.1).resolve_right fun h2 => disjoint_left.1 h2
      ⟨_, Diagram.level_mem b.2, rfl⟩ ⟨y, p, hp, h⟩
  obtain ⟨rank, hrank⟩ := hD.exists_rank hg (i := i) fun r σ hσ h => by
    obtain ⟨e, -, -, rfl, -⟩ := h0 r σ (Ioo_subset_Icc_self hσ) h
    cases e <;> simp [level] at hσ
  refine ⟨⟨w, hwinj, through, ?_, {r | D.strand r '' Icc 0 1 ⊆ V.coreSet g i}, ?_, ?_, rank, ?_⟩,
    rfl, fun j e => hw (j, e)⟩
  · intro j top
    obtain ⟨xs, hxs, hxsI, hx⟩ := D.legs_attached (w (j, false)) top
    obtain ⟨ys, hys, hysI, hy⟩ := D.legs_attached (w (j, true)) top
    have hx' := D.forall₂_isBaseAt _ top hxsI hx
    have hy' := D.forall₂_isBaseAt _ top hysI hy
    have h2 : List.Forall₂ (D.IsBaseAt (w (j, true)) top)
        ((D.graph.legs (w (j, false)) top).map through).reverse (xs.map (1 - ·)).reverse := by
      refine List.rel_reverse ?_
      rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
      exact hx'.imp fun b x h => hth b j top x h
    have h3 : ys = (xs.map (1 - ·)).reverse := by
      refine hys.eq_reverse_of_mem_iff_of_sortedGT (fun y => ?_) ?_
      · rw [List.mem_map]
        constructor
        · intro hy1
          obtain ⟨b, -, hb⟩ := Diagram.exists_mem_of_forall₂_of_mem_right hy' hy1
          obtain ⟨b', hb'⟩ := hD.exists_isBaseAt hg (hf j) (hw (j, true)) (hw (j, false)) hb
          exact ⟨1 - y, (List.rel_mem ⟨D.leftUnique_isBaseAt _ top, D.rightUnique_isBaseAt _ top⟩
            hb' hx').1 (mem_legs_of_isBaseAt hb'), by ring⟩
        · rintro ⟨x, hx1, rfl⟩
          obtain ⟨b, -, hb⟩ := Diagram.exists_mem_of_forall₂_of_mem_right hx' hx1
          have hb' := hth b j top x hb
          exact (List.rel_mem ⟨D.leftUnique_isBaseAt _ top, D.rightUnique_isBaseAt _ top⟩
            hb' hy').1 (mem_legs_of_isBaseAt hb')
      · rw [List.sortedGT_iff_pairwise, List.pairwise_map]
        exact hxs.pairwise.imp fun h => by linarith
    rw [h3] at hy'
    exact List.left_unique_forall₂' (D.leftUnique_isBaseAt _ top) hy' h2
  · intro r hr e
    rcases D.graph.isFree_or_annular_or_mem_legs (r, e) with h | h | h
    · obtain ⟨top, a, -, -, -, h2, -⟩ := D.free_end (r, e) h
      obtain ⟨y, p, hp, h3⟩ := hr ⟨_, Diagram.level_mem e, rfl⟩
      have h4 := V.mem_region_carrier.1 hp.1.1
      have h5 : (toCube V.height p).2.2 = level top := by rw [h3, h2]
      have h6 : (toCube V.height p).2.2 * (V.height + 2) = p 2 + 1 :=
        div_mul_cancel₀ _ (by linarith [h4.1.trans h4.2])
      rw [h5] at h6
      cases top <;> simp [level] at h6 <;> linarith [h4.1, h4.2]
    · obtain ⟨y, hy, h2⟩ := hg.exists_mem_Ico (hr ⟨_, Diagram.level_mem false, rfl⟩) x₀
      have h3 : D.strand r (level true) = D.strand r (level false) := by
        simpa [level] using (D.annular_periodic r h).1 0
      rcases hy.1.eq_or_lt with rfl | hy0
      · obtain ⟨e', v, top, -, h4⟩ := h0 r _ (Diagram.level_mem false) h2
        exact absurd h4 (D.graph.annular_not_leg r e' v top h)
      · rcases hrank (r, false) (r, true) (by simp) hr hr y ⟨hy0, hy.2⟩ h2 (h3 ▸ h2) with
          ⟨-, -, h4⟩ | ⟨-, -, h4⟩ <;> exact absurd h4 (lt_irrefl _)
    · exact h
  · intro j top b hb
    obtain ⟨x, h⟩ := hleg hb
    constructor
    · intro h2
      obtain ⟨y, h3⟩ := h2 ⟨_, Diagram.level_mem _, rfl⟩
      exact harcs ((hcore h i y).2 h3)
    · intro h2
      obtain ⟨y, h3⟩ := h2 ⟨_, Diagram.level_mem _, rfl⟩
      exact harcs ((hcore h i y).1 h3)
  · intro j top b hb hr
    obtain ⟨x, h⟩ := hleg hb
    obtain ⟨y, hy, h2⟩ := hg.exists_mem_Ico (hr ⟨_, Diagram.level_mem b.2, rfl⟩) x₀
    have h3 := (hcore h i y).1 h2
    have hy0 : x₀ ≠ y := by
      rintro rfl
      rw [h.2.2, hw (j, false) (Diagram.mem_unitSquare_level h.2.1 top)] at h2
      exact h1 j false top _ h.2.1 h2
    refine hrank b (through b) (fun h4 => ?_) hr (harcs h3) y ⟨hy.1.lt_of_ne hy0, hy.2⟩ h2 h3
    have h5 := mem_legs_of_isBaseAt (hth b j top x h)
    rw [← h4] at h5
    simpa using hwinj (D.graph.eq_of_mem_legs hb h5).1

end Shows

end FurtherNotions.RelativeHandlebody.OneHandlebody

end
