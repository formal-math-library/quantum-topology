/-
The germ of a child from the germs of the rounded cuts.
-/
import Canon.KnotFloer.Proofs.Fibred.CutGermChildren
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.GroupoidMeet

/-!
# The germ of a child

The germs of the rounded cuts just above an admissible width contain, above this width, germs of the
children.  So when they are onto in the piece less the sheet, the small germs of each child are onto
in the open child.

## Main results

* `FurtherTheorems.ZeroSurgery.exists_joinedIn_sideGerm`
* `FurtherTheorems.ZeroSurgery.eventually_isGroupoidOnto_sideGerm_of_cutGerm`
-/

noncomputable section

open Set Filter Topology Function unitInterval Canon Canon.Sutured Canon.Sutured.Piece
open FarFloer.FibredDetection
open scoped Manifold ContDiff

namespace FurtherTheorems.ZeroSurgery

/-- A union `B` of path components of `L` meets a set that is onto in `L` in one that is onto in
`B`. -/
theorem isGroupoidOnto_inter_of_joinedIn {X : Type*} [TopologicalSpace X] {A B L : Set X}
    (h : IsGroupoidOnto A L) (hBL : B ⊆ L) (hB : ∀ {x y}, x ∈ B → JoinedIn L x y → y ∈ B) :
    IsGroupoidOnto (A ∩ B) B := by
  have hpath : ∀ {x y : X} (p : Path x y), x ∈ B → (∀ t, p t ∈ L) → ∀ t, p t ∈ B :=
    fun p hx hp t => hB hx ⟨(p.subpath 0 t).cast p.source.symm rfl, fun s => hp _⟩
  refine ⟨inter_subset_right, fun b hb => ?_, fun {a a'} ha ha' p hp => ?_⟩
  · obtain ⟨a, ha, η, hη⟩ := h.joined b (hBL hb)
    have hη' := hpath η hb hη
    exact ⟨a, ⟨ha, by simpa using hη' 1⟩, η, hη'⟩
  · obtain ⟨q, hq, hpq⟩ := h.onto ha.1 ha'.1 p fun t => hBL (hp t)
    obtain ⟨F, hF⟩ := hpq.exists_homotopy
    refine ⟨q, fun t => ⟨hq t, hpath q ha.2 (fun t => h.subset (hq t)) t⟩,
      Path.HomotopicIn.of_homotopy F fun z => ?_⟩
    exact hpath (F.evalAt z.2) (hp z.2) (fun u => hF (u, z.2)) z.1

variable {N : Type} [TopologicalSpace N] [T2Space N] [SigmaCompactSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] {P : Piece N} {φ : N → ℂ}

/-- Each point of a small germ along `R₋` is joined in it to points that are as near the edge as
wished, at which the suture function is bounded away from zero. -/
theorem exists_joinedIn_sideGerm (P : Piece N) :
    ∃ d > (0 : ℝ), ∀ η ∈ Ioc 0 d, ∀ x ∈ sideGerm P.height P.sign η, ∀ τ > (0 : ℝ),
      ∃ y, JoinedIn (sideGerm P.height P.sign η) x y ∧ P.height y < τ ∧ P.sign y ≤ -d := by
  -- the flows next to an empty sheet
  have hφ : P.IsSheet fun _ => -1 :=
    { contMDiff := contMDiff_const
      norm_eq_one := fun _ _ => by simp
      regular := fun _ _ h => absurd h (by norm_num)
      transverse := fun _ _ h => absurd h (by norm_num)
      transverse_sutures := fun _ _ _ h => absurd h (by norm_num)
      ne_one_of_filled := fun _ _ => by norm_num }
  obtain ⟨Φ, hΦ, hΦ0, e₁, he₁, h₁⟩ := exists_sutureFlow hφ
  obtain ⟨Ψ, hΨ, hΨ0, e₂, he₂, h₂⟩ := exists_heightFlow hφ
  refine ⟨min e₁ e₂, lt_min he₁ he₂, fun η hη x ⟨hx0, hxη, hxs⟩ τ hτ => ?_⟩
  obtain ⟨hη₁, hη₂⟩ := le_min_iff.1 hη.2
  have hd : 0 < min e₁ e₂ := lt_min he₁ he₂
  have hd₁ : min e₁ e₂ ≤ e₁ := min_le_left _ _
  have hd₂ : min e₁ e₂ ≤ e₂ := min_le_right _ _
  -- down the band of the sutures
  obtain ⟨z, hxz, hzh, hzs⟩ : ∃ z, JoinedIn (sideGerm P.height P.sign η) x z ∧
      P.height z = P.height x ∧ P.sign z ≤ -min e₁ e₂ := by
    rcases le_or_gt (P.sign x) (-min e₁ e₂) with h | h
    · exact ⟨x, JoinedIn.refl ⟨hx0, hxη, hxs⟩, rfl, h⟩
    have key : ∀ r ∈ Icc 0 (P.sign x + min e₁ e₂), P.height (Φ r x) = P.height x ∧
        P.sign (Φ r x) = P.sign x - r := fun r hr => by
      obtain ⟨e1, e2, -⟩ := h₁ x hx0.le (by linarith) (abs_le.2 ⟨by linarith, by linarith⟩) r
        ⟨hr.1, by linarith [hr.2]⟩
      exact ⟨e1, e2⟩
    have hr : 0 ≤ P.sign x + min e₁ e₂ := by linarith
    refine ⟨_, joinedIn_flow hΦ hΦ0 hr fun r hr => ?_, (key _ ⟨hr, le_rfl⟩).1, ?_⟩
    · obtain ⟨e1, e2⟩ := key r hr
      exact ⟨e1.symm ▸ hx0, e1.symm ▸ hxη, e2.trans_lt (by linarith [hr.1])⟩
    · linarith [(key _ ⟨hr, le_rfl⟩).2]
  -- down the height
  obtain ⟨m, hm, hm'⟩ := exists_between (lt_min hx0 hτ)
  obtain ⟨hmx, hmτ⟩ := lt_min_iff.1 hm'
  have key : ∀ r ∈ Icc 0 (P.height x - m), P.height (Ψ r z) = P.height x - r ∧
      P.sign (Ψ r z) ≤ -min e₁ e₂ := fun r hr => by
    obtain ⟨e1, e2, -⟩ := h₂ z (by linarith) (by linarith) r ⟨hr.1, by linarith [hr.2]⟩
    exact ⟨e1.trans (by rw [hzh]), e2.elim (fun h => h ▸ hzs) fun h => h.2.trans (by linarith)⟩
  have hr : 0 ≤ P.height x - m := by linarith
  refine ⟨_, hxz.trans (joinedIn_flow hΨ hΨ0 hr fun r hr => ?_), ?_, (key _ ⟨hr, le_rfl⟩).2⟩
  · obtain ⟨e1, e2⟩ := key r hr
    exact ⟨e1.symm ▸ by linarith [hr.2], e1.trans_lt (by linarith [hr.1]), e2.trans_lt
      (by linarith [hη.1])⟩
  · linarith [(key _ ⟨hr, le_rfl⟩).1]

/-- The germs of the rounded cuts above an admissible width are onto in the open cut of this width,
if the whole germs are onto in the piece less the sheet. -/
theorem isGroupoidOnto_levelGerm_of_cutGerm {ε δ : ℝ} (hφ : P.IsSheet φ)
    (hε : P.IsAdmissibleWidth φ ε) (hδ : ε < δ)
    (h : IsGroupoidOnto (cutGerm P φ δ) (cutInterior P φ)) :
    IsGroupoidOnto {x | cutGauge φ x * P.height x ∈ Ioo ε δ ∧ P.cutSign φ x < 0}
      {x | ε < cutGauge φ x * P.height x} := by
  set G : N → ℝ := fun x => cutGauge φ x * P.height x
  have hG : Continuous G := (contMDiff_cutGauge_mul_height hφ).continuous
  refine isGroupoidOnto_of_isGroupoidEquiv (IsGroupoidOnto.trans ?_ h)
    (isGroupoidEquiv_levelSup hφ hε) fun x hx => hx.1.1
  -- the part of the germ above a positive level is pushed above the width
  have key : ∀ a ∈ Ioo 0 ε, IsGroupoidOnto {x | G x ∈ Ioo ε δ ∧ P.cutSign φ x < 0}
      {x | G x ∈ Ioo a δ ∧ P.cutSign φ x < 0} := by
    intro a ha
    obtain ⟨η, hη, Φ, hΦ, hΦ0, hflow⟩ := exists_levelFlow hφ hε ha.1
    obtain ⟨c, hεc, hc⟩ := exists_between (lt_min hδ (lt_add_of_pos_right ε hη))
    obtain ⟨hcδ, hcη⟩ := lt_min_iff.1 hc
    have hmove : ∀ x, G x ∈ Ioo a δ ∧ P.cutSign φ x < 0 → ∀ u : I,
        G x ≤ G (Φ (u * max 0 (c - G x)) x) ∧ G (Φ (u * max 0 (c - G x)) x) < δ ∧
          P.cutSign φ (Φ (u * max 0 (c - G x)) x) < 0 ∧
          (u = 1 → ε < G (Φ (u * max 0 (c - G x)) x)) := by
      rintro x ⟨hx, hxs⟩ u
      rcases le_or_gt c (G x) with hxc | hxc
      · rw [max_eq_left (sub_nonpos.2 hxc), mul_zero, hΦ0]
        exact ⟨le_rfl, hx.2, hxs, fun _ => hεc.trans_le hxc⟩
      rw [max_eq_right (sub_nonneg.2 hxc.le)]
      have h1 : (u : ℝ) * (c - G x) ≤ c - G x :=
        mul_le_of_le_one_left (sub_nonneg.2 hxc.le) u.2.2
      have h2 : 0 ≤ (u : ℝ) * (c - G x) := mul_nonneg u.2.1 (sub_nonneg.2 hxc.le)
      obtain ⟨e1, e2⟩ := hflow x (u * (c - G x)) ⟨hx.1.le, by linarith⟩ ⟨by linarith [hx.1],
        by linarith⟩
      refine ⟨by linarith, by linarith, e2.2 hxs, fun hu => ?_⟩
      rw [hu, Icc.coe_one, one_mul] at e1 ⊢
      linarith
    have hsub : {x | G x ∈ Ioo ε δ ∧ P.cutSign φ x < 0} ⊆ {x | G x ∈ Ioo a δ ∧ P.cutSign φ x < 0} :=
      fun x hx => ⟨⟨ha.2.trans hx.1.1, hx.1.2⟩, hx.2⟩
    refine (IsGroupoidEquiv.of_push hsub (fun p => Φ (p.1 * max 0 (c - G p.2)) p.2)
      (Continuous.continuousOn (by fun_prop)) (fun x _ => by simp [hΦ0]) (fun u x hx => ?_)
      (fun u x hx => ?_) fun x hx => ?_).toIsGroupoidOnto
    · obtain ⟨k1, k2, k3, -⟩ := hmove x hx u
      exact ⟨⟨hx.1.1.trans_le k1, k2⟩, k3⟩
    · obtain ⟨k1, k2, k3, -⟩ := hmove x (hsub hx) u
      exact ⟨⟨hx.1.1.trans_le k1, k2⟩, k3⟩
    · obtain ⟨-, k2, k3, k4⟩ := hmove x hx 1
      exact ⟨⟨k4 rfl, k2⟩, k3⟩
  refine ⟨fun x hx => ⟨⟨hε.1.trans hx.1.1, hx.1.2⟩, hx.2⟩, fun b hb => ?_,
    fun {x y} hx hy p hp => ?_⟩
  · obtain ⟨a, ha, ha'⟩ := exists_between (lt_min hε.1 hb.1.1)
    obtain ⟨haε, hab⟩ := lt_min_iff.1 ha'
    obtain ⟨z, hz, η, hη⟩ := (key a ⟨ha, haε⟩).joined b ⟨⟨hab, hb.1.2⟩, hb.2⟩
    exact ⟨z, hz, η, fun t => ⟨⟨ha.trans (hη t).1.1, (hη t).1.2⟩, (hη t).2⟩⟩
  · obtain ⟨m, hm, hpm⟩ := exists_pos_le isCompact_univ (hG.comp p.continuous).continuousOn
      fun t _ => (hp t).1.1
    obtain ⟨a, ha, ha'⟩ := exists_between (lt_min hε.1 hm)
    obtain ⟨haε, ham⟩ := lt_min_iff.1 ha'
    obtain ⟨q, hq, hpq⟩ := (key a ⟨ha, haε⟩).onto hx hy p fun t =>
      ⟨⟨ham.trans_le (hpm t trivial), (hp t).1.2⟩, (hp t).2⟩
    exact ⟨q, hq, hpq.mono fun z hz => ⟨⟨ha.trans hz.1.1, hz.1.2⟩, hz.2⟩⟩

/-- **The germ of a child.**  If the germs of the rounded cuts of the widths just above an
admissible one are onto in the piece less the sheet, the small germs of the children of this width
are onto in the open children. -/
theorem eventually_isGroupoidOnto_sideGerm_of_cutGerm {ε δ₀ : ℝ} {P' : Piece N} (hφ : P.IsSheet φ)
    (hδ₀ : ε < δ₀) (h : ∀ δ ∈ Ioo ε δ₀, IsGroupoidOnto (cutGerm P φ δ) (cutInterior P φ))
    (hP' : P.IsChildOfWidth φ ε P') :
    ∀ᶠ η in 𝓝[>] (0 : ℝ),
      IsGroupoidOnto (sideGerm P'.height P'.sign η) {x | 0 < P'.height x} := by
  set G : N → ℝ := fun x => cutGauge φ x * P.height x
  have hS := (contMDiff_cutSign (P := P) hφ.contMDiff).continuous
  have hG : ∀ x ∈ P'.side, G x = P'.height x + ε := fun x hx => by
    rw [hP'.height_eq hx, cutHeight, sub_add_cancel]
  have hB : ∀ x, 0 < P'.height x ↔ x ∈ P'.side ∧ ε < G x := fun x => by
    refine ⟨fun hx => ⟨hx.le, ?_⟩, fun hx => ?_⟩
    · rw [hG x hx.le]
      linarith
    · linarith [hG x hx.1, hx.2]
  obtain ⟨d, hd, hjoin⟩ := exists_joinedIn_sideGerm P'
  -- next to the part of the edge where the suture function is bounded away from zero
  obtain ⟨τ, hτ, hτS⟩ := exists_pos_subset (V := {x | P.cutSign φ x < 0})
    (isOpen_lt hS continuous_const)
    (P'.isCompact_side.inter_right (isClosed_le P'.continuous_sign (continuous_const (y := -d))))
    P'.continuous_height fun x hx hx0 => by
      have hx' : P'.sign x ≤ -d := hx.2
      obtain ⟨e1, e2⟩ := hP'.2.2.2.1 x (hx0.antisymm hx.1)
      have hx'' : P'.sign x < 0 := by linarith
      exact lt_of_le_of_ne (not_lt.1 (mt e1.2 hx''.not_gt)) (mt e2.2 hx''.ne)
  filter_upwards [Ioc_mem_nhdsGT hd] with η hη
  -- the germ of a width just above the given one lies in the germ of the child
  obtain ⟨τ', hτ', hτS'⟩ := exists_pos_subset (V := {x | P'.height x < η ∧ P'.sign x < η})
    ((isOpen_lt P'.continuous_height continuous_const).inter
      (isOpen_lt P'.continuous_sign continuous_const))
    (P'.isCompact_side.inter_right (isClosed_le hS (continuous_const (y := 0))))
    P'.continuous_height fun x hx hx0 => by
      have hx' : P.cutSign φ x ≤ 0 := hx.2
      obtain ⟨e1, -⟩ := hP'.2.2.2.1 x (hx0.antisymm hx.1)
      exact ⟨hx0.trans_lt hη.1, lt_of_le_of_lt (not_lt.1 fun h => hx'.not_gt (e1.1 h)) hη.1⟩
  obtain ⟨δ, hδ, hδ'⟩ := exists_between (lt_min hδ₀ (lt_add_of_pos_right ε hτ'))
  obtain ⟨hδδ₀, hδτ⟩ := lt_min_iff.1 hδ'
  have hΓ := isGroupoidOnto_inter_of_joinedIn
    (isGroupoidOnto_levelGerm_of_cutGerm hφ hP'.1 hδ (h δ ⟨hδ, hδδ₀⟩))
    (B := {x | 0 < P'.height x}) (fun x hx => ((hB x).1 hx).2) fun {x y} hx hxy => by
      obtain ⟨x₀, -, hx₀⟩ := hP'.2.1
      refine (hB y).2 ⟨?_, hxy.target_mem⟩
      have hxs := ((hB x).1 hx).1
      rw [hx₀] at hxs ⊢
      rw [connectedComponentIn_eq hxs]
      refine (isPreconnected_range hxy.somePath.continuous).subset_connectedComponentIn
        ⟨0, hxy.somePath.source⟩ ?_ ⟨1, hxy.somePath.target⟩
      refine range_subset_iff.2 fun t => ?_
      have ht : ε < G (hxy.somePath t) := hxy.somePath_mem t
      exact sub_nonneg.2 ht.le
  refine hΓ.of_between (fun x ⟨⟨hxG, hxs⟩, (hx : 0 < P'.height x)⟩ => ⟨hx, ?_⟩)
    (sideGerm_subset _ _ _) fun x hx => ?_
  · exact hτS' x ⟨hx.le, hxs.le⟩ (by linarith [hxG.2, hG x hx.le])
  · obtain ⟨y, hxy, hyh, hys⟩ := hjoin η hη x hx (min τ (δ - ε)) (lt_min hτ (sub_pos.2 hδ))
    obtain ⟨h1, h2⟩ := lt_min_iff.1 hyh
    have hy : 0 < P'.height y := hxy.target_mem.1
    exact ⟨y, ⟨⟨⟨((hB y).1 hy).2, by linarith [hG y hy.le]⟩, hτS y ⟨hy.le, hys⟩ h1.le⟩, hy⟩,
      hxy.somePath, hxy.somePath_mem⟩

end FurtherTheorems.ZeroSurgery
