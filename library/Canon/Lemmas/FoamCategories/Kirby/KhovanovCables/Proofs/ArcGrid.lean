/-
The arcs of a grid of crossings on a drawn link.
-/
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.Proofs.CodeLines
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.Proofs.DrawnArcs

/-!
# Grids of crossings

Curves along a drawn link cross others from the right to the left, each of the first the others one
after the other.  The edges of the code between the crossings are those of a cabled crossing.

## Main definitions

* `FoamCat.arcOver`: the edge or free circle over a point of the plane.

## Main results

* `FoamCat.exists_arcGrid`: the edges of a grid.
-/

noncomputable section

open Canon.LinkHomology Set Filter KhRTwo
open scoped ContDiff Topology

namespace FoamCat

variable {Z : Canon.DrawnDiagram} {q : MarkedPoint Z.diagram.toUnorientedDiagram} {y : ℝ × ℝ}

/-- The edge or free circle over a point of the plane that is no crossing. -/
def arcOver (Z : Canon.DrawnDiagram) [Nonempty (CodeArc Z.diagram)] (y : ℝ × ℝ) :
    CodeArc Z.diagram :=
  Classical.epsilon fun e => ∃ q, IsOver Z q y ∧ codeArc _ q = e

variable [Nonempty (CodeArc Z.diagram)]

theorem codeArc_eq_arcOver_iff {p : MarkedPoint Z.diagram.toUnorientedDiagram}
    (h : IsOver Z p y) : codeArc _ q = arcOver Z y ↔ IsOver Z q y := by
  obtain ⟨p', hp', he⟩ : ∃ q, IsOver Z q y ∧ codeArc _ q = arcOver Z y :=
    Classical.epsilon_spec (p := fun e => ∃ q, IsOver Z q y ∧ codeArc _ q = e) ⟨_, p, h, rfl⟩
  rw [← he, eq_comm, Quotient.eq]
  exact ⟨hp'.of_samePlace, hp'.samePlace⟩

theorem arcOver_eq_codeArc (h : IsOver Z q y) : arcOver Z y = codeArc _ q :=
  ((codeArc_eq_arcOver_iff h).2 h).symm

omit [Nonempty (CodeArc Z.diagram)] in
/-- A marked point lies over each point that is no crossing. -/
theorem exists_isOver {P : EuclideanSpace ℝ (Fin 3)} (hP : P ∈ Z.link.image) (h : IsSingle Z P) :
    ∃ q, IsOver Z q (planePoint P) := by
  obtain ⟨i, u, rfl⟩ := mem_iUnion.1 hP
  exact ⟨_, isOver_pointAt h.not_isDoublePoint⟩

/-- A connected part of the link without crossings lies on one arc. -/
theorem arcOver_eq_of_isPreconnected {S : Set (EuclideanSpace ℝ (Fin 3))} (hS : IsPreconnected S)
    (hsub : S ⊆ Z.link.image) (hd : ∀ P ∈ S, IsSingle Z P) {P P' : EuclideanSpace ℝ (Fin 3)}
    (hP : P ∈ S) (hP' : P' ∈ S) : arcOver Z (planePoint P) = arcOver Z (planePoint P') := by
  obtain ⟨q, hq⟩ := exists_isOver (hsub hP) (hd P hP)
  rw [arcOver_eq_codeArc hq, arcOver_eq_codeArc (hq.of_isPreconnected hS hsub hd hP hP')]

/-- A smooth curve runs along the drawn link during the time `[-δ, δ]`, through crossings at most at
the times in `S`. -/
structure IsTrack (Z : Canon.DrawnDiagram) (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (δ : ℝ)
    (S : Set ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ γ
  mem : ∀ t ∈ Icc (-δ) δ, γ t ∈ Z.link.image
  isSingle : ∀ t ∈ Icc (-δ) δ, t ∉ S → IsSingle Z (γ t)

/-- Between crossings the curve lies on one arc. -/
theorem IsTrack.arcOver_eq {γ : ℝ → EuclideanSpace ℝ (Fin 3)} {δ : ℝ} {S : Set ℝ}
    (h : IsTrack Z γ δ S) {s t : ℝ} (hs : s ∈ Icc (-δ) δ) (ht : t ∈ Icc (-δ) δ)
    (hS : ∀ u ∈ uIcc s t, u ∉ S) :
    arcOver Z (planePoint (γ s)) = arcOver Z (planePoint (γ t)) := by
  have hsub : uIcc s t ⊆ Icc (-δ) δ := uIcc_subset_Icc hs ht
  refine arcOver_eq_of_isPreconnected (S := γ '' uIcc s t)
    (isPreconnected_uIcc.image _ h.contDiff.continuous.continuousOn) ?_ ?_
    (mem_image_of_mem _ left_mem_uIcc) (mem_image_of_mem _ right_mem_uIcc)
  · rintro _ ⟨u, hu, rfl⟩
    exact h.mem u (hsub hu)
  · rintro _ ⟨u, hu, rfl⟩
    exact h.isSingle u (hsub hu) (hS u hu)

/-- **The arcs of a curve** that passes the crossings at the increasing times `X b` for `b < B`. -/
theorem IsTrack.exists_arcs {γ : ℝ → EuclideanSpace ℝ (Fin 3)} {δ : ℝ} {B : ℕ} {X : ℕ → ℝ}
    (h : IsTrack Z γ δ {t | ∃ b < B, t = X b}) (hδ : 0 < δ) (hX : ∀ b < B, |X b| < δ)
    (hmono : ∀ b b', b < b' → b' < B → X b < X b') :
    ∃ ξ : ℕ → CodeArc Z.diagram, ξ 0 = arcOver Z (planePoint (γ (-δ))) ∧
      ξ B = arcOver Z (planePoint (γ δ)) ∧
      ∀ b < B, ∀ᶠ t in 𝓝[>] (0 : ℝ), arcOver Z (planePoint (γ (X b - t))) = ξ b ∧
        arcOver Z (planePoint (γ (X b + t))) = ξ (b + 1) := by
  let τ : ℕ → ℝ := fun b => if b = 0 then -δ else if b = B then δ else (X (b - 1) + X b) / 2
  have hδm : -δ ∈ Icc (-δ) δ := ⟨le_rfl, by linarith⟩
  have hδM : δ ∈ Icc (-δ) δ := ⟨by linarith, le_rfl⟩
  have hle : ∀ b b', b ≤ b' → b' < B → X b ≤ X b' := fun b b' hb hb' =>
    hb.eq_or_lt.elim (fun e => e ▸ le_rfl) fun hlt => (hmono b b' hlt hb').le
  -- the times between the crossings
  have hlow : ∀ b < B, τ b ∈ Icc (-δ) δ ∧ τ b < X b ∧ ∀ b' < b, X b' < τ b := by
    intro b hb
    have h1 := abs_lt.1 (hX b hb)
    rcases Nat.eq_zero_or_pos b with rfl | hpos
    · exact ⟨by simpa [τ] using hδ.le, by simpa [τ] using h1.1, by simp⟩
    · have h2 := abs_lt.1 (hX (b - 1) (by omega))
      have h3 := hmono (b - 1) b (by omega) hb
      have e : τ b = (X (b - 1) + X b) / 2 := by simp [τ, hpos.ne', hb.ne]
      rw [e]
      refine ⟨⟨by linarith, by linarith⟩, by linarith, fun b' hb' => ?_⟩
      linarith [hle b' (b - 1) (by omega) (by omega)]
  have hhigh : ∀ b < B, τ (b + 1) ∈ Icc (-δ) δ ∧ X b < τ (b + 1) ∧
      ∀ b', b < b' → b' < B → τ (b + 1) < X b' := by
    intro b hb
    have h1 := abs_lt.1 (hX b hb)
    rcases eq_or_ne (b + 1) B with rfl | hne
    · have e : τ (b + 1) = δ := by simp [τ]
      rw [e]
      exact ⟨hδM, h1.2, fun b' h2 h3 => by omega⟩
    · have h2 := abs_lt.1 (hX (b + 1) (by omega))
      have h3 := hmono b (b + 1) (by omega) (by omega)
      have e : τ (b + 1) = (X b + X (b + 1)) / 2 := by simp [τ, hne]
      rw [e]
      refine ⟨⟨by linarith, by linarith⟩, by linarith, fun b' hb' hb'' => ?_⟩
      linarith [hle (b + 1) b' (by omega) hb'']
  refine ⟨fun b => arcOver Z (planePoint (γ (τ b))), by simp [τ], ?_, fun b hb => ?_⟩
  · rcases Nat.eq_zero_or_pos B with rfl | hpos
    · simp only [τ, if_true]
      exact h.arcOver_eq hδm hδM fun u _ hu => by simp at hu
    · simp [τ, hpos.ne']
  · obtain ⟨l1, l2, l3⟩ := hlow b hb
    obtain ⟨u1, u2, u3⟩ := hhigh b hb
    have h1 := abs_lt.1 (hX b hb)
    have hev : ∀ {c : ℝ}, 0 < c → ∀ᶠ t in 𝓝[>] (0 : ℝ), t < c := fun hc =>
      (gt_mem_nhds hc).filter_mono nhdsWithin_le_nhds
    filter_upwards [self_mem_nhdsWithin, hev (sub_pos.2 l2), hev (sub_pos.2 u2)]
      with t (h0 : 0 < t) hl hu
    constructor
    · refine (h.arcOver_eq l1 ⟨by linarith [l1.1], by linarith⟩ fun v hv => ?_).symm
      rw [uIcc_of_le (by linarith)] at hv
      rintro ⟨b', hb', rfl⟩
      rcases lt_or_ge b' b with h2 | h2
      · linarith [l3 b' h2, hv.1]
      · linarith [hle b b' h2 hb', hv.2]
    · refine h.arcOver_eq ⟨by linarith, by linarith [u1.2]⟩ u1 fun v hv => ?_
      rw [uIcc_of_le (by linarith)] at hv
      rintro ⟨b', hb', rfl⟩
      rcases le_or_gt b' b with h2 | h2
      · linarith [hle b' b h2 hb, hv.1]
      · linarith [u3 b' h2 hb', hv.2]

/-- **The edges of a grid of crossings**: each curve `γ a` passes the curves `κ b` in the order of
their numbers, which cross it from the right to the left, and `κ b` passes the curves `γ a` in the
opposite order. -/
theorem exists_arcGrid {γ κ : ℕ → ℝ → EuclideanSpace ℝ (Fin 3)} {δ : ℝ} (hδ : 0 < δ) {A B : ℕ}
    {X Y : ℕ → ℕ → ℝ} {o : Bool}
    (hγ : ∀ a < A, IsTrack Z (γ a) δ {t | ∃ b < B, t = X a b})
    (hκ : ∀ b < B, IsTrack Z (κ b) δ {t | ∃ a < A, t = Y a b})
    (hX : ∀ a < A, ∀ b < B, |X a b| < δ ∧ |Y a b| < δ)
    (hXm : ∀ a < A, ∀ b b', b < b' → b' < B → X a b < X a b')
    (hYm : ∀ b < B, ∀ a a', a < a' → a' < A → Y a' b < Y a b)
    (hmeet : ∀ a < A, ∀ b < B, planePoint (γ a (X a b)) = planePoint (κ b (Y a b)) ∧
      γ a (X a b) ≠ κ b (Y a b) ∧ (κ b (Y a b) 2 < γ a (X a b) 2 ↔ o = true) ∧
      0 < Canon.Link.planeCross (planePoint (deriv (γ a) (X a b)))
        (planePoint (deriv (κ b) (Y a b)))) :
    ∃ (ξ η : ℕ → ℕ → CodeArc Z.diagram),
      (∀ a < A, ξ a 0 = arcOver Z (planePoint (γ a (-δ))) ∧
        ξ a B = arcOver Z (planePoint (γ a δ))) ∧
      (∀ b < B, η b A = arcOver Z (planePoint (κ b (-δ))) ∧
        η b 0 = arcOver Z (planePoint (κ b δ))) ∧
      ∀ a < A, ∀ b < B, ∃ c, Z.drawing.crossingPoint c = planePoint (γ a (X a b)) ∧
        (∃ s, HasSlots Z (fun t => γ a (X a b + t)) (fun t => κ b (Y a b + t)) c s) ∧
        ∀ s, HasSlots Z (fun t => γ a (X a b + t)) (fun t => κ b (Y a b + t)) c s →
          IsCornered Z.diagram c s o ![ξ a b, η b (a + 1), ξ a (b + 1), η b a] := by
  have hξ : ∀ a, ∃ ξ : ℕ → CodeArc Z.diagram, a < A → ξ 0 = arcOver Z (planePoint (γ a (-δ))) ∧
      ξ B = arcOver Z (planePoint (γ a δ)) ∧
      ∀ b < B, ∀ᶠ t in 𝓝[>] (0 : ℝ), arcOver Z (planePoint (γ a (X a b - t))) = ξ b ∧
        arcOver Z (planePoint (γ a (X a b + t))) = ξ (b + 1) := fun a => by
    by_cases ha : a < A
    · obtain ⟨ξ, h⟩ := (hγ a ha).exists_arcs hδ (fun b hb => (hX a ha b hb).1) (hXm a ha)
      exact ⟨ξ, fun _ => h⟩
    · exact ⟨fun _ => arcOver Z 0, fun h => absurd h ha⟩
  have hη : ∀ b, ∃ η : ℕ → CodeArc Z.diagram, b < B → η A = arcOver Z (planePoint (κ b (-δ))) ∧
      η 0 = arcOver Z (planePoint (κ b δ)) ∧
      ∀ a < A, ∀ᶠ t in 𝓝[>] (0 : ℝ), arcOver Z (planePoint (κ b (Y a b - t))) = η (a + 1) ∧
        arcOver Z (planePoint (κ b (Y a b + t))) = η a := fun b => by
    by_cases hb : b < B
    · have h : IsTrack Z (κ b) δ {t | ∃ a < A, t = Y (A - 1 - a) b} := by
        refine ⟨(hκ b hb).contDiff, (hκ b hb).mem, fun t ht hS => (hκ b hb).isSingle t ht ?_⟩
        rintro ⟨a, ha, rfl⟩
        exact hS ⟨A - 1 - a, by omega, by rw [Nat.sub_sub_self (by omega)]⟩
      obtain ⟨η, h1, h2, h3⟩ := h.exists_arcs hδ (fun a ha => (hX _ (by omega) b hb).2)
        fun a a' h h' => hYm b hb _ _ (by omega) (by omega)
      refine ⟨fun a => η (A - a), fun _ => ⟨by simpa using h1, by simpa using h2, fun a ha => ?_⟩⟩
      have h4 := h3 (A - 1 - a) (by omega)
      rw [Nat.sub_sub_self (by omega)] at h4
      simpa only [show A - (a + 1) = A - 1 - a by omega,
        show A - a = A - 1 - a + 1 by omega] using h4
    · exact ⟨fun _ => arcOver Z 0, fun h => absurd h hb⟩
  choose ξ hξ using hξ
  choose η hη using hη
  refine ⟨ξ, η, fun a ha => ⟨(hξ a ha).1, (hξ a ha).2.1⟩, fun b hb => ⟨(hη b hb).1, (hη b hb).2.1⟩,
    fun a ha b hb => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := hmeet a ha b hb
  obtain ⟨hx, hy⟩ := hX a ha b hb
  have hη' : 0 < min (δ - |X a b|) (δ - |Y a b|) := lt_min (sub_pos.2 hx) (sub_pos.2 hy)
  have hmem : ∀ u t : ℝ, min (δ - |X a b|) (δ - |Y a b|) ≤ δ - |u| →
      t ∈ Icc (-min (δ - |X a b|) (δ - |Y a b|)) (min (δ - |X a b|) (δ - |Y a b|)) →
      u + t ∈ Icc (-δ) δ := fun u t hu ht =>
    abs_le.1 ((abs_add_le u t).trans (by linarith [abs_le.2 ht]))
  obtain ⟨c, s, hc, hs⟩ := exists_slots (Z := Z) (α := fun t => γ a (X a b + t))
    (β := fun t => κ b (Y a b + t)) ((hγ a ha).contDiff.comp (contDiff_const.add contDiff_id))
    ((hκ b hb).contDiff.comp (contDiff_const.add contDiff_id)) hη'
    (fun t ht => (hγ a ha).mem _ (hmem _ t (min_le_left _ _) ht))
    (fun t ht => (hκ b hb).mem _ (hmem _ t (min_le_right _ _) ht)) (by simpa using h1)
    (by simpa using h2) (by simpa [deriv_comp_const_add] using h4)
  refine ⟨c, by simpa only [add_zero] using hc, ⟨s, hs⟩, fun s ⟨hs, hev⟩ => ?_⟩
  simp only [add_zero] at hs
  refine ⟨h3.symm.trans hs, ?_⟩
  obtain ⟨t, ⟨e1, e2, e3, e4⟩, ⟨x1, x2⟩, y1, y2⟩ :=
    (hev.and (((hξ a ha).2.2 b hb).and ((hη b hb).2.2 a ha))).exists
  simp only [← sub_eq_add_neg] at e1 e2
  intro j
  fin_cases j
  · exact x1.symm.trans ((arcOver_eq_codeArc e1).trans (by simp))
  · exact y1.symm.trans (arcOver_eq_codeArc e2)
  · exact x2.symm.trans (arcOver_eq_codeArc e3)
  · exact y2.symm.trans (arcOver_eq_codeArc e4)

end FoamCat

end
