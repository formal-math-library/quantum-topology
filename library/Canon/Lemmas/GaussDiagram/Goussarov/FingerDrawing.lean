import Canon.Lemmas.GaussDiagram.Goussarov.Drawing
import Canon.Lemmas.GaussDiagram.Goussarov.Finger
import Canon.Lemmas.GaussDiagram.Goussarov.FingerSlide

/-!
# The drawing after a finger move

In a drawing, let the end of an arrow stand just in front of the left end of a chord.  The slide
of the other strand of that arrow along the arc between them gives a drawing with the word
`GaussWord.finger`.

## Main definitions

* `GaussWord.Drawing.SlideData`: the crossings and the shape of a slide in a drawing.
* `GaussWord.Drawing.SlideData.drawing`: the drawing after the slide.
-/

open scoped ContDiff Topology
open Set Filter Diagram

namespace GaussWord.Drawing

/-- The data of a slide in a drawing: the end `x` of an arrow at the parameter `site.s` is next to
the left end `y` of a chord at `site.p`, with the other points `x'` at `site.q` and `y'` at
`site.r`. -/
structure SlideData (d : Drawing) (x y : Pt) (pre post : List Pt) where
  /-- The arc between the two crossings. -/
  site : FingerSite d.curve
  /-- The chart and the finger. -/
  shape : FingerShape site
  /-- The other end of the arrow. -/
  x' : Pt
  /-- The other end of the chord. -/
  y' : Pt
  /-- The points before the arc. -/
  preP : List (ℝ × Pt)
  /-- The points after the arc. -/
  postP : List (ℝ × Pt)
  /-- The arc in the list of points. -/
  eq_pts : d.pts = preP ++ (site.s, x) :: (site.p, y) :: postP
  /-- The word before the arc. -/
  map_preP : preP.map Prod.snd = pre
  /-- The word after the arc. -/
  map_postP : postP.map Prod.snd = post
  /-- The other end of the arrow is in the drawing. -/
  mem_q : (site.q, x') ∈ d.pts
  /-- The other end of the chord is in the drawing. -/
  mem_r : (site.r, y') ∈ d.pts
  /-- The ends of the arrow have one name. -/
  name_x' : x'.name = x.name
  /-- The ends of the chord have one name. -/
  name_y' : y'.name = y.name
  /-- The first end is the end of an arrow. -/
  kind_x : x.kind ≠ none
  /-- The second end is the end of a chord. -/
  kind_y : y.kind = none
  /-- The chord starts at the arc. -/
  lt_r : site.p < site.r
  /-- The area at the second crossing. -/
  σ_eq : site.σ = y.sign
  /-- The area at the first crossing. -/
  z_eq : site.z = if x.kind = some true then -x.sign else x.sign
  /-- The parameters are far apart for the margin. -/
  gap : ∀ w ∈ d.pts, ∀ w' ∈ d.pts, w.1 ≠ w'.1 → 4 * site.η ≤ |w.1 - w'.1|
  /-- Nothing else is near the arc. -/
  between : ∀ w ∈ d.pts,
    w.1 = site.s ∨ w.1 = site.p ∨ w.1 ≤ site.s - 4 * site.η ∨ site.p + 4 * site.η ≤ w.1

/-- A small number is below all distances of a finite list of parameters. -/
theorem exists_gap (d : Drawing) : ∃ η > (0 : ℝ),
    ∀ w ∈ d.pts, ∀ w' ∈ d.pts, w.1 ≠ w'.1 → 4 * η ≤ |w.1 - w'.1| := by
  classical
  have h : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ w ∈ d.pts.toFinset ×ˢ d.pts.toFinset,
      w.1.1 ≠ w.2.1 → 4 * η ≤ |w.1.1 - w.2.1| := by
    refine (eventually_all_finset _).2 fun w _ => ?_
    by_cases hw : w.1.1 = w.2.1
    · exact Eventually.of_forall fun η h => absurd hw h
    · refine nhdsWithin_le_nhds ?_
      have hc : Tendsto (fun η : ℝ => 4 * η) (𝓝 0) (𝓝 0) := by
        simpa using (tendsto_id (x := 𝓝 (0 : ℝ))).const_mul 4
      exact (hc.eventually (eventually_le_nhds (abs_pos.2 (sub_ne_zero.2 hw)))).mono
        fun η h _ => h
  obtain ⟨η, hη, hη0⟩ := (h.and self_mem_nhdsWithin).exists
  exact ⟨η, hη0, fun w hw w' hw' hne => hη (w, w') (by simp [hw, hw']) hne⟩

/-- A listed parameter has a partner of its name. -/
theorem exists_partner {d : Drawing} {w : ℝ × Pt} (hw : w ∈ d.pts) :
    ∃ w' ∈ d.pts, w'.2.name = w.2.name ∧ w'.1 ≠ w.1 := by
  obtain ⟨u, v, huv, -⟩ := d.isValid w.2 (List.mem_map.2 ⟨w, hw, rfl⟩)
  rw [List.filter_map] at huv
  have hlen := congrArg List.length huv
  simp [Function.comp_def] at hlen
  have hnd : (d.pts.filter fun z => z.2.name = w.2.name).Nodup :=
    (List.Nodup.of_map _ d.sorted.nodup).filter _
  obtain ⟨a, b, hab⟩ := List.length_eq_two.1 hlen
  rw [hab] at hnd
  simp at hnd
  have ha : a ∈ d.pts ∧ a.2.name = w.2.name := by
    simpa using (show a ∈ d.pts.filter fun z => z.2.name = w.2.name from
      hab ▸ List.mem_cons_self)
  have hb : b ∈ d.pts ∧ b.2.name = w.2.name := by
    simpa using (show b ∈ d.pts.filter fun z => z.2.name = w.2.name from
      hab ▸ List.mem_cons_of_mem _ List.mem_cons_self)
  by_cases h : a.1 = w.1
  · refine ⟨b, hb.1, hb.2, fun h' => hnd ?_⟩
    exact eq_of_fst_eq ha.1 hb.1 (h.trans h'.symm)
  · exact ⟨a, ha.1, ha.2, h⟩

/-- Two points of one arrow or chord are of opposite sorts. -/
theorem kind_partner {d : Drawing} {w w' : ℝ × Pt} (hw : w ∈ d.pts) (hw' : w' ∈ d.pts)
    (hn : w'.2.name = w.2.name) (hne : w.1 ≠ w'.1) : w'.2.kind = w.2.kind.map (!·) := by
  obtain ⟨u, v, huv, -, hk⟩ := d.isValid w.2 (List.mem_map.2 ⟨w, hw, rfl⟩)
  have hsub : [w, w'].Subperm (d.pts.filter fun z => z.2.name = w.2.name) := by
    refine List.Nodup.subperm (by simp; exact fun e => hne (e ▸ rfl)) fun z hz => ?_
    rcases List.mem_pair.1 hz with rfl | rfl <;> simp [hw, hw', hn]
  have hperm : [w.2, w'.2].Perm [u, v] := by
    rw [List.filter_map] at huv
    rw [← huv]
    refine (hsub.perm_of_length_le ?_).map Prod.snd
    have := congrArg List.length huv
    simp [Function.comp_def] at this
    simp [this]
  rcases eq_of_perm_pair hperm with h | h <;> simp only [List.cons.injEq] at h
  · rw [h.1, h.2.1, hk, Option.map_map]
    cases v.kind <;> simp
  · rw [h.1, h.2.1, hk]

/-- The data of a slide exist in front of the left end of every chord. -/
theorem exists_slideData (d : Drawing) {pre post : List Pt} {x y : Pt}
    (e : d.word = pre ++ x :: y :: post) (hx : x.kind ≠ none) (hy : y.kind = none)
    (hn : y.name ∉ names pre) : Nonempty (SlideData d x y pre post) := by
  obtain ⟨preP, rest, hpts, hpre, hrest⟩ := List.map_eq_append_iff.1 e
  obtain ⟨⟨s, x₀⟩, rest', rfl, hs, hrest'⟩ := List.map_eq_cons_iff.1 hrest
  obtain ⟨⟨p, y₀⟩, postP, rfl, hp, hpost⟩ := List.map_eq_cons_iff.1 hrest'
  simp only at hs hp
  subst hs hp
  have hms : (s, x₀) ∈ d.pts := by simp [hpts]
  have hmp : (p, y₀) ∈ d.pts := by simp [hpts]
  have hso := d.sorted
  rw [hpts, List.map_append, List.map_cons, List.map_cons, List.pairwise_append,
    List.pairwise_cons, List.pairwise_cons] at hso
  obtain ⟨-, ⟨hs1, hp1, -⟩, hpre'⟩ := hso
  have hlt : s < p := hs1 p List.mem_cons_self
  obtain ⟨η, hη, hgap⟩ := d.exists_gap
  have hbetween : ∀ w ∈ d.pts,
      w.1 = s ∨ w.1 = p ∨ w.1 ≤ s - 4 * η ∨ p + 4 * η ≤ w.1 := by
    intro w hw
    have h1 := hgap w hw _ hms
    have h2 := hgap w hw _ hmp
    rw [hpts] at hw
    simp only [List.mem_append, List.mem_cons] at hw
    rcases hw with hw | rfl | rfl | hw
    · have hlt' : w.1 < s := hpre' _ (List.mem_map_of_mem hw) s List.mem_cons_self
      have := h1 hlt'.ne
      rw [abs_of_neg (sub_neg.2 hlt')] at this
      exact .inr (.inr (.inl (by linarith)))
    · exact .inl rfl
    · exact .inr (.inl rfl)
    · have hlt' : p < w.1 := hp1 _ (List.mem_map_of_mem hw)
      have := h2 hlt'.ne'
      rw [abs_of_pos (sub_pos.2 hlt')] at this
      exact .inr (.inr (.inr (by linarith)))
  obtain ⟨⟨q, x'⟩, hmq, hnq, hqs⟩ := exists_partner hms
  obtain ⟨⟨r, y'⟩, hmr, hnr, hrp⟩ := exists_partner hmp
  simp only at hnq hqs hnr hrp
  have hkq := d.kind_partner hms hmq hnq (Ne.symm hqs)
  have hkr := d.kind_partner hmp hmr hnr (Ne.symm hrp)
  simp only at hkq hkr
  rw [hy] at hkr
  simp only [Option.map_none] at hkr
  have hqp : q ≠ p := fun h => by
    have := congrArg Prod.snd (eq_of_fst_eq hmq hmp h)
    simp only at this
    rw [this, hy] at hkq
    simp [hx] at hkq
  have hrs : r ≠ s := fun h => by
    have := congrArg Prod.snd (eq_of_fst_eq hmr hms h)
    simp only at this
    exact hx (this ▸ hkr)
  have hqr : q ≠ r := fun h => by
    have := congrArg Prod.snd (eq_of_fst_eq hmq hmr h)
    simp only at this
    rw [this, hkr] at hkq
    simp [eq_comm, hx] at hkq
  have hout : ∀ w ∈ d.pts, w.1 ≠ s → w.1 ≠ p →
      ∀ u ∈ Icc (s - η) (p + η), η ≤ |w.1 - u| := by
    intro w hw h1 h2 u hu
    rcases hbetween w hw with h | h | h | h
    · exact absurd h h1
    · exact absurd h h2
    · rw [abs_of_neg (by linarith [hu.1])]
      linarith [hu.1]
    · rw [abs_of_pos (by linarith [hu.2])]
      linarith [hu.2]
  have hqfar := hout _ hmq hqs hqp
  have hrfar := hout _ hmr hrs hrp
  simp only at hqfar hrfar
  have hpr : p < r := by
    rcases hbetween _ hmr with h | h | h | h
    · exact absurd h hrs
    · exact absurd h hrp
    · refine absurd ?_ hn
      have hr' := hmr
      rw [hpts] at hr'
      simp only [List.mem_append, List.mem_cons] at hr'
      rcases hr' with hr' | hr' | hr' | hr'
      · exact hpre ▸ hnr ▸ name_mem_names (List.mem_map_of_mem hr')
      · exact absurd (congrArg Prod.fst hr') hrs
      · exact absurd (congrArg Prod.fst hr') hrp
      · linarith [hp1 r (List.mem_map_of_mem hr')]
    · simp only at h
      linarith
  have hcurve : ∀ w ∈ d.pts, ∀ w' ∈ d.pts, w.2.name = w'.2.name →
      d.curve w.1 = d.curve w'.1 := fun w hw w' hw' h => by
    by_cases he : w.1 = w'.1
    · rw [he]
    · exact (d.meet _ _ he).2 ⟨w, hw, w', hw', rfl, rfl, h⟩
  have hdet : ∀ u v : EuclideanSpace ℝ (Fin 2), planeDet u v = -planeDet v u := fun u v => by
    simp [planeDet]; ring
  have hdet_s : 0 < (((if x₀.kind = some true then -x₀.sign else x₀.sign : ℤˣ) : ℤ) : ℝ) *
      planeDet (deriv d.curve s) (deriv d.curve q) := by
    rcases lt_or_gt_of_ne hqs with h | h
    · have h' := d.sign_det _ hmq _ hms hnq h
      have hsg := d.isValid.sign_eq (List.mem_map_of_mem hmq) (List.mem_map_of_mem hms) hnq
      simp only at h' hsg
      rw [hdet] at h'
      simp only [firstSign, hkq, hsg] at h'
      rcases hk : x₀.kind with _ | (_ | _)
      · exact absurd hk hx
      all_goals simp [hk] at h' ⊢; linarith
    · exact d.sign_det _ hms _ hmq hnq.symm h
  let F : FingerSite d.curve :=
    { s := s, p := p, q := q, r := r, η := η
      z := if x₀.kind = some true then -x₀.sign else x₀.sign
      σ := y₀.sign
      contDiff := d.contDiff
      deriv_ne_zero := d.deriv_ne_zero
      eq_line := d.eq_line
      lt := hlt
      pos := hη
      eq_s := hcurve _ hms _ hmq hnq.symm
      eq_p := hcurve _ hmp _ hmr hnr.symm
      det_s := hdet_s
      det_p := by simpa [firstSign, hy] using d.sign_det _ hmp _ hmr hnr.symm hpr
      q_notMem := fun h => by simpa [hη.not_ge] using hqfar q h
      r_notMem := fun h => by simpa [hη.not_ge] using hrfar r h
      meet := fun u hu t ht => by
        by_cases he : t = u
        · exact .inl he
        obtain ⟨w, hw, w', hw', rfl, rfl, hww⟩ := (d.meet t u he).1 ht
        have hu' : w'.1 = s ∨ w'.1 = p := by
          rcases hbetween w' hw' with h | h | h | h
          · exact .inl h
          · exact .inr h
          · linarith [hu.1]
          · linarith [hu.2]
        rcases hu' with h | h
        · obtain rfl := eq_of_fst_eq hw' hms h
          rcases eq_of_name hms hmq hw (Ne.symm hqs) hnq.symm hww.symm with rfl | rfl
          · exact absurd rfl he
          · exact .inr (.inl ⟨rfl, rfl⟩)
        · obtain rfl := eq_of_fst_eq hw' hmp h
          rcases eq_of_name hmp hmr hw (Ne.symm hrp) hnr.symm hww.symm with rfl | rfl
          · exact absurd rfl he
          · exact .inr (.inr ⟨rfl, rfl⟩) }
  obtain ⟨S⟩ := F.exists_shape hqfar (by
    have := hgap _ hmq _ hmr hqr
    simp only [F] at this ⊢
    linarith)
  exact ⟨⟨F, S, x', y', preP, postP, hpts, hpre, hpost, hmq, hmr, hnq, hnr, hx, hy, hpr, rfl,
    rfl, hgap, hbetween⟩⟩

namespace SlideData

variable {d : Drawing} {x y : Pt} {pre post : List Pt} (D : SlideData d x y pre post) (b₁ b₂ : ℕ)

/-- The arrow end is in the drawing. -/
theorem mem_s : (D.site.s, x) ∈ d.pts := by simp [D.eq_pts]

/-- The chord end is in the drawing. -/
theorem mem_p : (D.site.p, y) ∈ d.pts := by simp [D.eq_pts]

/-- The other end of the arrow is away from the first. -/
theorem q_ne_s : D.site.q ≠ D.site.s := fun h => D.site.q_notMem
  ⟨by linarith [D.site.pos], by linarith [D.site.lt, D.site.pos]⟩

/-- The other end of the chord is away from the first. -/
theorem r_ne_p : D.site.r ≠ D.site.p := D.lt_r.ne'

/-- The two ends of the arrow. -/
theorem eq_of_name_x {w : ℝ × Pt} (hw : w ∈ d.pts) (h : w.2.name = x.name) :
    w = (D.site.s, x) ∨ w = (D.site.q, D.x') :=
  eq_of_name D.mem_s D.mem_q hw D.q_ne_s.symm D.name_x'.symm h.symm

/-- The two ends of the chord. -/
theorem eq_of_name_y {w : ℝ × Pt} (hw : w ∈ d.pts) (h : w.2.name = y.name) :
    w = (D.site.p, y) ∨ w = (D.site.r, D.y') :=
  eq_of_name D.mem_p D.mem_r hw D.r_ne_p.symm D.name_y'.symm h.symm

/-- The two ends of the arrow are of opposite sorts. -/
theorem kind_x' : D.x'.kind = x.kind.map (!·) :=
  d.kind_partner D.mem_s D.mem_q D.name_x' D.q_ne_s.symm

/-- The name of one of the new arrows. -/
def newName (w : ℤˣ) : ℕ := if w = 1 then b₁ else b₂

/-- A new point on the sliding strand. -/
noncomputable def newQ (w : ℤˣ) : ℝ × Pt :=
  (D.shape.cross w, ⟨newName b₁ b₂ w, x.kind.map (!·), w * fingerSign x y⟩)

/-- A new point on the second strand. -/
noncomputable def newR (w : ℤˣ) : ℝ × Pt :=
  (D.shape.crossPartner w, ⟨newName b₁ b₂ w, x.kind, w * fingerSign x y⟩)

/-- The arrow end after the slide. -/
noncomputable def tipPt : ℝ × Pt := (D.shape.tipParam 1, x)

/-- The points that replace a point in the slide. -/
noncomputable def block (w : ℝ × Pt) : List (ℝ × Pt) :=
  if w.1 = D.site.s then []
  else if w.1 = D.site.p then [w, D.tipPt]
  else if w.1 = D.site.q then [D.newQ b₁ b₂ 1, w, D.newQ b₁ b₂ (-1)]
  else if w.1 = D.site.r then
    [D.newR b₁ b₂ (D.site.σ * D.site.z), w, D.newR b₁ b₂ (-(D.site.σ * D.site.z))]
  else [w]

/-- The points after the slide. -/
noncomputable def pts : List (ℝ × Pt) := d.pts.flatMap (D.block b₁ b₂)

/-- The points in a block. -/
theorem mem_block {w z : ℝ × Pt} (hw : w ∈ d.pts) :
    z ∈ D.block b₁ b₂ w ↔ (z = w ∧ w.1 ≠ D.site.s) ∨ (w = (D.site.p, y) ∧ z = D.tipPt) ∨
      (w = (D.site.q, D.x') ∧ ∃ i, z = D.newQ b₁ b₂ i) ∨
      (w = (D.site.r, D.y') ∧ ∃ i, z = D.newR b₁ b₂ i) := by
  have hqp : D.site.q ≠ D.site.p := fun h => D.site.q_notMem
    ⟨by linarith [D.site.lt, D.site.pos], by linarith [D.site.pos]⟩
  have hrs : D.site.r ≠ D.site.s := fun h => D.site.r_notMem
    ⟨by linarith [D.site.pos], by linarith [D.site.lt, D.site.pos]⟩
  have hqr : D.site.q ≠ D.site.r := fun h => by
    have := D.shape.q_far_r
    rw [h, sub_self, abs_zero] at this
    linarith [D.site.pos]
  have ex : ∀ (f : ℤˣ → ℝ × Pt) (u : ℤˣ), (∃ i, z = f i) ↔ z = f u ∨ z = f (-u) := by
    intro f u
    refine ⟨fun ⟨i, hi⟩ => ?_, fun h => h.elim (fun h => ⟨_, h⟩) fun h => ⟨_, h⟩⟩
    by_cases hu : i = u
    · exact .inl (hu ▸ hi)
    · exact .inr (Int.units_ne_iff_eq_neg.1 hu ▸ hi)
  have eb : ∀ {u : ℝ} {P : Pt}, (u, P) ∈ d.pts → (w = (u, P) ↔ w.1 = u) := fun {u P} h =>
    ⟨fun e => by rw [e], fun e => eq_of_fst_eq hw h e⟩
  rw [eb D.mem_p, eb D.mem_q, eb D.mem_r]
  unfold block
  split_ifs with h1 h2 h3 h4
  · simp [h1, D.site.lt.ne, D.q_ne_s.symm, hrs.symm]
  · simp [h2, D.site.lt.ne', hqp.symm, D.r_ne_p.symm]
  · simp only [List.mem_cons, List.not_mem_nil, or_false, h3, D.q_ne_s, hqp, hqr, ne_eq,
      not_false_eq_true, and_true, true_and, false_and, ex _ 1, false_or, or_false]
    tauto
  · simp only [List.mem_cons, List.not_mem_nil, or_false, h4, hrs, D.r_ne_p, hqr.symm, ne_eq,
      not_false_eq_true, and_true, true_and, false_and, ex _ (D.site.σ * D.site.z), false_or,
      or_false]
    tauto
  · simp [h1, h2, h3, h4]

/-- The points after the slide: the moved end, the four new ends and the old points that stay. -/
theorem mem_pts {z : ℝ × Pt} : z ∈ D.pts b₁ b₂ ↔ z = D.tipPt ∨ (∃ i, z = D.newQ b₁ b₂ i) ∨
    (∃ i, z = D.newR b₁ b₂ i) ∨ (z ∈ d.pts ∧ z.1 ≠ D.site.s) := by
  rw [pts, List.mem_flatMap]
  constructor
  · rintro ⟨w, hw, hz⟩
    rcases (D.mem_block b₁ b₂ hw).1 hz with ⟨rfl, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩
    exacts [.inr (.inr (.inr ⟨hw, h⟩)), .inl h, .inr (.inl h), .inr (.inr (.inl h))]
  · rintro (h | h | h | ⟨hz, h⟩)
    · exact ⟨_, D.mem_p, (D.mem_block b₁ b₂ D.mem_p).2 (.inr (.inl ⟨rfl, h⟩))⟩
    · exact ⟨_, D.mem_q, (D.mem_block b₁ b₂ D.mem_q).2 (.inr (.inr (.inl ⟨rfl, h⟩)))⟩
    · exact ⟨_, D.mem_r, (D.mem_block b₁ b₂ D.mem_r).2 (.inr (.inr (.inr ⟨rfl, h⟩)))⟩
    · exact ⟨z, hz, (D.mem_block b₁ b₂ hz).2 (.inl ⟨rfl, h⟩)⟩

/-- The points of a block are near the point. -/
theorem abs_le_of_mem_block {w z : ℝ × Pt} (hw : w ∈ d.pts) (hz : z ∈ D.block b₁ b₂ w) :
    |z.1 - w.1| ≤ D.site.η := by
  have hS := D.shape
  have hca : D.shape.c * D.shape.a ≤ D.site.η :=
    (mul_le_of_le_one_left D.shape.pos.le D.shape.c_lt.le).trans D.shape.lt_η.le
  rcases (D.mem_block b₁ b₂ hw).1 hz with ⟨rfl, -⟩ | ⟨rfl, rfl⟩ | ⟨rfl, i, rfl⟩ | ⟨rfl, i, rfl⟩
  · simpa using D.site.pos.le
  · obtain ⟨-, h⟩ := D.shape.tipParam_mem (u := 1) ⟨zero_le_one, le_rfl⟩
    have := D.shape.lt_tipParam_one
    simp only [tipPt]
    rw [abs_of_pos (by linarith)]
    linarith
  · exact (D.shape.abs_cross i).trans_le hca
  · simp only [newR, FingerShape.crossPartner, sub_sub_cancel_left, abs_neg, abs_mul,
      abs_units_real, one_mul]
    rwa [← abs_mul, abs_of_pos (mul_pos D.shape.c_pos D.shape.pos)]

/-- The points after the slide increase. -/
theorem sorted_pts : ((D.pts b₁ b₂).map Prod.fst).Pairwise (· < ·) := by
  rw [pts, List.pairwise_map, List.pairwise_flatMap]
  have hca : 0 < D.shape.c * D.shape.a := mul_pos D.shape.c_pos D.shape.pos
  refine ⟨fun w hw => ?_, ?_⟩
  · have h1 := D.shape.lt_tipParam_one
    unfold block
    split_ifs with h h' h'' h'''
    · simp
    · simp [tipPt, h', h1]
    · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, List.Pairwise.nil, and_true, newQ, FingerShape.cross, h'', Units.val_one,
        Int.cast_one, one_mul, Units.val_neg, Int.cast_neg]
      exact ⟨⟨by linarith, by linarith⟩, by linarith, by simp⟩
    · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, List.Pairwise.nil, and_true, newR, FingerShape.crossPartner, h''',
        mul_neg, Units.val_neg, Int.cast_neg, Int.units_mul_self, Units.val_one, Int.cast_one,
        one_mul]
      exact ⟨⟨by linarith, by linarith⟩, by linarith, by simp⟩
    · simp
  · refine (List.pairwise_map.1 d.sorted).imp_of_mem fun {w w'} hw hw' hlt z hz z' hz' => ?_
    have h := D.gap w hw w' hw' hlt.ne
    rw [abs_of_neg (sub_neg.2 hlt)] at h
    linarith [(abs_le.1 (D.abs_le_of_mem_block b₁ b₂ hw hz)).2,
      (abs_le.1 (D.abs_le_of_mem_block b₁ b₂ hw' hz')).1, D.site.pos]

/-- The first new crossing is met first on the second strand exactly if the two areas agree. -/
theorem fingerSign_eq_neg_iff : fingerSign x y = -x.sign ↔ D.site.σ * D.site.z = 1 := by
  rw [D.σ_eq, D.z_eq, fingerSign]
  have hk := D.kind_x
  rcases hx : x.kind with _ | (_ | _) <;> simp_all <;>
    rcases Int.units_eq_one_or x.sign with h | h <;>
    rcases Int.units_eq_one_or y.sign with h' | h' <;> simp [h, h']

/-- The word of the points after the slide. -/
theorem map_snd_pts : (D.pts b₁ b₂).map Prod.snd = finger b₁ b₂ (pre, x, y, post) := by
  have hblock : ∀ w ∈ d.pts, w.1 ≠ D.site.s → w.1 ≠ D.site.p →
      (D.block b₁ b₂ w).map Prod.snd = expand b₁ b₂ x y w.2 := by
    intro w hw h1 h2
    have e1 : w.2.name = x.name ↔ w.1 = D.site.q := by
      refine ⟨fun h => ?_, fun h => ?_⟩
      · rcases D.eq_of_name_x hw h with rfl | rfl
        · exact absurd rfl h1
        · rfl
      · rw [eq_of_fst_eq hw D.mem_q h]
        exact D.name_x'
    have e2 : w.2.name = y.name ↔ w.1 = D.site.r := by
      refine ⟨fun h => ?_, fun h => ?_⟩
      · rcases D.eq_of_name_y hw h with rfl | rfl
        · exact absurd rfl h2
        · rfl
      · rw [eq_of_fst_eq hw D.mem_r h]
        exact D.name_y'
    simp only [block, expand, h1, h2, if_false, e1, e2]
    split_ifs with hq hr hs
    · simp [newQ, newName]
    · rw [(D.fingerSign_eq_neg_iff).1 hs]
      simp [newR, newName]
    · rw [Int.units_ne_iff_eq_neg.1 (mt D.fingerSign_eq_neg_iff.2 hs)]
      simp [newR, newName]
    · rfl
  have hso := List.pairwise_map.1 d.sorted
  rw [D.eq_pts, List.pairwise_append, List.pairwise_cons, List.pairwise_cons] at hso
  obtain ⟨-, ⟨hs1, hp1, -⟩, hpre⟩ := hso
  have hl : ∀ l : List (ℝ × Pt),
      (∀ w ∈ l, w ∈ d.pts ∧ w.1 ≠ D.site.s ∧ w.1 ≠ D.site.p) →
      (l.flatMap (D.block b₁ b₂)).map Prod.snd = (l.map Prod.snd).flatMap (expand b₁ b₂ x y) := by
    intro l h
    induction l with
    | nil => rfl
    | cons w l ih =>
      simp only [List.flatMap_cons, List.map_append, List.map_cons]
      rw [hblock w (h w List.mem_cons_self).1 (h w List.mem_cons_self).2.1
        (h w List.mem_cons_self).2.2, ih fun z hz => h z (List.mem_cons_of_mem _ hz)]
  have h1 := hl D.preP fun w hw => ⟨by simp [D.eq_pts, hw],
    (hpre w hw (D.site.s, x) List.mem_cons_self).ne,
    (hpre w hw (D.site.p, y) (by simp)).ne⟩
  have h2 := hl D.postP fun w hw => ⟨by simp [D.eq_pts, hw],
    (hs1 w (List.mem_cons_of_mem _ hw)).ne', (hp1 w hw).ne'⟩
  have bs : D.block b₁ b₂ (D.site.s, x) = [] := by simp [block]
  have bp : D.block b₁ b₂ (D.site.p, y) = [(D.site.p, y), D.tipPt] := by
    simp [block, D.site.lt.ne']
  rw [pts, D.eq_pts, List.flatMap_append, List.flatMap_cons, List.flatMap_cons, bs, bp,
    List.nil_append, List.map_append, List.map_append, h1, h2, D.map_preP, D.map_postP]
  simp [finger, tipPt]

/-- An old point of another name is outside the moving stretch. -/
theorem lt_abs_of_name_ne {z : ℝ × Pt} (hz : z ∈ d.pts) (h : z.2.name ≠ x.name) :
    D.shape.a < |z.1 - D.site.q| := by
  have hne : z.1 ≠ D.site.q := fun e => h (by rw [eq_of_fst_eq hz D.mem_q e]; exact D.name_x')
  linarith [D.gap z hz _ D.mem_q hne, D.shape.lt_η, D.site.pos]

variable {b₁ b₂ : ℕ}

/-- The names of the new arrows determine the crossing. -/
theorem newName_injective (hb : b₁ ≠ b₂) : Function.Injective (newName b₁ b₂) := fun i j h => by
  rcases Int.units_eq_one_or i with rfl | rfl <;> rcases Int.units_eq_one_or j with rfl | rfl <;>
    simp_all [newName, eq_comm]

/-- The two points of one name after the slide. -/
theorem pair_cases (h₁ : b₁ ∉ names d.word) (h₂ : b₂ ∉ names d.word) (hb : b₁ ≠ b₂) {z z' : ℝ × Pt}
    (hz : z ∈ D.pts b₁ b₂) (hz' : z' ∈ D.pts b₁ b₂) (hn : z.2.name = z'.2.name)
    (hne : z.1 ≠ z'.1) :
    (z ∈ d.pts ∧ z' ∈ d.pts ∧ z.2.name ≠ x.name) ∨
      (z = (D.site.q, D.x') ∧ z' = D.tipPt) ∨ (z = D.tipPt ∧ z' = (D.site.q, D.x')) ∨
      (∃ i, z = D.newQ b₁ b₂ i ∧ z' = D.newR b₁ b₂ i) ∨
      (∃ i, z = D.newR b₁ b₂ i ∧ z' = D.newQ b₁ b₂ i) := by
  have hnew : ∀ (i : ℤˣ) {w : ℝ × Pt}, w ∈ d.pts → newName b₁ b₂ i ≠ w.2.name := by
    intro i w hw e
    have := name_mem_names (List.mem_map_of_mem (f := Prod.snd) hw)
    rw [← e] at this
    rcases Int.units_eq_one_or i with rfl | rfl <;> simp [newName] at this
    · exact h₁ this
    · exact h₂ this
  have hs := D.mem_s
  have inj := newName_injective hb
  have hQ : ∀ i, (D.newQ b₁ b₂ i).2.name = newName b₁ b₂ i := fun i => rfl
  have hR : ∀ i, (D.newR b₁ b₂ i).2.name = newName b₁ b₂ i := fun i => rfl
  have hT : D.tipPt.2.name = x.name := rfl
  have hX : ∀ {w : ℝ × Pt}, w ∈ d.pts → w.1 ≠ D.site.s → w.2.name = x.name →
      w = (D.site.q, D.x') := fun {w} hw h1 h =>
    (D.eq_of_name_x hw h).resolve_left fun e => h1 (by rw [e])
  rcases (D.mem_pts b₁ b₂).1 hz with rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨hw, hws⟩ <;>
    rcases (D.mem_pts b₁ b₂).1 hz' with rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨hw', hws'⟩
  · exact absurd rfl hne
  · exact absurd (hQ j ▸ hn.symm) (hnew j hs)
  · exact absurd (hR j ▸ hn.symm) (hnew j hs)
  · exact .inr (.inr (.inl ⟨rfl, hX hw' hws' hn.symm⟩))
  · exact absurd (hQ i ▸ hn) (hnew i hs)
  · exact absurd (by rw [inj hn]) hne
  · exact .inr (.inr (.inr (.inl ⟨i, rfl, by rw [inj hn]⟩)))
  · exact absurd hn (hnew i hw')
  · exact absurd (hR i ▸ hn) (hnew i hs)
  · exact .inr (.inr (.inr (.inr ⟨i, rfl, by rw [inj hn]⟩)))
  · exact absurd (by rw [inj hn]) hne
  · exact absurd hn (hnew i hw')
  · exact .inr (.inl ⟨hX hw hws hn, rfl⟩)
  · exact absurd hn.symm (hnew j hw)
  · exact absurd hn.symm (hnew j hw)
  · by_cases h : z.2.name = x.name
    · exact absurd (by rw [hX hw hws h, hX hw' hws' (hn ▸ h)]) hne
    · exact .inl ⟨hw, hw', h⟩

/-- The double points after the slide. -/
theorem meet_pts (h₁ : b₁ ∉ names d.word) (h₂ : b₂ ∉ names d.word) (hb : b₁ ≠ b₂) (s t : ℝ)
    (hst : s ≠ t) : D.shape.curve 1 s = D.shape.curve 1 t ↔ ∃ z ∈ D.pts b₁ b₂,
      ∃ z' ∈ D.pts b₁ b₂, z.1 = s ∧ z'.1 = t ∧ z.2.name = z'.2.name := by
  have hu : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hqs := D.q_ne_s
  have moving : ∀ {s t}, s ≠ t → |s - D.site.q| < D.shape.a →
      D.shape.curve 1 s = D.shape.curve 1 t → ∃ z ∈ D.pts b₁ b₂,
        ∃ z' ∈ D.pts b₁ b₂, z.1 = s ∧ z'.1 = t ∧ z.2.name = z'.2.name := by
    intro s t hne hs h
    obtain ⟨-, ⟨e, e'⟩ | ⟨e, e'⟩⟩ := (D.shape.curve_meet hu hs hne).1 h
    · exact ⟨(D.site.q, D.x'), (D.mem_pts _ _).2 (.inr (.inr (.inr ⟨D.mem_q, hqs⟩))), D.tipPt,
        (D.mem_pts _ _).2 (.inl rfl), e.symm, e'.symm, D.name_x'⟩
    · obtain ⟨i, rfl⟩ : ∃ i, s = D.shape.cross i := by
        rcases (D.shape.tip_mul_profile_eq_one_iff s).1 e with h | h <;> exact ⟨_, h⟩
      exact ⟨D.newQ b₁ b₂ i, (D.mem_pts _ _).2 (.inr (.inl ⟨i, rfl⟩)), D.newR b₁ b₂ i,
        (D.mem_pts _ _).2 (.inr (.inr (.inl ⟨i, rfl⟩))), rfl,
        (D.shape.crossPartner_eq i).trans e'.symm, rfl⟩
  constructor
  · intro h
    rcases lt_or_ge |s - D.site.q| D.shape.a with hs | hs
    · exact moving hst hs h
    rcases lt_or_ge |t - D.site.q| D.shape.a with ht | ht
    · obtain ⟨z, hz, z', hz', e, e', hn⟩ := moving hst.symm ht h.symm
      exact ⟨z', hz', z, hz, e', e, hn.symm⟩
    rw [D.shape.curve_of_le hs, D.shape.curve_of_le ht] at h
    obtain ⟨w, hw, w', hw', rfl, rfl, hn⟩ := (d.meet s t hst).1 h
    have hkeep : ∀ {w w' : ℝ × Pt}, w ∈ d.pts → w' ∈ d.pts → w.2.name = w'.2.name →
        D.shape.a ≤ |w'.1 - D.site.q| → w.1 ≠ w'.1 → w.1 ≠ D.site.s := by
      intro w w' hw hw' hn ha hne e
      rw [eq_of_fst_eq hw D.mem_s e] at hn hne
      rcases D.eq_of_name_x hw' hn.symm with rfl | rfl
      · exact hne rfl
      · simp [D.shape.pos.not_ge] at ha
    exact ⟨w, (D.mem_pts _ _).2 (.inr (.inr (.inr ⟨hw, hkeep hw hw' hn ht hst⟩))), w',
      (D.mem_pts _ _).2 (.inr (.inr (.inr ⟨hw', hkeep hw' hw hn.symm hs hst.symm⟩))),
      rfl, rfl, hn⟩
  · rintro ⟨z, hz, z', hz', rfl, rfl, hn⟩
    have key : ∀ i, D.shape.curve 1 (D.newQ b₁ b₂ i).1 = D.shape.curve 1 (D.newR b₁ b₂ i).1 := by
      intro i
      have hfar : D.shape.a < |(D.newR b₁ b₂ i).1 - D.site.q| := by
        simp only [newR, D.shape.crossPartner_eq]
        exact D.shape.lt_abs_near_r
          (by rw [D.shape.abs_offset]; exact (D.shape.abs_cross_lt i).le)
      have hne : (D.newQ b₁ b₂ i).1 ≠ (D.newR b₁ b₂ i).1 := fun e => by
        rw [← e] at hfar
        exact absurd (D.shape.abs_cross_lt i) hfar.not_gt
      refine (D.shape.curve_meet hu (D.shape.abs_cross_lt i) hne).2
        ⟨hfar.le, .inr ⟨?_, D.shape.crossPartner_eq i⟩⟩
      refine (D.shape.tip_mul_profile_eq_one_iff _).2 ?_
      rcases Int.units_eq_one_or i with rfl | rfl <;> simp
    have key' : D.shape.curve 1 D.site.q = D.shape.curve 1 D.tipPt.1 := by
      obtain ⟨h1, h2⟩ := D.shape.tipParam_mem hu
      have hmem : D.shape.tipParam 1 ∈ Icc (D.site.s - D.site.η) (D.site.p + D.site.η) :=
        ⟨by linarith [D.site.pos], h2⟩
      have hne : D.site.q ≠ D.shape.tipParam 1 := fun e => D.site.q_notMem (e ▸ hmem)
      exact (D.shape.curve_meet hu (by simpa using D.shape.pos) hne).2
        ⟨D.shape.le_abs_of_mem hmem, .inl ⟨rfl, rfl⟩⟩
    rcases D.pair_cases h₁ h₂ hb hz hz' hn hst with ⟨hw, hw', h⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨i, rfl, rfl⟩ | ⟨i, rfl, rfl⟩
    · rw [D.shape.curve_of_le (D.lt_abs_of_name_ne hw h).le,
        D.shape.curve_of_le (D.lt_abs_of_name_ne hw' (hn ▸ h)).le]
      exact (d.meet _ _ hst).2 ⟨z, hw, z', hw', rfl, rfl, hn⟩
    exacts [key', key'.symm, key i, (key i).symm]

/-- The signs after the slide are the local writhes. -/
theorem sign_det_pts (h₁ : b₁ ∉ names d.word) (h₂ : b₂ ∉ names d.word) (hb : b₁ ≠ b₂)
    {z z' : ℝ × Pt} (hz : z ∈ D.pts b₁ b₂) (hz' : z' ∈ D.pts b₁ b₂)
    (hn : z.2.name = z'.2.name) (hlt : z.1 < z'.1) :
    0 < ((firstSign z.2 : ℤ) : ℝ) *
      planeDet (deriv (D.shape.curve 1) z.1) (deriv (D.shape.curve 1) z'.1) := by
  have hdet : ∀ u v : EuclideanSpace ℝ (Fin 2), planeDet u v = -planeDet v u := fun u v => by
    simp [planeDet]; ring
  have htip : D.shape.a < |D.shape.tipParam 1 - D.site.q| := by
    obtain ⟨h1, h2⟩ := D.shape.tipParam_mem (u := 1) ⟨zero_le_one, le_rfl⟩
    rw [abs_sub_comm]
    exact D.shape.lt_η.trans_le (D.shape.q_far _ ⟨by linarith [D.site.pos], h2⟩)
  have hR : ∀ i, D.shape.a < |D.shape.crossPartner i - D.site.q| := fun i => by
    rw [D.shape.crossPartner_eq]
    exact D.shape.lt_abs_near_r
      (by rw [D.shape.abs_offset]; exact (D.shape.abs_cross_lt i).le)
  have hk : x.kind = some true ∨ x.kind = some false := by
    have := D.kind_x
    cases h : x.kind with
    | none => exact absurd h this
    | some b => cases b <;> simp
  have hsign := d.isValid.sign_eq (List.mem_map_of_mem D.mem_q) (List.mem_map_of_mem D.mem_s)
    D.name_x'
  have hkind := D.kind_x'
  have hz0 := D.z_eq
  rcases D.pair_cases h₁ h₂ hb hz hz' hn hlt.ne with ⟨hw, hw', h⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨i, rfl, rfl⟩ | ⟨i, rfl, rfl⟩
  · rw [D.shape.deriv_curve_of_lt (D.lt_abs_of_name_ne hw h),
      D.shape.deriv_curve_of_lt (D.lt_abs_of_name_ne hw' (hn ▸ h))]
    exact d.sign_det z hw z' hw' hn hlt
  · have h0 := D.shape.det_tip
    simp only at hsign
    simp only [tipPt, D.shape.deriv_curve_of_lt htip, firstSign, hkind, hsign]
    rw [hdet] at h0
    rw [hz0] at h0
    rcases hk with hk | hk <;> simp [hk] at h0 ⊢ <;> linarith
  · have h0 := D.shape.det_tip
    simp only [tipPt, D.shape.deriv_curve_of_lt htip, firstSign]
    rwa [hz0] at h0
  · have h0 := D.shape.crossSign_cross i
    simp only [newQ, newR, D.shape.deriv_curve_of_lt (hR i), firstSign, fingerSign]
    rw [D.σ_eq] at h0
    rcases hk with hk | hk <;>
      rcases Int.units_eq_one_or i with rfl | rfl <;> simp [hk] at h0 ⊢ <;> linarith
  · have h0 := D.shape.crossSign_cross i
    simp only [newQ, newR, D.shape.deriv_curve_of_lt (hR i), firstSign, fingerSign]
    rw [D.σ_eq, hdet] at h0
    rcases hk with hk | hk <;>
      rcases Int.units_eq_one_or i with rfl | rfl <;> simp [hk] at h0 ⊢ <;> linarith

/-- The drawing after the slide. -/
noncomputable def drawing (h₁ : b₁ ∉ names d.word) (h₂ : b₂ ∉ names d.word) (hb : b₁ ≠ b₂) :
    Drawing where
  curve := D.shape.curve 1
  pts := D.pts b₁ b₂
  contDiff := ContDiff.comp (g := fun v : ℝ × ℝ => D.shape.curve v.1 v.2)
    (f := fun t : ℝ => ((1 : ℝ), t)) D.shape.contDiff_curve
    (contDiff_const.prodMk contDiff_id)
  deriv_ne_zero := D.shape.deriv_curve_ne_zero ⟨zero_le_one, le_rfl⟩
  eq_line := by
    obtain ⟨R, hR⟩ := D.shape.curve_eq_line
    exact ⟨R, hR 1⟩
  sorted := D.sorted_pts b₁ b₂
  isValid := by
    have e : d.word = pre ++ x :: y :: post := by
      simp [word, D.eq_pts, D.map_preP, D.map_postP]
    have hw : IsValid d.word := d.isValid
    rw [e] at hw h₁ h₂
    rw [D.map_snd_pts]
    exact hw.finger D.kind_x D.kind_y h₁ h₂ hb
  meet := D.meet_pts h₁ h₂ hb
  sign_det _ hz _ hz' hn hlt := D.sign_det_pts h₁ h₂ hb hz hz' hn hlt

/-- The word of the drawing after the slide. -/
theorem word_drawing (h₁ : b₁ ∉ names d.word) (h₂ : b₂ ∉ names d.word) (hb : b₁ ≠ b₂) :
    (D.drawing h₁ h₂ hb).word = finger b₁ b₂ (pre, x, y, post) :=
  D.map_snd_pts b₁ b₂

end SlideData


end GaussWord.Drawing
