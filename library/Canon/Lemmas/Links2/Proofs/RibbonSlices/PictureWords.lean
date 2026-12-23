import Canon.Lemmas.Links2.Proofs.RibbonSlices.PictureSlices
import Canon.Lemmas.Links2.Proofs.RibbonSlices.Words

/-!
# Drawings of sliced diagrams

A picture of a ribbon graph is a drawing of a diagram, given by a list of slices, when it shows
these slices one above the other.  Officially horizontal planes cut the ribbon graph into the
slices.  Both say the same of pictures in general position.  Only the proofs admit that a ribbon is
tangent to the plane between two slices without turning back there.

## Main statements

* `Published2.Links.RibbonLayers.isWordPicture_iff`: words of slices agree.
* `Published2.Links.RibbonLayers.isDrawing_iff`: drawings of sliced diagrams agree.
-/

noncomputable section

open CategoryTheory Set Topology
open Canon (SlicedTangle TangleEnd)
open Canon.Skein (IsFramedLeft SpacePicture coord flatCoupon)
open Published2.Links.RibbonLevel (Coupon slice)
open Published2.RibbonSlices (IsRegularCurve IsRowAt IsSliced IsTransverse IsTransverseLevel
  IsVertical part)

universe v u

namespace Published2.Links.RibbonLayers

section Through

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {P : SpacePicture κ Coupon}

/-- A strand reaches a point from the side on which it has other heights. -/
theorem mem_closure_of_isStrands {n : ℕ} {e : Fin n → TangleEnd κ} {lo hi : Fin n → ℝ}
    {γ : Fin n → ℝ → EuclideanSpace ℝ (Fin 3)} (H : Canon.Skein.IsStrands P e lo hi γ) {J : Set ℝ}
    {z : EuclideanSpace ℝ (Fin 3)} (hz : z ∈ P.ribbonSet)
    (hJ : ∀ i, z 1 ∈ Icc (lo i) (hi i) → z 1 ∈ closure (Icc (lo i) (hi i) ∩ J)) :
    z ∈ closure (P.ribbonSet ∩ {w | w 1 ∈ J}) := by
  obtain ⟨hc, hγ, hP, -⟩ := H
  rw [hP] at hz ⊢
  obtain ⟨i, y, hy, rfl⟩ := mem_iUnion.1 hz
  have hJ' := hJ i
  rw [hγ i y hy] at hJ'
  exact ((hc i y hy).mono inter_subset_left).mem_closure (hJ' hy) fun t ht =>
    ⟨mem_iUnion.2 ⟨i, t, ht.1, rfl⟩, by rw [mem_ofPred_eq, hγ i t ht.1]; exact ht.2⟩

/-- The ribbons of a picture between the heights `a` and `b` reach the plane above it from below
and leave the plane below it upwards. -/
def IsThrough (P : SpacePicture κ Coupon) (a b : ℝ) : Prop :=
  ∀ z ∈ P.ribbonSet, (z 1 = b → z ∈ closure (P.ribbonSet ∩ {w | w 1 ∈ Iio b})) ∧
    (z 1 = a → z ∈ closure (P.ribbonSet ∩ {w | w 1 ∈ Ioi a}))

/-- Strands that begin below the upper plane and end above the lower one run through the planes. -/
theorem isThrough_of_isStrands {a b : ℝ} {n : ℕ} {e : Fin n → TangleEnd κ} {lo hi : Fin n → ℝ}
    {γ : Fin n → ℝ → EuclideanSpace ℝ (Fin 3)} (H : Canon.Skein.IsStrands P e lo hi γ)
    (h : ∀ i, lo i < b ∧ a < hi i) : IsThrough P a b := by
  refine fun z hz => ⟨fun e => mem_closure_of_isStrands H hz fun i h' => ?_,
    fun e => mem_closure_of_isStrands H hz fun i h' => ?_⟩
  · rw [e] at h' ⊢
    have h1 : Ico (lo i) b ⊆ Icc (lo i) (hi i) ∩ Iio b :=
      fun t ht => ⟨⟨ht.1, ht.2.le.trans h'.2⟩, ht.2⟩
    refine closure_mono h1 ?_
    rw [closure_Ico (h i).1.ne]
    exact ⟨h'.1, le_rfl⟩
  · rw [e] at h' ⊢
    have h1 : Ioc a (hi i) ⊆ Icc (lo i) (hi i) ∩ Ioi a :=
      fun t ht => ⟨⟨h'.1.trans ht.1.le, ht.2⟩, ht.1⟩
    refine closure_mono h1 ?_
    rw [closure_Ioc (h i).2.ne]
    exact ⟨le_rfl, h'.2⟩

/-- The planes below and above an elementary piece meet no coupon, and ribbons run through them. -/
theorem isThrough_of_isElementary {a b : ℝ} {g : SlicedTangle.Generator κ Coupon}
    (H : Canon.Skein.IsElementary P a b g) :
    a < b ∧ IsThrough P a b ∧ ∀ k ∈ P.coupons, ∀ q, k.1 q 1 ∈ Ioo a b := by
  cases g with
  | crossing x y o =>
    obtain ⟨h0, γ, m, hm, h, -⟩ := H
    exact ⟨hm.1.trans hm.2, isThrough_of_isStrands h fun i => ⟨hm.1.trans hm.2, hm.1.trans hm.2⟩,
      by simp [h0]⟩
  | cup x =>
    obtain ⟨h0, γ, m, hm, h, -⟩ := H
    exact ⟨hm.1.trans hm.2, isThrough_of_isStrands h fun i => ⟨hm.2, hm.1.trans hm.2⟩, by simp [h0]⟩
  | cap x =>
    obtain ⟨h0, γ, m, hm, h, -⟩ := H
    exact ⟨hm.1.trans hm.2, isThrough_of_isStrands h fun i => ⟨hm.1.trans hm.2, hm.1⟩, by simp [h0]⟩
  | coupon f =>
    obtain ⟨c, r, h, γ, hr, hh, hac, hcb, h0, H, -⟩ := H
    refine ⟨by linarith, isThrough_of_isStrands H fun i => ?_, ?_⟩
    · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · simp only [Fin.append_left]
        exact ⟨by linarith, by linarith⟩
      · simp only [Fin.append_right]
        exact ⟨by linarith, by linarith⟩
    · rw [h0]
      rintro _ rfl q
      have h1 : 0 ≤ h * q.1.2 := mul_nonneg hh.le q.2.1.2
      have h2 : h * q.1.2 ≤ h * 1 := mul_le_mul_of_nonneg_left q.2.2.2 hh.le
      have h3 : flatCoupon c r h q.1 1 = c 1 + h * q.1.2 := by simp [flatCoupon]
      exact ⟨by linarith, by linarith⟩

/-- The planes below and above a slice meet no coupon, and ribbons run through them. -/
theorem isThrough_of_isSlice {a b : ℝ} {x : SlicedTangle.Slice κ Coupon}
    (H : Canon.Skein.IsSlice P x a b) :
    IsThrough P a b ∧ ∀ k ∈ P.coupons, ∀ q, k.1 q 1 ≠ a ∧ k.1 q 1 ≠ b := by
  obtain ⟨p, q, -, -, -, hw, h1, h2, h3⟩ := H
  obtain ⟨hab, h2', h2k⟩ := isThrough_of_isElementary h2
  have hv {U : Set (EuclideanSpace ℝ (Fin 3))} {s : List (TangleEnd κ)}
      (hU : Canon.Skein.IsVertical (P.restrict U) s a b) : IsThrough (P.restrict U) a b :=
    let ⟨_, _, h, _⟩ := hU
    isThrough_of_isStrands h fun _ => ⟨hab, hab⟩
  constructor
  · rintro _ ⟨d, hd, rfl⟩
    have key {U : Set (EuclideanSpace ℝ (Fin 3))} (hU : IsThrough (P.restrict U) a b)
        (hz : d.framed.proj ∈ U) :
        (d.framed.proj 1 = b → d.framed.proj ∈ closure (P.ribbonSet ∩ {w | w 1 ∈ Iio b})) ∧
        (d.framed.proj 1 = a → d.framed.proj ∈ closure (P.ribbonSet ∩ {w | w 1 ∈ Ioi a})) := by
      have hsub : (P.restrict U).ribbonSet ⊆ P.ribbonSet := image_mono fun _ h => h.1
      exact (hU _ ⟨d, ⟨hd, hz⟩, rfl⟩).imp
        (fun h e => closure_mono (inter_subset_inter_left _ hsub) (h e))
        fun h e => closure_mono (inter_subset_inter_left _ hsub) (h e)
    by_cases hh : d.framed.proj 1 ∈ Icc a b
    · obtain ⟨hp, hq⟩ := hw _ (.inl ⟨d, hd, rfl⟩) hh
      rcases lt_or_gt_of_ne hp with e | e
      · exact key (hv h1) ⟨hh, e⟩
      rcases lt_or_gt_of_ne hq with e' | e'
      exacts [key h2' ⟨hh, e, e'⟩, key (hv h3) ⟨hh, e'⟩]
    · exact ⟨fun e => absurd ⟨hab.le.trans e.ge, e.le⟩ hh,
        fun e => absurd ⟨e.ge, e.le.trans hab.le⟩ hh⟩
  · intro k hk r
    have : k.1 r 1 ∈ Icc a b → k.1 r 1 ∈ Ioo a b := fun hh => by
      obtain ⟨hp, hq⟩ := hw _ (.inr (mem_iUnion₂.2 ⟨k, hk, mem_range_self r⟩)) hh
      rcases lt_or_gt_of_ne hp with e | e
      · exact (eq_empty_iff_forall_notMem.1 h1.1 k ⟨hk, r, hh, e⟩).elim
      rcases lt_or_gt_of_ne hq with e' | e'
      exacts [h2k k ⟨hk, r, hh, e, e'⟩ r,
        (eq_empty_iff_forall_notMem.1 h3.1 k ⟨hk, r, hh, e'⟩).elim]
    exact ⟨fun e => (this ⟨e.ge, e.le.trans hab.le⟩).1.ne' e,
      fun e => (this ⟨hab.le.trans e.ge, e.le⟩).2.ne e⟩

/-- Ribbons leave the plane below a word of slices upwards. -/
theorem mem_closure_of_isWordPicture {a b : ℝ} (hab : a < b)
    {w : List (SlicedTangle.Slice κ Coupon)} {s : List (TangleEnd κ)}
    (H : Canon.Skein.IsWordPicture P w s a b) {z : EuclideanSpace ℝ (Fin 3)} (hz : z ∈ P.ribbonSet)
    (ha : z 1 = a) : z ∈ closure (P.ribbonSet ∩ {w | w 1 ∈ Ioi a}) := by
  cases w with
  | nil =>
    obtain ⟨d, hd, rfl⟩ := hz
    obtain ⟨-, γ, h, -⟩ := H
    refine closure_mono (inter_subset_inter_left _ (image_mono fun _ h => h.1))
      ((isThrough_of_isStrands h (fun _ => ⟨hab, hab⟩) _ ⟨d, ⟨hd, ?_⟩, rfl⟩).2 ha)
    exact ⟨ha.ge, ha.le.trans hab.le⟩
  | cons x w =>
    obtain ⟨c, -, h, -⟩ := H
    exact ((isThrough_of_isSlice h).1 z hz).2 ha

end Through

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  {P : SpacePicture V (Coupon V)}

/-- Where a ribbon of the picture is horizontal, it turns back: its height has a local minimum or
maximum there. -/
def TurnsBack (P : SpacePicture V (Coupon V)) : Prop :=
  ∀ d ∈ P.ribbons, coord 1 d.direction = 0 →
    IsLocalExtrOn (fun z : EuclideanSpace ℝ (Fin 3) => z 1) P.ribbonSet d.framed.proj

/-- A plane through which the ribbons run is transverse. -/
theorem isTransverseLevel_of_closure (hx : TurnsBack P) {c : ℝ}
    (h1 : ∀ z ∈ P.ribbonSet, z 1 = c → z ∈ closure (P.ribbonSet ∩ {w | w 1 ∈ Iio c}))
    (h2 : ∀ z ∈ P.ribbonSet, z 1 = c → z ∈ closure (P.ribbonSet ∩ {w | w 1 ∈ Ioi c}))
    (h3 : ∀ k ∈ P.coupons, ∀ q, k.1 q 1 ≠ c) : IsTransverseLevel (pictureFigure P) c := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨d, hd, n, -, rfl⟩ hc h0
    have hz : d.framed.proj ∈ P.ribbonSet := ⟨d, hd, rfl⟩
    rcases hx d hd h0 with h | h
    · obtain ⟨w, hw, hle⟩ := ((mem_closure_iff_frequently.1 (h1 _ hz hc)).and_eventually
        (eventually_nhdsWithin_iff.1 h)).exists
      exact (hle hw.1).not_gt (hw.2.trans_eq hc.symm)
    · obtain ⟨w, hw, hle⟩ := ((mem_closure_iff_frequently.1 (h2 _ hz hc)).and_eventually
        (eventually_nhdsWithin_iff.1 h)).exists
      exact (hle hw.1).not_gt (hc.trans_lt hw.2)
  · rintro _ ⟨k, hk, rfl⟩ q
    exact h3 k hk _

omit [MonoidalCategory V] [RightRigidCategory V] in
/-- Whether ribbons cross transversely in a slab can be seen in two slabs that form it. -/
theorem isTransverse_part_iff {T : RibbonGraphB.Figure V} {a b c : ℝ} (hc : c ∈ Icc a b) :
    IsTransverse (part T {p | p.2.2 ∈ Icc a b}) ↔
      IsTransverse (part T {p | p.2.2 ∈ Icc a c}) ∧
        IsTransverse (part T {p | p.2.2 ∈ Icc c b}) := by
  refine ⟨fun h => ⟨fun z hz z' hz' => h z ⟨hz.1, hz.2.1, hz.2.2.trans hc.2⟩ z'
    ⟨hz'.1, hz'.2.1, hz'.2.2.trans hc.2⟩, fun z hz z' hz' => h z
    ⟨hz.1, hc.1.trans hz.2.1, hz.2.2⟩ z' ⟨hz'.1, hc.1.trans hz'.2.1, hz'.2.2⟩⟩,
    fun ⟨h1, h2⟩ z hz z' hz' he => ?_⟩
  have e : z.1.2.2 = z'.1.2.2 := congrArg Prod.snd he
  rcases le_total z.1.2.2 c with h | h
  exacts [h1 z ⟨hz.1, hz.2.1, h⟩ z' ⟨hz'.1, hz'.2.1, e ▸ h⟩ he,
    h2 z ⟨hz.1, h, hz.2.2⟩ z' ⟨hz'.1, e ▸ h, hz'.2.2⟩ he]

/-- Vertical layers of a picture agree between transverse planes. -/
theorem isVertical_slab_iff (hT : IsRegularCurve (pictureFigure P))
    (hl : ∀ d ∈ P.ribbons, IsFramedLeft d) (hP : HasFlatCoupons P) {a b : ℝ} (hab : a < b)
    (ha : IsTransverseLevel (pictureFigure P) a) (hb : IsTransverseLevel (pictureFigure P) b)
    {l : List (TangleEnd V)} : IsVertical (pictureFigure P) a b l ↔
      Canon.Skein.IsVertical (P.restrict {z | z 1 ∈ Icc a b}) l a b := by
  have hpart : IsVertical (pictureFigure P) a b l ↔
      IsVertical (part (pictureFigure P) {p | p.2.2 ∈ Icc a b}) a b l :=
    ⟨fun h => h.congr (fun z hz => and_iff_left hz) fun κ hκ _ => hκ.1,
      fun h => h.congr (fun z hz => (and_iff_left hz).symm) fun κ hκ hq => ⟨hκ, hq⟩⟩
  rw [hpart, ← pictureFigure_restrict]
  exact isVertical_restrict_iff hP ha hb hT hl (fun z hz => hz)
    (isClosed_Icc.preimage (by fun_prop)) (fun _ _ => Iff.rfl) hab

/-- **Words of slices agree**: let the ribbons of a picture be regular curves with the framing on
the left, which turn back wherever they are horizontal, and let its coupons be flat.  Then the
picture shows the word `w` of slices from the row `s` upwards, with transverse planes at both ends
and transverse crossings, if and only if horizontal planes cut it officially into the slices `w` and
the lowest plane cuts it in the row `s`. -/
theorem isWordPicture_iff (hT : IsRegularCurve (pictureFigure P))
    (hl : ∀ d ∈ P.ribbons, IsFramedLeft d) (hP : HasFlatCoupons P) (hx : TurnsBack P)
    {w : List (SlicedTangle.Slice V (Coupon V))} {s t : List (TangleEnd V)}
    (hw : SlicedTangle.IsPath s w t) {a b : ℝ} (hab : a < b) :
    (Canon.Skein.IsWordPicture P w s a b ∧ IsTransverseLevel (pictureFigure P) a ∧
      IsTransverseLevel (pictureFigure P) b ∧
        IsTransverse (part (pictureFigure P) {p | p.2.2 ∈ Icc a b})) ↔
      IsSliced (pictureFigure P) a b (w.map slice) ∧ IsRowAt (pictureFigure P) a s := by
  have hT' : RibbonSlices.IsCouponed (pictureFigure P) := hT.mono fun _ _ h => h.elim
  induction w generalizing s a with
  | nil =>
    constructor
    · rintro ⟨h, ha, hb, -⟩
      have := (isVertical_slab_iff hT hl hP hab ha hb).2 h
      exact ⟨⟨s, this⟩, this.2.1 a ⟨le_rfl, hab.le⟩⟩
    · rintro ⟨⟨l, h⟩, hs⟩
      have ha := h.2.1 a ⟨le_rfl, hab.le⟩
      obtain rfl := hs.unique ha
      have ha' := ha.isTransverseLevel
      have hb := (h.2.1 b ⟨hab.le, le_rfl⟩).isTransverseLevel
      refine ⟨(isVertical_slab_iff hT hl hP hab ha' hb).1 h, ha', hb, ?_⟩
      intro z hz z' hz' he hne
      exact absurd ((h.2.1 _ hz.2).eq_of_snd_eq hz.1 hz'.1 rfl (congrArg Prod.snd he).symm
        (congrArg Prod.fst he)).1 hne
  | cons x w ih =>
    obtain ⟨rfl, hw⟩ := hw
    have hsrc : (slice x).left ++ (slice x).source ++ (slice x).right = x.src :=
      List.append_assoc _ _ _
    have htgt : (slice x).left ++ (slice x).target ++ (slice x).right = x.tgt :=
      List.append_assoc _ _ _
    rw [List.map_cons, RibbonSlices.isSliced_cons_iff hT']
    constructor
    · rintro ⟨⟨c, hc, h1, h2⟩, ha, hb, ht⟩
      obtain ⟨h3, h4⟩ := isThrough_of_isSlice h1
      have hc' : IsTransverseLevel (pictureFigure P) c := isTransverseLevel_of_closure hx
        (fun z hz => (h3 z hz).1) (fun z hz => mem_closure_of_isWordPicture hc.2 h2 hz)
        fun k hk q => (h4 k hk q).2
      obtain ⟨ht1, ht2⟩ := (isTransverse_part_iff (Ioo_subset_Icc_self hc)).1 ht
      have h5 := (isSlice_pictureFigure_iff hT hl hP).2 ⟨h1, ha, hc', ht1⟩
      exact ⟨⟨c, hc, h5, ((ih hw hc.2).1 ⟨h2, hc', hb, ht2⟩).1⟩, hsrc ▸ h5.isRowAt_bottom⟩
    · rintro ⟨⟨c, hc, h1, h2⟩, -⟩
      obtain ⟨h3, ha, -, ht1⟩ := (isSlice_pictureFigure_iff hT hl hP).1 h1
      obtain ⟨h4, -, hb, ht2⟩ := (ih hw hc.2).2 ⟨h2, htgt ▸ h1.isRowAt_top⟩
      exact ⟨⟨c, hc, h3, h4⟩, ha, hb,
        (isTransverse_part_iff (Ioo_subset_Icc_self hc)).2 ⟨ht1, ht2⟩⟩

/-- **Drawings agree**: let a picture in the cube consist of smooth framed arcs and flat coupons, in
general position: the ribbons are regular curves with the framing on the left, which turn back
wherever they are horizontal and cross transversely, and are not horizontal in the bottom and the
top face.  Then it is a drawing of the sliced diagram `d` if and only if officially horizontal
planes cut it into the slices of `d` and the bottom face cuts it in the lower ends of `d`. -/
theorem isDrawing_iff (hbox : ∀ z ∈ P.points, |z 0| < 1 ∧ |z 1| ≤ 1 ∧ |z 2| < 1)
    (harcs : P.IsOfArcs) (hT : IsRegularCurve (pictureFigure P))
    (hl : ∀ d ∈ P.ribbons, IsFramedLeft d) (hP : HasFlatCoupons P) (hx : TurnsBack P)
    (ht : IsTransverse (pictureFigure P))
    (hbot : IsTransverseLevel (pictureFigure P) (-1)) (htop : IsTransverseLevel (pictureFigure P) 1)
    {s t : List (TangleEnd V)} (d : SlicedTangle V (Coupon V) s t) :
    Canon.Skein.IsDrawing P d ↔ IsSliced (pictureFigure P) (-1) 1 (d.slices.map slice) ∧
      IsRowAt (pictureFigure P) (-1) s := by
  rw [← isWordPicture_iff hT hl hP hx d.isPath (by norm_num)]
  exact ⟨fun h => ⟨h.2.1, hbot, htop, fun z hz z' hz' => ht z hz.1 z' hz'.1⟩,
    fun h => ⟨hbox, h.1, harcs⟩⟩

end Published2.Links.RibbonLayers
