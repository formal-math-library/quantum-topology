import Canon.Bridge.Proofs.Skein.Ribbon.ArcPicture

/-!
# Horizontal moves of pictures

The ribbons of a picture can be moved inside the horizontal planes, without passing one another.
The layers of the proofs keep their kind, and two pictures of strands in the same order differ by
such a move.

## Main definitions

* `Published2.Links.RibbonLayers.IsHorizontalMove f Q P`: the map `f` moves the ribbons of `Q`
  horizontally to those of `P`.

## Main statements

* `Published2.Links.RibbonLayers.IsHorizontalMove.isVertical`,
  `Published2.Links.RibbonLayers.IsHorizontalMove.isElementary`: vertical layers stay vertical and
  elementary pictures stay elementary.
* `Published2.Links.RibbonLayers.exists_isHorizontalMove`: pictures of strands in the same order
  differ by a horizontal move.
-/

noncomputable section

open Set Topology
open Canon (SlicedTangle TangleEnd)
open Canon.Skein (IsFramedLeft SpacePicture coord flatCoupon)

universe v u

namespace Published2.Links.RibbonLayers

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {P Q : SpacePicture κ Coupon} {f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}

/-- The map `f` **moves the ribbons** of the picture `Q` **horizontally** to those of `P`.  It keeps
the heights, in each horizontal plane the order from left to right, and where two ribbons lie behind
one another which of them is in front.  Wherever a ribbon passes from one side of a horizontal plane
to the other, it keeps its colour and whether it runs upwards or downwards.  The coupons stay in
their places, with the points of the ribbons on them. -/
structure IsHorizontalMove (f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (Q P : SpacePicture κ Coupon) : Prop where
  continuousOn : ContinuousOn f Q.ribbonSet
  image_eq : f '' Q.ribbonSet = P.ribbonSet
  height : ∀ z ∈ Q.ribbonSet, f z 1 = z 1
  left_iff : ∀ z ∈ Q.ribbonSet, ∀ w ∈ Q.ribbonSet, z 1 = w 1 → (f z 0 < f w 0 ↔ z 0 < w 0)
  front_iff : ∀ z ∈ Q.ribbonSet, ∀ w ∈ Q.ribbonSet, z 1 = w 1 → z 0 = w 0 →
    (f z 2 < f w 2 ↔ z 2 < w 2)
  along : ∀ d ∈ Q.ribbons, d.framed.proj ∈ closure (Q.ribbonSet ∩ {w | w 1 < d.framed.proj 1}) →
    d.framed.proj ∈ closure (Q.ribbonSet ∩ {w | d.framed.proj 1 < w 1}) →
    ∀ d' ∈ P.ribbons, d'.framed.proj = f d.framed.proj → d'.colour = d.colour ∧
      SignType.sign (coord 1 d'.direction) = SignType.sign (coord 1 d.direction)
  coupons_eq : P.coupons = Q.coupons
  fixed : ∀ k ∈ Q.coupons, ∀ q, k.1 q ∈ Q.ribbonSet → f (k.1 q) = k.1 q

/-- The points of strands are points of the picture. -/
theorem mem_of_isStrands {n : ℕ} {e : Fin n → TangleEnd κ} {lo hi : Fin n → ℝ}
    {γ : Fin n → ℝ → EuclideanSpace ℝ (Fin 3)} (h : Canon.Skein.IsStrands Q e lo hi γ) {i : Fin n}
    {y : ℝ} (hy : y ∈ Icc (lo i) (hi i)) : γ i y ∈ Q.ribbonSet ∧ γ i y 1 = y :=
  ⟨h.2.2.1 ▸ mem_iUnion.2 ⟨i, y, hy, rfl⟩, h.2.1 i y hy⟩

namespace IsHorizontalMove

/-- Points in one place stay in one place. -/
theorem eq_iff (hf : IsHorizontalMove f Q P) {z w : EuclideanSpace ℝ (Fin 3)} (hz : z ∈ Q.ribbonSet)
    (hw : w ∈ Q.ribbonSet) (h : z 1 = w 1) : f z 0 = f w 0 ↔ z 0 = w 0 := by
  have h1 := hf.left_iff z hz w hw h
  have h2 := hf.left_iff w hw z hz h.symm
  constructor <;> intro h'
  · exact le_antisymm (not_lt.1 fun h => (h2.2 h).ne' h') (not_lt.1 fun h => (h1.2 h).ne h')
  · exact le_antisymm (not_lt.1 fun h => (h2.1 h).ne' h') (not_lt.1 fun h => (h1.1 h).ne h')

/-- Strands stay strands. -/
theorem isStrands (hf : IsHorizontalMove f Q P) (hl : ∀ d ∈ P.ribbons, IsFramedLeft d) {n : ℕ}
    {e : Fin n → TangleEnd κ} {lo hi : Fin n → ℝ} {γ : Fin n → ℝ → EuclideanSpace ℝ (Fin 3)}
    (H : Canon.Skein.IsStrands Q e lo hi γ) :
    Canon.Skein.IsStrands P e lo hi fun i y => f (γ i y) := by
  have hmem : ∀ i, ∀ y ∈ Icc (lo i) (hi i), γ i y ∈ Q.ribbonSet := fun i y hy =>
    H.2.2.1 ▸ mem_iUnion.2 ⟨i, y, hy, rfl⟩
  have hH := H
  obtain ⟨h1, h2, h3, h4⟩ := H
  refine ⟨fun i => hf.continuousOn.comp (h1 i) (hmem i),
    fun i y hy => (hf.height _ (hmem i y hy)).trans (h2 i y hy), ?_, fun d hd => ⟨hl d hd,
      fun i y hy he => ?_⟩⟩
  · simp only [← hf.image_eq, h3, image_iUnion, image_image]
  · have hy' := Ioo_subset_Icc_self hy
    obtain ⟨d₀, hd₀, he₀⟩ := hmem i y hy'
    have he₀ : d₀.framed.proj = γ i y := he₀
    have hc : ∀ J : Set ℝ, J ⊆ Icc (lo i) (hi i) → y ∈ closure J →
        γ i y ∈ closure (Q.ribbonSet ∩ {w | w 1 ∈ J}) := fun J hJ hyJ =>
      ((h1 i y hy').mono hJ).mem_closure hyJ fun t ht =>
        ⟨hmem i t (hJ ht), by rw [mem_ofPred_eq, h2 i t (hJ ht)]; exact ht⟩
    obtain ⟨h5, h6⟩ := (h4 d₀ hd₀).2 i y hy he₀
    obtain ⟨h7, h8⟩ := hf.along d₀ hd₀
      (he₀ ▸ closure_mono (inter_subset_inter_right _ fun w hw => by
        rw [mem_ofPred_eq, h2 i y hy']; exact hw.2)
        (hc (Ico (lo i) y) (fun t ht => ⟨ht.1, ht.2.le.trans hy'.2⟩)
          (by rw [closure_Ico hy.1.ne]; exact ⟨hy'.1, le_rfl⟩)))
      (he₀ ▸ closure_mono (inter_subset_inter_right _ fun w hw => by
        rw [mem_ofPred_eq, h2 i y hy']; exact hw.1)
        (hc (Ioc y (hi i)) (fun t ht => ⟨hy'.1.trans ht.1.le, ht.2⟩)
          (by rw [closure_Ioc hy.2.ne]; exact ⟨le_rfl, hy'.2⟩)))
      d hd (he.trans (congrArg f he₀.symm))
    refine ⟨h7.trans h5, ?_⟩
    cases hb : (e i).2 <;> rw [hb] at h6
    · exact sign_eq_neg_one_iff.1 (h8.trans (sign_eq_neg_one_iff.2 h6))
    · exact sign_eq_one_iff.1 (h8.trans (sign_eq_one_iff.2 h6))

/-- Strands stay in their order from left to right. -/
theorem lt (hf : IsHorizontalMove f Q P) {n : ℕ} {e : Fin n → TangleEnd κ} {lo hi : Fin n → ℝ}
    {γ : Fin n → ℝ → EuclideanSpace ℝ (Fin 3)} (h : Canon.Skein.IsStrands Q e lo hi γ) {i j : Fin n}
    {y : ℝ} (hy : y ∈ Icc (lo i) (hi i)) (hy' : y ∈ Icc (lo j) (hi j)) (h0 : γ i y 0 < γ j y 0) :
    f (γ i y) 0 < f (γ j y) 0 :=
  (hf.left_iff _ (mem_of_isStrands h hy).1 _ (mem_of_isStrands h hy').1
    ((mem_of_isStrands h hy).2.trans (mem_of_isStrands h hy').2.symm)).2 h0

/-- **Vertical layers stay vertical** when their ribbons are moved horizontally. -/
theorem isVertical (hf : IsHorizontalMove f Q P) (hl : ∀ d ∈ P.ribbons, IsFramedLeft d) {a b : ℝ}
    {s : List (TangleEnd κ)} (H : Canon.Skein.IsVertical Q s a b) :
    Canon.Skein.IsVertical P s a b := by
  obtain ⟨hc, γ, hγ, h⟩ := H
  exact ⟨hf.coupons_eq.trans hc, _, hf.isStrands hl hγ, fun i j hij y hy =>
    hf.lt hγ hy hy (h i j hij y hy)⟩

/-- **Elementary pictures stay elementary** when their ribbons are moved horizontally. -/
theorem isElementary (hf : IsHorizontalMove f Q P) (hl : ∀ d ∈ P.ribbons, IsFramedLeft d) {a b : ℝ}
    {g : SlicedTangle.Generator κ Coupon} (H : Canon.Skein.IsElementary Q a b g) :
    Canon.Skein.IsElementary P a b g := by
  cases g with
  | crossing x y o =>
    obtain ⟨hc, γ, m, hm, hγ, h1, h2, h3, h4⟩ := H
    have hmem (i : Fin 2) : γ i m ∈ Q.ribbonSet ∧ γ i m 1 = m :=
      mem_of_isStrands hγ (i := i) (Ioo_subset_Icc_self hm)
    have e1 := (hmem 0).2.trans (hmem 1).2.symm
    refine ⟨hf.coupons_eq.trans hc, _, m, hm, hf.isStrands hl hγ,
      fun t ht => hf.lt hγ ⟨ht.1, ht.2.le.trans hm.2.le⟩ ⟨ht.1, ht.2.le.trans hm.2.le⟩ (h1 t ht),
      fun t ht => hf.lt hγ ⟨hm.1.le.trans ht.1.le, ht.2⟩ ⟨hm.1.le.trans ht.1.le, ht.2⟩ (h2 t ht),
      (hf.eq_iff (hmem 0).1 (hmem 1).1 e1).2 h3, ?_⟩
    cases o
    · exact (hf.front_iff _ (hmem 0).1 _ (hmem 1).1 e1 h3).2 h4
    · exact (hf.front_iff _ (hmem 1).1 _ (hmem 0).1 e1.symm h3.symm).2 h4
  | cup x =>
    obtain ⟨hc, γ, m, hm, hγ, h1, h2⟩ := H
    exact ⟨hf.coupons_eq.trans hc, _, m, hm, hf.isStrands hl hγ, congrArg f h1,
      fun t ht => hf.lt hγ ⟨ht.1.le, ht.2⟩ ⟨ht.1.le, ht.2⟩ (h2 t ht)⟩
  | cap x =>
    obtain ⟨hc, γ, m, hm, hγ, h1, h2⟩ := H
    exact ⟨hf.coupons_eq.trans hc, _, m, hm, hf.isStrands hl hγ, congrArg f h1,
      fun t ht => hf.lt hγ ⟨ht.1, ht.2.le⟩ ⟨ht.1, ht.2.le⟩ (h2 t ht)⟩
  | @coupon s t box =>
    obtain ⟨c, r, h, γ, hr, hh, hac, hcb, hc, hγ, h1, h2, h3, h4⟩ := H
    set l : Canon.CouponLabel κ Coupon := ⟨s, t, box⟩
    have hfix : ∀ p, flatCoupon c r h (l.portPoint p) ∈ Q.ribbonSet →
        f (flatCoupon c r h (l.portPoint p)) = flatCoupon c r h (l.portPoint p) := fun p hp =>
      hf.fixed _ (hc ▸ rfl : ((fun p : Icc (0 : ℝ × ℝ) 1 => flatCoupon c r h p), l) ∈ Q.coupons)
        ⟨_, l.portPoint_mem p⟩ hp
    refine ⟨c, r, h, _, hr, hh, hac, hcb, hf.coupons_eq.trans hc, hf.isStrands hl hγ, fun i => ?_,
      fun j => ?_, fun i i' hi y hy => hf.lt hγ (by simpa using hy) (by simpa using hy)
        (h3 i i' hi y hy), fun j j' hj y hy => hf.lt hγ (by simpa using hy) (by simpa using hy)
        (h4 j j' hj y hy)⟩
    · have := (mem_of_isStrands hγ (i := Fin.castAdd _ i) (y := c 1) (by simp [hac.le])).1
      rw [h1 i] at this ⊢
      exact hfix _ this
    · have := (mem_of_isStrands hγ (i := Fin.natAdd _ j) (y := c 1 + h) (by simp [hcb.le])).1
      rw [h2 j] at this ⊢
      exact hfix _ this

end IsHorizontalMove

/-- **Pictures of strands in the same order differ by a horizontal move.**  Let the ribbons of two
pictures with the same coupons be strands over the same intervals of heights, with the same colours
and directions.  If at each height they have the same order from left to right and behind one
another, and agree on the coupons, then a horizontal move carries the strands of the first picture
to those of the second. -/
theorem exists_isHorizontalMove {n : ℕ} {e : Fin n → TangleEnd κ} {lo hi : Fin n → ℝ}
    {γ δ : Fin n → ℝ → EuclideanSpace ℝ (Fin 3)} (hδ : Canon.Skein.IsStrands Q e lo hi δ)
    (hγ : Canon.Skein.IsStrands P e lo hi γ) (hlh : ∀ i j, hi i ≠ lo j)
    (h0 : ∀ i j, ∀ y ∈ Icc (lo i) (hi i), y ∈ Icc (lo j) (hi j) →
      (γ i y 0 < γ j y 0 ↔ δ i y 0 < δ j y 0))
    (h2 : ∀ i j, ∀ y ∈ Icc (lo i) (hi i), y ∈ Icc (lo j) (hi j) → δ i y 0 = δ j y 0 →
      (γ i y 2 < γ j y 2 ↔ δ i y 2 < δ j y 2)) (hc : P.coupons = Q.coupons)
    (hfix : ∀ k ∈ Q.coupons, ∀ q i, ∀ y ∈ Icc (lo i) (hi i), k.1 q = δ i y → γ i y = δ i y) :
    ∃ f, IsHorizontalMove f Q P := by
  classical
  have heq : ∀ {x y x' y' : ℝ}, (x < y ↔ x' < y') → (y < x ↔ y' < x') → x' = y' → x = y :=
    fun h h' e => le_antisymm (not_lt.1 fun hn => (h'.1 hn).ne' e)
      (not_lt.1 fun hn => (h.1 hn).ne e)
  -- strands that meet in the first picture meet in the second one
  have hmeet : ∀ i j, ∀ y ∈ Icc (lo i) (hi i), y ∈ Icc (lo j) (hi j) → δ i y = δ j y →
      γ i y = γ j y := by
    intro i j y hy hy' he
    have e0 : δ i y 0 = δ j y 0 := by rw [he]
    ext t
    fin_cases t
    · exact heq (h0 i j y hy hy') (h0 j i y hy' hy) e0
    · exact (hγ.2.1 i y hy).trans (hγ.2.1 j y hy').symm
    · exact heq (h2 i j y hy hy' e0) (h2 j i y hy' hy e0.symm) (by rw [he])
  set f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun z =>
    if h : ∃ i, z 1 ∈ Icc (lo i) (hi i) ∧ δ i (z 1) = z then γ h.choose (z 1) else z
  have hf : ∀ i, ∀ y ∈ Icc (lo i) (hi i), f (δ i y) = γ i y := by
    intro i y hy
    have hy1 := hδ.2.1 i y hy
    have h : ∃ j, δ i y 1 ∈ Icc (lo j) (hi j) ∧ δ j (δ i y 1) = δ i y :=
      ⟨i, by rwa [hy1], by rw [hy1]⟩
    obtain ⟨h1, h2⟩ := h.choose_spec
    have he : f (δ i y) = γ h.choose (δ i y 1) := dif_pos h
    generalize h.choose = j at h1 h2 he
    rw [hy1] at h1 h2 he
    exact he.trans (hmeet j i y h1 hy h2)
  have hpar : ∀ z ∈ Q.ribbonSet, ∃ i, z 1 ∈ Icc (lo i) (hi i) ∧ z = δ i (z 1) := by
    intro z hz
    rw [hδ.2.2.1] at hz
    obtain ⟨i, y, hy, rfl⟩ := mem_iUnion.1 hz
    rw [hδ.2.1 i y hy]
    exact ⟨i, hy, rfl⟩
  have hcomp : ∀ i, IsCompact (δ i '' Icc (lo i) (hi i)) := fun i =>
    isCompact_Icc.image_of_continuousOn (hδ.1 i)
  have h1 : Continuous fun z : EuclideanSpace ℝ (Fin 3) => z 1 := by fun_prop
  refine ⟨f, ?_, ?_, fun z hz => ?_, fun z hz w hw hzw => ?_, fun z hz w hw hzw h => ?_,
    fun d hd hlow hupp d' hd' he => ?_, hc, fun k hk q hq => ?_⟩
  · rw [hδ.2.2.1]
    refine (locallyFinite_of_finite _).continuousOn_iUnion (fun i => (hcomp i).isClosed) fun i => ?_
    refine ((hγ.1 i).comp h1.continuousOn ?_).congr ?_
    · rintro _ ⟨y, hy, rfl⟩
      exact mem_of_eq_of_mem (hδ.2.1 i y hy) hy
    · rintro _ ⟨y, hy, rfl⟩
      rw [hf i y hy, Function.comp_apply, hδ.2.1 i y hy]
  · rw [hδ.2.2.1, hγ.2.2.1, image_iUnion]
    refine iUnion_congr fun i => ?_
    rw [image_image]
    exact image_congr fun y hy => hf i y hy
  · obtain ⟨i, hi, e⟩ := hpar z hz
    rw [e, hf i _ hi, hγ.2.1 i _ hi, ← e]
  · obtain ⟨i, hi, e⟩ := hpar z hz
    obtain ⟨j, hj, e'⟩ := hpar w hw
    rw [← hzw] at hj e'
    rw [e, e', hf i _ hi, hf j _ hj]
    exact h0 i j _ hi hj
  · obtain ⟨i, hi, e⟩ := hpar z hz
    obtain ⟨j, hj, e'⟩ := hpar w hw
    rw [← hzw] at hj e'
    rw [e, e', hf i _ hi, hf j _ hj]
    exact h2 i j _ hi hj (by rw [← e, ← e', h])
  · -- a ribbon passes through a plane only between the ends of a strand
    set z := d.framed.proj
    have hside : ∀ J : Set ℝ, z ∈ closure (Q.ribbonSet ∩ {w | w 1 ∈ J}) →
        ∃ i, z 1 ∈ Icc (lo i) (hi i) ∧ z = δ i (z 1) ∧ (Icc (lo i) (hi i) ∩ J).Nonempty := by
      intro J hz
      have : Q.ribbonSet ∩ {w | w 1 ∈ J} =
          ⋃ i, δ i '' Icc (lo i) (hi i) ∩ {w | w 1 ∈ J} := by rw [hδ.2.2.1, iUnion_inter]
      rw [this, closure_iUnion_of_finite, mem_iUnion] at hz
      obtain ⟨i, hz⟩ := hz
      obtain ⟨y, hy, hyz⟩ := (hcomp i).isClosed.closure_subset_iff.2 inter_subset_left hz
      have hyz1 : z 1 = y := hyz ▸ hδ.2.1 i y hy
      obtain ⟨_, ⟨t, ht, rfl⟩, htJ⟩ := closure_nonempty_iff.1 ⟨z, hz⟩
      exact ⟨i, hyz1 ▸ hy, hyz1 ▸ hyz.symm, t, ht, by rwa [mem_ofPred_eq, hδ.2.1 i t ht] at htJ⟩
    obtain ⟨i, hi1, hi2, t, ht, htz⟩ := hside (Iio (z 1)) hlow
    obtain ⟨j, hj1, hj2, t', ht', htz'⟩ := hside (Ioi (z 1)) hupp
    obtain ⟨k, hk1, hk2⟩ : ∃ k, z 1 ∈ Ioo (lo k) (hi k) ∧ z = δ k (z 1) := by
      rcases hi1.2.lt_or_eq with h | h
      · exact ⟨i, ⟨ht.1.trans_lt htz, h⟩, hi2⟩
      rcases hj1.1.lt_or_eq with h' | h'
      · exact ⟨j, ⟨h', lt_of_lt_of_le htz' ht'.2⟩, hj2⟩
      · exact absurd (h.symm.trans h'.symm) (hlh i j)
    have hk3 := hf k _ (Ioo_subset_Icc_self hk1)
    rw [← hk2] at hk3
    obtain ⟨h3, h4⟩ := (hδ.2.2.2 d hd).2 k _ hk1 hk2
    obtain ⟨h5, h6⟩ := (hγ.2.2.2 d' hd').2 k _ hk1 (he.trans hk3)
    refine ⟨h5.trans h3.symm, ?_⟩
    cases hb : (e k).2 <;> rw [hb] at h4 h6
    · exact (sign_eq_neg_one_iff.2 h6).trans (sign_eq_neg_one_iff.2 h4).symm
    · exact (sign_eq_one_iff.2 h6).trans (sign_eq_one_iff.2 h4).symm
  · obtain ⟨i, hi, e⟩ := hpar _ hq
    conv_lhs => rw [e]
    rw [hf i _ hi, hfix k hk q i _ hi e]
    exact e.symm

end Published2.Links.RibbonLayers
