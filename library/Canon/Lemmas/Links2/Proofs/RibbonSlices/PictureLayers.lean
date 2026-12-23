import Canon.Bridge.Proofs.Skein.Ribbon.ShownPicture
import Canon.Lemmas.Links2.Proofs.RibbonLevel.Slices
import Canon.Lemmas.Links2.Proofs.RibbonSlices.Place
import Canon.Lemmas.Links2.RibbonSlices.Strands

/-!
# Layers of pictures of ribbon graphs

The proofs draw a ribbon graph by its picture, the set of its points with directions, framings and
colours, and cut the picture into layers, whose ribbons are strands that run monotonically from a
lower to an upper height.  Officially horizontal planes cut the figure of a graph in rows.

Both say the same of the pictures whose ribbons are regular curves with the framing on the left and
whose coupons are flat rectangles, when the planes at both ends are transverse and ribbons cross
transversely.  What happens without the last two conditions is shown in
`Canon.Lemmas.Links2.Proofs.RibbonSlices.Pictures`.

## Main definitions

* `Published2.Links.RibbonLayers.pictureFigure P`: a picture as an official figure.
* `Published2.Links.RibbonLayers.HasFlatCoupons P`: the coupons are flat rectangles.
* `Published2.Links.RibbonLayers.IsFlatPicture P a b`: a flat picture between two heights.

## Main statements

* `Published2.Links.RibbonLayers.isVertical_pictureFigure_iff`: vertical layers agree.
* `Published2.Links.RibbonLayers.IsFlatPicture.isPiece_iff`: elementary pieces agree.
-/

noncomputable section

open CategoryTheory Set Topology
open Canon (TangleEnd)
open Canon.Skein (IsFramedLeft SpacePicture coord flatCoupon)
open Published2.Links.RibbonLevel (Coupon piece)
open Published2.RibbonSlices (IsPiece IsRegularCurve IsTransverseLevel IsRowAt IsRowOf IsStrands
  IsTransverse IsVertical isRowAt_iff)
open RibbonSkein.OtherBridge (squarePoint)

open scoped Manifold

universe v u

namespace Published2.Links.RibbonLayers

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]

/-- A picture of a ribbon graph in space as an official figure: the normals complete the direction
and the framing of a ribbon to positive frames. -/
def pictureFigure (P : SpacePicture V (Coupon V)) : RibbonGraphB.Figure V :=
  ({z | ∃ d ∈ P.ribbons, ∃ n : EuclideanSpace ℝ (Fin 3),
      0 < Matrix.det (Matrix.of ![(d.direction.2 : EuclideanSpace ℝ (Fin 3)).ofLp,
        (d.framed.2 : EuclideanSpace ℝ (Fin 3)).ofLp, n.ofLp]) ∧
      z = (place d.framed.proj, place d.direction.2, place n, d.colour)},
    (fun c => ((fun q => place (c.1 (squarePoint q))), Arrow.mk c.2.box)) '' P.coupons)

variable {P : SpacePicture V (Coupon V)}

/-- Ribbons framed to the left are flat in the figure. -/
theorem mem_pictureFigure {d : Canon.Skein.RibbonPoint V (𝓡 3) (EuclideanSpace ℝ (Fin 3))}
    (hd : d ∈ P.ribbons) (hl : IsFramedLeft d) :
    (place d.framed.proj, place d.direction.2, ((1, 0, 0) : ℝ × ℝ × ℝ), d.colour) ∈
      (pictureFigure P).1 := by
  refine ⟨d, hd, EuclideanSpace.single 2 1, ?_, ?_⟩
  · have := hl.2
    simp [Matrix.det_fin_three, coord] at this ⊢
    linarith
  · simp [place_apply]

/-- The strands of a picture are strands of its figure. -/
theorem isStrands_iff (hl : ∀ d ∈ P.ribbons, IsFramedLeft d) {n : ℕ} {e : Fin n → TangleEnd V}
    {lo hi : Fin n → ℝ} {γ : Fin n → ℝ → EuclideanSpace ℝ (Fin 3)} :
    Canon.Skein.IsStrands P e lo hi γ ↔
      IsStrands (pictureFigure P) e lo hi fun i h => place (γ i h) := by
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨fun i => place.continuous.comp_continuousOn (h1 i), h2, ?_, fun i y hy => ?_, ?_⟩
    · rintro _ ⟨d, hd, n, -, rfl⟩
      have h : d.framed.proj ∈ P.ribbonSet := ⟨d, hd, rfl⟩
      rw [h3] at h
      obtain ⟨i, y, hy, he⟩ := mem_iUnion.1 h
      exact ⟨i, y, hy, congrArg place he⟩
    · obtain ⟨d, hd, he⟩ : γ i y ∈ P.ribbonSet := h3 ▸ mem_iUnion.2 ⟨i, y, hy, rfl⟩
      exact ⟨_, mem_pictureFigure hd (hl d hd), congrArg place he⟩
    · rintro i y hy _ ⟨d, hd, n, -, rfl⟩ he
      obtain ⟨h5, h6⟩ := (h4 d hd).2 i y hy (place.injective he)
      exact ⟨h5, (cond_iff_outward_mul_pos _ _).1 h6⟩
  · intro h
    refine ⟨fun i => ?_, h.height, ?_, fun d hd => ⟨hl d hd, fun i y hy he => ?_⟩⟩
    · exact (place.symm.continuous.comp_continuousOn (h.continuousOn i)).congr fun y _ =>
        (place.symm_apply_apply _).symm
    · ext p
      constructor
      · rintro ⟨d, hd, rfl⟩
        obtain ⟨i, y, hy, he⟩ := h.exists_eq _ (mem_pictureFigure hd (hl d hd))
        exact mem_iUnion.2 ⟨i, y, hy, place.injective he⟩
      · intro hp
        obtain ⟨i, y, hy, rfl⟩ := mem_iUnion.1 hp
        obtain ⟨_, ⟨d, hd, n, -, rfl⟩, he⟩ := h.exists_mem i y hy
        exact ⟨d, hd, place.injective he⟩
    · obtain ⟨h1, h2⟩ := h.along i y hy _ (mem_pictureFigure hd (hl d hd)) (congrArg place he)
      exact ⟨h1, (cond_iff_outward_mul_pos _ _).2 h2⟩

section Layers

variable (hT : IsRegularCurve (pictureFigure P)) (hl : ∀ d ∈ P.ribbons, IsFramedLeft d) {a b : ℝ}
  (hs : ∀ z ∈ P.points, z 1 ∈ Icc a b)

include hs in
/-- The figure lies in the slab of the picture. -/
theorem height_pictureFigure : ∀ z ∈ (pictureFigure P).1, z.1.2.2 ∈ Icc a b := by
  rintro _ ⟨d, hd, n, -, rfl⟩
  exact hs _ (Or.inl ⟨d, hd, rfl⟩)

include hl in
/-- The ribbons of the figure are flat. -/
theorem flat_pictureFigure : ∀ z ∈ (pictureFigure P).1,
    (z.1, z.2.1, (1, 0, 0), z.2.2.2) ∈ (pictureFigure P).1 := by
  rintro _ ⟨d, hd, n, -, rfl⟩
  exact mem_pictureFigure hd (hl d hd)

include hs in
/-- A figure whose coupons are missed by all planes has no coupon. -/
theorem coupons_eq_empty (h : ∀ t ∈ Icc a b, ∀ κ ∈ (pictureFigure P).2, ∀ q, (κ.1 q).2.2 ≠ t) :
    P.coupons = ∅ := by
  refine eq_empty_of_forall_notMem fun c hc => ?_
  have hp : c.1 (squarePoint ⟨(0, 0), by simp [RibbonGraphB.unitSquare]⟩) ∈ P.points :=
    Or.inr (mem_iUnion₂.2 ⟨c, hc, mem_range_self _⟩)
  exact h _ (hs _ hp) _ ⟨c, hc, rfl⟩ _ rfl

include hT hl hs in
/-- **Vertical layers agree**: for every picture in the slab between two heights whose ribbons are
regular curves with the framing on the left, the official vertical layers are those of the proofs
whose planes at both ends are transverse. -/
theorem isVertical_pictureFigure_iff (hab : a < b) {l : List (TangleEnd V)} :
    IsVertical (pictureFigure P) a b l ↔ Canon.Skein.IsVertical P l a b ∧
      IsTransverseLevel (pictureFigure P) a ∧ IsTransverseLevel (pictureFigure P) b := by
  by_cases hc : P.coupons = ∅
  · rw [RibbonSlices.isVertical_iff hT hab (by simp [pictureFigure, hc]) (height_pictureFigure hs)
      (flat_pictureFigure hl), exists_place_iff, Canon.Skein.IsVertical, and_iff_right hc]
    simp only [isStrands_iff hl]
    rfl
  · exact iff_of_false (fun h => hc (coupons_eq_empty hs fun t ht => (h.2.1 t ht).1.2.1))
      fun h => hc h.1.1

include hs in
/-- Elementary pieces other than coupons have no coupons. -/
theorem coupons_eq_empty_of_rows {c : ℝ} {l m : List (TangleEnd V)}
    (hl : ∀ h ∈ Ico a c, IsRowAt (pictureFigure P) h l)
    (hm : ∀ h ∈ Ioc c b, IsRowAt (pictureFigure P) h m)
    (hc : ∀ κ ∈ (pictureFigure P).2, ∀ q, (κ.1 q).2.2 ≠ c) : P.coupons = ∅ := by
  refine coupons_eq_empty hs fun t ht => ?_
  rcases lt_trichotomy t c with h | rfl | h
  exacts [(hl t ⟨ht.1, h⟩).1.2.1, hc, (hm t ⟨h, ht.2⟩).1.2.1]

include hT hl hs in
/-- Crossings agree when the planes at both ends are transverse and the ribbons cross
transversely. -/
theorem isPiece_crossing_pictureFigure_iff {x y : TangleEnd V} {o : Bool} :
    IsPiece (pictureFigure P) a b (.crossing x y o) ↔
      Canon.Skein.IsElementary P a b (.crossing x y o) ∧ IsTransverseLevel (pictureFigure P) a ∧
      IsTransverseLevel (pictureFigure P) b ∧ IsTransverse (pictureFigure P) := by
  by_cases hc : P.coupons = ∅
  · rw [RibbonSlices.isPiece_crossing_iff hT (by simp [pictureFigure, hc])
      (height_pictureFigure hs) (flat_pictureFigure hl), exists_place_iff, Canon.Skein.IsElementary,
      and_iff_right hc]
    simp only [isStrands_iff hl]
    cases o <;> rfl
  · refine iff_of_false (fun h => hc ?_) fun h => hc h.1.1
    obtain ⟨-, c, _, -, -, -, h1, h2, rfl, h3, -⟩ := h
    exact coupons_eq_empty_of_rows hs h1 h2 h3

include hT hl hs in
/-- Minima agree when the plane at the upper end is transverse. -/
theorem isPiece_cup_pictureFigure_iff {x : TangleEnd V} :
    IsPiece (pictureFigure P) a b (.cup x.1 x.2) ↔
      Canon.Skein.IsElementary P a b (.cup x) ∧ IsTransverseLevel (pictureFigure P) b := by
  by_cases hc : P.coupons = ∅
  · rw [RibbonSlices.isPiece_cup_iff hT (by simp [pictureFigure, hc])
      (height_pictureFigure hs) (flat_pictureFigure hl), exists_place_iff, Canon.Skein.IsElementary,
      and_iff_right hc]
    simp only [isStrands_iff hl, place.injective.eq_iff]
    rfl
  · refine iff_of_false (fun h => hc ?_) fun h => hc h.1.1
    obtain ⟨-, c, _, -, -, -, h1, h2, rfl, h3, -⟩ := h
    exact coupons_eq_empty_of_rows hs h1 h2 h3

include hT hl hs in
/-- Maxima agree when the plane at the lower end is transverse. -/
theorem isPiece_cap_pictureFigure_iff {x : TangleEnd V} :
    IsPiece (pictureFigure P) a b (.cap x.1 x.2) ↔
      Canon.Skein.IsElementary P a b (.cap x) ∧ IsTransverseLevel (pictureFigure P) a := by
  by_cases hc : P.coupons = ∅
  · rw [RibbonSlices.isPiece_cap_iff hT (by simp [pictureFigure, hc])
      (height_pictureFigure hs) (flat_pictureFigure hl), exists_place_iff, Canon.Skein.IsElementary,
      and_iff_right hc]
    simp only [isStrands_iff hl, place.injective.eq_iff]
    rfl
  · refine iff_of_false (fun h => hc ?_) fun h => hc h.1.1
    obtain ⟨-, c, _, -, -, -, h1, h2, rfl, h3, -⟩ := h
    exact coupons_eq_empty_of_rows hs h1 h2 h3

end Layers

/-- The coupons of a picture are flat rectangles, and the ribbons reach them exactly at their
places, with the colours and directions there, from below or from above. -/
structure HasFlatCoupons (P : SpacePicture V (Coupon V)) : Prop where
  injOn : InjOn Prod.fst P.coupons
  flat : ∀ k ∈ P.coupons, ∃ c r h, 0 < r ∧ 0 < h ∧ ∀ q, k.1 q = flatCoupon c r h q
  exists_port : ∀ k ∈ P.coupons, ∀ q, k.1 q ∈ P.ribbonSet → ∃ p : k.2.Port, q.1 = k.2.portPoint p
  along : ∀ k ∈ P.coupons, ∀ q p, q.1 = k.2.portPoint p → ∀ d ∈ P.ribbons, d.framed.proj = k.1 q →
    d.colour = (k.2.portEnd p).1 ∧ 0 < RibbonGraphB.outward (k.2.portEnd p).2 * coord 1 d.direction
  leg : ∀ k ∈ P.coupons, ∀ q p, q.1 = k.2.portPoint p → ∀ N ∈ 𝓝 (k.1 q),
    ∀ᶠ y in p.elim (fun _ => 𝓝[<] k.1 q 1) fun _ => 𝓝[>] k.1 q 1, ∃ z ∈ P.ribbonSet, z ∈ N ∧ z 1 = y

/-- The coordinates of a flat coupon. -/
theorem place_flatCoupon (c : EuclideanSpace ℝ (Fin 3)) (r h : ℝ) (q : ℝ × ℝ) :
    place (flatCoupon c r h q) = (c 2, c 0 + r * q.1, c 1 + h * q.2) := by
  simp [place_apply, flatCoupon]

/-- The places of a coupon lie on ribbons. -/
theorem HasFlatCoupons.mem (hP : HasFlatCoupons P) (hc : IsClosed P.ribbonSet)
    {k : (Icc (0 : ℝ × ℝ) 1 → EuclideanSpace ℝ (Fin 3)) × Canon.CouponLabel V (Coupon V)}
    (hk : k ∈ P.coupons) {q : Icc (0 : ℝ × ℝ) 1} {p : k.2.Port} (hq : q.1 = k.2.portPoint p) :
    k.1 q ∈ P.ribbonSet := by
  refine hc.closure_subset (mem_closure_iff_nhds.2 fun N hN => ?_)
  have h := hP.leg k hk q p hq N hN
  rcases p with i | i <;> simp only [Sum.elim_inl, Sum.elim_inr] at h <;>
    obtain ⟨y, z, hz, hzN, -⟩ := h.exists <;> exact ⟨z, hzN, hz⟩

/-- Without its coupons a figure has the same ribbons. -/
private def ribbons (T : RibbonGraphB.Figure V) : RibbonGraphB.Figure V :=
  (T.1, ∅)

section Coupons

variable (hT : IsRegularCurve (pictureFigure P)) (hl : ∀ d ∈ P.ribbons, IsFramedLeft d) {a b : ℝ}
  (hs : ∀ z ∈ P.points, z 1 ∈ Icc a b) (hP : HasFlatCoupons P)

include hT hl in
/-- The points of the ribbons of a picture are a closed set. -/
theorem isClosed_ribbonSet : IsClosed P.ribbonSet := by
  have h : P.ribbonSet = place ⁻¹' (Prod.fst '' (pictureFigure P).1) := by
    ext p
    constructor
    · rintro ⟨d, hd, rfl⟩
      exact ⟨_, mem_pictureFigure hd (hl d hd), rfl⟩
    · rintro ⟨_, ⟨d, hd, n, -, rfl⟩, he⟩
      exact ⟨d, hd, place.injective he⟩
  rw [h]
  exact hT.isCompact.isClosed.preimage place.continuous

include hT hl hP in
/-- The places on one side of a coupon are the row of a plane that meets the ribbons only there. -/
private theorem isRowOf_places
    {k : (Icc (0 : ℝ × ℝ) 1 → EuclideanSpace ℝ (Fin 3)) × Canon.CouponLabel V (Coupon V)}
    (hk : k ∈ P.coupons) {w : List (TangleEnd V)} {f : Fin w.length → k.2.Port}
    {q : Fin w.length → Icc (0 : ℝ × ℝ) 1} (hq : ∀ i, (q i).1 = k.2.portPoint (f i))
    (hf : ∀ i, k.2.portEnd (f i) = w.get i) (hlt : StrictMono fun i => (k.2.portPoint (f i)).1)
    {t : ℝ} (ht : ∀ i, k.1 (q i) 1 = t)
    (hex : ∀ d ∈ P.ribbons, d.framed.proj 1 = t → ∃ i, k.1 (q i) = d.framed.proj) :
    IsRowOf (ribbons (pictureFigure P)) t w fun i => place (k.1 (q i)) := by
  obtain ⟨c, r, h, hr, -, hk1⟩ := hP.flat k hk
  refine ⟨ht, fun i j hij => ?_, fun i => ?_, ?_, ?_⟩
  · simp only [hk1, place_flatCoupon, hq, add_lt_add_iff_left, mul_lt_mul_iff_right₀ hr]
    exact hlt hij
  · obtain ⟨d, hd, he⟩ := hP.mem (isClosed_ribbonSet hT hl) hk (hq i)
    exact ⟨_, mem_pictureFigure hd (hl d hd), congrArg place he⟩
  · rintro _ ⟨d, hd, n, -, rfl⟩ he
    obtain ⟨i, hi⟩ := hex d hd he
    exact ⟨i, congrArg place hi⟩
  · rintro _ ⟨d, hd, n, -, rfl⟩ i he
    rw [← hf]
    exact hP.along k hk (q i) (f i) (hq i) d hd (place.injective he)

omit [MonoidalCategory V] [RightRigidCategory V] in
/-- A row stays a row when the coupons are removed. -/
private theorem isRowAt_ribbons {T : RibbonGraphB.Figure V} {t : ℝ} {w : List (TangleEnd V)}
    (h : IsRowAt T t w) : IsRowAt (ribbons T) t w :=
  h.congr (fun _ _ => Iff.rfl) (by simp [ribbons])

/-- The row of places on one side of a coupon increases. -/
theorem strictMono_place (n : ℕ) :
    StrictMono fun i : Fin n => ((i : ℕ) + 1 : ℝ) / (n + 1) :=
  fun i j hij => by
    have : (i : ℝ) < j := by exact_mod_cast hij
    exact div_lt_div_of_pos_right (by linarith) (by positivity)

/-- A point of a coupon as a point of the unit square. -/
def couponPoint (q : Icc (0 : ℝ × ℝ) 1) : RibbonGraphB.unitSquare :=
  ⟨q.1, ⟨q.2.1.1, q.2.2.1⟩, q.2.1.2, q.2.2.2⟩

/-- A coupon is determined by its rows and its colour. -/
private theorem label_eq {k : Canon.CouponLabel V (Coupon V)} {l m : List (TangleEnd V)}
    {f : Coupon V l m} (hl : l = k.bottom) (hm : m = k.top) (h : Arrow.mk k.box = Arrow.mk f) :
    k = ⟨l, m, f⟩ := by
  obtain ⟨s, t, g⟩ := k
  change l = s at hl
  change m = t at hm
  subst hl hm
  obtain rfl : g = f := Arrow.mk_injective _ _ h
  rfl

include hT hl hs hP in
/-- An official coupon is one of the proofs. -/
theorem isElementary_coupon_of_isPiece {l m : List (TangleEnd V)} {f : Coupon V l m}
    (H : IsPiece (pictureFigure P) a b (.coupon f)) :
    Canon.Skein.IsElementary P a b (.coupon f) := by
  have hT₀ : IsRegularCurve (ribbons (pictureFigure P)) :=
    ⟨hT.isCompact, hT.tangent, hT.oriented, hT.coherent⟩
  obtain ⟨-, c, d, hac, -, hdb, hlow, hupp, hcd, κ, ⟨k, hk, hkκ⟩, huniq, hbase, -, -, hin⟩ := H
  obtain ⟨rfl, harrow⟩ := Prod.mk.inj hkκ
  obtain ⟨c₀, r, h, hr, hh, hk1⟩ := hP.flat k hk
  have hheight (q) : k.1 q 1 = c₀ 1 + h * q.1.2 :=
    congrArg (fun x => x.2.2) ((congrArg place (hk1 q)).trans (place_flatCoupon c₀ r h q))
  obtain rfl : c₀ 1 = c := by
    have := (hbase (couponPoint ⟨(0, 0), le_rfl, zero_le_one⟩)).1 rfl
    exact (by simp [hheight] : c₀ 1 = k.1 ⟨(0, 0), le_rfl, zero_le_one⟩ 1).trans this
  obtain rfl : c₀ 1 + h = d := by
    have := (hbase (couponPoint ⟨(1, 1), zero_le_one, le_rfl⟩)).2 rfl
    exact (by simp [hheight] : c₀ 1 + h = k.1 ⟨(1, 1), zero_le_one, le_rfl⟩ 1).trans this
  have hone : P.coupons = {k} := by
    refine eq_singleton_iff_unique_mem.2 ⟨hk, fun k' hk' => hP.injOn hk' hk ?_⟩
    set q₀ : Icc (0 : ℝ × ℝ) 1 := ⟨(0, 0), le_rfl, zero_le_one⟩
    have ht := hs (k'.1 q₀) (Or.inr (mem_iUnion₂.2 ⟨k', hk', mem_range_self _⟩))
    rcases lt_or_ge (k'.1 q₀ 1) (c₀ 1) with h1 | h1
    · exact absurd rfl ((hlow _ ⟨ht.1, h1⟩).1.2.1 _ ⟨k', hk', rfl⟩ (couponPoint q₀))
    rcases lt_or_ge (c₀ 1 + h) (k'.1 q₀ 1) with h2 | h2
    · exact absurd rfl ((hupp _ ⟨h2, ht.2⟩).1.2.1 _ ⟨k', hk', rfl⟩ (couponPoint q₀))
    have := huniq _ ⟨k', hk', rfl⟩ ⟨couponPoint q₀, h1, h2⟩
    funext q
    exact place.injective (congrFun (Prod.mk.inj this).1 (couponPoint q))
  have hport : ∀ d ∈ P.ribbons, d.framed.proj 1 ∈ Icc (c₀ 1) (c₀ 1 + h) → ∃ (p : k.2.Port) (hp : _),
      k.1 ⟨k.2.portPoint p, hp⟩ = d.framed.proj := by
    intro d hd hh
    obtain ⟨q, hq⟩ := hin _ (mem_pictureFigure hd (hl d hd)) hh
    have hq' := place.injective hq
    obtain ⟨p, hp⟩ := hP.exists_port k hk (squarePoint q) (hq' ▸ ⟨d, hd, rfl⟩)
    exact ⟨p, hp ▸ (squarePoint q).2, (congrArg k.1 (Subtype.ext hp.symm)).trans hq'⟩
  -- the places on both sides are rows
  have hlow₀ : IsRowOf (ribbons (pictureFigure P)) (c₀ 1) k.2.bottom fun i =>
      place (k.1 ⟨k.2.portPoint (.inl i), k.2.portPoint_mem _⟩) := by
    refine isRowOf_places hT hl hP hk (f := Sum.inl) (fun _ => rfl) (fun _ => rfl)
      (strictMono_place _) (fun i => ?_) fun d hd hdt => ?_
    · simp [hheight, Canon.CouponLabel.portPoint]
    · obtain ⟨p | p, hp, he⟩ := hport d hd (hdt ▸ ⟨le_rfl, by linarith⟩)
      · exact ⟨p, he⟩
      · rw [← he, hheight] at hdt
        simp [Canon.CouponLabel.portPoint, hh.ne'] at hdt
  have hupp₀ : IsRowOf (ribbons (pictureFigure P)) (c₀ 1 + h) k.2.top fun i =>
      place (k.1 ⟨k.2.portPoint (.inr i), k.2.portPoint_mem _⟩) := by
    refine isRowOf_places hT hl hP hk (f := Sum.inr) (fun _ => rfl) (fun _ => rfl)
      (strictMono_place _) (fun i => ?_) fun d hd hdt => ?_
    · simp [hheight, Canon.CouponLabel.portPoint]
    · obtain ⟨p | p, hp, he⟩ := hport d hd (hdt ▸ ⟨by linarith, le_rfl⟩)
      · rw [← he, hheight] at hdt
        exact absurd (by simpa [Canon.CouponLabel.portPoint] using hdt) hh.ne'
      · exact ⟨p, he⟩
  have e1 : l = k.2.bottom := by
    refine hT₀.row_eq (F := 𝓝[<] c₀ 1) nhdsWithin_le_nhds ?_
      (isRowAt_iff.2 ⟨by simp [ribbons], _, hlow₀⟩) fun z hz hzh N hN => ?_
    · filter_upwards [Ico_mem_nhdsLT hac] with y hy
      exact isRowAt_ribbons (hlow y hy)
    · obtain ⟨i, hi⟩ := hlow₀.exists_eq z hz hzh
      have := hP.leg k hk _ (.inl i) rfl (place ⁻¹' N)
        (place.continuous.continuousAt.preimage_mem_nhds (hi ▸ hN))
      rw [Sum.elim_inl, show k.1 _ 1 = c₀ 1 from hlow₀.height i] at this
      exact this.mono fun y ⟨_, ⟨d, hd, rfl⟩, hpN, hpy⟩ =>
        ⟨_, mem_pictureFigure hd (hl d hd), hpN, hpy⟩
  have e2 : m = k.2.top := by
    refine hT₀.row_eq (F := 𝓝[>] (c₀ 1 + h)) nhdsWithin_le_nhds ?_
      (isRowAt_iff.2 ⟨by simp [ribbons], _, hupp₀⟩) fun z hz hzh N hN => ?_
    · filter_upwards [Ioc_mem_nhdsGT hdb] with y hy
      exact isRowAt_ribbons (hupp y hy)
    · obtain ⟨i, hi⟩ := hupp₀.exists_eq z hz hzh
      have := hP.leg k hk _ (.inr i) rfl (place ⁻¹' N)
        (place.continuous.continuousAt.preimage_mem_nhds (hi ▸ hN))
      rw [Sum.elim_inr, show k.1 _ 1 = c₀ 1 + h from hupp₀.height i] at this
      exact this.mono fun y ⟨_, ⟨d, hd, rfl⟩, hpN, hpy⟩ =>
        ⟨_, mem_pictureFigure hd (hl d hd), hpN, hpy⟩
  obtain ⟨k, label⟩ := k
  obtain rfl : label = ⟨l, m, f⟩ := label_eq e1 e2 harrow
  obtain ⟨γ, hγ, hγ'⟩ := hT₀.exists_strands (J := Icc a (c₀ 1)) (w := l) (by simp) fun y hy => by
    rcases hy.2.lt_or_eq with hy' | rfl
    exacts [isRowAt_ribbons (hlow y ⟨hy.1, hy'⟩), isRowAt_iff.2 ⟨by simp [ribbons], _, hlow₀⟩]
  obtain ⟨δ, hδ, hδ'⟩ := hT₀.exists_strands (J := Icc (c₀ 1 + h) b) (w := m) (by simp)
    fun y hy => by
      rcases hy.1.lt_or_eq with hy' | rfl
      exacts [isRowAt_ribbons (hupp y ⟨hy', hy.2⟩), isRowAt_iff.2 ⟨by simp [ribbons], _, hupp₀⟩]
  have hγc := (hγ' (c₀ 1) ⟨hac.le, le_rfl⟩).unique hlow₀
  have hδc := (hδ' (c₀ 1 + h) ⟨le_rfl, hdb.le⟩).unique hupp₀
  refine ⟨c₀, r, h, Fin.append (fun i y => place.symm (γ i y)) fun j y => place.symm (δ j y), hr,
    hh, hac, hdb, ?_, (isStrands_iff hl).2 ⟨?_, ?_, ?_, ?_, ?_⟩, fun i => ?_, fun j => ?_,
    fun i i' hi y hy => ?_, fun j j' hj y hy => ?_⟩
  · rw [hone]
    exact congrArg (fun x => {(x, _)}) (funext hk1)
  all_goals try refine Fin.addCases (fun i => ?_) fun j => ?_
  all_goals try simp only [Fin.append_left, Fin.append_right, place.apply_symm_apply]
  · exact hγ i
  · exact hδ j
  · exact fun y hy => (hγ' y hy).height i
  · exact fun y hy => (hδ' y hy).height j
  · intro z hz
    have ht := height_pictureFigure hs z hz
    rcases le_or_gt z.1.2.2 (c₀ 1) with h1 | h1
    · obtain ⟨i, hi⟩ := (hγ' _ ⟨ht.1, h1⟩).exists_eq z hz rfl
      exact ⟨Fin.castAdd _ i, _, by simpa using ⟨ht.1, h1⟩, by simpa using hi⟩
    rcases le_or_gt (c₀ 1 + h) z.1.2.2 with h2 | h2
    · obtain ⟨j, hj⟩ := (hδ' _ ⟨h2, ht.2⟩).exists_eq z hz rfl
      exact ⟨Fin.natAdd _ j, _, by simpa using ⟨h2, ht.2⟩, by simpa using hj⟩
    · obtain ⟨d, hd, n, hn, rfl⟩ := hz
      obtain ⟨p, hp, he⟩ := hport d hd ⟨h1.le, h2.le⟩
      change c₀ 1 < d.framed.proj 1 at h1
      change d.framed.proj 1 < c₀ 1 + h at h2
      rw [← he, hheight] at h1 h2
      rcases p with p | p <;> simp [Canon.CouponLabel.portPoint] at h1 h2
  · exact fun y hy => (hγ' y hy).exists_mem i
  · exact fun y hy => (hδ' y hy).exists_mem j
  · exact fun y hy z hz => (hγ' y (Ioo_subset_Icc_self hy)).along z hz i
  · exact fun y hy z hz => (hδ' y (Ioo_subset_Icc_self hy)).along z hz j
  · exact place.toEquiv.symm_apply_eq.2 ((congrFun hγc i).trans (congrArg place (hk1 _)))
  · exact place.toEquiv.symm_apply_eq.2 ((congrFun hδc j).trans (congrArg place (hk1 _)))
  · exact (hγ' y hy).strictMono hi
  · exact (hδ' y hy).strictMono hj

include hT hl in
/-- A coupon of the proofs between transverse planes is an official one. -/
theorem isPiece_of_isElementary_coupon {l m : List (TangleEnd V)} {f : Coupon V l m}
    (H : Canon.Skein.IsElementary P a b (.coupon f)) (ha : IsTransverseLevel (pictureFigure P) a)
    (hb : IsTransverseLevel (pictureFigure P) b) : IsPiece (pictureFigure P) a b (.coupon f) := by
  obtain ⟨c, r, h, γ, hr, hh, hac, hdb, hcoup, hγ, hp1, hp2, hord1, hord2⟩ := H
  rw [isStrands_iff hl] at hγ
  have hcoup' : (pictureFigure P).2 =
      {(fun q => place (flatCoupon c r h (squarePoint q)), Arrow.mk f)} := by
    rw [pictureFigure, hcoup, image_singleton]
  have hcd : c 1 < c 1 + h := by linarith
  have hq (q : RibbonGraphB.unitSquare) : place (flatCoupon c r h (squarePoint q)) =
      (c 2, c 0 + r * q.1.1, c 1 + h * q.1.2) := place_flatCoupon c r h _
  have hq1 (q : RibbonGraphB.unitSquare) : c 1 ≤ c 1 + h * q.1.2 ∧ c 1 + h * q.1.2 ≤ c 1 + h :=
    ⟨by nlinarith [q.2.2.1], by nlinarith [q.2.2.2]⟩
  refine ⟨fun z hz _ => flat_pictureFigure hl z hz, c 1, c 1 + h, hac, hcd.le, hdb, fun y hy => ?_,
    fun y hy => ?_, hcd, _, by rw [hcoup']; rfl, fun k hk _ => by rwa [hcoup'] at hk,
    fun q => ⟨fun h0 => ?_, fun h0 => ?_⟩, fun q q' => ?_, fun q q' h1 h2 => ?_, fun z hz hzh => ?_⟩
  · refine hγ.isRowAt (f := Fin.castAdd _) hT (by simp) ?_ (fun i => by simpa using hac)
      (fun i => ⟨by simpa using ⟨hy.1, hy.2.le⟩, by simp⟩) (Fin.addCases (fun i _ => ⟨i, rfl⟩)
        fun j hj => ?_) fun i i' hi => hord1 i i' hi y ⟨hy.1, hy.2.le⟩
    · rcases hy.1.eq_or_lt with rfl | hy'
      · exact ha
      refine hγ.isTransverseLevel ?_ (Fin.addCases (fun i _ => by simpa using ⟨hy', hy.2⟩)
        fun j hj => ?_)
      · rw [hcoup']
        rintro _ rfl q he
        replace he := (congrArg (fun x => x.2.2) (hq q)).symm.trans he
        exact ((hq1 q).1.trans_eq he).not_gt hy.2
      · simp only [Fin.append_right] at hj
        exact absurd hj.1 (by linarith [hy.2])
    · simp only [Fin.append_right] at hj
      exact absurd hj.1 (by linarith [hy.2])
  · refine hγ.isRowAt (f := Fin.natAdd _) hT (by simp) ?_ (fun i => by simpa using hdb)
      (fun i => ⟨by simpa using ⟨hy.1.le, hy.2⟩, by simp⟩) (Fin.addCases (fun i hi => ?_)
        fun j _ => ⟨j, rfl⟩) fun j j' hj => hord2 j j' hj y ⟨hy.1.le, hy.2⟩
    · rcases hy.2.eq_or_lt with rfl | hy'
      · exact hb
      refine hγ.isTransverseLevel ?_ (Fin.addCases (fun i hi => ?_)
        fun j _ => by simpa using ⟨hy.1, hy'⟩)
      · rw [hcoup']
        rintro _ rfl q he
        replace he := (congrArg (fun x => x.2.2) (hq q)).symm.trans he
        exact (he.symm.trans_le (hq1 q).2).not_gt hy.1
      · simp only [Fin.append_left] at hi
        exact absurd hi.2 (by linarith [hy.1])
    · simp only [Fin.append_left] at hi
      exact absurd hi.2 (by linarith [hy.1])
  · simp [hq, h0]
  · simp [hq, h0]
  · simp [hq, hh]
  · simpa [hq, hr] using h2
  · obtain ⟨i, y, hy, he⟩ := hγ.exists_eq z hz
    have hyz : z.1.2.2 = y := by rw [← he, hγ.height i y hy]
    rw [hyz] at hzh
    revert hy he
    refine Fin.addCases (fun i hy he => ?_) (fun j hy he => ?_) i
    · simp only [Fin.append_left] at hy
      obtain rfl : y = c 1 := le_antisymm hy.2 hzh.1
      refine ⟨couponPoint ⟨_, Canon.CouponLabel.portPoint_mem ⟨l, m, f⟩ (.inl i)⟩, ?_⟩
      exact (congrArg place (hp1 i)).symm.trans he
    · simp only [Fin.append_right] at hy
      obtain rfl : y = c 1 + h := le_antisymm hzh.2 hy.1
      refine ⟨couponPoint ⟨_, Canon.CouponLabel.portPoint_mem ⟨l, m, f⟩ (.inr j)⟩, ?_⟩
      exact (congrArg place (hp2 j)).symm.trans he

end Coupons

/-- The picture lies between the heights `a` and `b`, its ribbons are regular curves with the
framing on the left, and its coupons are flat. -/
structure IsFlatPicture (P : SpacePicture V (Coupon V)) (a b : ℝ) : Prop where
  isRegularCurve : IsRegularCurve (pictureFigure P)
  isFramedLeft : ∀ d ∈ P.ribbons, IsFramedLeft d
  height_mem : ∀ z ∈ P.points, z 1 ∈ Icc a b
  hasFlatCoupons : HasFlatCoupons P

/-- **Elementary pieces agree in general position**: in flat pictures the official crossings,
minima, maxima and coupons are those of the proofs whose planes at both ends are transverse and
whose ribbons cross transversely. -/
theorem IsFlatPicture.isPiece_iff {a b : ℝ} (hP : IsFlatPicture P a b)
    {g : Canon.SlicedTangle.Generator V (Coupon V)} :
    IsPiece (pictureFigure P) a b (piece g) ↔ Canon.Skein.IsElementary P a b g ∧
      IsTransverseLevel (pictureFigure P) a ∧ IsTransverseLevel (pictureFigure P) b ∧
      IsTransverse (pictureFigure P) := by
  obtain ⟨hT, hl, hs, hP⟩ := hP
  constructor
  · intro H
    refine ⟨?_, ?_, ?_, H.isTransverse hT (height_pictureFigure hs)⟩
    · cases g with
      | crossing x y o => exact ((isPiece_crossing_pictureFigure_iff hT hl hs).1 H).1
      | cup x => exact ((isPiece_cup_pictureFigure_iff hT hl hs).1 H).1
      | cap x => exact ((isPiece_cap_pictureFigure_iff hT hl hs).1 H).1
      | coupon f => exact isElementary_coupon_of_isPiece hT hl hs hP H
    · obtain ⟨-, c, d, hac, -, -, hlow, -⟩ := H
      exact (hlow a ⟨le_rfl, hac⟩).isTransverseLevel
    · obtain ⟨-, c, d, -, -, hdb, -, hupp, -⟩ := H
      exact (hupp b ⟨hdb, le_rfl⟩).isTransverseLevel
  · rintro ⟨H, ha, hb, ht⟩
    cases g with
    | crossing x y o => exact (isPiece_crossing_pictureFigure_iff hT hl hs).2 ⟨H, ha, hb, ht⟩
    | cup x => exact (isPiece_cup_pictureFigure_iff hT hl hs).2 ⟨H, hb⟩
    | cap x => exact (isPiece_cap_pictureFigure_iff hT hl hs).2 ⟨H, ha⟩
    | coupon f => exact isPiece_of_isElementary_coupon hT hl H ha hb

end Published2.Links.RibbonLayers
