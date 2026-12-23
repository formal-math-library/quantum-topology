/-
Coupons in the windows of disks.
-/
import Canon.Lemmas.Kirby.DiskValue.Core
import Canon.Lemmas.FurtherNotions.KirbyCable.Cabling

/-!
# Coupons in windows

A ribbon diagram of strands has windows, in which the strands are vertical.  In each window a coupon
is put in, which has any colour.  If the colours are rings, the new diagram is one with rings in
place of the disks of the windows.

## Main definitions

* `Kirby.DiskValue.couponed`: a figure with coupons in windows.

## Main results

* `Kirby.DiskValue.exists_couponed`: it is the figure of a diagram.
* `Kirby.DiskValue.IsRinged.exists_couponed`: rings in place of disks may be taken as such coupons.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB
open FurtherNotions FurtherNotions.CubeReplace ShortProofs.SurgeryHQFT
open scoped ContDiff Topology

universe w v u

noncomputable section

namespace Kirby.DiskValue

variable {V : Type u} [Category.{v} V]

section Window

variable {V' : Type*} [Category V'] {T : Figure V} {T' : Figure V'} {Δ : Set (ℝ × ℝ × ℝ)}
  {Ω : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {X : Boundary V} {X' : Boundary V'}

/-- The disk lies in its window. -/
theorem IsWindow.subset_image (h : IsWindow T Δ Ω X) : Δ ⊆ Ω '' Icc 0 1 := by
  obtain ⟨r, hr, rfl, -⟩ := h.disk
  exact image_mono fun x hx => openCube_subset_Icc (mem_openCube_of_disk hr hx.1 hx.2)

/-- The middle of a window lies in the disk. -/
theorem IsWindow.middle_mem (h : IsWindow T Δ Ω X) : Ω middle ∈ Δ := by
  obtain ⟨r, hr, rfl, -⟩ := h.disk
  exact ⟨_, ⟨by norm_num [middle]; positivity, rfl⟩, rfl⟩

/-- A window for another figure. -/
theorem IsWindow.of_meetsIn (h : IsWindow T Δ Ω X) (hX : X'.IsCentred)
    (hT : MeetsIn T' Ω X'.cylinder) (hXX : ∀ a ∈ X'.pts, ∃ b ∈ X.pts, b.1 = a.1) :
    IsWindow T' Δ Ω X' := by
  obtain ⟨r, hr, hΔ, hXr⟩ := h.disk
  refine ⟨h.contDiff, h.injOn, h.mem_openCube, h.det_pos, h.level, hX, hT, r, hr, hΔ,
    fun a ha => ?_⟩
  obtain ⟨b, hb, e⟩ := hXX a ha
  rw [← e]
  exact hXr b hb

end Window

/-- The square of the coupon in a window, with the margin `δ` on the left and on the right. -/
def slot (δ : ℝ) (q : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (1 / 2, δ + q.1 * (1 - δ - δ), 1 / 3 + q.2 * (2 / 3 - 1 / 3))

/-- The part of the cube between the bases of the coupon. -/
def slab : Set (ℝ × ℝ × ℝ) :=
  {x ∈ Icc 0 1 | x.2.2 ∈ Ioo (1 / 3) (2 / 3)}

/-- In the cube with a straight coupon the ribbons are vertical, without their parts between the
bases of the coupon. -/
theorem straightFigure_fst {X : Boundary V} (hX : X.IsCentred) {lo hi s₀ s₁ : ℝ} (h₀ : 0 ≤ s₀)
    (h : s₀ ≤ s₁) (h₁ : s₁ ≤ 1) (a : Arrow V) :
    (straightFigure X X lo hi s₀ s₁ a).1 = {z ∈ X.cylinder.1 | z.1.2.2 ∉ Ioo s₀ s₁} := by
  have hd : ∀ y t : ℝ, deriv (fun z : ℝ => ((1 / 2 : ℝ), y, z)) t = (0, 0, 1) := fun y t =>
    ((hasDerivAt_const t _).prodMk ((hasDerivAt_const t _).prodMk (hasDerivAt_id t))).deriv
  ext z
  simp only [straightFigure, iSup_bool_eq, if_true, Bool.false_eq_true, if_false, curveFigureOn,
    Prod.fst_sup, Prod.fst_iSup, Set.sup_eq_union, Set.iSup_eq_iUnion, union_empty, mem_union,
    mem_iUnion, mem_ofPred_eq, hd]
  have key : ∀ j (x b e t : ℝ), (((1 / 2 : ℝ), (X.pointList.get j).1.2, t),
      (x * outward (X.pointList.get j).2.2.2) • ((0 : ℝ), (0 : ℝ), (1 : ℝ)),
      b • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) + e • ((0 : ℝ), (0 : ℝ), (1 : ℝ)),
        (X.pointList.get j).2.2.1) = (((X.pointList.get j).1.1, (X.pointList.get j).1.2, t),
      (0, 0, x * outward (X.pointList.get j).2.2.2), (b * (X.pointList.get j).2.1.1,
        b * (X.pointList.get j).2.1.2, e), (X.pointList.get j).2.2.1) := fun j x b e t => by
    obtain ⟨h2, h3⟩ := hX _ (X.get_pointList_mem j)
    rw [h2, h3]
    simp
  constructor
  · rintro (⟨j, t, ht, x, hx, b, hb, e, rfl⟩ | ⟨j, t, ht, x, hx, b, hb, e, rfl⟩)
    · exact ⟨⟨_, X.get_pointList_mem j, t, ⟨(h₀.trans h).trans ht.1, ht.2⟩, x, hx, b, hb, e,
        key ..⟩, fun ht' => absurd ht'.2 (not_lt.2 ht.1)⟩
    · exact ⟨⟨_, X.get_pointList_mem j, t, ⟨ht.1, ht.2.trans (h.trans h₁)⟩, x, hx, b, hb, e,
        key ..⟩, fun ht' => absurd ht'.1 (not_lt.2 ht.2)⟩
  · rintro ⟨⟨a, ha, t, ht, x, hx, y, hy, w, rfl⟩, h2⟩
    obtain ⟨j, rfl⟩ := List.get_of_mem (X.mem_pointList.2 ha)
    by_cases h3 : s₁ ≤ t
    · exact Or.inl ⟨j, t, ⟨h3, ht.2⟩, x, hx, y, hy, w, (key ..).symm⟩
    · exact Or.inr ⟨j, t, ⟨ht.1, not_lt.1 fun h4 => h2 ⟨h4, not_le.1 h3⟩⟩, x, hx, y, hy, w,
        (key ..).symm⟩

section Figure

variable {ι : Type*} {T : Figure V} {Δ : ι → Set (ℝ × ℝ × ℝ)} {Ω : ι → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
  {X : ι → Boundary V} (δ : ℝ) (f : ι → Arrow V)

variable (T Ω) in
/-- The figure `T` with a coupon in each window `Ω i`, which has the colour `f i`. -/
def couponed : Figure V :=
  ({z ∈ T.1 | z.1 ∉ ⋃ i, Ω i '' slab},
    range fun i => (unitSquare.domRestrict (Ω i ∘ slot δ), f i))

variable {δ f} in
/-- A figure with coupons depends on the ribbons of the figure only. -/
theorem couponed_congr {T' : Figure V} (h : T.1 = T'.1) :
    couponed T Ω δ f = couponed T' Ω δ f := by
  rw [couponed, h, couponed]

/-- The figure with coupons in its windows consists of the figure outside the windows and of
straight coupons in them. -/
theorem outside_sup_eq_couponed (h : ∀ i, IsWindow T (Δ i) (Ω i) (X i)) (hT : T.2 = ∅)
    (hdisj : Pairwise fun i j => Disjoint (Ω i '' Icc 0 1) (Ω j '' Icc 0 1)) :
    outside (⋃ i, Ω i '' Icc 0 1) T ⊔
      ⨆ i, (straightFigure (X i) (X i) δ (1 - δ) (1 / 3) (2 / 3) (f i)).map (Ω i) =
        couponed T Ω δ f := by
  have hs : slab ⊆ Icc 0 1 := sep_subset ..
  have hcyl : ∀ i, ∀ y ∈ (X i).cylinder.1, y.1 ∈ Icc (0 : ℝ × ℝ × ℝ) 1 := by
    rintro i _ ⟨a, ha, t, ht, -, -, -, -, -, rfl⟩
    have h1 := (X i).mem_openSquare a ha
    exact ⟨⟨h1.1.1.le, h1.2.1.le, ht.1⟩, ⟨h1.1.2.le, h1.2.2.le, ht.2⟩⟩
  refine Prod.ext (Set.ext fun z => ?_) ?_
  · simp only [Prod.fst_sup, Prod.fst_iSup, Set.sup_eq_union, Set.iSup_eq_iUnion, mem_union,
      mem_iUnion, Figure.map, straightFigure_fst (h _).isCentred (show (0 : ℝ) ≤ 1 / 3 by norm_num)
        (show (1 / 3 : ℝ) ≤ 2 / 3 by norm_num) (show (2 / 3 : ℝ) ≤ 1 by norm_num)]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨i, y, ⟨hy, hy'⟩, rfl⟩)
      · exact ⟨h1, fun h3 => h2 (iUnion_mono (fun i => image_mono hs) h3)⟩
      · have h1 := (h i).meetsIn.1.ge ⟨y, hy, rfl⟩
        refine ⟨h1.1, fun h2 => ?_⟩
        obtain ⟨k, x, hx, hxy⟩ := mem_iUnion.1 h2
        by_cases hk : k = i
        · subst hk
          obtain rfl := (h k).injOn (hs hx) (hcyl k y hy) hxy
          exact hy' hx.2
        · exact disjoint_left.1 (hdisj hk) ⟨x, hs hx, hxy⟩ ⟨y.1, hcyl i y hy, rfl⟩
    · rintro ⟨h1, h2⟩
      by_cases h3 : z.1 ∈ ⋃ i, Ω i '' Icc 0 1
      · obtain ⟨i, h4⟩ := mem_iUnion.1 h3
        obtain ⟨y, hy, rfl⟩ := (h i).meetsIn.1.le ⟨h1, h4⟩
        exact Or.inr ⟨i, y, ⟨hy, fun h5 => h2 (mem_iUnion.2 ⟨i, y.1, ⟨hcyl i y hy, h5⟩, rfl⟩)⟩, rfl⟩
      · exact Or.inl ⟨h1, h3⟩
  · have h1 : (outside (⋃ i, Ω i '' Icc 0 1) T).2 = ∅ := by
      simp [outside, hT]
    simp only [Prod.snd_sup, Prod.snd_iSup, h1, Set.sup_eq_union, empty_union, Set.iSup_eq_iUnion]
    refine Eq.trans (iUnion_congr fun i => ?_) (iUnion_singleton_eq_range _)
    simp only [straightFigure, Figure.map, Prod.snd_sup, Prod.snd_iSup, curveFigureOn_snd,
      Set.sup_eq_union, Set.iSup_eq_iUnion, iUnion_empty, empty_union, image_singleton]
    rfl

end Figure

/-- There is a margin for the coupons in finitely many windows. -/
theorem exists_margin {V ι : Type*} [Finite ι] (X : ι → Boundary V) : ∃ δ ∈ Ioo (0 : ℝ) (1 / 2),
    ∀ i, ∀ a ∈ (X i).pts, a.1.2 ∈ Ioo δ (1 - δ) := by
  have h : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ i, ∀ a ∈ (X i).pts, a.1.2 ∈ Ioo δ (1 - δ) := by
    refine Filter.eventually_all.2 fun i =>
      (Filter.eventually_all_finite (X i).finite).2 fun a ha => ?_
    have h1 := ((X i).mem_openSquare a ha).2
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds h1.1),
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (sub_pos.2 h1.2))] with δ h2 h3
    exact ⟨h2, by linarith [mem_Iio.1 h3]⟩
  obtain ⟨δ, h1, h2⟩ := (h.and (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2))).exists
  exact ⟨δ, h2, h1⟩

variable [MonoidalCategory V] [RightRigidCategory V] {A B : Boundary V}

/-- The coupons of a diagram stand upright in a window. -/
theorem IsWindow.upward {T : Figure V} {Δ : Set (ℝ × ℝ × ℝ)} {Ω : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    {X Y Y' : Boundary V} (h : IsWindow T Δ Ω X) (F : Diagram Y Y') (c : Fin F.graph.coupons)
    {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    0 < (fderiv ℝ (fun q => Ω (F.plaque c q)) q (0, 1)).2.2 := by
  obtain ⟨a, r, hr, h1⟩ := h.level
  have h2 := (F.plaque_contDiff c).differentiable (by simp)
  rw [fderiv_height (f := fun q => Ω (F.plaque c q)) (g := F.plaque c)
    (((h.contDiff.differentiable (by simp)).comp h2) q) (h2 q) (.of_forall fun _ => h1 _)]
  exact mul_pos hr (F.plaque_upward c q hq)

section Coupons

variable [Preadditive V] [MonoidalPreadditive V] [BraidedCategory V] {θ : 𝟭 V ≅ 𝟭 V}
  (hθ : TensorCat.IsRibbon θ) {ι : Type*} {D : Diagram A B}
  {Δ : ι → Set (ℝ × ℝ × ℝ)} {Ω : ι → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {X : ι → Boundary V} {δ : ℝ}

/-- The straight coupons in the windows. -/
theorem exists_straight (hX : ∀ i, (X i).IsCentred) (hδ : δ ∈ Ioo (0 : ℝ) (1 / 2))
    (hXδ : ∀ i, ∀ a ∈ (X i).pts, a.1.2 ∈ Ioo δ (1 - δ)) (f : ∀ i, (X i).evalObj ⟶ (X i).evalObj) :
    ∃ F : ∀ i, Diagram (X i) (X i), ∀ i, (F i).presentedVal hθ (hX i) (hX i) = f i ∧
      (F i).figure = straightFigure (X i) (X i) δ (1 - δ) (1 / 3) (2 / 3) (Arrow.mk (f i)) := by
  choose F hF hF' using fun i => exists_straightCoupon hθ (hX i) (hX i) hδ.1
    (by linarith [hδ.2] : δ < 1 - δ) (by linarith [hδ.1]) (hXδ i) (hXδ i)
    (by norm_num : (0 : ℝ) < 1 / 3) (by norm_num : (1 / 3 : ℝ) < 2 / 3) (by norm_num) (f i)
  exact ⟨F, fun i => ⟨hF i, hF' i⟩⟩

variable [Finite ι] (h : ∀ i, IsWindow D.figure (Δ i) (Ω i) (X i)) (h0 : D.figure.2 = ∅)
  (hdisj : Pairwise fun i j => Disjoint (Ω i '' Icc 0 1) (Ω j '' Icc 0 1))
  (hδ : δ ∈ Ioo (0 : ℝ) (1 / 2)) (hXδ : ∀ i, ∀ a ∈ (X i).pts, a.1.2 ∈ Ioo δ (1 - δ))
include hθ h h0 hdisj hδ hXδ

/-- **Coupons may be put into windows.** -/
theorem exists_couponed (hA : A.IsCentred) (hB : B.IsCentred)
    (f : ∀ i, (X i).evalObj ⟶ (X i).evalObj) :
    ∃ R : Diagram A B, R.figure = couponed D.figure Ω δ fun i => Arrow.mk (f i) := by
  have hX := fun i => (h i).isCentred
  obtain ⟨F, hF⟩ := exists_straight hθ hX hδ hXδ f
  obtain ⟨R, hR, -⟩ := exists_contents_replaced hθ (fun i => (h i).contDiff) (fun i => (h i).injOn)
    (fun i => (h i).mem_openCube) (fun i => (h i).det_pos) hdisj hA hB hX hX D
    (fun i => (X i).cylinderDiagram) F (fun i => (X i).figure_cylinderDiagram ▸ (h i).meetsIn)
    fun i c q hq => (h i).upward (F i) c hq
  refine ⟨R, hR.trans ?_⟩
  simp only [fun i => (hF i).2]
  exact outside_sup_eq_couponed δ _ h h0 hdisj

end Coupons

section Rings

open KirbyPlug KirbyPlug.Enlargement KirbyValue Kirby.KirbyTangleCat

attribute [local instance] KirbyValue.rightRigidCategory strandPairing

variable {E : Enlargement.{w} kirbyRings} {A B : Boundary E.Obj} {D R : Diagram A B}

/-- Rings in place of disks may be taken as straight coupons in the windows. -/
theorem IsRinged.exists_couponed {𝒟 : Set (Set (ℝ × ℝ × ℝ))} (h : IsRinged D R 𝒟)
    (hA : A.IsCentred) (hB : B.IsCentred) :
    ∃ (n : ℕ) (Δ : Fin n → Set (ℝ × ℝ × ℝ)) (Ω : Fin n → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ)
      (X : Fin n → Boundary E.Obj) (R' : Diagram A B), ∃ δ ∈ Ioo (0 : ℝ) (1 / 2), 𝒟 = range Δ ∧
      (Pairwise fun i j => Disjoint (Ω i '' Icc 0 1) (Ω j '' Icc 0 1)) ∧
      (∀ i, IsWindow D.figure (Δ i) (Ω i) (X i)) ∧ (∀ i, ∀ a ∈ (X i).pts, a.1.2 ∈ Ioo δ (1 - δ)) ∧
      R'.figure = couponed D.figure Ω δ (fun i => Arrow.mk (E.rings.ring (X i).evalObj)) ∧
      R'.presentedVal (E.isRibbon_twistIso isRibbon_twist) hA hB =
        R.presentedVal (E.isRibbon_twistIso isRibbon_twist) hA hB := by
  obtain ⟨h0, -, n, Δ, Ω, X, F, h𝒟, hdisj, hout, hF⟩ := h
  choose hin hw hv using hF
  obtain ⟨δ, hδ, hXδ⟩ := exists_margin X
  obtain ⟨G, hG⟩ := exists_straight (E.isRibbon_twistIso isRibbon_twist) (fun i => (hw i).isCentred)
    hδ hXδ fun i => E.rings.ring (X i).evalObj
  obtain ⟨R', hR', hv'⟩ := exists_replaced_all (E.isRibbon_twistIso isRibbon_twist)
    (fun i => (hw i).contDiff) (fun i => (hw i).injOn) (fun i => (hw i).mem_openCube)
    (fun i => (hw i).det_pos) hdisj hA hB (fun i => (hw i).isCentred) (fun i => (hw i).isCentred) R
    F G hin (fun i c q hq => (hw i).upward (G i) c hq) fun i => (hv i).trans (hG i).1.symm
  refine ⟨n, Δ, Ω, X, R', δ, hδ, h𝒟, hdisj, hw, hXδ, hR'.trans ?_, hv'⟩
  simp only [fun i => (hG i).2, hout]
  exact outside_sup_eq_couponed δ _ hw ((Diagram.coupons_eq_zero_iff_figure D).1 h0) hdisj

/-- A diagram with straight coupons in the windows, which have the colours of rings, has rings in
place of the disks. -/
theorem isRinged_of_couponed {ι : Type*} [Finite ι] {Δ : ι → Set (ℝ × ℝ × ℝ)}
    {Ω : ι → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {X : ι → Boundary E.Obj} {δ : ℝ} (h0 : D.graph.coupons = 0)
    (hD : IsColoured ⟨strand⟩ D) (h : ∀ i, IsWindow D.figure (Δ i) (Ω i) (X i))
    (hdisj : Pairwise fun i j => Disjoint (Ω i '' Icc 0 1) (Ω j '' Icc 0 1))
    (hδ : δ ∈ Ioo (0 : ℝ) (1 / 2)) (hXδ : ∀ i, ∀ a ∈ (X i).pts, a.1.2 ∈ Ioo δ (1 - δ))
    (hR : R.figure = couponed D.figure Ω δ fun i => Arrow.mk (E.rings.ring (X i).evalObj)) :
    IsRinged D R (range Δ) := by
  have h0' := (Diagram.coupons_eq_zero_iff_figure D).1 h0
  obtain ⟨F, hF⟩ := exists_straight (E.isRibbon_twistIso isRibbon_twist) (fun i => (h i).isCentred)
    hδ hXδ fun i => E.rings.ring (X i).evalObj
  have hc : ∀ i, KirbyCable.InCube (F i).figure := fun i =>
    ⟨fun z hz => by
      obtain ⟨r, s, hs, -, -, -, -, -, rfl⟩ := hz
      exact Data.strand_mem_Icc _ r hs, fun w hw => by
      obtain ⟨c, rfl⟩ := hw
      rintro _ ⟨q, rfl⟩
      exact openCube_subset_Icc ((F i).plaque_mem_openCube c q q.2)⟩
  rw [← outside_sup_eq_couponed δ _ h h0' hdisj] at hR
  simp only [← fun i => (hF i).2] at hR
  let e := Finite.equivFin ι
  refine ⟨h0, hD, Nat.card ι, Δ ∘ e.symm, Ω ∘ e.symm, fun i => X (e.symm i), fun i => F (e.symm i),
    (e.symm.surjective.range_comp Δ).symm, fun i j hij => hdisj (e.symm.injective.ne hij), ?_,
    fun i => ⟨?_, h _, (hF _).1⟩⟩
  · rw [show ⋃ i, (Ω ∘ e.symm) i '' Icc 0 1 = ⋃ i, Ω i '' Icc 0 1 from
      e.symm.surjective.iUnion_comp fun i => Ω i '' Icc 0 1, hR]
    exact KirbyCable.outside_outside_sup hc
  · rw [hR]
    exact KirbyCable.meetsIn_outside_sup hdisj hc _

end Rings

end Kirby.DiskValue

end
