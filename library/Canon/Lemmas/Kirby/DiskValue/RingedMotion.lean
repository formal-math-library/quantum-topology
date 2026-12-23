/-
Motions of diagrams with rings in place of disks.
-/
import Canon.Lemmas.Kirby.DiskValue.RingLevel
import Canon.Lemmas.ShortProofs.SurgeryHQFT.Bridge.Closed.CouponLevel

/-!
# Motions of tangles with disks

A diagram of strands with disks is carried to another one by a motion of the cube, which keeps the
upper sides of the disks.  With rings in place of the disks both diagrams have the same value.

## Main results

* `Kirby.DiskValue.IsRinged.presentedVal_eq`: the values.
-/

open CategoryTheory MonoidalCategory Set Filter RibbonGraphB TangleB Manifold
open Kirby.KirbyTangleCat FurtherNotions FurtherNotions.KirbyPlug FurtherNotions.KirbyPlug.Enlargement
open FurtherNotions.CubeReplace FurtherNotions.KirbyValue
open ShortProofs.SurgeryHQFT (straightFigure exists_straightCoupon)
open scoped ContDiff Topology

universe w v u

noncomputable section

namespace Kirby.DiskValue

section Figures

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- A diagram that replaces what a figure is in a cube. -/
theorem meetsIn_outside_sup {A B : Boundary C} (T : Figure C) (F : Diagram A B)
    (Φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) :
    MeetsIn (outside (Φ '' Icc 0 1) T ⊔ F.figure.map Φ) Φ F.figure := by
  constructor
  · refine Set.ext fun z => ⟨?_, fun hz => ⟨Or.inr hz, (map_subset F Φ).1 z hz⟩⟩
    rintro ⟨hz | hz, h⟩
    exacts [absurd h hz.2, hz]
  · refine Set.ext fun w => ⟨?_, fun hw => ⟨Or.inr hw, ?_⟩⟩
    · rintro ⟨hw | hw, h⟩
      exacts [absurd h (not_nonempty_iff_eq_empty.2 hw.2.inter_eq), hw]
    · have h := (map_subset F Φ).2 w hw
      have : (0, 0) ∈ unitSquare := ⟨⟨le_rfl, zero_le_one⟩, le_rfl, zero_le_one⟩
      exact ⟨w.1 ⟨_, this⟩, ⟨_, rfl⟩, h ⟨_, rfl⟩⟩

/-- Outside the cube nothing changes when what a figure is in the cube is replaced. -/
theorem outside_outside_sup {A B : Boundary C} (T : Figure C) (F : Diagram A B)
    (Φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) :
    outside (Φ '' Icc 0 1) (outside (Φ '' Icc 0 1) T ⊔ F.figure.map Φ) =
      outside (Φ '' Icc 0 1) T := by
  rw [outside_sup, outside_outside, union_self]
  refine sup_eq_left.2 ⟨fun z hz => absurd ((map_subset F Φ).1 z hz.1) hz.2, fun w hw => ?_⟩
  have : (0, 0) ∈ unitSquare := ⟨⟨le_rfl, zero_le_one⟩, le_rfl, zero_le_one⟩
  exact absurd ((map_subset F Φ).2 w hw.1 ⟨⟨_, this⟩, rfl⟩) (disjoint_left.1 hw.2 ⟨_, rfl⟩)

end Figures

section Coupon

variable {V : Type u} [Category.{v} V] [Preadditive V] [MonoidalCategory V]
  [MonoidalPreadditive V] [BraidedCategory V] [RightRigidCategory V] {θ : 𝟭 V ≅ 𝟭 V}
  {Y : Boundary V}

/-- A morphism is the value of an upright coupon, which stays upright under every map of the cube
that keeps the upper sides of the horizontal planes. -/
theorem exists_upright_coupon (hθ : TensorCat.IsRibbon θ) (hY : Y.IsCentred)
    (f : Y.evalObj ⟶ Y.evalObj) : ∃ F : Diagram Y Y, F.presentedVal hθ hY hY = f ∧
      ∀ Φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ, Differentiable ℝ Φ →
        (∀ x ∈ Icc (0 : ℝ × ℝ × ℝ) 1, 0 < (fderiv ℝ Φ x (0, 0, 1)).2.2) →
        ∀ c, ∀ q ∈ unitSquare, 0 < (fderiv ℝ (fun q => Φ (F.plaque c q)) q (0, 1)).2.2 := by
  obtain ⟨e, he, hey⟩ : ∃ e ∈ Ioo (0 : ℝ) (1 / 2), ∀ a ∈ Y.pts, a.1.2 ∈ Ioo e (1 - e) := by
    have h1 : ∀ a ∈ Y.pts, ∀ᶠ e in 𝓝[>] (0 : ℝ), a.1.2 ∈ Ioo e (1 - e) := fun a ha => by
      have h2 := (Y.mem_openSquare a ha).2
      exact ((eventually_lt_nhds h2.1).and (eventually_lt_nhds (sub_pos.2 h2.2))).filter_mono
        nhdsWithin_le_nhds |>.mono fun e he => ⟨he.1, by linarith [he.2]⟩
    obtain ⟨e, he, he'⟩ := ((eventually_all_finite Y.finite).2 h1 |>.and
      (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num))).exists
    exact ⟨e, he', he⟩
  obtain ⟨F, hF, hfig⟩ := exists_straightCoupon hθ hY hY he.1 (by linarith [he.2])
    (by linarith [he.1]) hey hey (s₀ := 1 / 4) (s₁ := 3 / 4) (by norm_num) (by norm_num)
    (by norm_num) f
  refine ⟨F, hF, fun Φ hΦ hup c q hq => ?_⟩
  set κ : ℝ × ℝ → ℝ × ℝ × ℝ := fun z =>
    (1 / 2, e + z.1 * (1 - e - e), 1 / 4 + z.2 * (3 / 4 - 1 / 4))
    with hκ
  have hκF : ∀ q ∈ unitSquare, F.plaque c q = κ q := fun q hq => by
    have h : (unitSquare.domRestrict (F.plaque c), Arrow.mk (F.colouring.coupon c)) ∈
        F.figure.2 := ⟨c, rfl⟩
    rw [hfig] at h
    simp only [straightFigure, Prod.snd_sup, Prod.snd_iSup, curveFigureOn_snd, sup_eq_union,
      iSup_eq_iUnion, iUnion_empty, empty_union] at h
    exact congrFun (congrArg Prod.fst h) ⟨q, hq⟩
  have hU : UniqueDiffWithinAt ℝ unitSquare q :=
    (UniqueDiffOn.prod uniqueDiffOn_Icc_zero_one uniqueDiffOn_Icc_zero_one) _ hq
  have hκd : HasFDerivAt κ (((0 : ℝ × ℝ →L[ℝ] ℝ)).prod
      (((1 - e - e) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        ((3 / 4 - 1 / 4 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ))) q :=
    (hasFDerivAt_const _ _).prodMk (((hasFDerivAt_fst.mul_const _).const_add _).prodMk
      ((hasFDerivAt_snd.mul_const _).const_add _))
  have h1 := (F.plaque_contDiff c).differentiable (by simp) q
  have h2 := fderivWithin_congr (𝕜 := ℝ) (f₁ := Φ ∘ F.plaque c) (f := Φ ∘ κ) (s := unitSquare)
    (x := q) (fun y hy => congrArg Φ (hκF y hy)) (congrArg Φ (hκF q hq))
  rw [((hΦ _).comp q h1).fderivWithin hU, ((hΦ _).comp q hκd.differentiableAt).fderivWithin hU,
    fderiv_comp q (hΦ _) hκd.differentiableAt, hκd.fderiv] at h2
  show 0 < (fderiv ℝ (Φ ∘ F.plaque c) q (0, 1)).2.2
  rw [h2]
  have h3 : κ q ∈ Icc (0 : ℝ × ℝ × ℝ) 1 := by
    rw [← hκF q hq]
    exact openCube_subset_Icc (F.plaque_mem_openCube c q hq)
  have h4 := hup _ h3
  have h5 : (((0 : ℝ × ℝ →L[ℝ] ℝ)).prod (((1 - e - e) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      ((3 / 4 - 1 / 4 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ))) ((0 : ℝ), (1 : ℝ)) =
      (1 / 2 : ℝ) • ((0 : ℝ), (0 : ℝ), (1 : ℝ)) := by
    simp
    norm_num
  rw [ContinuousLinearMap.comp_apply, h5, map_smul]
  exact mul_pos (by norm_num) h4

end Coupon

attribute [local instance] KirbyValue.rightRigidCategory strandPairing

variable {E : Enlargement.{w} kirbyRings} {X Y : Boundary E.Obj}

/-- **A ring in the middle plane.**  The diagram `T` has the value of the row `X`, and it meets the
middle plane only in a cube, where it is a row of vertical strands.  With a ring round these strands
it has the value of the ring round the strands `X`. -/
theorem exists_ring_of_plane (hX : X.IsCentred) (hY : Y.IsCentred) {Φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hΦ : ContDiff ℝ ∞ Φ) (hinj : InjOn Φ (Icc 0 1))
    (hmem : ∀ x ∈ Icc (0 : ℝ × ℝ × ℝ) 1, Φ x ∈ openCube)
    (hdet : ∀ x ∈ Icc (0 : ℝ × ℝ × ℝ) 1,
      0 < det3 (fderiv ℝ Φ x (1, 0, 0)) (fderiv ℝ Φ x (0, 1, 0)) (fderiv ℝ Φ x (0, 0, 1)))
    (hplane : ∀ᶠ x in 𝓝ˢ (Icc (0 : ℝ × ℝ × ℝ) 1), (Φ x).2.2 = 1 / 2 ↔ x.2.2 = 1 / 2)
    (hup : 0 < (fderiv ℝ Φ middle (0, 0, 1)).2.2) {T : Diagram X X} (hT : T.figure.2 = ∅)
    (h1 : T.presentedVal (E.isRibbon_twistIso isRibbon_twist) hX hX = 𝟙 _)
    (hin : MeetsIn T.figure Φ Y.cylinder)
    (hoff : ∀ z ∈ T.figure.1, z.1.2.2 = 1 / 2 → z.1 ∈ Φ '' openCube) {F : Diagram Y Y}
    (hF : F.presentedVal (E.isRibbon_twistIso isRibbon_twist) hY hY = E.rings.ring Y.evalObj)
    (hFup : ∀ c, ∀ q ∈ unitSquare, 0 < (fderiv ℝ (fun q => Φ (F.plaque c q)) q (0, 1)).2.2) :
    ∃ C : Diagram X X, C.figure = outside (Φ '' Icc 0 1) T.figure ⊔ F.figure.map Φ ∧
      C.presentedVal (E.isRibbon_twistIso isRibbon_twist) hX hX = E.rings.ring X.evalObj := by
  obtain ⟨C, hC⟩ := exists_replaced hΦ hinj hmem hdet T Y.cylinderDiagram F (by
    rwa [Boundary.figure_cylinderDiagram]) hFup
  replace hC : C.figure = outside (Φ '' Icc 0 1) T.figure ⊔ F.figure.map Φ := hC
  refine ⟨C, hC, ?_⟩
  rw [presentedVal_eq_ring_comp hX hX hY hΦ hinj hmem hdet hplane hup hT hin hoff
    (hC ▸ outside_outside_sup _ _ _) (hC ▸ meetsIn_outside_sup _ _ _) hF, h1, Category.comp_id]

/-- **A ring in the core of a window** of a row of strands has the value of the ring round the
row. -/
theorem IsCore.exists_ring {T : Figure E.Obj} {Δ : Set (ℝ × ℝ × ℝ)}
    {Ω Φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hΦ : IsCore T Ω X Φ Y) (hΩ : IsWindow T Δ Ω X)
    {F : Diagram Y Y} (hF : F.presentedVal (E.isRibbon_twistIso isRibbon_twist) hΦ.isCentred
      hΦ.isCentred = E.rings.ring Y.evalObj)
    (hFup : ∀ c, ∀ q ∈ unitSquare, 0 < (fderiv ℝ (fun q => Φ (F.plaque c q)) q (0, 1)).2.2) :
    ∃ C : Diagram X X, C.figure.map Ω = outside (Φ '' Icc 0 1) (X.cylinder.map Ω) ⊔
        F.figure.map Φ ∧
      C.presentedVal (E.isRibbon_twistIso isRibbon_twist) hΩ.isCentred hΩ.isCentred =
        E.rings.ring X.evalObj := by
  obtain ⟨Θ, hΘ, hleft, hright⟩ := exists_inverse hΩ.contDiff hΩ.injOn hΩ.mem_openCube hΩ.det_pos
  obtain ⟨l, r, hr, hlr⟩ := hΩ.level
  have hΩd := hΩ.contDiff.differentiable (by simp)
  have hΦd := hΦ.contDiff.differentiable (by simp)
  have hΘd := hΘ.differentiable (by simp)
  have hΨd : Differentiable ℝ (Θ ∘ Φ) := hΘd.comp hΦd
  -- the core, read in the window
  have hback : ∀ x ∈ Icc (0 : ℝ × ℝ × ℝ) 1, ∀ᶠ z in 𝓝 x, Ω (Θ (Φ z)) = Φ z := fun x hx => by
    obtain ⟨y, hy, hxy⟩ := hΦ.mem x hx
    have h := hright y (openCube_subset_Icc hy)
    rw [hxy] at h
    exact hΦ.contDiff.continuous.continuousAt.eventually h
  have hmem : ∀ x ∈ Icc (0 : ℝ × ℝ × ℝ) 1, (Θ ∘ Φ) x ∈ openCube := fun x hx => by
    obtain ⟨y, hy, hxy⟩ := hΦ.mem x hx
    rw [Function.comp_apply, ← hxy, (hleft y (openCube_subset_Icc hy)).self_of_nhds]
    exact hy
  have hheight : ∀ x ∈ Icc (0 : ℝ × ℝ × ℝ) 1, ∀ᶠ z in 𝓝 x,
      (Φ z).2.2 = l + r * ((Θ ∘ Φ) z).2.2 := fun x hx => by
    filter_upwards [hback x hx] with z hz
    rw [← hz, hlr]
    rfl
  have hinj : InjOn (Θ ∘ Φ) (Icc 0 1) := fun x hx y hy h => hΦ.injOn hx hy (by
    rw [← (hback x hx).self_of_nhds, ← (hback y hy).self_of_nhds]
    exact congrArg Ω h)
  have hdet : ∀ x ∈ Icc (0 : ℝ × ℝ × ℝ) 1, 0 < det3 (fderiv ℝ (Θ ∘ Φ) x (1, 0, 0))
      (fderiv ℝ (Θ ∘ Φ) x (0, 1, 0)) (fderiv ℝ (Θ ∘ Φ) x (0, 0, 1)) := fun x hx => by
    have h1 := hΦ.det_pos x hx
    have h2 : fderiv ℝ Φ x = (fderiv ℝ Ω ((Θ ∘ Φ) x)).comp (fderiv ℝ (Θ ∘ Φ) x) := by
      rw [← fderiv_comp x (hΩd _) (hΨd _)]
      exact (EventuallyEq.fderiv_eq (hback x hx)).symm
    rw [h2] at h1
    simp only [ContinuousLinearMap.comp_apply] at h1
    rw [det3_map] at h1
    exact (mul_pos_iff_of_pos_left (hΩ.det_pos _ (openCube_subset_Icc (hmem x hx)))).1 h1
  have hplane : ∀ᶠ x in 𝓝ˢ (Icc (0 : ℝ × ℝ × ℝ) 1), ((Θ ∘ Φ) x).2.2 = 1 / 2 ↔ x.2.2 = 1 / 2 := by
    filter_upwards [eventually_nhdsSet_iff_forall.2 hheight, hΦ.level] with x h1 h2
    rw [← h2, h1, hlr]
    refine ⟨fun h => by rw [h]; rfl, fun h => ?_⟩
    exact mul_left_cancel₀ hr.ne' (add_left_cancel h)
  have hup : 0 < (fderiv ℝ (Θ ∘ Φ) middle (0, 0, 1)).2.2 := by
    have h := hΦ.up
    rw [fderiv_height (hΦd _) (hΨd _) (hheight _ middle_mem)] at h
    exact (mul_pos_iff_of_pos_left hr).1 h
  have hcyl : (∀ z ∈ X.cylinder.1, z.1 ∈ Icc (0 : ℝ × ℝ × ℝ) 1) ∧
      ∀ w ∈ X.cylinder.2, ∀ q, w.1 q ∈ Icc (0 : ℝ × ℝ × ℝ) 1 := by
    rw [← Boundary.figure_cylinderDiagram]
    exact X.cylinderDiagram.mem_Icc_of_mem_figure
  have hin : MeetsIn X.cylinder (Θ ∘ Φ) Y.cylinder :=
    hΩ.meetsIn.inner hΩd hΦd hΘd hΦ.meetsIn (by
      rintro _ ⟨x, hx, rfl⟩
      exact image_mono openCube_subset_Icc (hΦ.mem x hx)) hleft hcyl
  obtain ⟨C, hC, hCv⟩ := exists_ring_of_plane hΩ.isCentred hΦ.isCentred (hΘ.comp hΦ.contDiff) hinj
    hmem hdet hplane hup (T := X.cylinderDiagram) (by
      rw [Boundary.figure_cylinderDiagram]
      rfl) ((isCentredEvaluation_presentedVal _).vertical hΩ.isCentred
      (Boundary.isVertical_cylinderDiagram _)) (by rwa [Boundary.figure_cylinderDiagram]) (by
      rw [Boundary.figure_cylinderDiagram]
      rintro _ ⟨a, ha, t, ht, x, hx, y, hy, w, rfl⟩ h
      obtain rfl : t = 1 / 2 := h
      obtain ⟨y, hy, hya⟩ := hΦ.row a ha
      refine ⟨y, hy, ?_⟩
      rw [Function.comp_apply, hya]
      have h1 := X.mem_openSquare a ha
      exact (hleft _ (openCube_subset_Icc ⟨h1, by norm_num⟩)).self_of_nhds) hF (by
      intro c q hq
      have h1 := hFup c q hq
      have h2 := (F.plaque_contDiff c).differentiable (by simp)
      have h3 := openCube_subset_Icc (F.plaque_mem_openCube c q hq)
      rw [fderiv_height (f := fun q => Φ (F.plaque c q)) (g := fun q => (Θ ∘ Φ) (F.plaque c q))
        ((hΦd.comp h2) q) ((hΨd.comp h2) q)
          (((F.plaque_contDiff c).continuous.continuousAt).eventually
          (hheight _ h3))] at h1
      exact (mul_pos_iff_of_pos_left hr).1 h1)
  refine ⟨C, ?_, hCv⟩
  have himage : Ω '' ((Θ ∘ Φ) '' Icc 0 1) = Φ '' Icc 0 1 := by
    rw [image_image]
    exact image_congr fun x hx => (hback x hx).self_of_nhds
  have hK : (Θ ∘ Φ) '' Icc 0 1 ⊆ Icc 0 1 :=
    image_subset_iff.2 fun x hx => openCube_subset_Icc (hmem x hx)
  rw [hC, Boundary.figure_cylinderDiagram, Figure.map_sup, Figure.map_map hΨd hΩd,
    ← outside_map hΩ.injOn hK hcyl, himage]
  refine congrArg _ (Figure.map_congr (fun z hz => hback _ (F.mem_Icc_of_mem_figure.1 z hz))
    fun w hw q => (hback _ (F.mem_Icc_of_mem_figure.2 w hw q)).self_of_nhds)

variable {A B : Boundary E.Obj}

/-- The rings in the windows may be put into their cores. -/
theorem exists_ringed_cores (hA : A.IsCentred) (hB : B.IsCentred) {D R : Diagram A B} {n : ℕ}
    {Δ : Fin n → Set (ℝ × ℝ × ℝ)} {Ω Φ : Fin n → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    {X Y : Fin n → Boundary E.Obj} {F : ∀ i, Diagram (X i) (X i)} {G : ∀ i, Diagram (Y i) (Y i)}
    (hD : D.graph.coupons = 0)
    (hdisj : Pairwise fun i j => Disjoint (Ω i '' Icc 0 1) (Ω j '' Icc 0 1))
    (hout : outside (⋃ i, Ω i '' Icc 0 1) R.figure = outside (⋃ i, Ω i '' Icc 0 1) D.figure)
    (hR : ∀ i, MeetsIn R.figure (Ω i) (F i).figure)
    (hΩ : ∀ i, IsWindow D.figure (Δ i) (Ω i) (X i))
    (hF : ∀ i, (F i).presentedVal (E.isRibbon_twistIso isRibbon_twist) (hΩ i).isCentred
      (hΩ i).isCentred = E.rings.ring (X i).evalObj)
    (hΦ : ∀ i, IsCore D.figure (Ω i) (X i) (Φ i) (Y i))
    (hG : ∀ i, (G i).presentedVal (E.isRibbon_twistIso isRibbon_twist) (hΦ i).isCentred
      (hΦ i).isCentred = E.rings.ring (Y i).evalObj)
    (hGup : ∀ i c, ∀ q ∈ unitSquare, 0 < (fderiv ℝ (fun q => Φ i ((G i).plaque c q)) q (0, 1)).2.2)
      :
    ∃ R' : Diagram A B,
      R'.figure = outside (⋃ i, Φ i '' Icc 0 1) D.figure ⊔ ⨆ i, (G i).figure.map (Φ i) ∧
        R'.presentedVal (E.isRibbon_twistIso isRibbon_twist) hA hB =
          R.presentedVal (E.isRibbon_twistIso isRibbon_twist) hA hB := by
  choose C hC hCv using fun i => (hΦ i).exists_ring (hΩ i) (hG i) (hGup i)
  obtain ⟨R', hR', hv⟩ := exists_replaced_all (E.isRibbon_twistIso isRibbon_twist)
    (fun i => (hΩ i).contDiff) (fun i => (hΩ i).injOn) (fun i => (hΩ i).mem_openCube)
    (fun i => (hΩ i).det_pos) hdisj hA hB (fun i => (hΩ i).isCentred) (fun i => (hΩ i).isCentred)
    R F C hR (fun i c q hq => by
      obtain ⟨l, r, hr, hlr⟩ := (hΩ i).level
      have h2 := ((C i).plaque_contDiff c).differentiable (by simp)
      rw [fderiv_height (f := fun q => Ω i ((C i).plaque c q)) (g := (C i).plaque c)
        ((((hΩ i).contDiff.differentiable (by simp)).comp h2) q) (h2 q)
        (Eventually.of_forall fun p => hlr _)]
      exact mul_pos hr ((C i).plaque_upward c q hq)) fun i => (hF i).trans (hCv i).symm
  refine ⟨R', ?_, hv⟩
  have hD2 : D.figure.2 = ∅ := by
    refine range_eq_empty_iff.2 ⟨fun c => ?_⟩
    rw [hD] at c
    exact c.elim0
  have hsub : ∀ i, Φ i '' Icc 0 1 ⊆ Ω i '' Icc 0 1 := by
    rintro i _ ⟨x, hx, rfl⟩
    exact image_mono openCube_subset_Icc ((hΦ i).mem x hx)
  rw [hR', hout]
  simp only [hC, iSup_sup_eq, ← sup_assoc]
  congr 1
  refine Prod.ext (Set.ext fun z => ?_) ?_
  · simp only [Prod.fst_sup, Prod.fst_iSup, sup_eq_union, iSup_eq_iUnion, mem_union, mem_iUnion]
    constructor
    · rintro (⟨hz, hz'⟩ | ⟨i, hz, hz'⟩)
      · exact ⟨hz, fun h => hz' (iUnion_mono hsub h)⟩
      · have h := (hΩ i).meetsIn.1.ge hz
        refine ⟨h.1, fun h' => ?_⟩
        obtain ⟨j, hj⟩ := mem_iUnion.1 h'
        by_cases hij : i = j
        · exact hz' (hij ▸ hj)
        · exact disjoint_left.1 (hdisj hij) h.2 (hsub j hj)
    · rintro ⟨hz, hz'⟩
      by_cases h : z.1 ∈ ⋃ i, Ω i '' Icc 0 1
      · obtain ⟨i, hi⟩ := mem_iUnion.1 h
        exact Or.inr ⟨i, (hΩ i).meetsIn.1.le ⟨hz, hi⟩, fun h' => hz' (mem_iUnion.2 ⟨i, h'⟩)⟩
      · exact Or.inl ⟨hz, h⟩
  · have h : ∀ (K : Set (ℝ × ℝ × ℝ)) (T : Figure E.Obj), T.2 = ∅ → (outside K T).2 = ∅ :=
      fun K T hT => eq_empty_of_forall_notMem fun w hw => (hT ▸ hw.1 : w ∈ (∅ : Set _))
    have h' : ∀ i, (outside (Φ i '' Icc 0 1) ((X i).cylinder.map (Ω i))).2 = ∅ := fun i =>
      h _ _ (image_empty _)
    simp only [Prod.snd_sup, Prod.snd_iSup, h _ _ hD2, h', iSup_eq_iUnion, iUnion_empty, sup_idem]

/-- Different disks have different windows. -/
theorem injective_of_isWindow {V : Type u} [Category.{v} V] {ι : Type*} {T : Figure V}
    {Δ : ι → Set (ℝ × ℝ × ℝ)} {Ω : ι → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {X : ι → Boundary V}
    (hdisj : Pairwise fun i j => Disjoint (Ω i '' Icc 0 1) (Ω j '' Icc 0 1))
    (hΩ : ∀ i, IsWindow T (Δ i) (Ω i) (X i)) : Function.Injective Δ := fun i j hij => by
  by_contra hne
  obtain ⟨r, hr, hΔ, -⟩ := (hΩ i).disk
  obtain ⟨r', hr', hΔ', -⟩ := (hΩ j).disk
  have h1 : Ω i middle ∈ Δ i := by
    rw [hΔ]
    exact mem_image_of_mem _ ⟨by simp [middle, sq_nonneg], rfl⟩
  rw [hij, hΔ'] at h1
  obtain ⟨x, hx, hxi⟩ := h1
  exact disjoint_left.1 (hdisj hne) ⟨middle, middle_mem, rfl⟩
    ⟨x, openCube_subset_Icc (mem_openCube_of_disk hr' hx.1 hx.2), hxi⟩

/-- **The value of a ringed diagram does not change under motions** that keep the upper sides of the
disks. -/
theorem IsRinged.presentedVal_eq (hA : A.IsCentred) (hB : B.IsCentred) {D R D' R' : Diagram A B}
    {𝒟 : Set (Set (ℝ × ℝ × ℝ))} {G : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (h : IsRinged D R 𝒟)
    (h' : IsRinged D' R' ((G 1 '' ·) '' 𝒟)) (hG : IsSupportedFamily openCube G)
    (hD' : D'.figure = D.figure.map (G 1))
    (hup : ∀ Δ ∈ 𝒟, ∀ p ∈ Δ, 0 < (fderiv ℝ (G 1) p (0, 0, 1)).2.2) :
    R'.presentedVal (E.isRibbon_twistIso isRibbon_twist) hA hB =
      R.presentedVal (E.isRibbon_twistIso isRibbon_twist) hA hB := by
  obtain ⟨hc, -, n, Δ, Ω, X, F, rfl, hdisj, hout, hF⟩ := h
  obtain ⟨hc', -, n', Δ', Ω', X', F', h𝒟, hdisj', hout', hF'⟩ := h'
  choose hR hΩ hv using hF
  choose hR' hΩ' hv' using hF'
  have hgi : Function.Injective (G 1) := (hG.bijective 1).1
  have hgd : Differentiable ℝ (G 1) := (hG.contDiff 1).differentiable (by simp)
  have hdet : ∀ t p, 0 < det3 (fderiv ℝ (G t) p (1, 0, 0)) (fderiv ℝ (G t) p (0, 1, 0))
      (fderiv ℝ (G t) p (0, 0, 1)) := fun t p => by
    rw [det3_eq_det]
    exact hG.det_fderiv_pos t p
  -- the numbering of the disks
  have h1 : ∀ i, ∃ j, Δ' j = G 1 '' Δ i := fun i => h𝒟.le ⟨_, ⟨i, rfl⟩, rfl⟩
  choose σ hσ using h1
  have hσi : Function.Injective σ := fun i j hij => injective_of_isWindow hdisj hΩ
    (hgi.image_injective ((hσ i).symm.trans ((congrArg Δ' hij).trans (hσ j))))
  have hσs : Function.Surjective σ := fun j => by
    obtain ⟨_, ⟨i, rfl⟩, hi⟩ := h𝒟.ge ⟨j, rfl⟩
    exact ⟨i, injective_of_isWindow hdisj' hΩ' ((hσ i).trans hi)⟩
  -- rings in the cores of the windows
  choose Φ Y hΦ hΦ' hpos using fun i => exists_core (hΩ i) (Ω' := Ω' (σ i)) (X' := X' (σ i))
    (by rw [← hD', ← hσ i]; exact hΩ' (σ i)) (hG.contDiff 1) hgi (hdet 1) (hup _ ⟨i, rfl⟩)
  rw [← hD'] at hΦ'
  choose U hU hUup using fun i => exists_upright_coupon (E.isRibbon_twistIso isRibbon_twist)
    (hΦ i).isCentred (E.rings.ring (Y i).evalObj)
  have hΦd : ∀ i, Differentiable ℝ (Φ i) := fun i => (hΦ i).contDiff.differentiable (by simp)
  obtain ⟨R₁, hR₁, hv₁⟩ := exists_ringed_cores hA hB hc hdisj hout hR hΩ hv hΦ hU fun i =>
    hUup i _ (hΦd i) fun x hx => (hpos i x hx).1
  obtain ⟨R₂, hR₂, hv₂⟩ := exists_ringed_cores hA hB hc' (hdisj'.comp_of_injective hσi)
    (by simpa only [hσs.iUnion_comp fun j => Ω' j '' Icc 0 1] using hout') (fun i => hR' (σ i))
    (fun i => hΩ' (σ i)) (fun i => hv' (σ i)) hΦ' hU fun i =>
    hUup i _ (hgd.comp (hΦd i)) fun x hx => (hpos i x hx).2
  rw [← hv₁, ← hv₂]
  have hfig : R₂.figure = R₁.figure.map (G 1) := by
    have hK : ⋃ i, (G 1 ∘ Φ i) '' Icc 0 1 = G 1 '' ⋃ i, Φ i '' Icc 0 1 := by
      simp only [image_iUnion, image_comp]
    rw [hR₁, hR₂, hD', Figure.map_sup, Figure.map_iSup, hK,
      outside_map hgi.injOn (subset_univ _) ⟨fun _ _ => mem_univ _, fun _ _ _ => mem_univ _⟩]
    simp only [Figure.map_map (hΦd _) hgd]
  obtain ⟨K, hK, hKo, hid⟩ := hG.2.2.2
  have hdef : R₁.IsDeformableTo R₂ := isDeformableTo_of_localMotion isOpen_univ (subset_univ _)
    hG.1.contDiffOn
    (fun y _ => hG.2.1 y) hK.isClosed.isOpen_compl (fun s y hy => hid s y hy.1)
    (fun s _ => (hG.bijective s).1.injOn) (fun s _ y _ => injective_of_det3_pos _ (hdet s y))
    (fun s _ y _ => (em (y ∈ K)).imp (fun h => hG.mapsTo s (hKo h)) id) hfig
  exact (hdef.presentedVal_eq _ hA hB).symm

end Kirby.DiskValue

end
