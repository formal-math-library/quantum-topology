/-
Rings round the two ends of a folded row of strands.
-/
import Canon.Lemmas.Kirby.DiskValue.StraightRing
import Canon.Lemmas.FurtherNotions.KirbyCable.JoinedArc
import Canon.Lemmas.RibbonGraph.EvalLaws.JuxtaposeValue

/-!
# Rings in a folded row

A row of vertical strands is folded in two, so that its upper part stands on the left, and its lower
part, upside down, on the right.  A ring slides from one side to the other one.

## Main results

* `FurtherNotions.KirbyPlug.Rings.comp_whisker`: rings slide along arches.
* `Kirby.DiskValue.exists_folded_rings`: a ring above a flat disk in the row, and a ring in place of
  the disk after it has been turned upside down.
-/

open CategoryTheory MonoidalCategory Set Filter RibbonGraphB TangleB Manifold
open Kirby.KirbyTangleCat FurtherNotions FurtherNotions.KirbyPlug FurtherNotions.KirbyPlug.Enlargement
open FurtherNotions.CubeReplace FurtherNotions.KirbyValue FurtherNotions.KirbyCable
open scoped ContDiff Topology

universe w v u

noncomputable section

namespace FurtherNotions.KirbyPlug

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C]

/-- A ring slides from one end of a bundle of arches to the other one. -/
theorem Rings.comp_whisker {θ : 𝟭 C ≅ 𝟭 C} (R : Rings θ) {P Y Z : C} (hZ : Z = 𝟙_ C)
    (f : Z ⟶ P ⊗ Y) : f ≫ R.ring P ▷ Y = f ≫ P ◁ R.ring Y := by
  subst hZ
  obtain ⟨g, rfl⟩ : ∃ g : Pᘁ ⟶ Y, η_ P Pᘁ ≫ P ◁ g = f := by
    obtain ⟨h, rfl⟩ := (tensorLeftHomEquiv (𝟙_ C) P Pᘁ Y).surjective f
    exact ⟨(ρ_ Pᘁ).inv ≫ h, by simp [tensorLeftHomEquiv, MonoidalCategory.unitors_inv_equal]⟩
  rw [Category.assoc, whisker_exchange, ← Category.assoc, R.coevaluation, Category.assoc,
    Category.assoc, ← whiskerLeft_comp, ← whiskerLeft_comp, R.naturality]

end FurtherNotions.KirbyPlug

namespace Kirby.DiskValue

/-- The embedding of the cube into the part over the left or the right half of the square. -/
def half : Bool → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ
  | false => Block.tube fun _ => Block.lHalf
  | true => Block.tube fun _ => Block.rHalf

theorem half_apply (c : Bool) (q : ℝ × ℝ × ℝ) : half c q = (q.1, (level c + q.2.1) / 2, q.2.2) := by
  cases c
  · refine (congrFun RibbonDiagramB.tube_lHalf_eq q).trans ?_
    simp [RibbonGraphB.planarMap, level]
  · refine (congrFun RibbonDiagramB.tube_rHalf_eq q).trans ?_
    simp [RibbonGraphB.planarMap, level]
    ring

section Fold

variable {u : Bool → ℝ × ℝ} {Λ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {H : Bool → ℝ → ℝ}
  {γ : ℝ → ℝ → ℝ × ℝ × ℝ} {ψ : ℝ → ℝ → ℝ} {ρ : ℝ}
  (h : IsFold true (1 / 2 - ρ, 1 / 2 + ρ) u Λ H γ ψ) (c : Bool)

include h

/-- The two upper quarters of the cube in a row that is folded. -/
theorem fold_apply {q : ℝ × ℝ × ℝ} (hq : q.2.1 ∈ Icc (1 / 4 : ℝ) (3 / 4))
    (hq' : q.2.2 ∈ Icc (0 : ℝ) 1) : Λ (RibbonGraphB.squeeze true (half c q)) =
      (q.1, 1 / 2 + outward (!c) * (4 * ρ) * (q.2.1 - 1 / 2), H c q.2.2) := by
  have h1 := h.strip c (if c then (1 - q.2.1) / 2 else q.2.1 / 2) (by
    cases c <;> simp <;> constructor <;> linarith [hq.1, hq.2]) q.2.2 hq'
  have h2 : RibbonGraphB.squeeze true (half c q) = (q.1,
      (RibbonGraphB.squeeze true (1 / 2, side c (if c then (1 - q.2.1) / 2 else q.2.1 / 2),
        q.2.2)).2) := by
    rw [half_apply]
    cases c
    · simp [RibbonGraphB.squeeze, side, level]
    · simp [RibbonGraphB.squeeze, side, level]
      ring
  rw [h2, h.depth]
  rw [show RibbonGraphB.squeeze true (1 / 2, side c (if c then (1 - q.2.1) / 2 else q.2.1 / 2),
    q.2.2) = (1 / 2, (RibbonGraphB.squeeze true (1 / 2,
      side c (if c then (1 - q.2.1) / 2 else q.2.1 / 2), q.2.2)).2) from rfl, h.depth] at h1
  rw [(Prod.mk.inj h1).2]
  cases c
  · simp [place, outward]
    ring
  · simp [place, outward]
    ring

/-- The vertical direction in the two upper quarters of the cube. -/
theorem fderiv_fold {q : ℝ × ℝ × ℝ} (hq : q.2.1 ∈ Icc (1 / 4 : ℝ) (3 / 4))
    (hq' : q.2.2 ∈ Ioo (0 : ℝ) 1) : ∃ k > 0,
      fderiv ℝ Λ (RibbonGraphB.squeeze true (half c q)) (0, 0, 1) = (0, 0, outward (!c) * k) := by
  have h1 : HasDerivAt (fun s => RibbonGraphB.squeeze true (half c (q.1, q.2.1, s)))
      (0, 0, 1 / 2) q.2.2 := by
    have h2 := (hasDerivAt_const q.2.2 q.1).prodMk
      ((hasDerivAt_const q.2.2 ((level c + q.2.1) / 2)).prodMk
        (((hasDerivAt_id q.2.2).const_add (level true)).div_const 2))
    refine h2.congr_of_eventuallyEq (.of_forall fun s => ?_)
    simp only [half_apply, RibbonGraphB.squeeze, id]
  have h2 : HasDerivAt (fun s => Λ (RibbonGraphB.squeeze true (half c (q.1, q.2.1, s))))
      (fderiv ℝ Λ (RibbonGraphB.squeeze true (half c q)) (0, 0, 1 / 2)) q.2.2 :=
    (h.contDiff.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt q.2.2 h1
  have h3 : HasDerivAt (fun s => Λ (RibbonGraphB.squeeze true (half c (q.1, q.2.1, s))))
      (0, 0, deriv (H c) q.2.2) q.2.2 := by
    refine ((hasDerivAt_const q.2.2 q.1).prodMk ((hasDerivAt_const q.2.2
      (1 / 2 + outward (!c) * (4 * ρ) * (q.2.1 - 1 / 2))).prodMk
        (h.differentiable_height c q.2.2).hasDerivAt)).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds hq'] with s hs
    exact fold_apply h c (q := (q.1, q.2.1, s)) hq (Ioo_subset_Icc_self hs)
  have h4 : fderiv ℝ Λ (RibbonGraphB.squeeze true (half c q)) (0, 0, 1) =
      (2 : ℝ) • (0, 0, deriv (H c) q.2.2) := by
    rw [← h2.unique h3, ← map_smul]
    simp
  refine ⟨2 * (outward (!c) * deriv (H c) q.2.2), mul_pos two_pos (h.deriv_height c _), ?_⟩
  rw [h4]
  cases c <;> simp [outward]

end Fold

attribute [local instance] KirbyValue.rightRigidCategory strandPairing

variable {E : Enlargement.{w} kirbyRings} {A B Y : Boundary E.Obj}

/-- **A ring slides along arches.**  The rows over `A` and `B` are joined by a diagram below them.
A ring round one of the rows has the same value as a ring round the other one. -/
theorem presentedVal_eq_of_arches (hA : A.IsCentred) (hB : B.IsCentred)
    (D : Diagram Boundary.empty (A.tensor B)) {F : Diagram A A} {G : Diagram B B}
    (hF : F.presentedVal (E.isRibbon_twistIso isRibbon_twist) hA hA = E.rings.ring A.evalObj)
    (hG : G.presentedVal (E.isRibbon_twistIso isRibbon_twist) hB hB = E.rings.ring B.evalObj)
    {L R : Diagram (A.tensor B) (A.tensor B)} (hL : F.IsTensor B.cylinderDiagram L)
    (hR : A.cylinderDiagram.IsTensor G R) {L' R' : Diagram Boundary.empty (A.tensor B)}
    (hL' : D.IsStack L L') (hR' : D.IsStack R R') :
    L'.presentedVal (E.isRibbon_twistIso isRibbon_twist) Boundary.isCentred_empty (hA.tensor hB) =
      R'.presentedVal (E.isRibbon_twistIso isRibbon_twist) Boundary.isCentred_empty
        (hA.tensor hB) := by
  have : MonoidalLinear ℤ E.Obj :=
    ⟨fun X _ _ r f => (tensorLeft X).map_zsmul, fun r _ _ f X => (tensorRight X).map_zsmul⟩
  have h1 := fun (X : Boundary E.Obj) (hX : X.IsCentred) =>
    (isCentredEvaluation_presentedVal (E.isRibbon_twistIso isRibbon_twist)).vertical hX
      (Boundary.isVertical_cylinderDiagram X)
  rw [hL'.presentedVal_eq _ Boundary.isCentred_empty (hA.tensor hB) (hA.tensor hB),
    hR'.presentedVal_eq _ Boundary.isCentred_empty (hA.tensor hB) (hA.tensor hB),
    hL.presentedVal_eq ℤ _ hA hA hB hB, hR.presentedVal_eq ℤ _ hA hA hB hB, hF, hG, h1 A hA,
    h1 B hB, tensorHom_id, id_tensorHom]
  have h2 := E.rings.comp_whisker Boundary.evalObj_empty
    (D.presentedVal (E.isRibbon_twistIso isRibbon_twist) Boundary.isCentred_empty (hA.tensor hB) ≫
      (Boundary.evalObjTensor A B).inv)
  simpa only [Category.assoc] using congrArg (· ≫ (Boundary.evalObjTensor A B).hom) h2

/-- **The two rings in a folded row.**  A row `Y` of vertical strands is folded by the map `Λ` and
becomes the diagram `D`.  In it a ring takes the place of a flat disk above the middle level of the
row, or of the flat disk `Δ'` in this level, which has been turned upside down. -/
theorem exists_folded_rings (hY : Y.IsCentred) (hc : ∀ p ∈ Y.pts, p.2.2.1 = (⟨strand⟩ : E.Obj))
    {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) (1 / 2)) (hYr : ∀ p ∈ Y.pts, |p.1.2 - 1 / 2| < r) :
    ∃ (Λ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (P : Boundary E.Obj) (hP : P.IsCentred)
      (D L R : Diagram Boundary.empty P) (Δ Δ' : Set (ℝ × ℝ × ℝ)), ContDiff ℝ ∞ Λ ∧
      InjOn Λ (Icc 0 1) ∧ (∀ q ∈ Icc (0 : ℝ × ℝ × ℝ) 1, Λ q ∈ Icc (0 : ℝ × ℝ × ℝ) 1) ∧
      (∀ q ∈ Icc (0 : ℝ × ℝ × ℝ) 1,
        0 < det3 (fderiv ℝ Λ q (1, 0, 0)) (fderiv ℝ Λ q (0, 1, 0)) (fderiv ℝ Λ q (0, 0, 1))) ∧
      D.figure.map Λ = Y.cylinder ∧ IsRinged D L {Δ} ∧ IsRinged D R {Δ'} ∧
      L.presentedVal (E.isRibbon_twistIso isRibbon_twist) Boundary.isCentred_empty hP =
        R.presentedVal (E.isRibbon_twistIso isRibbon_twist) Boundary.isCentred_empty hP ∧
      Λ '' Δ = flatDisk (13 / 16) r ∧ Λ '' Δ' = flatDisk (1 / 2) r ∧
      (∀ x ∈ Δ, ∃ k > 0, fderiv ℝ Λ x (0, 0, 1) = (0, 0, k)) ∧
        ∀ x ∈ Δ', ∃ k > 0, fderiv ℝ Λ x (0, 0, 1) = (0, 0, -k) := by
  obtain ⟨ρ, hrρ, hρ⟩ := exists_between hr.2
  have hρ0 : 0 < ρ := hr.1.trans hrρ
  have hx : (0 : ℝ) < 1 / 2 - ρ ∧ 1 / 2 - ρ < 1 / 2 + ρ ∧ 1 / 2 + ρ < 1 :=
    ⟨by linarith, by linarith, by linarith⟩
  obtain ⟨u, Λ, H, γ, ψ, hu, hu', h⟩ := exists_isFold true (x := (1 / 2 - ρ, 1 / 2 + ρ))
    (l := (3 / 8, 5 / 8)) (r := (6 / 8, 7 / 8)) hx (by norm_num) (by norm_num) (by norm_num)
  replace hu' : u false = (6 / 8, 7 / 8) := hu'
  -- the points of the folded row
  obtain ⟨n, p, hp, hpY⟩ := Y.finite.fin_param
  have hpm : ∀ i, p i ∈ Y.pts := fun i => hpY ▸ mem_range_self i
  let y : Fin n → ℝ := fun i => 1 / 4 + ((p i).1.2 - 1 / 2) / (8 * ρ)
  let b : Fin n → Bool := fun i => (p i).2.2.2
  have hyr : ∀ i, |2 * y i - 1 / 2| < 2 * (1 / 4) * (r / (2 * ρ)) := fun i => by
    have h1 : 2 * y i - 1 / 2 = ((p i).1.2 - 1 / 2) / (4 * ρ) := by
      simp only [y]
      field_simp
      ring
    have h2 : 2 * (1 / 4) * (r / (2 * ρ)) = r / (4 * ρ) := by field_simp
    rw [h1, h2, abs_div, abs_of_pos (by positivity : 0 < 4 * ρ)]
    exact div_lt_div_of_pos_right (hYr _ (hpm i)) (by positivity)
  have hrρ' : r / (2 * ρ) ∈ Ioo (0 : ℝ) (1 / 2) :=
    ⟨div_pos hr.1 (by positivity), by rw [div_lt_iff₀ (by positivity)]; linarith⟩
  have hy : ∀ i, y i ∈ Ioo (1 / 8 : ℝ) (3 / 8) := fun i => by
    obtain ⟨h1, h2⟩ := abs_lt.1 (hyr i)
    constructor <;> linarith [hrρ'.2]
  have hplace : ∀ i, place (1 / 2 - ρ, 1 / 2 + ρ) (y i) = (p i).1.2 := fun i => by
    simp only [place, y]
    field_simp
    ring
  have hyi : Function.Injective y := fun i j e => hp (Y.position_injective _ (hpm i) _ (hpm j)
    (Prod.ext ((hY _ (hpm i)).1.trans (hY _ (hpm j)).1.symm) (by rw [← hplace, e, hplace])))
  have hYp : Y.pts = range fun i => ((1 / 2, place (1 / 2 - ρ, 1 / 2 + ρ) (y i)), (1, 0),
      (⟨strand⟩ : E.Obj), b i) := by
    rw [← hpY]
    refine congrArg range (funext fun i => ?_)
    rw [hplace, ← hc _ (hpm i), ← (hY _ (hpm i)).1, ← (hY _ (hpm i)).2]
  obtain ⟨A, hAp⟩ := exists_row (y := fun i => 2 * y i) (fun i => by
    constructor <;> linarith [(hy i).1, (hy i).2]) (fun i j e => hyi (by
      simp only at e
      linarith)) (⟨strand⟩ : E.Obj) b
  obtain ⟨B, hBp⟩ := exists_row (y := fun i => 1 - 2 * y i) (fun i => by
    constructor <;> linarith [(hy i).1, (hy i).2]) (fun i j e => hyi (by
      simp only at e
      linarith)) (⟨strand⟩ : E.Obj) fun i => !b i
  have hA := isCentred_row hAp
  have hB := isCentred_row hBp
  have hP : (A.tensor B).pts = rowPoints y ⟨strand⟩ b := by
    have h1 : rowPoints y (⟨strand⟩ : E.Obj) b =
        (range fun i => ((1 / 2, y i), (1, 0), (⟨strand⟩ : E.Obj), b i)) ∪
          range fun i => ((1 / 2, 1 - y i), (1, 0), (⟨strand⟩ : E.Obj), !b i) := by
      ext z
      constructor
      · rintro ⟨⟨c, i⟩, rfl⟩
        cases c
        · exact Or.inl ⟨i, by simp [side]⟩
        · exact Or.inr ⟨i, by simp [side]⟩
      · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
        · exact ⟨(false, i), by simp [side]⟩
        · exact ⟨(true, i), by simp [side]⟩
    show Boundary.movePt Block.lHalf '' A.pts ∪ Boundary.movePt Block.rHalf '' B.pts = _
    rw [h1, hAp, hBp, ← range_comp, ← range_comp]
    refine congrArg₂ _ (congrArg range (funext fun i => ?_)) (congrArg range (funext fun i => ?_))
    · simp [Boundary.movePt, Block.lHalf, Block.app_rect, Block.lin_rect]
    · simp [Boundary.movePt, Block.rHalf, Block.app_rect, Block.lin_rect]
      ring
  -- rings in the two parts
  obtain ⟨F, hF, hFv⟩ := exists_ringed_row hA (by
    rw [hAp]
    rintro _ ⟨i, rfl⟩
    rfl) ⟨hρ0, hρ⟩ (b := 1 / 4) (by norm_num) hrρ' (by
    rw [hAp]
    rintro _ ⟨i, rfl⟩
    exact hyr i)
  obtain ⟨G, hG, hGv⟩ := exists_ringed_row hB (by
    rw [hBp]
    rintro _ ⟨i, rfl⟩
    rfl) ⟨hρ0, hρ⟩ (b := 1 / 4) (by norm_num) hrρ' (by
    rw [hBp]
    rintro _ ⟨i, rfl⟩
    have := hyr i
    rwa [abs_sub_comm, show 1 / 2 - 2 * y i = 1 - 2 * y i - 1 / 2 by ring] at this)
  have hAc := isRinged_cylinderDiagram (Y := A) (by
    rw [hAp]
    rintro _ ⟨i, rfl⟩
    rfl)
  have hBc := isRinged_cylinderDiagram (Y := B) (by
    rw [hBp]
    rintro _ ⟨i, rfl⟩
    rfl)
  obtain ⟨T, hT⟩ := A.cylinderDiagram.exists_isTensor B.cylinderDiagram
  obtain ⟨TL, hTL⟩ := F.exists_isTensor B.cylinderDiagram
  obtain ⟨TR, hTR⟩ := A.cylinderDiagram.exists_isTensor G
  -- the arches
  obtain ⟨D₀, hD₀, hD₀c, hD₀f⟩ : ∃ D₀ : Diagram Boundary.empty (A.tensor B),
      D₀.graph.coupons = 0 ∧ IsColoured ⟨strand⟩ D₀ ∧
        D₀.figure.map (Λ ∘ RibbonGraphB.squeeze false) = ⨆ i,
          lineFigure (place (1 / 2 - ρ, 1 / 2 + ρ) (y i)) (⟨strand⟩ : E.Obj) (b i)
            (ψ (y i) '' Icc 0 1) := by
    refine ⟨(h.curves hx.2.1 hy hyi (⟨strand⟩ : E.Obj) b hP).diagram, ?_, ?_,
      h.map_curves hx.2.1 hy hyi (⟨strand⟩ : E.Obj) b hP⟩
    · rw [Diagram.coupons_eq_zero_iff_figure, LatticeConjectures.Skein.CurvesData.figure_diagram,
        Prod.snd_iSup]
      exact iSup_eq_bot.2 fun _ => rfl
    · rw [IsColoured, LatticeConjectures.Skein.CurvesData.figure_diagram, Prod.fst_iSup]
      rintro z hz
      obtain ⟨i, t, ht, a, ha, b, hb, e, rfl⟩ := mem_iUnion.1 hz
      rfl
  obtain ⟨D, hD⟩ := D₀.exists_isStack T
  obtain ⟨L, hL⟩ := D₀.exists_isStack TL
  obtain ⟨R, hR⟩ := D₀.exists_isStack TR
  -- the disks
  have hK : ∀ z ∈ flatDisk (1 / 2) (r / (2 * ρ)),
      (midBox ρ (1 / 4) (1 / 4) z).2.1 ∈ Icc (1 / 4 : ℝ) (3 / 4) ∧
        (midBox ρ (1 / 4) (1 / 4) z).2.2 = 1 / 2 := fun z hz => by
    have h1 := openCube_subset_Icc (mem_openCube_of_disk hrρ' hz.1 hz.2)
    have h2 := h1.1.2.1
    have h3 := h1.2.2.1
    simp only [Prod.snd_zero, Prod.fst_zero, Prod.snd_one, Prod.fst_one] at h2 h3
    simp only [midBox, hz.2]
    refine ⟨⟨?_, ?_⟩, ?_⟩ <;> linarith
  let disk : Bool → Set (ℝ × ℝ × ℝ) := fun c => RibbonGraphB.squeeze true ''
    (half c '' (midBox ρ (1 / 4) (1 / 4) '' flatDisk (1 / 2) (r / (2 * ρ))))
  have hdisk : ∀ c, Λ '' disk c = flatDisk (H c (1 / 2)) r := fun c => by
    have h1 := image_flatDisk (f := fun z => Λ (RibbonGraphB.squeeze true
      (half c (midBox ρ (1 / 4) (1 / 4) z)))) (h := 1 / 2) (h' := H c (1 / 2)) (r := r / (2 * ρ))
      (s := 2 * ρ) (t := outward (!c) * (2 * ρ)) (by positivity)
      (by cases c <;> simp [outward]) fun z hz => by
        rw [fold_apply h c (hK z hz).1 (by rw [(hK z hz).2]; norm_num), (hK z hz).2]
        simp only [midBox]
        ring_nf
    rw [mul_div_cancel₀ _ (by positivity)] at h1
    rw [← h1]
    simp only [disk, image_image]
  have hup : ∀ c, ∀ x ∈ disk c, ∃ k > 0, fderiv ℝ Λ x (0, 0, 1) = (0, 0, outward (!c) * k) := by
    rintro c _ ⟨_, ⟨_, ⟨z, hz, rfl⟩, rfl⟩, rfl⟩
    exact fderiv_fold h c (hK z hz).1 (by rw [(hK z hz).2]; norm_num)
  have hH : H false (1 / 2) = 13 / 16 ∧ H true (1 / 2) = 1 / 2 := by
    have h1 := h.coupon false (1 / 2) (by norm_num)
    have h2 := h.coupon true (1 / 2) (by norm_num)
    rw [hu'] at h1
    rw [hu] at h2
    norm_num at h1 h2
    exact ⟨h1, h2⟩
  have hlr : ∀ p ∈ openCube, ∀ q ∈ Icc (0 : ℝ × ℝ × ℝ) 1, half false p ≠ half true q :=
    fun p hp q hq => tube_lHalf_ne (Or.inl hp.1.2.2) hp.1.2.2.le hq.1.2.1
  have hlr' : ∀ p ∈ Icc (0 : ℝ × ℝ × ℝ) 1, ∀ q ∈ openCube, half false p ≠ half true q :=
    fun p hp q hq => tube_lHalf_ne (Or.inr hq.1.2.1) hp.2.2.1 hq.1.2.1.le
  have hbt : ∀ p ∈ openCube, ∀ q ∈ Icc (0 : ℝ × ℝ × ℝ) 1,
      RibbonGraphB.squeeze false p ≠ RibbonGraphB.squeeze true q :=
    fun p hp q hq => squeeze_ne_squeeze (Or.inl hp.2.2) hp.2.2.le hq.1.2.2
  have hbt' : ∀ p ∈ Icc (0 : ℝ × ℝ × ℝ) 1, ∀ q ∈ openCube,
      RibbonGraphB.squeeze false p ≠ RibbonGraphB.squeeze true q :=
    fun p hp q hq => squeeze_ne_squeeze (Or.inr hq.2.1) hp.2.2.2 hq.2.1.le
  have hL' : IsRinged D L {disk false} := by
    have h1 := (isRinged_empty hD₀ hD₀c).sup (hF.sup hBc isPartPair_left.isPart
      isPartPair_right.isPart hlr hlr' hT hTL) isPartPair_lower.isPart isPartPair_upper.isPart hbt
        hbt' (Prod.ext hD.1 hD.2) (Prod.ext hL.1 hL.2)
    rwa [image_empty, empty_union, image_empty, union_empty, image_singleton,
      image_singleton] at h1
  have hR' : IsRinged D R {disk true} := by
    have h1 := (isRinged_empty hD₀ hD₀c).sup (hAc.sup hG isPartPair_left.isPart
      isPartPair_right.isPart hlr hlr' hT hTR) isPartPair_lower.isPart isPartPair_upper.isPart hbt
        hbt' (Prod.ext hD.1 hD.2) (Prod.ext hR.1 hR.2)
    rwa [image_empty, empty_union, image_empty, empty_union, image_singleton,
      image_singleton] at h1
  refine ⟨Λ, A.tensor B, hA.tensor hB, D, L, R, disk false, disk true, h.contDiff, h.injOn, h.mem,
    h.det_pos, ?_, hL', hR', presentedVal_eq_of_arches hA hB D₀ hFv hGv hTL hTR hL hR,
    by rw [hdisk, hH.1], by rw [hdisk, hH.2], fun x hx => ?_, fun x hx => ?_⟩
  · have hd := h.contDiff.differentiable (by simp)
    have hsq : ∀ e, Differentiable ℝ (RibbonGraphB.squeeze e) := fun e =>
      (contDiff_squeeze e).differentiable (by simp)
    have hTc : T.figure = (A.tensor B).cylinder := by
      rw [Boundary.cylinder_eq_iSup ![A, B] ![Block.lHalf, Block.rHalf]
        (Boundary.tensor_pts_eq_iUnion _ _), iSup_fin_two]
      refine (show T.figure = _ from hT).trans ?_
      rw [Boundary.figure_cylinderDiagram, Boundary.figure_cylinderDiagram]
      rfl
    have hDf : D.figure = D₀.figure.map (RibbonGraphB.squeeze false) ⊔
      T.figure.map (RibbonGraphB.squeeze true) := Prod.ext hD.1 hD.2
    rw [hDf, Figure.map_sup, Figure.map_map (hsq _) hd, Figure.map_map (hsq _) hd, hD₀f, hTc,
      KirbyCable.cylinder_eq, h.map_row hy hP one_pos le_rfl le_rfl, ← iSup_sup_eq,
      KirbyCable.cylinder_eq Y, verticalFigure_row hYp]
    refine iSup_congr fun i => ?_
    rw [sup_comm, ← lineFigure_union, h.image_all (hy i)]
  · simpa [outward] using hup false x hx
  · simpa [outward] using hup true x hx

end Kirby.DiskValue

end
