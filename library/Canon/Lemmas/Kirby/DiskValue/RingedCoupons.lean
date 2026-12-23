/-
Rings in place of disks as coupons in their windows.
-/
import Canon.Lemmas.Kirby.DiskValue.DoubledValue

/-!
# Rings as coupons

In a diagram of strands rings take the places of disks.  In the windows of the disks they may be
taken as coupons.

## Main results

* `Kirby.DiskValue.meetsIn_couponed`: the contents of a window with a coupon.
* `Kirby.DiskValue.outside_couponed`: outside its windows a figure is not changed by coupons.
* `Kirby.DiskValue.exists_isRinged_insert`: rings as coupons, with a trivial coupon in one more
  window.
-/

open CategoryTheory Set
open RibbonGraphB hiding strands
open FurtherNotions FurtherNotions.CubeReplace FurtherNotions.KirbyPlug FurtherNotions.KirbyPlug.Enlargement
open FurtherNotions.KirbyValue
open ShortProofs.SurgeryHQFT (straightFigure)

universe v u

noncomputable section

namespace Kirby.DiskValue

/-- Two figures with the same contents of a cube agree outside a set when they agree outside this
set and the cube. -/
theorem outside_eq_of_meetsIn_of_union {C : Type u} [Category.{v} C] {T T' E : Figure C}
    {Φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {L : Set (ℝ × ℝ × ℝ)} (h : MeetsIn T Φ E) (h' : MeetsIn T' Φ E)
    (hL : outside (L ∪ Φ '' Icc 0 1) T = outside (L ∪ Φ '' Icc 0 1) T') :
    outside L T = outside L T' := by
  have key {T T' : Figure C} (h : MeetsIn T Φ E) (h' : MeetsIn T' Φ E)
      (hL : outside (L ∪ Φ '' Icc 0 1) T = outside (L ∪ Φ '' Icc 0 1) T') :
      outside L T ≤ outside L T' := by
    refine ⟨fun z hz => ?_, fun w hw => ?_⟩
    · by_cases hz' : z.1 ∈ Φ '' Icc 0 1
      · exact ⟨(h'.1.ge (h.1.le ⟨hz.1, hz'⟩)).1, hz.2⟩
      · exact ⟨((congrArg Prod.fst hL).le ⟨hz.1, fun h => h.elim hz.2 hz'⟩).1, hz.2⟩
    · by_cases hw' : Disjoint (range w.1) (Φ '' Icc 0 1)
      · exact ⟨((congrArg Prod.snd hL).le ⟨hw.1, disjoint_union_right.2 ⟨hw.2, hw'⟩⟩).1, hw.2⟩
      · exact ⟨(h'.2.ge (h.2.le ⟨hw.1, not_disjoint_iff_nonempty_inter.1 hw'⟩)).1, hw.2⟩
  exact le_antisymm (key h h' hL) (key h' h hL.symm)

/-- A straight coupon in a window of a figure with coupons. -/
theorem meetsIn_couponed {V : Type u} [Category.{v} V] {ι : Type*} {T : Figure V}
    {Δ : ι → Set (ℝ × ℝ × ℝ)} {Ω : ι → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {X : ι → Boundary V} {δ : ℝ}
    (h : ∀ i, IsWindow T (Δ i) (Ω i) (X i)) (hT : T.2 = ∅)
    (hdisj : Pairwise fun i j => Disjoint (Ω i '' Icc 0 1) (Ω j '' Icc 0 1))
    (hδ : δ ∈ Ioo (0 : ℝ) (1 / 2)) (f : ι → Arrow V) (i : ι) :
    MeetsIn (couponed T Ω δ f) (Ω i)
      (straightFigure (X i) (X i) δ (1 - δ) (1 / 3) (2 / 3) (f i)) := by
  rw [← outside_sup_eq_couponed δ f h hT hdisj]
  refine KirbyCable.meetsIn_outside_sup hdisj (fun j => ⟨fun z hz => ?_, fun w hw => ?_⟩) i
  · rw [straightFigure_fst (h j).isCentred (by norm_num) (by norm_num) (by norm_num)] at hz
    obtain ⟨⟨a, ha, t, ht, -, -, -, -, -, rfl⟩, -⟩ := hz
    have h1 := (X j).mem_openSquare a ha
    exact ⟨⟨h1.1.1.le, h1.2.1.le, ht.1⟩, ⟨h1.1.2.le, h1.2.2.le, ht.2⟩⟩
  · simp only [straightFigure, Prod.snd_sup, Prod.snd_iSup, curveFigureOn_snd, Set.sup_eq_union,
      Set.iSup_eq_iUnion, iUnion_empty, empty_union] at hw
    obtain rfl := hw
    rintro _ ⟨q, rfl⟩
    exact slot_mem hδ q.2

/-- Outside its windows a figure is not changed by coupons in them. -/
theorem outside_couponed {V : Type u} [Category.{v} V] {ι : Type*} {T : Figure V}
    {Ω : ι → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) (1 / 2)) (f : ι → Arrow V)
    (hT : T.2 = ∅) {M : Set (ℝ × ℝ × ℝ)} (hM : ∀ l, Ω l '' Icc 0 1 ⊆ M) :
    outside M (couponed T Ω δ f) = outside M T := by
  refine Prod.ext (Set.ext fun z => ⟨fun hz => ⟨hz.1.1, hz.2⟩,
    fun hz => ⟨⟨hz.1, fun h => ?_⟩, hz.2⟩⟩) (Set.ext fun w => ⟨?_, fun hw => ?_⟩)
  · obtain ⟨l, h⟩ := mem_iUnion.1 h
    exact hz.2 (hM l (image_mono (sep_subset ..) h))
  · rintro ⟨⟨l, rfl⟩, hw⟩
    have h0 : (0, 0) ∈ unitSquare := ⟨left_mem_Icc.2 zero_le_one, left_mem_Icc.2 zero_le_one⟩
    exact absurd (hM l ⟨_, slot_mem hδ h0, rfl⟩) (disjoint_left.1 hw ⟨⟨_, h0⟩, rfl⟩)
  · exact absurd (hT.le hw.1) (notMem_empty w)

/-- Outside a component a figure is not changed by another colour of the component. -/
theorem outside_doubled {N : ℕ} {T : Figure (KirbyFeet N)} {C M : Set (ℝ × ℝ × ℝ)} (h : C ⊆ M) :
    outside M (doubled C T) = outside M T := by
  refine Prod.ext (Set.ext fun z => ⟨?_, fun hz => ?_⟩) rfl
  · rintro ⟨⟨z, hz, rfl⟩, hz'⟩
    dsimp only at hz' ⊢
    rw [if_neg fun h' => hz' (h h')]
    exact ⟨hz, hz'⟩
  · exact ⟨⟨z, hz.1, by dsimp only; rw [if_neg fun h' => hz.2 (h h')]⟩, hz.2⟩

attribute [local instance] KirbyValue.rightRigidCategory

variable {N : ℕ}

open Classical in
/-- Rings in place of disks may be taken as coupons, with a trivial coupon in one more window. -/
theorem exists_isRinged_insert {A B : Boundary (KirbyFeet N)} (hA : A.IsCentred) (hB : B.IsCentred)
    {D : Diagram A B} {m : ℕ} {Δ : Option (Fin m) → Set (ℝ × ℝ × ℝ)}
    {Ω : Option (Fin m) → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {Z : Option (Fin m) → Boundary (KirbyFeet N)}
    {δ : ℝ} (h0 : D.graph.coupons = 0) (hD : IsColoured (strands 1) D)
    (hw : ∀ l, IsWindow D.figure (Δ l) (Ω l) (Z l))
    (hdisj : Pairwise fun k l => Disjoint (Ω k '' Icc 0 1) (Ω l '' Icc 0 1))
    (hδ : δ ∈ Ioo (0 : ℝ) (1 / 2)) (hZδ : ∀ l, ∀ a ∈ (Z l).pts, a.1.2 ∈ Ioo δ (1 - δ))
    {W : KirbyFeet N} (hW : (Z none).evalObj = W) :
    ∃ R₀ R : Diagram A B, IsRinged (E := handles KirbyValue.isRibbon_twist kirbyRings N) D R₀
        (range fun k => Δ (some k)) ∧
      (R.figure = couponed D.figure Ω δ fun l => if l = none then Arrow.mk (𝟙 W) else
        Arrow.mk ((handles KirbyValue.isRibbon_twist kirbyRings N).rings.ring (Z l).evalObj)) ∧
      R.presentedVal (isRibbon_twistIso _ KirbyValue.isRibbon_twist) hA hB =
        R₀.presentedVal (isRibbon_twistIso _ KirbyValue.isRibbon_twist) hA hB := by
  subst hW
  have h0' := (Diagram.coupons_eq_zero_iff_figure D).1 h0
  have hθ := isRibbon_twistIso (handles KirbyValue.isRibbon_twist kirbyRings N)
    KirbyValue.isRibbon_twist
  let f : ∀ l, (Z l).evalObj ⟶ (Z l).evalObj := fun l => if l = none then 𝟙 _ else
    (handles KirbyValue.isRibbon_twist kirbyRings N).rings.ring (Z l).evalObj
  obtain ⟨F, hF⟩ := exists_straight hθ (fun l => (hw l).isCentred) hδ hZδ f
  obtain ⟨R, hR⟩ := DiskValue.exists_couponed hθ hw h0' hdisj hδ hZδ hA hB f
  have hR' := hR.trans (outside_sup_eq_couponed δ (fun l => Arrow.mk (f l)) hw h0' hdisj).symm
  simp only [fun l => ((hF l).2).symm] at hR'
  obtain ⟨h1, h2⟩ := outside_and_meetsIn_of_figure_eq hdisj hR'
  let F' : ∀ l, Diagram (Z l) (Z l) := fun l => if l = none then (Z l).cylinderDiagram else F l
  obtain ⟨R₀, hR₀, hv⟩ := exists_replaced_all hθ (fun l => (hw l).contDiff) (fun l => (hw l).injOn)
    (fun l => (hw l).mem_openCube) (fun l => (hw l).det_pos) hdisj hA hB
    (fun l => (hw l).isCentred) (fun l => (hw l).isCentred) R F F' h2
    (fun l c q hq => (hw l).upward (F' l) c hq) fun l => by
      rw [(hF l).1]
      by_cases hl : l = none
      · simp only [f, F', if_pos hl]
        exact ((isCentredEvaluation_presentedVal hθ).vertical _
          (Boundary.isVertical_cylinderDiagram _)).symm
      · simp only [F', if_neg hl]
        exact (hF l).1.symm
  obtain ⟨h3, h4⟩ := outside_and_meetsIn_of_figure_eq hdisj hR₀
  have h5 : MeetsIn R₀.figure (Ω none) (Z none).cylinder := by
    simpa only [F', if_true, Boundary.figure_cylinderDiagram] using h4 none
  have h6 : (⋃ k, Ω (some k) '' Icc 0 1) ∪ Ω none '' Icc 0 1 = ⋃ l, Ω l '' Icc 0 1 := by
    rw [iUnion_option, union_comm]
  refine ⟨R₀, R, ⟨h0, hD, m, _, fun k => Ω (some k), fun k => Z (some k), fun k => F (some k), rfl,
    fun k l hkl => hdisj ((Option.some_injective _).ne hkl), outside_eq_of_meetsIn_of_union h5
      (hw none).meetsIn (by rw [h6, h3, h1]), fun k => ⟨h4 (some k), hw (some k), (hF _).1⟩⟩, ?_,
    hv.symm⟩
  rw [hR]
  refine congrArg (couponed _ Ω δ) (funext fun l => ?_)
  by_cases hl : l = none
  · subst hl
    simp only [f, if_true]
  · simp only [f, if_neg hl]

end Kirby.DiskValue

end
