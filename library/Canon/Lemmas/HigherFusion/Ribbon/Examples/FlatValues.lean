import Canon.Lemmas.HigherFusion.Ribbon.Examples.Calculus
import Canon.Lemmas.HigherFusion.Ribbon.Examples.FlatPictures

/-!
# Values of natural families on flat pictures

A natural family of labellings gives each flat picture of a square in a cell an element of the
group, and homotopic flat pictures give the same one, as the two ends of an interval of parameters
include by operators that do not move the intervals.

## Main definitions and results

* `HigherFusion.FlatSheets`: flat data at one time.
* `HigherFusion.GroupExample.squareValue`: the element.
* `HigherFusion.GroupExample.IsNatural.squareValue_eq`: homotopy invariance.
-/

open Set CategoryTheory HigherBord
open scoped ContDiff Matrix

noncomputable section

namespace HigherFusion

/-- Flat data of a picture of a square in a cell. -/
structure FlatSheets (K : Cell) where
  /-- The vertex of the parameters of the cell. -/
  vertex : Fin (K.dim + 1)
  /-- The horizontal points of the strands. -/
  U : Set (Fin 2 → ℝ)
  /-- The horizontal map. -/
  φ : (Fin 2 → ℝ) → Fin 2 → ℝ
  /-- The heights. -/
  height : (Fin 2 → ℝ) → ℝ
  /-- The paths of frames. -/
  frame : (Fin 2 → ℝ) → unitInterval → Matrix (Fin 3) (Fin 3) ℝ
  isOpen : IsOpen U
  mem_gap : ∀ x ∈ U, x ∈ squareGap
  mem_tubeSpace : ∀ x ∈ U, targetPoint vertex (φ x) (height x) ∈ K.tubeSpace
  inSlab : ∀ x ∈ U, K.InSlab 2 (targetPoint vertex (φ x) (height x))
  exists_bounds : ∃ lo hi : ℝ, (K.I 2).a 0 (ExtSimplex.vertex vertex) < lo ∧
    hi < (K.I 2).b (Fin.last _) (ExtSimplex.vertex vertex) ∧ ∀ x ∈ U, height x ∈ Icc lo hi
  smooth : ContDiffOn ℝ ∞ φ U
  smooth_height : ContDiffOn ℝ ∞ height U
  continuous_frame : ContinuousOn (fun p : (Fin 2 → ℝ) × unitInterval => frame p.1 p.2)
    (U ×ˢ univ)
  deriv : ∀ x ∈ U, ∃ L : Matrix (Fin 2) (Fin 2) ℝ, L.det ≠ 0 ∧ frame x 0 = blockMatrix L 0 ∧
    HasFDerivAt φ (LinearMap.toContinuousLinearMap (Matrix.toLin' L)) x ∧
      HasFDerivAt height (0 : (Fin 2 → ℝ) →L[ℝ] ℝ) x
  det_pos : ∀ x ∈ U, ∀ t, 0 < t → 0 < (frame x t).det
  frame_one : ∀ x ∈ U, frame x 1 = 1
  proper : ∀ W ⊆ K.tubeSpace, IsCompact W →
    IsCompact {x | x ∈ U ∧ targetPoint vertex (φ x) (height x) ∈ W}

variable {K : Cell}

namespace FlatSheets

/-- The constant family. -/
def constFamily (D : FlatSheets K) : FlatFamily K where
  vertex := D.vertex
  U := D.U ×ˢ univ
  φ v := D.φ v.1
  height v := D.height v.1
  frame v := D.frame v.1
  isOpen := D.isOpen.prod isOpen_univ
  mem_gap v hv _ := D.mem_gap _ hv.1
  mem_tubeSpace v hv _ := D.mem_tubeSpace _ hv.1
  inSlab v hv _ := D.inSlab _ hv.1
  exists_bounds := by
    obtain ⟨lo, hi, hlo, hhi, h⟩ := D.exists_bounds
    exact ⟨lo, hi, hlo, hhi, fun v hv _ => h _ hv.1⟩
  smooth := D.smooth.comp contDiff_fst.contDiffOn fun v hv => hv.1
  smooth_height := D.smooth_height.comp contDiff_fst.contDiffOn fun v hv => hv.1
  continuous_frame := D.continuous_frame.comp
    ((continuous_fst.comp continuous_fst).prodMk continuous_snd).continuousOn
      fun p hp => ⟨hp.1.1, mem_univ _⟩
  deriv v hv _ := D.deriv _ hv.1
  det_pos v hv _ := D.det_pos _ hv.1
  frame_one v hv _ := D.frame_one _ hv.1
  proper W hW hWc := by
    convert (D.proper W hW hWc).prod (isCompact_Icc (a := (0 : ℝ)) (b := 1)) using 1
    ext v
    simp only [mem_prod, mem_univ, and_true, mem_ofPred_eq]
    tauto

/-- The picture of flat data. -/
def picture (D : FlatSheets K) : FramedPictureCell.mk (square 0) ⟶ FramedPictureCell.mk K :=
  D.constFamily.picture (τ := fun _ => 0) (ExtSimplex.isSmooth_const 0)
    fun _ => left_mem_Icc.2 zero_le_one

/-- The picture only depends on the data over the set. -/
theorem picture_congr {D E : FlatSheets K} (hk : D.vertex = E.vertex) (hU : D.U = E.U)
    (hφ : EqOn D.φ E.φ E.U) (hh : EqOn D.height E.height E.U)
    (hF : EqOn D.frame E.frame E.U) : D.picture = E.picture := by
  have hset : D.picture.1.tube.U = E.picture.1.tube.U := by
    ext x
    exact and_congr_left' (and_congr_left' (Set.ext_iff.1 hU _))
  refine FramedPictureCell.hom_ext_of_eqOn (congrArg (OrderHom.const _) hk) hset
    (fun x hx => ?_) fun x hx t => ?_
  · refine (D.constFamily.picture_ψ _ _ (hset.ge hx)).trans
      (Eq.trans ?_ (E.constFamily.picture_ψ _ _ hx).symm)
    exact congrArg₂ (fun (a : Fin 2 → ℝ) (b : ℝ) => (Fin.snoc a b : Fin 3 → ℝ))
      (hφ hx.1.1) (hh hx.1.1)
  · refine (D.constFamily.picture_frame _ _ (hset.ge hx) t).trans
      (Eq.trans ?_ (E.constFamily.picture_frame _ _ hx t).symm)
    exact congrFun (hF hx.1.1) t

end FlatSheets

namespace FlatFamily

variable (H : FlatFamily K)

/-- A family at a time. -/
def atTime (t : unitInterval) : FlatSheets K where
  vertex := H.vertex
  U := {x | (x, (t : ℝ)) ∈ H.U}
  φ x := H.φ (x, t)
  height x := H.height (x, t)
  frame x := H.frame (x, t)
  isOpen := H.isOpen.preimage (continuous_id.prodMk continuous_const)
  mem_gap x hx := H.mem_gap _ hx t.2
  mem_tubeSpace x hx := H.mem_tubeSpace _ hx t.2
  inSlab x hx := H.inSlab _ hx t.2
  exists_bounds := by
    obtain ⟨lo, hi, hlo, hhi, h⟩ := H.exists_bounds
    exact ⟨lo, hi, hlo, hhi, fun v hv => h _ hv t.2⟩
  smooth := H.smooth.comp (contDiff_id.prodMk contDiff_const).contDiffOn fun x hx => hx
  smooth_height :=
    H.smooth_height.comp (contDiff_id.prodMk contDiff_const).contDiffOn fun x hx => hx
  continuous_frame := H.continuous_frame.comp
    ((continuous_fst.prodMk continuous_const).prodMk continuous_snd).continuousOn
      fun p hp => ⟨hp.1, mem_univ _⟩
  deriv x hx := H.deriv _ hx t.2
  det_pos x hx := H.det_pos _ hx t.2
  frame_one x hx := H.frame_one _ hx t.2
  proper W hW hWc := by
    convert ((H.proper W hW hWc).inter_right
      (isClosed_singleton.preimage continuous_snd : IsClosed (Prod.snd ⁻¹' {(t : ℝ)} :
        Set ((Fin 2 → ℝ) × ℝ)))).image continuous_fst using 1
    ext x
    exact ⟨fun h => ⟨(x, t), ⟨⟨h.1, t.2, h.2⟩, rfl⟩, rfl⟩,
      by rintro ⟨⟨y, u⟩, ⟨⟨hU, -, hW'⟩, hu⟩, rfl⟩; obtain rfl := hu; exact ⟨hU, hW'⟩⟩

/-- The picture of a family at a constant time is that of the family at the time. -/
theorem picture_const (t : unitInterval) :
    H.picture (l := 0) (τ := fun _ => t) (ExtSimplex.isSmooth_const (t : ℝ)) (fun _ => t.2) =
      (H.atTime t).picture := by
  have hU : H.tubeSet (l := 0) (fun _ => (t : ℝ)) =
      (H.atTime t).constFamily.tubeSet (l := 0) (fun _ => (0 : ℝ)) := by
    ext x
    simp [tubeSet, FlatSheets.constFamily, atTime]
  refine FramedPictureCell.hom_ext_of_eqOn rfl hU (fun x hx => ?_) fun x hx u => ?_
  · exact (H.picture_ψ _ _ (hU.ge hx)).trans ((H.atTime t).constFamily.picture_ψ _ _ hx).symm
  · exact (H.picture_frame _ _ (hU.ge hx) u).trans
      ((H.atTime t).constFamily.picture_frame _ _ hx u).symm

end FlatFamily

/-- The operator that includes a vertex of the parameters of a square. -/
def squareVertex (l : ℕ) (i : Fin (l + 1)) : CellOperator (square 0) (square l) :=
  ⟨(OrderHom.const _ i, fun _ => OrderHom.id), fun _ _ _ => ⟨le_rfl, le_rfl⟩⟩

/-- A picture of a family over an interval, at a vertex, is the picture at the time there. -/
theorem squareVertex_comp_picture (H : FlatFamily K) {l : ℕ} {τ : ExtSimplex l → ℝ}
    (hτ : ExtSimplex.IsSmooth τ) (hτI : ∀ s, τ s ∈ Icc (0 : ℝ) 1) (i : Fin (l + 1)) :
    BoxCell.toFramed.map (squareVertex l i) ≫ H.picture hτ hτI =
      (H.atTime ⟨τ (ExtSimplex.vertex i), hτI _⟩).picture := by
  rw [← H.picture_const]
  set f := BoxCell.toFramed.map (squareVertex l i) ≫ H.picture hτ hτI
  set g := H.picture (l := 0) (τ := fun _ => τ (ExtSimplex.vertex i))
    (ExtSimplex.isSmooth_const _) (fun _ => hτI _)
  have hmap : ∀ x : SpacePoint 0, x ∈ (CellOperator.tube (squareVertex l i)).U →
      (CellOperator.tube (squareVertex l i)).toTarget x = (x.1, ExtSimplex.vertex i) := fun x hx =>
    Prod.ext (indicator_of_mem (f := Prod.fst) hx) (map_const_eq_vertex i x.2)
  have hU : f.1.tube.U = g.1.tube.U := by
    ext x
    change (x ∈ (CellOperator.tube (squareVertex l i)).U ∧
      (CellOperator.tube (squareVertex l i)).toTarget x ∈ H.tubeSet τ) ↔
      x ∈ H.tubeSet (l := 0) fun _ => τ (ExtSimplex.vertex i)
    constructor
    · rintro ⟨hx, hT⟩
      rw [hmap x hx] at hT
      exact hT
    · intro hx
      have hg : Fin.init x.1 ∈ squareGap := H.mem_gap _ hx.1 (hτI _)
      have hx' : x ∈ (CellOperator.tube (squareVertex l i)).U := by
        refine ⟨mem_boxFamily_square.2 ⟨fun j => ?_, hx.2⟩, ?_⟩
        · exact ⟨by linarith [(hg j).1, show Fin.init x.1 j = x.1 j.castSucc from rfl],
            by linarith [(hg j).2, show Fin.init x.1 j = x.1 j.castSucc from rfl]⟩
        · exact mem_tubeSpace_square.2 ⟨hg, hx.2⟩
      exact ⟨hx', by rw [hmap x hx']; exact hx⟩
  refine FramedPictureCell.hom_ext_of_eqOn (OrderHom.ext _ _ rfl) hU (fun x hx => ?_)
    fun x hx t => ?_
  · obtain ⟨h1, h2⟩ := (show x ∈ TubeMap.compSet _ _ from hU.ge hx)
    refine (TubeMap.compMap_of_mem _ _ ⟨h1, h2⟩).trans ?_
    refine (H.picture_ψ hτ hτI h2).trans
      (Eq.trans ?_ (H.picture_ψ (l := 0) _ _ hx).symm)
    exact congrArg (fun y : SpacePoint l =>
      (Fin.snoc (H.φ (Fin.init y.1, τ y.2)) (H.height (Fin.init y.1, τ y.2)) : Fin 3 → ℝ))
      (hmap x h1)
  · obtain ⟨h1, h2⟩ := (show x ∈ TubeMap.compSet _ _ from hU.ge hx)
    refine (Picture.compFrame_of_mem _ _ ⟨h1, h2⟩ t).trans ?_
    refine (congrArg₂ (· * ·) (H.picture_frame hτ hτI h2 t)
      (congrFun (indicator_of_mem (s := (CellOperator.tube (squareVertex l i)).U) h1
        (1 : SpacePoint 0 → unitInterval → Matrix (Fin 3) (Fin 3) ℝ)) t)).trans ?_
    refine (mul_one _).trans (Eq.trans ?_ (H.picture_frame (l := 0) _ _ hx t).symm)
    exact congrArg (fun y : SpacePoint l => H.frame (Fin.init y.1, τ y.2) t) (hmap x h1)

namespace GroupExample

variable {A : Type} [AddCommGroup A]

/-- The element of a flat picture. -/
def squareValue (δ : Family A K) (D : FlatSheets K) : A :=
  (δ (square 0) D.picture).1 (fun _ => 0) (fun _ => Fin.last _)

/-- The element only depends on the data over the set. -/
theorem squareValue_congr (δ : Family A K) {D E : FlatSheets K} (hk : D.vertex = E.vertex)
    (hU : D.U = E.U) (hφ : EqOn D.φ E.φ E.U) (hh : EqOn D.height E.height E.U)
    (hF : EqOn D.frame E.frame E.U) : squareValue δ D = squareValue δ E := by
  rw [squareValue, squareValue, FlatSheets.picture_congr hk hU hφ hh hF]

/-- Homotopic flat pictures have the same element. -/
theorem IsNatural.squareValue_eq {δ : Family A K} (h : IsNatural δ) (H : FlatFamily K) :
    squareValue δ (H.atTime 0) = squareValue δ (H.atTime 1) := by
  let τ : ExtSimplex 1 → ℝ := fun s => Real.smoothTransition (s.1 1)
  have hτ : ExtSimplex.IsSmooth τ :=
    (ExtSimplex.isSmooth_coord 1).comp_contDiff Real.smoothTransition.contDiff
  have hτI : ∀ s, τ s ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have key : ∀ (i : Fin 2) (t : unitInterval), τ (ExtSimplex.vertex i) = t →
      squareValue δ (H.atTime t) =
        (δ (square 1) (H.picture hτ hτI)).1 (fun _ => 0) (fun _ => Fin.last _) := by
    intro i t hi
    rw [squareValue, show (H.atTime t).picture = (H.atTime ⟨_, hτI (ExtSimplex.vertex i)⟩).picture
        from
      congrArg (fun u => (H.atTime u).picture) (Subtype.ext hi.symm), ← squareVertex_comp_picture]
    exact h (square 0) (square 1) (squareVertex 1 i) (H.picture hτ hτI) _ _
  rw [key 0 0 ?_, key 1 1 ?_]
  · simp [τ, ExtSimplex.vertex]
  · simp [τ, ExtSimplex.vertex]

end GroupExample

end HigherFusion
