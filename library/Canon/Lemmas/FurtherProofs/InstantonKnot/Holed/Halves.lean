/-
The halves of the product of a closed surface and a torus.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.KeptMetric
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.SliceFieldSum
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.CylinderProduct
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.LineSections
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.LineTensor
import Canon.Lemmas.FurtherProofs.InstantonKnot.Holed.Collar
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.JoinedProducts
import Canon.Lemmas.FurtherProofs.InstantonKnot.Wall.Torus

/-!
# Halves of the product of a surface and a torus

A surface with a hole, times the torus, has one cylindrical end.  Its slice is the product of a
circle and the torus, with the bundle of a line `g` over the torus.

## Main definition

* `FurtherProofs.InstantonKnot.lineSlice`: the slice.

## Main result

* `FurtherProofs.InstantonKnot.HoledMetric.exists_ends`: bundles over the half which consist of a
  given line, with this end.
-/

open scoped Manifold ContDiff
open Set Manifold Metric
open Manifold (FlatTorus)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {g : FlatTorus 2 → Matrix (Fin 2) (Fin 2) ℂ}

/-- The line `g` over the product of the circle and the torus. -/
theorem isLineField_slice (hg : IsLineField (𝓡 2) g) : IsLineField ((𝓡 1).prod (𝓡 2))
    fun p : FlatTorus 1 × FlatTorus 2 => tensorLine (.single (0 : Fin 2) 0 1) (g p.2) :=
  IsLineField.tensor ⟨fun _ _ => contMDiff_const, fun _ => ⟨_, projectsOnto_single 0⟩⟩
    (hg.comp contMDiff_snd)

/-- The product of a circle and a torus, with the bundle which consists of the line `g`. -/
theorem exists_lineSlice (hg : IsLineField (𝓡 2) g) :
    ∃ (T : MetricFrame ((𝓡 1).prod (𝓡 2)) (FlatTorus 1 × FlatTorus 2) 3) (F : QuaternionBundle T),
      T.frame = ((unitTorus 1).prod squareTorus).frame ∧ (∀ k x, T.turn k x = 1) ∧
        F.ConsistsOf fun p => tensorLine (.single (0 : Fin 2) 0 1) (g p.2) := by
  obtain ⟨ι, _, s, hs, h, F, hF⟩ :=
    (isLineField_slice hg).exists_consistsOf (n := 3) ((unitTorus 1).prod squareTorus)
  refine ⟨_, F, rfl, fun k x => ?_, hF⟩
  show (productTurn 1 1 : Matrix (Fin (1 + 2)) (Fin (1 + 2)) ℝ) = 1
  simp [productTurn]

/-- The product of a circle and a torus, with the bundle which consists of the line `g`. -/
def lineSlice (hg : IsLineField (𝓡 2) g) : SliceDatum ((𝓡 1).prod (𝓡 2)) where
  Slice := FlatTorus 1 × FlatTorus 2
  frame := (exists_lineSlice hg).choose
  bundle := (exists_lineSlice hg).choose_spec.choose
  term := 0

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [CompactSpace X]
  {m : ℕ} {c : BoundaryCoordinates X m} {i : Fin m} {r ε : ℝ}

section Hole

variable (S : HoledMetric c i r ε) (hε : ε * ε = 1) (hr : 0 < r)
  (hc : closedBall 0 (Real.exp (3 * r)) ⊆ (c.coord i).target) {s : ℝ} (hs : -2 < s)
include hr hc hs

omit [RiemannSurface X] [CompactSpace X] in
private theorem closedBall_subset_target :
    closedBall 0 (Real.exp (r * holeRadius s)) ⊆ (c.coord i).target :=
  (closedBall_subset_closedBall
    (Real.exp_le_exp.2 (by nlinarith [holeRadius_lt_three hs.le]))).trans hc

include hε

omit [CompactSpace X] in
private theorem isClosed_image_map : IsClosed (S.map '' {p | s ≤ ε * p.1}) := by
  rw [S.image_map_eq hε hr hs]
  exact (((isCompact_closedBall _ _).image_of_continuousOn ((c.coord i).continuousOn_symm.mono
    (closedBall_subset_target hr hc hs))).isClosed).preimage continuous_subtype_val

/-- The surface without the late part of the cylinder is compact. -/
private theorem isCompact_compl_image_map : IsCompact (S.map '' {p | s < ε * p.1})ᶜ := by
  have h1 : IsOpen ((c.coord i).symm '' ball 0 (Real.exp (r * holeRadius (s + 1)))) :=
    (c.coord i).isOpen_image_symm_of_subset_target isOpen_ball
      (ball_subset_closedBall.trans (closedBall_subset_target hr hc (by linarith)))
  have h2 : IsOpen {p : ℝ × FlatTorus 1 | s < ε * p.1} := isOpen_lt continuous_const (by fun_prop)
  refine (Topology.IsInducing.subtypeVal.isCompact_preimage' h1.isClosed_compl.isCompact
    fun x hx => ?_).of_isClosed_subset (S.map.isOpen_image_of_subset_source h2
      fun p hp => (S.mem_source p).2 (hs.trans hp)).isClosed_compl fun x hx h => hx ?_
  · exact ⟨⟨x, fun ⟨w, hw, h⟩ => hx ⟨w, mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hw).trans_lt
      (Real.one_lt_exp_iff.2 (mul_pos hr (holeRadius_pos _)))), h⟩⟩, rfl⟩
  · obtain ⟨p, hp, rfl⟩ := (S.image_map_eq hε hr (s := s + 1) (by linarith)).ge
      (image_mono ball_subset_closedBall h)
    exact ⟨p, (lt_add_one s).trans_le hp, rfl⟩

end Hole

variable {N : Empty → SliceDatum ((𝓡 1).prod (𝓡 2))} {ε' : Empty → ℝ}

/-- **A half**: a surface with a hole, times the torus, with a bundle that consists of a line which
is `g` near the hole. -/
theorem HoledMetric.exists_ends (S : HoledMetric c i r ε) (hε : ε * ε = 1) (hr : 0 < r)
    (hc : closedBall 0 (Real.exp (3 * r)) ⊆ (c.coord i).target) (hg : IsLineField (𝓡 2) g)
    {P : holedSurface c i × FlatTorus 2 → Matrix (Fin (2 * 2)) (Fin (2 * 2)) ℂ}
    (hP : IsLineField (𝓘(ℝ, ℂ).prod (𝓡 2)) P)
    (hS : ∀ t y q, -1 ≤ ε * t → P (S.map (t, y), q) = tensorLine (.single (0 : Fin 2) 0 1) (g q)) :
    ∃ (T : MetricFrame (𝓘(ℝ, ℂ).prod (𝓡 2)) (holedSurface c i × FlatTorus 2) 4)
      (F : QuaternionBundle T)
      (W : F.Ends (Sum.elim (fun _ : Unit => lineSlice hg) N) (Sum.elim (fun _ => ε) ε')),
      T.frame = (S.frame.prod squareTorus).frame ∧ F.ConsistsOf P ∧
        (∀ κ, (S.frame.prod squareTorus).HasPlaneFactor κ → T.HasPlaneFactor κ) ∧
          ∀ t y q, 0 < ε * t → (W.endAt (.inl ())).map (t, y, q) = (S.map (t, y), q) := by
  have := ChartedSpace.secondCountable_of_sigmaCompact ℂ X
  have := ChartedSpace.locallyCompactSpace ℂ (holedSurface c i)
  obtain ⟨ι, _, s, hs, h, F, hF⟩ := hP.exists_consistsOf (n := 4) (S.frame.prod squareTorus)
  obtain ⟨hT, -, hK⟩ := (exists_lineSlice hg).choose_spec.choose_spec
  let e₀ : OpenPartialHomeomorph (ℝ × FlatTorus 1 × FlatTorus 2) (holedSurface c i × FlatTorus 2) :=
    (Homeomorph.prodAssoc ℝ (FlatTorus 1) (FlatTorus 2)).symm.toOpenPartialHomeomorph.trans
      (((translate (FlatTorus 1) (-ε)).trans S.map).prod (.refl (FlatTorus 2)))
  have he₀ : (exists_lineSlice hg).choose.cylinder.IsIdentification
      ((S.frame.prod squareTorus).refine hs h) e₀ :=
    (((unitTorus 1).isIdentification_translate (-ε)).trans S.isIdentification).prod_cylinder
      (T := S.frame) (U' := (S.frame.prod squareTorus).refine hs h) hT rfl
  have hpos : IsOpen {p : ℝ × FlatTorus 1 × FlatTorus 2 | 0 < ε * p.1} :=
    isOpen_lt continuous_const (by fun_prop)
  let e : OpenPartialHomeomorph (ℝ × FlatTorus 1 × FlatTorus 2) (holedSurface c i × FlatTorus 2) :=
    e₀.restrOpen _ hpos
  have he (p) : p ∈ e.source ↔ 0 < ε * p.1 := by
    refine and_iff_right_of_imp fun hp => ⟨mem_univ _, ⟨mem_univ _, (S.mem_source _).2 ?_⟩,
      mem_univ _⟩
    show -2 < ε * (p.1 + -ε)
    rw [mul_add, mul_neg, hε]
    linarith [show 0 < ε * p.1 from hp]
  have himage (A : Set ℝ) :
      e '' {p | ε * p.1 ∈ A} = Prod.fst ⁻¹' (S.map '' {p | ε * p.1 + 1 ∈ A}) := by
    ext ⟨x, q⟩
    constructor
    · rintro ⟨⟨t, y, q'⟩, ht, h⟩
      have h1 : ε * (t + -ε) + 1 = ε * t := by rw [mul_add, mul_neg, hε, neg_add_cancel_right]
      exact ⟨(t + -ε, y), (mem_of_eq_of_mem h1 ht : _ ∈ A), congrArg Prod.fst h⟩
    · rintro ⟨⟨t, y⟩, ht, rfl⟩
      have h1 : ε * (t + ε) = ε * t + 1 := by rw [mul_add, hε]
      exact ⟨(t + ε, y, q), (mem_of_eq_of_mem h1 ht : _ ∈ A),
        Prod.ext (congrArg (fun t => S.map (t, y)) (add_neg_cancel_right t ε)) rfl⟩
  have heK : (exists_lineSlice hg).choose_spec.choose.cylinder.AgreesAlong F.toMetricBundle e :=
    hK.cylinder.agreesAlong hF (he₀.isPositive.restrOpen hpos) (fun p hp => by
      refine (hS (p.1 + -ε) p.2.1 p.2.2 ?_).symm
      rw [mul_add, mul_neg, hε]
      linarith [(he p).1 hp]) fun _ _ => rfl
  obtain ⟨G, W, hG, hFG, hW⟩ := F.exists_ends_of_isIdentification (κ := Unit ⊕ Empty)
    (N := Sum.elim (fun _ : Unit => lineSlice hg) N) (ε := Sum.elim (fun _ => ε) ε')
    (e := fun k => Sum.rec (fun _ => e) (fun k => k.elim) k) (by rintro (_ | ⟨⟨⟩⟩); exact hε)
    (by rintro (_ | ⟨⟨⟩⟩); exact he)
    (by
      rintro (_ | ⟨⟨⟩⟩)
      exact ⟨he₀.contMDiffOn.mono inter_subset_left, he₀.contMDiffOn_symm.mono inter_subset_left,
        fun i p hp => he₀.mfderiv_frame i p hp.1⟩)
    (by rintro (_ | ⟨⟨⟩⟩); exact heK)
    (by
      rintro (_ | ⟨⟨⟩⟩)
      refine (himage (Ici 1)).symm ▸ IsClosed.preimage continuous_fst ?_
      simpa using isClosed_image_map S hε hr hc (s := 0) (by norm_num))
    (by rintro (_ | ⟨⟨⟩⟩) (_ | ⟨⟨⟩⟩) h; exact absurd rfl h) fun R hR => by
      have h1 : IsCompact (e '' {p | R < ε * p.1})ᶜ := by
        have h2 := (isCompact_compl_image_map S hε hr hc (s := R - 1) (by linarith)).prod
          (isCompact_univ (X := FlatTorus 2))
        have h3 := himage (Ioi R)
        simp only [mem_Ioi, ← sub_lt_iff_lt_add] at h3
        rwa [h3, ← preimage_compl, ← prod_univ]
      exact (congrArg (fun s => IsCompact sᶜ) (Subset.antisymm
        (iUnion_subset (by rintro (_ | ⟨⟨⟩⟩); exact subset_rfl))
        (subset_iUnion_of_subset (.inl ()) subset_rfl))).mpr h1
  exact ⟨_, G, W, rfl, hF.of_agreesAlong rfl hFG.symm, fun κ hκ => hκ.refine hs h, fun t y q ht =>
    (hW _ _).trans (Prod.ext (congrArg (fun t => S.map (t, y)) (add_neg_cancel_right t ε)) rfl)⟩

end FurtherProofs.InstantonKnot
