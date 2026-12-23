/-
An open null bordism of a map of a closed 3-manifold to the circle.
-/
import Mathlib.CategoryTheory.Sites.ConcreteSheafification
import Canon.Lemmas.Manifold.CollarCollapse
import Canon.Lemmas.FurtherProofs.RationalSurgery.BordismPresentation.Signature.FourBound.Interior
import Canon.Lemmas.FurtherProofs.RationalSurgery.CassonGordon.Bordism.Proofs.TorusNull
import Canon.Lemmas.FurtherProofs.RationalSurgery.CassonGordon.Model.EndGluing
import Mathlib.Geometry.Manifold.Sheaf.Basic

/-!
# An open null bordism of a map to the circle

When closed oriented 3-manifolds bound, every map of one of them to the circle extends over an
open oriented 4-manifold with that manifold as its end, constant along the end.

## Main results

* `Knot.CassonGordon.exists_nullEnd`.
-/

open Set Function Topology BordismB FurtherProofs.RationalSurgery.BordismB
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.RationalSurgery.Knot.CassonGordon

/-- The height in a collar of the point `t` of the line. -/
def collarHeight (t : ℝ) : ℝ := (1 + Real.exp t)⁻¹

/-- The heights lie in the open unit interval. -/
theorem collarHeight_mem (t : ℝ) : collarHeight t ∈ Ioo 0 1 :=
  ⟨by unfold collarHeight; positivity,
    inv_lt_one_of_one_lt₀ (by have := Real.exp_pos t; linarith)⟩

/-- The heights decrease. -/
theorem strictAnti_collarHeight : StrictAnti collarHeight := fun a b h =>
  inv_strictAnti₀ (by positivity) (by linarith [Real.exp_lt_exp.2 h])

/-- Every height is attained. -/
theorem exists_collarHeight_eq {u : ℝ} (h0 : 0 < u) (h1 : u < 1) : ∃ t, collarHeight t = u := by
  refine ⟨Real.log (u⁻¹ - 1), ?_⟩
  rw [collarHeight, Real.exp_log (sub_pos.2 ((one_lt_inv₀ h0).2 h1))]
  ring_nf
  exact inv_inv u

/-- The line times a manifold onto the part of a collar below height one. -/
theorem isLocalDiffeomorph_collarHeight {N : Type} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] :
    IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 3)) ((𝓡∂ 1).prod (𝓡 3)) ∞
      fun p : ℝ × N => (Manifold.halfLineMk (collarHeight p.1), p.2) := fun p =>
  Manifold.isRealCoord_real.isLocalDiffeomorphAt_prod (I := 𝓡 3) (N := N)
    Manifold.isRealCoord_halfLine (U := univ) (V := Ioo 0 1) isOpen_univ isOpen_Ioo
    (φ := collarHeight) (ψ := fun u => Real.log (u⁻¹ - 1))
    ((contDiff_const.add Real.contDiff_exp).inv fun t => by positivity).contDiffOn
    (((contDiffOn_id.inv fun u hu => hu.1.ne').sub contDiffOn_const).log fun u hu =>
      (sub_pos.2 ((one_lt_inv₀ hu.1).2 hu.2)).ne')
    (fun t _ _ => ⟨collarHeight_mem t, (collarHeight_mem t).1.le⟩)
    (fun _ _ _ => ⟨trivial, trivial⟩)
    (fun t _ _ => by simp [collarHeight])
    (fun u hu _ => by
      rw [collarHeight, Real.exp_log (sub_pos.2 ((one_lt_inv₀ hu.1).2 hu.2))]
      ring_nf
      exact inv_inv u)
    (p := p) trivial

/-- **An open null bordism with the map**, as closed oriented 3-manifolds bound. -/
theorem exists_nullEnd
    (hpt : ∀ L : ClosedOrientedManifold 3,
      SingularBordismGroup.mk (ContinuousMap.const L.carrier PUnit.unit.{1}) = 0)
    (N : ClosedOrientedManifold 3) (f : C(N.carrier, Circle)) :
    ∃ (W : Type) (_ : TopologicalSpace W) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 4)) W)
      (_ : IsManifold (𝓡 4) ∞ W) (_ : Manifold.Orientation (𝓡 4) W) (F : C(W, Circle))
      (c : N.carrier × ℝ → W), T2Space W ∧
      IsLocalDiffeomorph ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡 4) ∞ c ∧
      CassonGordon.IsCylinderEnd c ∧ ∀ p, F (c p) = f p.1 := by
  obtain ⟨V, G, -, hG⟩ := SingularBordismGroup.mk_eq_mk_iff.1
    ((SingularBordismGroup.mk_emptyMap (X := Circle) (d := 3)).trans
      (SingularBordismGroup.mk_eq_zero_of_circle hpt f).symm)
  let κ : EuclideanHalfSpace 1 × N.carrier → V.carrier := V.outCollar
  have hκd := V.isLocalDiffeomorph_outCollar
  have hκ : IsOpenEmbedding κ :=
    .of_continuous_injective_isOpenMap hκd.isLocalHomeomorph.continuous V.injective_outCollar
      hκd.isLocalHomeomorph.isOpenMap
  have hbdry : ∀ x : V.carrier, x ∈ (𝓡∂ 4).boundary V.carrier →
      ∃ y, κ (Manifold.halfLineMk 0, y) = x := fun x hx => by
    rw [V.boundary_eq] at hx
    rcases hx with ⟨⟨_, e⟩, _, _⟩ | ⟨⟨s, y⟩, hs, rfl⟩
    · exact isEmptyElim e
    · exact ⟨y, congrArg (fun s => κ (s, y)) (Manifold.halfLine_ext (by
        rw [Manifold.halfLineCoord_mk_of_nonneg le_rfl]
        exact hs.symm))⟩
  have hnot : ∀ q : EuclideanHalfSpace 1 × N.carrier, 0 < Manifold.halfLineCoord q.1 →
      κ q ∉ (𝓡∂ 4).boundary V.carrier := fun q hq hb => by
    obtain ⟨y, hy⟩ := hbdry _ hb
    rw [← hκ.injective hy, Manifold.halfLineCoord_mk_of_nonneg le_rfl] at hq
    exact lt_irrefl _ hq
  let X : TopologicalSpace.Opens V.carrier := ⟨((𝓡∂ 4).boundary V.carrier)ᶜ,
    (ModelWithCorners.isClosed_boundary (n := ∞) (by simp)).isOpen_compl⟩
  have : BoundarylessManifold (𝓡∂ 4) X := ⟨fun x =>
    ModelWithCorners.isInteriorPoint_iff_isInteriorPoint_val.2
      ((ModelWithCorners.isInteriorPoint_or_isBoundaryPoint _).resolve_right x.2)⟩
  obtain ⟨W, _, _, _, oW, Φ, -⟩ := Manifold.exists_euclidean_oriented (𝓡∂ 4)
    finrank_euclideanSpace_fin X (V.orientation.restrictOpens X)
  have : T2Space W := Φ.symm.toHomeomorph.isEmbedding.t2Space
  let c₀ : ℝ × N.carrier → X := fun p => ⟨κ (Manifold.halfLineMk (collarHeight p.1), p.2),
    hnot _ (by
      rw [Manifold.halfLineCoord_mk_of_nonneg (collarHeight_mem _).1.le]
      exact (collarHeight_mem _).1)⟩
  have hc₀ : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡∂ 4) ∞ c₀ := fun p =>
    Manifold.isLocalDiffeomorphAt_of_comp_of_continuousAt
      (Manifold.isLocalDiffeomorph_subtype_val X _)
      ((isLocalDiffeomorph_collarHeight p).comp _ _ (hκd _))
      ((hκ.continuous.comp (isLocalDiffeomorph_collarHeight.contMDiff.continuous)).subtype_mk
        fun _ => (c₀ _).2).continuousAt
  let c : N.carrier × ℝ → W := fun p => Φ (c₀ (p.2, p.1))
  have hinj : Injective c := fun p q h => by
    have h' := Prod.ext_iff.1 (hκ.injective (congrArg Subtype.val (Φ.injective h)))
    refine Prod.ext h'.2 (strictAnti_collarHeight.injective ?_)
    simpa [Manifold.halfLineCoord_mk_of_nonneg (collarHeight_mem _).1.le] using
      congrArg Manifold.halfLineCoord h'.1
  have hcd : IsLocalDiffeomorph ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡 4) ∞ c := fun p =>
    (((Diffeomorph.prodComm (𝓡 3) 𝓘(ℝ, ℝ) N.carrier ℝ ∞).isLocalDiffeomorph p).comp _ _
      (hc₀ _)).comp _ _ (Φ.isLocalDiffeomorph _)
  -- the images of the parts of the end
  have himg : ∀ (S : Set ℝ) (S' : Set ℝ), collarHeight '' S = S' ∩ Ioo 0 1 →
      c '' (univ ×ˢ S) = Φ '' (Subtype.val ⁻¹'
        (κ '' {q | Manifold.halfLineCoord q.1 ∈ S' ∩ Iio 1}) : Set X) := by
    intro S S' hS
    ext w
    constructor
    · rintro ⟨⟨y, t⟩, ⟨-, ht⟩, rfl⟩
      have h := hS.subset ⟨t, ht, rfl⟩
      refine ⟨c₀ (t, y), ⟨(Manifold.halfLineMk (collarHeight t), y), ?_, rfl⟩, rfl⟩
      rw [mem_ofPred_eq, Manifold.halfLineCoord_mk_of_nonneg (collarHeight_mem _).1.le]
      exact ⟨h.1, h.2.2⟩
    · rintro ⟨x, ⟨⟨s, y⟩, ⟨hs, hs1⟩, hx⟩, rfl⟩
      have hpos : 0 < Manifold.halfLineCoord s :=
        (Manifold.halfLineCoord_nonneg s).lt_of_ne fun h => x.2 (by
          rw [← hx, V.boundary_eq]
          exact .inr ⟨(s, y), h.symm, rfl⟩)
      obtain ⟨t, ht, hts⟩ := hS.superset (show Manifold.halfLineCoord s ∈ S' ∩ Ioo 0 1 from
        ⟨hs, hpos, hs1⟩)
      refine ⟨(y, t), ⟨mem_univ _, ht⟩, congrArg Φ (Subtype.ext ?_)⟩
      show κ (Manifold.halfLineMk (collarHeight t), y) = x
      rw [hts, Manifold.halfLineMk_coord, hx]
  have hIci : ∀ a, collarHeight '' Ici a = Iic (collarHeight a) ∩ Ioo 0 1 := fun a => by
    ext u
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨strictAnti_collarHeight.antitone ht, collarHeight_mem t⟩
    · rintro ⟨h, h0, h1⟩
      obtain ⟨t, rfl⟩ := exists_collarHeight_eq h0 h1
      exact ⟨t, strictAnti_collarHeight.le_iff_ge.1 h, rfl⟩
  have hIoi : ∀ a, collarHeight '' Ioi a = Iio (collarHeight a) ∩ Ioo 0 1 := fun a => by
    ext u
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨strictAnti_collarHeight ht, collarHeight_mem t⟩
    · rintro ⟨h, h0, h1⟩
      obtain ⟨t, rfl⟩ := exists_collarHeight_eq h0 h1
      exact ⟨t, strictAnti_collarHeight.lt_iff_gt.1 h, rfl⟩
  have hend : CassonGordon.IsCylinderEnd c := by
    refine ⟨.of_continuous_injective_isOpenMap hcd.isLocalHomeomorph.continuous hinj
      hcd.isLocalHomeomorph.isOpenMap, fun a => ?_, fun a => ?_⟩
    · rw [himg _ _ (hIci a)]
      refine Φ.toHomeomorph.isClosedMap _ (IsClosed.preimage continuous_subtype_val ?_)
      have h := Manifold.isClosed_image_halfLineCoord_le (c := κ) hκ.continuous (collarHeight a)
      rwa [show {q : EuclideanHalfSpace 1 × N.carrier |
        Manifold.halfLineCoord q.1 ∈ Iic (collarHeight a) ∩ Iio 1} =
          {q | Manifold.halfLineCoord q.1 ≤ collarHeight a} from Set.ext fun q =>
        ⟨fun h => h.1, fun h => ⟨h, lt_of_le_of_lt h (collarHeight_mem a).2⟩⟩]
    · rw [himg _ _ (hIoi a), ← image_compl_eq (f := Φ) Φ.bijective, ← preimage_compl]
      refine IsCompact.image ?_ Φ.continuous
      rw [Topology.IsEmbedding.subtypeVal.isCompact_iff, image_preimage_eq_inter_range,
        inter_eq_left.2]
      · refine (IsOpen.isClosed_compl (hκ.isOpenMap _ ?_)).isCompact
        exact IsOpen.preimage (Manifold.continuous_halfLineCoord.comp continuous_fst)
          (isOpen_Iio.inter isOpen_Iio)
      · intro x hx
        refine ⟨⟨x, fun hb => hx ?_⟩, rfl⟩
        obtain ⟨y, rfl⟩ := hbdry x hb
        refine ⟨_, ?_, rfl⟩
        rw [mem_ofPred_eq, Manifold.halfLineCoord_mk_of_nonneg le_rfl]
        exact ⟨(collarHeight_mem a).1, show (0 : ℝ) < 1 from one_pos⟩
  -- the map is made constant on the collar below height one
  let φ : ℝ → ℝ := fun u => min u (max 0 (2 * u - 2))
  have hφ2 : ∀ u, 2 ≤ u → φ u = u := fun u hu =>
    min_eq_left (le_max_of_le_right (by linarith))
  have hφc : Continuous fun w => Manifold.collarTwist κ φ w :=
    (Manifold.continuous_collarTwist_family (T := ℝ) hκ (φ := fun _ => φ) (by fun_prop) (R := 2)
      fun _ => hφ2).comp (Continuous.prodMk_right (0 : ℝ))
  refine ⟨W, inferInstance, inferInstance, inferInstance, oW,
    ⟨fun w => G (Manifold.collarTwist κ φ (Φ.symm w).1), G.continuous.comp (hφc.comp
      (continuous_subtype_val.comp Φ.symm.continuous))⟩, c, inferInstance, hcd, hend, ?_⟩
  rintro ⟨y, t⟩
  show G (Manifold.collarTwist κ φ (Φ.symm (Φ (c₀ (t, y)))).1) = f y
  rw [Φ.symm_apply_apply, Manifold.collarTwist_apply hκ.injective, Manifold.halfLineMap]
  refine Eq.trans ?_ (hG y)
  rw [Manifold.halfLineCoord_mk_of_nonneg (collarHeight_mem _).1.le]
  have h := collarHeight_mem t
  rw [show φ (collarHeight t) = 0 by
    simp only [φ]
    rw [max_eq_left (by linarith [h.2]), min_eq_right h.1.le]]

end FurtherProofs.RationalSurgery.Knot.CassonGordon
