/-
Components of the negative part of the edge of a side that has copies of pieces.
-/
import Canon.Bridge.Proofs.Sutured.Hierarchy.General.EdgeSutures
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.Proofs.LevelCurves
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.Proofs.MappedCopy

/-!
# The rim of a side

When every component of a side is a copy of a piece with sutures on every component of its edge,
each component of the part of the edge where `Im E ≤ 0` holds a point with `E = -1`.

## Main results

* `FurtherProofs.PropertyP.HasCopiesOf.exists_mem_component`
-/

noncomputable section

open Set Filter Function Topology Canon Canon.Sutured
open scoped Manifold ContDiff

namespace FurtherProofs.PropertyP

/-- In a compact connected set each component of the part where a function is not negative holds a
zero of the function, if there is one. -/
theorem exists_eq_zero_mem_connectedComponentIn {X : Type*} [TopologicalSpace X] [T2Space X]
    {K : Set X} (hK : IsCompact K) (hc : IsPreconnected K) {f : X → ℝ} (hf : Continuous f) {w z : X}
    (hw : w ∈ K) (hfw : f w = 0) (hz : z ∈ K) (hfz : 0 ≤ f z) :
    ∃ v ∈ connectedComponentIn {y | y ∈ K ∧ 0 ≤ f y} z, f v = 0 := by
  by_contra! hne
  set T : Set X := {y | y ∈ K ∧ 0 ≤ f y}
  have hT : IsCompact T := hK.inter_right (isClosed_le continuous_const hf)
  have : CompactSpace T := isCompact_iff_compactSpace.1 hT
  have h1 : {t : T | f t = 0} ∩
      ⋂ s : {s : Set T // IsClopen s ∧ (⟨z, hz, hfz⟩ : T) ∈ s}, (s : Set T) = ∅ := by
    rw [← connectedComponent_eq_iInter_isClopen, eq_empty_iff_forall_notMem]
    refine fun t ht => hne t ?_ ht.1
    rw [connectedComponentIn_eq_image (show z ∈ T from ⟨hz, hfz⟩)]
    exact mem_image_of_mem _ ht.2
  obtain ⟨J, hJ⟩ := (isClosed_eq (hf.comp continuous_subtype_val)
    continuous_const).isCompact.elim_finite_subfamily_closed _ (fun s => s.2.1.1) h1
  have hU : IsClopen (⋂ s ∈ J, (s : Set T)) := isClopen_biInter_finset fun s _ => s.2.1
  obtain ⟨O, hO, hOU⟩ := isOpen_induced_iff.1 hU.isOpen
  have h2 : ∀ t : T, (t : X) ∈ O → 0 < f t := fun t ht => t.2.2.lt_of_ne fun h3 =>
    eq_empty_iff_forall_notMem.1 hJ t ⟨h3.symm, hOU.subset ht⟩
  have hzO : z ∈ O :=
    hOU.superset (mem_iInter₂.2 fun s _ => s.2.2 : (⟨z, hz, hfz⟩ : T) ∈ ⋂ s ∈ J, (s : Set T))
  obtain ⟨v, hv, ⟨hv1, hv2⟩, hv3⟩ := hc (O ∩ {y | 0 < f y})
    (Subtype.val '' (⋂ s ∈ J, (s : Set T)))ᶜ (hO.inter (isOpen_lt continuous_const hf))
    (hU.isClosed.isCompact.image continuous_subtype_val).isClosed.isOpen_compl
    (fun y hy => (em (y ∈ Subtype.val '' (⋂ s ∈ J, (s : Set T)))).imp (fun ⟨t, ht, hty⟩ =>
      hty ▸ ⟨hOU.superset ht, h2 t (hOU.superset ht)⟩) id)
    ⟨z, hz, hzO, h2 ⟨z, hz, hfz⟩ hzO⟩
    ⟨w, hw, fun ⟨t, ht, htw⟩ => (h2 t (hOU.superset ht)).ne' (htw ▸ hfw)⟩
  exact hv3 ⟨⟨v, hv, hv2.le⟩, hOU.subset hv1, rfl⟩

variable {M N : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] {h : N → ℝ} {E : N → ℂ}
  {P : Piece M} {W : TopologicalSpace.Opens M} {j : W → N} {a : ℝ}

/-- A point of a copy on the edge of the side comes from the edge of the piece. -/
theorem IsMappedCopy.mem_edge (H : IsMappedCopy P W j a h E) (hh : Chartwise.IsCompactSide h)
    {z : W} (hz : h (j z) = 0) : (z : M) ∈ P.edge := by
  refine le_antisymm (not_lt.1 fun h1 => ?_) ((H.nonneg_iff z).1 hz.ge)
  have hO : IsOpen {w : W | 0 < P.height w} := isOpen_lt continuous_const
    (P.isCompactSide.contMDiff.continuous.comp continuous_subtype_val)
  obtain ⟨_, ⟨w, hw, rfl⟩, hw0⟩ := mem_closure_iff.1
    (mem_closure_neg hh.contMDiff hz (hh.regular _ hz)) _
    (H.isLocalDiffeomorph.isOpenMap _ hO) (mem_image_of_mem j h1)
  exact ((H.nonneg_iff w).2 (show 0 ≤ P.height w from le_of_lt hw)).not_gt hw0

/-- **Components of the part of the edge where `Im E ≤ 0`** hold points with `E = -1` in a copy of a
piece with sutures on every component of its edge. -/
private theorem IsMappedCopy.exists_mem_component [T2Space M] (Hj : IsMappedCopy P W j a h E)
    (hP : P.HasEdgeSutures) (H : TurnsOutside h E) {z : W} (hx : h (j z) = 0)
    (hE : (E (j z)).im ≤ 0) :
    (connectedComponentIn {y | h y = 0 ∧ (E y).im ≤ 0} (j z) ∩ {y | E y = -1}).Nonempty := by
  have hz := Hj.mem_edge H.isCompactSide hx
  obtain ⟨w, hwK, hw⟩ := hP z hz
  have hsign : ∀ y : W, (y : M) ∈ P.edge → ((E (j y)).im ≤ 0 ↔ 0 ≤ a * P.sign y) := by
    intro y hy
    obtain ⟨h1, h2⟩ := Hj.sign_iff y hy
    rcases mul_self_eq_one_iff.1 ((sq a).symm.trans Hj.sq_eq_one) with rfl | rfl
    · rw [one_mul] at h1 ⊢
      rw [le_iff_lt_or_eq, le_iff_lt_or_eq, h1, eq_comm (a := (0 : ℝ)), h2]
    · rw [← not_lt, neg_one_mul, neg_nonneg, ← not_lt, h1, neg_one_mul, neg_lt_zero]
  -- the component of the edge of the piece
  set K := closure (connectedComponentIn P.edge (z : M))
  have hKE : K ⊆ P.edge := closure_minimal (connectedComponentIn_subset _ _)
    (isClosed_eq P.isCompactSide.contMDiff.continuous continuous_const)
  have hzK : (z : M) ∈ K := subset_closure (mem_connectedComponentIn hz)
  obtain ⟨v, hv, hv0⟩ := exists_eq_zero_mem_connectedComponentIn
    (P.isCompactSide.isCompact.of_isClosed_subset isClosed_closure fun y hy => (hKE hy).ge)
    isPreconnected_connectedComponentIn.closure (f := fun y => a * P.sign y)
    (continuous_const.mul P.contMDiff_sign.continuous) (subset_closure hwK) (by simp [hw.2]) hzK
    ((hsign z hz).1 hE)
  set C := connectedComponentIn {y | y ∈ K ∧ 0 ≤ a * P.sign y} (z : M)
  have hCK : C ⊆ {y | y ∈ P.edge ∧ 0 ≤ a * P.sign y} := fun y hy =>
    (connectedComponentIn_subset _ _ hy).imp_left fun h1 => hKE h1
  have hCW : ∀ y ∈ C, y ∈ W := fun y hy => Hj.side_subset (hCK hy).1.ge
  have hCj : IsPreconnected (j '' {y : W | (y : M) ∈ C}) := by
    refine IsPreconnected.image ?_ j Hj.isLocalDiffeomorph.contMDiff.continuous.continuousOn
    refine (Topology.IsInducing.subtypeVal.isPreconnected_image).1 ?_
    have e : (Subtype.val : W → M) '' {y : W | (y : M) ∈ C} = C :=
      Set.ext fun y => ⟨fun ⟨t, ht, hty⟩ => hty ▸ ht, fun hy => ⟨⟨y, hCW y hy⟩, hy, rfl⟩⟩
    exact e.symm ▸ isPreconnected_connectedComponentIn
  have hzC : (z : M) ∈ C := mem_connectedComponentIn ⟨hzK, (hsign z hz).1 hE⟩
  refine ⟨j ⟨v, hCW v hv⟩, hCj.subset_connectedComponentIn (mem_image_of_mem j hzC) ?_
    (mem_image_of_mem j hv), ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact ⟨Hj.height_eq_zero H.isCompactSide.contMDiff.continuous (hCK hy).1,
      (hsign y (hCK hy).1).2 (hCK hy).2⟩
  · have h1 : P.sign v = 0 := by
      rcases mul_eq_zero.1 hv0 with h2 | h2
      · exact absurd Hj.sq_eq_one (by simp [h2])
      · exact h2
    have h2 := Hj.height_eq_zero H.isCompactSide.contMDiff.continuous (x := ⟨v, hCW v hv⟩)
      (hCK hv).1
    exact eq_neg_one_of_im_eq_zero (H.norm_eq_one _) (H.re_neg _ h2.ge)
      ((Hj.sign_iff ⟨v, hCW v hv⟩ (hCK hv).1).2.1 h1)

/-- **Components of the part of the edge where `Im E ≤ 0`** hold points with `E = -1`. -/
theorem HasCopiesOf.exists_mem_component {S : Set PlacedPiece}
    (hS : ∀ P ∈ S, P.piece.HasEdgeSutures) (H : TurnsOutside h E) (hc : HasCopiesOf S h E) {x : N}
    (hx : h x = 0) (hE : (E x).im ≤ 0) :
    (connectedComponentIn {y | h y = 0 ∧ (E y).im ≤ 0} x ∩ {y | E y = -1}).Nonempty := by
  obtain ⟨P, hP, W, j, a, Hj, z, rfl⟩ := hc x hx.ge
  exact Hj.exists_mem_component (hS P hP) H hx hE

end FurtherProofs.PropertyP

end
