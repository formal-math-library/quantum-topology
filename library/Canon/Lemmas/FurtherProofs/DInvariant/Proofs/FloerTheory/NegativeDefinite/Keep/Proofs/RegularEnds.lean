import Canon.Lemmas.Bordism.BoundarylessEnds
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Frame.Proofs.Trace.AdaptedHeight
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerAnalysis.CobordismMaps.Proofs.Pieces.Interior
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.HandleCalculus.Proofs.Crossing.Collar
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.HandleCalculus.Proofs.Ends.Limits

/-!
# The ends of a bordism without critical points

In the interior of a piece whose height has no critical point a low and a high level are
parametrised by the ends, and every orbit of the pseudo-gradient meets both, each once.  So the
two ends are homeomorphic.

## Main results

* `FurtherProofs.DInvariant.FloerAnalysis.Piece.IsHeight.nonempty_homeomorph`: the ends of such a
  piece.
* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.nonempty_homeomorph_of_regular`: those of
  such a bordism. -/

open Set Function Filter Topology Manifold Canon

open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.DInvariant.FloerAnalysis.Piece

open _root_.FloerAnalysis

open FurtherProofs.DInvariant

open _root_.HandleCalculus FurtherProofs.DInvariant.HandleCalculus

variable {X X' : BasedThreeManifold} {P : Piece X X'}

/-- **The ends of a piece without critical points** are homeomorphic. -/
theorem IsHeight.nonempty_homeomorph (hH : P.IsHeight)
    (hno : ∀ x, ¬Manifold.IsCriticalPoint (𝓡∂ 4) P.fn x) :
    Nonempty (X.carrier ≃ₜ X'.carrier) := by
  have : Nonempty X.carrier := ⟨X.basepoint⟩
  have : Nonempty X'.carrier := ⟨X'.basepoint⟩
  obtain ⟨U, _, _, _, _, _, ι, hι, he, hr⟩ := P.cob.bordism.exists_interior
  set oU := P.cob.bordism.orientation.comap ι (hι.contMDiff.of_le (by simp)) fun u =>
    ((hι u).mfderivToContinuousLinearEquiv (by simp)).bijective
  have hoU : oU.Preserves P.cob.bordism.orientation ι :=
    Manifold.Orientation.preserves_comap _ _ _ _
  obtain ⟨E, -, hE⟩ := hH.exists_ends hι he hr
  obtain ⟨Z, φ, hZ, hφ, hlin, hind⟩ := hH.exists_gradient hι hE
  set f : U → ℝ := fun u => endCoord (P.fn (ι u))
  have hne : ∀ q, Z q ≠ 0 := fun q hq => by
    obtain ⟨i, hi⟩ := hlin q hq
    exact hno _ (hind q i hi).1
  have hpos : ∀ u, 0 < differential (𝓡 4) 𝓘(ℝ, ℝ) f u (Z u) := fun u =>
    hZ.pseudo.pos u fun hc => hne u (hZ.pseudo.eq_zero u hc)
  have hmem : ∀ u, P.fn (ι u) ∈ Ioo (0 : ℝ) 1 := fun u => hH.apply_mem_Ioo hι u
  have hin : ∀ y, (𝓡∂ 4).IsBoundaryPoint (P.cob.bordism.inCollar (halfLineMk 0, y)) := fun y => by
    show _ ∈ (𝓡∂ 4).boundary P.cob.bordism.carrier
    rw [P.cob.bordism.boundary_eq]
    exact .inl ⟨(halfLineMk 0, y), halfLineCoord_mk_of_nonneg le_rfl, rfl⟩
  have hout : ∀ y, (𝓡∂ 4).IsBoundaryPoint (P.cob.bordism.outCollar (halfLineMk 0, y)) := fun y => by
    show _ ∈ (𝓡∂ 4).boundary P.cob.bordism.carrier
    rw [P.cob.bordism.boundary_eq]
    exact .inr ⟨(halfLineMk 0, y), halfLineCoord_mk_of_nonneg le_rfl, rfl⟩
  obtain ⟨a₀, j₀, -, hj₀, -⟩ := exists_levelSection (m := 3) (oL := X.orientation)
    (oA := P.cob.bordism.orientation) (oU := oU) P.cob.bordism.isLocalDiffeomorph_inCollar
    P.cob.bordism.injective_inCollar hin hH.contMDiff (fun x => (hH.mem_Icc x).1)
    (fun y => (hH.eq_zero_iff _).2 ⟨y, rfl⟩) (fun x hx => (hH.eq_zero_iff x).1 hx)
    (fun y => hno _) hι he hr hmem P.cob.bordism.preserves_inCollar hoU hφ hE.isMorse.1
    one_pos (fun u _ => hpos u) 0
  have hrev : (fun u => endCoord (1 - P.fn (ι u))) = fun u => -f u :=
    funext fun u => BordismB.endCoord_one_sub _
  obtain ⟨a₁, j₁, -, hj₁, -⟩ := exists_levelSection (m := 3) (oL := X'.orientation)
    (oA := -P.cob.bordism.orientation) (oU := -oU) (g := fun x => 1 - P.fn x)
    P.cob.bordism.isLocalDiffeomorph_outCollar P.cob.bordism.injective_outCollar hout
    (contMDiff_const.sub hH.contMDiff) (fun x => sub_nonneg.2 (hH.mem_Icc x).2)
    (fun y => sub_eq_zero.2 ((hH.eq_one_iff _).2 ⟨y, rfl⟩).symm)
    (fun x hx => (hH.eq_one_iff x).1 (sub_eq_zero.1 hx).symm)
    (fun y hc => hno _ ((Manifold.isCriticalPoint_const_sub_iff 1).1 hc))
    hι he hr (fun u => ⟨sub_pos.2 (hmem u).2, sub_lt_self 1 (hmem u).1⟩)
    P.cob.bordism.reverses_outCollar
    (fun u => Manifold.Orientation.preservesAt_neg_neg_iff.2 (hoU u)) hφ.reverse
    (hrev ▸ hE.isMorse.1.neg) one_pos
    (fun u _ => by
      rw [hrev]
      exact (hpos u).trans_eq (((neg_neg _).symm.trans
        (congrArg Neg.neg ((differential (𝓡 4) 𝓘(ℝ, ℝ) f u).map_neg (Z u)).symm)).trans
          (DFunLike.congr_fun (mfderiv_neg (f := f) (x := u)) (-Z u)).symm))
    0
  have hcut : (fun u => -(endCoord (1 - P.fn (ι u)) - a₁)) = fun u => f u - -a₁ :=
    funext fun u => by rw [BordismB.endCoord_one_sub]; ring
  have hj₁' := hcut ▸ hj₁.ofNegField
  have h₀ : range (orbitMap φ j₀) = univ := eq_univ_of_forall fun x => by
    rw [hj₀.range_orbitMap hφ,
      hZ.mem_crossed_iff hE hφ hj₀.isFlowCut (hE.isTame.isStdCut_sub_const a₀)]
    exact ⟨fun a ha _ => absurd ha (hne a), fun b hb _ => absurd hb (hne b)⟩
  have h₁ : range (orbitMap φ j₁) = univ := eq_univ_of_forall fun x => by
    rw [hj₁'.range_orbitMap hφ,
      hZ.mem_crossed_iff hE hφ hj₁'.isFlowCut (hE.isTame.isStdCut_sub_const (-a₁))]
    exact ⟨fun a ha _ => absurd ha (hne a), fun b hb _ => absurd hb (hne b)⟩
  let e₀ := (hj₀.isLocalDiffeomorph_orbitMap hφ rfl).diffeomorphOfBijective
    ⟨hj₀.injective_orbitMap hφ, range_eq_univ.1 h₀⟩
  let e₁ := (hj₁'.isLocalDiffeomorph_orbitMap hφ rfl).diffeomorphOfBijective
    ⟨hj₁'.injective_orbitMap hφ, range_eq_univ.1 h₁⟩
  have he₀ : ∀ t s z, φ t (e₀ (s, z)) = e₀ (t + s, z) := fun t s z => flow_orbitMap hφ t s z
  have he₁ : ∀ t s z, φ t (e₁ (s, z)) = e₁ (t + s, z) := fun t s z => flow_orbitMap hφ t s z
  refine ⟨{
      toFun := fun y => (e₁.symm (e₀ (0, y))).2
      invFun := fun z => (e₀.symm (e₁ (0, z))).2
      left_inv := fun y => ?_
      right_inv := fun z => ?_
      continuous_toFun := continuous_snd.comp (e₁.symm.continuous.comp
        (e₀.continuous.comp (continuous_const.prodMk continuous_id)))
      continuous_invFun := continuous_snd.comp (e₀.symm.continuous.comp
        (e₁.continuous.comp (continuous_const.prodMk continuous_id))) }⟩
  · obtain ⟨⟨t, z⟩, hz⟩ : ∃ q, e₁ q = e₀ (0, y) := e₁.surjective _
    show (e₀.symm (e₁ (0, (e₁.symm (e₀ (0, y))).2))).2 = y
    rw [← hz, e₁.symm_apply_apply]
    have : e₁ (0, z) = e₀ (-t, y) := by
      rw [← neg_add_cancel t, ← he₁, hz, he₀, add_zero]
    rw [this, e₀.symm_apply_apply]
  · obtain ⟨⟨t, y⟩, hy⟩ : ∃ q, e₀ q = e₁ (0, z) := e₀.surjective _
    show (e₁.symm (e₀ (0, (e₀.symm (e₁ (0, z))).2))).2 = z
    rw [← hy, e₀.symm_apply_apply]
    have : e₀ (0, y) = e₁ (-t, z) := by
      rw [← neg_add_cancel t, ← he₀, hy, he₁, add_zero]
    rw [this, e₁.symm_apply_apply]

end FurtherProofs.DInvariant.FloerAnalysis.Piece

namespace FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

open FurtherProofs.DInvariant

open _root_.FloerAnalysis FurtherProofs.DInvariant.FloerAnalysis

/-- **The ends of a bordism without critical points.**  If an adapted Morse function of a
connected bordism has no critical point, its two non-empty ends are homeomorphic. -/
theorem nonempty_homeomorph_of_regular {M N : BordismB.ClosedOrientedManifold 3}
    [ConnectedSpace M.carrier] [ConnectedSpace N.carrier] {W : BordismB M N} [PathConnectedSpace W.carrier]
    (F : BordismB.AdaptedMorseFunction W)
    (hno : ∀ x, ¬Manifold.IsCriticalPoint (𝓡∂ 4) F.toFun x) :
    Nonempty (M.carrier ≃ₜ N.carrier) := by
  let X : BasedThreeManifold :=
    { carrier := M.carrier, orientation := M.orientation, basepoint := Classical.arbitrary _ }
  let X' : BasedThreeManifold :=
    { carrier := N.carrier, orientation := N.orientation, basepoint := Classical.arbitrary _ }
  let P : Piece X X' :=
    { cob := { bordism := W, arc := (PathConnectedSpace.joined _ _).somePath }, fn := F.toFun }
  exact Piece.IsHeight.nonempty_homeomorph (P := P) (Piece.isHeight_toFun P.cob F) hno

end FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

end
