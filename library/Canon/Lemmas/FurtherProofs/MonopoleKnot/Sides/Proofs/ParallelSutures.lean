/-
Pieces with several parallel sutures in the annuli of a taut sutured manifold.
-/
import Canon.Lemmas.Manifold3.SurfaceComponents
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Sides.Proofs.BallComponent
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.Proofs.SidePieces

/-!
# Parallel sutures

Let a piece have the side of a component of a taut balanced sutured manifold in which no component
of `R₊` is a disc, and let its sutures be circles in the annuli, an odd number in each.  Then the
piece is taut: a competitor is a sided height of the sutured manifold, and none of its components is
a disc, as a disc whose rim is a circle of an annulus makes a component of `R₊` a disc.

## Main definitions

* `MonopoleKnot.Sides.HasParallelSutures`

## Main results

* `MonopoleKnot.Sides.isTaut_of_parallel`
-/

noncomputable section

open Set Filter Function Metric Topology TopologicalSpace Canon.Sutured FarFloer.Sutured
open scoped Manifold ContDiff

namespace FurtherProofs.MonopoleKnot.Sides

section Piece

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]

/-- Pieces with one side have one edge. -/
theorem edge_eq_of_side_eq {P Q : Piece N} (h : P.side = Q.side) : P.edge = Q.edge := by
  have key : ∀ P : Piece N, P.edge = P.side \ interior P.side := fun P => by
    rw [show interior P.side = {y | 0 < P.height y} from P.isCompactSide.interior_eq]
    exact Set.ext fun x => ⟨fun h => ⟨ge_of_eq h, (le_of_eq h).not_gt⟩,
      fun h => le_antisymm (not_lt.1 h.2) h.1⟩
  rw [key, key, h]

variable [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N]

/-- The Euler characteristics of the two parts of the edge of a piece add up. -/
theorem hasEulerChar_edge {P : Piece N} {m n : ℤ} (hm : Canon.HasEulerChar P.rMinus m)
    (hn : Canon.HasEulerChar P.rPlus n) : Canon.HasEulerChar P.edge (m + n) := by
  have hh := P.isCompactSide.contMDiff
  have h0 : IsClosed P.edge := isClosed_eq hh.continuous continuous_const
  refine Canon.Sutured.IsLevelSplit.hasEulerChar (O := univ) (G := P.height) (s := P.sign)
    ⟨isOpen_univ, hh, P.contMDiff_sign, P.isCompact_edge,
      h0.inter (isClosed_le P.contMDiff_sign.continuous continuous_const),
      h0.inter (isClosed_le continuous_const P.contMDiff_sign.continuous), ?_, subset_univ _,
      fun _ _ => Iff.rfl, fun x _ hx => and_iff_right hx, fun x _ hx => and_iff_right hx,
      fun x hx => ?_⟩ hm hn
  · exact Set.ext fun x => ⟨fun h => h.elim And.left And.left,
      fun h => (le_total (P.sign x) 0).imp (And.intro h) (And.intro h)⟩
  · exact Canon.surjective_mfderiv_swap_pair (P.contMDiff_sign.mdifferentiableAt (by simp))
      (hh.mdifferentiableAt (by simp)) (P.transverse x hx.1.1 (by
        rw [show P.sign x = 0 from le_antisymm hx.1.2 hx.2.2, abs_zero]
        exact zero_le_one))

end Piece

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]

/-- If `R(γ)` is incompressible and the rim of a disc is a circle of an annulus, then the edge of
the annulus at `R₊` is the rim of a disc in `R(γ)`. -/
theorem exists_disc_surfaceR {γ : Sutured.SuturedManifold o}
    (hI : Manifold3.IsLoopIncompressible γ.surfaceR) {k : closedBall (0 : ℂ) 1 → M}
    (hk : IsEmbedding k) (hkb : ∀ z, k z ∈ (𝓡∂ 3).boundary M ↔ ‖(z : ℂ)‖ = 1)
    {i : Fin γ.numAnnuli} {w : Circle → Circle} (hw : Continuous w) {t : ℝ} (ht : |t| < 1)
    (hkw : ∀ (z : closedBall (0 : ℂ) 1) (v : Circle), (z : ℂ) = v → k z = γ.collar i (w v, t)) :
    ∃ f : closedBall (0 : ℂ) 1 → γ.surfaceR, IsEmbedding f ∧
      ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → ∃ v, (f z : M) = γ.collar i (v, 1) := by
  obtain ⟨ht', ht⟩ := abs_lt.1 ht
  have hwi : Injective w := fun v v' h => by
    have hv : ∀ v : Circle, (v : ℂ) ∈ closedBall (0 : ℂ) 1 := fun v =>
      mem_closedBall_zero_iff.2 (Circle.norm_coe v).le
    have h1 : (⟨v, hv v⟩ : closedBall (0 : ℂ) 1) = ⟨v', hv v'⟩ := hk.injective (by
      rw [hkw _ v rfl, hkw _ v' rfl, h])
    exact Circle.ext (congrArg (fun z : closedBall (0 : ℂ) 1 => (z : ℂ)) h1)
  -- the disc with the part of the annulus between its rim and the edge
  let c : ℂ → Circle := fun z => .exp z.arg
  have hc : ∀ z, (‖z‖ : ℂ) * c z = z := Complex.norm_mul_exp_arg_mul_I
  let u : closedBall (0 : ℂ) 1 → closedBall (0 : ℂ) 1 := fun z =>
    ⟨(max ‖(z : ℂ)‖ (1 / 2))⁻¹ • (z : ℂ), by
      have h : (0 : ℝ) < max ‖(z : ℂ)‖ (1 / 2) := by positivity
      rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg h.le,
        inv_mul_le_one₀ h]
      exact le_max_left _ _⟩
  have hu : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ ≤ 1 / 2 → (u z : ℂ) = 2 * z := fun z hz => by
    simp only [u, max_eq_right hz]
    simp
  let d : closedBall (0 : ℂ) 1 → M := fun z =>
    if ‖(z : ℂ)‖ ≤ 1 / 2 then k (u z) else γ.collar i (w (c z), t + (1 - t) * (2 * ‖(z : ℂ)‖ - 1))
  have hdc : Continuous d := by
    have huc : Continuous u := (((continuous_subtype_val.norm.max continuous_const).inv₀ fun z =>
      ne_of_gt (by positivity)).smul continuous_subtype_val).subtype_mk _
    refine continuous_if_le (by fun_prop) continuous_const (hk.continuous.comp huc).continuousOn
      ((γ.collar i).contMDiff.continuous.comp_continuousOn ((hw.comp_continuousOn
        (IsInducing.subtypeVal.continuousOn_iff.2 (ContinuousOn.congr
          (f := fun z : closedBall (0 : ℂ) 1 => (z : ℂ) / (‖(z : ℂ)‖ : ℂ)) (ContinuousOn.div
            (by fun_prop) (by fun_prop) fun z hz => ?_) fun z hz => ?_))).prodMk (by fun_prop)))
      fun z hz => ?_
    · exact Complex.ofReal_ne_zero.2 (one_half_pos.trans_le hz).ne'
    · exact eq_div_of_mul_eq (Complex.ofReal_ne_zero.2 (one_half_pos.trans_le hz).ne')
        ((mul_comm _ _).trans (hc z))
    · rw [hkw _ (c z) (by rw [hu z hz.le]; nth_rw 1 [← hc z, hz]; push_cast; ring), hz]
      norm_num
  have hcol := (γ.collar_isEmbedding i).injective
  have hd : ∀ z : closedBall (0 : ℂ) 1, 1 / 2 < ‖(z : ℂ)‖ →
      d z = γ.collar i (w (c z), t + (1 - t) * (2 * ‖(z : ℂ)‖ - 1)) := fun z hz => if_neg hz.not_ge
  have hk0 : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ ≤ 1 / 2 → d z ∈ (𝓡∂ 3).boundary M →
      ∃ v, d z = γ.collar i (v, t) := fun z hz h => by
    rw [show d z = k (u z) from if_pos hz] at h ⊢
    exact ⟨_, hkw _ ⟨u z, mem_sphere_zero_iff_norm.2 ((hkb _).1 h)⟩ rfl⟩
  have hne : ∀ z z' : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ ≤ 1 / 2 → 1 / 2 < ‖(z' : ℂ)‖ →
      d z ≠ d z' := fun z z' hz hz' h => by
    rw [hd z' hz'] at h
    obtain ⟨v, hv⟩ := hk0 z hz (h ▸ γ.collar_subset i (mem_range_self _))
    have := congrArg Prod.snd (hcol (hv.symm.trans h))
    nlinarith
  have hdi : Injective d := fun z z' h => by
    rcases le_or_gt ‖(z : ℂ)‖ (1 / 2) with hz | hz <;>
      rcases le_or_gt ‖(z' : ℂ)‖ (1 / 2) with hz' | hz'
    · simp only [d, if_pos hz, if_pos hz'] at h
      have h1 := congrArg (fun z : closedBall (0 : ℂ) 1 => (z : ℂ)) (hk.injective h)
      simp only [hu z hz, hu z' hz'] at h1
      exact Subtype.ext (mul_left_cancel₀ two_ne_zero h1)
    · exact absurd h (hne z z' hz hz')
    · exact absurd h.symm (hne z' z hz' hz)
    · rw [hd z hz, hd z' hz'] at h
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (hcol h)
      have h3 : ‖(z : ℂ)‖ = ‖(z' : ℂ)‖ := by
        have := mul_left_cancel₀ (sub_pos.2 ht).ne' (add_left_cancel h2)
        linarith
      exact Subtype.ext ((hc z).symm.trans ((congrArg₂ (fun (r : ℝ) (v : Circle) => (r : ℂ) * v) h3
        (hwi h1)).trans (hc z')))
  have hR : ∀ v s, γ.collar i (v, s) ∈ γ.surfaceR ↔ 1 ≤ s ∨ s ≤ -1 := fun v s =>
    or_congr (γ.mem_rPlus_iff i (v, s)) (γ.mem_rMinus_iff i (v, s))
  have hdR : d ⁻¹' γ.surfaceR = {z : closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1} := by
    ext z
    have hz1 : ‖(z : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 z.2
    rw [mem_preimage, mem_ofPred_eq]
    rcases le_or_gt ‖(z : ℂ)‖ (1 / 2) with hz | hz
    · refine iff_of_false (fun h => ?_) (by linarith)
      obtain ⟨v, hv⟩ := hk0 z hz (γ.boundary_eq.superset (Or.inl (Or.inl h)))
      rw [hv, hR] at h
      exact h.elim ht.not_ge ht'.not_ge
    · rw [hd z hz, hR]
      constructor
      · rintro (h | h) <;> nlinarith
      · intro h
        left
        rw [h]
        linarith
  obtain ⟨f, hf, hfC⟩ := hI d (hdc.isClosedEmbedding hdi).isEmbedding hdR
  refine ⟨f, hf, fun z hz => ?_⟩
  obtain ⟨z', hz', h⟩ := hfC.subset (mem_image_of_mem f hz)
  have hz' : ‖(z' : ℂ)‖ = 1 := hz'
  refine ⟨w (c z'), h.symm.trans ((hd z' (by rw [hz']; norm_num)).trans ?_)⟩
  rw [hz']
  ring_nf

/-- The piece `P` has the same side as a copy `P₀` of a sutured manifold; it has the signs of `R₊`
and `R₋` there, and its sutures are circles in the annuli. -/
structure HasParallelSutures (γ : Sutured.SuturedManifold o) (P₀ P : Piece N) (e : M → N) :
    Prop where
  /-- The copy of the sutured manifold. -/
  isPieceModel : γ.IsPieceModel P₀ e
  /-- The two pieces have one side. -/
  side_eq : P.side = P₀.side
  /-- The sign is positive on `R₊`. -/
  pos_of_mem : ∀ x ∈ γ.rPlus, 0 < P.sign (e x)
  /-- The sign is negative on `R₋`. -/
  neg_of_mem : ∀ x ∈ γ.rMinus, P.sign (e x) < 0
  /-- In the annuli the zeros of the sign are circles. -/
  eq_zero : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ∀ z w, P.sign (e (γ.collar i (z, t))) = 0 →
    P.sign (e (γ.collar i (w, t))) = 0

namespace HasParallelSutures

variable {γ : Sutured.SuturedManifold o} {P₀ P : Piece N} {e : M → N} {g : N → ℝ}
  (h : HasParallelSutures γ P₀ P e)
include h

/-- The boundary goes to the edge. -/
theorem mem_edge_iff (x : M) : e x ∈ P.edge ↔ x ∈ (𝓡∂ 3).boundary M := by
  rw [edge_eq_of_side_eq h.side_eq, h.isPieceModel.mem_edge_iff]

/-- A competitor is a sided height in the sutured manifold. -/
theorem isSidedHeight_comp (hg : P.IsCompetitor g) : Sutured.NotTaut.IsSidedHeight γ (g ∘ e) where
  contMDiff := hg.contMDiff.comp h.isPieceModel.contMDiff
  neg_of_mem x hx := by
    have hb := (h.mem_edge_iff x).2 (γ.isSide_rMinus.subset_boundary hx)
    have hs := h.neg_of_mem x hx
    exact lt_of_le_of_ne (not_lt.1 fun h' => hs.not_gt ((hg.pos_iff _ hb).1 h'))
      fun h' => hs.ne ((hg.zero_iff _ hb).1 h')
  pos_of_mem x hx := (hg.pos_iff _ ((h.mem_edge_iff x).2 (γ.isSide_rPlus.subset_boundary hx))).2
    (h.pos_of_mem x hx)
  regular x hx := by
    have hed : MDifferentiableAt (𝓡∂ 3) (𝓡 3) e x :=
      (h.isPieceModel.contMDiff x).mdifferentiableAt (by simp)
    have hgd : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) g (e x) :=
      (hg.contMDiff _).mdifferentiableAt (by simp)
    by_cases hb : x ∈ (𝓡∂ 3).boundary M
    · -- the two differentials are independent, and that of the height is zero along the boundary
      have hh : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) P.height (e x) :=
        (P.isCompactSide.contMDiff _).mdifferentiableAt (by simp)
      let A : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × ℝ :=
        (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (P.height y, g y)) (e x)).comp
          (mfderiv (𝓡∂ 3) (𝓡 3) e x)
      have hA : Surjective A := (hg.transverse _ ((h.mem_edge_iff x).2 hb) hx).comp
        (h.isPieceModel.surjective_mfderiv x)
      have hAx : HasMFDerivAt (𝓡∂ 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (P.height (e y), g (e y))) x A :=
        (hh.prodMk_space hgd).hasMFDerivAt.comp x hed.hasMFDerivAt
      have h1 : mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) (P.height ∘ e) x = (ContinuousLinearMap.fst ℝ ℝ ℝ).comp A :=
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasMFDerivAt.comp x hAx).mfderiv
      have h2 : mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) (g ∘ e) x = (ContinuousLinearMap.snd ℝ ℝ ℝ).comp A :=
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasMFDerivAt.comp x hAx).mfderiv
      by_contra! hv
      have hker : ∀ v : EuclideanSpace ℝ (Fin 3), v 0 = 0 → A v = 0 := fun v h0 => by
        refine Prod.ext ?_ ?_
        · have := Manifold.HalfSpace.mfderiv_eq_zero_of_const_on_boundary hb (hh.comp x hed)
            (Eventually.of_forall fun w hw => ((h.mem_edge_iff w).2 hw).trans
              ((h.mem_edge_iff x).2 hb).symm) h0
          rwa [h1] at this
        · have := hv v fun _ => h0
          rwa [h2] at this
      obtain ⟨u, hu⟩ := hA (1, 0)
      obtain ⟨w, hw⟩ := hA (0, 1)
      have h3 := hker (w 0 • u - u 0 • w) (by simp [mul_comm])
      rw [map_sub, map_smul, map_smul, hu, hw] at h3
      have h4 : w 0 = 0 := by simpa using congrArg Prod.fst h3
      have h5 := congrArg Prod.snd ((hker w h4).symm.trans hw)
      exact zero_ne_one h5
    · obtain ⟨w, hw⟩ : ∃ w, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) g (e x) w ≠ 0 := by
        by_contra! h'
        exact hg.regular (e x) (h.side_eq.superset (h.isPieceModel.range_eq.subset
          (mem_range_self x))) hx (ContinuousLinearMap.ext h')
      obtain ⟨v, rfl⟩ := h.isPieceModel.surjective_mfderiv x w
      exact ⟨v, fun h => absurd h hb, by rw [mfderiv_comp x hgd hed]; exact hw⟩

/-- The zero level of the height of a competitor is the competitor, and no component of it is a
sphere. -/
theorem exists_levelHomeomorph_comp [T2Space N] (hg : P.IsCompetitor g) :
    ∃ _ : ↥((g ∘ e) ⁻¹' {0}) ≃ₜ ↥(P.side ∩ g ⁻¹' {0}), ∀ x : ↥((g ∘ e) ⁻¹' {0}),
      IsEmpty (connectedComponent x ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  let η : ↥((g ∘ e) ⁻¹' {0}) ≃ₜ ↥(P.side ∩ g ⁻¹' {0}) :=
    (h.isPieceModel.isEmbedding.homeomorphImage _).trans (Homeomorph.setCongr (by
      rw [preimage_comp, image_preimage_eq_inter_range, h.isPieceModel.range_eq, h.side_eq,
        inter_comm]))
  exact ⟨η, fun x => ⟨fun φ => (hg.not_sphere _ (η x).2).false
    ((Manifold3.connectedComponentSubtypeHomeomorph (η x)).symm.trans
      ((Manifold3.connectedComponentHomeomorph η x).symm.trans φ))⟩⟩

/-- **A competitor has no disc components** if `R(γ)` is incompressible and no component of `R₊` is
a disc: the rim of a disc is a circle of an annulus. -/
theorem discComponents_eq_empty [T2Space N] [SigmaCompactSpace N] [IsManifold (𝓡 3) ∞ N]
    (hT : γ.tori = ∅) (hI : Manifold3.IsLoopIncompressible γ.surfaceR)
    (hD : ∀ x ∈ γ.rPlus, ¬ Nonempty (connectedComponentIn γ.rPlus x ≃ₜ closedBall (0 : ℂ) 1))
    (hg : P.IsCompetitor g) : Surface.discComponents ↥((g ∘ e) ⁻¹' {0}) = ∅ := by
  have hs := h.isSidedHeight_comp hg
  set S : Set M := (g ∘ e) ⁻¹' {0}
  have hS := hs.toIsRegularHeight.isSmoothTwoSidedSurface
  have := hS.locallyConnectedSpace
  refine eq_empty_of_forall_notMem ?_
  rintro _ ⟨s, rfl, ⟨ψ⟩⟩
  let k : closedBall (0 : ℂ) 1 → M := fun z => ((ψ.symm z : S) : M)
  have hk : IsEmbedding k :=
    (IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal).comp ψ.symm.isEmbedding
  have hkb : ∀ z, k z ∈ (𝓡∂ 3).boundary M ↔ ‖(z : ℂ)‖ = 1 := fun z => by
    rw [← Canon.manifoldBoundary_eq_boundary, ← hS.mem_boundary_iff (ψ.symm z : S),
      Canon.mem_manifoldBoundary_iff_of_isOpenEmbedding
        isOpen_connectedComponent.isOpenEmbedding_subtypeVal,
      ← Canon.image_manifoldBoundary ψ.symm, ψ.symm.injective.mem_set_image,
      Canon.mem_manifoldBoundary_closedDisc_iff]
  -- the rim in the collars
  let r : C(Circle, closedBall (0 : ℂ) 1) :=
    ⟨fun z => ⟨z, mem_closedBall_zero_iff.2 (Circle.norm_coe z).le⟩, by fun_prop⟩
  have hrb : ∀ z, k (r z) ∈ (𝓡∂ 3).boundary M := fun z => (hkb _).2 (Circle.norm_coe z)
  have hzero : ∀ x ∈ (𝓡∂ 3).boundary M, g (e x) = 0 ↔ P.sign (e x) = 0 := fun x hx =>
    hg.zero_iff _ ((h.mem_edge_iff x).2 hx)
  have hcol : ∀ z, ∃ q : (Fin γ.numAnnuli × Circle) × ℝ, γ.collar q.1.1 (q.1.2, q.2) = k (r z) ∧
      q.2 ∈ Ioo (-1 : ℝ) 1 := fun z => by
    have h0 := (hzero _ (hrb z)).1 (ψ.symm (r z) : S).2
    have hb := γ.boundary_eq.subset (hrb z)
    rw [hT, union_empty] at hb
    rcases hb with (hb | hb) | hb
    · exact absurd h0 (h.pos_of_mem _ hb).ne'
    · exact absurd h0 (h.neg_of_mem _ hb).ne
    · obtain ⟨i, p, hp, hpz⟩ := mem_iUnion.1 hb
      exact ⟨((i, p.1), p.2), hpz, hp⟩
  choose q hq hq1 using hcol
  have hqc : Continuous q := γ.isOpenEmbedding_collars.isInducing.continuous_iff.2
    (((hk.continuous.comp r.continuous).subtype_mk hrb).congr fun z => Subtype.ext (hq z).symm)
  have hqi : ∀ z, (q z).1.1 = (q 1).1.1 := fun z => PreconnectedSpace.constant inferInstance
    (f := fun z => (q z).1.1) (by fun_prop)
  set i := (q 1).1.1
  -- it is at one height
  have hqt : ∀ z z', ¬ (q z).2 < (q z').2 := fun z z' hlt => by
    have h0 : ∀ t ∈ Icc (q z).2 (q z').2, ∀ w, g (e (γ.collar i (w, t))) = 0 := fun t ht w => by
      obtain ⟨y, rfl⟩ := (isPreconnected_range (f := fun z => (q z).2) (by fun_prop)).Icc_subset
        (mem_range_self z) (mem_range_self z') ht
      rw [hzero _ (γ.collar_subset i (mem_range_self _))]
      refine h.eq_zero i _ (Ioo_subset_Icc_self (hq1 y)) (q y).1.2 w ?_
      rw [← hqi y, hq, ← hzero _ (hrb y)]
      exact (ψ.symm (r y) : S).2
    obtain ⟨m, hm⟩ := exists_between hlt
    have hb := γ.collar_subset i (mem_range_self (1, m))
    obtain ⟨v, hv, hv'⟩ := hs.regular _ (h0 m (Ioo_subset_Icc_self hm) 1)
    refine hv' (Manifold.HalfSpace.mfderiv_eq_zero_of_const_on_boundary hb
      (hs.contMDiff.mdifferentiableAt (by simp)) ?_ (hv hb))
    rw [← eventually_nhdsWithin_iff, ← eventually_nhds_subtype_iff _ ⟨_, hb⟩
      fun y => (g ∘ e) y = (g ∘ e) (γ.collar i (1, m))]
    refine Eventually.filter_mono (γ.isOpenEmbedding_collars.map_nhds_eq ((i, 1), m)).ge
      (eventually_map.2 ?_)
    have h1 : IsOpen {p : (Fin γ.numAnnuli × Circle) × ℝ |
        p.1.1 = i ∧ p.2 ∈ Ioo (q z).2 (q z').2} :=
      ((isOpen_discrete {i}).preimage (by fun_prop)).inter (isOpen_Ioo.preimage continuous_snd)
    filter_upwards [h1.mem_nhds ⟨rfl, hm⟩] with p hp
    obtain ⟨⟨j, w⟩, t⟩ := p
    obtain ⟨rfl, ht⟩ := hp
    exact (h0 t (Ioo_subset_Icc_self ht) w).trans (h0 m (Ioo_subset_Icc_self hm) 1).symm
  obtain ⟨f, hf, hfC⟩ := exists_disc_surfaceR hI hk hkb (w := fun z => (q z).1.2) (by fun_prop)
    (abs_lt.2 (hq1 1)) (i := i) fun z v hz => by
      rw [show z = r v from Subtype.ext hz, ← hq v, hqi,
        le_antisymm (not_lt.1 (hqt 1 v)) (not_lt.1 (hqt v 1))]
  -- the edge of the annulus bounds a disc in the boundary
  have hfc : Continuous fun z => (f z : M) := continuous_subtype_val.comp hf.continuous
  have : PreconnectedSpace (closedBall (0 : ℂ) 1) :=
    Subtype.preconnectedSpace (convex_closedBall _ _).isPreconnected
  have hfR : {z | (f z : M) ∈ γ.rPlus} = univ := IsClopen.eq_univ ⟨γ.isClosed_rPlus.preimage hfc, by
    rw [← isClosed_compl_iff]
    convert γ.isClosed_rMinus.preimage hfc using 1
    exact Set.ext fun z => ⟨(f z).2.resolve_left, fun h h' =>
      disjoint_left.1 γ.disjoint_rPlus_rMinus h' h⟩⟩ ⟨r 1, by
      obtain ⟨v, hv⟩ := hfC (r 1) (Circle.norm_coe 1)
      exact (mem_of_eq_of_mem hv ((γ.mem_rPlus_iff i (v, 1)).2 le_rfl) : (f (r 1) : M) ∈ _)⟩
  obtain ⟨x, -, hx, -⟩ := h.isPieceModel.exists_component_of_disc
    (h.isPieceModel.isSideOfPiece_rPlus hT) hf (fun z => hfR.superset (mem_univ z)) hfC
  exact hD x x.2 (hx.map (Manifold3.connectedComponentSubtypeHomeomorph x).symm.trans)

/-- Every component of the edge has a suture if every boundary component has an annulus. -/
theorem hasEdgeSutures (hb : γ.IsBalanced) : P.HasEdgeSutures := fun y hy => by
  obtain ⟨x, -, rfl⟩ := h.isPieceModel.range_eq.superset
    (h.side_eq.subset (show y ∈ P.side from ge_of_eq hy))
  have hx := (h.mem_edge_iff x).1 hy
  obtain ⟨y, hy, hyA⟩ := hb.2.2 x hx
  obtain ⟨i, ⟨z, t⟩, -, rfl⟩ := mem_iUnion.1 hyA
  have hline : Continuous fun s : ℝ => γ.collar i (z, s) :=
    (γ.collar i).contMDiff.continuous.comp (.prodMk_right z)
  have hC : range (fun s : ℝ => γ.collar i (z, s)) ⊆
      connectedComponentIn ((𝓡∂ 3).boundary M) x := by
    rw [connectedComponentIn_eq hy]
    exact (isPreconnected_range hline).subset_connectedComponentIn (mem_range_self t)
      (range_subset_iff.2 fun s => γ.collar_subset i (mem_range_self _))
  obtain ⟨s, -, hs⟩ := intermediate_value_Icc (show (-1 : ℝ) ≤ 1 by norm_num)
    ((P.contMDiff_sign.continuous.comp h.isPieceModel.contMDiff.continuous).comp hline).continuousOn
    ⟨(h.neg_of_mem _ ((γ.mem_rMinus_iff i (z, -1)).2 le_rfl)).le,
      (h.pos_of_mem _ ((γ.mem_rPlus_iff i (z, 1)).2 le_rfl)).le⟩
  refine ⟨e (γ.collar i (z, s)), ?_,
    (h.mem_edge_iff _).2 (γ.collar_subset i (mem_range_self _)), hs⟩
  exact (isPreconnected_connectedComponentIn.image e
    h.isPieceModel.contMDiff.continuous.continuousOn).subset_connectedComponentIn
    (mem_image_of_mem e (mem_connectedComponentIn hx))
    (by
      rintro _ ⟨w, hw, rfl⟩
      exact (h.mem_edge_iff w).2 (connectedComponentIn_subset _ _ hw))
    (mem_image_of_mem e (hC (mem_range_self s)))

/-- The two parts of the edge have Euler characteristics, which are at most `-a` if no sided height
has a simpler level. -/
theorem exists_hasEulerChar [T2Space N] [SigmaCompactSpace N] [IsManifold (𝓡 3) ∞ N]
    (hb : γ.IsBalanced) (hI : Manifold3.IsLoopIncompressible γ.surfaceR)
    (hD : ∀ x ∈ γ.rPlus, ¬ Nonempty (connectedComponentIn γ.rPlus x ≃ₜ closedBall (0 : ℂ) 1))
    {a : ℕ}
    (hmin : ∀ G q, Sutured.NotTaut.IsSidedHeight γ G → Surface.HasChiMinus ↥(G ⁻¹' {0}) q → a ≤ q) :
    (∀ g, P.IsCompetitor g → ∃ χ ≤ (-a : ℤ), Canon.HasEulerChar ↥(P.side ∩ g ⁻¹' {0}) χ) ∧
      (∃ m ≤ (-a : ℤ), Canon.HasEulerChar P.rMinus m) ∧
        ∃ n ≤ (-a : ℤ), Canon.HasEulerChar P.rPlus n := by
  have hχ : ∀ g, P.IsCompetitor g →
      ∃ χ ≤ (-a : ℤ), Canon.HasEulerChar ↥(P.side ∩ g ⁻¹' {0}) χ := fun g hg => by
    have hs := h.isSidedHeight_comp hg
    obtain ⟨q, hq⟩ := hs.toIsRegularHeight.exists_hasChiMinus o
    obtain ⟨-, χ, hχ, -, h1⟩ := hq.exists_hasEulerChar_discs
    obtain ⟨η, hns⟩ := h.exists_levelHomeomorph_comp hg
    refine ⟨χ, ?_, hχ.of_homeomorph η⟩
    rw [h1 hns, h.discComponents_eq_empty hb.tori_eq_empty hI hD hg, ncard_empty]
    have := hmin _ q hs hq
    omega
  obtain ⟨hfp, hfm⟩ := (h.hasEdgeSutures hb).sphereFree
  obtain ⟨gp, hgp, ⟨ep⟩⟩ := P.exists_isCompetitor_part (a := -1) (by simp) (R := P.rPlus)
    (by ext; simp [Piece.rPlus]) hfp
  obtain ⟨gm, hgm, ⟨em⟩⟩ := P.exists_isCompetitor_part (a := 1) abs_one (R := P.rMinus)
    (by ext; simp [Piece.rMinus]) hfm
  exact ⟨hχ, (hχ gm hgm).imp fun _ h => ⟨h.1, h.2.of_homeomorph em⟩,
    (hχ gp hgp).imp fun _ h => ⟨h.1, h.2.of_homeomorph ep⟩⟩

/-- **Parallel sutures keep a piece taut**, if the sutured manifold is balanced, with incompressible
`R(γ)` and no disc in `R₊`, and no sided height has a simpler level than `R₊` and `R₋`. -/
theorem isTaut [T2Space N] [SigmaCompactSpace N] [IsManifold (𝓡 3) ∞ N]
    (hb : γ.IsBalanced) (hI : Manifold3.IsLoopIncompressible γ.surfaceR)
    (hD : ∀ x ∈ γ.rPlus, ¬ Nonempty (connectedComponentIn γ.rPlus x ≃ₜ closedBall (0 : ℂ) 1))
    {a : ℕ} (ha : AlgebraicTopology.eulerCharacteristic γ.rPlus = -a)
    (hmin : ∀ G q, Sutured.NotTaut.IsSidedHeight γ G → Surface.HasChiMinus ↥(G ⁻¹' {0}) q → a ≤ q)
    (hP₀ : P₀.IsTaut) : P.IsTaut := by
  have H₀ : HasParallelSutures γ P₀ P₀ e := ⟨h.isPieceModel, rfl,
    fun x hx => one_pos.trans_le (h.isPieceModel.one_le_sign x hx),
    fun x hx => (h.isPieceModel.sign_le_neg_one x hx).trans_lt (by norm_num), fun i t _ z w h0 => by
      rwa [h.isPieceModel.sign_collar] at h0 ⊢⟩
  obtain ⟨hχ, ⟨m, hm, hmP⟩, n, hn, hnP⟩ := h.exists_hasEulerChar hb hI hD hmin
  obtain ⟨-, ⟨m₀, -, hm₀⟩, n₀, -, hn₀⟩ := H₀.exists_hasEulerChar hb hI hD hmin
  have hsum : m + n = m₀ + n₀ := (hasEulerChar_edge hmP hnP).eulerCharacteristic_eq.symm.trans
    (edge_eq_of_side_eq h.side_eq ▸ (hasEulerChar_edge hm₀ hn₀).eulerCharacteristic_eq)
  rw [← hm₀.eulerCharacteristic_eq, ← hn₀.eulerCharacteristic_eq, ← hP₀.balanced,
    (h.isPieceModel.eulerCharacteristic_parts hb.tori_eq_empty).1, ha] at hsum
  refine ⟨?_, ?_, fun g hg => ?_⟩
  · rw [show {x | 0 < P.height x} = {x | 0 < P₀.height x} from
      P.isCompactSide.interior_eq.symm.trans ((congrArg interior h.side_eq).trans
        P₀.isCompactSide.interior_eq)]
    exact hP₀.spheresBoundBalls
  · rw [hnP.eulerCharacteristic_eq, hmP.eulerCharacteristic_eq]
    omega
  · obtain ⟨χ, hχa, hg⟩ := hχ g hg
    rw [hg.eulerCharacteristic_eq, hnP.eulerCharacteristic_eq]
    omega

end HasParallelSutures

variable {γ : Sutured.SuturedManifold o} [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N]
  {oN : Manifold.Orientation (𝓡 3) N} {h s : N → ℝ} {e : M → N}

/-- **Parallel sutures.**  Let a taut balanced sutured manifold in which no component of `R₊` is a
disc be a copy of a side in a closed three-manifold.  A piece whose side is a component of the copy
is taut if its sign has the signs of `R₊` and `R₋` there and is the same along each circle of the
annuli. -/
theorem isTaut_of_parallel (ht : γ.IsTaut) (hb : γ.IsBalanced)
    (hD : ∀ x ∈ γ.rPlus, ¬ Nonempty (connectedComponentIn γ.rPlus x ≃ₜ closedBall (0 : ℂ) 1))
    (hh : Canon.Chartwise.IsCompactSide h) (he : γ.IsSideCopy oN h s e) {U : Opens M}
    [ConnectedSpace U] (hU : IsClosed (U : Set M)) {P : Piece N} (hP : P.side = e '' U)
    (hp : ∀ x ∈ U, x ∈ γ.rPlus → 0 < P.sign (e x)) (hm : ∀ x ∈ U, x ∈ γ.rMinus → P.sign (e x) < 0)
    (hz : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ∀ z w, γ.collar i (z, t) ∈ U →
      SignType.sign (P.sign (e (γ.collar i (z, t)))) =
        SignType.sign (P.sign (e (γ.collar i (w, t))))) :
    P.IsTaut ∧ P.HasEdgeSutures ∧ P.edge.Nonempty := by
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) N
  have : CompactSpace U := isCompact_iff_compactSpace.1 hU.isCompact
  obtain ⟨P₀, -, hm₀, -⟩ := PropertyP.exists_isPieceModel_restrictPart hh he U hU
  have hbU := TautFlow.isBalanced_restrictPart hU ht hb
  have H : HasParallelSutures (restrictPart γ U hU) P₀ P (e ∘ Subtype.val) :=
    ⟨hm₀, by rw [hP, ← hm₀.range_eq, range_comp, Subtype.range_coe], fun x hx => hp x x.2 hx,
      fun x hx => hm x x.2 hx, fun i t ht z w h0 => sign_eq_zero_iff.1 ((hz (partIndex γ U i) t ht
        w z ((restrictPart γ U hU).collar i (w, t)).2).trans (sign_eq_zero_iff.2 h0))⟩
  set γU := restrictPart γ U hU
  have hDU : ∀ x ∈ γU.rPlus, ¬ Nonempty
      (connectedComponentIn γU.rPlus x ≃ₜ closedBall (0 : ℂ) 1) := fun x hx ⟨φ⟩ =>
    hD x hx ⟨(Homeomorph.setCongr (image_val_connectedComponentIn ⟨hU, U.2⟩ _ x).symm).trans
      ((IsEmbedding.subtypeVal.homeomorphImage _).symm.trans φ)⟩
  obtain ⟨a, ha, -, -, hmin⟩ := TautFlow.exists_part_complexities hU ht hb
  obtain ⟨-, χ, hχ, -, h1⟩ := ha.exists_hasEulerChar_discs
  have hdisc : Surface.discComponents γU.rPlus = ∅ := eq_empty_of_forall_notMem fun Z ⟨x, hx, hZ⟩ =>
    hDU x x.2 ((hx ▸ hZ).map (Manifold3.connectedComponentSubtypeHomeomorph x).symm.trans)
  have hχa : AlgebraicTopology.eulerCharacteristic γU.rPlus = -a := by
    rw [AlgebraicTopology.eulerCharacteristic_eq_other, hχ.eulerCharacteristic_eq, h1 fun x =>
      ⟨fun φ => ?_⟩, hdisc, ncard_empty, Nat.cast_zero, add_zero]
    exact (TautFlow.isEmpty_sphere_of_half γU γU.isClosed_rPlus γU.isClosed_rMinus
      γU.disjoint_rPlus_rMinus rfl (TautFlow.not_sphere_restrictPart hU ht.2.1) x.2).false
        ((Manifold3.connectedComponentSubtypeHomeomorph x).symm.trans φ)
  refine ⟨H.isTaut hbU (TautFlow.isLoopIncompressible_restrictPart hU ht.2.2.1) hDU hχa hmin
    (TautFlow.isTaut_of_isPieceModel_restrictPart hU ht hb oN hm₀), H.hasEdgeSutures hbU, ?_⟩
  obtain ⟨x⟩ := ‹ConnectedSpace U›.toNonempty
  obtain ⟨y, -, hy⟩ := hbU.1 x
  exact ⟨_, (H.mem_edge_iff y).2 hy⟩

end FurtherProofs.MonopoleKnot.Sides
