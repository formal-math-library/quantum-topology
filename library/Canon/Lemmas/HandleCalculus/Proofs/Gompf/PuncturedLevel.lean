/-
The part of a four-manifold over a cell of dimension three.
-/
import Canon.Lemmas.FurtherTheory.Disorientation.Tubes
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.CellHeight
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.PuncturedCollar
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.SimplexTube
import Canon.Lemmas.Manifold.CapEnd
import Canon.Lemmas.Manifold.RadialSqueeze
import Canon.Lemmas.StatementNotions.OpenModuli.Cuts.Proofs.Separate

/-!
# The level over a cell

Let a map to a closed four-manifold be standard over the outer part of a cell of dimension three.
In general position the part of the source over the cell is a three-manifold, whose end is the outer
part of the cell.  Its component at this end is a closed three-manifold less a point, and it has a
collar.

## Main results

* `HandleCalculus.Gompf.exists_unitSqueeze`: an embedding of space in a ball.
* `HandleCalculus.Gompf.exists_puncturedCollar`: the component and its collar.
-/

open Set Function Filter Topology Metric
open HandleCalculus.Wall (ClosedFour squash norm_squash_lt injective_squash
  isLocalDiffeomorph_squash norm_squash isLocalDiffeomorphAt_of_collar)
open FurtherTheory.Disorientation (norm_inversion isLocalDiffeomorphAt_inversion)
open EuclideanGeometry (inversion)
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.Gompf

/-- A radial embedding of space in the ball of radius two which fixes the unit ball. -/
theorem exists_unitSqueeze {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    ∃ w : E → E, IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ w ∧ Injective w ∧ (∀ a, ‖w a‖ < 2) ∧
      (∀ a, ‖a‖ ≤ 1 → w a = a) ∧ ∀ a, a ≠ 0 → w a ≠ 0 := by
  obtain ⟨w, σ, hw, hσ, hw2, hσw, hwσ, hw1, hwr⟩ :=
    Manifold.exists_radialSqueeze (E := E) zero_le_one one_lt_two
  refine ⟨w, fun a => ⟨{ toFun := w
                         invFun := σ
                         source := univ
                         target := ball 0 2
                         map_source' := fun w _ => mem_ball_zero_iff.2 (hw2 w)
                         map_target' := fun _ _ => mem_univ _
                         left_inv' := fun w _ => hσw w
                         right_inv' := fun y hy => hwσ y (mem_ball_zero_iff.1 hy)
                         open_source := isOpen_univ
                         open_target := isOpen_ball
                         contMDiffOn_toFun := hw.contMDiff.contMDiffOn
                         contMDiffOn_invFun := hσ.contMDiffOn }, mem_univ a, fun _ _ => rfl⟩,
    LeftInverse.injective hσw, hw2, hw1, fun a ha h => ?_⟩
  obtain ⟨r, hr, h1⟩ := hwr a
  exact smul_ne_zero hr.ne' ha (h1.symm.trans h)

/-- The end of the ball of radius three, parametrised by space less the origin. -/
private theorem exists_ballEnd {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    ∃ e : E → E, (∀ a, a ≠ 0 → IsLocalDiffeomorphAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ e a) ∧ InjOn e {0}ᶜ ∧
      (∀ a, a ≠ 0 → 4 / 3 ≤ ‖e a‖ ∧ ‖e a‖ < 3) ∧
      (∀ a, a ≠ 0 → (‖a‖ < 1 ↔ 9 / 2 < ‖e a‖ ^ 2)) ∧
      (∀ a, ‖a‖ ≤ 1 → e a = squash 3 (inversion 0 1 a)) ∧
      ∀ y, 9 / 2 ≤ ‖y‖ ^ 2 → ‖y‖ < 3 → ∃ a, a ≠ 0 ∧ e a = y := by
  obtain ⟨w, hw, hwi, hw2, hw1, hw0⟩ := exists_unitSqueeze (E := E)
  have hsq : ∀ u : E, u ≠ 0 → ‖squash 3 (inversion 0 1 u)‖ ^ 2 = 9 / (1 + ‖u‖ ^ 2) := by
    intro u hu
    have h0 : 0 < ‖u‖ := norm_pos_iff.2 hu
    rw [norm_squash (by norm_num), norm_inversion, mul_pow, div_pow, Real.sq_sqrt (by positivity)]
    field_simp
    ring
  have h3 : (0 : ℝ) < 3 := by norm_num
  refine ⟨fun a => squash 3 (inversion 0 1 (w a)), fun a ha => ((hw a).comp _ _
    (isLocalDiffeomorphAt_inversion (hw0 a ha))).comp _ _ (isLocalDiffeomorph_squash h3 _),
    fun a ha b hb h => hwi (EuclideanGeometry.inversion_injective 0 one_ne_zero
      (injective_squash h3 h)), fun a ha => ⟨?_, norm_squash_lt h3 _⟩, fun a ha => ?_,
    fun a ha => congrArg (fun u => squash 3 (inversion 0 1 u)) (hw1 a ha), fun y hy hy3 => ?_⟩
  · refine abs_le_of_sq_le_sq' ?_ (norm_nonneg _) |>.2
    rw [hsq _ (hw0 a ha), le_div_iff₀ (by positivity)]
    nlinarith [hw2 a, norm_nonneg (w a)]
  · have h1 : ‖a‖ < 1 ↔ ‖w a‖ < 1 := by
      refine ⟨fun h => by rwa [hw1 a h.le], fun h => ?_⟩
      rwa [← hwi (hw1 (w a) h.le)]
    rw [h1, hsq _ (hw0 a ha), lt_div_iff₀ (by positivity)]
    constructor
    · intro h
      nlinarith [norm_nonneg (w a)]
    · intro h
      nlinarith [norm_nonneg (w a)]
  · obtain ⟨u, rfl⟩ := exists_squash_eq h3 hy3
    have hu0 : u ≠ 0 := by
      rintro rfl
      rw [HandleCalculus.Wall.squash_zero, norm_zero] at hy
      norm_num at hy
    have hu : inversion 0 1 (inversion 0 1 u) = u :=
      EuclideanGeometry.inversion_inversion 0 one_ne_zero u
    have hi0 : inversion 0 1 u ≠ 0 := fun h => hu0 ((EuclideanGeometry.inversion_eq_center
      one_ne_zero).1 h)
    have h1 := hsq _ hi0
    rw [hu] at h1
    have h2 : ‖inversion 0 1 u‖ ≤ 1 := by
      rw [h1, le_div_iff₀ (by positivity)] at hy
      nlinarith [norm_nonneg (inversion 0 1 u)]
    refine ⟨inversion 0 1 u, hi0, ?_⟩
    show squash 3 (inversion 0 1 (w _)) = _
    rw [hw1 _ h2, hu]

variable {M N : ClosedFour} {f : C(M.carrier, N.carrier)} {φ : CellModel 3 1 → N.carrier}

/-- **The level over a cell.**  If a map is standard over a thick tube about the outer part of a
cell, a closed three-manifold less a point has a collar in the source over the tube, and it lies
over the outer part of the cell in the standard way. -/
theorem exists_puncturedCollar (hφ : IsCellTube N φ)
    (hs : IsStandardOver f (φ '' {p | 1 ≤ ‖p.1‖ ∧ ‖p.1‖ ≤ 5 ∧ ‖p.2‖ ≤ 2})) :
    ∃ (L : BordismB.ClosedOrientedManifold 3) (b : ℝ × L.carrier → M.carrier)
      (i : EuclideanSpace ℝ (Fin 3) → L.carrier) (δ : ℝ), ConnectedSpace L.carrier ∧
      IsPuncturedCollar b (i 0) δ ∧ IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ i ∧ Injective i ∧
      (∀ p : ℝ × L.carrier, |p.1| < δ → p.2 ≠ i 0 → f (b p) ∈ range φ) ∧
      (∀ y, y ≠ i 0 → f (b (0, y)) ∈ φ '' {p | ‖p.1‖ < 3 ∧ ‖p.2‖ < 1}) ∧
      ∀ a, a ≠ 0 → ‖a‖ ≤ 1 → f (b (0, i a)) = φ (squash 3 (inversion 0 1 a), 0) := by
  classical
  obtain ⟨g, hg, hg3, hg0, hgφ⟩ := exists_height hφ hs
  obtain ⟨δ, P, c, hδ, hc, hci, hcs⟩ := exists_zeroCollar hg hg3 hg0
  obtain ⟨e, hed, hei, he3, he1, her, hes⟩ := exists_ballEnd (E := EuclideanSpace ℝ (Fin 3))
  have hδ0 : |(0 : ℝ)| < δ := by rwa [abs_zero]
  have hφc : Continuous φ := hφ.isLocalDiffeomorph.contMDiff.continuous
  obtain ⟨a₀, ha₀⟩ := exists_ne (0 : EuclideanSpace ℝ (Fin 3))
  -- the part over the end of the cell
  have hO : IsOpen (φ '' {p | 1 < ‖p.1‖ ∧ ‖p.1‖ < 5 ∧ ‖p.2‖ < 2}) :=
    hφ.isLocalDiffeomorph.isLocalHomeomorph.isOpenMap _
      ((isOpen_lt continuous_const continuous_fst.norm).inter
        ((isOpen_lt continuous_fst.norm continuous_const).inter
          (isOpen_lt continuous_snd.norm continuous_const)))
  have hsO : IsStandardOver f (φ '' {p | 1 < ‖p.1‖ ∧ ‖p.1‖ < 5 ∧ ‖p.2‖ < 2}) :=
    hs.mono (image_mono fun p hp => ⟨hp.1.le, hp.2.1.le, hp.2.2.le⟩)
  have heO : ∀ a, a ≠ 0 → φ (e a, 0) ∈ φ '' {p | 1 < ‖p.1‖ ∧ ‖p.1‖ < 5 ∧ ‖p.2‖ < 2} :=
    fun a ha => ⟨_, ⟨by linarith [(he3 a ha).1], by linarith [(he3 a ha).2], by simp⟩, rfl⟩
  have : Nonempty M.carrier := ⟨(hsO.subset_range (heO a₀ ha₀)).choose⟩
  obtain ⟨G, hfG, hGf, hG⟩ := hsO.exists_inverse hO
  have hgG : ∀ a, a ≠ 0 → g (G (φ (e a, 0))) = 0 := fun a ha =>
    (hgφ _ (e a, 0) (hfG _ (heO a ha)) (he3 a ha).2.le (by simp)).2 (he3 a ha).1
  have hx : ∀ a, ∃ x, a ≠ 0 → c (0, x) = G (φ (e a, 0)) := fun a => by
    by_cases ha : a = 0
    · exact ⟨(hcs _ (by rwa [hgG a₀ ha₀])).choose, fun h => (h ha).elim⟩
    · obtain ⟨x, hx⟩ := hcs _ (by rwa [hgG a ha])
      exact ⟨x, fun _ => by rwa [hgG a ha] at hx⟩
  choose κ hκ using hx
  have hfκ : ∀ a, a ≠ 0 → f (c (0, κ a)) = φ (e a, 0) := fun a ha => by
    rw [hκ a ha, hfG _ (heO a ha)]
  have hκu : ∀ x a, a ≠ 0 → f (c (0, x)) = φ (e a, 0) → κ a = x := fun x a ha h => by
    have h1 := hGf (c (0, x)) (h ▸ heO a ha)
    rw [h, ← hκ a ha] at h1
    exact (Prod.ext_iff.1 (hci hδ0 hδ0 h1)).2
  -- it is a local diffeomorphism to the level
  have hGφ : ∀ a, a ≠ 0 → IsLocalDiffeomorphAt ((𝓡 3).prod (𝓡 1)) (𝓡∂ 4) ∞ (G ∘ φ) (e a, 0) :=
    fun a ha => (hφ.isLocalDiffeomorph _).comp _ _ (hG _ (heO a ha)).1
  have hea : ∀ a, a ≠ 0 → ContMDiffAt (𝓡 3) ((𝓡 3).prod (𝓡 1)) ∞
      (fun a => ((e a, 0) : CellModel 3 1)) a := fun a ha =>
    (hed a ha).contMDiffAt.prodMk contMDiffAt_const
  have hκd : ∀ a ∈ ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))),
      IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ κ a := fun a ha => by
    refine isLocalDiffeomorphAt_of_collar hδ (fun p hp => (hc p hp).1) hci
      (P := fun a => G (φ (e a, 0))) ?_ ?_
    · filter_upwards [isOpen_compl_singleton.mem_nhds ha] with a' ha'
      exact ⟨ContMDiffAt.comp (g := G ∘ φ) a' (hGφ a' ha').contMDiffAt (hea a' ha'), hκ a' ha'⟩
    · rw [show (fun a => G (φ (e a, 0))) = (G ∘ φ) ∘ fun a => ((e a, 0) : CellModel 3 1) from rfl,
        mfderiv_comp a ((hGφ a ha).mdifferentiableAt (by simp))
          ((hea a ha).mdifferentiableAt (by simp)),
        mfderiv_prodMk ((hed a ha).mdifferentiableAt (by simp)) mdifferentiableAt_const]
      intro u v huv
      have h1 := ((hGφ a ha).mfderivToContinuousLinearEquiv (by simp)).injective huv
      exact ((hed a ha).mfderivToContinuousLinearEquiv (by simp)).injective (Prod.ext_iff.1 h1).1
  have hκi : InjOn κ {0}ᶜ := fun a ha a' ha' h => hei ha ha'
    (Prod.ext_iff.1 (hφ.injective ((hfκ a ha).symm.trans ((congrArg (fun x => f (c (0, x))) h).trans
      (hfκ a' ha'))))).1
  -- the part of the level over the cell
  have hfc : Continuous fun x => f (c (0, x)) := f.continuous.comp
    (continuous_iff_continuousAt.2 fun x => (hc (0, x) hδ0).1.contMDiffAt.continuousAt.comp
      (by fun_prop))
  set W₀ : Set P.carrier := {x | f (c (0, x)) ∈ φ '' {p | ‖p.1‖ < 3 ∧ ‖p.2‖ < 1}} with hW₀
  have hW₀o : IsOpen W₀ := (hφ.isLocalDiffeomorph.isLocalHomeomorph.isOpenMap _
    ((isOpen_lt continuous_fst.norm continuous_const).inter
      (isOpen_lt continuous_snd.norm continuous_const))).preimage hfc
  have : LocallyConnectedSpace P.carrier :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 3)) P.carrier
  have hpre : IsPreconnected ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) :=
    (isConnected_compl_singleton_of_one_lt_rank
      (Module.lt_rank_of_lt_finrank (by simp)) 0).isPreconnected
  let W : TopologicalSpace.Opens P.carrier :=
    ⟨connectedComponentIn W₀ (κ a₀), hW₀o.connectedComponentIn⟩
  have hκW : ∀ a, a ≠ 0 → κ a ∈ W := fun a ha =>
    (hpre.image κ fun a ha => (hκd a ha).contMDiffAt.continuousAt.continuousWithinAt)
      |>.subset_connectedComponentIn ⟨a₀, ha₀, rfl⟩ (by
        rintro _ ⟨a, ha, rfl⟩
        exact ⟨(e a, 0), ⟨(he3 a ha).2, by simp⟩, (hfκ a ha).symm⟩) ⟨a, ha, rfl⟩
  have hWW₀ : (W : Set P.carrier) ⊆ W₀ := connectedComponentIn_subset _ _
  have hclosed : ∀ C : Set (CellModel 3 1), IsClosed C → (∀ p ∈ C, ‖p.1‖ ≤ 3 ∧ ‖p.2‖ ≤ 1) →
      IsClosed {x | f (c (0, x)) ∈ φ '' C} := fun C hC hC' => by
    refine (IsCompact.isClosed ?_).preimage hfc
    refine (((isCompact_closedBall 0 3).prod (isCompact_closedBall 0 1)).of_isClosed_subset hC
      fun p hp => ?_).image hφc
    exact ⟨mem_closedBall_zero_iff.2 (hC' p hp).1, mem_closedBall_zero_iff.2 (hC' p hp).2⟩
  -- the cap
  obtain ⟨A, _, _, _, i, j, _, _, hconn, hid, hii, hjd, hji, hjW, hjκ, hor⟩ :=
    Manifold.exists_capped_orientation (W := W) (κ := κ) (fun a => hκd a a.2) hκi hκW (by
      rintro x ⟨hx, hxW⟩
      have h1 := closure_minimal (t := {x | f (c (0, x)) ∈
        φ '' {p | 9 / 2 ≤ ‖p.1‖ ^ 2 ∧ ‖p.1‖ ≤ 3 ∧ p.2 = 0}}) (by
          rintro _ ⟨a, ⟨ha, ha0⟩, rfl⟩
          exact ⟨(e a, 0), ⟨((he1 a ha0).1 (mem_ball_zero_iff.1 ha)).le, (he3 a ha0).2.le, rfl⟩,
            (hfκ a ha0).symm⟩) (hclosed _ ((isClosed_le continuous_const
              (continuous_fst.norm.pow 2)).inter ((isClosed_le continuous_fst.norm
                continuous_const).inter (isClosed_eq continuous_snd continuous_const)))
              fun p hp => ⟨hp.2.1, by simp [show p.2 = 0 from hp.2.2]⟩) hx
      obtain ⟨⟨y, v⟩, ⟨hy1, -, hv⟩, hy⟩ := h1
      obtain ⟨q, ⟨hq, -⟩, hq'⟩ := hWW₀ hxW
      obtain rfl : v = 0 := hv
      obtain rfl := hφ.injective (hq'.trans hy.symm)
      obtain ⟨a, ha, hay⟩ := hes y hy1 hq
      exact ⟨a, ha, hκu x a ha (by rw [hay, hy])⟩)
      (by
        refine IsClosed.isCompact ?_
        have h1 : (W : Set P.carrier) \ κ '' (ball 0 1 \ {0}) =
            {x | f (c (0, x)) ∈ φ '' {p | ‖p.1‖ ^ 2 ≤ 9 / 2 ∧ ‖p.2‖ ≤ 1}} ∩ (W₀ \ W)ᶜ := by
          ext x
          have hgx : g (c (0, x)) = 0 := (hc (0, x) hδ0).2.2
          constructor
          · rintro ⟨hxW, hx⟩
            refine ⟨?_, fun h => h.2 hxW⟩
            obtain ⟨⟨y, v⟩, ⟨hy3, hv1⟩, hy⟩ := hWW₀ hxW
            refine ⟨(y, v), ⟨?_, hv1.le⟩, hy⟩
            by_contra! h
            have hy4 : 4 / 3 ≤ ‖y‖ := by
              refine abs_le_of_sq_le_sq' ?_ (norm_nonneg _) |>.2
              linarith
            have hv := (hgφ _ (y, v) hy.symm hy3.le hv1.le).2 hy4
            obtain rfl : v = 0 := by
              ext k
              rw [Subsingleton.elim k 0]
              exact hv.symm.trans hgx
            obtain ⟨a, ha, hay⟩ := hes y h.le hy3
            exact hx ⟨a, ⟨mem_ball_zero_iff.2 ((he1 a ha).2 (by rwa [hay])), ha⟩,
              hκu x a ha (by rw [hay, hy])⟩
          · rintro ⟨⟨⟨y, v⟩, ⟨hy1, hv1⟩, hy⟩, hxW⟩
            have hy3 : ‖y‖ < 3 := by
              refine abs_lt_of_sq_lt_sq' ?_ (by norm_num) |>.2
              linarith [show ‖y‖ ^ 2 ≤ 9 / 2 from hy1]
            have hv : ‖v‖ < 1 := by
              have h1 := (hgφ _ (y, v) hy.symm hy3.le hv1).1
              rw [hgx, zero_sub, abs_neg] at h1
              rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.sqrt_sq (norm_nonneg _)]
              exact (show |v 0| < 1 / 2 from h1).trans (by norm_num)
            refine ⟨by_contra fun h => hxW ⟨⟨(y, v), ⟨hy3, hv⟩, hy⟩, h⟩, ?_⟩
            rintro ⟨a, ⟨ha, ha0⟩, rfl⟩
            have h1 := (Prod.ext_iff.1 (hφ.injective (hy.trans (hfκ a ha0)))).1
            have h2 := (he1 a ha0).1 (mem_ball_zero_iff.1 ha)
            rw [← show y = e a from h1] at h2
            exact h2.not_ge hy1
        rw [h1]
        exact (hclosed _ ((isClosed_le (continuous_fst.norm.pow 2) continuous_const).inter
          (isClosed_le continuous_snd.norm continuous_const)) fun p hp =>
            ⟨abs_le_of_sq_le_sq' (by linarith [show ‖p.1‖ ^ 2 ≤ 9 / 2 from hp.1]) (by norm_num)
              |>.2, hp.2⟩).inter
          (StatementNotions.OpenModuli.isOpen_sdiff_connectedComponentIn hW₀o _).isClosed_compl)
  -- the orientation
  obtain ⟨oA, hoA⟩ : ∃ oA : Manifold.Orientation (𝓡 3) A, ∀ z, z ≠ i 0 →
      oA.PreservesAt P.orientation j z := by
    rcases (Manifold.Orientation.euclidean 3).forall_preservesAt_or_forall_neg P.orientation
      (n := ∞) (by simp) hpre hκd with h | h
    · exact (hor _ _ h).imp fun _ h => h.2
    · exact (hor (-Manifold.Orientation.euclidean 3) P.orientation fun x hx => by
        have h1 := Manifold.Orientation.preservesAt_neg_neg_iff.2 (h x hx)
        rwa [Manifold.Orientation.neg_neg] at h1).imp fun _ h => h.2
  -- a thin collar lies over the tube
  have hcf : ContinuousOn (f ∘ c) {p | |p.1| < δ} := fun p hp =>
    (f.continuous.continuousAt.comp (hc p hp).1.contMDiffAt.continuousAt).continuousWithinAt
  obtain ⟨u, v, hu, -, hu0, hv, huv⟩ := generalized_tube_lemma (isCompact_singleton (x := (0 : ℝ)))
    (hclosed {p | ‖p.1‖ ≤ 3 ∧ ‖p.2‖ ≤ 1} ((isClosed_le continuous_fst.norm continuous_const).inter
      (isClosed_le continuous_snd.norm continuous_const)) fun _ hp => hp).isCompact
    (hcf.isOpen_inter_preimage (isOpen_lt (by fun_prop) continuous_const) hφ.isOpen_range) (by
      rintro ⟨t, x⟩ ⟨ht, hx⟩
      obtain rfl : t = 0 := ht
      exact ⟨hδ0, image_subset_range _ _ hx⟩)
  obtain ⟨ε, hε, hεu⟩ := Metric.isOpen_iff.1 hu 0 (hu0 rfl)
  have hjW' : ∀ y, y ≠ i 0 → j y ∈ W₀ := fun y hy => hWW₀ (hjW.subset ⟨y, hy, rfl⟩)
  let L : BordismB.ClosedOrientedManifold 3 := { carrier := A, orientation := oA }
  have hlt : ∀ {t : ℝ}, |t| < min δ ε → |t| < δ := fun ht => ht.trans_le (min_le_left _ _)
  have hjp : ∀ p : ℝ × L.carrier, p.2 ≠ i 0 → IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 3))
      (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ (Prod.map id j) p := fun p hp =>
    ((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph p.1).prodMap (hjd ⟨_, hp⟩)
  refine ⟨L, c ∘ Prod.map id j, i, min δ ε, hconn isPreconnected_connectedComponentIn,
    { pos := lt_min hδ hε
      isLocalDiffeomorphAt := fun p hp hp0 => (hjp p hp0).comp _ _ (hc _ (hlt hp)).1
      preservesAt := fun p hp hp0 => Manifold.Orientation.PreservesAt.comp (g := c)
        (f := Prod.map id j) (hc (p.1, j p.2) (hlt hp)).2.1
        (Manifold.Orientation.PreservesAt.prodMap (Manifold.Orientation.preservesAt_id _ _)
          (hoA _ hp0) mdifferentiableAt_id ((hjd ⟨_, hp0⟩).mdifferentiableAt (by simp)))
        ((hc _ (hlt hp)).1.mdifferentiableAt (by simp)) ((hjp p hp0).mdifferentiableAt (by simp))
      injOn := fun p hp q hq h => by
        have h1 := Prod.ext_iff.1 (hci (hlt hp.1) (hlt hq.1) h)
        exact Prod.ext h1.1 (hji hp.2 hq.2 h1.2) },
    hid, hii, fun p hp hp0 => ?_, hjW', fun a ha ha1 => ?_⟩
  · obtain ⟨q, ⟨hq3, hq1⟩, hq⟩ := hjW' _ hp0
    have h1 : (p.1, j p.2) ∈ u ×ˢ v := ⟨hεu (by
      rw [mem_ball_zero_iff]
      exact hp.trans_le (min_le_right _ _)), hv ⟨q, ⟨hq3.le, hq1.le⟩, hq⟩⟩
    exact (huv h1).2
  · show f (c (0, j (i a))) = _
    rw [hjκ a ha, hfκ a ha, her a ha1]

end HandleCalculus.Gompf
