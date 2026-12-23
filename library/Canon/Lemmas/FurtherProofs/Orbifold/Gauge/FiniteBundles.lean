/-
Bundles over a compact orbifold with connections whose curvature is bounded.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Compactness.LocalFrames
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.FrameMap
import Canon.Lemmas.FurtherProofs.InstantonKnot.Sobolev.TestPoints
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Agree
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.BoundedMean
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.ExistsBundleMap
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Recentre
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Tensor
import Canon.Lemmas.FurtherProofs.Orbifold.Metrics.CurvatureForm

/-!
# Finitely many bundles

Up to isomorphism only finitely many bundles of quaternion algebras over a compact orbifold have
connections whose curvature is bounded by a given number: near each point these bundles have frames
with bounded derivatives, and two bundles are isomorphic if their frames are near to each other at
finitely many points.

## Main results

* `FurtherProofs.Orbifold.MetricFrame.exists_isCovered_of_norm_curvatureForm_le`
* `FurtherProofs.Orbifold.MetricFrame.exists_isBundleMap_of_norm_curvatureForm_le`
-/

open scoped Manifold Quaternion Topology RealInnerProductSpace
open Set Manifold

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace
open InstantonKnot (quaternionBasis frameMap imMatrix nearestTurn)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {n : ℕ} {T : MetricFrame I X n}

/-- The bundle `F`, given by matrices in an orthonormal basis of the fibre. -/
private def MetricBundle.matrices {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {m : ℕ}
    (F : MetricBundle T V) (b : OrthonormalBasis (Fin m) ℝ V) : MatrixBundle T m where
  cover := F.cover.matrices b
  turn_carry h hk := congrArg (fun L : V ≃ₗᵢ[ℝ] V => Matrix.of fun i j => ⟪b i, L (b j)⟫)
    (F.turn_carry h hk)
  form_carry i h hk := congrArg (fun L : V →ₗ[ℝ] V => Matrix.of fun j l => ⟪b l, L (b j)⟫)
    (F.form_carry i h hk)

variable [I.Boundaryless] [CompactSpace X] [T2Space X]

/-- **Bundles whose frames are near to each other** at finitely many points are isomorphic. -/
private theorem exists_isCovered (T : MetricFrame I X n) (K : ℝ) :
    ∃ (P : Set (X × Cover I X)) (Φ : QuaternionBundle T → X × Cover I X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) (ε : ℝ),
      P.Finite ∧ 0 < ε ∧ ∀ F F' : QuaternionBundle T, (∀ i j y, ‖F.onCover.curvature 0 i j y‖ ≤ K) →
        (∀ i j y, ‖F'.onCover.curvature 0 i j y‖ ≤ K) →
          (∀ p ∈ P, ∀ i, ‖Φ F' p (quaternionBasis i) - Φ F p (quaternionBasis i)‖ ≤ ε) →
            ∃ U : X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ], (∀ x p q, U x (p * q) = U x p * U x q) ∧
              F.cover.IsCovered F'.cover (.refl (Cover I X)) fun y => U (proj y) := by
  classical
  obtain ⟨ε, hε, hdet⟩ := InstantonKnot.exists_forall_det_imMatrix_pos
  -- frames with bounded derivatives
  choose O hO hxO hOF using fun x : X => T.cover.exists_forall_norm_deriv_le (lift x) K
  have hF (F : QuaternionBundle T) (x : X) : ∃ Φ : Cover I X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ],
      (∀ i j y, ‖F.onCover.curvature 0 i j y‖ ≤ K) → (∀ y p q, Φ y (p * q) = Φ y p * Φ y q) ∧
        ∀ y ∈ O x, ∀ q, F.cover.IsSmoothAt (fun z => Φ z q) y ∧
          ∀ i, ‖F.cover.deriv i (fun z => Φ z q) y‖ ≤ 2 * ‖q‖ := by
    by_cases h : ∀ i j y, ‖F.onCover.curvature 0 i j y‖ ≤ K
    · exact (hOF x F.onCover h).imp fun Φ hΦ _ => hΦ
    · exact ⟨fun _ => .refl ℝ ℍ[ℝ], fun h' => absurd h' h⟩
  choose Φ hΦ using hF
  -- a finite cover with a partition of unity
  choose W a hxW hWO hW using fun x => exists_isUniformized_subset ((hO x).mem_nhds (hxO x))
  obtain ⟨t, ht⟩ := CompactSpace.elim_nhds_subcover (fun x => proj '' W x) fun x =>
    (isOpenMap_proj _ (hW x).isOpen).mem_nhds ⟨lift x, hxW x, proj_lift x⟩
  obtain ⟨ρ, hρ, hsub⟩ := exists_smoothPartition I isClosed_univ (fun x : t => proj '' W x)
    (fun x => isOpenMap_proj _ (hW x).isOpen)
    ((iUnion_subtype (· ∈ t) fun x => proj '' W x).trans ht).ge
  have hc (x : t) : HasCompactSupport (ρ x) := (isClosed_tsupport _).isCompact
  have h1 (x : X) : ∑ z, ρ z x = 1 := by
    rw [← finsum_eq_sum_of_fintype]
    exact ρ.sum_eq_one (mem_univ x)
  -- the bounds and the points
  obtain ⟨B, hB⟩ := T.exists_isSmooth_near (PiLp 2 fun _ : Fin 4 => ℍ[ℝ]) (fun x : t => hW x) hρ hc
    hsub (fun x => ρ.nonneg x) 16
  choose R hR hRf hRt using fun x : t => T.cover.exists_finite_forall_norm_le
    (PiLp 2 fun _ : Fin 4 => ℍ[ℝ]) (hW x).isOpen ((hW x).isCompact_inter_preimage (hc x) (hsub x))
      inter_subset_left dense_regular (B + 16) (half_pos hε)
  refine ⟨⋃ x : t, ⋃ y : t, ⋃ w ∈ R y, {(x : X)} ×ˢ (W x ∩ proj ⁻¹' {proj w}),
    fun F p => Φ F p.1 p.2, ε / 16, ?_, by positivity, fun F F' hK hK' h => ?_⟩
  · refine finite_iUnion fun x => finite_iUnion fun y => (hRf y).biUnion fun w _ =>
      (finite_singleton _).prod ?_
    obtain h2 | ⟨u, hu, huw⟩ := (W x ∩ proj ⁻¹' {proj w}).eq_empty_or_nonempty
    · exact h2 ▸ finite_empty
    · exact ((a x).finite_toSet.image _).subset (huw ▸ (hW x).surjOn hu)
  set G := F'.toMetricBundle.tensor (F.toMetricBundle.matrices quaternionBasis)
  -- the maps between the frames, and the section near to them
  have hs (x : t) (u : Cover I X) (hu : u ∈ W x) :=
    InstantonKnot.QuaternionBundle.isSmoothAt_frameMap (F := F.onCover) (F' := F'.onCover)
      ((hΦ F x hK).2 u (hWO x hu)) ((hΦ F' x hK').2 u (hWO x hu))
  obtain ⟨S, hS, hSB⟩ := hB G (fun x => frameMap (Φ F x) (Φ F' x)) hs
  have hS' : G.cover.IsSmooth (S ∘ proj) := hS
  have hdS (u : Cover I X) (i : Fin n) : G.deriv i S (proj u) = G.cover.deriv i (S ∘ proj) u :=
    congrFun (hS.deriv_comp_proj i) u
  -- at the points the maps are near to the identity
  have h2 (x : t) {w : Cover I X} (hw : w ∈ R x) (z : t) (u : Cover I X) (hu : u ∈ W z)
      (huw : (proj u : X) = proj w) :
      ‖frameMap (Φ F z) (Φ F' z) u - WithLp.toLp 2 fun i => quaternionBasis i‖ ≤ ε / 4 :=
    (InstantonKnot.norm_frameMap_sub_le (h (z, u) (mem_iUnion.2 ⟨z, mem_iUnion.2 ⟨x,
      mem_biUnion hw ⟨rfl, hu, huw⟩⟩⟩))).trans_eq (by ring)
  have h3 (x : t) : ∀ u ∈ W x ∩ proj ⁻¹' tsupport (ρ x),
      ‖S (proj u) - frameMap (Φ F x) (Φ F' x) u‖ ≤ 2 * (ε / 2) := by
    refine hRt x G.cover (fun u => S (proj u) - frameMap (Φ F x) (Φ F' x) u)
      (fun u hu => (ContMDiffAt.sub (hS'.isSmoothAt u) (hs x u hu).1).congr_of_eventuallyEq
        (.of_forall fun _ => map_sub _ _ _)) (fun u hu => ⟨?_, fun i => ?_⟩) fun w hw => ?_
    · exact norm_sub_le_of_le (hSB u hu.2).1 (hs x u hu.1).2.1
    · refine (congrArg norm (InstantonKnot.MetricBundle.deriv_sub (hS'.isDiffAt u)
        (hs x u hu.1).1.isDiffAt)).trans_le (norm_sub_le_of_le ?_ ((hs x u hu.1).2.2 i))
      exact (congrArg norm (hdS u i).symm).trans_le ((hSB u hu.2).2.1 i)
    · have h4 := (hSB w (hR x hw).2).2.2 (h1 _) _ _ fun z u hu huw => h2 x hw z u hu huw
      have h5 := h2 x hw x w (hR x hw).1 rfl
      rw [← sub_sub_sub_cancel_right _ _ (WithLp.toLp 2 fun i => quaternionBasis i)]
      exact (norm_sub_le_of_le h4 h5).trans (by linarith)
  -- so the section is near to isomorphisms everywhere
  have h4 (x : X) : 0 < (imMatrix (S x)).det := by
    obtain ⟨z, -, hz⟩ := Finset.exists_ne_zero_of_sum_ne_zero ((h1 x).trans_ne one_ne_zero)
    obtain ⟨u, hu, rfl⟩ := hsub z (subset_tsupport _ hz)
    have h5 (p q : ℍ[ℝ]) : (Φ F z u).symm (p * q) = (Φ F z u).symm p * (Φ F z u).symm q :=
      (Φ F z u).injective (by simp [(hΦ F z hK).1])
    refine hdet ((Φ F z u).symm.trans (Φ F' z u)) _ (fun p q => ?_) ((h3 z u ⟨hu,
      subset_tsupport _ hz⟩).trans_eq (by ring))
    simp only [LinearIsometryEquiv.trans_apply, h5, (hΦ F' z hK').1]
  exact ⟨fun x => nearestTurn (S x), fun x => InstantonKnot.nearestTurn_mul _,
    InstantonKnot.QuaternionBundle.isCovered_nearestTurn (F := F.onCover) (F' := F'.onCover)
      hS'.isSmoothAt fun u => h4 (proj u)⟩

/-- **Finitely many bundles** have connections with curvature at most `C`: among enough bundles the
fibres of two are isomorphic. -/
theorem MetricFrame.exists_isCovered_of_norm_curvatureForm_le (T : MetricFrame I X n) (C : ℝ) :
    ∃ m : ℕ, ∀ (F : Fin m → QuaternionBundle T) (a : Fin m → X → PiLp 2 fun _ : Fin n => ℍ[ℝ]),
      (∀ i, (F i).IsConnection (a i)) → (∀ i x, ‖(F i).curvatureForm (a i) x‖ ≤ C) →
        ∃ i j, i ≠ j ∧ ∃ U : X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ], (∀ x p q, U x (p * q) = U x p * U x q) ∧
          (F i).cover.IsCovered (F j).cover (.refl (Cover I X)) fun y => U (proj y) := by
  obtain ⟨P, Φ, ε, hP, hε, h⟩ := exists_isCovered T C
  have := hP.fintype
  -- finitely many balls contain the values of the frames
  obtain ⟨s, -, hs, hsP⟩ := (isCompact_closedBall (0 : P → Fin 4 → ℍ[ℝ]) 1).finite_cover_balls
    (half_pos hε)
  refine ⟨hs.toFinset.card + 1, fun F a ha hC => ?_⟩
  set F₁ := fun k => (F k).recentre (ha k).1
  choose c hc hcF using fun k => mem_iUnion₂.1 (hsP
    (show (fun (p : P) i => Φ (F₁ k) p (quaternionBasis i)) ∈ Metric.closedBall 0 1 from by
      rw [mem_closedBall_zero_iff]
      refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun p =>
        (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
      rw [LinearIsometryEquiv.norm_map, quaternionBasis.norm_eq_one]))
  obtain ⟨k, -, l, -, hkl, hckl⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := Finset.univ) (t := hs.toFinset) (by simp) fun k _ => hs.mem_toFinset.2 (hc k)
  have hK (k) (i j : Fin n) (y : Cover I X) : ‖(F₁ k).onCover.curvature 0 i j y‖ ≤ C := by
    have h1 := QuaternionBundle.curvature_proj (F := F₁ k) (A := 0) (y := y)
      (MetricBundle.isSmooth_zero.isDiffAt _) i j
    rw [QuaternionBundle.curvature_recentre (ha k), add_zero] at h1
    refine (congrArg norm h1).trans_le (le_trans ?_ (hC k (proj y)))
    exact (PiLp.norm_apply_le ((F k).curvatureForm (a k) (proj y) i) j).trans
      (PiLp.norm_apply_le ((F k).curvatureForm (a k) (proj y)) i)
  exact ⟨k, l, hkl, h (F₁ k) (F₁ l) (hK k) (hK l) fun p hp i => by
    have h1 := dist_triangle_right (fun (p : P) i => Φ (F₁ l) p (quaternionBasis i))
      (fun (p : P) i => Φ (F₁ k) p (quaternionBasis i)) (c l)
    have h2 := (dist_le_pi_dist _ _ i).trans ((dist_le_pi_dist _ _ ⟨p, hp⟩).trans h1)
    rw [← dist_eq_norm]
    exact h2.trans ((add_le_add (hcF l).le ((hckl ▸ hcF k).le)).trans_eq (add_halves ε))⟩

/-- Among enough bundles which have connections with curvature at most `C` two are isomorphic. -/
theorem MetricFrame.exists_isBundleMap_of_norm_curvatureForm_le (T : MetricFrame I X n) (C : ℝ) :
    ∃ m : ℕ, ∀ (F : Fin m → QuaternionBundle T) (a : Fin m → X → PiLp 2 fun _ : Fin n => ℍ[ℝ]),
      (∀ i, (F i).IsConnection (a i)) → (∀ i x, ‖(F i).curvatureForm (a i) x‖ ≤ C) →
        ∃ i j Φ c, i ≠ j ∧ (F i).IsBundleMap (F j) (.refl X) Φ 1 c := by
  obtain ⟨m, h⟩ := T.exists_isCovered_of_norm_curvatureForm_le C
  refine ⟨m, fun F a ha hC => ?_⟩
  obtain ⟨k, l, hkl, U, hU, hUF⟩ := h F a ha hC
  obtain ⟨b, hb⟩ := QuaternionBundle.exists_isBundleMap_of_derivMatrix (F := F l) (F' := F k)
    (j := .refl X) (B := 1) (MetricBundle.AgreesAlong.refl (F k).toMetricBundle).isPositive hU
      fun x _ => ⟨_, fun y => U (proj y), ⟨isLift_refl x, hUF, fun _ _ => rfl⟩,
        InstantonKnot.MetricFrame.derivMatrix_eq_one (.refl _ _)⟩
  exact ⟨k, l, U, b, hkl, hb⟩

end FurtherProofs.Orbifold
