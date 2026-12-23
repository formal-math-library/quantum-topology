/-
Tubes about the simplices of a triangulated four-manifold.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.DiscTube
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.SimplexDisc

/-!
# Tubes about the simplices of a triangulated four-manifold

A simplex of a smooth triangulation of a closed four-manifold has a tube about any compact part of
its interior, which meets only the simplices of which it is a face.
-/

open Set Function Filter Topology Metric
open HandleCalculus.Wall (ClosedFour squash squash_zero norm_squash norm_squash_lt injective_squash
  isLocalDiffeomorph_squash preserves_squash univBall_eq_squash squash_eq_zero_iff)
open EulerVect (coords carrier mem_simplex_iff_carrier_subset carrier_subset_iff)
open AbstractSimplicialComplex (closedFace isClosed_closedFace)
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.Gompf

variable {N : ClosedFour} {k l : ℕ}

/-- The images of the points far from the origin under a radial map are far from it. -/
theorem div_le_norm_squash {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {r c : ℝ}
    (hr : 0 < r) (hc : 0 < c) {x : E} (h : 1 + ‖x‖ ^ 2 ≤ (c * ‖x‖) ^ 2) : r / c ≤ ‖squash r x‖ := by
  have h1 : √(1 + ‖x‖ ^ 2) ≤ c * ‖x‖ := (Real.sqrt_le_left (by positivity)).2 h
  rw [norm_squash hr, div_mul_eq_mul_div, div_le_div_iff₀ hc (Real.sqrt_pos.2 (by positivity)),
    mul_assoc, mul_comm ‖x‖]
  gcongr

/-- A radial map is onto the ball. -/
theorem exists_squash_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {r : ℝ}
    (hr : 0 < r) {y : E} (hy : ‖y‖ < r) : ∃ x, squash r x = y := by
  refine ⟨(OpenPartialHomeomorph.univBall (0 : E) r).symm y, ?_⟩
  rw [← univBall_eq_squash hr]
  exact (OpenPartialHomeomorph.univBall (0 : E) r).right_inv (by
    rw [OpenPartialHomeomorph.univBall_target _ hr]
    exact mem_ball_zero_iff.2 hy)

/-- A tube made thinner and shorter. -/
theorem IsCellTube.thin {φ : CellModel k l → N.carrier} (hφ : IsCellTube N φ) {r ε : ℝ}
    (hr : 0 < r) (hε : 0 < ε) : IsCellTube N (φ ∘ Prod.map (squash r) (squash ε)) := by
  have h : IsLocalDiffeomorph ((𝓡 k).prod (𝓡 l)) ((𝓡 k).prod (𝓡 l)) ∞
      (Prod.map (squash r) (squash ε) : CellModel k l → CellModel k l) := fun p =>
    (isLocalDiffeomorph_squash hr _).prodMap (isLocalDiffeomorph_squash hε _)
  refine ⟨fun p => (h p).comp _ _ (hφ.isLocalDiffeomorph _),
    hφ.injective.comp ((injective_squash hr).prodMap (injective_squash hε)), fun p => ?_⟩
  exact (hφ.preserves _).comp
    ((preserves_squash hr).prodMap (preserves_squash hε)
      ((isLocalDiffeomorph_squash hr).mdifferentiable (by simp))
      ((isLocalDiffeomorph_squash hε).mdifferentiable (by simp)) p)
    ((hφ.isLocalDiffeomorph _).mdifferentiableAt (by simp)) ((h p).mdifferentiableAt (by simp))

/-- The closed simplices are closed. -/
theorem isClosed_simplex {X : Type*} [TopologicalSpace X] {T : TriangulationB X}
    (s : Finset (Fin T.numVertices)) : IsClosed (T.simplex s) := by
  have e : T.simplex s = coords T ⁻¹' closedFace s :=
    Set.ext fun x => mem_simplex_iff_carrier_subset.trans carrier_subset_iff
  rw [e]
  exact (isClosed_closedFace _).preimage EulerVect.continuous_coords

/-- **A simplex of a triangulated four-manifold has a tube** about the part of its interior which is
outside a neighbourhood `U` of its proper faces.  The tube lies in the open star of the simplex. -/
theorem exists_isCellTube_simplex {T : TriangulationB N.carrier} (hT : T.IsOfClass (𝓡∂ 4) ∞)
    (s : T.Simplex k) (hkl : k + l = 4) {U : Set N.carrier} (hU : IsOpen U)
    (hsU : ∀ x, carrier T x ⊂ s.1 → x ∈ U) :
    ∃ φ : CellModel k l → N.carrier, IsCellTube N φ ∧ (∀ p, s.1 ⊆ carrier T (φ p)) ∧
      (∀ p, φ p ∈ T.simplex s.1 ↔ p.2 = 0) ∧
      T.simplex s.1 ⊆ U ∪ φ '' {p | ‖p.1‖ < 1 ∧ p.2 = 0} ∧
      φ '' {p | 1 ≤ ‖p.1‖ ∧ p.2 = 0} ⊆ U := by
  have hs : ∀ x ∈ T.simplex s.1, x ∉ U → carrier T x = s.1 := fun x hx hxU =>
    (mem_simplex_iff_carrier_subset.1 hx).eq_or_ssubset.resolve_right fun h => hxU (hsU x h)
  -- the part outside `U` is in a ball
  obtain ⟨R, hR, hRU⟩ : ∃ R : ℝ, 0 < R ∧ ∀ w, R / 3 ≤ ‖w‖ → simplexDisc s w ∈ U := by
    have hK : IsCompact (T.simplex s.1 \ U) := (isClosed_simplex s.1).isCompact.diff hU
    obtain ⟨R, hR⟩ := (hK.image_of_continuousOn
      (continuousOn_logCoords.mono fun x hx => (hs x hx.1 hx.2).ge)).isBounded.exists_norm_le
    refine ⟨3 * (|R| + 1), by positivity, fun w hw => by_contra fun h => ?_⟩
    have h1 := hR _ ⟨_, ⟨mem_simplex_iff_carrier_subset.2 (carrier_simplexDisc w).le, h⟩, rfl⟩
    rw [logCoords_simplexDisc] at h1
    linarith [le_abs_self R]
  -- a tube about a large ball
  obtain ⟨r, φ, hφ, -, hφc⟩ := exists_isCellTube hkl (contMDiff_simplexDisc hT)
    injective_simplexDisc (injective_mfderiv_simplexDisc hT) hR isOpen_univ fun _ _ => mem_univ _
  -- the points of the open star with coordinates in the ball
  let W : Set N.carrier := {x | s.1 ⊆ carrier T x} ∩ logCoords s ⁻¹' ball 0 R
  have hW : IsOpen W := continuousOn_logCoords.isOpen_inter_preimage
    (EulerVect.isOpen_setOf_subset_carrier _) isOpen_ball
  obtain ⟨u, v, -, hv, hu1, hv0, huv⟩ := generalized_tube_lemma
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin k)) 1)
    (isCompact_singleton (x := (0 : EuclideanSpace ℝ (Fin l))))
    (hW.preimage hφ.isLocalDiffeomorph.contMDiff.continuous) (by
      rintro ⟨x, _⟩ ⟨-, rfl⟩
      refine ⟨?_, ?_⟩
      · rw [mem_ofPred_eq, hφc, carrier_simplexDisc]
      · rw [mem_preimage, hφc, logCoords_simplexDisc]
        exact mem_ball_zero_iff.2 (norm_squash_lt hR _))
  obtain ⟨ε, hε, hεv⟩ := Metric.isOpen_iff.1 hv 0 (hv0 rfl)
  have hφW : ∀ p : CellModel k l, φ (squash 1 p.1, squash ε p.2) ∈ W := fun p =>
    huv ⟨hu1 (mem_closedBall_zero_iff.2 (norm_squash_lt one_pos _).le),
      hεv (mem_ball_zero_iff.2 (norm_squash_lt hε _))⟩
  have hφ0 : ∀ x, φ (squash 1 x, squash ε 0) = simplexDisc s (squash R (r (squash 1 x))) := by
    intro x
    rw [squash_zero, hφc]
  refine ⟨φ ∘ Prod.map (squash 1) (squash ε), hφ.thin one_pos hε, fun p => (hφW p).1,
    fun p => ⟨fun hp => ?_, fun hp => ?_⟩, fun x hx => ?_, ?_⟩
  · obtain ⟨y, hy⟩ := exists_squash_eq hR (mem_ball_zero_iff.1 (hφW p).2)
    have h1 := simplexDisc_logCoords ((mem_simplex_iff_carrier_subset.1 hp).antisymm (hφW p).1)
    have h2 : φ (r.symm y, 0) = φ (squash 1 p.1, squash ε p.2) := by
      rw [hφc, r.apply_symm_apply, hy]
      exact h1
    exact (squash_eq_zero_iff hε).1 (Prod.ext_iff.1 (hφ.injective h2)).2.symm
  · obtain ⟨x, v⟩ := p
    obtain rfl : v = 0 := hp
    refine mem_simplex_iff_carrier_subset.2 ?_
    show carrier T (φ (squash 1 x, squash ε 0)) ⊆ s.1
    rw [hφ0, carrier_simplexDisc]
  · by_cases hxU : x ∈ U
    · exact .inl hxU
    have hx1 := simplexDisc_logCoords (hs x hx hxU)
    have h1 : ‖logCoords s x‖ < R / 3 := lt_of_not_ge fun h => hxU (hx1 ▸ hRU _ h)
    obtain ⟨y, hy⟩ := exists_squash_eq hR (h1.trans (by linarith))
    have h2 : ‖y‖ < 1 / 2 := lt_of_not_ge fun h => (hy ▸ h1).not_ge
      (div_le_norm_squash hR three_pos (by nlinarith))
    obtain ⟨z, hz⟩ := exists_squash_eq one_pos (y := r.symm y) (by
      rw [r.symm.norm_map]
      linarith)
    refine .inr ⟨(z, 0), ⟨lt_of_not_ge fun h => h2.not_ge ?_, rfl⟩, ?_⟩
    · rw [← r.symm.norm_map, ← hz]
      exact div_le_norm_squash one_pos two_pos (by nlinarith)
    · show φ (squash 1 z, squash ε 0) = x
      rw [hφ0, hz, r.apply_symm_apply, hy, hx1]
  · rintro _ ⟨⟨x, v⟩, ⟨hx, hv⟩, rfl⟩
    obtain rfl : v = 0 := hv
    show φ (squash 1 x, squash ε 0) ∈ U
    rw [hφ0]
    have h1 : 1 / 2 ≤ ‖r (squash 1 x)‖ := by
      rw [r.norm_map]
      exact div_le_norm_squash one_pos two_pos (by nlinarith [show 1 ≤ ‖x‖ from hx])
    exact hRU _ (div_le_norm_squash hR three_pos (by nlinarith))

end HandleCalculus.Gompf
