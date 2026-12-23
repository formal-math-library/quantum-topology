/-
Diffeomorphisms of the surface of a model that keep the two circles of the torus.
-/
import Canon.FloerAnalysis.Moves
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.InnerChart
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.PlumbingMarking
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.TorusPiece

/-!
# The stabiliser of the two circles of a handle

The surface of a model is an old surface sewn to a torus.  A diffeomorphism of it that keeps the two
circles of the torus is isotopic, off a point of the old surface, to one that is the identity or the
half turn on the torus and a diffeomorphism of the old surface elsewhere.

## Main results

* `FurtherProofs.FloerNaturality.exists_torusPiece`: the torus with a small hole in the model.
* `FurtherProofs.FloerNaturality.exists_isotopic_sewn`: the theorem.

Route: make the diffeomorphism standard on the torus off a small disc; what is left extends over the
disc of the old surface.
-/

open Set Function Metric HeegaardFloer FloerAnalysis FloerAnalysis.Stab FloerAnalysis.OneHandle
open FloerAnalysis.PairBlend
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherProofs.FloerNaturality

/-- The change of coordinates in the neck of a model. -/
private def inversion {l : ℝ} (hl : 0 < l) : OpenPartialHomeomorph ℂ ℂ where
  toFun ζ := l / ζ
  invFun ζ := l / ζ
  source := {0}ᶜ
  target := {0}ᶜ
  map_source' _ h := div_ne_zero (Complex.ofReal_ne_zero.2 hl.ne') h
  map_target' _ h := div_ne_zero (Complex.ofReal_ne_zero.2 hl.ne') h
  left_inv' _ _ := div_div_cancel₀ (Complex.ofReal_ne_zero.2 hl.ne')
  right_inv' _ _ := div_div_cancel₀ (Complex.ofReal_ne_zero.2 hl.ne')
  open_source := isOpen_compl_singleton
  open_target := isOpen_compl_singleton
  continuousOn_toFun := continuousOn_const.div continuousOn_id fun _ h => h
  continuousOn_invFun := continuousOn_const.div continuousOn_id fun _ h => h

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  {c c₀ : BoundaryCoordinates S 1} {l : ℝ}

/-- A coordinate is an oriented piece, both ways. -/
private theorem isOrientedPiece_coord {P : Type*} [TopologicalSpace P] [ChartedSpace ℂ P]
    [RiemannSurface P] (c : BoundaryCoordinates P 1) :
    IsOrientedPiece (c.coord 0) ∧ IsOrientedPiece (c.coord 0).symm :=
  isOrientedPiece_of_contMDiffOn ⟨contMDiffOn_of_mem_maximalAtlas (c.coord_mem 0),
    contMDiffOn_symm_of_mem_maximalAtlas (c.coord_mem 0)⟩

/-- **The torus in a model.**  The piece of the torus in a model and the collar of the disc of the
old surface make an embedded torus with a hole of radius `l / 16`. -/
theorem exists_torusPiece (hc : IsShrunkCoordinate c c₀ l) :
    ∃ J : AngleTorus → ModelSurface c, IsTorusPiece J (l / 16) ∧
      EqOn J (newMap c) (newMap c).source ∧
      (∀ x ∈ (c₀.coord 0).source, l / 4 < ‖c₀.coord 0 x‖ →
        J (centredProj (l / 4 / c₀.coord 0 x)) = oldMap c x) ∧
      ∀ x ∈ (oldMap c).source, x ∉ (c₀.coord 0).source →
        oldMap c x ∉ J '' (centredProj '' closedBall 0 (l / 16))ᶜ := by
  have hl := hc.pos
  have hlC : (l : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hl.ne'
  set T := torusCoordinates.coord 0
  set φ := c₀.coord 0
  set e : OpenPartialHomeomorph AngleTorus (ModelSurface c) :=
    T ≫ₕ inversion hl ≫ₕ φ.symm ≫ₕ oldMap c
  have he : IsOrientedPiece e := (isOrientedPiece_coord torusCoordinates).1.trans
    ((isOrientedPiece_of_contMDiffOn (e := inversion hl)
      ⟨(contDiffOn_const.div contDiffOn_id fun _ h => h).contMDiffOn,
        (contDiffOn_const.div contDiffOn_id fun _ h => h).contMDiffOn⟩).1.trans
      ((isOrientedPiece_coord c₀).2.trans
        (isOrientedPiece_of_contMDiffOn (contMDiffOn_oldMap c)).1))
  have hn : IsOrientedPiece (newMap c) := (isOrientedPiece_of_contMDiffOn (contMDiffOn_newMap c)).1
  have hdiv : ∀ w : ℂ, ‖(l : ℂ) / w‖ = l / ‖w‖ := fun w => by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hl.le]
  have hT4 : ∀ y ∈ T.source, ‖T y‖ < 4 := fun y hy => by
    have h := T.map_source hy
    rwa [torusCoordinates_target, mem_ball_zero_iff] at h
  have hval : ∀ y, e y = oldMap c (φ.symm (l / T y)) := fun _ => rfl
  have hmem : ∀ y, y ∈ e.source ↔ y ∈ T.source ∧ T y ≠ 0 ∧ (l : ℂ) / T y ∈ φ.target ∧
      φ.symm (l / T y) ∈ (oldMap c).source := fun y => by simp [e, inversion]
  have hes : ∀ y, y ∈ e.source ↔ y ∈ T.source ∧ l / 4 < ‖T y‖ := fun y => by
    rw [hmem, hc.target₀, mem_ball_zero_iff, hdiv]
    refine and_congr_right fun hy => ⟨fun ⟨h2, h3, _⟩ => ?_, fun h2 => ?_⟩
    · rw [div_lt_iff₀ (norm_pos_iff.2 h2)] at h3
      linarith
    · have h0 : 0 < ‖T y‖ := lt_trans (by linarith) h2
      have h3 : l / ‖T y‖ < 4 := by rw [div_lt_iff₀ h0]; linarith
      have ht : (l : ℂ) / T y ∈ φ.target := by rwa [hc.target₀, mem_ball_zero_iff, hdiv]
      refine ⟨norm_pos_iff.1 h0, h3, hc.mem_oldMap_source fun h => ?_⟩
      have h4 := h.2
      rw [φ.right_inv ht, hdiv, div_le_iff₀ h0] at h4
      nlinarith [hT4 y hy]
  -- the coordinates are inverse to each other
  have hcoord : ∀ y ∈ e.source, φ.symm (l / T y) ∈ (c.coord 0).source →
      (c.coord 0 (φ.symm (l / T y)))⁻¹ = T y := fun y hy hx => by
    obtain ⟨-, h0, ht, -⟩ := (hmem y).1 hy
    have h : (l : ℂ) * (T y)⁻¹ = l * c.coord 0 (φ.symm (l / T y)) := by
      rw [← div_eq_mul_inv, ← hc.coord_eq _ hx]
      exact (φ.right_inv ht).symm
    rw [← mul_left_cancel₀ hlC h, inv_inv]
  have heq : EqOn (newMap c) e ((newMap c).source ∩ e.source) := fun y hy => by
    obtain ⟨hyT, h0, ht, hx⟩ := (hmem y).1 hy.2
    have h1 : 1 / 4 < ‖T y‖ := by
      have h := hy.1
      rw [newMap_source c hc.target] at h
      by_contra! hle
      exact h ⟨T y, mem_closedBall_zero_iff.2 hle, T.left_inv hyT⟩
    have hxc : φ.symm (l / T y) ∈ (c.coord 0).source := (hc.mem_source _).2 ⟨φ.map_target ht, by
      rw [φ.right_inv ht, hdiv, div_lt_iff₀ (norm_pos_iff.2 h0)]
      nlinarith⟩
    show newMap c y = oldMap c (φ.symm (l / T y))
    rw [oldMap_eq_newMap c hx hxc, hcoord y hy.2 hxc, T.left_inv hyT]
  obtain ⟨F, hFs, -, hF₁, hF₂, -, -⟩ := exists_glue (newMap c) e heq fun y hy y' hy' h => by
    obtain ⟨hyT, -, -, hx⟩ := (hmem y').1 hy'
    obtain ⟨h1, -, h3, h4⟩ := coord_of_oldMap_eq_newMap c hx hy h.symm
    exact T.injOn h3 hyT (h4.trans (hcoord y' hy' h1))
  have hev : ∀ y ∈ F.source, (y ∈ (newMap c).source ∧ F =ᶠ[𝓝 y] newMap c) ∨
      (y ∈ e.source ∧ F =ᶠ[𝓝 y] e) := fun y hy =>
    (hFs ▸ hy : y ∈ (newMap c).source ∪ e.source).imp
      (fun h => ⟨h, hF₁.eventuallyEq_of_mem ((newMap c).open_source.mem_nhds h)⟩)
      fun h => ⟨h, hF₂.eventuallyEq_of_mem (e.open_source.mem_nhds h)⟩
  have hsymm : ∀ w, T.symm w = centredProj (w / 4) := torusCoord_symm_eq
  have hsub : (centredProj '' closedBall 0 (l / 16))ᶜ ⊆ F.source := fun y hy => by
    rw [hFs]
    refine or_iff_not_imp_left.2 fun h => ?_
    rw [newMap_source c hc.target, mem_compl_iff, not_not] at h
    obtain ⟨w, hw, rfl⟩ := h
    have hwt : w ∈ T.target := by
      rw [torusCoordinates_target]
      exact closedBall_subset_ball (by norm_num) hw
    refine (hes _).2 ⟨T.map_target hwt, ?_⟩
    rw [T.right_inv hwt]
    by_contra! hle
    exact hy ⟨w / 4, by
      rw [mem_closedBall_zero_iff, norm_div, show ‖(4 : ℂ)‖ = 4 by norm_num]
      linarith, (hsymm w).symm⟩
  refine ⟨F, ⟨fun y hy => ?_, F.injOn.mono hsub, fun y hy => ?_⟩, hF₁, fun x hx hxl => ?_,
    fun x hx hx₀ => ?_⟩
  · refine ContMDiffAt.contMDiffWithinAt ?_
    rcases hev y (hsub hy) with ⟨h, h'⟩ | ⟨h, h'⟩
    · exact (hn.1.contMDiffAt ((newMap c).open_source.mem_nhds h)).congr_of_eventuallyEq h'
    · exact (he.1.contMDiffAt (e.open_source.mem_nhds h)).congr_of_eventuallyEq h'
  · rcases hev y (hsub hy) with ⟨h, h'⟩ | ⟨h, h'⟩
    · exact (hn.2.2 y h).trans_eq (congrArg ContinuousLinearMap.det h'.mfderiv_eq.symm)
    · exact (he.2.2 y h).trans_eq (congrArg ContinuousLinearMap.det h'.mfderiv_eq.symm)
  · have h0 : 0 < ‖φ x‖ := lt_trans (by linarith) hxl
    have h4 : ‖φ x‖ < 4 := by
      have h := φ.map_source hx
      rwa [hc.target₀, mem_ball_zero_iff] at h
    have hwt : (l : ℂ) / φ x ∈ T.target := by
      rw [torusCoordinates_target, mem_ball_zero_iff, hdiv, div_lt_iff₀ h0]
      linarith
    have hy : T.symm (l / φ x) ∈ e.source := (hes _).2 ⟨T.map_target hwt, by
      rw [T.right_inv hwt, hdiv, lt_div_iff₀ h0]
      nlinarith⟩
    rw [div_right_comm, ← hsymm, hF₂ hy, hval, T.right_inv hwt, div_div_cancel₀ hlC, φ.left_inv hx]
  · rintro ⟨y, hy, h⟩
    rcases (hFs ▸ hsub hy : y ∈ (newMap c).source ∪ e.source) with hy | hy
    · rw [hF₁ hy] at h
      exact hx₀ ((hc.mem_source x).1 (coord_of_oldMap_eq_newMap c hx hy h.symm).1).1
    · rw [hF₂ hy, hval] at h
      obtain ⟨-, -, ht, hs⟩ := (hmem y).1 hy
      exact hx₀ ((oldMap c).injOn hs hx h ▸ φ.map_target ht)

/-- The points of the old surface in the old piece. -/
private theorem lt_norm_of_mem_oldMap_source (hc : IsShrunkCoordinate c c₀ l) {x : S}
    (hx : x ∈ (oldMap c).source) (hx₀ : x ∈ (c₀.coord 0).source) : l / 4 < ‖c₀.coord 0 x‖ := by
  by_contra! hle
  have hxc : x ∈ (c.coord 0).source := (hc.mem_source x).2 ⟨hx₀, by linarith [hc.pos]⟩
  rw [hc.coord_eq x hxc, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc.pos.le] at hle
  rw [oldMap_source] at hx
  exact hx ⟨c.coord 0 x, mem_closedBall_zero_iff.2 (le_of_mul_le_mul_left (by linarith) hc.pos),
    (c.coord 0).left_inv hxc⟩

/-- The identity or the half turn of a disc. -/
private def discTurn {σ : ℂ} (hσ : σ * σ = 1) : OpenPartialHomeomorph ℂ ℂ where
  toFun ζ := σ * ζ
  invFun ζ := σ * ζ
  source := ball 0 3
  target := ball 0 3
  map_source' ζ h := by
    have : ‖σ‖ = 1 := Complex.norm_eq_one_of_pow_eq_one (n := 2) (by rw [sq, hσ]) two_ne_zero
    rwa [mem_ball_zero_iff, norm_mul, this, one_mul, ← mem_ball_zero_iff]
  map_target' ζ h := by
    have : ‖σ‖ = 1 := Complex.norm_eq_one_of_pow_eq_one (n := 2) (by rw [sq, hσ]) two_ne_zero
    rwa [mem_ball_zero_iff, norm_mul, this, one_mul, ← mem_ball_zero_iff]
  left_inv' ζ _ := by rw [← mul_assoc, hσ, one_mul]
  right_inv' ζ _ := by rw [← mul_assoc, hσ, one_mul]
  open_source := isOpen_ball
  open_target := isOpen_ball
  continuousOn_toFun := (continuous_const.mul continuous_id).continuousOn
  continuousOn_invFun := (continuous_const.mul continuous_id).continuousOn

/-- **Descent to the old surface.**  A diffeomorphism of the model that turns the torus and the
collar of its disc comes from a diffeomorphism of the old surface. -/
private theorem exists_old_diffeomorph (hc : IsShrunkCoordinate c c₀ l) {σ : ℂ} (hσ : σ * σ = 1)
    (g : ModelSurface c ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ModelSurface c)
    (hg : IsOrientationPreservingOn g univ)
    (hgt : ∀ p, g p ∈ (oldMap c).target ↔ p ∈ (oldMap c).target)
    (hgc : ∀ x ∈ (c₀.coord 0).source, l / 4 < ‖c₀.coord 0 x‖ → ‖c₀.coord 0 x‖ < 3 →
      g (oldMap c x) = oldMap c ((c₀.coord 0).symm (σ * c₀.coord 0 x))) :
    ∃ Z : S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S, IsOrientationPreservingOn Z univ ∧
      (∀ x ∈ (c₀.coord 0).source, ‖c₀.coord 0 x‖ < 3 →
        Z x ∈ (c₀.coord 0).source ∧ c₀.coord 0 (Z x) = σ * c₀.coord 0 x) ∧
      ∀ x ∈ (oldMap c).source, Z x ∈ (oldMap c).source ∧ g (oldMap c x) = oldMap c (Z x) := by
  have hn : ‖σ‖ = 1 :=
    Complex.norm_eq_one_of_pow_eq_one (n := 2) (by rw [sq, hσ]) two_ne_zero
  set φ := c₀.coord 0
  have hturn : ∀ x ∈ φ.source, ‖φ x‖ < 3 → σ * φ x ∈ φ.target := fun x _ h => by
    rw [hc.target₀, mem_ball_zero_iff, norm_mul, hn, one_mul]
    linarith
  have hold : ∀ x ∈ φ.source, l / 4 < ‖φ x‖ → x ∈ (oldMap c).source := fun x _ h =>
    hc.mem_oldMap_source fun h' => absurd h'.2 (not_le.2 h)
  set e : OpenPartialHomeomorph S S := φ ≫ₕ discTurn hσ ≫ₕ φ.symm
  set k : OpenPartialHomeomorph S S :=
    oldMap c ≫ₕ g.toHomeomorph.toOpenPartialHomeomorph ≫ₕ (oldMap c).symm
  have hρ : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω (fun ζ : ℂ => σ * ζ) (ball 0 3) :=
    (contDiff_const.mul contDiff_id).contDiffOn.contMDiffOn
  have he : IsOrientedPiece e := (isOrientedPiece_coord c₀).1.trans
    ((isOrientedPiece_of_contMDiffOn (e := discTurn hσ) ⟨hρ, hρ⟩).1.trans
      (isOrientedPiece_coord c₀).2)
  have hk : IsOrientedPiece k := (isOrientedPiece_of_contMDiffOn (contMDiffOn_oldMap c)).1.trans
    ((isOrientedPiece_diffeomorph hg).trans
      (isOrientedPiece_of_contMDiffOn (contMDiffOn_oldMap c)).2)
  have hes : ∀ x, x ∈ e.source ↔ x ∈ φ.source ∧ ‖φ x‖ < 3 := fun x => by
    have h : x ∈ e.source ↔ x ∈ φ.source ∧ φ x ∈ ball (0 : ℂ) 3 ∧ σ * φ x ∈ φ.target := by
      simp [e, discTurn]
    rw [h, mem_ball_zero_iff]
    exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, hturn x h.1 h.2⟩⟩
  have het : ∀ x, x ∈ e.target ↔ x ∈ φ.source ∧ ‖φ x‖ < 3 := fun x => by
    have h : x ∈ e.target ↔ x ∈ φ.source ∧ φ x ∈ ball (0 : ℂ) 3 ∧ σ * φ x ∈ φ.target := by
      simp [e, discTurn, and_assoc]
    rw [h, mem_ball_zero_iff]
    exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, hturn x h.1 h.2⟩⟩
  have hks : ∀ x, x ∈ k.source ↔ x ∈ (oldMap c).source := fun x => by
    have h : x ∈ (oldMap c).source → g (oldMap c x) ∈ (oldMap c).target := fun h =>
      (hgt _).2 ((oldMap c).map_source h)
    simpa [k] using h
  have hkt : ∀ x, x ∈ k.target ↔ x ∈ (oldMap c).source := fun x => by
    have h : x ∈ (oldMap c).source → g.symm (oldMap c x) ∈ (oldMap c).target := fun h =>
      (hgt _).1 (by rw [g.apply_symm_apply]; exact (oldMap c).map_source h)
    simpa [k] using h
  have hev : ∀ x, e x = φ.symm (σ * φ x) := fun _ => rfl
  have hkv : ∀ x ∈ (oldMap c).source, oldMap c (k x) = g (oldMap c x) := fun x hx =>
    (oldMap c).right_inv ((hgt _).2 ((oldMap c).map_source hx))
  have hke : ∀ x ∈ (oldMap c).source, k x ∈ (oldMap c).source := fun x hx =>
    (oldMap c).map_target ((hgt _).2 ((oldMap c).map_source hx))
  -- the turned point of the collar
  have hcol : ∀ x ∈ φ.source, ‖φ x‖ < 3 → e x ∈ φ.source ∧ φ (e x) = σ * φ x := fun x hx h =>
    ⟨φ.map_target (hturn x hx h), φ.right_inv (hturn x hx h)⟩
  have hnorm : ∀ x ∈ φ.source, ‖φ x‖ < 3 → ‖φ (e x)‖ = ‖φ x‖ := fun x hx h => by
    rw [(hcol x hx h).2, norm_mul, hn, one_mul]
  have hcov : ∀ x, (x ∈ φ.source ∧ ‖φ x‖ < 3) ∨ x ∈ (oldMap c).source := fun x => by
    refine or_iff_not_imp_left.2 fun h => hc.mem_oldMap_source fun h' => h ⟨h'.1, ?_⟩
    linarith [h'.2, hc.le_one]
  have heq : ∀ x ∈ φ.source, ‖φ x‖ < 3 → x ∈ (oldMap c).source → e x = k x := fun x hx h hxo => by
    have hl := lt_norm_of_mem_oldMap_source hc hxo hx
    refine (oldMap c).injOn (hold _ (hcol x hx h).1 (by rwa [hnorm x hx h])) (hke x hxo) ?_
    rw [hkv x hxo, hgc x hx hl h, hev]
  obtain ⟨Z, hZ, hZe, hZk⟩ := exists_diffeomorph_of_pieces he hk
    (fun x hx => heq x ((hes x).1 hx.1).1 ((hes x).1 hx.1).2 ((hks x).1 hx.2))
    (fun x hx y hy h => by
      obtain ⟨hx, h3⟩ := (hes x).1 hx
      have hl := lt_norm_of_mem_oldMap_source hc (h ▸ hke y ((hks y).1 hy)) (hcol x hx h3).1
      have hxo := hold x hx (by rwa [← hnorm x hx h3])
      exact k.injOn ((hks x).2 hxo) hy ((heq x hx h3 hxo).symm.trans h))
    (eq_univ_of_forall fun x => (hcov x).imp (hes x).2 (hks x).2)
    (eq_univ_of_forall fun x => (hcov x).imp (het x).2 (hkt x).2)
  refine ⟨Z, hZ, fun x hx h => ?_, fun x hx => ?_⟩
  · rw [hZe ((hes x).2 ⟨hx, h⟩)]
    exact hcol x hx h
  · rw [hZk ((hks x).2 hx), hkv x hx]
    exact ⟨hke x hx, rfl⟩

/-- **The stabiliser of the two circles.**  A diffeomorphism of the surface of a model that keeps
the two circles of the torus is isotopic to one that is the identity or the half turn of the torus
and a diffeomorphism of the old surface. -/
theorem exists_isotopic_sewn {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
    [CompactSpace S] [ConnectedSpace S] {c c₀ : BoundaryCoordinates S 1} {l : ℝ}
    (hc : IsShrunkCoordinate c c₀ l) (hl : l ≤ 1 / 2) {w : S} (hw : w ∉ (c₀.coord 0).source)
    (f : ModelSurface c ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ModelSurface c)
    (hf : IsOrientationPreservingOn f univ) (hfw : f (oldMap c w) = oldMap c w)
    (hfl : f '' (newMap c '' range torusLower) = newMap c '' range torusLower)
    (hfu : f '' (newMap c '' range torusUpper) = newMap c '' range torusUpper) :
    ∃ (Z : S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S) (T : AngleTorus → AngleTorus) (σ : ℂ)
      (Φ : ℝ → ModelSurface c ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ModelSurface c),
      (T = id ∧ σ = 1 ∨ T = halfTurn ∧ σ = -1) ∧ Z w = w ∧ IsOrientationPreservingOn Z univ ∧
      (∀ x ∈ (c₀.coord 0).source, ‖c₀.coord 0 x‖ < 3 →
        Z x ∈ (c₀.coord 0).source ∧ c₀.coord 0 (Z x) = σ * c₀.coord 0 x) ∧
      ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞ (fun p : ℝ × ModelSurface c => Φ p.1 p.2) ∧
      ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞
        (fun p : ℝ × ModelSurface c => (Φ p.1).symm p.2) ∧
      (∀ x, Φ 0 x = x) ∧ (∀ t, Φ t (oldMap c w) = oldMap c w) ∧
      (∀ x ∈ (oldMap c).source, Φ 1 (f (oldMap c x)) = oldMap c (Z x)) ∧
      ∀ y ∈ (newMap c).source, Φ 1 (f (newMap c y)) = newMap c (T y) := by
  have := SmoothEmbedding.isManifold_real (ModelSurface c)
  have hlpos := hc.pos
  obtain ⟨J, hJ, hJn, hJo, hJw⟩ := exists_torusPiece hc
  have hwo : w ∈ (oldMap c).source := hc.mem_oldMap_source fun h => hw h.1
  have hcirc : ∀ γ : Circle → AngleTorus, (∀ t, γ t ∉ (torusCoordinates.coord 0).source) →
      newMap c '' range γ = J '' range γ := fun γ hγ => by
    refine image_congr ?_
    rintro _ ⟨t, rfl⟩
    refine (hJn ?_).symm
    rw [newMap_source c hc.target]
    exact notMem_small_disc torusCoordinates (hγ t)
  rw [hcirc torusLower fun t => (mk_notMem_torusCoord_source t).1] at hfl
  rw [hcirc torusUpper fun t => (mk_notMem_torusCoord_source t).2] at hfu
  have hiff : ∀ K : Set (ModelSurface c), f '' K = K → ∀ x, f x ∈ K ↔ x ∈ K := fun K hK x => by
    refine ⟨fun h => ?_, fun h => hK ▸ mem_image_of_mem f h⟩
    rw [← hK] at h
    obtain ⟨y, hy, e⟩ := h
    exact f.injective e ▸ hy
  obtain ⟨σ, hσ, A, hA⟩ := hJ.exists_turn (R := l / 12) (P := {oldMap c w}) (by linarith)
    (by linarith) (by linarith) (disjoint_singleton_left.2 (hJw w hwo hw)) f
    (fun x => hf x (mem_univ x)) (by rintro _ rfl; exact hfw) (hiff _ hfl) (hiff _ hfu)
  have hσσ : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hn : ‖σ‖ = 1 :=
    Complex.norm_eq_one_of_pow_eq_one (n := 2) (by rw [sq, hσσ]) two_ne_zero
  obtain ⟨T, hT, hTσ⟩ : ∃ T : AngleTorus → AngleTorus, (T = id ∧ σ = 1 ∨ T = halfTurn ∧ σ = -1) ∧
      ∀ v, T (centredProj v) = centredProj (σ * v) := by
    rcases hσ with rfl | rfl
    · exact ⟨id, Or.inl ⟨rfl, rfl⟩, fun v => by rw [one_mul, id]⟩
    · exact ⟨halfTurn, Or.inr ⟨rfl, rfl⟩, fun v => by rw [neg_one_mul, centredProj_neg]⟩
  have hTT : ∀ y, T (T y) = y := fun y => by
    rw [← centredProj_centredLift y, hTσ, hTσ, ← mul_assoc, hσσ, one_mul]
  have hTn : ∀ y, ‖centredLift (T y)‖ < Real.pi → ‖centredLift y‖ = ‖centredLift (T y)‖ :=
    fun y hy => by
      have h : y = centredProj (σ * centredLift (T y)) := by
        rw [← hTσ, centredProj_centredLift, hTT]
      have e : ‖σ * centredLift (T y)‖ = ‖centredLift (T y)‖ := by rw [norm_mul, hn, one_mul]
      conv_lhs => rw [h, centredLift_centredProj (e ▸ hy), e]
  have hnew : ∀ y, y ∈ (newMap c).source ↔ 1 / 16 < ‖centredLift y‖ := fun y => by
    rw [newMap_source c hc.target, mem_compl_iff, mem_torusDisc_iff (by norm_num), not_le]
    exact ⟨fun h => by linarith, fun h => by linarith⟩
  have hTs : ∀ y ∈ (newMap c).source, T y ∈ (newMap c).source := fun y hy => by
    rw [hnew] at hy ⊢
    by_contra! hle
    rw [hTn y (by linarith [Real.pi_gt_three])] at hy
    linarith
  -- the composite on the two pieces
  set g := f.trans (A.map 1)
  have hgn : ∀ y ∈ (newMap c).source, g (newMap c y) = newMap c (T y) := fun y hy => by
    have hre : |(centredLift y).re| ≤ Real.pi ∧ |(centredLift y).im| ≤ Real.pi := by
      simp [centredLift, AngleTorus.chart_apply, AngleTorus.angleChart_apply, Complex.abs_arg_le_pi]
    have h := hA (centredLift y) (by linarith [(hnew y).1 hy]) hre.1 hre.2
    rwa [← hTσ, centredProj_centredLift, hJn hy, hJn (hTs y hy)] at h
  have hgc : ∀ x ∈ (c₀.coord 0).source, l / 4 < ‖c₀.coord 0 x‖ → ‖c₀.coord 0 x‖ < 3 →
      g (oldMap c x) = oldMap c ((c₀.coord 0).symm (σ * c₀.coord 0 x)) := fun x hx h1 h3 => by
    have h0 : 0 < ‖c₀.coord 0 x‖ := lt_trans (by linarith) h1
    have hv : ‖(l : ℂ) / 4 / c₀.coord 0 x‖ = l / 4 / ‖c₀.coord 0 x‖ := by
      rw [norm_div, norm_div, Complex.norm_real, Real.norm_of_nonneg hlpos.le, Complex.norm_ofNat]
    have hv1 : ‖(l : ℂ) / 4 / c₀.coord 0 x‖ < 1 := by rwa [hv, div_lt_one h0]
    have hσx : σ * c₀.coord 0 x ∈ (c₀.coord 0).target := by
      rw [hc.target₀, mem_ball_zero_iff, norm_mul, hn, one_mul]
      linarith
    have h := hA _ (by rw [hv, le_div_iff₀ h0]; nlinarith)
      (by linarith [Complex.abs_re_le_norm ((l : ℂ) / 4 / c₀.coord 0 x), Real.pi_gt_three])
      (by linarith [Complex.abs_im_le_norm ((l : ℂ) / 4 / c₀.coord 0 x), Real.pi_gt_three])
    have e := hJo _ ((c₀.coord 0).map_target hσx)
      (by rwa [(c₀.coord 0).right_inv hσx, norm_mul, hn, one_mul])
    have e' : σ * ((l : ℂ) / 4 / c₀.coord 0 x) = l / 4 / (σ * c₀.coord 0 x) := by
      rcases hσ with rfl | rfl <;> ring
    rwa [hJo x hx h1, e', ← (c₀.coord 0).right_inv hσx, e] at h
  have hout : ∀ p ∉ (oldMap c).target, ∃ y ∈ (newMap c).source, 1 ≤ ‖centredLift y‖ ∧
      newMap c y = p := fun p hp => by
    have hpt := (mem_oldMap_target_or c p).resolve_left hp
    have hys := (newMap c).map_target hpt
    refine ⟨_, hys, ?_, (newMap c).right_inv hpt⟩
    by_contra! hlt
    set v := centredLift ((newMap c).symm p) with hv
    have hv0 := (hnew _).1 hys
    have hn0 : 0 < ‖v‖ := by linarith
    have hx : (l : ℂ) / 4 / v ∈ (c₀.coord 0).target := by
      rw [hc.target₀, mem_ball_zero_iff, norm_div, norm_div, Complex.norm_real,
        Real.norm_of_nonneg hlpos.le, Complex.norm_ofNat, div_lt_iff₀ hn0]
      linarith
    have hx' : l / 4 < ‖c₀.coord 0 ((c₀.coord 0).symm (l / 4 / v))‖ := by
      rw [(c₀.coord 0).right_inv hx, norm_div, norm_div, Complex.norm_real,
        Real.norm_of_nonneg hlpos.le, Complex.norm_ofNat, lt_div_iff₀ hn0]
      nlinarith
    have h := hJo _ ((c₀.coord 0).map_target hx) hx'
    rw [(c₀.coord 0).right_inv hx, div_div_cancel₀ (by simp [hlpos.ne']), hv,
      centredProj_centredLift, hJn hys, (newMap c).right_inv hpt] at h
    exact hp (h ▸ (oldMap c).map_source (hc.mem_oldMap_source fun h => absurd h.2 (not_le.2 hx')))
  have hout' : ∀ y ∈ (newMap c).source, 1 ≤ ‖centredLift y‖ → newMap c (T y) ∉ (oldMap c).target :=
    fun y hy h => by
      refine newMap_notMem_oldMap_target c (hTs y hy) fun h' => ?_
      rw [mem_torusCoordinates_source] at h'
      rw [hTn y (by linarith [Real.pi_gt_three])] at h
      linarith
  have hgt : ∀ p, g p ∈ (oldMap c).target ↔ p ∈ (oldMap c).target := fun p => by
    refine not_iff_not.1 ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨y, hy, h1, e⟩ := hout _ h
      have h' : g (newMap c (T y)) = g p := by rw [hgn _ (hTs y hy), hTT, e]
      have : p = newMap c (T y) := (g.injective h').symm
      exact this ▸ hout' y hy h1
    · obtain ⟨y, hy, h1, rfl⟩ := hout _ h
      exact (hgn y hy).symm ▸ hout' y hy h1
  have hA' := FarFloer.Signs.isOrientationPreservingOn_of_diffeotopy A.map A.contMDiff_map
    A.map_zero 1
  obtain ⟨Z, hZ, hZc, hZo⟩ := exists_old_diffeomorph hc hσσ g (fun x _ =>
    BP.det_mfderiv_comp_pos (f := f) (g := A.map 1) (f.mdifferentiable (by simp) x)
      ((A.map 1).mdifferentiable (by simp) _) (hf x (mem_univ x)) (hA' _ (mem_univ _))) hgt hgc
  have hgw : g (oldMap c w) = oldMap c w :=
    (congrArg (A.map 1) hfw).trans (A.map_eq_self 1 _ rfl)
  exact ⟨Z, T, σ, A.map, hT,
    (oldMap c).injOn (hZo w hwo).1 hwo ((hZo w hwo).2.symm.trans hgw), hZ, hZc, A.contMDiff_map,
    A.contMDiff_symm, A.map_zero, fun t => A.map_eq_self t _ rfl, fun x hx => (hZo x hx).2, hgn⟩

end FurtherProofs.FloerNaturality

end
