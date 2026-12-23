/-
Sections over three-cells from discs.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.CellSection
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.DiscTube
import Canon.Lemmas.Manifold.Orientation.ConvexCombination

/-!
# Sections over three-cells from discs

Let a map of four-manifolds send a three-dimensional disc to the tube of a cell, in the standard way
at its end.  Then a homotopy of the map makes the disc a section over the cell.  Near the disc the
new map has the normal coordinate of the disc itself, at the end it is the given map, and between
the two it is a mean of both in the coordinates of the tube.  Both are positive across the disc, so
the mean is a positive local diffeomorphism too.

## Main results

* `HandleCalculus.Gompf.exists_coordinates`: positive coordinates about a disc.
* `HandleCalculus.Gompf.exists_homotopic_combo`: a map is moved in the coordinates of a tube.
* `HandleCalculus.Gompf.exists_isCellSection`: a disc is made a section over a cell.
-/

open Set Function Filter Topology Metric Module
open HandleCalculus.Wall (ClosedFour squash isInteriorPoint isLocalDiffeomorph_squash
  exists_squash_eq)
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.Gompf

variable {M N : ClosedFour} {k l : ℕ}

/-- The coordinates of a tube are positive. -/
theorem IsCellTube.preservesAt_invFun {φ : CellModel k l → N.carrier} (hφ : IsCellTube N φ)
    (p : CellModel k l) : N.orientation.PreservesAt
      ((Manifold.Orientation.euclidean k).prod (Manifold.Orientation.euclidean l))
      (invFun φ) (φ p) := by
  refine Manifold.Orientation.PreservesAt.of_comp_right (hφ.preserves p) ?_
    ((hφ.isLocalDiffeomorphAt_invFun p).mdifferentiableAt (by simp))
    ((hφ.isLocalDiffeomorph p).mdifferentiableAt (by simp))
  rw [(leftInverse_invFun hφ.injective).comp_eq_id]
  exact Manifold.Orientation.preservesAt_id _ p

/-- **The map is moved in the coordinates of a tube.** -/
theorem exists_homotopic_combo (f : C(M.carrier, N.carrier)) {φ : CellModel k l → N.carrier}
    (hφ : IsCellTube N φ) {β : M.carrier → ℝ} (hβ : Continuous β)
    {h : M.carrier → CellModel k l} (hh : ∀ y ∈ tsupport β, f y ∈ range φ ∧ ContinuousAt h y) :
    ∃ (g : C(M.carrier, N.carrier)) (K : Set N.carrier), IsCompact K ∧ K ⊆ range φ ∧
      f.Homotopic g ∧ (∀ y, g y ≠ f y → f y ∈ K ∧ g y ∈ K) ∧ ∀ y, f y ∈ range φ →
        g y = φ (invFun φ (f y) + β y • (h y - invFun φ (f y))) := by
  classical
  have hV : IsOpen (f ⁻¹' range φ) := hφ.isOpen_range.preimage f.continuous
  have hP : ContinuousOn (fun y => invFun φ (f y)) (f ⁻¹' range φ) :=
    hφ.continuousOn_invFun.comp f.continuous.continuousOn fun y hy => hy
  let G : ℝ × M.carrier → N.carrier := fun p => if f p.2 ∈ range φ then
    φ (invFun φ (f p.2) + (p.1 * β p.2) • (h p.2 - invFun φ (f p.2))) else f p.2
  have hG : ∀ s y, s * β y = 0 → G (s, y) = f y := fun s y hs => by
    by_cases hy : f y ∈ range φ
    · simp only [G, if_pos hy, hs, zero_smul, add_zero]
      exact invFun_eq hy
    · exact if_neg hy
  have hGc : Continuous G := continuous_iff_continuousAt.2 fun ⟨s, y⟩ => by
    by_cases hy : y ∈ tsupport β
    · have h1 : ContinuousAt (fun p : ℝ × M.carrier => invFun φ (f p.2)) (s, y) :=
        ContinuousAt.comp (f := Prod.snd) (x := (s, y))
          (hP.continuousAt (hV.mem_nhds (hh y hy).1)) continuousAt_snd
      have h2 : ContinuousAt (fun p : ℝ × M.carrier => h p.2) (s, y) :=
        ContinuousAt.comp (f := Prod.snd) (x := (s, y)) (hh y hy).2 continuousAt_snd
      refine (hφ.isLocalDiffeomorph.contMDiff.continuous.continuousAt.comp
        (h1.add (ContinuousAt.smul (continuousAt_fst.mul (hβ.continuousAt.comp continuousAt_snd))
          (h2.sub h1)))).congr ?_
      exact eventually_of_mem ((hV.preimage continuous_snd).mem_nhds (hh y hy).1)
        fun p hp => (if_pos hp).symm
    · refine (f.continuous.continuousAt.comp continuousAt_snd).congr ?_
      filter_upwards [continuousAt_snd.eventually (notMem_tsupport_iff_eventuallyEq.1 hy)] with p hp
      exact (hG p.1 p.2 (by rw [hp, Pi.zero_apply, mul_zero])).symm
  let g : C(M.carrier, N.carrier) := ⟨fun y => G (1, y), by fun_prop⟩
  have hgβ : ∀ y, g y ≠ f y → y ∈ tsupport β := fun y hy =>
    subset_tsupport _ fun h0 => hy (hG 1 y (by rw [h0, mul_zero]))
  have hS : IsCompact (tsupport β) := (isClosed_tsupport _).isCompact
  have hgφ : ∀ y, f y ∈ range φ →
      g y = φ (invFun φ (f y) + β y • (h y - invFun φ (f y))) := fun y hy => by
    show G (1, y) = _
    simp only [G, if_pos hy, one_mul]
  refine ⟨g, f '' tsupport β ∪ g '' tsupport β, (hS.image f.continuous).union
    (hS.image g.continuous), ?_, ⟨⟨⟨fun p => G (p.1, p.2), by fun_prop⟩,
      fun y => hG _ y (by simp), fun y => by simp [g]⟩⟩,
    fun y hy => ⟨.inl ⟨y, hgβ y hy, rfl⟩, .inr ⟨y, hgβ y hy, rfl⟩⟩, hgφ⟩
  rintro _ (⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩)
  · exact (hh y hy).1
  · exact ⟨_, (hgφ y (hh y hy).1).symm⟩

/-- **An injective immersion of three-space has positive coordinates about each ball.** -/
theorem exists_coordinates {σ : EuclideanSpace ℝ (Fin 3) → M.carrier}
    (hσ : ContMDiff (𝓡 3) (𝓡∂ 4) ∞ σ) (hi : Injective σ)
    (hd : ∀ x, Injective (mfderiv (𝓡 3) (𝓡∂ 4) σ x)) {R : ℝ} (hR : 0 < R) :
    ∃ (U : Set M.carrier) (h : M.carrier → CellModel 3 1), IsOpen U ∧
      (∀ y ∈ U, IsLocalDiffeomorphAt (𝓡∂ 4) ((𝓡 3).prod (𝓡 1)) ∞ h y ∧
        M.orientation.PreservesAt
          ((Manifold.Orientation.euclidean 3).prod (Manifold.Orientation.euclidean 1)) h y) ∧
      ∀ x, ‖x‖ < R → σ x ∈ U ∧ h (σ x) = (x, 0) := by
  obtain ⟨T, hT, hTi, -, hTσ⟩ := exists_tube (l := 1) rfl hσ hi hd hR isOpen_univ
    fun _ _ => mem_univ _
  let q : CellModel 3 1 → CellModel 3 1 := Prod.map (squash R) id
  have hq : ∀ p, q (invFun T (T p)) = q p := fun p => congrArg q (leftInverse_invFun hTi p)
  have hqd : ∀ y ∈ range T,
      IsLocalDiffeomorphAt (𝓡∂ 4) ((𝓡 3).prod (𝓡 1)) ∞ (fun y => q (invFun T y)) y := by
    rintro _ ⟨p, rfl⟩
    exact Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq (hT p)
      ((isLocalDiffeomorph_squash hR p.1).prodMap
        ((Diffeomorph.refl (𝓡 1) (EuclideanSpace ℝ (Fin 1)) ∞).isLocalDiffeomorph p.2))
      (Eventually.of_forall hq)
  have hqσ : ∀ x, ‖x‖ < R → σ x ∈ range T ∧ q (invFun T (σ x)) = (x, 0) := fun x hx => by
    obtain ⟨a, rfl⟩ := exists_squash_eq hR hx
    rw [← hTσ]
    exact ⟨mem_range_self _, hq _⟩
  rcases Manifold.Orientation.forall_preservesAt_or_forall_neg M.orientation
    ((Manifold.Orientation.euclidean 3).prod (Manifold.Orientation.euclidean 1)) (n := ∞) (by simp)
    (isPreconnected_range hT.contMDiff.continuous) hqd with h | h
  · exact ⟨range T, _, hT.isOpen_range, fun y hy => ⟨hqd y hy, h y hy⟩, hqσ⟩
  · obtain ⟨v, hv⟩ := exists_ne (0 : EuclideanSpace ℝ (Fin 1))
    let r := (Submodule.span ℝ {v})ᗮ.reflection
    have hr : ((Manifold.Orientation.euclidean 3).prod (Manifold.Orientation.euclidean 1)).Preserves
        (-(Manifold.Orientation.euclidean 3).prod (Manifold.Orientation.euclidean 1))
        (Prod.map id r) := by
      rw [← Manifold.Orientation.prod_neg]
      exact Manifold.Orientation.Preserves.prodMap (Manifold.Orientation.Preserves.id _)
        (Manifold.Orientation.euclidean_reverses_reflection v hv) mdifferentiable_id
        (r.toContinuousLinearEquiv.contDiff.contMDiff.mdifferentiable one_ne_zero)
    have hrd : IsLocalDiffeomorph ((𝓡 3).prod (𝓡 1)) ((𝓡 3).prod (𝓡 1)) ∞
        (Prod.map id r : CellModel 3 1 → CellModel 3 1) := fun p =>
      ((Diffeomorph.refl (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞).isLocalDiffeomorph p.1).prodMap
        (r.toContinuousLinearEquiv.toDiffeomorph.isLocalDiffeomorph p.2)
    refine ⟨range T, Prod.map id r ∘ fun y => q (invFun T y), hT.isOpen_range, fun y hy =>
      ⟨(hqd y hy).comp _ _ (hrd _), ?_⟩, fun x hx => ⟨(hqσ x hx).1, ?_⟩⟩
    · have h1 := (Manifold.Orientation.PreservesAt.neg_neg (hr _)).comp (h y hy)
        ((hrd _).mdifferentiableAt (by simp)) ((hqd y hy).mdifferentiableAt (by simp))
      rwa [Manifold.Orientation.neg_neg] at h1
    · rw [comp_apply, (hqσ x hx).2, Prod.map_apply, map_zero]
      rfl

/-- The differential of a mean of two maps at a point where they agree. -/
theorem hasMFDerivAt_combo {p h : M.carrier → CellModel k l} {β : M.carrier → ℝ} {y : M.carrier}
    {A B : EuclideanSpace ℝ (Fin 4) →L[ℝ] CellModel k l}
    (hp : HasMFDerivAt (𝓡∂ 4) ((𝓡 k).prod (𝓡 l)) p y A)
    (hh : HasMFDerivAt (𝓡∂ 4) ((𝓡 k).prod (𝓡 l)) h y B)
    (hβ : MDifferentiableAt (𝓡∂ 4) 𝓘(ℝ) β y) (hy : p y = h y) :
    HasMFDerivAt (𝓡∂ 4) ((𝓡 k).prod (𝓡 l)) (fun y => p y + β y • (h y - p y)) y
      (A + β y • (B - A)) := by
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at hp hh ⊢
  have h1 := hβ.hasMFDerivAt
  refine ⟨hp.1.add (h1.1.smul (hh.1.sub hp.1)),
    (hp.2.add (h1.2.smul (hh.2.sub hp.2))).congr_fderiv ?_⟩
  simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
    Pi.sub_apply, comp_apply, extChartAt_to_inv, id, hy, sub_self]
  exact congrArg (A + ·) (add_eq_left.2 (ContinuousLinearMap.smulRight_zero _))

/-- If two linear maps that agree with the inclusion on the first factor carry one orientation to
another, so does each convex combination of them. -/
theorem carriesOrientation_combo {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {w : _root_.Orientation ℝ E (Fin (finrank ℝ E))}
    {w' : _root_.Orientation ℝ (CellModel k 1) (Fin (finrank ℝ (CellModel k 1)))}
    {A B : E →L[ℝ] CellModel k 1} {D : EuclideanSpace ℝ (Fin k) →L[ℝ] E}
    (hA : Manifold.CarriesOrientation w w' A) (hB : Manifold.CarriesOrientation w w' B)
    (hAD : ∀ u, A (D u) = (u, 0)) (hBD : ∀ u, B (D u) = (u, 0)) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Manifold.CarriesOrientation w w' (A + t • (B - A)) := by
  obtain ⟨B', hB', -⟩ := id hB
  set b : E := B'.symm (0, EuclideanSpace.single 0 1)
  have hb : B b = (0, EuclideanSpace.single 0 1) := (hB' _).symm.trans (B'.apply_symm_apply _)
  refine hA.combo hB (l := ((EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) ∘L
    ContinuousLinearMap.snd ℝ _ _ ∘L B).toLinearMap) (v := A b - B b) (fun u => ?_) ht
  show A u = B u + (B u).2 0 • (A b - B b)
  have hu : u = D (B u).1 + (B u).2 0 • b := by
    refine B'.injective ?_
    rw [hB', hB', map_add, map_smul, hBD, hb]
    ext i
    · simp
    · simp [Subsingleton.elim i 0]
  have h1 : A u = ((B u).1, 0) + (B u).2 0 • A b := by
    conv_lhs => rw [hu, map_add, map_smul, hAD]
  have h2 : B u = ((B u).1, 0) + (B u).2 0 • B b := by
    conv_lhs => rw [hu, map_add, map_smul, hBD]
  rw [h1, smul_sub, ← add_sub_assoc, eq_sub_iff_add_eq, add_right_comm, ← h2]

/-- **Positive coordinates of a disc are mixed.** -/
theorem preservesAt_combo {σ : EuclideanSpace ℝ (Fin k) → M.carrier} {x : EuclideanSpace ℝ (Fin k)}
    (hσ : MDifferentiableAt (𝓡 k) (𝓡∂ 4) σ x) {p h : M.carrier → CellModel k 1} {β : M.carrier → ℝ}
    (hp : M.orientation.PreservesAt
      ((Manifold.Orientation.euclidean k).prod (Manifold.Orientation.euclidean 1)) p (σ x))
    (hh : M.orientation.PreservesAt
      ((Manifold.Orientation.euclidean k).prod (Manifold.Orientation.euclidean 1)) h (σ x))
    (hpd : MDifferentiableAt (𝓡∂ 4) ((𝓡 k).prod (𝓡 1)) p (σ x))
    (hhd : MDifferentiableAt (𝓡∂ 4) ((𝓡 k).prod (𝓡 1)) h (σ x))
    (hβd : MDifferentiableAt (𝓡∂ 4) 𝓘(ℝ) β (σ x)) (hβ : β (σ x) ∈ Icc (0 : ℝ) 1)
    (hpσ : p ∘ σ =ᶠ[𝓝 x] fun a => (a, 0)) (hhσ : h ∘ σ =ᶠ[𝓝 x] fun a => (a, 0)) :
    M.orientation.PreservesAt
      ((Manifold.Orientation.euclidean k).prod (Manifold.Orientation.euclidean 1))
      (fun y => p y + β y • (h y - p y)) (σ x) := by
  have hx : p (σ x) = h (σ x) := hpσ.self_of_nhds.trans hhσ.self_of_nhds.symm
  have hD : ∀ {q : M.carrier → CellModel k 1} (_ : MDifferentiableAt (𝓡∂ 4) ((𝓡 k).prod (𝓡 1)) q
      (σ x)) (_ : q ∘ σ =ᶠ[𝓝 x] fun a => (a, 0)) (u : EuclideanSpace ℝ (Fin k)),
      mfderiv (𝓡∂ 4) ((𝓡 k).prod (𝓡 1)) q (σ x) (mfderiv (𝓡 k) (𝓡∂ 4) σ x u) =
        ((u, 0) : CellModel k 1) := fun hq hqσ u => by
    have h1 := DFunLike.congr_fun (mfderiv_comp x hq hσ) u
    rw [hqσ.mfderiv_eq, mfderiv_prod_left] at h1
    exact h1.symm
  let W : CellModel k 1 → _root_.Orientation ℝ (CellModel k 1) (Fin (finrank ℝ (CellModel k 1))) :=
    ((Manifold.Orientation.euclidean k).prod (Manifold.Orientation.euclidean 1)).toFun
  have h1 : Manifold.CarriesOrientation (E := EuclideanSpace ℝ (Fin 4)) (E' := CellModel k 1)
      (M.orientation.toFun (σ x)) (W (p (σ x)))
      (mfderiv (𝓡∂ 4) ((𝓡 k).prod (𝓡 1)) h (σ x)) := by
    rw [hx]
    exact hh
  have h2 : p (σ x) + β (σ x) • (h (σ x) - p (σ x)) = p (σ x) := by
    rw [hx, sub_self, smul_zero, add_zero]
  show Manifold.CarriesOrientation (E := EuclideanSpace ℝ (Fin 4)) (E' := CellModel k 1)
    (M.orientation.toFun (σ x)) (W (p (σ x) + β (σ x) • (h (σ x) - p (σ x)))) _
  rw [h2, (hasMFDerivAt_combo hpd.hasMFDerivAt hhd.hasMFDerivAt hβd hx).mfderiv]
  exact carriesOrientation_combo (E := EuclideanSpace ℝ (Fin 4)) (w' := W (p (σ x))) hp h1
    (hD hpd hpσ) (hD hhd hhσ) hβ

/-- **A disc is made a section over a cell.** -/
theorem exists_isCellSection {f : C(M.carrier, N.carrier)} {φ : CellModel 3 1 → N.carrier}
    (hφ : IsCellTube N φ) {σ : EuclideanSpace ℝ (Fin 3) → M.carrier}
    (hσ : ContMDiff (𝓡 3) (𝓡∂ 4) ∞ σ) (hi : Injective σ)
    (hd : ∀ x, Injective (mfderiv (𝓡 3) (𝓡∂ 4) σ x)) (hr : ∀ x, f (σ x) ∈ range φ) {R : ℝ}
    (hR : ∀ x, R ≤ ‖x‖ → f (σ x) = φ (x, 0) ∧
      IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ f (σ x) ∧
      M.orientation.PreservesAt N.orientation f (σ x)) :
    ∃ (g : C(M.carrier, N.carrier)) (K : Set N.carrier), IsCompact K ∧ K ⊆ range φ ∧
      f.Homotopic g ∧ (∀ y, g y ≠ f y → f y ∈ K ∧ g y ∈ K) ∧ IsCellSection g φ σ := by
  wlog hR0 : 0 ≤ R generalizing R
  · exact this (R := 0) (fun x hx => hR x ((not_le.1 hR0).le.trans hx)) le_rfl
  set P : M.carrier → CellModel 3 1 := fun y => invFun φ (f y) with hP
  have hPσ : ∀ x, R ≤ ‖x‖ → P (σ x) = (x, 0) := fun x hx => by
    simp only [hP, (hR x hx).1, leftInverse_invFun hφ.injective _]
  have hV : IsOpen (f ⁻¹' range φ) := hφ.isOpen_range.preimage f.continuous
  have hPc : ContinuousOn P (f ⁻¹' range φ) :=
    hφ.continuousOn_invFun.comp f.continuous.continuousOn fun y hy => hy
  obtain ⟨U, h, hU, hh, hhσ⟩ := exists_coordinates hσ hi hd (show 0 < R + 2 by linarith)
  -- a cut-off function
  set O : Set M.carrier := f ⁻¹' range φ ∩
    (fun y => ((P y).1, y)) ⁻¹' {p | ‖p.1‖ < R + 2 ∨ σ p.1 ≠ p.2} ∩ U
  have hOo : IsOpen O := by
    refine ((hPc.fst.prodMk continuousOn_id).isOpen_inter_preimage hV ?_).inter hU
    exact (isOpen_lt continuous_fst.norm continuous_const).union
      (isOpen_ne_fun (hσ.continuous.comp continuous_fst) continuous_snd)
  have hOσ : ∀ x, σ x ∈ O → ‖x‖ < R + 2 := fun x hx => by
    by_contra! hc
    have h1 := hx.1.2
    rw [mem_preimage, hPσ x (by linarith)] at h1
    exact h1.elim hc.not_gt fun h => h rfl
  have hKO : Disjoint Oᶜ (σ '' closedBall 0 (R + 1)) := by
    rw [disjoint_compl_left_iff_subset]
    rintro _ ⟨x, hx, rfl⟩
    have hx' : ‖x‖ < R + 2 := (mem_closedBall_zero_iff.1 hx).trans_lt (by linarith)
    refine ⟨⟨hr x, or_iff_not_imp_right.2 fun h1 => ?_⟩, (hhσ x hx').1⟩
    rwa [hi (not_ne_iff.1 h1)]
  obtain ⟨β, hβ0, hβ1, hβ⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (n := (⊤ : ℕ∞)) (𝓡∂ 4)
    hOo.isClosed_compl (((isCompact_closedBall _ _).image hσ.continuous).isClosed) hKO
  have hβd : ContMDiff (𝓡∂ 4) 𝓘(ℝ, ℝ) ∞ β := ContMDiffMap.contMDiff β
  have hβO : ∀ y ∉ O, y ∉ tsupport β := fun y hy =>
    notMem_tsupport_iff_eventuallyEq.2 (hβ0.filter_mono (nhds_le_nhdsSet hy))
  obtain ⟨g, K, hK, hKφ, hfg, hgK, hg⟩ := exists_homotopic_combo f hφ hβd.continuous (h := h)
    fun y hy => by
      have hyO : y ∈ O := by_contra fun hc => hβO y hc hy
      exact ⟨hyO.1.1, (hh y hyO.2).1.contMDiffAt.continuousAt⟩
  -- the new map in the coordinates
  set Q : M.carrier → CellModel 3 1 := fun y => P y + β y • (h y - P y) with hQ
  have key : ∀ x, Q (σ x) = (x, 0) ∧
      IsLocalDiffeomorphAt (𝓡∂ 4) ((𝓡 3).prod (𝓡 1)) ∞ Q (σ x) ∧ M.orientation.PreservesAt
        ((Manifold.Orientation.euclidean 3).prod (Manifold.Orientation.euclidean 1)) Q (σ x) := by
    intro x
    by_cases hx : ‖x‖ ≤ R + 1
    · obtain ⟨hxU, hxh⟩ := hhσ x (by linarith)
      have h1 : h =ᶠ[𝓝 (σ x)] Q := by
        filter_upwards [hβ1.filter_mono (nhds_le_nhdsSet
          (mem_image_of_mem σ (mem_closedBall_zero_iff.2 hx)))] with y hy
        simp [hQ, hy]
      exact ⟨h1.self_of_nhds.symm.trans hxh,
        Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq (hh _ hxU).1 h1,
        (hh _ hxU).2.congr_of_eventuallyEq h1⟩
    obtain ⟨hfσ, hfd, hfp⟩ := hR x (by linarith)
    have hPx : P (σ x) = (x, 0) := hPσ x (by linarith)
    have hPd : IsLocalDiffeomorphAt (𝓡∂ 4) ((𝓡 3).prod (𝓡 1)) ∞ P (σ x) :=
      hfd.comp _ _ (hfσ ▸ hφ.isLocalDiffeomorphAt_invFun (x, 0))
    have hPp : M.orientation.PreservesAt
        ((Manifold.Orientation.euclidean 3).prod (Manifold.Orientation.euclidean 1)) P (σ x) :=
      Manifold.Orientation.PreservesAt.comp (hfσ ▸ hφ.preservesAt_invFun (x, 0)) hfp
        ((hfσ ▸ hφ.isLocalDiffeomorphAt_invFun (x, 0)).mdifferentiableAt (by simp))
        (hfd.mdifferentiableAt (by simp))
    by_cases hxO : σ x ∈ O
    · have hxR := hOσ x hxO
      have hhd := (hh _ (hhσ x hxR).1).1
      have hQp : M.orientation.PreservesAt
          ((Manifold.Orientation.euclidean 3).prod (Manifold.Orientation.euclidean 1)) Q (σ x) := by
        refine preservesAt_combo (hσ.mdifferentiableAt (by simp)) hPp (hh _ (hhσ x hxR).1).2
          (hPd.mdifferentiableAt (by simp)) (hhd.mdifferentiableAt (by simp))
          (hβd.mdifferentiableAt (by simp)) (hβ _) ?_ ?_
        · filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds (not_le.1 hx))] with
            a ha using hPσ a (by linarith)
        · filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hxR)] with
            a ha using (hhσ a ha).2
      refine ⟨?_, Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) (isInteriorPoint _)
        ?_ ?_, hQp⟩
      · simp only [hQ, hPx, (hhσ x hxR).2, sub_self, smul_zero, add_zero]
      · obtain ⟨F, hxF, hF⟩ := hPd
        filter_upwards [F.open_source.mem_nhds hxF, hU.mem_nhds (hhσ x hxR).1] with y hyF hyU
        have h1 := IsLocalDiffeomorphAt.contMDiffAt ⟨F, hyF, hF⟩
        have h2 := (hh y hyU).1.contMDiffAt
        exact ((contMDiffAt_fst.comp y h1).add (hβd.contMDiffAt.smul
          ((contMDiffAt_fst.comp y h2).sub (contMDiffAt_fst.comp y h1)))).prodMk
          ((contMDiffAt_snd.comp y h1).add (hβd.contMDiffAt.smul
          ((contMDiffAt_snd.comp y h2).sub (contMDiffAt_snd.comp y h1))))
      · obtain ⟨A, hA, -⟩ := hQp
        exact (funext hA : ⇑A = _) ▸ A.bijective
    · have h1 : P =ᶠ[𝓝 (σ x)] Q := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.1 (hβO _ hxO)] with y hy
        simp [hQ, hy]
      exact ⟨h1.self_of_nhds.symm.trans hPx,
        Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq hPd h1, hPp.congr_of_eventuallyEq h1⟩
  have hgQ : ∀ x, φ ∘ Q =ᶠ[𝓝 (σ x)] g := fun x =>
    eventually_of_mem (hV.mem_nhds (hr x)) fun y hy => (hg y hy).symm
  refine ⟨g, K, hK, hKφ, hfg, hgK, hσ.continuous, fun x => ?_, fun x => ?_, fun x => ?_⟩
  · rw [← (hgQ x).self_of_nhds, comp_apply, (key x).1]
  · exact Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
      ((key x).2.1.comp _ _ (hφ.isLocalDiffeomorph _)) (hgQ x)
  · exact ((hφ.preserves _).comp (key x).2.2 ((hφ.isLocalDiffeomorph _).mdifferentiableAt (by simp))
      ((key x).2.1.mdifferentiableAt (by simp))).congr_of_eventuallyEq (hgQ x)

end HandleCalculus.Gompf
