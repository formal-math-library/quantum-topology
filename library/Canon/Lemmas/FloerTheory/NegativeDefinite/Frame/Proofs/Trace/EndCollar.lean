/-
The collar of an end along the orbits of a field.
-/
import Canon.Lemmas.FloerTheory.NegativeDefinite.Frame.Proofs.Trace.EndChart
import Canon.Lemmas.HandleCalculus.Proofs.Crossing.Collar
import Canon.Lemmas.HandleCalculus.Proofs.Crossing.OrbitMap
import Canon.Lemmas.Manifold.LevelBicollar.HalfCollar

/-!
# The collar of the orbits from an end

A field which is the unit field of the coordinates at an end carries them along its flow.  The
orbits from the end form a product with the line, and, timed by `t ↦ exp t`, a collar of the end
which has every one of these orbits as a line.

## Main results

* `FloerTheory.NegativeDefinite.exists_endCollar`: the orbits and the collar.
-/

open Set Filter Function Topology Manifold Canon
open HandleCalculus (endCoord orbitMap)
open scoped Manifold ContDiff

noncomputable section

namespace FloerTheory.NegativeDefinite

variable {m : ℕ} {A : Type} [TopologicalSpace A] [ChartedSpace (EuclideanHalfSpace (m + 1)) A]
  [IsManifold (𝓡∂ (m + 1)) ∞ A] {L : Type} [TopologicalSpace L]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) L] [IsManifold (𝓡 m) ∞ L]
  {U : Type} [TopologicalSpace U] [T2Space U]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m + 1))) U] [IsManifold (𝓡 (m + 1)) ∞ U] {ι : U → A}

/-- **The collar of the orbits from an end.**  A flow whose field is the unit field of the
coordinates at the end on the points below a value has an orbit map of the end onto the orbits
that get below this value, which extends to a collar. -/
theorem exists_endCollar {c : EuclideanHalfSpace 1 × L → A}
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ c)
    (hbd : ∀ y, (𝓡∂ (m + 1)).IsBoundaryPoint (c (halfLineMk 0, y)))
    (hi : Injective c) (hι : IsLocalDiffeomorph (𝓡 (m + 1)) (𝓡∂ (m + 1)) ∞ ι)
    (he : IsOpenEmbedding ι) (hr : range ι = (𝓡∂ (m + 1)).interior A)
    {oL : Manifold.Orientation (𝓡 m) L} {oA : Manifold.Orientation (𝓡∂ (m + 1)) A}
    {oU : Manifold.Orientation (𝓡 (m + 1)) U}
    (hoc : (BordismB.halfLine.prod oL).Preserves oA c) (hoU : oU.Preserves oA ι)
    {θ : ℝ} {ρ : U → ℝ × L} {P : ℝ × L → U}
    (hPρ : ∀ u, (ρ u).1 < θ →
      IsLocalDiffeomorphAt (𝓡 (m + 1)) (𝓘(ℝ).prod (𝓡 m)) ∞ ρ u ∧ P (ρ u) = u)
    (hρP : ∀ p : ℝ × L, p.1 < θ →
      ρ (P p) = p ∧ IsLocalDiffeomorphAt (𝓘(ℝ).prod (𝓡 m)) (𝓡 (m + 1)) ∞ P p)
    (hQ : ∀ y, ∃ Q : EuclideanHalfSpace 1 × L → A,
      IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ Q (halfLineMk 0, y) ∧
      ∀ᶠ q in 𝓝 (halfLineMk 0, y),
        (halfLineCoord q.1 = 0 → Q q = c (halfLineMk 0, q.2)) ∧
        (0 < halfLineCoord q.1 → Q q = ι (P (Real.log (halfLineCoord q.1), q.2))))
    {X : U → EuclideanSpace ℝ (Fin (m + 1))} {φ : ℝ → U → U}
    (hXs : ContMDiff (𝓡 (m + 1)) (𝓡 (m + 1)).tangent ∞
      fun u => (⟨u, X u⟩ : TangentBundle (𝓡 (m + 1)) U))
    (hφ : IsFlowOf φ X)
    (hX : ∀ u, (ρ u).1 < θ → mfderiv (𝓡 (m + 1)) (𝓘(ℝ).prod (𝓡 m)) ρ u (X u) =
      ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin m)))) :
    ∃ (j : L → U) (C : EuclideanHalfSpace 1 × L → A),
      IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 m)) (𝓡 (m + 1)) ∞ (orbitMap φ j) ∧
      Injective (orbitMap φ j) ∧
      (Manifold.lineOrientation.prod oL).Preserves oU (orbitMap φ j) ∧
      (∀ t y, t < θ → ρ (orbitMap φ j (t, y)) = (t, y)) ∧
      (∀ u, u ∈ range (orbitMap φ j) ↔ ∃ t, (ρ (φ t u)).1 < θ) ∧
      IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ C ∧ Injective C ∧
      (∀ y, C (halfLineMk 0, y) = c (halfLineMk 0, y)) ∧
      ∀ q : EuclideanHalfSpace 1 × L, 0 < halfLineCoord q.1 →
        C q = ι (orbitMap φ j (Real.log (halfLineCoord q.1), q.2)) := by
  set b := θ - 1
  have hb : b < θ := sub_one_lt θ
  -- the lines of the coordinates are orbits
  have hline : ∀ (y : L) {s : ℝ}, b + s < θ → φ s (P (b, y)) = P (b + s, y) := fun y s hs => by
    set a := min s 0 - 1
    have hint : IsMIntegralCurveOn (I := 𝓡 (m + 1)) (fun t => P (b + t, y))
        (fun x => X x) (Ioo a (θ - b)) := fun t ht => by
      obtain ⟨e, hd⟩ := hρP (b + t, y) (show b + t < θ by linarith [ht.2])
      have h1 : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓘(ℝ).prod (𝓡 m)) (fun t : ℝ => (b + t, y)) t
          ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin m))) := by
        have h' : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => b + t) t
            (ContinuousLinearMap.id ℝ ℝ) :=
          ((hasFDerivAt_id (𝕜 := ℝ) t).const_add b).hasMFDerivAt
        exact h'.prodMk (hasMFDerivAt_const (I := 𝓘(ℝ, ℝ)) (I' := 𝓡 m) y t)
      set u := P (b + t, y)
      have hu : (ρ u).1 < θ := by rw [e]; linarith [ht.2]
      set D : ℝ × EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) :=
        mfderiv (𝓘(ℝ).prod (𝓡 m)) (𝓡 (m + 1)) P (b + t, y)
      have hkey : D ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin m))) = X u := by
        have hd' := (hPρ u hu).1
        have hinj : Injective (mfderiv (𝓡 (m + 1)) (𝓘(ℝ).prod (𝓡 m)) ρ u) := by
          rw [← IsLocalDiffeomorphAt.mfderivToContinuousLinearEquiv_coe hd' (by simp)]
          exact (hd'.mfderivToContinuousLinearEquiv (by simp)).injective
        refine hinj ?_
        show mfderiv (𝓡 (m + 1)) (𝓘(ℝ).prod (𝓡 m)) ρ u (D (1, 0)) =
          mfderiv (𝓡 (m + 1)) (𝓘(ℝ).prod (𝓡 m)) ρ u (X u)
        have hev : ρ ∘ P =ᶠ[𝓝 (b + t, y)] id :=
          eventually_of_mem ((isOpen_lt continuous_fst continuous_const).mem_nhds
            (show b + t < θ by linarith [ht.2])) fun p hp => (hρP p hp).1
        have hcomp := mfderiv_comp (b + t, y) (hd'.mdifferentiableAt (by simp))
          (hd.mdifferentiableAt (by simp))
        rw [hev.mfderiv_eq, mfderiv_id] at hcomp
        rw [hX u hu]
        exact (DFunLike.congr_fun hcomp ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin m)))).symm
      have h2 := ((hd.mdifferentiableAt (by simp)).hasMFDerivAt.comp t h1).hasMFDerivWithinAt
        (s := Ioo a (θ - b))
      refine h2.congr_mfderiv (ContinuousLinearMap.ext_ring ?_)
      show D (((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin m))) 1) =
        (1 : ℝ) • X u
      rw [one_smul]
      exact hkey
    have ha : a < 0 := by linarith [min_le_right s 0]
    have has : a < s := by linarith [min_le_left s 0]
    exact isMIntegralCurveOn_Ioo_eqOn_of_contMDiff_boundaryless (I := 𝓡 (m + 1))
      (t₀ := 0) ⟨ha, sub_pos.2 hb⟩ (hXs.of_le (by simp))
      ((hφ.isIntegralCurve (P (b, y))).isMIntegralCurveOn _) hint
      (by simp [hφ.map_zero]) ⟨has, by linarith⟩
  set j : L → U := fun y => φ (-b) (P (b, y))
  have hj : ∀ (t : ℝ) y, orbitMap φ j (t, y) = φ (t - b) (P (b, y)) := fun t y => by
    simp only [orbitMap, j, ← hφ.map_add, sub_eq_add_neg]
  have hjlow : ∀ (t : ℝ) y, t < θ → orbitMap φ j (t, y) = P (t, y) := fun t y ht => by
    rw [hj, hline y (by linarith), add_sub_cancel]
  have hshift : ∀ (s t : ℝ) y, φ s (orbitMap φ j (t, y)) = orbitMap φ j (s + t, y) :=
    fun s t y => (hφ.map_add s t (j y)).symm
  have hEd : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 m)) (𝓡 (m + 1)) ∞ (orbitMap φ j) :=
    fun ⟨t, y⟩ => by
      set s := t - b
      let τ : (ℝ × L) ≃ₘ⟮𝓘(ℝ, ℝ).prod (𝓡 m), 𝓘(ℝ, ℝ).prod (𝓡 m)⟯ (ℝ × L) :=
        { toFun := fun p => (p.1 - s, p.2)
          invFun := fun p => (p.1 + s, p.2)
          left_inv := fun p => by simp
          right_inv := fun p => by simp
          contMDiff_toFun := (contMDiff_fst.sub contMDiff_const).prodMk contMDiff_snd
          contMDiff_invFun := (contMDiff_fst.add contMDiff_const).prodMk contMDiff_snd }
      have hts : (τ (t, y)).1 < θ := by
        show t - s < θ
        rw [sub_sub_cancel]
        exact hb
      refine isLocalDiffeomorphAt_congr_of_eventuallyEq (((τ.isLocalDiffeomorph (t, y)).comp _ _
        (hρP _ hts).2).comp _ _ (hφ.isLocalDiffeomorph_time s _)) ?_
      filter_upwards [((isOpen_lt continuous_fst continuous_const).preimage
        τ.continuous).mem_nhds hts] with p hp
      obtain ⟨t', y'⟩ := p
      show φ s (P (t' - s, y')) = orbitMap φ j (t', y')
      rw [← hjlow (t' - s) y' hp, hshift, add_sub_cancel]
  have hEi : Injective (orbitMap φ j) := by
    rintro ⟨t₁, y₁⟩ ⟨t₂, y₂⟩ e
    set s := b - max t₁ t₂
    have e' := congrArg (φ s) e
    rw [hshift, hshift, hjlow _ _ (by linarith [le_max_left t₁ t₂]),
      hjlow _ _ (by linarith [le_max_right t₁ t₂])] at e'
    have e'' := congrArg ρ e'
    rw [(hρP _ (show s + t₁ < θ by linarith [le_max_left t₁ t₂])).1,
      (hρP _ (show s + t₂ < θ by linarith [le_max_right t₁ t₂])).1] at e''
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 e''
    exact Prod.ext (add_left_cancel h1) h2
  have hrange : ∀ u, u ∈ range (orbitMap φ j) ↔ ∃ t, (ρ (φ t u)).1 < θ := fun u => by
    constructor
    · rintro ⟨⟨t, y⟩, rfl⟩
      refine ⟨b - t, ?_⟩
      rw [hshift, sub_add_cancel, hjlow _ _ hb, (hρP (b, y) hb).1]
      exact hb
    · rintro ⟨t, ht⟩
      refine ⟨(-t + (ρ (φ t u)).1, (ρ (φ t u)).2), ?_⟩
      rw [← hshift, hjlow _ _ ht, Prod.mk.eta, (hPρ _ ht).2, hφ.neg_apply]
  -- the collar
  let C : EuclideanHalfSpace 1 × L → A := fun q => if halfLineCoord q.1 = 0 then
    c (halfLineMk 0, q.2) else ι (orbitMap φ j (Real.log (halfLineCoord q.1), q.2))
  have hC0 : ∀ y, C (halfLineMk 0, y) = c (halfLineMk 0, y) := fun y => by
    simp [C, halfLineCoord_mk_of_nonneg le_rfl]
  have hCpos : ∀ q : EuclideanHalfSpace 1 × L, 0 < halfLineCoord q.1 →
      C q = ι (orbitMap φ j (Real.log (halfLineCoord q.1), q.2)) := fun q hq => if_neg hq.ne'
  have hCeq : ∀ q : EuclideanHalfSpace 1 × L, halfLineCoord q.1 = 0 → q = (halfLineMk 0, q.2) :=
    fun q hq => Prod.ext (by rw [← hq, halfLineMk_coord]) rfl
  have hcoord : Continuous fun q : EuclideanHalfSpace 1 × L => halfLineCoord q.1 :=
    continuous_halfLineCoord.comp continuous_fst
  have hCd : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ C := fun q => by
    rcases (halfLineCoord_nonneg q.1).eq_or_lt with h | h
    · rw [hCeq q h.symm]
      obtain ⟨Q, hQd, hQe⟩ := hQ q.2
      refine isLocalDiffeomorphAt_congr_of_eventuallyEq hQd ?_
      filter_upwards [hQe, (isOpen_lt hcoord continuous_const).mem_nhds
        (show halfLineCoord (halfLineMk 0) < Real.exp θ by
          simpa [halfLineCoord_mk_of_nonneg le_rfl] using Real.exp_pos θ)] with z hz hzθ
      rcases (halfLineCoord_nonneg z.1).eq_or_lt with h' | h'
      · rw [hz.1 h'.symm, hCeq z h'.symm, hC0]
      · rw [hz.2 h', hCpos z h', hjlow _ _ ((Real.log_lt_iff_lt_exp h').2 hzθ)]
    · have h2 : IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡 m)) (𝓘(ℝ).prod (𝓡 m)) ∞
          (fun q : EuclideanHalfSpace 1 × L => (id (Real.log (halfLineCoord q.1)), q.2)) q :=
        isRealCoord_halfLine.isLocalDiffeomorphAt_prod (I := 𝓡 m) (N := L)
          isRealCoord_real (U := Ioi 0) (V := univ) isOpen_Ioi isOpen_univ
          (φ := Real.log) (ψ := Real.exp)
          (Real.contDiffOn_log.mono fun t ht => (ne_of_gt (mem_Ioi.1 ht) :))
          Real.contDiff_exp.contDiffOn (fun t _ _ => ⟨mem_univ _, mem_univ _⟩)
          (fun t _ _ => ⟨Real.exp_pos t, (Real.exp_pos t).le⟩)
          (fun t ht _ => Real.exp_log ht) (fun t _ _ => Real.log_exp t) h
      refine isLocalDiffeomorphAt_congr_of_eventuallyEq ((h2.comp _ _ (hEd _)).comp _ _ (hι _)) ?_
      filter_upwards [(isOpen_lt continuous_const hcoord).mem_nhds h] with z hz
      exact (hCpos z hz).symm
  have hCi : Injective C := fun q q' e => by
    have hnot : ∀ z z' : EuclideanHalfSpace 1 × L, halfLineCoord z.1 = 0 →
        0 < halfLineCoord z'.1 → C z ≠ C z' := fun z z' hz hz' e => by
      rw [hCeq z hz, hC0, hCpos z' hz'] at e
      refine ((𝓡∂ (m + 1)).isInteriorPoint_iff_not_isBoundaryPoint _).1 ?_ (hbd z.2)
      rw [e]
      exact hr.subset (mem_range_self _)
    rcases (halfLineCoord_nonneg q.1).eq_or_lt with h | h <;>
      rcases (halfLineCoord_nonneg q'.1).eq_or_lt with h' | h'
    · rw [hCeq q h.symm, hCeq q' h'.symm, hC0, hC0] at e
      rw [hCeq q h.symm, hCeq q' h'.symm]
      exact hi e
    · exact absurd e (hnot q q' h.symm h')
    · exact absurd e.symm (hnot q' q h'.symm h)
    · rw [hCpos q h, hCpos q' h'] at e
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (hEi (he.injective e))
      refine Prod.ext ?_ h2
      rw [← halfLineMk_coord q.1, ← halfLineMk_coord q'.1,
        Real.log_injOn_pos (mem_Ioi.2 h) (mem_Ioi.2 h') h1]
  -- the orientation
  have hCo : (BordismB.halfLine.prod oL).Preserves oA C := fun q =>
    HandleCalculus.preservesAt_of_bottom hCd hc hC0 hbd hoc q
  refine ⟨j, C, hEd, hEi, fun ⟨t, y⟩ => ?_,
    fun t y ht => by rw [hjlow t y ht, (hρP (t, y) ht).1], hrange, hCd, hCi, hC0, hCpos⟩
  have hexp : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 1) (fun t : ℝ => halfLineMk (Real.exp t)) t :=
    (hasMFDerivAt_halfLineMk (Real.exp_pos t)).mdifferentiableAt.comp t
      (Real.hasDerivAt_exp t).differentiableAt.mdifferentiableAt
  refine Manifold.Orientation.PreservesAt.of_comp_left (g := ι) (hoU _) ?_
    ((hι _).mdifferentiableAt (by simp)) ((hEd _).mdifferentiableAt (by simp))
  refine Manifold.Orientation.PreservesAt.congr_of_eventuallyEq (f := C ∘ Prod.map
    (fun t : ℝ => halfLineMk (Real.exp t)) id) ?_ (Eventually.of_forall fun p => ?_)
  · refine Manifold.Orientation.PreservesAt.comp (g := C) (hCo _)
      (Manifold.Orientation.PreservesAt.prodMap ?_ (Manifold.Orientation.preservesAt_id _ _)
        hexp mdifferentiableAt_id)
      ((hCd _).mdifferentiableAt (by simp)) (hexp.prodMap mdifferentiableAt_id)
    refine Manifold.Orientation.PreservesAt.of_comp_left (g := halfLineCoord)
      (preservesAt_halfLineCoord _) ?_ (hasMFDerivAt_halfLineCoord _).mdifferentiableAt hexp
    refine Manifold.Orientation.PreservesAt.congr_of_eventuallyEq (f := Real.exp)
      (Manifold.Orientation.preservesAt_ofModel_of_hasDerivAt_pos (Real.hasDerivAt_exp t)
        (Real.exp_pos t) _) (Eventually.of_forall fun s => ?_)
    exact (halfLineCoord_mk_of_nonneg (Real.exp_pos s).le).symm
  · have hp : halfLineCoord (halfLineMk (Real.exp p.1)) = Real.exp p.1 :=
      halfLineCoord_mk_of_nonneg (Real.exp_pos _).le
    simp only [comp_apply, Prod.map, id]
    rw [hCpos _ (by rw [hp]; exact Real.exp_pos _), hp, Real.log_exp]

end FloerTheory.NegativeDefinite

end
