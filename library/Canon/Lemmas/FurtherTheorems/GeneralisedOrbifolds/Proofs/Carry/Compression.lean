/-
Compact sets are pushed towards the dual graph of a triangulation.
-/
import Canon.Lemmas.Manifold.Orientation.DiffeomorphFamily
import Canon.Lemmas.Manifold.SmoothFlow
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Carry.RaisingField

/-!
# Compact sets are pushed towards the dual graph

On a three-manifold with a `C¹` triangulation let `q` be the greatest barycentric coordinate and
`m` a continuous function that is one of the coordinates at every point.  The quotient `m / q` rises
along a field that raises `m`, so the flow of such a field pushes a compact set on which `m` is
positive into any neighbourhood of the set of points with `m = q`.

## Main results

* `FurtherTheorems.GeneralisedOrbifolds.eventually_rise`: the quotient rises.
* `FurtherTheorems.GeneralisedOrbifolds.exists_compression`: the push.
-/

open Set Filter Function AbstractSimplicialComplex DefectTQFT FieldTheoryResults.Orbifold.Dual
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherTheorems.GeneralisedOrbifolds

/-- A function that does not fall, and rises at the rate `c`, while it is between `a` and `b`. -/
theorem le_of_eventually_rise {φ : ℝ → ℝ} (hφ : Continuous φ) {a b c : ℝ} (hab : a ≤ b)
    (hc : 0 ≤ c) (h0 : a ≤ φ 0)
    (H : ∀ t, 0 ≤ t → a ≤ φ t → φ t ≤ b → ∀ᶠ s in 𝓝[>] t, φ t + c * (s - t) ≤ φ s) {t : ℝ}
    (ht : 0 ≤ t) : min b (φ 0 + c * t) ≤ φ t := by
  let S : Set ℝ := {t | min b (φ 0 + c * t) ≤ φ t}
  have hS : IsClosed S := isClosed_le (by fun_prop) hφ
  refine (hS.inter isClosed_Icc).Icc_subset_of_forall_exists_gt (a := 0) (b := t) (s := S)
    ?_ ?_ ⟨ht, le_rfl⟩
  · show min b (φ 0 + c * 0) ≤ φ 0
    rw [mul_zero, add_zero]
    exact min_le_right _ _
  · rintro x ⟨hx, hx0, -⟩ y hxy
    have hax : a ≤ φ x := (le_min hab (h0.trans (le_add_of_nonneg_right
      (mul_nonneg hc hx0)))).trans hx
    have hev : ∀ᶠ s in 𝓝[>] x, s ∈ S := by
      rcases lt_or_ge b (φ x) with hb | hb
      · refine eventually_nhdsWithin_of_eventually_nhds ?_
        exact ((hφ.tendsto x).eventually_const_lt hb).mono fun s hs => (min_le_left _ _).trans hs.le
      · filter_upwards [H x hx0 hax hb, self_mem_nhdsWithin] with s hs hxs
        refine le_trans ?_ hs
        have h1 : 0 ≤ c * (s - x) := mul_nonneg hc (sub_nonneg.2 (le_of_lt hxs))
        rcases min_le_iff.1 (show min b (φ 0 + c * x) ≤ φ x from hx) with h | h
        · exact (min_le_left _ _).trans (by linarith)
        · exact (min_le_right _ _).trans (by linarith)
    obtain ⟨s, hs, hs'⟩ := (hev.and (Ioc_mem_nhdsGT hxy)).exists
    exact ⟨s, hs, hs'⟩

/-- A derivative above `c` on the right within a set. -/
theorem eventually_add_mul_le {ψ : ℝ → ℝ} {d c t : ℝ} {S : Set ℝ} (h : HasDerivWithinAt ψ d S t)
    (hc : c < d) : ∀ᶠ s in 𝓝[>] t, s ∈ S → ψ t + c * (s - t) ≤ ψ s := by
  have h1 := (hasDerivWithinAt_iff_tendsto_slope' (s := S ∩ Ioi t) (fun h => lt_irrefl t h.2)).1
    (h.mono inter_subset_left)
  have h2 := h1.eventually_const_lt hc
  rw [inter_comm, nhdsWithin_inter', eventually_inf_principal] at h2
  filter_upwards [h2, self_mem_nhdsWithin] with s hs hts hsS
  have h3 := hs hsS
  rw [slope_def_field, lt_div_iff₀ (sub_pos.2 hts)] at h3
  linarith

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanHalfSpace (2 + 1)) M]
  [IsManifold (𝓡∂ (2 + 1)) ∞ M] {T : TriangulationB M} {m q : M → ℝ}

omit [T2Space M] [CompactSpace M] [IsManifold (𝓡∂ (2 + 1)) ∞ M] in
/-- The derivative of a function along a curve. -/
theorem hasDerivAt_along {h : M → ℝ} {γ : ℝ → M} {t : ℝ} {W : TangentSpace (𝓡∂ (2 + 1)) (γ t)}
    (hh : MDifferentiableAt (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ) h (γ t))
    (hγ : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) γ t ((1 : ℝ →L[ℝ] ℝ).smulRight W)) :
    HasDerivAt (h ∘ γ) (along h ⟨γ t, W⟩) t := by
  let A : EuclideanSpace ℝ (Fin (2 + 1)) →L[ℝ] ℝ := mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ) h (γ t)
  have h1 : HasFDerivAt (h ∘ γ) (A.comp ((1 : ℝ →L[ℝ] ℝ).smulRight W)) t :=
    hasMFDerivAt_iff_hasFDerivAt.1 (hh.hasMFDerivAt.comp t hγ)
  refine h1.hasDerivAt.congr_deriv ?_
  show A ((1 : ℝ) • W) = A W
  rw [one_smul]

/-- Along a curve whose velocity is `χ` times a vector that raises `m`, the quotient `m / q` rises
at the rate `χ / 2` at least. -/
theorem eventually_rise (hT : T.IsOfClass (𝓡∂ (2 + 1)) 1) (hm : Continuous m) (hq : Continuous q)
    (hmv : ∀ x, ∃ v, coordinates T x v = m x) (hqv : ∀ x, ∃ v, coordinates T x v = q x)
    {γ : ℝ → M} {t χ : ℝ} {V : TangentSpace (𝓡∂ (2 + 1)) (γ t)} (hχ : 0 < χ)
    (hγ : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) γ t ((1 : ℝ →L[ℝ] ℝ).smulRight (χ • V)))
    (hV : Raises T m q ⟨γ t, V⟩) (h0 : 0 < m (γ t)) (hlt : m (γ t) < q (γ t)) :
    ∀ᶠ s in 𝓝[>] t, m (γ t) / q (γ t) + χ / 2 * (s - t) ≤ m (γ s) / q (γ s) := by
  have hc : ∀ v, Continuous fun x => coordinates T x v := fun v =>
    (continuous_apply v).comp (EulerVect.continuous_coords (T := T))
  have hγc : Tendsto γ (𝓝 t) (𝓝 (γ t)) := hγ.continuousAt
  have hq0 : 0 < q (γ t) := h0.trans hlt
  have hq1 : q (γ t) ≤ 1 := by
    obtain ⟨v, hv⟩ := hqv (γ t)
    rw [← hv]
    have h := EulerVect.coords_mem_stdSimplex (T := T) (γ t)
    exact h.2 ▸ Finset.single_le_sum (fun i _ => h.1 i) (Finset.mem_univ v)
  -- the quotients of two coordinates in a tetrahedron
  have hquot : ∀ (σ : T.Simplex 3) (k l : Fin 4), γ t ∈ T.simplex σ.1 →
      coordinates T (γ t) (σ.vertex k) = m (γ t) → coordinates T (γ t) (σ.vertex l) = q (γ t) →
      ∀ᶠ s in 𝓝[>] t, γ s ∈ T.simplex σ.1 → m (γ t) / q (γ t) + χ / 2 * (s - t) ≤
        coordinates T (γ s) (σ.vertex k) / coordinates T (γ s) (σ.vertex l) := by
    intro σ k l hσ hk hl
    let S : Set ℝ := {s | γ s ∈ T.simplex σ.1}
    have hL : ((1 : ℝ →L[ℝ] ℝ).smulRight (χ • V)) 1 = χ • V := by simp
    have hd : HasDerivWithinAt (cellCoord T σ ∘ γ) (χ • cellVelocity T σ ⟨γ t, V⟩) S t :=
      (hasDerivWithinAt_cellCoord hT (S := S) hγ.hasMFDerivWithinAt (fun s hs => hs) hσ).congr_deriv
        ((congrArg (fun W : EuclideanSpace ℝ (Fin (2 + 1)) => cellVelocity T σ ⟨γ t, W⟩) hL).trans
          (cellVelocity_smul σ (γ t) χ V))
    have hb : ∀ i, HasDerivWithinAt (fun s => bary (cellCoord T σ (γ s)) i)
        (χ * rate (cellVelocity T σ ⟨γ t, V⟩) i) S t := fun i => by
      have h := hasDerivWithinAt_pi.1
        ((hasFDerivAt_bary (cellCoord T σ (γ t))).comp_hasDerivWithinAt t hd) i
      rwa [map_smul] at h
    have hval : ∀ s ∈ S, ∀ i, bary (cellCoord T σ (γ s)) i = coordinates T (γ s) (σ.vertex i) :=
      fun s hs i => congrFun (bary_cellCoord hs) i
    have hdiv := (hb k).div (hb l) (by rw [hval t hσ, hl]; exact hq0.ne')
    obtain ⟨hk1, -⟩ := hV σ hσ k
    obtain ⟨-, hl1⟩ := hV σ hσ l
    have hrate : χ / 2 < (χ * rate (cellVelocity T σ ⟨γ t, V⟩) k * bary (cellCoord T σ (γ t)) l -
        bary (cellCoord T σ (γ t)) k * (χ * rate (cellVelocity T σ ⟨γ t, V⟩) l)) /
          bary (cellCoord T σ (γ t)) l ^ 2 := by
      rw [hval t hσ, hval t hσ, hk, hl, lt_div_iff₀ (by positivity)]
      have h1 := hk1 hk
      have h2 := hl1 hl
      have h3 : χ * q (γ t) < χ * rate (cellVelocity T σ ⟨γ t, V⟩) k * q (γ t) := by
        rw [mul_assoc]
        exact mul_lt_mul_of_pos_left (lt_mul_of_one_lt_left hq0 h1) hχ
      have h4 : m (γ t) * (χ * rate (cellVelocity T σ ⟨γ t, V⟩) l) < 0 :=
        mul_neg_of_pos_of_neg h0 (mul_neg_of_pos_of_neg hχ h2)
      have h5 : q (γ t) ^ 2 ≤ q (γ t) := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left h5 hχ.le, mul_pos hχ hq0]
    filter_upwards [eventually_add_mul_le hdiv hrate] with s hs hsσ
    have h := hs hsσ
    simp only [Pi.div_apply, hval t hσ, hval s hsσ, hk, hl] at h
    exact h
  have hquot' : ∀ᶠ s in 𝓝[>] t, ∀ (σ : T.Simplex 3) (k l : Fin 4), γ t ∈ T.simplex σ.1 →
      coordinates T (γ t) (σ.vertex k) = m (γ t) → coordinates T (γ t) (σ.vertex l) = q (γ t) →
      γ s ∈ T.simplex σ.1 → m (γ t) / q (γ t) + χ / 2 * (s - t) ≤
        coordinates T (γ s) (σ.vertex k) / coordinates T (γ s) (σ.vertex l) := by
    refine eventually_all.2 fun σ => eventually_all.2 fun k => eventually_all.2 fun l => ?_
    by_cases h : γ t ∈ T.simplex σ.1 ∧ coordinates T (γ t) (σ.vertex k) = m (γ t) ∧
        coordinates T (γ t) (σ.vertex l) = q (γ t)
    · exact (hquot σ k l h.1 h.2.1 h.2.2).mono fun s hs _ _ _ => hs
    · exact Eventually.of_forall fun s h1 h2 h3 => absurd ⟨h1, h2, h3⟩ h
  have hfar : ∀ᶠ s in 𝓝 t, ∀ σ : T.Simplex 3, γ s ∈ T.simplex σ.1 → γ t ∈ T.simplex σ.1 :=
    eventually_all.2 fun σ => by
      by_cases h : γ t ∈ T.simplex σ.1
      · exact Eventually.of_forall fun _ _ => h
      · exact (hγc.eventually_mem ((EulerVect.isClosed_simplex σ.1).isOpen_compl.mem_nhds h)).mono
          fun s hs hs' => absurd hs' hs
  have hne : ∀ f : M → ℝ, Continuous f → ∀ᶠ s in 𝓝 t, ∀ v,
      coordinates T (γ s) v = f (γ s) → coordinates T (γ t) v = f (γ t) := fun f hf =>
    eventually_all.2 fun v => by
      by_cases h : coordinates T (γ t) v = f (γ t)
      · exact Eventually.of_forall fun _ _ => h
      · exact (hγc.eventually_mem ((isOpen_ne_fun (hc v) hf).mem_nhds h)).mono
          fun s hs hs' => absurd hs' hs
  have hpos : ∀ᶠ s in 𝓝 t, 0 < m (γ s) ∧ m (γ s) < q (γ s) :=
    hγc.eventually_mem (((isOpen_lt continuous_const hm).inter (isOpen_lt hm hq)).mem_nhds
      ⟨h0, hlt⟩)
  filter_upwards [hquot', eventually_nhdsWithin_of_eventually_nhds hfar,
    eventually_nhdsWithin_of_eventually_nhds (hne m hm),
    eventually_nhdsWithin_of_eventually_nhds (hne q hq),
    eventually_nhdsWithin_of_eventually_nhds hpos] with s h1 h2 h3 h4 h5
  obtain ⟨f, hf, hsf, hcard⟩ :=
    T.exists_tetrahedron_superset (EulerVect.carrier_mem_faces (T := T) (γ s))
  let σ : T.Simplex 3 := ⟨f, hf, hcard⟩
  have hsσ : γ s ∈ T.simplex σ.1 := EulerVect.mem_simplex_iff_carrier_subset.2 hsf
  have hvert : ∀ v, 0 < coordinates T (γ s) v → ∃ k, σ.vertex k = v := fun v hv => by
    have h : v ∈ σ.1 := hsf (EulerVect.mem_carrier.2 hv.ne')
    show v ∈ Set.range (σ.1.orderEmbOfFin σ.2.2)
    rw [Finset.range_orderEmbOfFin]
    exact h
  obtain ⟨v, hv⟩ := hmv (γ s)
  obtain ⟨w, hw⟩ := hqv (γ s)
  obtain ⟨k, rfl⟩ := hvert v (hv.symm ▸ h5.1)
  obtain ⟨l, rfl⟩ := hvert w (hw.symm ▸ h5.1.trans h5.2)
  have h := h1 σ k l (h2 σ hsσ) (h3 _ hv) (h4 _ hw) hsσ
  rwa [hv, hw] at h

/-- **A compact set is pushed towards the points where `m` is the greatest coordinate.**  Let `h`
be a function that vanishes on the boundary with non-zero differential.  A compact set on which
`m` is positive, and equal to the greatest coordinate `q` at the boundary, is carried into any open
set that holds the points with `m = q` by a diffeomorphism that is the identity near the
boundary. -/
theorem exists_compression (hT : T.IsOfClass (𝓡∂ (2 + 1)) 1) (hm : Continuous m)
    (hq : Continuous q) (hmv : ∀ x, ∃ v, coordinates T x v = m x)
    (hqv : ∀ x, ∃ v, coordinates T x v = q x) (hqm : ∀ x v, coordinates T x v ≤ q x) {h : M → ℝ}
    (hh : ContMDiff (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ) ∞ h) (h0 : ∀ x, 0 ≤ h x)
    (hb : ∀ x, (𝓡∂ (2 + 1)).IsBoundaryPoint x → h x = 0)
    (hreg : ∀ x, h x = 0 → mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ) h x ≠ 0) {K O : Set M} (hK : IsCompact K)
    (hO : IsOpen O) (hKm : ∀ x ∈ K, 0 < m x) (hKb : ∀ x ∈ K, h x = 0 → m x = q x)
    (hmO : ∀ x, m x = q x → x ∈ O) :
    ∃ ψ : M ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ M,
      (∀ o : Manifold.Orientation (𝓡∂ (2 + 1)) M, o.Preserves o ψ) ∧
      (∃ η > (0 : ℝ), ∀ x, h x < η → ψ x = x) ∧ ∀ x ∈ K, ψ x ∈ O := by
  have hmq : ∀ x, m x ≤ q x := fun x => by
    obtain ⟨v, hv⟩ := hmv x
    exact hv ▸ hqm x v
  have hq0 : ∀ x, 0 < q x := fun x => by
    obtain ⟨v, hv⟩ := EulerVect.carrier_nonempty (T := T) x
    exact (EulerVect.mem_carrier_iff_pos.1 hv).trans_le (hqm x v)
  let F : M → ℝ := fun x => m x / q x
  have hF : Continuous F := hm.div hq fun x => (hq0 x).ne'
  -- the level that lies in the open set
  obtain ⟨b, hb0, hb1, hbO⟩ : ∃ b : ℝ, 0 < b ∧ b < 1 ∧ ∀ x, b ≤ F x → x ∈ O := by
    rcases Oᶜ.eq_empty_or_nonempty with he | hne
    · exact ⟨1 / 2, by norm_num, by norm_num, fun x _ => by
        by_contra h
        exact (he ▸ (h : x ∈ Oᶜ) : x ∈ (∅ : Set M))⟩
    · obtain ⟨x₁, hx₁, hmax⟩ := hO.isClosed_compl.isCompact.exists_isMaxOn hne hF.continuousOn
      have h1 : F x₁ < 1 :=
        (div_lt_one (hq0 x₁)).2 (lt_of_le_of_ne (hmq x₁) fun h => hx₁ (hmO x₁ h))
      obtain ⟨b, hb, hb'⟩ := exists_between (max_lt h1 one_pos)
      exact ⟨b, (le_max_right _ _).trans_lt hb, hb', fun x hx => by
        by_contra h
        exact absurd (((hmax h).trans (le_max_left _ _)).trans_lt hb) (not_lt.2 hx)⟩
  -- the level that holds the compact set
  obtain ⟨a, ha0, hab, haK⟩ : ∃ a : ℝ, 0 < a ∧ a ≤ b ∧ ∀ x ∈ K, a ≤ F x := by
    rcases K.eq_empty_or_nonempty with rfl | hne
    · exact ⟨b, hb0, le_rfl, fun x hx => hx.elim⟩
    · obtain ⟨x₁, hx₁, hmin⟩ := hK.exists_isMinOn hne hF.continuousOn
      exact ⟨min b (F x₁), lt_min hb0 (div_pos (hKm x₁ hx₁) (hq0 x₁)), min_le_left _ _,
        fun x hx => (min_le_right _ _).trans (hmin hx)⟩
  let Z : Set M := {x | a ≤ F x ∧ F x ≤ b}
  have hZ : IsClosed Z := (isClosed_le continuous_const hF).inter (isClosed_le hF continuous_const)
  have hZpos : ∀ x ∈ Z, 0 < m x ∧ m x < q x := fun x hx =>
    ⟨(div_pos_iff_of_pos_right (hq0 x)).1 (ha0.trans_le hx.1),
      (div_lt_one (hq0 x)).1 (hx.2.trans_lt hb1)⟩
  obtain ⟨η, hη, v, hv, hvZ, hvh⟩ :=
    exists_raising_field hT hm hq hmv hqv hZ hZpos hh h0 hreg
  -- a layer at the boundary in which the compact set needs no push
  obtain ⟨η', hη', hηη', hKη⟩ : ∃ η' : ℝ, 0 < η' ∧ η' ≤ η ∧ ∀ x ∈ K, h x ≤ η' → b ≤ F x := by
    rcases (K ∩ {x | F x ≤ b}).eq_empty_or_nonempty with he | hne
    · exact ⟨η, hη, le_rfl, fun x hx _ => by
        by_contra h'
        exact (he ▸ (⟨hx, (not_le.1 h').le⟩ : x ∈ K ∩ {x | F x ≤ b}) : x ∈ (∅ : Set M))⟩
    · obtain ⟨x₁, hx₁, hmin⟩ := (hK.inter_right (isClosed_le hF continuous_const)).exists_isMinOn
        hne hh.continuous.continuousOn
      have h1 : 0 < h x₁ := lt_of_le_of_ne (h0 x₁) fun h' => by
        have h2 : F x₁ = 1 := by rw [div_eq_one_iff_eq (hq0 x₁).ne', hKb x₁ hx₁.1 h'.symm]
        exact absurd hx₁.2 (not_le.2 (h2 ▸ hb1))
      exact ⟨min η (h x₁ / 2), lt_min hη (half_pos h1), min_le_left _ _, fun x hx hxh => by
        by_contra h'
        exact absurd ((hmin ⟨hx, (not_le.1 h').le⟩).trans (hxh.trans (min_le_right _ _)))
          (not_le.2 (half_lt_self h1))⟩
  -- the field is cut off in this layer
  let χ : M → ℝ := fun x => Real.smoothTransition (3 * h x / η' - 1)
  have hχ : ContMDiff (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ) ∞ χ :=
    (Real.smoothTransition.contDiff.comp (by fun_prop :
      ContDiff ℝ ∞ fun r : ℝ => 3 * r / η' - 1)).contMDiff.comp hh
  have hχ0 : ∀ x, h x ≤ η' / 3 → χ x = 0 := fun x hx =>
    Real.smoothTransition.zero_of_nonpos (by
      rw [sub_nonpos, div_le_one hη']
      linarith)
  have hχ1 : ∀ x, 2 * η' / 3 ≤ h x → χ x = 1 := fun x hx =>
    Real.smoothTransition.one_of_one_le (by
      rw [le_sub_iff_add_le, le_div_iff₀ hη']
      linarith)
  let w : (x : M) → TangentSpace (𝓡∂ (2 + 1)) x := fun x => χ x • v x
  have hw : ContMDiff (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)).tangent ∞
      (fun x => (⟨x, w x⟩ : TangentBundle (𝓡∂ (2 + 1)) M)) := hχ.smul_section hv
  obtain ⟨Θ, hΘ, hΘ0, hΘw, hΘadd, hΘK, -, hΘu⟩ := Manifold.exists_contMDiff_flow hw
    (K := {x | η' / 3 ≤ h x}) (isClosed_le continuous_const hh.continuous).isCompact
    (fun x hx => (𝓡∂ (2 + 1)).isInteriorPoint_iff_not_isBoundaryPoint x |>.2 fun hx' => by
      have := hb x hx'
      rw [mem_ofPred_eq, this] at hx
      linarith) fun x hx => by
      rw [mem_ofPred_eq, not_le] at hx
      exact (congrArg (· • v x) (hχ0 x hx.le)).trans (zero_smul _ _)
  have hΘc : ∀ p, Continuous fun t => Θ t p := fun p =>
    hΘ.continuous.comp (continuous_id.prodMk continuous_const)
  have hstay : ∀ p t, χ (Θ t p) = 0 → ∀ s, Θ s p = Θ t p := fun p t ht s => by
    have hw0 : w (Θ t p) = 0 := (congrArg (· • v (Θ t p)) ht).trans (zero_smul _ _)
    have h1 := hΘu (fun _ => Θ t p) (-(|s - t| + 1)) (|s - t| + 1)
      ⟨by linarith [abs_nonneg (s - t)], by linarith [abs_nonneg (s - t)]⟩
      ((isMIntegralCurve_const hw0).isMIntegralCurveOn _) (s - t)
      ⟨by linarith [neg_abs_le (s - t)], by linarith [le_abs_self (s - t)]⟩
    rw [← hΘadd, sub_add_cancel] at h1
    exact h1.symm
  -- the inner part is not left
  have hin : ∀ p, 2 * η' / 3 ≤ h p → ∀ t, 0 ≤ t → 2 * η' / 3 ≤ h (Θ t p) := fun p hp t ht => by
    refine le_trans (le_min le_rfl ?_) (le_of_eventually_rise (φ := fun t => h (Θ t p)) (c := 0)
      (hh.continuous.comp (hΘc p)) (le_refl (2 * η' / 3)) le_rfl (by rwa [hΘ0])
      (fun t _ h1 h2 => ?_) ht)
    · rwa [zero_mul, add_zero, hΘ0]
    · have hd := hasDerivAt_along ((hh (Θ t p)).mdifferentiableAt (by simp)) (hΘw p t)
      have hpos : 0 < along h ⟨Θ t p, w (Θ t p)⟩ := by
        have e : w (Θ t p) = v (Θ t p) :=
          (congrArg (· • v (Θ t p)) (hχ1 _ h1)).trans (one_smul _ _)
        rw [e]
        exact hvh (Θ t p) (by linarith)
      exact (eventually_add_mul_le (S := univ) hd.hasDerivWithinAt hpos).mono
        fun s hs => hs (mem_univ s)
  -- the quotient rises
  have hrise : ∀ p t, a ≤ F (Θ t p) → F (Θ t p) ≤ b →
      ∀ᶠ s in 𝓝[>] t, F (Θ t p) + χ (Θ t p) / 2 * (s - t) ≤ F (Θ s p) := fun p t h1 h2 => by
    rcases (Real.smoothTransition.nonneg (3 * h (Θ t p) / η' - 1)).eq_or_lt with h3 | h3
    · refine Eventually.of_forall fun s => ?_
      have e : χ (Θ t p) = 0 := h3.symm
      rw [e, hstay p t e s, zero_div, zero_mul, add_zero]
    · exact eventually_rise hT hm hq hmv hqv h3 (hΘw p t) (hvZ _ ⟨h1, h2⟩) (hZpos _ ⟨h1, h2⟩).1
        (hZpos _ ⟨h1, h2⟩).2
  have hend : ∀ x ∈ K, b ≤ F (Θ 2 x) := fun x hx => by
    have hFc : Continuous fun t => F (Θ t x) := hF.comp (hΘc x)
    rcases le_or_gt b (F x) with h1 | h1
    · refine le_trans (le_min le_rfl ?_) (le_of_eventually_rise (c := 0) hFc hab le_rfl
        (by rw [hΘ0]; exact haK x hx) (fun t _ h2 h3 => ?_) zero_le_two)
      · rwa [zero_mul, add_zero, hΘ0]
      · filter_upwards [hrise x t h2 h3, self_mem_nhdsWithin] with s hs hts
        have h4 : 0 ≤ χ (Θ t x) / 2 * (s - t) :=
          mul_nonneg (div_nonneg (Real.smoothTransition.nonneg _) zero_le_two)
            (sub_nonneg.2 (le_of_lt hts))
        linarith
    · refine le_trans (le_min le_rfl ?_) (le_of_eventually_rise (c := 1 / 2) hFc hab (by norm_num)
        (by rw [hΘ0]; exact haK x hx) (fun t ht h2 h3 => ?_) zero_le_two)
      · have h2 : 0 < F x := ha0.trans_le (haK x hx)
        rw [hΘ0]
        linarith
      · have h4 : η' < h x := by
          by_contra h4
          exact absurd (hKη x hx (not_lt.1 h4)) (not_le.2 h1)
        have h5 := hrise x t h2 h3
        rwa [hχ1 _ (hin x (by linarith) t ht)] at h5
  let ψ : ℝ → M ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ M := fun t =>
    { toFun := Θ t
      invFun := Θ (-t)
      left_inv := fun x => by rw [← hΘadd, neg_add_cancel, hΘ0]
      right_inv := fun x => by rw [← hΘadd, add_neg_cancel, hΘ0]
      contMDiff_toFun := hΘ.comp (contMDiff_const.prodMk contMDiff_id)
      contMDiff_invFun := hΘ.comp (contMDiff_const.prodMk contMDiff_id) }
  exact ⟨ψ 2, fun o => o.preserves_of_diffeomorph_family ψ hΘ (Diffeomorph.ext hΘ0) 2,
    ⟨η' / 3, by positivity, fun x hx => hΘK 2 x (not_le.2 hx)⟩, fun x hx => hbO _ (hend x hx)⟩

end FurtherTheorems.GeneralisedOrbifolds

end
