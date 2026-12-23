/-
Isometries of framed four-manifolds with torus ends keep the time far out.
-/
import Canon.Lemmas.Analysis.AffineIsometryRigidity
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.TorusTime

/-!
# Isometries and the time on torus ends

A diffeomorphism of framed four-manifolds with torus ends which is an isometry far out is affine in
the flat coordinates of the ends.  So it keeps the time up to constants.

## Main results

* `FurtherProofs.PropertyP.TorusEnd.exists_lift`: in the coordinates the diffeomorphism is a local
  isometry of four-space.
* `FurtherProofs.PropertyP.IsEndSystem.exists_mfderiv_comp_eq`: the derivatives of the two times
  are equal far out.
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace Matrix
open Set Manifold Filter Gauge.CurvatureEstimates

noncomputable section

namespace FurtherProofs.PropertyP

/-- Rotations keep the sum of the squares. -/
private theorem dotProduct_vecMul_self {A : Matrix (Fin 4) (Fin 4) ℝ}
    (hA : A ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ) (c : Fin 4 → ℝ) :
    (c ᵥ* A) ⬝ᵥ (c ᵥ* A) = c ⬝ᵥ c := by
  rw [← Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
    (Matrix.mem_orthogonalGroup_iff (Fin 4) ℝ).1 (Matrix.mem_specialOrthogonalGroup_iff.1 hA).1,
    Matrix.one_mulVec]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  {e : Fin 4 → (x : M) → TangentSpace I x} {f : Fin 4 → (x : N) → TangentSpace I x}
  {G : Type*} [Group G] [MulAction G M] [MulAction G N]

/-- The image of a vector of four-space in the frame of the manifold. -/
private theorem TorusEnd.mfderiv_coord_eq (Φ : TorusEnd e G) {y : Space 4} (hy : 0 < y 0)
    (v : Space 4) : mfderiv 𝓘(ℝ, Space 4) I Φ.coord y v =
      ∑ j, (v.ofLp ᵥ* Φ.turnAt y) j • e j (Φ.coord y) := by
  have h1 : v = ∑ i, v i • basisVec i := by
    ext j
    simp [Pi.single_apply]
  have h2 : mfderiv 𝓘(ℝ, Space 4) I Φ.coord y v =
      ∑ i, v i • mfderiv 𝓘(ℝ, Space 4) I Φ.coord y (basisVec i) := by
    conv_lhs => rw [h1]
    exact (map_sum _ _ _).trans (Finset.sum_congr rfl fun i _ => map_smul _ _ _)
  rw [h2]
  simp only [Φ.mfderiv_coord hy, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul]
  rfl

variable [FiniteDimensional ℝ E] [IsManifold I ∞ N]

/-- **Local isometries**: a map between two ends which rotates the frames is a local isometry in the
coordinates of the ends. -/
theorem TorusEnd.exists_lift (Φ : TorusEnd e G) (Ψ : TorusEnd f G)
    (hf : IsLocalFrameOn I E ∞ f univ) {φ : M → N} (hφ : ContMDiff I I ∞ φ) {y z : Space 4}
    (hy : 0 < y 0) (hz : 0 < z 0) (hyz : Ψ.coord z = φ (Φ.coord y))
    (h : ∀ᶠ x in 𝓝 (Φ.coord y), ∃ A ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ, ∀ i,
      mfderiv I I φ x (e i x) = ∑ j, A i j • f j (φ x)) :
    ∃ U : Set (Space 4), IsOpen U ∧ y ∈ U ∧ ∃ l : Space 4 → Space 4, ContDiffOn ℝ ∞ l U ∧
      (∀ w ∈ U, 0 < l w 0 ∧ Ψ.coord (l w) = φ (Φ.coord w)) ∧
      ∀ w ∈ U, ∀ u v, ⟪fderiv ℝ l w u, fderiv ℝ l w v⟫ = ⟪u, v⟫ := by
  have hloc := Ψ.isLocalDiffeomorphAt hf (p := torusCoord Ψ.length z) hz
  set s := hloc.localInverse
  have hs : ContMDiffOn I 𝓘(ℝ, ℝ × (Fin 3 → ℝ)) ∞ s s.source := hloc.localInverse_contMDiffOn
  have hszv : s (φ (Φ.coord y)) = torusCoord Ψ.length z :=
    (congrArg s hyz.symm).trans (hloc.localInverse_left_inv hloc.localInverse_mem_target)
  have hsz : φ (Φ.coord y) ∈ s.source := hyz ▸ hloc.localInverse_mem_source
  obtain ⟨V, hV, hVo, hyV⟩ := eventually_nhds_iff.1 h
  have hO : IsOpen {p : ℝ × (Fin 3 → ℝ) | 0 < p.1} := isOpen_lt continuous_const continuous_fst
  set W : Set M := V ∩ φ ⁻¹' (s.source ∩ s ⁻¹' {p | 0 < p.1})
  have hW : IsOpen W := hVo.inter
    ((hs.continuousOn.isOpen_inter_preimage s.open_source hO).preimage hφ.continuous)
  set U : Set (Space 4) := slab (Ioi 0) ∩ Φ.coord ⁻¹' W
  have hU : IsOpen U :=
    Φ.contMDiffOn_coord.continuousOn.isOpen_inter_preimage (isOpen_slab isOpen_Ioi) hW
  have hyU : y ∈ U := ⟨hy, hyV, hsz, by
    show 0 < (s (φ (Φ.coord y))).1
    rw [hszv]
    exact hz⟩
  set l : Space 4 → Space 4 := fun w => torusPoint Ψ.length (s (φ (Φ.coord w)))
  have hl : ContDiffOn ℝ ∞ l U := by
    refine contMDiffOn_iff_contDiffOn.1 ((torusPoint Ψ.length).contMDiff.comp_contMDiffOn
      (hs.comp (hφ.comp_contMDiffOn (Φ.contMDiffOn_coord.mono inter_subset_left)) ?_))
    exact fun w hw => hw.2.2.1
  have hlU : ∀ w ∈ U, 0 < l w 0 ∧ Ψ.coord (l w) = φ (Φ.coord w) := fun w hw => by
    refine ⟨?_, ?_⟩
    · show 0 < torusPoint Ψ.length (s (φ (Φ.coord w))) 0
      rw [torusPoint_apply_zero]
      exact hw.2.2.2
    · show Ψ.toFun (torusCoord Ψ.length (torusPoint Ψ.length (s (φ (Φ.coord w))))) = _
      rw [torusCoord_torusPoint Ψ.length_pos]
      exact hloc.localInverse_right_inv hw.2.2.1
  refine ⟨U, hU, hyU, l, hl, hlU, fun w hw u v => ?_⟩
  obtain ⟨A, hA, hφA⟩ := hV _ hw.2.1
  have hlw : DifferentiableAt ℝ l w := (hl.contDiffAt (hU.mem_nhds hw)).differentiableAt (by simp)
  have hd : mfderiv 𝓘(ℝ, Space 4) I (Ψ.coord ∘ l) w =
      mfderiv 𝓘(ℝ, Space 4) I (φ ∘ Φ.coord) w :=
    Filter.EventuallyEq.mfderiv_eq
      (eventually_of_mem (hU.mem_nhds hw) fun w hw => (hlU w hw).2)
  rw [mfderiv_comp w (Ψ.mdifferentiableAt_coord (hlU w hw).1) hlw.mdifferentiableAt,
    mfderiv_comp w (hφ.mdifferentiableAt (by simp)) (Φ.mdifferentiableAt_coord hw.1),
    mfderiv_eq_fderiv] at hd
  have hn : ∀ v : Space 4, ‖fderiv ℝ l w v‖ = ‖v‖ := fun v => by
    set c := v.ofLp ᵥ* Φ.turnAt w
    set d := (fderiv ℝ l w v).ofLp ᵥ* Ψ.turnAt (l w)
    have h1 : (∑ j, d j • f j (φ (Φ.coord w)) : E) = ∑ j, (c ᵥ* A) j • f j (φ (Φ.coord w)) := by
      have h2 : (∑ j, d j • f j (φ (Φ.coord w)) : E) = ∑ j, d j • f j (Ψ.coord (l w)) :=
        Finset.sum_congr rfl fun j _ =>
          congrArg (fun x => (d j • f j x : E)) (hlU w hw).2.symm
      have h3 : ∀ i, (mfderiv I I φ (Φ.coord w) (c i • e i (Φ.coord w)) : E) =
          c i • ∑ j, A i j • f j (φ (Φ.coord w)) := fun i =>
        (map_smul _ _ _).trans (congrArg (c i • ·) (hφA i))
      refine h2.trans ((Ψ.mfderiv_coord_eq (hlU w hw).1 _).symm.trans
        ((DFunLike.congr_fun hd v).trans
          ((congrArg (mfderiv I I φ (Φ.coord w)) (Φ.mfderiv_coord_eq hw.1 v)).trans
            ((map_sum _ _ _).trans ((Finset.sum_congr rfl fun i _ => h3 i).trans ?_)))))
      simp only [Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      simp only [← Finset.sum_smul]
      rfl
    have h2 : d = c ᵥ* A := by
      have h3 := Fintype.linearIndependent_iff.1 (hf.linearIndependent (mem_univ (φ (Φ.coord w))))
        (d - c ᵥ* A) (by
          simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]
          exact sub_eq_zero.2 h1)
      exact funext fun j => sub_eq_zero.1 (h3 j)
    have h3 : (fderiv ℝ l w v).ofLp ⬝ᵥ (fderiv ℝ l w v).ofLp = v.ofLp ⬝ᵥ v.ofLp := by
      rw [← dotProduct_vecMul_self (Ψ.turn_mem (torusCoord Ψ.length (l w)).2),
        ← dotProduct_vecMul_self (Φ.turn_mem (torusCoord Φ.length w).2) v.ofLp]
      exact (congrArg (fun x => x ⬝ᵥ x) h2).trans (dotProduct_vecMul_self hA c)
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    simp only [Real.norm_eq_abs, sq_abs]
    simp only [sq]
    exact congrArg Real.sqrt h3
  exact LinearIsometry.inner_map_map (⟨(fderiv ℝ l w).toLinearMap, hn⟩ : Space 4 →ₗᵢ[ℝ] Space 4) u v

variable {κ κ' : Type*} {τ : M → ℝ} {τ' : N → ℝ} {Φ : κ → TorusEnd e G}
  {Φ' : κ' → TorusEnd f G}

/-- **Isometries keep the time**: the derivatives of the times of two framed manifolds with torus
ends are equal far out under a diffeomorphism which rotates the frames far out. -/
theorem IsEndSystem.exists_mfderiv_comp_eq (hτ : IsEndSystem τ Φ) (hτ' : IsEndSystem τ' Φ')
    (hf : IsLocalFrameOn I E ∞ f univ) (φ : M ≃ₘ^∞⟮I, I⟯ N) {K : Set M} (hK : IsCompact K)
    (h : ∀ x ∉ K, ∃ A ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ, ∀ i,
      mfderiv I I φ x (e i x) = ∑ j, A i j • f j (φ x)) :
    ∃ T, ∀ x, T < τ x → ∀ i, frameDeriv e i (fun z => τ' (φ z)) x = frameDeriv e i τ x := by
  have hc : Continuous τ := hτ.contMDiff.continuous
  have hu : ContMDiff I 𝓘(ℝ) ∞ fun z => τ' (φ z) := hτ'.contMDiff.comp φ.contMDiff
  -- the time of `N` is large far out
  have hR : ∀ R, ∃ T, ∀ x, T < τ x → R < τ' (φ x) := fun R => by
    obtain ⟨T, hT⟩ := ((hτ'.isCompact_le R).image φ.symm.continuous).bddAbove_image hc.continuousOn
    refine ⟨T, fun x hx => lt_of_not_ge fun hx' => hx.not_ge ?_⟩
    exact hT (mem_image_of_mem _ ⟨φ x, hx', φ.symm_apply_apply x⟩)
  obtain ⟨T₁, hT₁⟩ := hK.bddAbove_image hc.continuousOn
  obtain ⟨T₂, hT₂⟩ := hR 0
  set T := max 0 (max T₁ T₂)
  have hT0 : 0 ≤ T := le_max_left _ _
  have hTK : ∀ x, T < τ x → x ∉ K := fun x hx hxK =>
    (((le_max_left _ _).trans (le_max_right _ _)).trans_lt hx).not_ge (hT₁ (mem_image_of_mem _ hxK))
  have hT2 : ∀ x, T < τ x → 0 < τ' (φ x) := fun x hx =>
    hT₂ x (((le_max_right _ _).trans (le_max_right _ _)).trans_lt hx)
  refine ⟨T, fun x hx i => ?_⟩
  obtain ⟨k, y₀, hyx, rfl⟩ := hτ.exists_coord_eq (hT0.trans_lt hx)
  set S : Set (Space 4) := slab (Ioi T)
  have hS : IsOpen S := isOpen_slab isOpen_Ioi
  have hSc : IsPreconnected S := Convex.isPreconnected
    ((convex_Ioi T).linear_preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).toLinearMap)
  have hS0 : ∀ y ∈ S, 0 < y 0 := fun y hy => hT0.trans_lt hy
  have hSτ : ∀ y ∈ S, T < τ ((Φ k).coord y) := fun y hy => by
    rw [hτ.apply_coord k (hS0 y hy)]
    exact hy
  set u : Space 4 → ℝ := fun y => τ' (φ ((Φ k).coord y)) with hu'
  have huS : ContDiffOn ℝ ∞ u S := contMDiffOn_iff_contDiffOn.1
    (hu.comp_contMDiffOn ((Φ k).contMDiffOn_coord.mono fun y hy => hS0 y hy))
  -- the time of `N` in the coordinates is a coordinate of a local isometry
  let P : Space 4 →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hloc : ∀ y ∈ S, HasFDerivAt (fderiv ℝ u) (0 : Space 4 →L[ℝ] Space 4 →L[ℝ] ℝ) y ∧
      (∀ v, |fderiv ℝ u y v| ≤ ‖v‖) ∧ ∃ v, ‖v‖ = 1 ∧ fderiv ℝ u y v = 1 := fun y hy => by
    obtain ⟨k', z, hz, hzy⟩ := hτ'.exists_coord_eq (hT2 _ (hSτ y hy))
    obtain ⟨U, hU, hyU, l, hl, hlU, hi⟩ := (Φ k).exists_lift (Φ' k') hf φ.contMDiff (hS0 y hy)
      (hz ▸ hT2 _ (hSτ y hy)) hzy
      (eventually_of_mem ((isOpen_lt continuous_const hc).mem_nhds (hSτ y hy))
        fun x hx => h x (hTK x hx))
    have hul : ∀ w ∈ U, HasFDerivAt u (P.comp (fderiv ℝ l w)) w := fun w hw => by
      refine (P.hasFDerivAt.comp w ((hl.contDiffAt (hU.mem_nhds hw)).differentiableAt
        (by simp)).hasFDerivAt).congr_of_eventuallyEq (eventually_of_mem (hU.mem_nhds hw)
          fun w hw => ?_)
      show τ' (φ ((Φ k).coord w)) = l w 0
      rw [← (hlU w hw).2, hτ'.apply_coord k' (hlU w hw).1]
    have hl2 : HasFDerivAt (fderiv ℝ l) (0 : Space 4 →L[ℝ] Space 4 →L[ℝ] Space 4) y := by
      rw [← fderiv_fderiv_eq_zero_of_inner_eq hU hl hi hyU]
      exact (((hl.contDiffAt (hU.mem_nhds hyU)).fderiv_right (m := ∞) (by simp)).differentiableAt
        (by simp)).hasFDerivAt
    let L : Space 4 →ₗᵢ[ℝ] Space 4 := (fderiv ℝ l y).toLinearMap.isometryOfInner (hi y hyU)
    refine ⟨?_, fun v => ?_, ?_⟩
    · have h1 := (ContinuousLinearMap.compL ℝ (Space 4) (Space 4) ℝ P).hasFDerivAt.comp y hl2
      rw [ContinuousLinearMap.comp_zero] at h1
      exact h1.congr_of_eventuallyEq (eventually_of_mem (hU.mem_nhds hyU)
        fun w hw => (hul w hw).fderiv)
    · rw [(hul y hyU).fderiv]
      exact (PiLp.norm_apply_le (fderiv ℝ l y v) 0).trans_eq (L.norm_map v)
    · obtain ⟨v, hv⟩ := (L.toLinearIsometryEquiv rfl).surjective (basisVec 0)
      refine ⟨v, ?_, ?_⟩
      · rw [← L.norm_map v]
        exact (congrArg norm hv).trans (by simp)
      · rw [(hul y hyU).fderiv]
        exact (congrArg P hv).trans (by simp [P])
  -- so it is affine
  have hy₀ : y₀ ∈ S := hx.trans_eq hyx.symm
  set L := fderiv ℝ u y₀
  have hL : ∀ y ∈ S, fderiv ℝ u y = L := fun y hy => hS.is_const_of_fderiv_eq_zero hSc
    (fun z hz => (hloc z hz).1.differentiableAt.differentiableWithinAt)
    (fun z hz => (hloc z hz).1.fderiv) hy hy₀
  obtain ⟨a, ha⟩ := hS.exists_eq_add_of_fderiv_eq hSc (huS.differentiableOn (by simp))
    L.differentiableOn fun y hy => by rw [hL y hy, L.fderiv]
  have hadd : ∀ v : Space 4, 0 ≤ v 0 → u (y₀ + v) = u y₀ + L v := fun v hv => by
    have h1 : y₀ + v ∈ S := lt_add_of_lt_of_nonneg hy₀ hv
    have h2 : u (y₀ + v) = L (y₀ + v) + a := ha h1
    have h3 : u y₀ = L y₀ + a := ha hy₀
    rw [h2, h3, map_add]
    ring
  have hL1 : ∀ i : Fin 3, L (basisVec i.succ) = 0 := fun i => by
    have h1 : torusPoint (Φ k).length (0, fun j => ((Pi.single i 1 : Fin 3 → ℤ) j : ℝ)) =
        (Φ k).length i • basisVec i.succ := by
      ext j
      refine Fin.cases ?_ (fun j => ?_) j
      · simp [torusPoint_apply_zero]
      · rcases eq_or_ne j i with rfl | hji
        · simp [torusPoint_apply_succ]
        · simp [torusPoint_apply_succ, hji]
    have h2 := hadd _ (torusPoint_apply_zero (ℓ := (Φ k).length)
      (0, fun j => ((Pi.single i 1 : Fin 3 → ℤ) j : ℝ))).ge
    have h3 : u (y₀ + torusPoint (Φ k).length (0, fun j => ((Pi.single i 1 : Fin 3 → ℤ) j : ℝ))) =
        u y₀ := by
      simp only [hu', (Φ k).coord_add_int (hS0 y₀ hy₀)]
    rw [h3, h1, map_smul, left_eq_add, smul_eq_zero] at h2
    exact h2.resolve_left ((Φ k).length_pos i).ne'
  have hL0 : L (basisVec 0) = 1 := by
    obtain ⟨-, hle, v, hv, hLv⟩ := hloc y₀ hy₀
    change L v = 1 at hLv
    have h1 : v = ∑ i, v i • basisVec i := by
      ext j
      simp [Pi.single_apply]
    rw [h1, map_sum, Fin.sum_univ_succ] at hLv
    simp only [map_smul, smul_eq_mul, hL1, mul_zero, Finset.sum_const_zero, add_zero] at hLv
    have h2 : v 0 ≤ 1 := (le_abs_self _).trans ((PiLp.norm_apply_le v 0).trans_eq hv)
    have h3 : L (basisVec 0) ≤ 1 := (le_abs_self _).trans ((hle _).trans_eq (by simp))
    have h4 : 0 < L (basisVec 0) := by
      by_contra! h4
      obtain ⟨T₃, hT₃⟩ := hR (u y₀)
      have h5 := hadd (|T₃| • basisVec 0) (by simp)
      have h6 : u y₀ < u (y₀ + |T₃| • basisVec 0) := hT₃ _ (by
        have h7 : (y₀ + |T₃| • basisVec 0 : Space 4) 0 = y₀ 0 + |T₃| := by simp
        rw [hτ.apply_coord k (h7 ▸ add_pos_of_pos_of_nonneg (hS0 y₀ hy₀) (abs_nonneg _)), h7]
        linarith [le_abs_self T₃, hS0 y₀ hy₀])
      rw [h5, map_smul, smul_eq_mul] at h6
      linarith [mul_nonpos_of_nonneg_of_nonpos (abs_nonneg T₃) h4]
    nlinarith
  have h1 : ∀ l, pd l u y₀ = if l = 0 then 1 else 0 := fun l => by
    refine Fin.cases ?_ (fun i => ?_) l
    · exact hL0.trans (if_pos rfl).symm
    · exact (hL1 i).trans (if_neg (Fin.succ_ne_zero i)).symm
  rw [(Φ k).frameDeriv_eq_sum (hu.mdifferentiableAt (by simp)) (hS0 y₀ hy₀),
    hτ.frameDeriv_eq k (hS0 y₀ hy₀)]
  refine (Finset.sum_congr rfl fun l _ => congrArg ((Φ k).turnAt y₀ l i • ·) (h1 l)).trans ?_
  simp

end FurtherProofs.PropertyP
