/-
Trisections read in the opposite order.
-/
import Canon.Lemmas.HandleCalculus.Proofs.AdaptedBall.StableEquivalence

/-!
# Reversed pieces

The pieces of a trisection in the opposite order are a trisection: a half turn of the plane of the
first and the last coordinate, which keeps the orientation, carries each sector block to the one
of the reversed number.  So reversing keeps stabilisations and stable equivalence in a fixed
orientation.

## Main definitions and results

* `HandleCalculus.reversedPieces T`: the pieces in the opposite order.
* `HandleCalculus.halfTurn`: `(-x₀, x₁, x₂, -x₃)`.
* `HandleCalculus.IsTrisection.reversed`, `HandleCalculus.IsStabilisation.reversed`,
  `HandleCalculus.IsStablyEquivalent.reversed`.
-/

open Set Function Filter Manifold Module Topology
open scoped Topology ContDiff Manifold Real

noncomputable section

namespace HandleCalculus

/-- The pieces in the opposite order. -/
def reversedPieces {M : Type*} (T : Fin 3 → Set M) : Fin 3 → Set M := fun c => T c.rev

theorem iInter_reversedPieces {M : Type*} (T : Fin 3 → Set M) :
    ⋂ c, reversedPieces T c = ⋂ c, T c :=
  Fin.revPerm.surjective.iInter_comp T

/-- A quarter turn of the plane of the first and the last coordinate. -/
def quarterTurn : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4) :=
  let L : EuclideanSpace ℝ (Fin 4) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 4) :=
    { toFun := fun x => !₂[x 3, x 1, x 2, -x 0]
      invFun := fun x => !₂[-x 3, x 1, x 2, x 0]
      map_add' := fun a b => by ext i; fin_cases i <;> simp; ring
      map_smul' := fun c a => by ext i; fin_cases i <;> simp
      left_inv := fun x => by ext i; fin_cases i <;> simp
      right_inv := fun x => by ext i; fin_cases i <;> simp }
  { L with
    norm_map' := fun x => by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
        EuclideanSpace.real_norm_sq_eq]
      simp [L, Fin.sum_univ_four]
      ring }

/-- A half turn of the plane of the first and the last coordinate. -/
def halfTurn : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4) :=
  quarterTurn.trans quarterTurn

theorem halfTurn_apply (x : EuclideanSpace ℝ (Fin 4)) :
    halfTurn x = !₂[-x 0, x 1, x 2, -x 3] := by
  ext i
  fin_cases i <;> simp [halfTurn, quarterTurn]

theorem halfTurn_halfTurn (x : EuclideanSpace ℝ (Fin 4)) : halfTurn (halfTurn x) = x := by
  ext i
  fin_cases i <;> simp [halfTurn_apply]

/-- The half turn keeps constant orientations. -/
theorem preserves_halfTurn (oE : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 4))
    (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 4))))) :
    (Manifold.Orientation.ofModel (𝓡 4) oE).Preserves
      (Manifold.Orientation.ofModel (𝓡 4) oE) halfTurn := by
  have h := Manifold.Orientation.preserves_ofModel_continuousLinearEquiv
    halfTurn.toContinuousLinearEquiv oE
  have hd : 0 < LinearMap.det (halfTurn.toLinearEquiv :
      EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) := by
    have e : (halfTurn.toLinearEquiv : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) =
        (quarterTurn.toLinearEquiv : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) ∘ₗ
          (quarterTurn.toLinearEquiv : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) :=
      rfl
    rw [e, LinearMap.det_comp]
    exact mul_self_pos.2 (LinearEquiv.isUnit_det' _).ne_zero
  have e := (_root_.Orientation.map_eq_iff_det_pos oE halfTurn.toLinearEquiv
    (Fintype.card_fin _)).2 hd
  exact Eq.mp (congrArg (fun a => (Manifold.Orientation.ofModel (𝓡 4) oE).Preserves
    (Manifold.Orientation.ofModel (𝓡 4) a) halfTurn) e) h

/-- The half turn carries each block to the reversed one. -/
theorem halfTurn_mem_sectorBlock {x : EuclideanSpace ℝ (Fin 4)} {c : Fin 3} :
    halfTurn x ∈ sectorBlock c ↔ x ∈ sectorBlock c.rev := by
  suffices key : ∀ c x, x ∈ sectorBlock c → halfTurn x ∈ sectorBlock c.rev by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · simpa only [halfTurn_halfTurn] using key c _ h
    · simpa only [Fin.rev_rev] using key c.rev _ h
  rintro c x ⟨r, θ, hr, h0, h1, e⟩
  have hc : ((c.rev : Fin 3) : ℝ) = 2 - (c : ℝ) := by fin_cases c <;> norm_num
  refine ⟨r, 2 * π - θ, hr, ?_, ?_, ?_⟩
  · rw [hc]; linarith
  · rw [hc]; linarith
  have e2 : x 2 = r * Real.cos θ := by simpa [Trisection.polar] using congrArg (fun w => w 0) e
  have e3 : x 3 = r * Real.sin θ := by simpa [Trisection.polar] using congrArg (fun w => w 1) e
  ext i
  fin_cases i <;> simp [halfTurn_apply, Trisection.polar, e2, e3, Real.cos_two_pi_sub,
    Real.sin_two_pi_sub]

/-- The closing of the straight angle to a sector, turned with the reflection of the half space in
its third coordinate, is the closing to the reversed sector. -/
theorem halfTurn_cornerMap (c : Fin 3) {x : EuclideanSpace ℝ (Fin 4)} (hx : 0 ≤ x 3) :
    halfTurn (cornerMap c.rev !₂[-x 0, x 1, -x 2, x 3]) = cornerMap c x := by
  rcases eq_or_ne (⟨x 2, x 3⟩ : ℂ) 0 with h0 | h0
  · have h2 : x 2 = 0 := congrArg Complex.re h0
    have h3 : x 3 = 0 := congrArg Complex.im h0
    ext i
    fin_cases i <;> simp [halfTurn_apply, cornerMap, h2, h3, Complex.norm_def]
  have harg : Complex.arg ⟨-x 2, x 3⟩ = π - Complex.arg ⟨x 2, x 3⟩ := by
    rcases hx.eq_or_lt with e | e
    · rw [← e] at h0 ⊢
      have h2 : x 2 ≠ 0 := fun h => h0 (by simp [h]; rfl)
      have eR : ∀ a : ℝ, (⟨a, 0⟩ : ℂ) = (a : ℂ) := fun a => rfl
      rcases lt_or_gt_of_ne h2 with hlt | hgt
      · rw [eR, eR, Complex.arg_ofReal_of_neg hlt, Complex.arg_ofReal_of_nonneg (by linarith),
          sub_self]
      · rw [eR, eR, Complex.arg_ofReal_of_neg (neg_lt_zero.2 hgt),
          Complex.arg_ofReal_of_nonneg hgt.le, sub_zero]
    · have eI : (⟨-x 2, x 3⟩ : ℂ) = -(starRingEnd ℂ) ⟨x 2, x 3⟩ := by
        apply Complex.ext <;> simp
      rw [eI, Complex.arg_neg_eq_arg_add_pi_of_im_neg (by simpa using e), Complex.arg_conj,
        if_neg]
      · ring
      · exact fun h => e.ne' ((Complex.arg_eq_pi_iff.1 h).2)
  have hn : ‖(⟨-x 2, x 3⟩ : ℂ)‖ = ‖(⟨x 2, x 3⟩ : ℂ)‖ := by
    simp [Complex.norm_def, Complex.normSq_apply]
  have hc : ((c.rev : Fin 3) : ℝ) = 2 - (c : ℝ) := by fin_cases c <;> norm_num
  set θ := 2 * π * (c : ℝ) / 3 + 2 * Complex.arg ⟨x 2, x 3⟩ / 3
  have hθ : 2 * π * ((c.rev : Fin 3) : ℝ) / 3 + 2 * (π - Complex.arg ⟨x 2, x 3⟩) / 3 =
      2 * π - θ := by
    rw [hc]; simp only [θ]; ring
  generalize c.rev = d at hθ ⊢
  ext i
  fin_cases i <;> simp [halfTurn_apply, cornerMap, harg, hn, hθ, Real.cos_two_pi_sub,
    Real.sin_two_pi_sub, θ]

theorem inv₄_halfTurn (x : EuclideanSpace ℝ (Fin 4)) : inv₄ (halfTurn x) = halfTurn (inv₄ x) := by
  rw [inv₄_eq_smul, inv₄_eq_smul, halfTurn.norm_map, map_smul]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  {T T' : Fin 3 → Set M} {φ : EuclideanSpace ℝ (Fin 4) → M}

/-- A chart after the half turn is a chart of the reversed pieces. -/
theorem IsTrisectionChart.reversed (hφ : IsTrisectionChart T φ) :
    IsTrisectionChart (reversedPieces T) (φ ∘ halfTurn) :=
  ⟨hφ.1.comp halfTurn.toHomeomorph.isOpenEmbedding,
    fun x => IsLocalDiffeomorphAt.comp _ _
      (halfTurn.toContinuousLinearEquiv.toDiffeomorph.isLocalDiffeomorph x) (hφ.2.1 _),
    fun c => by
      ext x
      exact (Set.ext_iff.1 (hφ.2.2 c.rev) (halfTurn x)).trans
        (halfTurn_mem_sectorBlock.trans (by rw [Fin.rev_rev]))⟩

theorem IsLocallyTrisected.reversed (hT : IsLocallyTrisected T) :
    IsLocallyTrisected (reversedPieces T) := by
  refine ⟨fun x hx => ?_, by rw [iInter_reversedPieces]; exact hT.isConnected⟩
  rw [iInter_reversedPieces] at hx
  obtain ⟨φ, hφ, hφx⟩ := hT.exists_chart x hx
  exact ⟨_, hφ.reversed, by rw [comp_apply, map_zero, hφx]⟩

variable [IsManifold (𝓡 4) ∞ M]

/-- **A trisection in the opposite order.** -/
theorem IsTrisection.reversed {g : ℕ} {k : Fin 3 → ℕ} (h : IsTrisection g k T) :
    IsTrisection g (fun c => k c.rev) (reversedPieces T) := by
  refine ⟨?_, fun c => ?_, fun c => ?_⟩
  · rw [← h.iUnion_eq]
    exact Fin.revPerm.surjective.iUnion_comp T
  · obtain ⟨f, hf, hfi, hfe, hfl, hfc⟩ := h.piece c.rev
    refine ⟨f, hf, hfi, hfe, by rwa [iInter_reversedPieces], fun q hq hqs => ?_⟩
    rw [iInter_reversedPieces] at hqs
    obtain ⟨a, φ, ha, had, ha0, hae, hφ, hfa⟩ := hfc q hq hqs
    let R : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) :=
      fun x => !₂[-x 0, x 1, -x 2, x 3]
    have hR : ContDiff ℝ ∞ R := contDiff_piLp' 2 fun i => by fin_cases i <;> simp [R] <;> fun_prop
    have hRR : ∀ x, R (R x) = x := fun x => by ext i; fin_cases i <;> simp [R]
    let D : EuclideanSpace ℝ (Fin 4) ≃ₘ⟮𝓡 4, 𝓡 4⟯ EuclideanSpace ℝ (Fin 4) :=
      { toFun := R
        invFun := R
        left_inv := hRR
        right_inv := hRR
        contMDiff_toFun := hR.contMDiff
        contMDiff_invFun := hR.contMDiff }
    refine ⟨a ∘ R, φ ∘ halfTurn, ha.comp D.toHomeomorph.isOpenEmbedding,
      fun x => IsLocalDiffeomorphAt.comp _ _ (D.isLocalDiffeomorph x) (had _), ?_, ?_,
      hφ.reversed, fun x hx => ?_⟩
    · rw [comp_apply, show R 0 = 0 from by ext i; fin_cases i <;> simp [R], ha0]
    · rw [preimage_comp, hae]
      ext x
      simp [R]
    · rw [comp_apply, comp_apply, hfa (R x) (by simpa [R] using hx), ← halfTurn_cornerMap c hx,
        halfTurn_halfTurn]
  · obtain ⟨e, U, hU, hsub, he, hinj, hi, him, hfr⟩ := h.inter (c.rev + 1)
    have e1 : ∀ d : Fin 3, (d + 2).rev = d.rev + 1 := by decide
    have e2 : ∀ d : Fin 3, d.rev + 1 + 2 = d.rev := by decide
    refine ⟨e, U, hU, hsub, he, hinj, hi, ?_, by rw [iInter_reversedPieces]; exact hfr⟩
    rw [him, e2, show reversedPieces T (c + 2) = T (c.rev + 1) from congrArg T (e1 c),
      inter_comm]
    rfl

variable {o : Manifold.Orientation (𝓡 4) M}

/-- Turning a chart keeps the orientations it respects. -/
theorem preserves_comp_halfTurn {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) N] [IsManifold (𝓡 4) ∞ N]
    {oN : Manifold.Orientation (𝓡 4) N}
    {oE : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 4))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 4))))}
    {ψ : EuclideanSpace ℝ (Fin 4) → N} (hψ : IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ ψ)
    (h : (Manifold.Orientation.ofModel (𝓡 4) oE).Preserves oN ψ) :
    (Manifold.Orientation.ofModel (𝓡 4) oE).Preserves oN (ψ ∘ halfTurn) :=
  h.comp (preserves_halfTurn oE) (hψ.contMDiff.mdifferentiable (by simp))
    halfTurn.toContinuousLinearEquiv.differentiable.mdifferentiable

/-- **A stabilisation in the opposite order.** -/
theorem IsStabilisation.reversed (h : IsStabilisation o T T') :
    IsStabilisation o (reversedPieces T) (reversedPieces T') := by
  obtain ⟨i, T₀, φ, ψ, j, j₀, hT₀, hφ, hψ, ⟨oE, hoφ, hoψ⟩, hj, hji, hj₀, hj₀i, hp, hp₀, hcov, hov,
    hglue, hpc⟩ := h
  have hk : (fun c : Fin 3 => (Pi.single i 1 : Fin 3 → ℕ) c.rev) = Pi.single i.rev 1 := by
    funext c
    simp only [Pi.single_apply]
    exact if_congr ⟨fun e => by rw [← e, Fin.rev_rev], fun e => by rw [e, Fin.rev_rev]⟩ rfl rfl
  have hφ0 : (φ ∘ halfTurn) 0 = φ 0 := by rw [comp_apply, map_zero]
  have hψ0 : (ψ ∘ halfTurn) 0 = ψ 0 := by rw [comp_apply, map_zero]
  refine ⟨i.rev, HandleCalculus.reversedPieces T₀, φ ∘ halfTurn, ψ ∘ halfTurn, j, j₀,
    hk ▸ hT₀.reversed, hφ.reversed, hψ.reversed,
    ⟨oE, preserves_comp_halfTurn hφ.2.1 hoφ, preserves_comp_halfTurn hψ.2.1 hoψ⟩, ?_⟩
  rw [hφ0, hψ0]
  refine ⟨hj, hji, hj₀, hj₀i, hp, hp₀, hcov, ?_, fun x hx => ?_, fun c => hpc c.rev⟩
  · rw [hov, image_comp φ halfTurn]
    congr 2
    ext x
    refine ⟨fun hx => ⟨halfTurn x, fun e => hx ?_, halfTurn_halfTurn x⟩, ?_⟩
    · rw [← halfTurn_halfTurn x, show halfTurn x = 0 from e, map_zero]
      rfl
    · rintro ⟨y, hy, rfl⟩ e
      exact hy (halfTurn.injective (e.trans (map_zero halfTurn).symm))
  · show j (φ (halfTurn x)) = j₀ (ψ (halfTurn (inv₄ x)))
    rw [← inv₄_halfTurn]
    exact hglue _ fun e => hx (halfTurn.injective (e.trans (map_zero halfTurn).symm))

theorem IsCarried.reversed (h : IsCarried o T T') :
    IsCarried o (reversedPieces T) (reversedPieces T') :=
  let ⟨F, hF, e⟩ := h
  ⟨F, hF, fun c => e c.rev⟩

/-- **Stable equivalence in the opposite order.** -/
theorem IsStablyEquivalent.reversed (h : IsStablyEquivalent o T T') :
    IsStablyEquivalent o (reversedPieces T) (reversedPieces T') := by
  obtain ⟨U, U', hU, hU', F, hF, e⟩ := h
  exact ⟨_, _, hU.lift _ fun _ _ h => IsStabilisation.reversed h,
    hU'.lift _ fun _ _ h => IsStabilisation.reversed h, F, hF, fun c => e c.rev⟩

end HandleCalculus

end
