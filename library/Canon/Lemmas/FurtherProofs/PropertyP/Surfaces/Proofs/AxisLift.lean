/-
Rotations over a closed surface as pairs of quaternions.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.AxisTurn
import Canon.Lemmas.FurtherProofs.PropertyP.Surfaces.Proofs.LoopSigns

/-!
# Rotations over a closed surface

A smooth family of rotations of four-space over a closed surface need not consist of the rotations
`x ↦ u * x * star v` with smooth unit functions `u` and `v`: around some loops these functions may
change their sign.  The signs are parities of the degrees of a map to the circle.  So the family is
of this form up to the rotations about a given axis by the angle of this map.

## Main results

* `FurtherProofs.PropertyP.exists_pairTurn_mul_axisTurn`
-/

open scoped ContDiff Manifold Quaternion Matrix
open Metric Quaternion

noncomputable section

namespace FurtherProofs.PropertyP

/-- A map lifts to a covering if all loops have closed lifts. -/
private theorem exists_lift_of_forall_loop {A B X : Type*} [TopologicalSpace A]
    [TopologicalSpace B] [TopologicalSpace X] [PathConnectedSpace A] [LocallyPathConnectedSpace A]
    {p : B → X} (hp : IsCoveringMap p) (F : C(A, X)) {x₀ : A} {e₀ : B} (he : p e₀ = F x₀)
    (h : ∀ γ : Path x₀ x₀, ∃ c : Path e₀ e₀, ∀ t, p (c t) = F (γ t)) :
    ∃ f : C(A, B), ∀ a, p (f a) = F a := by
  obtain ⟨f, ⟨-, hf⟩, -⟩ := hp.existsUnique_continuousMap_lifts_of_range_le (f := F) he (by
    rintro _ ⟨α, rfl⟩
    obtain ⟨γ⟩ := α
    obtain ⟨c, hc⟩ := h γ
    refine ⟨FundamentalGroup.fromPath (.mk c), ?_⟩
    rw [FundamentalGroup.mapOfEq_apply]
    refine congrArg Path.Homotopic.Quotient.mk (a₁ := (c.map hp.continuous).cast he.symm he.symm)
      (a₂ := γ.map F.continuous) ?_
    ext t
    exact hc t)
  exact ⟨f, congrFun hf⟩

/-- The sign of a loop of rotations: a lift to the unit quaternions is closed, or its ends are
opposite. -/
private theorem exists_monoidHom_imPairs (b : ImPairs) :
    ∃ φ : FundamentalGroup ImPairs b →* ℤˣ, ∀ (γ : Path b b)
      (c : C(unitInterval, sphere (0 : ℍ[ℝ]) 1)), (∀ t, adPairCover (c t) = γ t) →
        φ (.fromPath (.mk γ)) = 1 ∧ c 1 = c 0 ∨ φ (.fromPath (.mk γ)) = -1 ∧ c 1 = -c 0 := by
  classical
  have hcov := isCoveringMap_adPairCover
  have hfib (e f : adPairCover ⁻¹' {b}) : f.1 = e.1 ∨ f.1 = -e.1 :=
    adPair_eq_iff.1 (congrArg Subtype.val (e.2.trans f.2.symm))
  have : Finite (adPairCover ⁻¹' {b}) := by
    obtain ⟨p, hp⟩ := exists_adPair_eq b.2
    exact (Set.toFinite {p, -p}).subset fun f hf => hfib ⟨p, Subtype.ext hp⟩ ⟨f, hf⟩
  have := Fintype.ofFinite (adPairCover ⁻¹' {b})
  refine ⟨Equiv.Perm.sign.comp (hcov.monodromyPerm b), fun γ c hc => ?_⟩
  let e : adPairCover ⁻¹' {b} := ⟨c 0, (hc 0).trans γ.source⟩
  let e' : adPairCover ⁻¹' {b} := ⟨c 1, (hc 1).trans γ.target⟩
  have h1 : hcov.monodromyPerm b (.fromPath (.mk γ)) e = e' := Subtype.ext
    (congrArg (· 1) ((hcov.eq_liftPath_iff' (γ.source.trans e.2.symm)).2 ⟨funext hc, rfl⟩)).symm
  rw [MonoidHom.comp_apply]
  generalize hcov.monodromyPerm b (.fromPath (.mk γ)) = τ at h1
  have hf (f : adPairCover ⁻¹' {b}) (hf : f ≠ e) : f.1 = -e.1 :=
    (hfib e f).resolve_left fun h => hf (Subtype.ext h)
  rcases hfib e e' with h | h
  · rw [show e' = e from Subtype.ext h] at h1
    have h2 : τ = 1 := Equiv.ext fun f => by
      by_cases hfe : f = e
      · rw [hfe, h1]
        rfl
      · have h3 : τ f ≠ e := fun h3 => hfe (τ.injective (h3.trans h1.symm))
        exact Subtype.ext ((hf _ h3).trans (hf f hfe).symm)
    exact .inl ⟨by rw [h2, map_one], h⟩
  · have h4 : e ≠ e' := fun h4 => ne_neg_of_mem_unit_sphere ℝ e.1 (by rw [← h, ← h4])
    have h2 : τ = Equiv.swap e e' := Equiv.ext fun f => by
      by_cases hfe : f = e
      · rw [hfe, h1, Equiv.swap_apply_left]
      · obtain rfl : f = e' := Subtype.ext ((hf f hfe).trans h.symm)
        rw [Equiv.swap_apply_right]
        by_contra h5
        exact h4 (τ.injective (h1.trans (Subtype.ext ((hf _ h5).trans h.symm)).symm))
    exact .inr ⟨by rw [h2, Equiv.Perm.sign_swap h4], h⟩

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [T2Space S] [CompactSpace S] {n : ℕ}

/-- **Rotations over a closed surface**: a smooth family of rotations of four-space consists of the
rotations `x ↦ u * x * star v` with smooth unit functions `u` and `v`, up to rotations about a given
axis. -/
theorem exists_pairTurn_mul_axisTurn (hS : Surface.IsOfType S n 0 0)
    {Q : S → Matrix (Fin 4) (Fin 4) ℝ} (hQ : ∀ i j, ContMDiff (𝓡 2) 𝓘(ℝ) ∞ fun s => Q s i j)
    (hQ1 : ∀ s, Q s ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ) {a : S → ℍ[ℝ]}
    (ha : ContMDiff (𝓡 2) 𝓘(ℝ, ℍ[ℝ]) ∞ a) (ha1 : ∀ s, a s * a s = -1) :
    ∃ (d : S → Circle) (u v : S → ℍ[ℝ]), ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ (fun s => (d s : ℂ)) ∧
      ContMDiff (𝓡 2) 𝓘(ℝ, ℍ[ℝ]) ∞ u ∧ ContMDiff (𝓡 2) 𝓘(ℝ, ℍ[ℝ]) ∞ v ∧ (∀ s, ‖u s‖ = 1) ∧
        (∀ s, ‖v s‖ = 1) ∧ ∀ s, pairTurn (u s) (v s) * axisTurn (d s) (a s) = Q s := by
  have := hS.pathConnectedSpace
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) S
  obtain ⟨x₀⟩ : Nonempty S := inferInstance
  -- the pairs of square roots
  have hadj {Q : S → Matrix (Fin 4) (Fin 4) ℝ}
      (hQ : ∀ i j, ContMDiff (𝓡 2) 𝓘(ℝ) ∞ fun s => Q s i j)
      (hQ1 : ∀ s, Q s ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ) :
      ∃ F : C(S, ImPairs), ∀ s, (F s : ℍ[ℝ] × ℍ[ℝ]) = (star (matrixColumn (Q s) 0) *
        matrixColumn (Q s) 1, star (matrixColumn (Q s) 0) * matrixColumn (Q s) 2) :=
    ⟨⟨fun s => ⟨_, matrixColumn_mem (hQ1 s)⟩, (contMDiff_columnPair hQ).continuous.subtype_mk _⟩,
      fun s => rfl⟩
  obtain ⟨F, hF⟩ := hadj hQ hQ1
  -- the signs are those of a map to the circle
  obtain ⟨φ, hφ⟩ := exists_monoidHom_imPairs (F x₀)
  obtain ⟨d, hd, hdφ⟩ := exists_windingSign_eq hS x₀ (φ.comp (FundamentalGroup.map F x₀))
  have hunit (s) (w : Circle) : ‖(circleUnit (ha1 s) w : ℍ[ℝ])‖ = 1 :=
    CStarRing.norm_coe_unitary _
  have hrot {s} {θ : ℝ} (hθ : Circle.exp θ = d s) : (axisTurn (d s) (a s))ᵀ =
      pairTurn (star (circleUnit (ha1 s) (Circle.exp (θ / 2))))
        (star (circleUnit (ha1 s) (Circle.exp (θ / 2)))) := by
    rw [← hθ, axisTurn_exp (ha1 s), transpose_pairTurn]
  have hQ' (i j) : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ fun s => (Q s * (axisTurn (d s) (a s))ᵀ) i j := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    exact contMDiff_finsetSum fun k _ => (hQ i k).mul (contMDiff_axisTurn hd ha j k)
  have hQ1' (s) : Q s * (axisTurn (d s) (a s))ᵀ ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ := by
    obtain ⟨θ, hθ⟩ := Circle.exp_surjective (d s)
    rw [hrot hθ]
    exact mul_mem (hQ1 s) (pairTurn_mem ((Quaternion.norm_star _).trans (hunit s _))
      ((Quaternion.norm_star _).trans (hunit s _)))
  obtain ⟨F', hF'⟩ := hadj hQ' hQ1'
  -- lifts of the turned rotations
  let turn (p : sphere (0 : ℍ[ℝ]) 1) (θ : ℝ) (s : S) : sphere (0 : ℍ[ℝ]) 1 :=
    ⟨p * star (circleUnit (ha1 s) (Circle.exp (θ / 2)) : ℍ[ℝ]), by
      rw [mem_sphere_zero_iff_norm, norm_mul, Quaternion.norm_star, hunit, norm_eq_of_mem_sphere,
        mul_one]⟩
  have key {p : sphere (0 : ℍ[ℝ]) 1} {θ : ℝ} {s : S} (hp : adPairCover p = F s)
      (hθ : Circle.exp θ = d s) : adPairCover (turn p θ s) = F' s := by
    have h1 := pairTurn_eq (hQ1 s) ((congrArg Subtype.val hp).trans (hF s))
    have h2 : pairTurn (matrixColumn (Q s) 0 * turn p θ s) (turn p θ s) =
        Q s * (axisTurn (d s) (a s))ᵀ := by
      rw [hrot hθ]
      nth_rw 2 [← h1]
      rw [← pairTurn_mul, mul_assoc]
    have h3 := adPair_eq_of_pairTurn (u := matrixColumn (Q s) 0 * turn p θ s) (by
      rw [norm_mul, norm_matrixColumn (hQ1 s), norm_eq_of_mem_sphere, one_mul]) (turn p θ s)
    rw [h2] at h3
    exact Subtype.ext (h3.trans (hF' s).symm)
  obtain ⟨p₀, hp₀⟩ := exists_adPair_eq (F x₀).2
  obtain ⟨θ₀, hθ₀⟩ := Circle.exp_surjective (d x₀)
  obtain ⟨f, hf⟩ := exists_lift_of_forall_loop isCoveringMap_adPairCover F'
    (key (Subtype.ext hp₀) hθ₀) fun γ => by
    obtain ⟨c, hc, hc0⟩ := isCoveringMap_adPairCover.exists_path_lifts (F.comp γ.toContinuousMap) p₀
      ((congrArg F γ.source).trans (Subtype.ext hp₀).symm)
    obtain ⟨θ, hθ, hθ0⟩ := Circle.isCoveringMap_exp.exists_path_lifts (d.comp γ.toContinuousMap) θ₀
      ((congrArg d γ.source).trans hθ₀.symm)
    have h1 := hφ (γ.map F.continuous) c (congrFun hc)
    obtain ⟨m, hm, h2⟩ : ∃ m : ℤ, θ 1 = θ 0 + m * (2 * Real.pi) ∧
        φ (.fromPath (.mk (γ.map F.continuous))) = (-1) ^ m :=
      ⟨_, (Circle.fundamentalGroupEquiv_apply_eq_iff (γ.map d.continuous) θ (congrFun hθ) _).1 rfl,
        (DFunLike.congr_fun hdφ (.fromPath (.mk γ))).symm⟩
    have hcont : Continuous fun t => turn (c t) (θ t) (γ t) := by
      refine Continuous.subtype_mk ?_ _
      simp only [coe_circleUnit_exp]
      have h3 := ha.continuous
      fun_prop
    refine ⟨⟨⟨fun t => turn (c t) (θ t) (γ t), hcont⟩, ?_, ?_⟩,
      fun t => key (congrFun hc t) (congrFun hθ t)⟩
    · simp only [hc0, hθ0, γ.source]
    · have h4 : (circleUnit (ha1 x₀) (Circle.exp (θ 1 / 2)) : ℍ[ℝ]) =
          (-1 : ℝ) ^ m • (circleUnit (ha1 x₀) (Circle.exp (θ₀ / 2)) : ℍ[ℝ]) := by
        rw [coe_circleUnit_exp, coe_circleUnit_exp, hm, hθ0,
          show (θ₀ + m * (2 * Real.pi)) / 2 = θ₀ / 2 + m * Real.pi by ring,
          Real.cos_add_int_mul_pi, Real.sin_add_int_mul_pi, smul_add, smul_smul, smul_smul]
      have h5 : (c 1 : ℍ[ℝ]) = (-1 : ℝ) ^ m • (p₀ : ℍ[ℝ]) := by
        rw [h2] at h1
        rcases Int.even_or_odd m with h | h
        · rw [h.neg_one_zpow] at h1 ⊢
          rw [(h1.resolve_right fun h => absurd h.1 (by decide)).2, hc0, one_smul]
        · rw [h.neg_one_zpow] at h1 ⊢
          rw [(h1.resolve_left fun h => absurd h.1 (by decide)).2, hc0, neg_one_smul]
          rfl
      simp only [γ.target]
      refine Subtype.ext ?_
      show (c 1 : ℍ[ℝ]) * star (circleUnit (ha1 x₀) (Circle.exp (θ 1 / 2)) : ℍ[ℝ]) = _
      rw [h4, h5, Quaternion.star_smul, smul_mul_smul_comm, ← mul_zpow, neg_mul_neg, one_mul,
        one_zpow, one_smul]
  have hf' (s) : adPair (f s) = _ := (congrArg Subtype.val (hf s)).trans (hF' s)
  have hv := contMDiff_of_adPair (I := 𝓡 2) f.continuous (by
    simp only [hf']
    exact contMDiff_columnPair hQ')
  refine ⟨d, fun s => matrixColumn (Q s * (axisTurn (d s) (a s))ᵀ) 0 * f s, fun s => f s, hd,
    contDiff_mul.comp_contMDiff ((contMDiff_matrixColumn hQ' 0).prodMk_space hv), hv,
    fun s => ?_, fun s => norm_eq_of_mem_sphere _, fun s => ?_⟩
  · rw [norm_mul, norm_matrixColumn (hQ1' s), norm_eq_of_mem_sphere, one_mul]
  · obtain ⟨θ, hθ⟩ := Circle.exp_surjective (d s)
    have h1 := pairTurn_star_mul (hunit s (Circle.exp (θ / 2))) (hunit s (Circle.exp (θ / 2)))
    rw [pairTurn_eq (hQ1' s) (hf' s), mul_assoc, ← hθ, axisTurn_exp (ha1 s), transpose_pairTurn, h1,
      mul_one]

end FurtherProofs.PropertyP
