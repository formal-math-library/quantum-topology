/-
Heights on bordisms carried along diffeomorphisms that respect a collar.
-/
import Canon.Lemmas.BorderedFloer.DiagramExistence.Proofs.Height

/-!
# Transport of heights

A diffeomorphism of two bordisms to the empty surface which near the start is the product of the
half line with a diffeomorphism of the starts carries a height with one maximum to another: the
function is composed with the inverse, the field is pushed forward, and the width shrinks to
where both collars correspond.

## Main results

* `FloerTheory.BorderedSides.exists_isTopHeight_map`
-/

open scoped Manifold ContDiff Topology
open Set Function Filter BorderedFloer Canon

noncomputable section

namespace FloerTheory.BorderedSides

variable {M₀ N₀ M N : BordismB.ClosedOrientedManifold 2} {W₀ : BordismB M₀ N₀} {W : BordismB M N}

/-- A diffeomorphism that respects the collars below some width carries a height with one
maximum to a height with one maximum and the same values. -/
theorem exists_isTopHeight_map [IsEmpty N₀.carrier] [IsEmpty N.carrier]
    {f : W₀.carrier → ℝ} {v : ∀ x : W₀.carrier, TangentSpace (𝓡∂ 3) x} {δ low high : ℝ}
    {top : W₀.carrier} (h : IsTopHeight W₀ f v δ low high top)
    (Φ : W₀.carrier ≃ₘ^∞⟮𝓡∂ 3, 𝓡∂ 3⟯ W.carrier)
    (q : M₀.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ M.carrier) {ε : ℝ} (hε : 0 < ε)
    (hΦ : ∀ p : EuclideanHalfSpace 1 × M₀.carrier, p.1.1 0 < ε →
      Φ (W₀.inCollar p) = W.inCollar (p.1, q p.2)) :
    ∃ (v' : ∀ y : W.carrier, TangentSpace (𝓡∂ 3) y) (δ' : ℝ),
      IsTopHeight W (f ∘ Φ.symm) v' δ' low high (Φ top) := by
  have hΦd : ∀ x, MDifferentiableAt (𝓡∂ 3) (𝓡∂ 3) Φ x :=
    fun x => Φ.contMDiff.mdifferentiable (by simp) x
  have hfd : MDifferentiable (𝓡∂ 3) 𝓘(ℝ, ℝ) (f ∘ Φ.symm) :=
    (h.contMDiff.comp Φ.symm.contMDiff).mdifferentiable (by simp)
  have hback : (f ∘ Φ.symm) ∘ Φ = f := funext fun x => congrArg f (Φ.symm_apply_apply x)
  have hcrit : ∀ x, Canon.IsCriticalPoint (𝓡∂ 3) (f ∘ Φ.symm) (Φ x) ↔
      Canon.IsCriticalPoint (𝓡∂ 3) f x := fun x => by
    rw [← MorseTransfer.isCriticalPoint_comp_iff (Φ.isLocalDiffeomorph x)
      (hfd (Φ x)), hback]
  set v' : ∀ y : W.carrier, TangentSpace (𝓡∂ 3) y := Manifold.pushField (𝓡∂ 3) (𝓡∂ 3) Φ v
  have hv' : ∀ x, v' (Φ x) = mfderiv (𝓡∂ 3) (𝓡∂ 3) Φ x (v x) :=
    fun x => Manifold.pushField_apply Φ.injective v x
  have hsub : ∀ {p : EuclideanHalfSpace 1 × M₀.carrier}, p.1.1 0 < min δ ε →
      p.1.1 0 < δ ∧ p.1.1 0 < ε :=
    fun hp => ⟨hp.trans_le (min_le_left _ _), hp.trans_le (min_le_right _ _)⟩
  have hlift : ∀ p : EuclideanHalfSpace 1 × M.carrier, p.1.1 0 < min δ ε →
      ∃ p₀ : EuclideanHalfSpace 1 × M₀.carrier, p₀.1 = p.1 ∧ q p₀.2 = p.2 ∧
        Φ (W₀.inCollar p₀) = W.inCollar p := fun p hp => by
    refine ⟨(p.1, q.symm p.2), rfl, q.apply_symm_apply _, ?_⟩
    rw [hΦ (p.1, q.symm p.2) (hsub (p := (p.1, q.symm p.2)) hp).2, q.apply_symm_apply]
  refine ⟨v', min δ ε, lt_min h.pos hε, h.contMDiff.comp Φ.symm.contMDiff, ?_, ?_, ?_, ?_,
    (min_le_left _ _).trans_lt h.lt_low, h.low_lt, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← contMDiffOn_univ, ← Φ.surjective.range_eq, ← image_univ]
    exact Manifold.contMDiffOn_pushField Φ.injective Φ.isLocalDiffeomorph isOpen_univ
      h.contMDiff_field.contMDiffOn
  · intro p hp
    obtain ⟨p₀, h1, -, h3⟩ := hlift p hp
    rw [← h3, comp_apply, Φ.symm_apply_apply, h.inCollar p₀ (h1 ▸ (hsub (p := p₀) (h1 ▸ hp)).1),
      h1]
  · intro p hp
    obtain ⟨p₀, h1, h2, h3⟩ := hlift p hp
    have hp₀ := hsub (p := p₀) (h1 ▸ hp)
    have he : Φ ∘ W₀.inCollar =ᶠ[𝓝 p₀] W.inCollar ∘ Prod.map id q := by
      filter_upwards [(isOpen_lt (Manifold.continuous_halfLineCoord.comp continuous_fst)
        continuous_const).mem_nhds (show p₀.1.1 0 < ε from hp₀.2)] with p' hp'
      exact hΦ p' hp'
    have hin : MDifferentiableAt ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ 3) W.inCollar (Prod.map id q p₀) :=
      (W.isLocalDiffeomorph_inCollar _).contMDiffAt.mdifferentiableAt (by simp)
    have hprod := ((hasMFDerivAt_id (I := 𝓡∂ 1)) p₀.1).prodMap
      ((q.contMDiff.mdifferentiable (by simp) p₀.2).hasMFDerivAt)
    have hpq : Prod.map id q p₀ = p := Prod.ext h1 h2
    rw [← h3, hv', h.field_inCollar p₀ hp₀.1]
    have hcomp := mfderiv_comp_apply p₀ (hΦd _)
      ((W₀.isLocalDiffeomorph_inCollar p₀).contMDiffAt.mdifferentiableAt (by simp))
      ((EuclideanSpace.single 0 1, 0) : TangentSpace ((𝓡∂ 1).prod (𝓡 2)) p₀)
    refine hcomp.symm.trans ?_
    rw [he.mfderiv_eq]
    refine (mfderiv_comp_apply p₀ hin hprod.mdifferentiableAt _).trans ?_
    subst hpq
    refine congrArg (mfderiv ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ 3) W.inCollar (Prod.map id q p₀)) ?_
    rw [hprod.mfderiv]
    refine Prod.ext ?_ ?_
    · show mfderiv (𝓡∂ 1) (𝓡∂ 1) id p₀.1 (EuclideanSpace.single 0 1) = EuclideanSpace.single 0 1
      rw [mfderiv_id]
      rfl
    · exact map_zero (mfderiv (𝓡 2) (𝓡 2) q p₀.2)
  · intro y hy
    obtain ⟨x, rfl⟩ : ∃ x, Φ x = y := ⟨_, Φ.apply_symm_apply y⟩
    rw [comp_apply, Φ.symm_apply_apply]
    by_cases hx : x ∈ W₀.inCollar '' {p | p.1.1 0 < δ}
    · obtain ⟨p, hp, rfl⟩ := hx
      rw [h.inCollar p hp]
      refine not_lt.1 fun hlt => hy ⟨(p.1, q p.2), hlt, ?_⟩
      exact (hΦ p (hsub hlt).2).symm
    · exact (min_le_left _ _).trans (h.le_of_notMem x hx)
  · simpa using h.high_lt
  · simpa using h.top_lt_one
  · intro y hy
    obtain ⟨x, rfl⟩ : ∃ x, Φ x = y := ⟨_, Φ.apply_symm_apply y⟩
    simpa using h.lt_top x fun e => hy (congrArg Φ e)
  · exact (hcrit top).2 h.critical_top
  · intro y hy
    obtain ⟨x, rfl⟩ : ∃ x, Φ x = y := ⟨_, Φ.apply_symm_apply y⟩
    have hx := h.mfderiv_pos x fun hc => hy ((hcrit x).2 hc)
    rw [← hback, mfderiv_comp_apply x (hfd _) (hΦd x)] at hx
    rw [hv']
    exact hx
  · intro y hy
    obtain ⟨x, rfl⟩ : ∃ x, Φ x = y := ⟨_, Φ.apply_symm_apply y⟩
    obtain ⟨hint, hδx, i, hi, φ, hxφ, hφ0, hφs, hφs', hread⟩ := h.critical x ((hcrit x).1 hy)
    refine ⟨((Φ.isLocalDiffeomorph x).isInteriorPoint_iff (by simp)).1 hint,
      by simpa using (min_le_left δ ε).trans_lt hδx, i, by simpa using hi,
      Φ.symm.toHomeomorph.transOpenPartialHomeomorph φ, ?_, ?_, ?_, ?_, ?_⟩
    · show Φ.symm (Φ x) ∈ φ.source
      rwa [Φ.symm_apply_apply]
    · show φ (Φ.symm (Φ x)) = 0
      rwa [Φ.symm_apply_apply]
    · exact hφs.comp Φ.symm.contMDiff.contMDiffOn fun _ hz => hz
    · exact Φ.contMDiff.comp_contMDiffOn hφs'
    · intro z hz
      obtain ⟨w, rfl⟩ : ∃ w, Φ w = z := ⟨_, Φ.apply_symm_apply z⟩
      have hw : w ∈ φ.source := by
        have hw' : Φ.symm (Φ w) ∈ φ.source := hz
        rwa [Φ.symm_apply_apply] at hw'
      have hval : Φ.symm.toHomeomorph.transOpenPartialHomeomorph φ (Φ w) = φ w :=
        congrArg φ (Φ.symm_apply_apply w)
      refine ⟨?_, fun l => ?_⟩
      · rw [comp_apply, comp_apply, Φ.symm_apply_apply, Φ.symm_apply_apply, hval]
        exact (hread w hw).1
      · have hg : MDifferentiableAt (𝓡∂ 3) (𝓡 3) (φ ∘ Φ.symm) (Φ w) := by
          refine MDifferentiableAt.comp (Φ w) ?_ (Φ.symm.contMDiff.mdifferentiable (by simp) _)
          rw [Φ.symm_apply_apply]
          exact (hφs.contMDiffAt (φ.open_source.mem_nhds hw)).mdifferentiableAt (by simp)
        rw [hval, ← (hread w hw).2 l]
        show (show EuclideanSpace ℝ (Fin 3) from
            mfderiv (𝓡∂ 3) (𝓡 3) (φ ∘ Φ.symm) (Φ w) (v' (Φ w))) l =
          (show EuclideanSpace ℝ (Fin 3) from mfderiv (𝓡∂ 3) (𝓡 3) φ w (v w)) l
        rw [hv', ← mfderiv_comp_apply w hg (hΦd w),
          show (φ ∘ Φ.symm) ∘ Φ = φ from funext fun u => congrArg φ (Φ.symm_apply_apply u)]

end FloerTheory.BorderedSides

end
