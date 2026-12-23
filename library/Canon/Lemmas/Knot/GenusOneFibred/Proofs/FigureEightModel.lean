/-
The group of the figure-eight knot as the mapping torus group of its monodromy.
-/
import Canon.Lemmas.APolynomial.Knot
import Canon.Lemmas.Braid.ClosedBraid.FigureEight
import Canon.Lemmas.Braid.ClosedBraid.WellDefined
import Canon.Lemmas.Braid.FigureEightConjugator
import Canon.Lemmas.Knot.FigureEightPeripheral
import Canon.Lemmas.Knot.GenusOneFibred.Proofs.MonodromyClasses
import Canon.Lemmas.Knot.PeripheralPairInvariance

/-!
# The figure-eight knot has the figure-eight monodromy

With `φ a = a b a`, `φ b = b a` and stable letter `t`, the assignment `x₀ ↦ t`, `x₁ ↦ a b a t`,
`x₂ ↦ a t` respects the Artin relators of `σ₀ σ₁⁻¹ σ₀ σ₁⁻¹`; `t ↦ x₀`, `a ↦ x₂ x₀⁻¹`,
`b ↦ x₀ x₂⁻¹ x₁ x₂⁻¹` is inverse to it, and the longitude word goes to the commutator of the
generators.

## Main results

* `Knot.GenusOneFibred.exists_mulEquiv_artinGroup`: the isomorphism of the groups.
* `Knot.GenusOneFibred.exists_mulEquiv_figureEight`: the group of the figure-eight knot with its
  peripheral subgroup.
-/

open scoped Manifold
open Metric

namespace Knot.GenusOneFibred

open SemidirectProduct

/-- The figure-eight monodromy on the generators. -/
theorem figureEightMonodromy_of (i : Fin 2) : figureEightMonodromy (FreeGroup.of i) =
    ![FreeGroup.of 0 * FreeGroup.of 1 * FreeGroup.of 0, FreeGroup.of 1 * FreeGroup.of 0] i := by
  simp only [figureEightMonodromy, _root_.map_mul, _root_.map_inv, twistAction_zero,
    twistAction_one, MulAut.mul_apply]
  revert i
  decide

/-- The group of the figure-eight braid is the mapping torus group of the figure-eight monodromy,
the first generator being the stable letter and the longitude the commutator. -/
theorem exists_mulEquiv_artinGroup :
    ∃ e : PresentedGroup (Set.range (Braid.artinRelator Braid.figureEightWord)) ≃*
        MappingTorusGroup figureEightMonodromy,
      e (PresentedGroup.of 0) = stableLetter _ ∧
        e Braid.figureEightLongitude = inl boundaryWord := by
  set P := PresentedGroup (Set.range (Braid.artinRelator Braid.figureEightWord))
  set φ := figureEightMonodromy
  set t := stableLetter φ
  set a : MappingTorusGroup φ := inl (FreeGroup.of 0)
  set b : MappingTorusGroup φ := inl (FreeGroup.of 1)
  have ha : t * a * t⁻¹ = a * b * a := by
    rw [stableLetter_conj, figureEightMonodromy_of]
    simp [a, b]
  have hb : t * b * t⁻¹ = b * a := by
    rw [stableLetter_conj, figureEightMonodromy_of]
    simp [a, b]
  -- the images of the generators respect the relators
  let g : Fin 3 → MappingTorusGroup φ := ![t, a * b * a * t, a * t]
  have hg : ∀ r ∈ Set.range (Braid.artinRelator Braid.figureEightWord),
      FreeGroup.lift g r = 1 := by
    rintro _ ⟨k, rfl⟩
    have hat : t * a = a * b * a * t := mul_inv_eq_iff_eq_mul.1 ha
    have hbt : t * b = b * a * t := mul_inv_eq_iff_eq_mul.1 hb
    have hU0 : t * (a * t) * t⁻¹ * (a * t)⁻¹ = a * b := by
      rw [show t * (a * t) * t⁻¹ * (a * t)⁻¹ = (t * a) * t⁻¹ * a⁻¹ by group, hat]
      group
    have hU2 : (a * t)⁻¹ * (a * b * a * t)⁻¹ * (a * t) = b⁻¹ * t⁻¹ := by
      rw [← hat]
      have : (a * t)⁻¹ * (t * a)⁻¹ * (a * t) = (t * a * a * t)⁻¹ * (a * t) := by group
      rw [this, inv_mul_eq_iff_eq_mul]
      calc a * t = a * (t * b) * b⁻¹ := by group
        _ = a * (b * a * t) * b⁻¹ := by rw [hbt]
        _ = a * b * a * t * b⁻¹ := by group
        _ = t * a * b⁻¹ := by rw [← hat]
        _ = t * a * a * t * (b⁻¹ * t⁻¹) := by
          rw [show t * a * a * t * (b⁻¹ * t⁻¹) = t * a * (a * t * b⁻¹ * t⁻¹) by group,
            show a * t * b⁻¹ * t⁻¹ = a * (t * b * t⁻¹)⁻¹ by group, hb]
          group
    have himg : FreeGroup.lift g (Braid.artinWordEquiv Braid.figureEightWord (FreeGroup.of k)) =
        g k := by
      rw [Braid.artinWordEquiv_figureEightWord_of]
      match k with
      | 0 =>
        rw [show Braid.strandPerm Braid.figureEightWord (0 : Fin 3) = 1 by decide]
        simp [Braid.figureEightConjugator, g, -mul_inv_rev]
        rw [hU0, ← hat]
        have hk : a * b * t = t * (a * b * a⁻¹) :=
          calc a * b * t = a * b * a * (b * a) * (a * b * a)⁻¹ * t := by group
            _ = t * a * t⁻¹ * (t * b * t⁻¹) * (t * a * t⁻¹)⁻¹ * t := by rw [ha, hb]
            _ = t * (a * b * a⁻¹) := by group
        calc a * b * (t * a) * (a * b)⁻¹ = a * b * t * a * (a * b)⁻¹ := by group
          _ = t * (a * b * a⁻¹) * a * (a * b)⁻¹ := by rw [hk]
          _ = t := by group
      | 1 =>
        rw [show Braid.strandPerm Braid.figureEightWord (1 : Fin 3) = 2 by decide]
        simp [Braid.figureEightConjugator, g, -mul_inv_rev]
        rw [← hat]
        group
      | 2 =>
        rw [show Braid.strandPerm Braid.figureEightWord (2 : Fin 3) = 0 by decide]
        simp [Braid.figureEightConjugator, g, -mul_inv_rev]
        rw [hU2]
        calc b⁻¹ * t⁻¹ * t * (b⁻¹ * t⁻¹)⁻¹ = b⁻¹ * (t * b) := by group
          _ = a * t := by rw [hbt]; group
    simp [Braid.artinRelator, himg]
  let Φ : P →* MappingTorusGroup φ := PresentedGroup.toGroup hg
  have hΦ : ∀ k, Φ (PresentedGroup.of k) = g k := fun k => PresentedGroup.toGroup.of hg
  -- the inverse
  let x : Fin 3 → P := PresentedGroup.of
  have hrel : ∀ k, PresentedGroup.mk _ (Braid.artinWordEquiv Braid.figureEightWord
      (FreeGroup.of k)) = x k := fun k => by
    have h : PresentedGroup.mk (Set.range (Braid.artinRelator Braid.figureEightWord))
        (Braid.artinRelator Braid.figureEightWord k) = 1 :=
      PresentedGroup.one_of_mem ⟨k, rfl⟩
    rw [Braid.artinRelator, _root_.map_mul, _root_.map_inv, inv_mul_eq_one] at h
    exact h.symm
  have h1 : x 0 * x 2 * (x 0)⁻¹ = x 1 := by
    have h := hrel 1
    simp only [Braid.artinWordEquiv_figureEightWord_of, Braid.figureEightConjugator,
      show Braid.strandPerm Braid.figureEightWord (1 : Fin 3) = 2 by decide] at h
    simp only [_root_.map_mul, _root_.map_inv, Matrix.cons_val] at h
    exact h
  have h2 : (x 2)⁻¹ * (x 1)⁻¹ * x 2 * x 0 * ((x 2)⁻¹ * (x 1)⁻¹ * x 2)⁻¹ = x 2 := by
    have h := hrel 2
    simp only [Braid.artinWordEquiv_figureEightWord_of, Braid.figureEightConjugator,
      show Braid.strandPerm Braid.figureEightWord (2 : Fin 3) = 0 by decide] at h
    simp only [_root_.map_mul, _root_.map_inv, Matrix.cons_val] at h
    exact h
  have h0 : x 0 = (x 2)⁻¹ * x 1 * x 2 * (x 1)⁻¹ * x 2 := by
    generalize x 0 = p, x 1 = q, x 2 = r at h2 ⊢
    calc p = (r⁻¹ * q * r) * (r⁻¹ * q⁻¹ * r * p * (r⁻¹ * q⁻¹ * r)⁻¹) * (r⁻¹ * q⁻¹ * r) := by group
      _ = _ := by rw [h2]; group
  let f : FreeGroup (Fin 2) →* P :=
    FreeGroup.lift ![x 2 * (x 0)⁻¹, x 0 * (x 2)⁻¹ * x 1 * (x 2)⁻¹]
  obtain ⟨Ψ, hΨ, hΨt⟩ := exists_monoidHom (φ := φ) f (x 0) fun y => by
    have : (MulAut.conj (x 0)).toMonoidHom.comp f = f.comp φ.toMonoidHom := by
      refine FreeGroup.ext_hom _ _ fun i => ?_
      show x 0 * f (FreeGroup.of i) * (x 0)⁻¹ = f (φ (FreeGroup.of i))
      rw [figureEightMonodromy_of]
      generalize hp : x 0 = p, hq : x 1 = q, hr : x 2 = r at h0 h1
      fin_cases i <;> simp [f, hp, hq, hr, -mul_inv_rev]
      · subst h1
        group
      · calc p * (p * r⁻¹ * q * r⁻¹)
            = p * ((r⁻¹ * q * r * q⁻¹ * r) * r⁻¹ * q * r⁻¹) := by rw [← h0]
          _ = _ := by group
    exact DFunLike.congr_fun this y
  have hΨΦ : Ψ.comp Φ = MonoidHom.id P := PresentedGroup.ext fun k => by
    rw [MonoidHom.comp_apply, hΦ]
    fin_cases k <;> simp [g, t, a, b, hΨ, hΨt, f, x, -mul_inv_rev]
    all_goals first
      | rfl
      | (group; rfl)
  have hΦΨ : Φ.comp Ψ = MonoidHom.id _ := by
    refine SemidirectProduct.hom_ext (FreeGroup.ext_hom _ _ fun i => ?_) (MonoidHom.ext_mint ?_)
    · show Φ (Ψ (inl (FreeGroup.of i))) = inl (FreeGroup.of i)
      rw [hΨ]
      fin_cases i <;> simp [f, x, hΦ, g, a, b, -mul_inv_rev]
      group
    · show Φ (Ψ (stableLetter φ)) = stableLetter φ
      rw [hΨt, hΦ]
      rfl
  refine ⟨MonoidHom.toMulEquiv Φ Ψ hΨΦ hΦΨ, hΦ 0, ?_⟩
  show Φ Braid.figureEightLongitude = _
  simp [Braid.figureEightLongitude, hΦ, g, -mul_inv_rev, boundaryWord]
  have hat : t * a = a * b * a * t := mul_inv_eq_iff_eq_mul.1 ha
  rw [← hat]
  calc t * (a * t) * t⁻¹ * (a * t)⁻¹ * t * (a * t)⁻¹ * (t * a)⁻¹ * (a * t)
      = (t * a * t⁻¹) * a⁻¹ * a⁻¹ * a⁻¹ * t⁻¹ * a * t := by group
    _ = a * b * a⁻¹ * b⁻¹ := by
      rw [ha]
      have : t⁻¹ * a * t = a * b⁻¹ := by
        calc t⁻¹ * a * t = t⁻¹ * (a * b * a * (b * a)⁻¹) * t := by group
          _ = t⁻¹ * ((t * a * t⁻¹) * (t * b * t⁻¹)⁻¹) * t := by rw [ha, hb]
          _ = a * b⁻¹ := by group
      rw [mul_assoc _ t⁻¹, mul_assoc _ (t⁻¹ * a), this]
      group

/-- **The group of the figure-eight knot with its peripheral subgroup** is the mapping torus group
of the figure-eight monodromy. -/
theorem exists_mulEquiv_figureEight :
    ∃ (x : figureEight.toSphere.complement)
      (μ ℓ : FundamentalGroup figureEight.toSphere.complement x)
      (e : MappingTorusGroup figureEightMonodromy ≃*
        FundamentalGroup figureEight.toSphere.complement x),
      IsPeripheralPair figureEight.toSphere μ ℓ ∧
        (peripheral figureEightMonodromy).map e.toMonoidHom = Subgroup.closure {μ, ℓ} := by
  obtain ⟨w, L', hw, hL', hiso⟩ := Braid.ClosedBraid.isClosure_figureEight
  obtain ⟨L, hL, hiso'⟩ := hL'.exists_isotopic_of_mk_eq (w' := Braid.figureEightWord)
    (hw.trans Braid.ClosedBraid.mk_figureEightWord.symm)
  obtain ⟨x', μ', ℓ', Θ, hp', hμ, hℓ⟩ := hL.exists_isPeripheralPair_figureEight
  obtain ⟨x, μ, ℓ, hp⟩ := exists_basePoint_isPeripheralPair figureEight.toSphere
  obtain ⟨e, he1, he2⟩ :=
    (hiso'.symm.trans hiso).toSphere.symm.exists_mulEquiv_of_isPeripheralPair hp hp'
  obtain ⟨j, hj0, hjl⟩ := exists_mulEquiv_artinGroup
  set k := (e.trans Θ).trans j
  have hkμ : k μ = stableLetter _ ∨ k μ = (stableLetter _)⁻¹ := by
    show j (Θ (e μ)) = _ ∨ _
    rw [he1]
    rcases hμ with h | h <;> simp [k, h, hj0, he1]
  have hkℓ : k ℓ = inl boundaryWord ∨ k ℓ = (inl boundaryWord)⁻¹ := by
    show j (Θ (e ℓ)) = _ ∨ _
    rw [he2]
    rcases hℓ with h | h <;> simp [k, h, hjl, he2]
  have h1 : (Subgroup.closure {μ, ℓ}).map k.toMonoidHom = peripheral figureEightMonodromy := by
    rw [MonoidHom.map_closure, Set.image_pair]
    show Subgroup.closure {k μ, k ℓ} = _
    rw [peripheral, Set.pair_comm (inl boundaryWord)]
    rcases hkμ with h | h <;> rcases hkℓ with h' | h' <;> rw [h, h'] <;>
      refine le_antisymm ((Subgroup.closure_le _).2 ?_) ((Subgroup.closure_le _).2 ?_) <;>
      rintro z (rfl | rfl)
    all_goals first
      | exact Subgroup.subset_closure (Or.inl rfl)
      | exact Subgroup.subset_closure (Or.inr rfl)
      | exact inv_mem (Subgroup.subset_closure (Or.inl rfl))
      | exact inv_mem (Subgroup.subset_closure (Or.inr rfl))
      | exact inv_mem_iff.1 (Subgroup.subset_closure (Or.inl rfl))
      | exact inv_mem_iff.1 (Subgroup.subset_closure (Or.inr rfl))
  refine ⟨x, μ, ℓ, k.symm, hp, ?_⟩
  rw [← h1, Subgroup.map_map]
  convert Subgroup.map_id (Subgroup.closure ({μ, ℓ} : Set _))
  exact MonoidHom.ext k.symm_apply_apply

end Knot.GenusOneFibred
