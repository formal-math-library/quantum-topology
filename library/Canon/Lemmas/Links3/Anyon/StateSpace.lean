import Canon.Lemmas.BraidRep.UnitaryRep
import Canon.Lemmas.TensorCat.CStar.Inner
import Canon.Published3.Category.HomTensorPowRep

/-!
# The unitary representations on the states of anyons

In a unitary braided fusion category the form `f† ≫ g` on the morphisms `X^{⊗n} ⟶ t` with `t` simple
is definite, and the braids act by isometries of it.  Hence the braid group acts by unitary
operators on a Hilbert space of coordinates, which is unique up to unitary equivalence.
-/

namespace Published3.Anyon

open CategoryTheory MonoidalCategory BraidRep TensorCat DaggerCategory

universe v u

/-- A representation that preserves the norm of a Hilbert space in linear coordinates `L` is a
unitary representation there. -/
theorem exists_unitary_rep {G V H : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (r : Representation ℂ G V) (L : H ≃ₗ[ℂ] V)
    (h : ∀ g x, ‖L.symm (r g (L x))‖ = ‖x‖) :
    ∃ ρ : G →* (H ≃ₗᵢ[ℂ] H), ∀ g x, L (ρ g x) = r g (L x) := by
  have hr (g g' : G) (v : V) : r (g * g') v = r g (r g' v) := by
    rw [map_mul]
    rfl
  have h1 (v : V) : r 1 v = v := by
    rw [map_one]
    rfl
  refine ⟨{ toFun g := ⟨⟨⟨⟨fun x => L.symm (r g (L x)), ?_⟩, ?_⟩, fun x => L.symm (r g⁻¹ (L x)), ?_,
    ?_⟩,
      h g⟩, map_one' := ?_, map_mul' := ?_ }, fun g x => L.apply_symm_apply _⟩
  · intro x y
    simp
  · intro c x
    simp
  · intro x
    change L.symm (r g⁻¹ (L (L.symm (r g (L x))))) = x
    rw [L.apply_symm_apply, ← hr, inv_mul_cancel, h1, L.symm_apply_apply]
  · intro x
    change L.symm (r g (L (L.symm (r g⁻¹ (L x))))) = x
    rw [L.apply_symm_apply, ← hr, mul_inv_cancel, h1, L.symm_apply_apply]
  · ext x
    change L.symm (r 1 (L x)) = x
    rw [h1, L.symm_apply_apply]
  · intro g g'
    ext x
    change L.symm (r (g * g') (L x)) = L.symm (r g (L (L.symm (r g' (L x)))))
    rw [L.apply_symm_apply, hr]

section Existence

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [IsFusion ℂ C] [DaggerCategory C]

/-- In a unitary fusion category the squared norms of the morphisms from a simple object to `Y` have
one sign. -/
theorem exists_sign [IsUnitaryFusion C] (t Y : C) [Simple t] :
    ∃ s : ℝ, s ≠ 0 ∧ ∀ f : t ⟶ Y, 0 ≤ s * daggerNormSq f := by
  by_cases h : ∃ f : t ⟶ Y, f ≠ 0
  · obtain ⟨f, hf⟩ := h
    refine ⟨daggerNormSq f, fun h => hf ((daggerNormSq_eq_zero_iff f).1 h), fun g => ?_⟩
    by_cases hg : g = 0
    · rw [hg, daggerNormSq_zero, mul_zero]
    · exact (daggerNormSq_mul_pos hf hg).le
  · push Not at h
    exact ⟨1, one_ne_zero, fun g => by rw [h g, daggerNormSq_zero, mul_zero]⟩

/-- The inner product on the morphisms `Y ⟶ t` to a simple object: a multiple of the form of the
dagger. -/
@[reducible] noncomputable def stateCore [IsUnitaryFusion C] (t Y : C) [Simple t] (s : ℝ)
    (hs : s ≠ 0) (h : ∀ f : t ⟶ Y, 0 ≤ s * daggerNormSq f) :
    InnerProductSpace.Core ℂ (Y ⟶ t) where
  inner f g := s * daggerInner (dagger f) (dagger g)
  conj_inner_symm f g := by
    rw [map_mul, conj_daggerInner, Complex.conj_ofReal]
  re_inner_nonneg f := by
    have h1 := h (dagger f)
    rwa [daggerNormSq, ← Complex.re_ofReal_mul] at h1
  add_left f g k := by
    rw [map_add, daggerInner_add_left, mul_add]
  smul_left f g c := by
    rw [dagger_smul, daggerInner_smul_left]
    ring
  definite f h := by
    have h1 : daggerInner (dagger f) (dagger f) = 0 :=
      (mul_eq_zero.1 h).resolve_left (Complex.ofReal_ne_zero.2 hs)
    have h2 : daggerNormSq (dagger f) = 0 := congrArg Complex.re h1
    exact (dagger_eq_zero_iff f).1 ((daggerNormSq_eq_zero_iff _).1 h2)

/-- **The states of anyons form a unitary representation.**  In a unitary braided fusion category,
for a simple object `t`, the action of `B_n` on `Hom(X^{⊗n}, t)` is carried by linear coordinates to
a unitary representation, for the inner product that is a real multiple of the form of the dagger.
-/
theorem exists_stateSpace [BraidedCategory C] [IsUnitaryBraidedFusion C] (X t : C) [Simple t]
    (n : ℕ) :
    ∃ (ρ : Braid.BraidGroup n →* (EuclideanSpace ℂ (Fin (Module.finrank ℂ (tensorPow X n ⟶ t)))
      ≃ₗᵢ[ℂ]
        EuclideanSpace ℂ (Fin (Module.finrank ℂ (tensorPow X n ⟶ t)))))
      (c : ℝ) (L : EuclideanSpace ℂ (Fin (Module.finrank ℂ (tensorPow X n ⟶ t))) ≃ₗ[ℂ]
        (tensorPow X n ⟶ t)), c ≠ 0 ∧
      (∀ x y, dagger (L x) ≫ L y = ((c : ℂ) * inner ℂ x y) • 𝟙 t) ∧
      ∀ b x, L (ρ b x) = homTensorPowRep ℂ X t n b (L x) := by
  obtain ⟨s, hs, h⟩ := exists_sign t (tensorPow X n)
  let core : InnerProductSpace.Core ℂ (tensorPow X n ⟶ t) := stateCore t (tensorPow X n) s hs h
  let _ : NormedAddCommGroup (tensorPow X n ⟶ t) :=
    @InnerProductSpace.Core.toNormedAddCommGroup ℂ (tensorPow X n ⟶ t) _ _ _ core
  let _ : InnerProductSpace ℂ (tensorPow X n ⟶ t) := InnerProductSpace.ofCore _
  have : Module.Finite ℂ (tensorPow X n ⟶ t) := IsLocallyFinite.finite_hom (k := ℂ) _ t
  have hinner (f g : tensorPow X n ⟶ t) :
      inner ℂ f g = s * daggerInner (dagger f) (dagger g) := rfl
  let e := (stdOrthonormalBasis ℂ (tensorPow X n ⟶ t)).repr
  have hdag (b : Braid.BraidGroup n) (f : tensorPow X n ⟶ t) :
      dagger (homTensorPowRep ℂ X t n b f) = homRep ℂ t X n b (dagger f) := by
    rw [homRep_apply, ← dagger_dagger (rep X n b).hom, dagger_rep_hom, ← dagger_comp]
    rfl
  have hnorm (b : Braid.BraidGroup n) (f : tensorPow X n ⟶ t) :
      inner ℂ (homTensorPowRep ℂ X t n b f) (homTensorPowRep ℂ X t n b f) = inner ℂ f f := by
    rw [hinner, hinner, hdag]
    exact congrArg (fun g => (s : ℂ) * endScalar ℂ g) (homRep_comp_dagger_homRep t X n b _ _)
  obtain ⟨ρ, hρ⟩ := exists_unitary_rep (homTensorPowRep ℂ X t n) e.symm.toLinearEquiv fun b x => by
    change ‖e (homTensorPowRep ℂ X t n b (e.symm x))‖ = ‖x‖
    rw [e.norm_map, ← e.symm.norm_map x, @norm_eq_sqrt_re_inner ℂ, hnorm, ← norm_eq_sqrt_re_inner]
  refine ⟨ρ, s⁻¹, e.symm.toLinearEquiv, inv_ne_zero hs, fun x y => ?_, hρ⟩
  have h1 : inner ℂ x y = s * daggerInner (dagger (e.symm x)) (dagger (e.symm y)) :=
    (e.symm.inner_map_map x y).symm
  rw [h1, ← mul_assoc, Complex.ofReal_inv, inv_mul_cancel₀ (Complex.ofReal_ne_zero.2 hs), one_mul,
    ← comp_dagger_eq_daggerInner_smul, dagger_dagger]
  rfl

end Existence

section Uniqueness

/-- A linear isomorphism that multiplies all squared norms by one real number is a multiple of a
unitary operator. -/
theorem exists_smul_isometry {H H' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] (T : H ≃ₗ[ℂ] H') (r : ℝ)
    (h : ∀ x, ‖T x‖ ^ 2 = r * ‖x‖ ^ 2) : ∃ (a : ℂ) (U : H ≃ₗᵢ[ℂ] H'), ∀ x, U x = a • T x := by
  by_cases hH : ∃ x : H, x ≠ 0
  · obtain ⟨x, hx⟩ := hH
    have hr : 0 < r := by
      have h1 : 0 < ‖T x‖ ^ 2 := pow_pos (norm_pos_iff.2 (T.map_ne_zero_iff.2 hx)) 2
      rw [h x] at h1
      exact pos_of_mul_pos_left h1 (sq_nonneg _)
    have ha : (((√r)⁻¹ : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (inv_ne_zero (Real.sqrt_pos.2 hr).ne')
    refine ⟨_, ⟨T.trans (LinearEquiv.smulOfNeZero ℂ H' _ ha), fun y => ?_⟩, fun y => rfl⟩
    change ‖(((√r)⁻¹ : ℝ) : ℂ) • T y‖ = ‖y‖
    have h2 : ‖T y‖ = √r * ‖y‖ := by
      rw [← Real.sqrt_sq (norm_nonneg (T y)), h y, Real.sqrt_mul hr.le,
        Real.sqrt_sq (norm_nonneg y)]
    rw [norm_smul, h2, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg r)),
      ← mul_assoc, inv_mul_cancel₀ (Real.sqrt_pos.2 hr).ne', one_mul]
  · push Not at hH
    exact ⟨1, ⟨T, fun x => by rw [hH x, map_zero, norm_zero, norm_zero]⟩, fun x =>
      (one_smul ℂ _).symm⟩

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [DaggerCategory C]

/-- Two unitary representations on the states of the same anyons are unitarily equivalent. -/
theorem exists_unitary_equiv {X t : C} {n : ℕ} {H H' : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [NormedAddCommGroup H'] [InnerProductSpace ℂ H']
    {ρ : Braid.BraidGroup n →* (H ≃ₗᵢ[ℂ] H)} {ρ' : Braid.BraidGroup n →* (H' ≃ₗᵢ[ℂ] H')} {c c' : ℝ}
    {L : H ≃ₗ[ℂ] (tensorPow X n ⟶ t)} {L' : H' ≃ₗ[ℂ] (tensorPow X n ⟶ t)} (hc' : c' ≠ 0)
    (hL : ∀ x y, dagger (L x) ≫ L y = ((c : ℂ) * inner ℂ x y) • 𝟙 t)
    (hL' : ∀ x y, dagger (L' x) ≫ L' y = ((c' : ℂ) * inner ℂ x y) • 𝟙 t)
    (hρ : ∀ b x, L (ρ b x) = homTensorPowRep ℂ X t n b (L x))
    (hρ' : ∀ b x, L' (ρ' b x) = homTensorPowRep ℂ X t n b (L' x)) :
    ∃ U : H ≃ₗᵢ[ℂ] H', ∀ b x, U (ρ b x) = ρ' b (U x) := by
  let T : H ≃ₗ[ℂ] H' := L.trans L'.symm
  have hT (x : H) : L' (T x) = L x := L'.apply_symm_apply _
  have h1 (x : H) : ‖T x‖ ^ 2 = c / c' * ‖x‖ ^ 2 := by
    by_cases ht : 𝟙 t = 0
    · have h0 (x : H) : x = 0 := L.map_eq_zero_iff.1 (by
        rw [← Category.comp_id (L x), ht, Limits.comp_zero])
      rw [h0 x, map_zero, norm_zero, norm_zero]
      simp
    · have h2 : ((c' : ℂ) * inner ℂ (T x) (T x)) • 𝟙 t = ((c : ℂ) * inner ℂ x x) • 𝟙 t := by
        rw [← hL', hT, hL]
      have h3 := smul_id_injective ℂ ht h2
      rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h3
      have h4 : c' * ‖T x‖ ^ 2 = c * ‖x‖ ^ 2 :=
        Complex.ofReal_injective (by push_cast; exact h3)
      rw [div_mul_eq_mul_div, ← h4, mul_div_cancel_left₀ _ hc']
  obtain ⟨a, U, hU⟩ := exists_smul_isometry T _ h1
  refine ⟨U, fun b x => ?_⟩
  rw [hU, hU, map_smul]
  refine congrArg (a • ·) (L'.injective ?_)
  rw [hT, hρ, hρ', hT]

end Uniqueness

end Published3.Anyon
