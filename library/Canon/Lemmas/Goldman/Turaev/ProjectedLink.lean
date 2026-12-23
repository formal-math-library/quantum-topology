import Canon.Lemmas.Goldman.Turaev.ModX

/-!
# Links that represent given curves of a surface

Every finite family of curves of a surface `F` is represented by a framed oriented link of `F × ℝ`.
In the skein algebra of `F × ℝ` over `ℚ⟦h⟧`, at parameters that specialise to `1`, `0` and a number
`N` for `h = 0`, the link is determined by the curves modulo `h`, and it determines them up to their
order and free homotopy.

## Main results

* `Homfly.isLinkWithProjection_iff`: an element of the skein algebra represents given curves exactly
  when it is the class of a link whose projected components have their free homotopy classes.
* `Homfly.exists_isLinkWithProjection`: links that represent given curves exist.
* `Homfly.IsLinkWithProjection.exists_sub_eq_smul_iff`: two links are equal modulo `h` exactly when
  they represent the same curves.
-/

open Skein Goldman
open scoped Manifold ContDiff

namespace Homfly

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F]
  [T2Space F] [ChartedSpace H F] [IsManifold I ∞ F] {o : Manifold.Orientation I F}

omit [T2Space F] in
/-- An element of the skein algebra represents the curves `c i` exactly when it is the class of a
link whose components project to loops in the free homotopy classes of the curves. -/
theorem isLinkWithProjection_iff {R : Type*} [CommRing R] {a z δ : R}
    {x : FramedSkein (thickenedOrientation o) a z δ} {n : ℕ} {c : Fin n → C(Circle, F)} :
    IsLinkWithProjection o a z δ x c ↔
      ∃ (b : Fin n → ℝ × ℝ → F × ℝ) (hb : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) b),
        (∀ i, FreeLoopClass.mk (ContinuousMap.fst.comp (hb.coreLoop i)) =
          FreeLoopClass.mk (c i)) ∧ x = linkClass o a z δ b hb := by
  constructor
  · rintro ⟨b, hb, γ, hγ, hγc, rfl⟩
    refine ⟨b, hb, fun i => ?_, rfl⟩
    have : ContinuousMap.fst.comp (hb.coreLoop i) = γ i := by
      ext w
      obtain ⟨s, rfl⟩ := Circle.exists_exp_two_pi_mul w
      simp [IsBandFamily.coreLoop_exp, hγ]
    exact this ▸ Quotient.sound (hγc i)
  · rintro ⟨b, hb, h, rfl⟩
    exact ⟨b, hb, fun i => ContinuousMap.fst.comp (hb.coreLoop i),
      fun i s => congrArg Prod.fst (hb.coreLoop_exp i s), fun i => Quotient.exact (h i), rfl⟩

/-- Every finite family of curves of a surface is represented by a link of the thickened surface. -/
theorem exists_isLinkWithProjection {R : Type*} [CommRing R] (a z δ : R)
    (hE : Module.finrank ℝ E = 2) {n : ℕ} (c : Fin n → C(Circle, F)) :
    ∃ x, IsLinkWithProjection o a z δ x c := by
  obtain ⟨b, hb, h⟩ := exists_link_over (I := I) hE n c
  exact ⟨_, isLinkWithProjection_iff.2 ⟨b, hb, h, rfl⟩⟩

/-- Families of variables with the same product agree up to their order. -/
private theorem exists_equiv_of_prod_X_eq {σ : Type*} {n m : ℕ} {v : Fin n → σ} {w : Fin m → σ}
    (h : ∏ i, (MvPolynomial.X (v i) : MvPolynomial σ ℚ) = ∏ j, MvPolynomial.X (w j)) :
    ∃ e : Fin n ≃ Fin m, ∀ i, v i = w (e i) := by
  classical
  have h₁ : ∑ i, Finsupp.single (v i) 1 = ∑ j, Finsupp.single (w j) 1 :=
    MvPolynomial.monomial_left_injective (R := ℚ) one_ne_zero <|
      (MvPolynomial.monomial_sum_one ..).trans (h.trans (MvPolynomial.monomial_sum_one ..).symm)
  have h₂ (q : σ) : Fintype.card {i // v i = q} = Fintype.card {j // w j = q} := by
    simpa [Finsupp.finsetSum_apply, Finsupp.single_apply, Fintype.card_subtype] using
      DFunLike.congr_fun h₁ q
  exact ⟨.ofFiberEquiv fun q => Fintype.equivOfCardEq (h₂ q),
    fun i => (Equiv.ofFiberEquiv_map (fun q => Fintype.equivOfCardEq (h₂ q)) i).symm⟩

/-- **Links and curves.** Let the parameters specialise to `1`, `0` and `N` for `h = 0`. Two links
that represent curves of a surface, none of them null-homotopic, have the same class modulo `h`
exactly when the curves are the same, up to their order and free homotopy. -/
theorem IsLinkWithProjection.exists_sub_eq_smul_iff {a δ : PowerSeries ℚ} {N : ℕ}
    (hE : Module.finrank ℝ E = 2) (ha : PowerSeries.constantCoeff a = 1)
    (hδ : PowerSeries.constantCoeff δ = (N : ℚ)) {n m : ℕ}
    {x y : FramedSkein (thickenedOrientation o) a PowerSeries.X δ} {c : Fin n → C(Circle, F)}
    {d : Fin m → C(Circle, F)} (hx : IsLinkWithProjection o a PowerSeries.X δ x c)
    (hy : IsLinkWithProjection o a PowerSeries.X δ y d)
    (hc : ∀ i p, ¬ (c i).Homotopic (.const Circle p))
    (hd : ∀ i p, ¬ (d i).Homotopic (.const Circle p)) :
    (∃ u, x - y = (PowerSeries.X : PowerSeries ℚ) • u) ↔
      ∃ σ : Fin n ≃ Fin m, ∀ i, (c i).Homotopic (d (σ i)) := by
  constructor
  · rintro ⟨u, hu⟩
    obtain ⟨Φ, hΦ, hΦ'⟩ := exists_loopHom o N a PowerSeries.X δ ha (by simp) hδ
    have h₁ : Φ x = Φ y := by
      rw [← sub_eq_zero, ← map_sub, hu, Algebra.smul_def, map_mul, hΦ]
      simp
    have hc' (i) : ¬ (FreeLoopClass.mk (c i)).IsTrivial := fun ⟨p, hp⟩ => hc i p (Quotient.exact hp)
    have hd' (i) : ¬ (FreeLoopClass.mk (d i)).IsTrivial := fun ⟨p, hp⟩ => hd i p (Quotient.exact hp)
    rw [projectedClasses_of_isLinkWithProjection o N hΦ' hx,
      projectedClasses_of_isLinkWithProjection o N hΦ' hy] at h₁
    simp only [loopValue, dif_neg (hc' _), dif_neg (hd' _)] at h₁
    obtain ⟨σ, hσ⟩ := exists_equiv_of_prod_X_eq h₁
    exact ⟨σ, fun i => Quotient.exact (congrArg Subtype.val (hσ i))⟩
  · rintro ⟨σ, hσ⟩
    obtain ⟨b, hb, h, rfl⟩ := isLinkWithProjection_iff.1 hx
    obtain ⟨b', hb', h', rfl⟩ := isLinkWithProjection_iff.1 hy
    obtain ⟨u, hu⟩ := mem_xMultiples.1 (mk_sub_mk_mem_xMultiples (o := o) (δ := δ) hE ha hb hb' σ
      fun i => (h i).trans ((Quotient.sound (hσ i)).trans (h' (σ i)).symm))
    exact ⟨u, hu.symm⟩

end Homfly
