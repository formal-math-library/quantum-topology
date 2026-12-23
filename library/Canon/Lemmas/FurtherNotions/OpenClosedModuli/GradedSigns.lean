/-
Composition of chains on the moduli spaces of surfaces with the signs of graded lines.
-/
import Canon.Lemmas.FurtherNotions.OpenClosedModuli.Laws

/-!
# Composition with the signs of graded lines

The two factors of the determinant line of a composite surface can be multiplied in the other order.
If the lines of surfaces of Euler characteristic `k` count as `m * k` factors each, this changes the
composition of chains by the sign of an exchange of these factors.  The rescaling of chains by the
sign of the opposite order of all factors takes one composition to the other.

## Main definitions

* `FurtherNotions.OpenClosedModuli.GradedSigns.turn`: the rescaling.
* `FurtherNotions.OpenClosedModuli.GradedSigns.gradedComp`: the composition with signs.

## Main results

* `FurtherNotions.OpenClosedModuli.GradedSigns.isProductMap_iff`: the composition with signs is the only
  product for gluing with signs.
* `FurtherNotions.OpenClosedModuli.GradedSigns.comp_turn_eq`: the rescaling changes the composition by
  signs.
-/

open ChainFactorization StatementNotions.OpenModuli

universe u

noncomputable section

namespace FurtherNotions.OpenClosedModuli.GradedSigns

variable {K : Type u} [CommRing K] {d e e' : ℤ} {n : ℕ} {L : Type u}
  {α β γ δ : OpenClosedBoundary L} (m : ℤ)

section Signs

variable (K)

/-- The sign of an exchange of `m * k` and `m * l` factors. -/
def exchangeSign (k l : ℤ) : K := ((m * k * (m * l)).negOnePow : ℤ)

/-- The sign of the opposite order of `m * k` factors. -/
def turnSign (k : ℤ) : K := ((m * k * (m * k - 1) / 2).negOnePow : ℤ)

variable {K}

theorem cast_mul_self (u : ℤˣ) : ((u : ℤ) : K) * ((u : ℤ) : K) = 1 := by
  rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]

theorem turnSign_add (k l : ℤ) :
    turnSign K m (k + l) = exchangeSign K m k l * (turnSign K m k * turnSign K m l) := by
  obtain ⟨a, ha⟩ := (Int.even_mul_pred_self (m * k)).two_dvd
  obtain ⟨b, hb⟩ := (Int.even_mul_pred_self (m * l)).two_dvd
  rw [turnSign, turnSign, turnSign, exchangeSign, ha, hb,
    show m * (k + l) * (m * (k + l) - 1) = 2 * (m * k * (m * l) + (a + b)) by
      linear_combination ha + hb]
  simp [Int.negOnePow_add]

end Signs

theorem chainRelations_le_ker : chainRelations (det K d α β) ≤
    LinearMap.ker (Finsupp.linearCombination K fun x : Σ n e, TwistedSimplex (det K d α β) n e =>
      turnSign K m x.2.2.1.degree • surfaceChain x.2.2) := by
  refine Submodule.span_le.2 ?_
  rintro _ ((⟨n, e, x, y, h, rfl⟩ | ⟨n, e, i, x, rfl⟩) | ⟨n, e, X, s, t, r, rfl⟩)
  · have hd := ModuliSimplex.degree_eq h.choose
    have hd : x.1.degree = y.1.degree := hd
    simp [SurfaceChains.surfaceChain_eq_of_isIso h, hd]
  · simp [SurfaceChains.surfaceChain_degenerate i x]
  · simp [SurfaceChains.surfaceChain_smul_add, smul_comm r]

/-- The factors of the determinant lines in the opposite order. -/
def turn : SurfaceChains (det K d α β) →ₗ[K] SurfaceChains (det K d α β) :=
  SurfaceChains.lift _ (chainRelations_le_ker m)

theorem turn_surfaceChain (x : TwistedSimplex (det K d α β) n e) :
    turn m (surfaceChain x) = turnSign K m x.1.degree • surfaceChain x :=
  SurfaceChains.lift_surfaceChain _ x

theorem turn_turn (f : SurfaceChains (det K d α β)) : turn m (turn m f) = f :=
  LinearMap.congr_fun (f := turn m ∘ₗ turn m) (g := .id) (SurfaceChains.hom_ext fun {n e} x => by
    rw [LinearMap.comp_apply, turn_surfaceChain, map_smul, turn_surfaceChain, smul_smul, turnSign,
      cast_mul_self, one_smul, LinearMap.id_apply]) f

theorem turn_thin (e : BoundaryIso α β) : turn m (thin K d e) = thin K d e := by
  obtain ⟨x, hx, h⟩ := (existsUnique_isThin K d e).choose_spec.1
  have h : surfaceChain x = thin K d e := h
  have hx := (isThin_iff.1 hx).1
  have hd := OrientedFamily.IsThin.degree_eq (x := ⟨x.1, _⟩)
    ⟨hx, (PairOrientation.exists_isOne (OrientedFamily.forall_mem_outgoingEnds hx)).choose_spec⟩
  have hd : x.1.degree = 0 := hd
  rw [← h, turn_surfaceChain, hd]
  simp [turnSign]

theorem degree_eq_of_isComposite {X : OpenClosedFamily α β n} {Y : OpenClosedFamily β γ n}
    {Z : OpenClosedFamily α γ n} {i j} (h : OpenClosedFamily.IsComposite X Y Z i j) :
    Z.degree = Y.degree + X.degree := by
  rw [degree_eq_eulerChar, degree_eq_eulerChar, degree_eq_eulerChar,
    (isPairGluing_composite h).eulerChar_eq, add_comm]

section Products

variable {R R' : ∀ {n : ℕ} {e e' : ℤ}, TwistedSimplex (det K d β γ) n e →
  TwistedSimplex (det K d α β) n e' → TwistedSimplex (det K d α γ) n (e + e') → Prop}

/-- Products for a way of gluing from those for one that differs from it by signs. -/
theorem isProductMap_turn
    (h : ∀ {n : ℕ} {e e' : ℤ} {y : TwistedSimplex (det K d β γ) n e}
      {x : TwistedSimplex (det K d α β) n e'} {z : TwistedSimplex (det K d α γ) n (e + e')},
      R y x z → z.1.degree = y.1.degree + x.1.degree ∧
        R' y x ⟨z.1, exchangeSign K m y.1.degree x.1.degree • z.2⟩)
    {f : SurfaceChains (det K d β γ) →ₗ[K] SurfaceChains (det K d α β) →ₗ[K]
      SurfaceChains (det K d α γ)} (hf : IsProductMap R' f) :
    IsProductMap R ((f.compl₁₂ (turn m) (turn m)).compr₂ (turn m)) := fun {p q e e'} y x z hz => by
  have hd {m k : ℕ} {E : ℤ} {a b : OpenClosedBoundary L} (w : TwistedSimplex (det K d a b) k E)
      (θ : Fin (m + 1) → Fin (k + 1)) : (w.comap θ).1.degree = w.1.degree := by
    have := ModuliSimplex.degree_eq (ModuliSimplex.proj θ w.1)
    exact this
  have key := hf y x (fun S => ⟨(z S).1, exchangeSign K m y.1.degree x.1.degree • (z S).2⟩)
    fun S hS => by
      have := (h (hz S hS)).2
      rwa [hd, hd] at this
  have hs : ∀ S ∈ (Finset.range (p + q)).powersetCard p,
      turn m (surfaceChain (⟨(z S).1, exchangeSign K m y.1.degree x.1.degree • (z S).2⟩ :
        TwistedSimplex (det K d α γ) (p + q) (e + e'))) =
          (turnSign K m y.1.degree * turnSign K m x.1.degree) • surfaceChain (z S) := fun S hS => by
    have hz := (h (hz S hS)).1
    rw [hd, hd] at hz
    rw [TwistedSimplex.surfaceChain_smul, map_smul, turn_surfaceChain, hz, turnSign_add, smul_smul,
      ← mul_assoc, exchangeSign, cast_mul_self, one_mul]
  rw [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, turn_surfaceChain, turn_surfaceChain,
    map_smul f, LinearMap.smul_apply, map_smul, map_smul, map_smul, key, map_smul, map_sum,
    Finset.sum_congr rfl fun S hS => (map_smul _ _ _).trans ((congrArg _ (hs S hS)).trans
      (smul_comm _ _ _)), ← Finset.smul_sum, smul_comm _ (_ * _), smul_smul, smul_smul,
    mul_mul_mul_comm, turnSign, cast_mul_self, mul_comm, turnSign, cast_mul_self, one_mul, one_smul]

variable (K d) in
/-- The composition of chains with signs. -/
def gradedComp (α β γ : OpenClosedBoundary L) : SurfaceChains (det K d β γ) →ₗ[K]
    SurfaceChains (det K d α β) →ₗ[K] SurfaceChains (det K d α γ) :=
  ((comp K d α β γ).compl₁₂ (turn m) (turn m)).compr₂ (turn m)

theorem gradedComp_apply (g : SurfaceChains (det K d β γ)) (f : SurfaceChains (det K d α β)) :
    gradedComp K d m α β γ g f = turn m (comp K d α β γ (turn m g) (turn m f)) := rfl

theorem gradedComp_thin (f : SurfaceChains (det K d α β)) :
    gradedComp K d m α α β f (thin K d (.refl α)) = f := by
  rw [gradedComp_apply, turn_thin, comp_thin_refl, turn_turn]

theorem thin_gradedComp (f : SurfaceChains (det K d α β)) :
    gradedComp K d m α β β (thin K d (.refl β)) f = f := by
  rw [gradedComp_apply, turn_thin, thin_refl_comp, turn_turn]

theorem gradedComp_assoc (h : SurfaceChains (det K d γ δ)) (g : SurfaceChains (det K d β γ))
    (f : SurfaceChains (det K d α β)) : gradedComp K d m α β δ (gradedComp K d m β γ δ h g) f =
      gradedComp K d m α γ δ h (gradedComp K d m α β γ g f) := by
  simp only [gradedComp_apply, turn_turn, comp_assoc]

/-- The composition with signs is the only product for gluing with signs. -/
theorem isProductMap_iff
    (hR : ∀ {n : ℕ} {e e' : ℤ} (y : TwistedSimplex (det K d β γ) n e)
      (x : TwistedSimplex (det K d α β) n e') (z : TwistedSimplex (det K d α γ) n (e + e')),
      R y x z ↔ IsComposite y x ⟨z.1, exchangeSign K m y.1.degree x.1.degree • z.2⟩)
    {f : SurfaceChains (det K d β γ) →ₗ[K] SurfaceChains (det K d α β) →ₗ[K]
      SurfaceChains (det K d α γ)} : IsProductMap R f ↔ f = gradedComp K d m α β γ := by
  have hc := (existsUnique_isProductMap_isComposite K d α β γ).choose_spec
  constructor
  · intro hf
    have h := hc.2 _ (isProductMap_turn m (R := IsComposite) (R' := R) ?_ hf)
    · refine LinearMap.ext₂ fun a b => ?_
      have h := LinearMap.congr_fun₂ h (turn m a) (turn m b)
      simp only [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, turn_turn] at h
      exact (turn_turn m _).symm.trans (congrArg (turn m) h)
    · rintro n e e' y x ⟨Z, s⟩ h
      have hs : exchangeSign K m y.1.degree x.1.degree •
          exchangeSign K m y.1.degree x.1.degree • s = s := by
        rw [smul_smul, exchangeSign, cast_mul_self, one_smul]
      obtain ⟨i, j, φ, h', H⟩ := h
      refine ⟨degree_eq_of_isComposite h', (hR _ _ _).2 ?_⟩
      rw [hs]
      exact ⟨i, j, φ, h', H⟩
  · rintro rfl
    refine isProductMap_turn m (R := R) (R' := IsComposite) ?_ hc.1
    rintro n e e' y x z h
    obtain ⟨i, j, φ, h', H⟩ := (hR _ _ _).1 h
    exact ⟨degree_eq_of_isComposite h', i, j, φ, h', H⟩

end Products

/-- The rescaling changes the composition of families of surfaces by the sign of an exchange. -/
theorem turn_comp {p q : ℕ} (y : TwistedSimplex (det K d β γ) p e)
    (x : TwistedSimplex (det K d α β) q e') :
    turn m (comp K d α β γ (surfaceChain y) (surfaceChain x)) =
      exchangeSign K m y.1.degree x.1.degree •
        comp K d α β γ (turn m (surfaceChain y)) (turn m (surfaceChain x)) := by
  have hd {m k : ℕ} {E : ℤ} {a b : OpenClosedBoundary L} (w : TwistedSimplex (det K d a b) k E)
      (θ : Fin (m + 1) → Fin (k + 1)) : (w.comap θ).1.degree = w.1.degree := by
    have := ModuliSimplex.degree_eq (ModuliSimplex.proj θ w.1)
    exact this
  choose z hz using fun S : Finset ℕ => (isCompatible_isComposite (K := K) (d := d) α β γ).1
    (y.comap (pathVertex (n := p + q) p S)) (x.comap (pathVertex q (Finset.range (p + q) \ S)))
  have hs : ∀ S, turn m (surfaceChain (z S)) =
      turnSign K m (y.1.degree + x.1.degree) • surfaceChain (z S) := fun S => by
    obtain ⟨i, j, φ, h, -⟩ := hz S
    have h := degree_eq_of_isComposite h
    rw [hd, hd] at h
    rw [turn_surfaceChain, h]
  have key := (existsUnique_isProductMap_isComposite K d α β γ).choose_spec.1 y x z fun S _ => hz S
  have key : comp K d α β γ (surfaceChain y) (surfaceChain x) = _ := key
  rw [turn_surfaceChain, turn_surfaceChain, map_smul (comp K d α β γ), LinearMap.smul_apply,
    map_smul, key, map_smul, map_sum]
  simp only [map_smul, hs, smul_comm _ (turnSign K m (y.1.degree + x.1.degree)), ← Finset.smul_sum]
  rw [turnSign_add, mul_smul, mul_smul]

theorem eq_zero_or_degree_eq (x : TwistedSimplex (det K d α β) n e) :
    surfaceChain x = 0 ∨ d * x.1.degree = e := by
  refine or_iff_not_imp_right.2 fun he => ?_
  obtain ⟨X, s⟩ := x
  obtain rfl : s = 0 := Subtype.ext ((s : X.detSections K d e).2 (Ne.symm he))
  exact TwistedSimplex.surfaceChain_zero X

/-- The rescaling by the sign of the opposite order of all factors of the determinant lines. -/
theorem turn_surfaceChain_eq (x : TwistedSimplex (det K d α β) n e) :
    turn d (surfaceChain x) = (((e * (e - 1) / 2).negOnePow : ℤ) : K) • surfaceChain x := by
  obtain h | h := eq_zero_or_degree_eq x
  · rw [h, map_zero, smul_zero]
  · exact (turn_surfaceChain d x).trans
      (congrArg (fun k : ℤ => (((k * (k - 1) / 2).negOnePow : ℤ) : K) • surfaceChain x) h)

/-- The rescaling changes the composition by the sign of an exchange of the two sections. -/
theorem comp_turn_eq {p q : ℕ} (y : TwistedSimplex (det K d β γ) p e)
    (x : TwistedSimplex (det K d α β) q e') :
    comp K d α β γ (turn d (surfaceChain y)) (turn d (surfaceChain x)) =
      (((e * e').negOnePow : ℤ) : K) •
        turn d (comp K d α β γ (surfaceChain y) (surfaceChain x)) := by
  obtain h | hy := eq_zero_or_degree_eq y
  · simp [h]
  obtain h | hx := eq_zero_or_degree_eq x
  · simp [h]
  rw [turn_comp, exchangeSign, hy, hx, smul_smul, cast_mul_self, one_smul]

end FurtherNotions.OpenClosedModuli.GradedSigns

end
