import Canon.Lemmas.GeometricCanonicalBasis.FreeSheaf
import Canon.Lemmas.GeometricCanonicalBasis.SequencePoints
import Canon.Lemmas.GeometricCanonicalBasis.SplitDemazure

/-!
# Polynomials in the classes of lines act faithfully

The polynomials in the classes of `n` lines act on the direct image of the constant sheaf of the
scheme of representations with a decomposition into lines. For bundles of rank `N` the action is
faithful in degrees at most `N - n`. To see this we restrict to the space of all decompositions of
`k ^ N` into `N` lines, where Demazure operators act for all pairs of neighbouring lines.

## Main results

* `LineClass.lineAction_eq_zero`: whether a polynomial acts as zero does not depend on the base.
* `eq_zero_of_splitAction_eq_zero`: a polynomial of small degree that acts as zero is zero.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry MvPolynomial

namespace ComparisonTheorems.GeometricCanonicalBasis

attribute [local instance] HasDerivedCategory.standard

open AdicComplex

section Base

variable {ℓ : ℕ} [Fact ℓ.Prime] {k : Type u} [Field k] {ι : Type} [Fintype ι] (c : LineClass ℓ k ι)
  {S S' X : Scheme.{u}} (t : X ⟶ Spec (.of k)) {n : ℕ} (f : Fin n → Matrix ι ι Γ(X, ⊤))

/-- The polynomials in the classes of lines act through cohomology classes. -/
theorem LineClass.exists_lineAction_eq : ∃ ψ : MvPolynomial (Fin n) (PadicAlgCl ℓ) →ₗ[PadicAlgCl ℓ]
    ∀ i : ℤ, ShiftedHom (constant ℓ X) (constant ℓ X) i, ∀ {S : Scheme.{u}} (p : X ⟶ S) P i,
      c.lineAction t p f P i = constantUnit ℓ p ≫ (ψ P i).map (pushforward ℓ p) := by
  obtain ⟨ψ, h₁, h⟩ := exists_polynomialAction (K := PadicAlgCl ℓ) (fun a => c.cls t (f a))
    (fun a b => by rw [comp_comm_constant]) (ShiftedHom.mk₀ (0 : ℤ) rfl (𝟙 (constant ℓ X)))
  refine ⟨ψ, fun {S} p P i => ?_⟩
  let φ : MvPolynomial (Fin n) (PadicAlgCl ℓ) →ₗ[PadicAlgCl ℓ]
      ∀ i : ℤ, ShiftedHom (constant ℓ S) (direct ℓ p) i :=
    { toFun P i := constantUnit ℓ p ≫ (ψ P i).map (pushforward ℓ p)
      map_add' P Q := by
        ext i
        simp [ShiftedHom.map]
      map_smul' a P := by
        ext i
        simp [ShiftedHom.map] }
  have h₂ (a : Fin n) (P : MvPolynomial (Fin n) (PadicAlgCl ℓ)) (i j : ℤ) (e : 2 + i = j) :
      (φ P i).comp ((c.cls t (f a)).map (pushforward ℓ p)) e = φ (MvPolynomial.X a * P) j := by
    change ShiftedHom.comp (constantUnit ℓ p ≫ (ψ P i).map (pushforward ℓ p)) _ e =
      constantUnit ℓ p ≫ (ψ (MvPolynomial.X a * P) j).map (pushforward ℓ p)
    rw [← h a P i j e, ShiftedHom.map_comp]
    simp [ShiftedHom.comp]
  have h₃ (i : ℤ) : c.lineAction t p f 1 i = φ 1 i := by
    change _ = constantUnit ℓ p ≫ (ψ 1 i).map (pushforward ℓ p)
    rw [lineAction_one, h₁]
    obtain rfl | hi := eq_or_ne i 0
    · rw [Pi.single_eq_same, Pi.single_eq_same, ShiftedHom.map_mk₀]
      simp [ShiftedHom.mk₀]
    · rw [Pi.single_eq_of_ne hi, Pi.single_eq_of_ne hi, ShiftedHom.map_zero, comp_zero]
  have h₄ := comp_polynomialAction (φ := c.lineAction t p f) (φ' := φ)
    (fun a P i j e => c.lineAction_comp t p f a P e) h₂ id (𝟙 _) (fun a => by simp)
    (fun i => by rw [← h₃, CategoryTheory.Functor.map_id, Category.comp_id]) P i
  rwa [rename_id_apply, CategoryTheory.Functor.map_id, Category.comp_id] at h₄

variable {t f}

/-- Whether a polynomial in the classes of lines acts as zero does not depend on the base. -/
theorem LineClass.lineAction_eq_zero {p : X ⟶ S} (p' : X ⟶ S')
    {P : MvPolynomial (Fin n) (PadicAlgCl ℓ)} (h : c.lineAction t p f P = 0) :
    c.lineAction t p' f P = 0 := by
  obtain ⟨ψ, hψ⟩ := c.exists_lineAction_eq t f
  funext i
  have h₁ : ψ P i = 0 := eq_of_constantUnit_comp_map_eq p (by
    rw [← hψ, h, Pi.zero_apply, ShiftedHom.map_zero, comp_zero])
  rw [hψ, h₁, ShiftedHom.map_zero, comp_zero, Pi.zero_apply]

/-- The constants on a nonempty scheme do not map to zero in its direct image. -/
theorem constantUnit_ne_zero [Nonempty X] (p : X ⟶ S) : constantUnit ℓ p ≠ 0 := fun h => by
  have h₁ := eq_of_constantUnit_comp_map_eq p (c := ShiftedHom.mk₀ (0 : ℤ) rfl (𝟙 _)) (c' := 0) (by
    rw [h, zero_comp, zero_comp])
  have h₂ : 𝟙 (constant ℓ X) = 0 :=
    (ShiftedHom.homEquiv (0 : ℤ) rfl).injective (h₁.trans (ShiftedHom.mk₀_zero _ _ _ _).symm)
  exact not_isZero_constant_shift (ℓ := ℓ) (X := X) 0
    ((shiftFunctor _ (0 : ℤ)).map_isZero ((IsZero.iff_id_eq_zero _).2 h₂))

end Base

variable {I Ω : Type u} {out inn : Ω → I} {k : Type u} [Field k] {N n : ℕ} {ℓ : ℕ} [Fact ℓ.Prime]
  {w : Fin n → I} {S : Scheme.{u}}

/-- The decomposition of `k ^ N` into the coordinate axes. -/
theorem nonempty_lineScheme [IsEmpty Ω] {v : Fin N → I} : Nonempty (lineScheme out inn k N v) := by
  let x : Spec (.of k) ⟶ repSpace out inn k fun _ => N := AffineSpace.homOfVector (𝟙 _) 0
  have h : IsLineSplitting (N := N) out inn v (fun _ r s => r ≤ s) (pointMatrix x)
      fun r => Matrix.single r r 1 := by
    refine ⟨fun r => ⟨fun a a' b b' => ?_, Matrix.trace_single_eq_same r 1⟩, fun r s h _ =>
      Matrix.single_mul_single_of_ne _ _ _ _ h _, isEmptyElim⟩
    have h (a b : Fin N) : Matrix.single r r (1 : Γ(Spec (.of k), ⊤)) a b =
        (if r = a then 1 else 0) * if r = b then 1 else 0 := by
      rw [Matrix.single_apply, ite_and, ite_mul, one_mul, zero_mul]
    simp only [h]
    ring
  obtain ⟨y, -⟩ := (existsUnique_hom_splitScheme h).exists
  exact ⟨y (default : PrimeSpectrum k)⟩

variable [IsAlgClosed k] (hℓ : (ℓ : k) ≠ 0) {c : LineClass ℓ k (Fin N)} (hc : c.IsNontrivial)
  (hc' : c.IsInvariant) (hN : 3 ≤ N) {f : MvPolynomial (Fin n) (PadicAlgCl ℓ)}

include hℓ hc hc' hN

/-- The polynomials act faithfully on the cohomology of the space of the decompositions of `k ^ N`
into lines. -/
theorem eq_zero_of_splitAction_rename_eq_zero [IsEmpty Ω] {v : Fin N → I}
    (hf : n + f.totalDegree ≤ N) (hv : ∀ a b, v a = v b)
    (h : splitAction (w := v) c (splitMap out inn k N _ _ ≫ repSpace _ _ k _ ↘ Spec (.of k))
      (rename (Fin.castLE ((Nat.le_add_right _ _).trans hf)) f) = 0) : f = 0 := by
  let p := splitMap out inn k N v (fun _ r s => r ≤ s) ≫ repSpace _ _ k _ ↘ Spec (.of k)
  have hp : AgreeOnSums p p := fun T y y' h _ => by
    simp only [p, reassoc_of% h]
  choose! t ht using fun (a b : Fin N) (hab : a.1 + 1 = b.1) =>
    exists_splitAction_demazure hℓ isEmptyElim hc hc' hN hp hab (hv a b)
  refine eq_zero_of_demazure (splitAction c p) (fun h₁ => ?_) (fun a b => LinearMap.pi fun j =>
    { toFun u := (u (j + 2)).comp (t a b) (by ring)
      map_add' u u' := ShiftedHom.add_comp _ _ _ _
      map_smul' r u := by
        rw [Pi.smul_apply, ShiftedHom.smul_comp, RingHom.id_apply] })
    (fun a b hab f => funext fun j => ht a b hab f _ _ _) hf h
  have h₂ := congrFun h₁ 0
  rw [LineClass.lineAction_one, Pi.single_eq_same, Pi.zero_apply] at h₂
  have := nonempty_lineScheme (out := out) (inn := inn) (k := k) (v := v)
  exact constantUnit_ne_zero p
    ((ShiftedHom.homEquiv (0 : ℤ) rfl).injective (h₂.trans (ShiftedHom.mk₀_zero _ _ _ _).symm))

/-- A polynomial of degree at most `N - n` that acts as zero is zero. -/
theorem eq_zero_of_splitAction_eq_zero (p : lineScheme out inn k N w ⟶ S)
    (hf : n + f.totalDegree ≤ N) (h : splitAction c p f = 0) : f = 0 := by
  have hn : n ≤ N := (Nat.le_add_right _ _).trans hf
  let e : PEmpty.{u + 1} → PUnit.{u + 1} := PEmpty.elim
  let v : Fin N → PUnit.{u + 1} := fun _ => ⟨⟩
  let q := splitMap e e k N v (fun _ r s => r ≤ s) ≫ repSpace _ _ k _ ↘ Spec (.of k)
  let g := splitLine e e k N v fun _ r s => r ≤ s
  have hg := isSplitting_splitLine e e k N v fun _ r s => r ≤ s
  let x : lineScheme e e k N v ⟶ repSpace out inn k fun _ => N := AffineSpace.homOfVector q 0
  have hx : IsLineSplitting (N := N) out inn w (fun _ r s => r ≤ s) (pointMatrix x)
      fun r => g (Fin.castLE hn r) := by
    refine ⟨fun r => hg.isLine _, fun r s hrs _ =>
      hg.mul_eq_zero _ _ ((Fin.castLE_injective hn).ne hrs) rfl, fun h r _ => ?_⟩
    have hx : pointMatrix x h = 0 := RepSequence.pointMatrix_homOfVector q 0 h
    rw [hx, Matrix.zero_mul, Matrix.mul_zero, Matrix.zero_mul]
  obtain ⟨y, hy, hy'⟩ := (existsUnique_hom_splitScheme hx).exists
  refine eq_zero_of_splitAction_rename_eq_zero (out := e) (inn := e) (v := v) hℓ hc hc' hN hf
    (fun _ _ => rfl) ?_
  rw [LineClass.lineAction_rename]
  refine c.lineAction_eq_zero (p := y ≫ p) _ (funext fun i => ?_)
  have h₁ := c.lineAction_directMap (splitMap out inn k N w _ ≫ repSpace _ _ k _ ↘ Spec (.of k)) p
    (splitLine out inn k N w _) y rfl (isSplitting_splitLine out inn k N w _).isLine f i
  have h₂ : y ≫ splitMap out inn k N w _ ≫ repSpace _ _ k _ ↘ Spec (.of k) = q := by
    rw [reassoc_of% hy]
    exact AffineSpace.homOfVector_over _ _
  rw [h, Pi.zero_apply, zero_comp, h₂] at h₁
  exact (congrArg (fun l => c.lineAction q (y ≫ p) l f i) (funext hy')).symm.trans h₁.symm

end ComparisonTheorems.GeometricCanonicalBasis
