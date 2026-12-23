/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherProofs.BasicBundle.Theta.ThetaForm
import Canon.Lemmas.FurtherProofs.BasicBundle.WordBaseChange
import Canon.Lemmas.FurtherProofs.BasicBundle.WordLevel
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# The theta vacuum

A representation of the Lie algebra of a split group by traceless matrices gives a vacuum on a
curve.  Over each `ℂ`-algebra its values at the words in the root elements are the determinants of
the corners of these words in the representation.

## Main results

* `BasicBundle.Theta.HasDet.unique`: determinants are unique.
* `HopfAlgebra.CellDatum.VacuumModule.exists_theta`: **the theta vacuum.**
-/

noncomputable section

open HopfAlgebra LieAlgebra.AffineLaurent TensorProduct
open ClassicalLanglands.Picard (TwoChartCurve)
open scoped PowerSeries

attribute [local instance 100] LieRing.ofAssociativeRing

namespace BasicBundle.Theta

/-- An endomorphism has at most one determinant. -/
theorem HasDet.unique {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    {Z : Module.End R (ι → R⟦X⟧)} {d d' : R} (h : HasDet Z d) (h' : HasDet Z d') : d = d' := by
  obtain ⟨N, hN⟩ := h
  obtain ⟨N', hN'⟩ := h'
  exact (hN _ (le_max_left N N')).symm.trans (hN' _ (le_max_right N N'))

end BasicBundle.Theta

namespace HopfAlgebra.CellDatum

open BasicBundle.Theta

variable {H ι X Y : Type} [CommRing H] [HopfAlgebra ℂ H] [AddCommGroup X] [AddCommGroup Y]
  {D : CellDatum ℂ H ι X Y} {C : TwoChartCurve ℂ} (E : C.Disc)

section Letters

variable {n : ℕ} {τ : PointDerivation ℂ H →ₗ⁅ℂ⁆ Matrix (Fin n) (Fin n) ℂ}
  (hn : ∀ i, IsNilpotent (τ (D.rootVector i))) {R : Type} [CommRing R] [Algebra ℂ R]

/-- A letter of a word in the representation. -/
def matrixLetter (x : ι × R ⊗[ℂ] C.A) : (Matrix (Fin n) (Fin n) (LaurentSeries R))ˣ :=
  expUnit (hn x.1) (LaurentSeries.expand E.exp R x.2)

/-- Maps of algebras take letters to letters. -/
theorem mapLetter_matrixLetter {S : Type} [CommRing S] [Algebra ℂ S] (φ : R →ₐ[ℂ] S)
    (x : ι × R ⊗[ℂ] C.A) : mapLetter φ (matrixLetter E hn x) =
      matrixLetter E hn (Prod.map id (Algebra.TensorProduct.map φ (AlgHom.id ℂ C.A)) x) := by
  rw [matrixLetter, mapLetter_expUnit]
  exact congrArg (expUnit (hn x.1))
    (DFunLike.congr_fun (LaurentSeries.mapCoeffAlgHom_comp_expand E.exp φ) x.2)

/-- The poles of the inverse of a letter. -/
theorem le_orderTop_inv_matrixLetter {d r : ℕ} {x : ι × R ⊗[ℂ] C.A}
    (hx : (∃ wt : Fin n → ℕ, (∀ i, wt i < d) ∧
      ∀ i j, τ (D.rootVector x.1) i j ≠ 0 → wt j < wt i) ∧
      ∀ k < -(r : ℤ), (LaurentSeries.expand E.exp R x.2).coeff k = 0) (i j : Fin n) :
    ((-(2 * (d * r) : ℕ) : ℤ) : WithTop ℤ) ≤ ((((matrixLetter E hn x)⁻¹ :
      (Matrix (Fin n) (Fin n) (LaurentSeries R))ˣ) :
        Matrix (Fin n) (Fin n) (LaurentSeries R)) i j).orderTop := by
  obtain ⟨⟨wt, hd, hwt⟩, hr⟩ := hx
  refine le_trans ?_ (le_orderTop_expMatrix (pow_eq_zero_of_raises hwt hd) (p := r)
    (HahnSeries.le_orderTop_iff_forall.2 fun k hk => ?_) i j)
  · rw [WithTop.coe_le_coe, neg_le_neg_iff]
    exact_mod_cast Nat.le_mul_of_pos_left _ two_pos
  · rw [HahnSeries.coeff_neg, hr k (by exact_mod_cast hk), neg_zero]

end Letters

variable {κ : LinearMap.BilinForm ℂ (PointDerivation ℂ H)}
  {hκ : κ.lieInvariant (PointDerivation ℂ H)} {hκs : κ.IsSymm}

/-- The value of a linear form at a word without parameters. -/
theorem VacuumModule.value_eq_apply {ℓ : ℕ} (N : D.VacuumModule hκ hκs ℓ)
    (φ : Module.Dual ℂ N.V) (w : List (ι × ℂ ⊗[ℂ] C.A)) : N.value E φ w =
      φ (D.wordApply N.ρ (w.map fun x => (x.1, LaurentSeries.expand E.exp ℂ x.2)) N.v₀) := by
  rw [value, wordVector_eq_tmul]
  simp [evalForm]

/-- **The theta vacuum**: its values at words are determinants of corners. -/
theorem VacuumModule.exists_theta {ℓ : ℕ} (N : D.VacuumModule hκ hκs ℓ) {C : TwoChartCurve ℂ}
    (E : C.Disc) {n : ℕ} (τ : PointDerivation ℂ H →ₗ⁅ℂ⁆ Matrix (Fin n) (Fin n) ℂ)
    (hτ : ∀ x, (τ x).trace = 0) (htr : ∀ x y, (τ x * τ y).trace = κ x y * ℓ)
    (hE : ∀ i, ∃ wt : Fin n → ℕ, ∀ a c, τ (D.rootVector i) a c ≠ 0 → wt c < wt a) {q : ℕ → ℂ⟦X⟧}
    (hA : ∀ (a : C.A₀) (m : ℕ), regularPart q (E.exp (C.i₀ a) *
      (HahnSeries.single (-(m : ℤ) - 1) 1 - (q m : LaurentSeries ℂ))) = 0) :
    ∃ ψ ∈ N.vacua E, ψ N.v₀ = 1 ∧ ∀ (R : Type) [CommRing R] [Algebra ℂ R]
      (w : List (ι × R ⊗[ℂ] C.A)),
      ∃ (p : ℕ) (w' : List (Matrix (Fin n) (Fin n) (LaurentSeries R))ˣ),
        w'.map Units.val = w.map (fun x =>
          expMatrix (τ (D.rootVector x.1)) (LaurentSeries.expand E.exp R x.2)) ∧
        (∀ a ∈ w', ∀ i j, ((-p : ℤ) : WithTop ℤ) ≤ (((a⁻¹ : (Matrix (Fin n) (Fin n)
          (LaurentSeries R))ˣ) : Matrix (Fin n) (Fin n) (LaurentSeries R)) i j).orderTop) ∧
        (∀ a ∈ w', ∃ wt : Fin n → ℕ, ∀ i j, (((a⁻¹ : (Matrix (Fin n) (Fin n)
          (LaurentSeries R))ˣ) : Matrix (Fin n) (Fin n) (LaurentSeries R)) - 1) i j ≠ 0 →
            wt j < wt i) ∧
        HasDet (twistedCorner q p w') (N.value E ψ w) := by
  let A : Subalgebra ℂ (LaurentSeries ℂ) :=
    { carrier := Set.range fun a => E.exp (C.i₀ a)
      mul_mem' := by
        rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
        exact ⟨a * b, by simp only [map_mul]⟩
      add_mem' := by
        rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
        exact ⟨a + b, by simp only [map_add]⟩
      algebraMap_mem' := fun c => ⟨algebraMap ℂ C.A₀ c, by
        refine (congrArg E.exp (C.i₀.commutes c)).trans
          ((@AlgHom.commutes ℂ C.A (LaurentSeries ℂ) _ _ _ _ (HahnSeries.powerSeriesAlgebra ℤ ℂ)
            E.exp c).trans ?_)
        exact HahnSeries.ofPowerSeries_C c⟩ }
  obtain ⟨ψ, hψ, hdet⟩ := exists_thetaForm N.ρ N.v₀ D.rootVector
    (fun π w hreg hnil => N.exists_hom _ π w
      (fun f hf x => hreg f x (LaurentSeries.mem_degreeGE.1 hf)) hnil)
    τ hτ htr hE q A (by
      rintro _ ⟨a, rfl⟩ m
      exact hA a m)
  refine ⟨ψ, fun a x v => hψ _ ⟨a, rfl⟩ x v, ?_, fun R _ _ w => ?_⟩
  · exact ((hdet 0 0 0 le_rfl [] [] (fun _ h => absurd h List.not_mem_nil) rfl).unique
      (hasDet_twistedCorner fun _ h => absurd h List.not_mem_nil)).trans
        (@Matrix.det_isEmpty (Fin n × Fin 0) _ _ _ _ _ _)
  have hnil (i : ι) : IsNilpotent (τ (D.rootVector i)) := by
    obtain ⟨wt, hwt⟩ := hE i
    exact ⟨_, pow_eq_zero_of_raises hwt fun a =>
      Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ a))⟩
  let φ : MvPolynomial R ℂ →ₐ[ℂ] R := MvPolynomial.aeval id
  have hφ : Function.Surjective φ := fun r => ⟨MvPolynomial.X r, MvPolynomial.aeval_X _ _⟩
  obtain ⟨W, rfl⟩ : ∃ W : List (ι × MvPolynomial R ℂ ⊗[ℂ] C.A),
      W.map (Prod.map id (Algebra.TensorProduct.map φ (AlgHom.id ℂ C.A))) = w :=
    List.map_surjective_iff.2 (Function.surjective_id.prodMap
      (TensorProduct.map_surjective hφ Function.surjective_id)) w
  obtain ⟨d, r, hdr⟩ : ∃ d r : ℕ, ∀ x ∈ W, (∃ wt : Fin n → ℕ, (∀ i, wt i < d) ∧
      ∀ i j, τ (D.rootVector x.1) i j ≠ 0 → wt j < wt i) ∧
      ∀ k < -(r : ℤ), (LaurentSeries.expand E.exp (MvPolynomial R ℂ) x.2).coeff k = 0 := by
    have h1 := (Filter.eventually_all_finite W.finite_toSet (l := Filter.atTop)
      (p := fun x (d : ℕ) => ∃ wt : Fin n → ℕ, (∀ i, wt i < d) ∧
        ∀ i j, τ (D.rootVector x.1) i j ≠ 0 → wt j < wt i)).2 fun x _ => by
      obtain ⟨wt, hwt⟩ := hE x.1
      filter_upwards [Filter.eventually_gt_atTop (Finset.univ.sup wt)] with d hd
      exact ⟨wt, fun i => (Finset.le_sup (Finset.mem_univ i)).trans_lt hd, hwt⟩
    have h2 := (Filter.eventually_all_finite W.finite_toSet (l := Filter.atTop)
      (p := fun x (r : ℕ) => ∀ k < -(r : ℤ),
        (LaurentSeries.expand E.exp (MvPolynomial R ℂ) x.2).coeff k = 0)).2 fun x _ => by
      filter_upwards [Filter.eventually_ge_atTop
        (-(LaurentSeries.expand E.exp (MvPolynomial R ℂ) x.2).order).toNat] with r hr k hk
      exact HahnSeries.coeff_eq_zero_of_lt_order (by omega)
    obtain ⟨d, hd⟩ := h1.exists
    obtain ⟨r, hr⟩ := h2.exists
    exact ⟨d, r, fun x hx => ⟨hd x hx, hr x hx⟩⟩
  have hbound {S : Type} [CommRing S] [Algebra ℂ S] (f : MvPolynomial R ℂ →ₐ[ℂ] S) :
      ∀ y ∈ W.map (Prod.map id (Algebra.TensorProduct.map f (AlgHom.id ℂ C.A))),
        (∃ wt : Fin n → ℕ, (∀ i, wt i < d) ∧
          ∀ i j, τ (D.rootVector y.1) i j ≠ 0 → wt j < wt i) ∧
        ∀ k < -(r : ℤ), (LaurentSeries.expand E.exp S y.2).coeff k = 0 := fun y hy => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
    refine ⟨(hdr x hx).1, fun k hk => ?_⟩
    have h := DFunLike.congr_fun (LaurentSeries.mapCoeffAlgHom_comp_expand E.exp f) x.2
    refine (congrArg (fun g : LaurentSeries S => g.coeff k) h).symm.trans ?_
    exact (congrArg f ((hdr x hx).2 k hk)).trans (map_zero f)
  have hmap {S : Type} [CommRing S] [Algebra ℂ S] (f : MvPolynomial R ℂ →ₐ[ℂ] S) :
      (W.map (matrixLetter E hnil)).map (mapLetter f) =
        (W.map (Prod.map id (Algebra.TensorProduct.map f (AlgHom.id ℂ C.A)))).map
          (matrixLetter E hnil) := by
    rw [List.map_map, List.map_map]
    exact List.map_congr_left fun x _ => mapLetter_matrixLetter E hnil f x
  have hdetP := hasDet_twistedCorner (q := q) (p := 2 * (d * r)) (w := W.map (matrixLetter E hnil))
    fun a ha i j => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha
      exact le_orderTop_inv_matrixLetter E hnil (hdr x hx) i j
  have heq : (truncation ((W.map (matrixLetter E hnil)).length * (2 * (d * r)))
      (twistedCorner q (2 * (d * r)) (W.map (matrixLetter E hnil)))).det = N.value E ψ W := by
    refine MvPolynomial.funext fun x => ?_
    let f : MvPolynomial R ℂ →ₐ[ℂ] ℂ := MvPolynomial.aeval x
    refine ((hdetP.map f).unique ?_).trans (N.value_map E f ψ W)
    have hf := hbound f
    rw [hmap, N.value_eq_apply, wordApply, List.foldr_map]
    generalize W.map (Prod.map id (Algebra.TensorProduct.map f (AlgHom.id ℂ C.A))) = w at hf ⊢
    have h := hdet d r _ le_rfl
      (w.map fun x => (LaurentSeries.expand E.exp ℂ x.2, D.rootVector x.1))
      (w.map (matrixLetter E hnil)) (fun y hy => ?_) (by rw [List.map_map, List.map_map]; rfl)
    · rwa [List.foldr_map] at h
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
      exact ⟨(hf x hx).1, (hf x hx).2, D.exists_pow_rootLoop_eq_zero N.isSmooth
        N.isVacuumModule.exists_pow_apply_eq_zero _ _⟩
  have hf := hbound φ
  have h := hdetP.map φ
  rw [hmap, heq, ← N.value_map] at h
  generalize W.map (Prod.map id (Algebra.TensorProduct.map φ (AlgHom.id ℂ C.A))) = w at hf h ⊢
  refine ⟨2 * (d * r), w.map (matrixLetter E hnil), ?_, fun a ha i j => ?_, fun a ha => ?_, h⟩
  · rw [List.map_map]
    rfl
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha
    exact le_orderTop_inv_matrixLetter E hnil (hf x hx) i j
  · obtain ⟨x, -, rfl⟩ := List.mem_map.1 ha
    obtain ⟨wt, hwt⟩ := hE x.1
    exact ⟨wt, fun i j => lt_of_expMatrix_sub_one_ne_zero hwt _⟩

end HopfAlgebra.CellDatum
