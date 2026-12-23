/-
Integral fractions on the character variety of the torus.
-/
import Canon.Lemmas.FurtherNotions.TorusCentre.EquivariantMatrix
import Canon.Lemmas.FurtherNotions.TorusCentre.RegularExtension
import Canon.Lemmas.StatementNotions.CommutingPairs.CharacterVariety
import Canon.Lemmas.StatementNotions.GenusOne.CommutingTrace
import Canon.Lemmas.StatementNotions.GenusOne.RegularTranslate
import Canon.Lemmas.StatementNotions.GenusOne.TorusCosets

/-!
# The character variety of the torus is normal

A fraction of functions on the character variety of the torus that is integral over the functions is
a function.  On the pairs of a point of a maximal torus and a point of its normaliser the fraction is
the trace of an equivariant matrix.  This matrix extends to the regular points, where it is integral
over the functions, and traces of integral matrices are functions on all commuting pairs.

## Main results

* `FurtherNotions.TorusCentre.exists_eq_mul`
-/

noncomputable section

open AffineGroup ChainFactorization.ClassicalCharacterVariety SatakeCategory
open StatementNotions.CommutingPairs StatementNotions.GenusOne Polynomial TensorProduct
open Algebra.TensorProduct (productMap)
open HopfAlgebra hiding Points pointMatrix pointMatrix_mul

namespace FurtherNotions.TorusCentre

variable {H : Type} [CommRing H] [HopfAlgebra ℂ H]

/-- The average of a function of two points is a function on the character variety. -/
theorem conjAverage_repPoint_mem {μ : H →ₗ[ℂ] ℂ} (hμ : RightComodule.IsNormalizedIntegral μ)
    (F : H ⊗[ℂ] H) (i j : Loops 1) :
    conjAverage μ F (repPoint H 1 i) (repPoint H 1 j) ∈ CoordinateRing H 1 := by
  refine ShortProofs.GoodLocus.mem_invariants_iff.1 (RightComodule.mem_invariants.2 ?_)
  have h1 (i : Loops 1) : Points.map (ShortProofs.GoodLocus.repCoact H 1) (repPoint H 1 i) =
      movedPoint (repPoint H 1 i) := ShortProofs.GoodLocus.map_repCoact (AlgHom.id _ _) i
  change ShortProofs.GoodLocus.repCoact H 1 _ = Algebra.TensorProduct.includeLeft (S := ℂ) _
  rw [map_conjAverage, map_conjAverage, h1, h1, movedPoint, movedPoint]
  have h2 := conjAverage_conj hμ F
    (.of Algebra.TensorProduct.includeRight : Points ℂ H (RepRing H 1 ⊗[ℂ] H))⁻¹
    (Points.map Algebra.TensorProduct.includeLeft (repPoint H 1 i))
    (Points.map Algebra.TensorProduct.includeLeft (repPoint H 1 j))
  rwa [inv_inv] at h2

variable [Algebra.FiniteType ℂ H]

/-- The average of a function of two points whose product with a number is constant. -/
theorem mul_conjAverage_eq {μ : H →ₗ[ℂ] ℂ} (hμ : RightComodule.IsNormalizedIntegral μ)
    {F : H ⊗[ℂ] H} {x y : Points ℂ H ℂ} {a b : ℂ}
    (h : ∀ m : Points ℂ H ℂ, a * productMap (m * x * m⁻¹).hom (m * y * m⁻¹).hom F = b) :
    a * conjAverage μ F x y = b := by
  have : IsReduced H := isReduced_of_charZero (k := ℂ)
  let l : ℂ ⊗[ℂ] H →ₐ[ℂ] H := Algebra.TensorProduct.lid ℂ H
  have h1 (z : ℂ ⊗[ℂ] H) : legContract μ z = μ (l z) := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul u v => simp [l, mul_comm]
    | add u v hu hv => simp only [map_add, hu, hv]
  have h2 : a • l (productMap (movedPoint x).hom (movedPoint y).hom F) - b • 1 = 0 := by
    refine (Algebra.FiniteType.isNilpotent_of_forall_algHom_eq_zero (k := ℂ) fun ψ => ?_).eq_zero
    have h3 (x : Points ℂ H ℂ) : Points.map (ψ.comp l) (movedPoint x) =
        (Points.of ψ)⁻¹ * x * (Points.of ψ)⁻¹⁻¹ := by
      have h4 : Points.map (ψ.comp l) (.of Algebra.TensorProduct.includeRight) = .of ψ :=
        Points.ext fun a => by simp [l]
      have h5 : Points.map (ψ.comp l) (Points.map Algebra.TensorProduct.includeLeft x) = x :=
        Points.ext fun a => by simp [l]
      rw [movedPoint, map_mul, map_mul, map_inv, inv_inv, h4, h5]
    rw [map_sub, map_smul, map_smul, map_one, ← AlgHom.comp_apply, apply_productMap, h3, h3,
      smul_eq_mul, h, smul_eq_mul, mul_one, sub_self]
  rw [conjAverage, h1, ← smul_eq_mul, ← map_smul, sub_eq_zero.1 h2, map_smul, hμ.map_one,
    smul_eq_mul, mul_one]

variable [ConnectedSpace (PrimeSpectrum H)] {Λ Y ι : Type} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] [AddCommGroup Y] [Finite ι] {R : RootDatum ι Λ Y} [R.IsReduced]
  {φ₀ : H →ₐc[ℂ] AddMonoidAlgebra ℂ Λ}

/-- **Integral fractions on the regular commuting pairs** are functions of two points. -/
theorem exists_mul_productMap_eq_of_regular (F : RootDecomposition φ₀ R) {D : H}
    (hD : D ∈ classFunctions ℂ H)
    (hD1 : ∀ τ, (torusPoints φ₀ τ).hom D ≠ 0 ↔ ∀ i, characterValue (R.root i) τ ≠ 1)
    (hD2 : ∀ x : Points ℂ H ℂ, x.hom D ≠ 0 → ∃ g τ, x = g * torusPoints φ₀ τ * g⁻¹)
    {f g : H ⊗[ℂ] H} {p : (H ⊗[ℂ] H)[X]} (hp : p.Monic)
    (h : ∀ x y : Points ℂ H ℂ, Commute x y →
      productMap x.hom y.hom ((p.scaleRoots f).eval g) = 0)
    (hf : ∀ m x y : Points ℂ H ℂ, Commute x y →
      productMap (m * x * m⁻¹).hom (m * y * m⁻¹).hom f = productMap x.hom y.hom f)
    (hg : ∀ m x y : Points ℂ H ℂ, Commute x y →
      productMap (m * x * m⁻¹).hom (m * y * m⁻¹).hom g = productMap x.hom y.hom g) :
    ∃ e : H ⊗[ℂ] H, ∀ x y : Points ℂ H ℂ, Commute x y → x.hom D ≠ 0 →
      productMap x.hom y.hom f * productMap x.hom y.hom e = productMap x.hom y.hom g := by
  obtain ⟨s, hs, hs'⟩ := exists_finset_torusNormaliser F
  obtain ⟨N, c, hc, B, hB, hB'⟩ :=
    exists_equivariant_matrix F.surjective hs hs' hp h hf hg
  by_cases hD0 : D = 0
  · exact ⟨0, fun x y _ hx => (hx (by rw [hD0, map_zero])).elim⟩
  obtain ⟨k, B₁, hB₁⟩ := exists_extension F hD0 hD (fun τ => (hD1 τ).1) hD2 hc hB
  -- the factor `D` makes the matrix equivariant at all points
  have hB₂ (a : Points ℂ H ℂ) (τ) : (D • B₁).map (a * torusPoints φ₀ τ * a⁻¹).hom =
      (a * torusPoints φ₀ τ * a⁻¹).hom (D ^ (k + 1)) •
        (pointMatrix c a * B.map (torusPoints φ₀ τ).hom * pointMatrix c a⁻¹) := by
    have h1 (x : H →ₐ[ℂ] ℂ) : (D • B₁).map x = x D • B₁.map x := Matrix.ext fun i j => map_mul x _ _
    rw [h1, hB₁, smul_smul, apply_conj hD, pow_succ', map_mul, map_pow, apply_conj hD]
  have hD3 (x y : Points ℂ H ℂ) : (y * x * y⁻¹).hom (D ^ (k + 1)) = x.hom (D ^ (k + 1)) := by
    rw [map_pow, map_pow, apply_conj hD]
  have hB₃ (x y : Points ℂ H ℂ) : (D • B₁).map (y * x * y⁻¹).hom =
      pointMatrix c y * (D • B₁).map x.hom * pointMatrix c y⁻¹ := by
    by_cases hx : x.hom D = 0
    · have h1 (x : Points ℂ H ℂ) (hx : x.hom D = 0) : (D • B₁).map x.hom = 0 :=
        Matrix.ext fun i j => (map_mul x.hom _ _).trans (by rw [hx, zero_mul]; rfl)
      rw [h1 x hx, h1 _ ((apply_conj hD y x).trans hx), mul_zero, zero_mul]
    · obtain ⟨a, τ, rfl⟩ := hD2 x hx
      have h1 : y * (a * torusPoints φ₀ τ * a⁻¹) * y⁻¹ = y * a * torusPoints φ₀ τ * (y * a)⁻¹ := by
        group
      rw [hB₂, h1, hB₂, conj_pointMatrix_mul hc, ← h1, hD3, mul_smul_comm, smul_mul_assoc]
  obtain ⟨q, hq, hq0⟩ := exists_monic_aeval_eq_zero F.surjective hD0 hD2 hc hB₂
  obtain ⟨e, he⟩ := exists_trace_eq hc (D • B₁) hB₃ hD3 hq hq0
  refine ⟨e, fun x y hxy hx => ?_⟩
  have h0 : x.hom (D ^ (k + 1)) ≠ 0 := by
    rw [map_pow]
    exact pow_ne_zero _ hx
  have h1 := he x y hxy h0
  obtain ⟨a, τ, rfl⟩ := hD2 x hx
  obtain ⟨n, rfl⟩ : ∃ n, y = a * n * a⁻¹ := ⟨a⁻¹ * y * a, by group⟩
  have hτn : Commute (torusPoints φ₀ τ) n := by
    have h2 := hxy.map (MulAut.conj a⁻¹)
    simpa [mul_assoc] using h2
  have hn : n ∈ torusNormaliser φ₀ := mem_torusNormaliser F
    ((hD1 τ).1 (by rwa [apply_conj hD] at hx)) (mul_inv_eq_of_eq_mul hτn.eq.symm)
  rw [hB₂, smul_mul_assoc, Matrix.trace_smul, smul_eq_mul] at h1
  have h2 := mul_left_cancel₀ h0 h1
  have h3 : pointMatrix c a⁻¹ * pointMatrix c (a * n * a⁻¹) * pointMatrix c a = pointMatrix c n := by
    rw [← pointMatrix_mul hc, ← pointMatrix_mul hc]
    congr 1
    group
  rw [hf _ _ _ hτn, hg _ _ _ hτn, h2, ← hB' τ n hn hτn, ← h3, Matrix.mul_assoc, Matrix.mul_assoc,
    Matrix.trace_mul_comm, Matrix.mul_assoc]

/-- **The character variety of the torus is normal**: it has all integral fractions of its
functions. -/
theorem exists_eq_mul (F : RootDecomposition φ₀ R) (hH : IsReductive ℂ H) {μ : H →ₗ[ℂ] ℂ}
    (hμ : RightComodule.IsNormalizedIntegral μ) {s r : RepRing H 1} (hs : s ∈ CoordinateRing H 1)
    (hr : r ∈ CoordinateRing H 1) {p : (RepRing H 1)[X]} (hp : p.Monic)
    (h : (p.scaleRoots s).eval r = 0) : ∃ c ∈ CoordinateRing H 1, r = s * c := by
  obtain ⟨f, hf, rfl⟩ := exists_invariant_productMap_eq hμ hs
  obtain ⟨g, hg, rfl⟩ := exists_invariant_productMap_eq hμ hr
  obtain ⟨D, hD, hD1, hD2⟩ := exists_discriminant F hH
  let π : H ⊗[ℂ] H →ₐ[ℂ] RepRing H 1 :=
    productMap (repPoint H 1 (.inr 0)).hom (repPoint H 1 (.inl 0)).hom
  let σ : H ⊗[ℂ] H ≃ₐ[ℂ] H ⊗[ℂ] H := Algebra.TensorProduct.comm ℂ H H
  have hσ (x y : Points ℂ H ℂ) (e : H ⊗[ℂ] H) :
      productMap x.hom y.hom (σ e) = productMap y.hom x.hom e := by
    have h1 : (productMap x.hom y.hom).comp (σ : H ⊗[ℂ] H →ₐ[ℂ] H ⊗[ℂ] H) =
        productMap y.hom x.hom := by ext <;> simp [σ]
    exact DFunLike.congr_fun h1 e
  have : Nontrivial (RepRing H 1) :=
    (pairRepresentation (Commute.one_left (1 : Points ℂ H ℂ))).eval.toRingHom.domain_nontrivial
  obtain ⟨P, rfl, -, hP⟩ := lifts_and_degree_eq_and_monic (f := (π : H ⊗[ℂ] H →+* RepRing H 1))
    ((mem_lifts _).2 (map_surjective _ exists_productMap_repPoint_eq p)) hp
  have h1 (x y : Points ℂ H ℂ) (hxy : Commute x y) : productMap x.hom y.hom
      (((P.map (σ : H ⊗[ℂ] H →+* H ⊗[ℂ] H)).scaleRoots (σ f)).eval (σ g)) = 0 := by
    have h2 {A : Type} [CommRing A] (l : H ⊗[ℂ] H →+* A) (hl : Nontrivial A) :
        ((P.map l).scaleRoots (l f)).eval (l g) = l ((P.scaleRoots f).eval g) := by
      rw [← map_scaleRoots _ _ _ (by simp [hP.leadingCoeff]), eval_map, eval₂_at_apply]
    have := (productMap x.hom y.hom).toRingHom.domain_nontrivial
    refine (congrArg _ (h2 (σ : H ⊗[ℂ] H →+* H ⊗[ℂ] H) this)).trans ((hσ x y _).trans ?_)
    rw [← eval_pairRepresentation hxy.symm]
    exact (congrArg _ ((h2 (π : H ⊗[ℂ] H →+* RepRing H 1) inferInstance).symm.trans h)).trans
      (map_zero _)
  obtain ⟨e, he⟩ := exists_mul_productMap_eq_of_regular F hD hD1 hD2
    (hP.map (σ : H ⊗[ℂ] H →+* H ⊗[ℂ] H)) h1
    (fun m x y _ => by rw [hσ, hσ, hf]) (fun m x y _ => by rw [hσ, hσ, hg])
  refine ⟨conjAverage μ (σ.symm e) (repPoint H 1 (.inr 0)) (repPoint H 1 (.inl 0)),
    conjAverage_repPoint_mem hμ _ _ _, sub_eq_zero.1 ?_⟩
  refine eq_zero_of_mem_coordinateRing hH one_pos (P := {x | x.hom D ≠ 0})
    (fun s t hst _ ht X _ _ _ φ hφ => ?_) hμ
    (sub_mem hr (mul_mem hs (conjAverage_repPoint_mem hμ _ _ _))) fun ρ hρ => ?_
  · obtain ⟨τ₀, hτ₀⟩ := exists_forall_exists_regular F hH hst ht hφ
    refine ⟨τ₀, fun τ ⟨m, hm, _, hτ⟩ => ?_⟩
    obtain ⟨a, σ, hσ, h2⟩ := hτ₀ τ ⟨m, hm, hτ⟩
    change (t * torusPoints φ τ₀ * torusPoints φ τ).hom D ≠ 0
    rw [h2, apply_conj hD]
    exact (hD1 σ).2 hσ
  · have hρ' : Commute (ρ.1 (.inr 0)) (ρ.1 (.inl 0)) := by
      have h2 := ρ.2
      exact Commute.symm
        (by simpa [commutatorProduct, commutatorElement_eq_one_iff_commute] using h2)
    have h3 (i : Loops 1) : Points.map ρ.eval (repPoint H 1 i) = ρ.1 i :=
      map_framedLift_universalPoint ρ.1 i
    have h4 (e : H ⊗[ℂ] H) : ρ.eval (productMap (repPoint H 1 (.inr 0)).hom
        (repPoint H 1 (.inl 0)).hom e) = productMap (ρ.1 (.inr 0)).hom (ρ.1 (.inl 0)).hom e := by
      rw [apply_productMap, h3, h3]
    rw [map_sub, map_mul, map_conjAverage, h3, h3, h4, h4, sub_eq_zero]
    refine (mul_conjAverage_eq hμ fun m => ?_).symm
    have h5 := he (m * ρ.1 (.inl 0) * m⁻¹) (m * ρ.1 (.inr 0) * m⁻¹)
      (hρ'.symm.map (MulAut.conj m)) (by rwa [apply_conj hD])
    rwa [hσ, hσ, hf, hg, ← σ.apply_symm_apply e, hσ] at h5

end FurtherNotions.TorusCentre

end
