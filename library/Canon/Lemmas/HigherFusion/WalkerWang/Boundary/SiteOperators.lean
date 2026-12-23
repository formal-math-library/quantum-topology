/-
Operators of single two-level sites in the product representation.
-/
import Canon.Lemmas.HigherFusion.WalkerWang.Boundary.SectorModel
import Canon.Lemmas.Quantum.Lattice.QuasiLocalNet
import Mathlib.Analysis.CStarAlgebra.Spectrum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Operators of one site

At a site with two levels the matrices of size two are observables. A series of signs along a
sequence of such sites commutes with none of their flips, and the Cayley transform turns it into
a unitary with this property.

## Main definitions

* `Quantum.Lattice.siteMatrix`: the observable of a matrix at a site with two levels.
* `Quantum.Lattice.signAt`, `Quantum.Lattice.phaseAt`, `Quantum.Lattice.flipAt`: three of them.

## Main results

* `Quantum.Lattice.exists_tail`
* `Quantum.Lattice.exists_unitary_of_selfAdjoint`
-/

namespace Quantum.Lattice

variable {V : Type} [DecidableEq V] {d : V → ℕ}

/-- The configurations of one site with two levels are two. -/
def siteEquiv (s : V) (h : d s = 2) : (∀ x : ({s} : Finset V), Fin (d x)) ≃ Fin 2 where
  toFun a := Fin.cast h (a ⟨s, Finset.mem_singleton_self s⟩)
  invFun k x := Fin.cast (by rw [Finset.mem_singleton.1 x.2, h]) k
  left_inv a := by
    funext ⟨y, hy⟩
    obtain rfl := Finset.mem_singleton.1 hy
    exact Fin.ext rfl
  right_inv k := Fin.ext rfl

/-- A matrix of size two as an observable of one site. -/
noncomputable def siteMatrix (s : V) (h : d s = 2) :
    Matrix (Fin 2) (Fin 2) ℂ →⋆ₐ[ℂ] configAlgebra d where
  toFun m := configEmbed d {s} (Matrix.toEuclideanCLM (𝕜 := ℂ)
    (m.submatrix (siteEquiv s h) (siteEquiv s h)))
  map_one' := by simp [Matrix.submatrix_one_equiv]
  map_mul' m m' := by rw [← map_mul, ← map_mul, Matrix.submatrix_mul_equiv]
  map_zero' := by simp
  map_add' m m' := by rw [← map_add, ← map_add, Matrix.submatrix_add]; rfl
  commutes' r := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    simp only [Matrix.submatrix_smul, Pi.smul_apply, Matrix.submatrix_one_equiv, map_smul, map_one]
  map_star' m := by
    rw [← map_star, ← map_star]
    rfl

/-- The phases `1` and `-1` on the two levels. -/
noncomputable def signAt (s : V) (h : d s = 2) : configAlgebra d :=
  siteMatrix s h !![1, 0; 0, -1]

/-- The phases `1` and `i` on the two levels. -/
noncomputable def phaseAt (s : V) (h : d s = 2) : configAlgebra d :=
  siteMatrix s h !![1, 0; 0, Complex.I]

/-- The exchange of the two levels. -/
noncomputable def flipAt (s : V) (h : d s = 2) : configAlgebra d :=
  siteMatrix s h !![0, 1; 1, 0]

/-- The products of these observables. -/
theorem siteMatrix_products (s : V) (h : d s = 2) :
    signAt s h * signAt s h = 1 ∧ flipAt s h * flipAt s h = 1 ∧
      signAt s h * flipAt s h = -(flipAt s h * signAt s h) ∧
      star (phaseAt s h) * phaseAt s h = 1 ∧ phaseAt s h * star (phaseAt s h) = 1 ∧
      star (signAt s h) = signAt s h ∧ star (flipAt s h) = flipAt s h ∧
      phaseAt s h * phaseAt s h = signAt s h ∧
      flipAt s h * phaseAt s h * flipAt s h = Complex.I • star (phaseAt s h) := by
  simp only [signAt, phaseAt, flipAt, ← map_mul, ← map_star, ← map_neg, ← map_smul]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    first
    | (rw [← map_one (siteMatrix s h)]
       congr 1
       ext i j
       fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two])
    | (congr 1
       ext i j
       fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two])

open scoped Classical in
/-- An element of the matrix of such an observable between configurations that agree elsewhere. -/
theorem entry_siteMatrix (s : V) (h : d s = 2) (m : Matrix (Fin 2) (Fin 2) ℂ)
    (σ τ : FiniteConfig d) (hoff : ∀ y ≠ s, σ.1 y = τ.1 y) :
    entry ((siteMatrix s h m : configAlgebra d) : ConfigSpace d →L[ℂ] ConfigSpace d) σ τ =
      m (Fin.cast h (σ.1 s)) (Fin.cast h (τ.1 s)) := by
  change configOp _ (lp.single 2 τ 1) σ = _
  rw [configOp_apply_single, if_pos fun y hy => hoff y (Finset.mem_singleton.not.1 hy),
    opMatrix, StarAlgEquiv.symm_apply_apply]
  rfl

/-- The observables at different sites commute. -/
theorem commute_siteMatrix (hd : ∀ x, 1 ≤ d x) {s t : V} (h : d s = 2) (h' : d t = 2)
    (hst : s ≠ t) (m m' : Matrix (Fin 2) (Fin 2) ℂ) :
    Commute (siteMatrix s h m) (siteMatrix t h' m') :=
  (isQuasiLocalAlgebra_configEmbed hd).commute_apply (Finset.disjoint_singleton.2 hst) _ _

/-- The sign and the flip at one site do not commute. -/
theorem not_commute_signAt_flipAt (hd : ∀ x, 1 ≤ d x) (s : V) (h : d s = 2) :
    ¬Commute (signAt s h) (flipAt s h) := by
  intro hc
  have hinj : Function.Injective (siteMatrix s h) := fun a b hab => by
    have h2 := (isQuasiLocalAlgebra_configEmbed hd).injective {s} hab
    have h3 := EquivLike.injective (Matrix.toEuclideanCLM (𝕜 := ℂ)) h2
    ext i j
    simpa using congrFun (congrFun h3 ((siteEquiv s h).symm i)) ((siteEquiv s h).symm j)
  have h1 := hc.eq
  simp only [signAt, flipAt, ← map_mul] at h1
  have h2 := congrFun (congrFun (hinj h1) 0) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h2
  norm_num at h2

/-- The algebra is not zero where some site has two levels. -/
theorem nontrivial_configAlgebra (hd : ∀ x, 1 ≤ d x) (s : V) (h : d s = 2) :
    Nontrivial (configAlgebra d) :=
  nontrivial_of_ne _ _ (not_commute_signAt_flipAt hd s h)

/-- A series of signs along a sequence of sites commutes with none of their flips. -/
theorem exists_tail (hd : ∀ x, 1 ≤ d x) (f : ℕ → V) (hf : Function.Injective f)
    (h2 : ∀ n, d (f n) = 2) (K : StarSubalgebra ℂ (configAlgebra d))
    (hK : IsClosed (K : Set (configAlgebra d))) (hmem : ∀ n, signAt (f n) (h2 n) ∈ K) :
    ∃ h ∈ K, IsSelfAdjoint h ∧ ∀ N, ¬Commute h (flipAt (f N) (h2 N)) := by
  have := nontrivial_configAlgebra hd (f 0) (h2 0)
  set z := fun n => signAt (f n) (h2 n) with hz
  have hz1 : ∀ n, ‖z n‖ = 1 := fun n => CStarRing.norm_of_mem_unitary <| Unitary.mem_iff.2 <| by
    obtain ⟨ha, -, -, -, -, hs, -⟩ := siteMatrix_products (f n) (h2 n)
    simp only [hz, hs, ha, and_self]
  have hsum : Summable fun n : ℕ => ((1 / 2 : ℝ) ^ n : ℂ) • z n := by
    refine Summable.of_norm ?_
    simp only [norm_smul, hz1, mul_one]
    simpa using summable_geometric_two
  refine ⟨∑' n : ℕ, ((1 / 2 : ℝ) ^ n : ℂ) • z n, ?_, ?_, fun N hN => ?_⟩
  · refine hK.mem_of_tendsto hsum.hasSum (Filter.Eventually.of_forall fun t => ?_)
    exact sum_mem fun n _ => SMulMemClass.smul_mem _ (hmem n)
  · rw [IsSelfAdjoint, tsum_star]
    refine tsum_congr fun n => ?_
    rw [star_smul, show star (z n) = z n from (siteMatrix_products _ _).2.2.2.2.2.1]
    simp
  set x := flipAt (f N) (h2 N) with hx
  have hkey := (hsum.hasSum.mul_right x).sub (hsum.hasSum.mul_left x)
  rw [hN.eq, sub_self] at hkey
  have hone := hasSum_single (f := fun n : ℕ =>
      ((1 / 2 : ℝ) ^ n : ℂ) • z n * x - x * (((1 / 2 : ℝ) ^ n : ℂ) • z n)) N fun n hn => by
    have hc : Commute (z n) x := commute_siteMatrix hd (h2 n) (h2 N) (fun e => hn (hf e)) _ _
    rw [smul_mul_assoc, mul_smul_comm, hc.eq, sub_self]
  have := hone.unique hkey
  rw [smul_mul_assoc, mul_smul_comm, ← smul_sub, smul_eq_zero, sub_eq_zero] at this
  exact not_commute_signAt_flipAt hd _ _ (this.resolve_left (by simp))

/-- The Cayley transform of a self-adjoint element commutes only with what that element commutes
with. -/
theorem exists_unitary_of_selfAdjoint {R : Type*} [CStarAlgebra R] {h : R}
    (hsa : IsSelfAdjoint h) :
    ∃ w : unitary R, ∀ x : R, Commute (w : R) x → Commute h x := by
  have hunit : IsUnit (1 - Complex.I • h) := by
    have : -Complex.I ∉ spectrum ℂ h := fun hm => by
      simpa [Complex.ext_iff] using hsa.mem_spectrum_eq_re hm
    rw [spectrum.notMem_iff] at this
    have := ((Units.mk0 Complex.I Complex.I_ne_zero).isUnit.map (algebraMap ℂ R)).mul this
    simpa [Algebra.algebraMap_eq_smul_one, mul_sub, smul_smul] using this
  obtain ⟨b, hb⟩ := hunit
  have hab : Commute (1 + Complex.I • h) (b : R) := by
    rw [hb]
    exact (Commute.one_left _).add_left ((Commute.one_right _).sub_right (Commute.refl _))
  have hstar : star (1 + Complex.I • h) = b := by
    rw [hb, star_add, star_one, star_smul, hsa.star_eq]
    simp [sub_eq_add_neg]
  set a := 1 + Complex.I • h with ha
  have hstar' : star (b : R) = a := by rw [← hstar, star_star]
  have hbinv : star (↑b⁻¹ : R) * a = 1 ∧ a * star (↑b⁻¹ : R) = 1 :=
    ⟨by rw [← hstar', ← star_mul, Units.mul_inv, star_one],
      by rw [← hstar', ← star_mul, Units.inv_mul, star_one]⟩
  have hcomm' : Commute a (↑b⁻¹ : R) := hab.units_inv_right
  refine ⟨⟨a * ↑b⁻¹, Unitary.mem_iff.2 ⟨?_, ?_⟩⟩, fun x hx => ?_⟩
  · rw [star_mul, hstar, mul_assoc, ← mul_assoc (b : R), ← hab.eq, mul_assoc, Units.mul_inv,
      mul_one, hbinv.1]
  · rw [star_mul, hstar, hcomm'.eq, mul_assoc, ← mul_assoc a, hbinv.2, one_mul, Units.inv_mul]
  have h4 : a * ↑b⁻¹ + 1 = (2 : ℂ) • (↑b⁻¹ : R) := by
    calc a * ↑b⁻¹ + 1 = (a + b) * ↑b⁻¹ := by rw [add_mul a, Units.mul_inv]
      _ = _ := by rw [hb, ha, show (1 + Complex.I • h) + (1 - Complex.I • h) =
          (2 : ℂ) • (1 : R) by rw [two_smul]; abel, smul_mul_assoc, one_mul]
  have h5 : Commute (↑b⁻¹ : R) x := by
    have := (hx.add_left (Commute.one_left x)).smul_left (1 / 2 : ℂ)
    rw [h4, smul_smul] at this
    simpa using this
  have := ((Commute.one_left x).sub_left h5.units_inv_left).smul_left (-Complex.I)
  rw [inv_inv, hb, sub_sub_cancel, smul_smul] at this
  simpa using this

end Quantum.Lattice
