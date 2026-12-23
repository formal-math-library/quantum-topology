import Mathlib.Algebra.Exact.Basic
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.LinearAlgebra.Finsupp.Supported
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal

/-!
# Residue fields bound the homology of free complexes

A complex of free modules over a commutative ring is given by a graded basis and a matrix of
square zero and degree `-1`.  Over a Noetherian ring such a complex has no homology above a
degree as soon as its reductions at all residue fields have none, whatever its size and without
a condition on boundedness.

The coefficient modules without homology above a degree are closed under extensions, kernels of
surjections between them and unions of finitely generated submodules.  So by Noetherian induction
on a prime `P` the sequence `0 → A ⧸ P → κ(P) → torsion → 0` puts `A ⧸ P` among them.

## Main definitions and results

* `LanglandsTheory.coeffDiff`: the differential with coefficients in a module.
* `LanglandsTheory.ExactAbove`: no homology above a degree.
* `LanglandsTheory.exactAbove_of_residueField`: detection at residue fields.
-/

universe u w

namespace LanglandsTheory

variable {A : Type u} [CommRing A] {ι : Type w}

/-- The endomorphism of `ι →₀ N` given by a matrix over `A`. -/
noncomputable def coeffDiff (c : ι → ι →₀ A) (N : Type u) [AddCommGroup N] [Module A N] :
    (ι →₀ N) →ₗ[A] (ι →₀ N) :=
  Finsupp.lsum A fun i => (c i).sum fun j a => a • Finsupp.lsingle j

variable {c : ι → ι →₀ A} {N N₁ N₂ N₃ : Type u} [AddCommGroup N] [Module A N] [AddCommGroup N₁]
  [Module A N₁] [AddCommGroup N₂] [Module A N₂] [AddCommGroup N₃] [Module A N₃]

/-- The differential on one basis element. -/
theorem coeffDiff_single (i : ι) (x : N) :
    coeffDiff c N (Finsupp.single i x) = (c i).sum fun j a => Finsupp.single j (a • x) := by
  rw [coeffDiff, Finsupp.lsum_single]
  simp [Finsupp.sum, LinearMap.sum_apply, Finsupp.smul_single]

/-- The endomorphisms of a matrix commute with maps of coefficients. -/
theorem coeffDiff_mapRange (f : N₁ →ₗ[A] N₂) (z : ι →₀ N₁) :
    coeffDiff c N₂ (Finsupp.mapRange.linearMap f z) =
      Finsupp.mapRange.linearMap f (coeffDiff c N₁ z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | single i x =>
    simp [coeffDiff_single, Finsupp.sum, Finsupp.mapRange_single, map_sum]

/-- A matrix of square zero gives square zero with all coefficients. -/
theorem coeffDiff_coeffDiff (hd : ∀ i, coeffDiff c A (c i) = 0) (z : ι →₀ N) :
    coeffDiff c N (coeffDiff c N z) = 0 := by
  induction z using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy, add_zero]
  | single i x =>
    have h : coeffDiff c A (Finsupp.single i (1 : A)) = c i := by
      simp [coeffDiff_single]
    have e : Finsupp.single i x =
        Finsupp.mapRange.linearMap (LinearMap.toSpanSingleton A N x) (Finsupp.single i 1) := by
      simp
    rw [e, coeffDiff_mapRange, coeffDiff_mapRange, h, hd, map_zero]

variable (deg : ι → ℤ)

/-- The combinations of the basis elements of degree `n`. -/
abbrev degPart (N : Type u) [AddCommGroup N] [Module A N] (n : ℤ) : Submodule A (ι →₀ N) :=
  Finsupp.supported N A {i | deg i = n}

variable {deg}

/-- A matrix of degree `-1` lowers degrees by one. -/
theorem coeffDiff_mem (hdeg : ∀ i j, c i j ≠ 0 → deg j = deg i - 1) {n : ℤ} {z : ι →₀ N}
    (hz : z ∈ degPart (A := A) deg N n) : coeffDiff c N z ∈ degPart (A := A) deg N (n - 1) := by
  rw [← z.sum_single, Finsupp.sum, map_sum]
  refine Submodule.sum_mem _ fun i hi => ?_
  rw [coeffDiff_single]
  refine Submodule.sum_mem _ fun j hj => Finsupp.single_mem_supported A _ ?_
  show deg j = n - 1
  rw [hdeg i j (Finsupp.mem_support_iff.1 hj),
    show deg i = n from (Finsupp.mem_supported A z).1 hz hi]

variable (c deg)

/-- The complex of the matrix with coefficients in `N` has no homology above degree `m`. -/
def ExactAbove (m : ℤ) (N : Type u) [AddCommGroup N] [Module A N] : Prop :=
  ∀ n, m < n → ∀ z ∈ degPart (A := A) deg N n, coeffDiff c N z = 0 →
    ∃ w ∈ degPart (A := A) deg N (n + 1), coeffDiff c N w = z

variable {c deg}

/-- A combination with values in the image of a map comes from one of the same degree. -/
theorem exists_mapRange_eq (f : N₁ →ₗ[A] N₂) {n : ℤ} {z : ι →₀ N₂}
    (hz : z ∈ degPart (A := A) deg N₂ n) (h : ∀ i, z i ∈ LinearMap.range f) :
    ∃ y ∈ degPart (A := A) deg N₁ n, Finsupp.mapRange.linearMap f y = z := by
  classical
  have h' : ∀ y : N₂, ∃ x : N₁, (y ∈ LinearMap.range f → f x = y) ∧ (y = 0 → x = 0) := fun y => by
    by_cases hy : y = 0
    · exact ⟨0, fun _ => by rw [map_zero, hy], fun _ => rfl⟩
    · by_cases hy' : y ∈ LinearMap.range f
      · obtain ⟨x, hx⟩ := hy'
        exact ⟨x, fun _ => hx, fun h => absurd h hy⟩
      · exact ⟨0, fun h => absurd h hy', fun _ => rfl⟩
  choose g hg hg₀ using h'
  refine ⟨z.mapRange g (hg₀ 0 rfl), (Finsupp.mem_supported A _).2 ?_, Finsupp.ext fun i => ?_⟩
  · exact (Finset.coe_subset.2 Finsupp.support_mapRange).trans ((Finsupp.mem_supported A z).1 hz)
  · simpa using hg (z i) (h i)

/-- Maps of coefficients keep degrees. -/
theorem mapRange_mem {f : N₁ →ₗ[A] N₂} {n : ℤ} {z : ι →₀ N₁}
    (hz : z ∈ degPart (A := A) deg N₁ n) :
    Finsupp.mapRange.linearMap f z ∈ degPart (A := A) deg N₂ n :=
  (Finsupp.mem_supported A _).2
    ((Finset.coe_subset.2 (Finsupp.support_mapRange (hf := map_zero f))).trans
      ((Finsupp.mem_supported A z).1 hz))

namespace ExactAbove

variable {m : ℤ}

/-- A zero module is exact above every degree. -/
theorem of_subsingleton [Subsingleton N] : ExactAbove c deg m N := fun _ _ _ _ _ =>
  ⟨0, zero_mem _, Subsingleton.elim _ _⟩

/-- Exactness above a degree passes along isomorphisms of coefficients. -/
theorem of_linearEquiv (e : N₁ ≃ₗ[A] N₂) (h : ExactAbove c deg m N₁) : ExactAbove c deg m N₂ := by
  intro n hn z hz hdz
  obtain ⟨w, hw, hdw⟩ := h n hn (Finsupp.mapRange.linearMap e.symm.toLinearMap z)
    (mapRange_mem hz) (by rw [coeffDiff_mapRange, hdz, map_zero])
  refine ⟨Finsupp.mapRange.linearMap e.toLinearMap w, mapRange_mem hw, ?_⟩
  rw [coeffDiff_mapRange, hdw]
  ext i
  simp

variable (hd : ∀ i, coeffDiff c A (c i) = 0) (hdeg : ∀ i j, c i j ≠ 0 → deg j = deg i - 1)
  {f : N₁ →ₗ[A] N₂} {g : N₂ →ₗ[A] N₃}

include hd hdeg in
/-- Exactness above a degree passes to extensions. -/
theorem of_exact (hf : Function.Injective f) (hg : Function.Surjective g)
    (hfg : Function.Exact f g) (h₁ : ExactAbove c deg m N₁) (h₃ : ExactAbove c deg m N₃) :
    ExactAbove c deg m N₂ := by
  intro n hn z hz hdz
  obtain ⟨w₃, hw₃, hdw₃⟩ := h₃ n hn (Finsupp.mapRange.linearMap g z) (mapRange_mem hz)
    (by rw [coeffDiff_mapRange, hdz, map_zero])
  obtain ⟨w, hw, rfl⟩ := exists_mapRange_eq g hw₃ fun i => hg _
  rw [coeffDiff_mapRange] at hdw₃
  have hdw : coeffDiff c N₂ w ∈ degPart (A := A) deg N₂ n := by
    simpa using coeffDiff_mem hdeg hw
  obtain ⟨y, hy, hfy⟩ := exists_mapRange_eq f (sub_mem hz hdw) fun i => (hfg _).1 (by
    have := DFunLike.congr_fun hdw₃ i
    simpa [sub_eq_zero] using this.symm)
  obtain ⟨x, hx, hdx⟩ := h₁ n hn y hy (Finsupp.mapRange_injective f (map_zero f) hf (by
    show Finsupp.mapRange.linearMap f (coeffDiff c N₁ y) = Finsupp.mapRange.linearMap f 0
    rw [← coeffDiff_mapRange, hfy, map_sub, hdz, coeffDiff_coeffDiff hd, sub_zero, map_zero]))
  refine ⟨w + Finsupp.mapRange.linearMap f x, add_mem hw (mapRange_mem hx), ?_⟩
  rw [map_add, coeffDiff_mapRange, hdx, hfy, add_sub_cancel]

include hd hdeg in
/-- Where the quotient is exact above a degree, a chain of the kernel above it that bounds in the
middle bounds in the kernel. -/
theorem exists_of_mapRange (hf : Function.Injective f) (hg : Function.Surjective g)
    (hfg : Function.Exact f g) (h₃ : ExactAbove c deg m N₃) {n : ℤ} (hn : m < n + 1)
    {z : ι →₀ N₁} {w : ι →₀ N₂} (hw : w ∈ degPart (A := A) deg N₂ (n + 1))
    (hdw : coeffDiff c N₂ w = Finsupp.mapRange.linearMap f z) :
    ∃ y ∈ degPart (A := A) deg N₁ (n + 1), coeffDiff c N₁ y = z := by
  obtain ⟨u, hu, hdu⟩ := h₃ (n + 1) hn (Finsupp.mapRange.linearMap g w) (mapRange_mem hw)
    (by
      rw [coeffDiff_mapRange, hdw]
      ext i
      simp [hfg.apply_apply_eq_zero])
  obtain ⟨v, hv, rfl⟩ := exists_mapRange_eq g hu fun i => hg _
  rw [coeffDiff_mapRange] at hdu
  have hdv : coeffDiff c N₂ v ∈ degPart (A := A) deg N₂ (n + 1) := by
    simpa using coeffDiff_mem hdeg hv
  obtain ⟨y, hy, hfy⟩ := exists_mapRange_eq f (sub_mem hw hdv) fun i => (hfg _).1 (by
    have := DFunLike.congr_fun hdu i
    simpa [sub_eq_zero] using this.symm)
  refine ⟨y, hy, Finsupp.mapRange_injective f (map_zero f) hf ?_⟩
  show Finsupp.mapRange.linearMap f (coeffDiff c N₁ y) = Finsupp.mapRange.linearMap f z
  rw [← coeffDiff_mapRange, hfy, map_sub, hdw, coeffDiff_coeffDiff hd, sub_zero]

include hd hdeg in
/-- Exactness above a degree passes to kernels of surjections. -/
theorem of_exact_left (hf : Function.Injective f) (hg : Function.Surjective g)
    (hfg : Function.Exact f g) (h₂ : ExactAbove c deg m N₂) (h₃ : ExactAbove c deg m N₃) :
    ExactAbove c deg m N₁ := by
  intro n hn z hz hdz
  obtain ⟨w, hw, hdw⟩ := h₂ n hn (Finsupp.mapRange.linearMap f z) (mapRange_mem hz)
    (by rw [coeffDiff_mapRange, hdz, map_zero])
  exact exists_of_mapRange hd hdeg hf hg hfg h₃ (by omega) hw hdw

/-- Exactness above a degree is tested on finitely generated submodules. -/
theorem of_fg (h : ∀ N' : Submodule A N, N'.FG → ExactAbove c deg m N') :
    ExactAbove c deg m N := by
  classical
  intro n hn z hz hdz
  obtain ⟨y, hy, hyz⟩ := exists_mapRange_eq (Submodule.span A (z.frange : Set N)).subtype hz
    fun i => by
      rw [Submodule.range_subtype]
      by_cases hi : z i = 0
      · rw [hi]
        exact zero_mem _
      · exact Submodule.subset_span (Finsupp.mem_frange.2 ⟨hi, i, rfl⟩)
  obtain ⟨w, hw, hdw⟩ := h _ ⟨_, rfl⟩ n hn y hy
    (Finsupp.mapRange_injective (Submodule.span A (z.frange : Set N)).subtype (map_zero _)
      (Submodule.injective_subtype _) (by
        show Finsupp.mapRange.linearMap _ (coeffDiff c _ y) = Finsupp.mapRange.linearMap _ 0
        rw [← coeffDiff_mapRange, hyz, hdz, map_zero]))
  exact ⟨Finsupp.mapRange.linearMap _ w, mapRange_mem hw, by rw [coeffDiff_mapRange, hdw, hyz]⟩

end ExactAbove

variable {m : ℤ} [IsNoetherianRing A] (hd : ∀ i, coeffDiff c A (c i) = 0)
  (hdeg : ∀ i j, c i j ≠ 0 → deg j = deg i - 1)

include hd hdeg in
/-- A finitely generated module takes exactness from the primes over its annihilator. -/
theorem exactAbove_of_primes [Module.Finite A N]
    (h : ∀ Q : PrimeSpectrum A, Module.annihilator A N ≤ Q.asIdeal →
      ExactAbove c deg m (A ⧸ Q.asIdeal)) : ExactAbove c deg m N := by
  revert h
  induction ‹Module.Finite A N› using
    IsNoetherianRing.induction_on_isQuotientEquivQuotientPrime A with
  | subsingleton N => exact fun _ => .of_subsingleton
  | quotient N p e =>
    refine fun h => .of_linearEquiv e.symm (h p ?_)
    rw [e.annihilator_eq, Ideal.annihilator_quotient]
  | exact N₁ N₂ N₃ f g hf hg hfg h₁ h₃ =>
    exact fun h => .of_exact hd hdeg hf hg hfg
      (h₁ fun Q hQ => h Q ((LinearMap.annihilator_le_of_injective f hf).trans hQ))
      (h₃ fun Q hQ => h Q ((LinearMap.annihilator_le_of_surjective g hg).trans hQ))

include hd hdeg in
/-- A quotient by a prime takes exactness from the residue fields over it. -/
theorem exactAbove_quotient (h : ∀ Q : PrimeSpectrum A, ExactAbove c deg m Q.asIdeal.ResidueField)
    (P : PrimeSpectrum A) : ExactAbove c deg m (A ⧸ P.asIdeal) := by
  induction hI : P.asIdeal using WellFoundedGT.induction generalizing P with
  | ind I ih => ?_
  subst hI
  let κ := P.asIdeal.ResidueField
  let f : (A ⧸ P.asIdeal) →ₗ[A] κ :=
    (IsScalarTower.toAlgHom A (A ⧸ P.asIdeal) κ).toLinearMap
  refine .of_exact_left hd hdeg P.asIdeal.injective_algebraMap_quotient_residueField
    (Submodule.mkQ_surjective _) (LinearMap.exact_map_mkQ_range f) (h P)
    (.of_fg fun C hC => ?_)
  have : Module.Finite A C := .of_fg hC
  refine exactAbove_of_primes hd hdeg fun Q hQ => ih Q.asIdeal ?_ Q rfl
  have hP : P.asIdeal ≤ Module.annihilator A C := fun a ha => Module.mem_annihilator.2 fun x => by
    obtain ⟨y, hy⟩ := Submodule.mkQ_surjective _ x.1
    refine Subtype.ext ?_
    show a • x.1 = 0
    rw [← hy, ← map_smul, Algebra.smul_def, Ideal.algebraMap_residueField_eq_zero.2 ha, zero_mul,
      map_zero]
  have htors : ∀ x : C, ∃ a ∉ P.asIdeal, a • x = 0 := fun x => by
    obtain ⟨y, hy⟩ := Submodule.mkQ_surjective _ x.1
    obtain ⟨r, s, hs, rfl⟩ := IsFractionRing.div_surjective (A := A ⧸ P.asIdeal) y
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective r
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective s
    have hs' : s ∉ P.asIdeal := fun h' =>
      nonZeroDivisors.ne_zero hs (Ideal.Quotient.eq_zero_iff_mem.2 h')
    refine ⟨s, hs', Subtype.ext ?_⟩
    show s • x.1 = 0
    rw [← hy, ← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    refine ⟨Ideal.Quotient.mk _ r, ?_⟩
    show algebraMap (A ⧸ P.asIdeal) κ (Ideal.Quotient.mk _ r) = s • _
    rw [Algebra.smul_def]
    exact (mul_div_cancel₀ _ fun h' => hs' (Ideal.algebraMap_residueField_eq_zero.1 h')).symm
  obtain ⟨G, hG⟩ := Module.finite_def.1 this
  choose a ha ha₀ using htors
  have hann : ∏ x ∈ G, a x ∈ Module.annihilator A C := by
    rw [← Submodule.annihilator_top, ← hG, Submodule.mem_annihilator_span]
    rintro ⟨x, hx⟩
    obtain ⟨b, hb⟩ := Finset.dvd_prod_of_mem a hx
    rw [hb, mul_comm, mul_smul, ha₀, smul_zero]
  refine lt_of_le_of_ne (hP.trans hQ) fun e => ?_
  obtain ⟨x, -, hx⟩ := P.isPrime.prod_mem_iff.1 (e.ge (hQ hann))
  exact ha x hx

include hd hdeg in
/-- **Residue fields detect homology above a degree**, with coefficients in any module. -/
theorem exactAbove_of_residueField
    (h : ∀ Q : PrimeSpectrum A, ExactAbove c deg m Q.asIdeal.ResidueField)
    (N : Type u) [AddCommGroup N] [Module A N] : ExactAbove c deg m N := by
  refine .of_fg fun N' hN' => ?_
  have : Module.Finite A N' := .of_fg hN'
  exact exactAbove_of_primes hd hdeg fun Q _ => exactAbove_quotient hd hdeg h Q

end LanglandsTheory
