/-
Modules over a Frobenius algebra of finite projective dimension.
-/
import Mathlib.Algebra.Category.ModuleCat.ProjectiveDimension
import Mathlib.RingTheory.Finiteness.Projective

/-!
# Projective modules over a Frobenius algebra

Let `Λ` be an algebra over a commutative ring `R`, finite and projective as a module, with a linear
form `t` for which `a ↦ t (a ·)` is a bijection from `Λ` to the linear forms.  A module over `Λ`
that is projective over `R` and has finite projective dimension over `Λ` is projective over `Λ`.

The form gives elements `x i` and `y i` of `Λ` with `∑ t (y i * a) • x i = a`.  For an `R`-linear
map `g` between modules over `Λ` the sum `∑ x i • g (y i • ·)` is linear over `Λ`, and the identity
of a projective module is such a sum.  So a projective submodule with an `R`-linear projection onto
it has one that is linear over `Λ`.

## Main results

* `FurtherNotions.FrobeniusAlgebra.exists_leftInverse`: projective submodules that split over `R` split.
* `FurtherNotions.FrobeniusAlgebra.projective`: the theorem above.
-/

universe u v w

open CategoryTheory

namespace FurtherNotions.FrobeniusAlgebra

variable {R : Type u} {Λ : Type v} [CommRing R] [Ring Λ] [Algebra R Λ] {t : Λ →ₗ[R] R}

/-- A form `t` whose translates `t (a ·)` are all the linear forms, each once, has dual bases. -/
theorem exists_dualBases [Module.Finite R Λ] [Module.Projective R Λ]
    (h : Function.Bijective fun a : Λ => t ∘ₗ LinearMap.mulLeft R a) :
    ∃ (n : ℕ) (x y : Fin n → Λ), (∀ a, ∑ i, t (y i * a) • x i = a) ∧
      ∀ a, ∑ i, t (a * x i) • y i = a := by
  obtain ⟨n, f, g, -, -, hfg⟩ := Module.Finite.exists_comp_eq_id_of_projective R Λ
  choose y hy using fun i : Fin n => h.2 (LinearMap.proj i ∘ₗ g)
  have hy' : ∀ i a, t (y i * a) = g a i := fun i a => LinearMap.congr_fun (hy i) a
  have h1 : ∀ a, ∑ i, t (y i * a) • f (Pi.single i 1) = a := fun a => by
    have := LinearMap.congr_fun hfg a
    rw [LinearMap.comp_apply, LinearMap.id_apply] at this
    conv_rhs => rw [← this, LinearMap.pi_apply_eq_sum_univ f (g a)]
    simp only [hy']
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 2
    ext j
    simp [Pi.single_apply, eq_comm]
  refine ⟨n, fun i => f (Pi.single i 1), y, h1, fun a => h.1 (LinearMap.ext fun c => ?_)⟩
  simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, Finset.sum_mul, map_sum,
    smul_mul_assoc, map_smul, smul_eq_mul]
  conv_rhs => rw [← h1 c]
  simp only [Finset.mul_sum, map_sum, mul_smul_comm, map_smul, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

section Average

variable {n : ℕ} {x y : Fin n → Λ} (hx : ∀ a, ∑ i, t (y i * a) • x i = a)
  (hy : ∀ a, ∑ i, t (a * x i) • y i = a) {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
  [Module R X] [Module Λ X] [IsScalarTower R Λ X] [Module R Y] [Module Λ Y] [IsScalarTower R Λ Y]

/-- The linear map over `Λ` made from an `R`-linear one with dual bases. -/
def average (g : X →ₗ[R] Y) : X →ₗ[Λ] Y where
  toFun m := ∑ i, x i • g (y i • m)
  map_add' m m' := by simp [Finset.sum_add_distrib]
  map_smul' a m := by
    have h1 : ∀ i, g (y i • a • m) = ∑ j, t (y i * (a * x j)) • g (y j • m) := fun i => by
      conv_lhs => rw [smul_smul, ← hy (y i * a), Finset.sum_smul, map_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [smul_assoc, map_smul, mul_assoc]
    calc ∑ i, x i • g (y i • a • m)
        = ∑ i, ∑ j, (t (y i * (a * x j)) • x i) • g (y j • m) :=
          Finset.sum_congr rfl fun i _ => by
            rw [h1, Finset.smul_sum]
            exact Finset.sum_congr rfl fun j _ => by rw [smul_assoc, smul_comm]
      _ = ∑ j, (a * x j) • g (y j • m) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ => by rw [← Finset.sum_smul, hx]
      _ = a • ∑ i, x i • g (y i • m) := by simp only [Finset.smul_sum, smul_smul]

include hx in
/-- The identity of a projective module is an average. -/
theorem exists_average_eq (K : Type*) [AddCommGroup K] [Module R K] [Module Λ K]
    [IsScalarTower R Λ K] [Module.Projective Λ K] :
    ∃ e : K →ₗ[R] K, ∀ m, ∑ i, x i • e (y i • m) = m := by
  obtain ⟨s, hs⟩ := Module.projective_def'.1 ‹Module.Projective Λ K›
  let L : (K →₀ Λ) →ₗ[Λ] K := Finsupp.linearCombination Λ id
  refine ⟨L.restrictScalars R ∘ₗ Finsupp.mapRange.linearMap (Algebra.linearMap R Λ ∘ₗ t) ∘ₗ
    s.restrictScalars R, fun m => ?_⟩
  have h1 : ∑ i, x i • Finsupp.mapRange.linearMap (Algebra.linearMap R Λ ∘ₗ t) (s (y i • m)) =
      s m := by
    ext k
    simp only [Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply, map_smul,
      Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_apply, smul_eq_mul, LinearMap.comp_apply,
      Algebra.linearMap_apply]
    conv_rhs => rw [← hx (s m k)]
    exact Finset.sum_congr rfl fun i _ => by rw [← Algebra.commutes, ← Algebra.smul_def]
  calc _ = L (∑ i, x i •
        Finsupp.mapRange.linearMap (Algebra.linearMap R Λ ∘ₗ t) (s (y i • m))) := by
        rw [map_sum]
        exact Finset.sum_congr rfl fun i _ => (map_smul L _ _).symm
    _ = m := by rw [h1]; exact LinearMap.congr_fun hs m

include hx hy in
/-- **Projective submodules that split over the ground ring split.** -/
theorem exists_leftInverse [Module.Projective Λ X] (i : X →ₗ[Λ] Y) (r : Y →ₗ[R] X)
    (hr : ∀ k, r (i k) = k) : ∃ r' : Y →ₗ[Λ] X, ∀ k, r' (i k) = k := by
  obtain ⟨e, he⟩ := exists_average_eq hx X
  refine ⟨average hx hy (e ∘ₗ r), fun k => ?_⟩
  conv_rhs => rw [← he k]
  change ∑ j, x j • (e ∘ₗ r) (y j • i k) = _
  simp only [LinearMap.comp_apply, ← map_smul, hr]

end Average

/-- Projective modules over an algebra that is projective over the ground ring are projective over
the ground ring. -/
theorem projective_ground [Module.Projective R Λ] (P : Type*) [AddCommGroup P] [Module R P]
    [Module Λ P] [IsScalarTower R Λ P] [Module.Projective Λ P] : Module.Projective R P := by
  obtain ⟨s, hs⟩ := Module.projective_def'.1 ‹Module.Projective Λ P›
  have : Module.Projective R (P →₀ Λ) := by
    classical
    exact Module.Projective.of_equiv' (finsuppLequivDFinsupp (M := Λ) R).symm
  exact Module.Projective.of_split (s.restrictScalars R)
    ((Finsupp.linearCombination Λ id).restrictScalars R) (LinearMap.ext fun m =>
      LinearMap.congr_fun hs m)

section Quotient

variable {P M : Type*} [AddCommGroup P] [AddCommGroup M] [Module R P] [Module Λ P]
  [IsScalarTower R Λ P] [Module R M] [Module Λ M] [IsScalarTower R Λ M] [Module.Projective R M]
  {π : P →ₗ[Λ] M}

/-- The kernel of a map onto a module that is projective over the ground ring splits there. -/
theorem exists_retraction_ker (hπ : Function.Surjective π) :
    ∃ r : P →ₗ[R] LinearMap.ker π, ∀ k : LinearMap.ker π, r k = k := by
  obtain ⟨s, hs⟩ := (π.restrictScalars R).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.2 hπ)
  have hs' : ∀ m, π (s m) = m := fun m => LinearMap.congr_fun hs m
  refine ⟨{
      toFun p := ⟨p - s (π p), by rw [LinearMap.mem_ker, map_sub, hs', sub_self]⟩
      map_add' p q := Subtype.ext (by simp only [map_add, Submodule.coe_add]; abel)
      map_smul' c p := Subtype.ext (by
        have : π (c • p) = c • π p := map_smul (π.restrictScalars R) c p
        simp only [this, map_smul, RingHom.id_apply, Submodule.coe_smul_of_tower, smul_sub]) },
    fun k => Subtype.ext (by simp [LinearMap.mem_ker.1 k.2])⟩

/-- A quotient of a projective module by a projective submodule is projective, if it is projective
over the ground ring. -/
theorem projective_of_ker [Module.Finite R Λ] [Module.Projective R Λ]
    (h : Function.Bijective fun a : Λ => t ∘ₗ LinearMap.mulLeft R a) (hπ : Function.Surjective π)
    [Module.Projective Λ P] [Module.Projective Λ (LinearMap.ker π)] : Module.Projective Λ M := by
  obtain ⟨n, x, y, hx, hy⟩ := exists_dualBases h
  obtain ⟨r, hr⟩ := exists_retraction_ker (R := R) hπ
  obtain ⟨r', hr'⟩ := exists_leftInverse hx hy (LinearMap.ker π).subtype r hr
  let q : P →ₗ[Λ] P := LinearMap.id - (LinearMap.ker π).subtype ∘ₗ r'
  have hq : LinearMap.ker π ≤ LinearMap.ker q := fun k hk => by
    have : r' k = ⟨k, hk⟩ := hr' ⟨k, hk⟩
    simp [q, this]
  refine Module.Projective.of_split
    ((LinearMap.ker π).liftQ q hq ∘ₗ (π.quotKerEquivOfSurjective hπ).symm.toLinearMap) π
    (LinearMap.ext fun m => ?_)
  obtain ⟨p, rfl⟩ := hπ m
  have h1 : (π.quotKerEquivOfSurjective hπ).symm (π p) = Submodule.Quotient.mk p :=
    (LinearEquiv.symm_apply_eq _).2 rfl
  simp [h1, q]

end Quotient

/-- **Modules of finite projective dimension over a Frobenius algebra.**  Such a module is
projective if it is projective over the ground ring. -/
theorem projective [Module.Finite R Λ] [Module.Projective R Λ]
    (h : Function.Bijective fun a : Λ => t ∘ₗ LinearMap.mulLeft R a) [Small.{w} Λ] (d : ℕ)
    (M : Type w) [AddCommGroup M] [Module R M] [Module Λ M] [IsScalarTower R Λ M]
    [Module.Projective R M] (hd : HasProjectiveDimensionLE (ModuleCat.of Λ M) d) :
    Module.Projective Λ M := by
  induction d generalizing M with
  | zero =>
    exact (IsProjective.iff_projective M).2
      ((projective_iff_hasProjectiveDimensionLE_zero _).2 hd)
  | succ d ih =>
    obtain ⟨P, _, _, _, π, hπ⟩ : ∃ (P : Type w) (_ : AddCommGroup P) (_ : Module Λ P)
        (_ : Module.Projective Λ P) (π : P →ₗ[Λ] M), Function.Surjective π :=
      ⟨(Projective.over (ModuleCat.of Λ M) : ModuleCat Λ), inferInstance, inferInstance,
        inferInstance, (Projective.π (ModuleCat.of Λ M)).hom,
        (ModuleCat.epi_iff_surjective _).1 inferInstance⟩
    let : Module R P := Module.compHom P (algebraMap R Λ)
    have : IsScalarTower R Λ P := ⟨fun c a p => by
      rw [Algebra.smul_def, mul_smul]; rfl⟩
    have := projective_ground (R := R) (Λ := Λ) P
    obtain ⟨r, hr⟩ := exists_retraction_ker (R := R) hπ
    have : Module.Projective R (LinearMap.ker π) := Module.Projective.of_split
      ((LinearMap.ker π).subtype.restrictScalars R) r (LinearMap.ext hr)
    have := ih (LinearMap.ker π) (((LinearMap.shortExact_shortComplexKer
      hπ).hasProjectiveDimensionLT_X₃_iff d ((IsProjective.iff_projective P).1 ‹_›)).1 hd)
    exact projective_of_ker h hπ

end FurtherNotions.FrobeniusAlgebra
