/-
Homogeneous polynomials over the cohomology of a space.
-/
import Canon.Lemmas.GromovWitten.VirtualClass.FixedForm
import Canon.Lemmas.GromovWitten.VirtualClass.SidesEuler

/-!
# Total degrees

The equivariant cohomology of a space with the trivial action of the multiplicative group consists
of the polynomials in the parameter over its cohomology.  The parameter has degree two.

## Main definitions

* `GromovWitten.totalDegree`: the polynomials of a given degree.

## Main results

* `GromovWitten.mul_mem_totalDegree`: products.
* `GromovWitten.fixedPullback_mem_totalDegree`: the value of a class on fixed points.
* `GromovWitten.VertexChart.sidesEuler_mem_totalDegree`: the Euler class of the residues and the
  branch points at the vertices of a graph.
-/

open AlgebraicTopology Polynomial Set StableMappingClass StableMappingClass.Moduli
  StableMappingClass.Recon

noncomputable section

namespace GromovWitten

section TotalDegree

variable {B B' : Type*} [TopologicalSpace B] [TopologicalSpace B']

variable (B) in
/-- The polynomials of **total degree** `n` over the cohomology of a space, with the parameter in
degree two. -/
def totalDegree (n : ℕ) : Submodule ℂ (ComplexCohomology B)[X] :=
  .span ℂ {f | ∃ i j a, i + 2 * j = n ∧ f = monomial j (ComplexCohomology.of i a)}

/-- The monomials with homogeneous coefficients. -/
theorem monomial_mem_totalDegree {i j n : ℕ} (h : i + 2 * j = n) (a : singularCohomologyB ℂ B ℂ i) :
    monomial j (ComplexCohomology.of i a) ∈ totalDegree B n :=
  Submodule.subset_span ⟨i, j, a, h, rfl⟩

/-- A polynomial has total degree `n` if and only if its coefficients have the right degrees. -/
theorem mem_totalDegree_iff {n : ℕ} {f : (ComplexCohomology B)[X]} :
    f ∈ totalDegree B n ↔ ∀ i j, f.coeff j i ≠ 0 → i + 2 * j = n := by
  classical
  refine ⟨fun hf i j => ?_, fun h => ?_⟩
  · contrapose!
    intro hn
    induction hf using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨k, l, a, h, rfl⟩ := hf
      rw [coeff_monomial]
      split_ifs with hl
      · exact DirectSum.of_eq_of_ne _ _ _ (by omega)
      · rfl
    | zero => rfl
    | add f g _ _ hf hg => rw [coeff_add, DirectSum.add_apply, hf, hg, add_zero]
    | smul t f _ hf => rw [coeff_smul, DirectSum.smul_apply, hf, smul_zero]
  · rw [f.as_sum_support]
    refine Submodule.sum_mem _ fun j _ => ?_
    rw [← DirectSum.sum_support_of (f.coeff j), map_sum]
    refine Submodule.sum_mem _ fun i hi => monomial_mem_totalDegree (h i j ?_) _
    simpa using hi

/-- Total degrees add up in products. -/
theorem mul_mem_totalDegree {m n : ℕ} {f g : (ComplexCohomology B)[X]} (hf : f ∈ totalDegree B m)
    (hg : g ∈ totalDegree B n) : f * g ∈ totalDegree B (m + n) := by
  have h := Submodule.mul_mem_mul hf hg
  rw [totalDegree, totalDegree, Submodule.span_mul_span] at h
  refine Submodule.span_mono ?_ h
  rintro _ ⟨_, ⟨i, j, a, rfl, rfl⟩, _, ⟨k, l, b, rfl, rfl⟩, rfl⟩
  refine ⟨i + k, j + l, GradedMonoid.GMul.mul a b, by omega, ?_⟩
  refine (monomial_mul_monomial ..).trans (congrArg _ (DirectSum.of_mul_of a b))

/-- Homomorphisms that keep the degrees of classes keep total degrees. -/
theorem map_mem_totalDegree {φ : ComplexCohomology B →ₐ[ℂ] ComplexCohomology B'}
    (hφ : ∀ i a, IsPureDegree i (φ (ComplexCohomology.of i a))) {n : ℕ}
    {f : (ComplexCohomology B)[X]} (hf : f ∈ totalDegree B n) :
    f.map φ.toRingHom ∈ totalDegree B' n := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨i, j, a, h, rfl⟩ := hf
    obtain ⟨b, hb⟩ := hφ i a
    rw [Polynomial.map_monomial]
    exact mem_of_eq_of_mem (congrArg _ hb) (monomial_mem_totalDegree h b)
  | zero => simp
  | add f g _ _ hf hg =>
    rw [Polynomial.map_add]
    exact add_mem hf hg
  | smul t f _ hf => exact mem_of_eq_of_mem (map_smul (mapAlgHom φ) t f) (Submodule.smul_mem _ t hf)

/-- The polynomial of a class of degree `n` has total degree `n`. -/
theorem fixedPullback_mem_totalDegree {P F : Type} [TopologicalSpace P]
    [MulAction (Unit → ℂˣ) P] [TopologicalSpace F] {φ : C(F, P)}
    (hφ : ∀ (t : Unit → ℂˣ) y, t • φ y = φ y) {n : ℕ}
    {x : ComplexCohomology (HomotopyQuotient Unit P)} (hx : IsPureDegree n x) :
    fixedPullback φ hφ x ∈ totalDegree F n := by
  obtain ⟨a, ha⟩ := hx.pullback (borelInclusion φ hφ)
  rw [fixedPullback_apply, ha]
  exact mem_totalDegree_iff.2 fun i j h => add_eq_of_coeff_ne_zero a h

/-- A linear form on the classes of degree `d` takes a polynomial of total degree `n` to a multiple
of one power of the parameter. -/
theorem coeff_coeffForm_eq_zero {I : ComplexCohomology B →ₗ[ℂ] ℂ} {d n : ℕ}
    (hI : ∀ i (a : singularCohomologyB ℂ B ℂ i), i ≠ d → I (ComplexCohomology.of i a) = 0)
    {f : (ComplexCohomology B)[X]} (hf : f ∈ totalDegree B n) {k : ℕ} (hk : d + 2 * k ≠ n) :
    (coeffForm I f).coeff k = 0 := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨i, j, a, h, rfl⟩ := hf
    rw [coeffForm_monomial, coeff_monomial]
    split_ifs with hj
    · exact hI i a (by omega)
    · rfl
  | zero => simp
  | add f g _ _ hf hg => rw [map_add, coeff_add, hf, hg, add_zero]
  | smul t f _ hf => rw [map_smul, coeff_smul, hf, smul_zero]

end TotalDegree

/-- The Euler class of an equivariant map has twice the difference of the ranks as its total
degree. -/
theorem Orbibundle.IsMapEuler.mem_totalDegree {B : Type} [TopologicalSpace B] [CompactSpace B]
    [Nonempty B] {D D' v f : ℕ} {chart : B → OrbifoldChart D B} {chart' : B → OrbifoldChart D' B}
    {w : Fin v → ℕ} {w' : Fin f → ℕ} {E : Orbibundle chart w} {F : Orbibundle chart' w'}
    {H : C(E.Total, F.Total)} {a : (ComplexCohomology B)[X]} (h : IsMapEuler E F H a) :
    a ∈ totalDegree B (2 * (f - v)) := by
  obtain ⟨-, k, c, hk, rfl, -⟩ := h
  rw [← hk, Nat.add_sub_cancel]
  exact mem_totalDegree_iff.2 fun i j h => add_eq_of_coeff_ne_zero _ h

section Even

variable {B B' : Type 1} [TopologicalSpace B] [TopologicalSpace B'] {n : ℕ}

/-- The parameter may be replaced by a multiple. -/
theorem map_comp_mem_totalDegree {p : (evenRing B)[X]}
    (hp : p.map (evenRing B).val.toRingHom ∈ totalDegree B n) (c : ℂ) :
    (p.comp (C (algebraMap ℂ _ c) * X)).map (evenRing B).val.toRingHom ∈ totalDegree B n := by
  rw [mem_totalDegree_iff] at hp ⊢
  refine fun i j h => hp i j fun h0 => h ?_
  rw [coeff_map] at h0 ⊢
  rw [comp_C_mul_X_coeff, ← map_pow, ← Algebra.commutes, ← Algebra.smul_def]
  refine (congrArg (fun y : ComplexCohomology B => y i)
    (map_smul (evenRing B).val (c ^ j) (p.coeff j))).trans ?_
  exact (congrArg (c ^ j • ·) h0).trans (smul_zero _)

/-- The coefficients may be pulled back. -/
theorem map_evenPullback_mem_totalDegree (f : C(B', B)) {p : (evenRing B)[X]}
    (hp : p.map (evenRing B).val.toRingHom ∈ totalDegree B n) :
    (p.map (evenPullback f).toRingHom).map (evenRing B').val.toRingHom ∈ totalDegree B' n := by
  have h := map_mem_totalDegree (φ := ComplexCohomology.pullback f)
    (fun i a => IsPureDegree.pullback f ⟨a, rfl⟩) hp
  rw [Polynomial.map_map] at h ⊢
  exact h

end Even

namespace VertexChart

open StableNodalCurve (Moduli)

/-- The Euler class for several vertices has the dimension of the moduli spaces as its total
degree. -/
theorem familyEuler_mem_totalDegree {N m : ℕ} {g n r : Fin N → ℕ}
    (X : ∀ i, VertexChart (g i) (n i) m (r i)) (hg : ∀ i, 2 < 2 * g i + n i) (hm : 0 < m) :
    (familyEuler X hg hm).map (evenRing _).val.toRingHom ∈
      totalDegree (∀ i, Moduli (g i) (n i)) (2 * ∑ i, (3 * g i + n i - 3)) := by
  have : ∀ i, Nonempty (SmallModuli (g i) (n i)) := fun i => nonempty_smallModuli (hg i)
  obtain ⟨a, ha, hp⟩ := (existsUnique_isFamilyEuler X hg hm).choose_spec.1
  obtain ⟨q, hq, hqs⟩ := (Orbibundle.IsBranchDivisor.pi fun i =>
    (X i).isBranchDivisor (hg i) hm).exists_extension hm
  have h := (ha q hq hqs).mem_totalDegree
  have hv : ∑ i, Fintype.card (X i).coord + ∑ i, (3 * g i + n i - 3) =
      ∑ i, Fintype.card (Fin (g i)) + ∑ i, r i := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [(X i).card_coord, Fintype.card_fin]
  rw [← hv, Nat.add_sub_cancel_left] at h
  exact mem_of_eq_of_mem hp
    (map_mem_totalDegree (fun _ y => ⟨_, cohomologyRingTransport_of _ _ y⟩) h)

/-- **The Euler class for the vertices over `0` and over `∞`** has the dimension of the moduli
spaces as its total degree. -/
theorem sidesEuler_mem_totalDegree {a b m : ℕ} {g n r : Fin a ⊕ Fin b → ℕ}
    (X : ∀ v, VertexChart (g v) (n v) m (r v)) (hg : ∀ v, 2 < 2 * g v + n v) (hm : 0 < m) :
    (sidesEuler X hg hm).map (evenRing _).val.toRingHom ∈
      totalDegree (∀ v, Moduli (g v) (n v)) (2 * ∑ v, (3 * g v + n v - 3)) := by
  rw [sidesEuler, Polynomial.map_mul, Fintype.sum_sum_type, mul_add]
  exact mul_mem_totalDegree
    (map_comp_mem_totalDegree (map_evenPullback_mem_totalDegree _
      (familyEuler_mem_totalDegree _ _ hm)) _)
    (map_comp_mem_totalDegree (map_evenPullback_mem_totalDegree _
      (familyEuler_mem_totalDegree _ _ hm)) _)

end VertexChart

end GromovWitten
