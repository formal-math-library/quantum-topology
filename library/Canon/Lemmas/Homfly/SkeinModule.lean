/-
The HOMFLYPT skein module: relations, universal property, freeness for the 3-sphere.
-/
import Canon.Homfly.Invariant
import Canon.Homfly.SkeinModule
import Canon.Lemmas.Homfly.LinkInvariant
import Canon.Lemmas.Knot.TrivialKnot
import Canon.Lemmas.SkeinInduction.Ball
import Canon.Lemmas.SkeinInduction.KinkBall
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The HOMFLYPT skein module

The relations between the classes of links in `Homfly.SkeinModule.Over o R v z` and its universal
property, for any oriented manifold; and the structure of the module of the 3-sphere when `z` is
invertible and a HOMFLY polynomial `P` for the relation `v⁻¹ P(L₊) - v P(L₋) = z P(L₀)` exists:
the module is then free of rank one on the class of the empty link, and the class of a link `K`
with at least one component is `P(K)` times the class of the trivial knot.  The last section
reads these results in `Homfly.SkeinModule`, the module over `ℤ[v, v⁻¹, z, z⁻¹]`.

## Main results

* `Homfly.SkeinModule.Over.mk_skein`, `Homfly.SkeinModule.Over.mk_trivialKnot`: the defining
  relations.
* `Homfly.SkeinModule.Over.exists_lift`: the universal property.
* `Homfly.SkeinModule.Over.span_range_mk`: the classes of links span the module.
* `Homfly.SkeinModule.Over.mk_eq_smul_mk_unknot`: `K = P(K) T₁` in the 3-sphere, by skein
  induction.
* `Homfly.SkeinModule.Over.exists_basis`: the class of the empty link is a basis of the module of
  the 3-sphere.
* `Homfly.SkeinModule.mk_eq_smul_mk_unknot`, `Homfly.SkeinModule.mk_unknot_eq_smul_mk_empty`,
  `Homfly.SkeinModule.exists_basis`: the same for the module over `ℤ[v, v⁻¹, z, z⁻¹]`.
-/

open scoped Manifold ContDiff

namespace Homfly

namespace SkeinModule.Over

open Finsupp

section Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] (o : Manifold.Orientation I M) (R : Type*) [CommRing R] (v : Rˣ) (z : R)

/-- Equivalent oriented links have the same class in the skein module. -/
theorem mk_eq_of_equivalent {n : ℕ} {K K' : Knot.Link I M n} (h : K.Equivalent K') :
    mk o R v z K = mk o R v z K' := by
  have : LinkClass.of K = LinkClass.of K' := Quot.sound ⟨rfl, h⟩
  unfold mk
  rw [this]

/-- The class of a multiple of a generator of the free module on the classes of links. -/
theorem mk_single {n : ℕ} (K : Knot.Link I M n) (c : R) :
    (Submodule.Quotient.mk (single (LinkClass.of K) c) : SkeinModule.Over o R v z) =
      c • mk o R v z K := by
  have h : single (LinkClass.of K) c = c • single (LinkClass.of K) (1 : R) := by
    rw [smul_single, smul_eq_mul, mul_one]
  show (Submodule.Quotient.mk (single (LinkClass.of K) c) :
    (LinkClass I M →₀ R) ⧸ Submodule.span R (SkeinModule.relators o R v z)) =
      c • Submodule.Quotient.mk (single (LinkClass.of K) 1)
  rw [h, Submodule.Quotient.mk_smul]
  rfl

/-- The skein relation `v⁻¹ L₊ - v L₋ = z L₀` between the classes of the links of a skein
triple. -/
theorem mk_skein {n m : ℕ} {Kp Km : Knot.Link I M n} {K0 : Knot.Link I M m}
    (h : Knot.IsSkeinTriple o Kp Km K0) :
    ((v⁻¹ : Rˣ) : R) • mk o R v z Kp - (v : R) • mk o R v z Km = z • mk o R v z K0 := by
  have hmem : ((v⁻¹ : Rˣ) : R) • single (LinkClass.of Kp) (1 : R) -
      (v : R) • single (LinkClass.of Km) 1 - z • single (LinkClass.of K0) 1 ∈
      Submodule.span R (SkeinModule.relators o R v z) :=
    Submodule.subset_span (Or.inl ⟨n, m, Kp, Km, K0, h, rfl⟩)
  have h0 := (Submodule.Quotient.mk_eq_zero _).2 hmem
  rw [Submodule.Quotient.mk_sub, Submodule.Quotient.mk_sub, Submodule.Quotient.mk_smul,
    Submodule.Quotient.mk_smul, Submodule.Quotient.mk_smul, sub_eq_zero] at h0
  exact h0

/-- The relation `v⁻¹ ∅ - v ∅ = z T₁` between the classes of the empty link and of a trivial
knot. -/
theorem mk_trivialKnot (K : Knot.Link I M 0) {T : Knot.Link I M 1}
    (h : Knot.IsTrivialKnot o T) :
    ((v⁻¹ : Rˣ) : R) • mk o R v z K - (v : R) • mk o R v z K = z • mk o R v z T := by
  have hmem : ((v⁻¹ : Rˣ) : R) • single (LinkClass.of K) (1 : R) -
      (v : R) • single (LinkClass.of K) 1 - z • single (LinkClass.of T) 1 ∈
      Submodule.span R (SkeinModule.relators o R v z) :=
    Submodule.subset_span (Or.inr ⟨K, T, h, rfl⟩)
  have h0 := (Submodule.Quotient.mk_eq_zero _).2 hmem
  rw [Submodule.Quotient.mk_sub, Submodule.Quotient.mk_sub, Submodule.Quotient.mk_smul,
    Submodule.Quotient.mk_smul, Submodule.Quotient.mk_smul, sub_eq_zero] at h0
  exact h0

/-- The universal property of the skein module: a function on oriented links with values in an
`R`-module that is constant on classes of equivalent links and satisfies the skein relation and
the relation of the empty link with every trivial knot factors through the classes of links by a
linear map. -/
theorem exists_lift {N : Type*} [AddCommGroup N] [Module R N]
    (g : (n : ℕ) → Knot.Link I M n → N)
    (hg : ∀ (n : ℕ) (K K' : Knot.Link I M n), K.Equivalent K' → g n K = g n K')
    (hskein : ∀ (n m : ℕ) (Kp Km : Knot.Link I M n) (K0 : Knot.Link I M m),
      Knot.IsSkeinTriple o Kp Km K0 →
        ((v⁻¹ : Rˣ) : R) • g n Kp - (v : R) • g n Km = z • g m K0)
    (hempty : ∀ (K : Knot.Link I M 0) (T : Knot.Link I M 1), Knot.IsTrivialKnot o T →
      ((v⁻¹ : Rˣ) : R) • g 0 K - (v : R) • g 0 K = z • g 1 T) :
    ∃ φ : SkeinModule.Over o R v z →ₗ[R] N, ∀ (n : ℕ) (K : Knot.Link I M n),
      φ (mk o R v z K) = g n K := by
  let gc : LinkClass I M → N := Quot.lift (fun K => g K.1 K.2) (by
    rintro ⟨n, K⟩ ⟨n', K'⟩ ⟨h, e⟩
    cases h
    exact hg n K K' e)
  have hle : Submodule.span R (SkeinModule.relators o R v z) ≤
      LinearMap.ker (linearCombination R gc) := by
    rw [Submodule.span_le]
    rintro x (⟨n, m, Kp, Km, K0, hK, rfl⟩ | ⟨K, T, hT, rfl⟩)
    · rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, map_sub, map_smul, map_smul, map_smul,
        linearCombination_single, linearCombination_single, linearCombination_single, one_smul,
        one_smul, one_smul, sub_eq_zero]
      exact hskein n m Kp Km K0 hK
    · rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, map_sub, map_smul, map_smul, map_smul,
        linearCombination_single, linearCombination_single, one_smul, one_smul, sub_eq_zero]
      exact hempty K T hT
  refine ⟨(Submodule.span R (SkeinModule.relators o R v z)).liftQ _ hle, fun n K => ?_⟩
  show (Submodule.span R (SkeinModule.relators o R v z)).liftQ _ hle
    (Submodule.Quotient.mk (single (LinkClass.of K) 1)) = g n K
  rw [Submodule.liftQ_apply, linearCombination_single, one_smul]
  rfl

/-- The classes of the oriented links span the skein module. -/
theorem span_range_mk :
    Submodule.span R {x : SkeinModule.Over o R v z | ∃ (n : ℕ) (K : Knot.Link I M n),
      x = mk o R v z K} = ⊤ := by
  rw [eq_top_iff]
  rintro x -
  obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  induction f using Finsupp.induction_linear with
  | zero => exact Submodule.zero_mem _
  | add f g hf hg =>
    rw [Submodule.Quotient.mk_add]
    exact Submodule.add_mem _ hf hg
  | single c r =>
    obtain ⟨⟨n, K⟩, rfl⟩ := Quot.exists_rep c
    have h1 := mk_single o R v z K r
    unfold LinkClass.of at h1
    rw [h1]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨n, K, rfl⟩)

end Manifold

/-! ### The 3-sphere -/

variable {R : Type*} [CommRing R] {v : Rˣ} {z : R}

/-- **The class of a link of the 3-sphere is its HOMFLY polynomial times the class of the trivial
knot.**  If `z` is invertible and `P` is a HOMFLY polynomial for the relation
`v⁻¹ P(L₊) - v P(L₋) = z P(L₀)`, then every oriented link `K` of the 3-sphere with at least one
component satisfies `K = P(K) T₁` in the skein module, where `T₁` is the trivial knot. -/
theorem mk_eq_smul_mk_unknot (hz : IsUnit z)
    {P : (n : ℕ) → Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n.succ → R}
    (hP : IsHomflyPolynomial v⁻¹ z P) (n : ℕ)
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n.succ) :
    mk (Manifold.sphereOrientation 3) R v z K =
      P n K • mk (Manifold.sphereOrientation 3) R v z Knot.unknot.toSphere := by
  have hcurl := hP.unlink_succ
  obtain ⟨h1, h2, h3, -⟩ := hP
  rw [inv_inv] at h3 hcurl
  obtain ⟨z', hz'⟩ := hz.exists_left_inv
  have hcancel : ∀ x y : SkeinModule.Over (Manifold.sphereOrientation 3) R v z,
      z • x = z • y → x = y := by
    intro x y hxy
    have := congrArg (fun t => z' • t) hxy
    simpa only [smul_smul, hz', one_smul] using this
  have hv : (v : R) * ((v⁻¹ : Rˣ) : R) = 1 := Units.mul_inv v
  have hv' : ((v⁻¹ : Rˣ) : R) * (v : R) = 1 := Units.inv_mul v
  have hu : Knot.unlink 1 = Knot.unknot := by
    refine Knot.Link.ext fun i t => ?_
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    show Knot.unlinkCurve ((0 : Fin 1) : ℕ) t = Knot.unknotCurve t
    rw [Fin.val_zero, Knot.unlinkCurve_zero]
  refine Knot.skein_induction_ball_toSphere
    (Q := fun n K => mk (Manifold.sphereOrientation 3) R v z K =
      P n K • mk (Manifold.sphereOrientation 3) R v z Knot.unknot.toSphere) ?_ ?_ ?_ n K
  · intro n K K' hK
    show mk _ R v z K = P n K • _ ↔ mk _ R v z K' = P n K' • _
    rw [mk_eq_of_equivalent _ R v z hK.equivalent, h1 n K K' hK.equivalent]
  · intro n
    induction n with
    | zero =>
      show mk _ R v z (Knot.unlink 1).toSphere = P 0 (Knot.unlink 1).toSphere • _
      rw [hu, h2, one_smul]
    | succ n ih =>
      obtain ⟨Kp, Km, K0, hT, hp, hm, h0⟩ := Knot.exists_isSkeinTriple_unlink_ball n
      have e1 := mk_skein (Manifold.sphereOrientation 3) R v z hT.toSphere
      rw [mk_eq_of_equivalent _ R v z (Knot.Link.isotopic_toSphere_iff.2 hp).equivalent,
        mk_eq_of_equivalent _ R v z (Knot.Link.isotopic_toSphere_iff.2 hm).equivalent,
        mk_eq_of_equivalent _ R v z (Knot.Link.isotopic_toSphere_iff.2 h0).equivalent] at e1
      have e2 := hcurl n
      refine hcancel _ _ ?_
      rw [← e1, ih, smul_smul, smul_smul, smul_smul, ← sub_smul, e2, sub_mul]
  · intro n m Kp Km K0 hT e0
    have e1 := mk_skein (Manifold.sphereOrientation 3) R v z hT
    have e2 := h3 n m Kp Km K0 hT
    rw [e0, smul_smul, ← e2, sub_smul, ← smul_smul, ← smul_smul] at e1
    constructor
    · intro ep
      rw [ep, sub_right_inj] at e1
      have := congrArg (fun t => ((v⁻¹ : Rˣ) : R) • t) e1
      simpa only [smul_smul, ← mul_assoc, hv', one_smul, one_mul] using this
    · intro em
      rw [em, sub_left_inj] at e1
      have := congrArg (fun t => (v : R) • t) e1
      simpa only [smul_smul, ← mul_assoc, hv, one_smul, one_mul] using this

/-- A link without components is the empty link. -/
theorem eq_unlink_zero (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 0) :
    K = (Knot.unlink 0).toSphere :=
  Knot.Link.ext fun i => i.elim0

/-- If `z` is invertible, the class of the trivial knot is `(v⁻¹ - v) z⁻¹` times the class of the
empty link. -/
theorem mk_unknot_eq_smul_mk_empty (z' : R) (hz' : z * z' = 1) :
    mk (Manifold.sphereOrientation 3) R v z Knot.unknot.toSphere =
      ((((v⁻¹ : Rˣ) : R) - (v : R)) * z') •
        mk (Manifold.sphereOrientation 3) R v z (Knot.unlink 0).toSphere := by
  have h := congrArg (fun t => z' • t) (mk_trivialKnot (Manifold.sphereOrientation 3) R v z
    (Knot.unlink 0).toSphere Knot.isTrivialKnot_unknot_toSphere)
  simp only [smul_smul, mul_comm z' z, hz', one_smul] at h
  rw [← h, smul_sub, smul_smul, smul_smul, ← sub_smul]
  congr 1
  ring

/-- If `z` is invertible, a HOMFLY polynomial `P` for the relation
`v⁻¹ P(L₊) - v P(L₋) = z P(L₀)` gives a linear functional on the skein module of the 3-sphere
with the value `1` on the class of the empty link and the value `P(K) (v⁻¹ - v) z⁻¹` on the class
of a link `K` with at least one component. -/
theorem exists_functional (z' : R) (hz' : z * z' = 1)
    {P : (n : ℕ) → Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n.succ → R}
    (hP : IsHomflyPolynomial v⁻¹ z P) :
    ∃ φ : SkeinModule.Over (Manifold.sphereOrientation 3) R v z →ₗ[R] R,
      φ (mk (Manifold.sphereOrientation 3) R v z (Knot.unlink 0).toSphere) = 1 ∧ ∀ (n : ℕ)
        (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n.succ),
        φ (mk (Manifold.sphereOrientation 3) R v z K) =
          P n K * ((((v⁻¹ : Rˣ) : R) - (v : R)) * z') := by
  obtain ⟨h1, h2, h3, -⟩ := hP
  rw [inv_inv] at h3
  let g : (n : ℕ) → Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n → R :=
    fun n => match n with
      | 0 => fun _ => 1
      | n + 1 => fun K => P n K * ((((v⁻¹ : Rˣ) : R) - (v : R)) * z')
  have hg : ∀ (n : ℕ)
      (K K' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n),
      K.Equivalent K' → g n K = g n K' := by
    intro n
    cases n with
    | zero => exact fun _ _ _ => rfl
    | succ n =>
      intro K K' hK
      show P n K * _ = P n K' * _
      rw [h1 n K K' hK]
  have hskein : ∀ (n m : ℕ)
      (Kp Km : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
      (K0 : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m),
      Knot.IsSkeinTriple (Manifold.sphereOrientation 3) Kp Km K0 →
        ((v⁻¹ : Rˣ) : R) • g n Kp - (v : R) • g n Km = z • g m K0 := by
    intro n m Kp Km K0 hK
    have hm := hK.pos.ne'
    have hn : n ≠ 0 := by
      rintro rfl
      obtain ⟨-, -, ⟨i, -⟩, -⟩ := hK
      exact i.elim0
    cases n with
    | zero => exact absurd rfl hn
    | succ n =>
      cases m with
      | zero => exact absurd rfl hm
      | succ m =>
        have e := h3 n m Kp Km K0 hK
        show ((v⁻¹ : Rˣ) : R) • (P n Kp * _) - (v : R) • (P n Km * _) = z • (P m K0 * _)
        simp only [smul_eq_mul]
        linear_combination ((((v⁻¹ : Rˣ) : R) - (v : R)) * z') * e
  obtain ⟨φ, hφ⟩ := exists_lift (Manifold.sphereOrientation 3) R v z g hg hskein (by
    intro K T hT
    show ((v⁻¹ : Rˣ) : R) • (1 : R) - (v : R) • (1 : R) =
      z • (P 0 T * ((((v⁻¹ : Rˣ) : R) - (v : R)) * z'))
    rw [h1 0 T _ hT.isotopic_unknot_toSphere.equivalent, h2]
    simp only [smul_eq_mul]
    linear_combination (-(((v⁻¹ : Rˣ) : R) - (v : R))) * hz')
  exact ⟨φ, hφ 0 _, fun n K => hφ (n + 1) K⟩

/-- **The skein module of the 3-sphere is free of rank one.**  If `z` is invertible and there is
a HOMFLY polynomial for the relation `v⁻¹ P(L₊) - v P(L₋) = z P(L₀)`, then the skein module of
the 3-sphere has a basis whose only element is the class of the empty link. -/
theorem exists_basis (z' : R) (hz' : z * z' = 1)
    {P : (n : ℕ) → Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n.succ → R}
    (hP : IsHomflyPolynomial v⁻¹ z P) :
    ∃ b : Module.Basis (Fin 1) R (SkeinModule.Over (Manifold.sphereOrientation 3) R v z),
      b 0 = mk (Manifold.sphereOrientation 3) R v z (Knot.unlink 0).toSphere := by
  obtain ⟨φ, hφ0, -⟩ := exists_functional z' hz' hP
  have hli : LinearIndependent R
      (fun _ : Fin 1 => mk (Manifold.sphereOrientation 3) R v z (Knot.unlink 0).toSphere) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have h := congrArg φ hc
    rw [Fin.sum_univ_one, map_smul, hφ0, smul_eq_mul, mul_one, map_zero] at h
    rw [Subsingleton.elim i 0, h]
  have hsp : ⊤ ≤ Submodule.span R (Set.range fun _ : Fin 1 =>
      mk (Manifold.sphereOrientation 3) R v z (Knot.unlink 0).toSphere) := by
    rw [← span_range_mk (Manifold.sphereOrientation 3) R v z, Submodule.span_le]
    rintro x ⟨n, K, rfl⟩
    cases n with
    | zero =>
      rw [eq_unlink_zero K]
      exact Submodule.subset_span ⟨0, rfl⟩
    | succ n =>
      rw [mk_eq_smul_mk_unknot (IsUnit.of_mul_eq_one _ hz') hP n K,
        mk_unknot_eq_smul_mk_empty z' hz']
      exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
  exact ⟨Module.Basis.mk hli hsp, Module.Basis.mk_apply hli hsp 0⟩

end SkeinModule.Over

/-! ### The module over `ℤ[v, v⁻¹, z, z⁻¹]` -/

namespace SkeinModule

open LaurentPolynomial

/-- The variable `z` of `ℤ[v, v⁻¹, z, z⁻¹]` has the inverse `z⁻¹`. -/
theorem T_one_mul_T_neg_one :
    (T 1 : LaurentPolynomial (LaurentPolynomial ℤ)) * T (-1) = 1 := by
  rw [← T_add, add_neg_cancel, T_zero]

/-- **The class of a link of the 3-sphere is its HOMFLY polynomial times the class of the trivial
knot**, in the HOMFLYPT skein module over `ℤ[v, v⁻¹, z, z⁻¹]`. -/
theorem mk_eq_smul_mk_unknot
    {P : (n : ℕ) → Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n.succ →
      LaurentPolynomial (LaurentPolynomial ℤ)}
    (hP : IsHomflyPolynomial laurentV⁻¹ (T 1) P) (n : ℕ)
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n.succ) :
    mk (Manifold.sphereOrientation 3) K =
      P n K • mk (Manifold.sphereOrientation 3) Knot.unknot.toSphere :=
  SkeinModule.Over.mk_eq_smul_mk_unknot (IsUnit.of_mul_eq_one _ T_one_mul_T_neg_one) hP n K

/-- In the HOMFLYPT skein module of the 3-sphere over `ℤ[v, v⁻¹, z, z⁻¹]` the class of the trivial
knot is `(v⁻¹ - v) z⁻¹` times the class of the empty link. -/
theorem mk_unknot_eq_smul_mk_empty :
    mk (Manifold.sphereOrientation 3) Knot.unknot.toSphere =
      ((C (T (-1)) - C (T 1)) * T (-1) : LaurentPolynomial (LaurentPolynomial ℤ)) •
        mk (Manifold.sphereOrientation 3) (Knot.unlink 0).toSphere :=
  SkeinModule.Over.mk_unknot_eq_smul_mk_empty (T (-1)) T_one_mul_T_neg_one

/-- **The HOMFLYPT skein module of the 3-sphere is free of rank one**: given a HOMFLY polynomial
for the relation `v⁻¹ P(L₊) - v P(L₋) = z P(L₀)` over `ℤ[v, v⁻¹, z, z⁻¹]`, the module has a basis
whose only element is the class of the empty link. -/
theorem exists_basis
    {P : (n : ℕ) → Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n.succ →
      LaurentPolynomial (LaurentPolynomial ℤ)}
    (hP : IsHomflyPolynomial laurentV⁻¹ (T 1) P) :
    ∃ b : Module.Basis (Fin 1) (LaurentPolynomial (LaurentPolynomial ℤ))
        (SkeinModule (Manifold.sphereOrientation 3)),
      b 0 = mk (Manifold.sphereOrientation 3) (Knot.unlink 0).toSphere :=
  SkeinModule.Over.exists_basis (T (-1)) T_one_mul_T_neg_one hP

end SkeinModule

end Homfly
