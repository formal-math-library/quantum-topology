/-
Lefschetz algebras and the mixed Hodge–Riemann property as the official notions.
-/
import Canon.Lemmas.QuantumGroup.Positivity.Lefschetz.Defs
import Canon.Published3.HodgeRiemann.MixedRelations
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# The mixed Hodge–Riemann relations

The proofs about the positivity of quantum groups bundle a graded algebra with Poincaré duality as
a Lefschetz algebra, state the relations without surjectivity and ask that nef classes have degree
one.  For algebras that are not zero these are the official notions: surjectivity follows from
duality, and the degree of a nef class from that of the classes of the cone.

## Main results

* `Published3.Links.MixedHodgeRiemann.exists_lefschetzAlgebra_iff`: Lefschetz algebras.
* `Published3.Links.MixedHodgeRiemann.isNef_iff`: nef classes.
* `Published3.Links.MixedHodgeRiemann.isMixedHR_iff`: the mixed Hodge–Riemann relations.
-/

namespace Published3.Links.MixedHodgeRiemann

open HodgeRiemann (LefschetzAlgebra)

variable {A : Type*} [CommRing A] [Algebra ℝ A]

/-- **Lefschetz algebras are the standard graded algebras with Poincaré duality**, if they are not
zero. -/
theorem exists_lefschetzAlgebra_iff [Nontrivial A] {𝒜 : ℕ → Submodule ℝ A} [GradedAlgebra 𝒜]
    {d : ℕ} {deg : A →ₗ[ℝ] ℝ} :
    (∃ L : LefschetzAlgebra A, L.gr = 𝒜 ∧ L.dim = d ∧ L.deg = deg) ↔
      IsPoincareDualityAlgebra 𝒜 d deg := by
  constructor
  · rintro ⟨L, rfl, rfl, rfl⟩
    exact ⟨inferInstance, L.finite, L.generated, L.deg_eq_zero, L.perfect⟩
  · exact fun h => ⟨⟨𝒜, inferInstance, d, deg, h.deg_eq_zero, h.eq_zero, h.finiteDimensional,
      h.adjoin_eq_top⟩, rfl, rfl, rfl⟩

/-- Only the proofs admit the algebra zero. -/
theorem nonempty_lefschetzAlgebra [Subsingleton A] : Nonempty (LefschetzAlgebra A) ∧
    ∀ (𝒜 : ℕ → Submodule ℝ A) [GradedAlgebra 𝒜] (d : ℕ) (deg : A →ₗ[ℝ] ℝ),
      ¬ IsPoincareDualityAlgebra 𝒜 d deg := by
  refine ⟨⟨fun _ => ⊤, ?_, 0, 0, fun _ _ _ _ => rfl, fun _ _ => Subsingleton.elim _ _,
    inferInstance, Subsingleton.elim _ _⟩,
    fun 𝒜 _ d deg h => not_subsingleton_iff_nontrivial.2 h.nontrivial ‹_›⟩
  exact
    { one_mem := Submodule.mem_top
      mul_mem := fun _ _ _ _ _ _ => Submodule.mem_top
      decompose' := 0
      left_inv := fun _ => Subsingleton.elim _ _
      right_inv := fun _ => Subsingleton.elim _ _ }

variable (L : LefschetzAlgebra A) {K : Set A}

/-- **Nef classes** relative to an open cone are the official ones. -/
theorem isNef_iff (hK : HodgeRiemann.IsOpenCone L K) {c : A} :
    HodgeRiemann.IsNef L K c ↔ IsNef K c := by
  refine ⟨fun h a ha t ht => add_comm a (t • c) ▸ h.2 t ht a ha, fun h => ⟨?_, fun t ht a ha => ?_⟩⟩
  · obtain ⟨a, ha⟩ := hK.nonempty
    have h1 := hK.subset (h a ha 1 zero_le_one)
    rw [one_smul] at h1
    exact (Submodule.add_mem_iff_right _ (hK.subset ha)).1 h1
  · exact add_comm (t • c) a ▸ h a ha t ht

attribute [local instance] LefschetzAlgebra.graded

/-- The degree of a product with a homogeneous element involves one component only. -/
theorem deg_mul_decompose {m q : ℕ} (h : m + q = L.dim) {w : A} (hw : w ∈ L.gr m) (z : A) :
    L.deg (w * (DirectSum.decompose L.gr z q : A)) = L.deg (w * z) := by
  induction z using DirectSum.Decomposition.inductionOn L.gr with
  | zero => simp
  | @homogeneous i x =>
    by_cases hi : i = q
    · subst hi
      rw [DirectSum.decompose_of_mem_same L.gr x.2]
    · rw [DirectSum.decompose_of_mem_ne L.gr x.2 hi, mul_zero, map_zero,
        L.deg_eq_zero (m + i) (by omega) _ (SetLike.mul_mem_graded hw x.2)]
  | add x y hx hy =>
    rw [DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add, mul_add, mul_add, map_add,
      map_add, hx, hy]

/-- An element whose products with one degree have degree zero is zero, if it is homogeneous of the
complementary degree. -/
theorem eq_zero_of_mem {m q : ℕ} (h : m + q = L.dim) {w : A} (hw : w ∈ L.gr m)
    (h0 : ∀ x ∈ L.gr q, L.deg (w * x) = 0) : w = 0 :=
  L.perfect w fun x => by
    rw [← deg_mul_decompose L h hw]
    exact h0 _ (SetLike.coe_mem _)

/-- Every linear form on the algebra is the degree of the product with an element. -/
theorem exists_deg_mul_eq (φ : A →ₗ[ℝ] ℝ) : ∃ z, ∀ x, L.deg (x * z) = φ x := by
  have := L.finite
  have hinj : Function.Injective ((LinearMap.mul ℝ A).compr₂ L.deg) :=
    (injective_iff_map_eq_zero _).2 fun x hx => L.perfect x fun y => LinearMap.congr_fun hx y
  obtain ⟨z, hz⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    Subspace.dual_finrank_eq.symm).1 hinj φ
  exact ⟨z, fun x => mul_comm z x ▸ LinearMap.congr_fun hz x⟩

/-- **Surjectivity follows from injectivity** by duality. -/
theorem exists_mul_eq {c q n : ℕ} (h : 2 * q + n + c = L.dim) {C M : A} (hC : C ∈ L.gr c)
    (hM : M ∈ L.gr n) (hinj : ∀ x ∈ L.gr q, C * M * x = 0 → C * x = 0) {y : A}
    (hy : y ∈ L.gr (q + n)) : ∃ x ∈ L.gr q, C * M * x = C * y := by
  by_contra! hne
  have hyS : C * y ∉ (L.gr q).map (LinearMap.mulLeft ℝ (C * M)) := fun ⟨x, hx, e⟩ => hne x hx e
  obtain ⟨φ, hφ, hφS⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hyS inferInstance
  obtain ⟨z, hz⟩ := exists_deg_mul_eq L φ
  set w : A := (DirectSum.decompose L.gr z q : A)
  have hw : w ∈ L.gr q := SetLike.coe_mem _
  have hCM : C * M ∈ L.gr (c + n) := SetLike.mul_mem_graded hC hM
  have h0 : C * M * w = 0 := by
    refine eq_zero_of_mem L (m := c + n + q) (q := q) (by omega) (SetLike.mul_mem_graded hCM hw)
      fun x hx => ?_
    rw [mul_right_comm, deg_mul_decompose L (by omega) (SetLike.mul_mem_graded hCM hx), hz]
    exact (Submodule.mem_bot ℝ).1 (hφS ▸ Submodule.mem_map_of_mem ⟨x, hx, rfl⟩)
  refine hφ ?_
  rw [← hz, ← deg_mul_decompose L (q := q) (by omega) (SetLike.mul_mem_graded hC hy),
    mul_right_comm, hinj w hw h0, zero_mul, map_zero]

/-- **The mixed Hodge–Riemann relations** are the official ones. -/
theorem isMixedHR_iff (hK : K ⊆ L.gr 1) {c e : ℕ} (he : e + c = L.dim) {C : A} (hC : C ∈ L.gr c) :
    HodgeRiemann.IsMixedHR L K C e ↔ IsMixedHodgeRiemann L.gr L.dim L.deg K c C := by
  constructor
  · intro h
    refine ⟨hC, fun q n hq l hl x hx => (h q n (by omega) l hl x hx).1, fun q n hq l hl y hy => ?_,
      fun q n hq l₀ hl₀ l hl x hx h0 hx0 => ?_⟩
    · have hM : ∏ i, l i ∈ L.gr n := by
        simpa using SetLike.prod_mem_graded L.gr (fun _ => 1) l (F := Finset.univ)
          fun i _ => hK (hl i)
      exact exists_mul_eq L hq hC hM (fun x hx => (h q n (by omega) l hl x hx).1) hy
    · obtain ⟨h1, h2⟩ := (h q n (by omega) l hl x hx).2 l₀ hl₀ (by rw [mul_right_comm C, h0])
      refine h1.lt_of_ne fun h3 => hx0 (h2 ?_)
      exact (mul_eq_zero.1 h3.symm).resolve_left (pow_ne_zero q (by norm_num))
  · intro h q n hq l hl x hx
    refine ⟨h.injective q n (by omega) l hl x hx, fun l₀ hl₀ h0 => ?_⟩
    by_cases hx0 : C * x = 0
    · rw [mul_right_comm C, hx0, zero_mul, zero_mul, map_zero, mul_zero]
      exact ⟨le_rfl, fun _ => rfl⟩
    · have h1 := h.pos q n (by omega) l₀ hl₀ l hl x hx (by rw [mul_right_comm C, h0]) hx0
      exact ⟨h1.le, fun h2 => absurd h1 (by rw [h2, mul_zero]; exact lt_irrefl 0)⟩

end Published3.Links.MixedHodgeRiemann
