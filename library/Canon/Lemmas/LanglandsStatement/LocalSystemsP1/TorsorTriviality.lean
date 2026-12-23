/-
Torsors with connection on the projective line.
-/
import Canon.Lemmas.AffineGroup.Torsor.Frame
import Canon.Lemmas.AffineGroup.Torsor.Polynomial
import Canon.Lemmas.ClassicalLanglands.Bundle.Pencil.Algebra
import Canon.Lemmas.ClassicalLanglands.Bundle.Pencil.Bounded
import Canon.Lemmas.InvariantTheory.Comodule.Residual
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.ComatrixRows

/-!
# A torsor with connection on the projective line comes from the base

Let `G = Spec H` be an affine group over a field `k` and `R` a `k`-algebra containing `ℚ`. A
`G`-torsor on the projective line over `R` is given by comodule algebras `A₀`, `A₁`, torsors over
the coordinate rings `R[X]` of the two charts, inside the comodule algebra `L` of functions on
the overlap; a connection is an equivariant derivation `δ` of `L` over `R`, the derivative in the
coordinate, regular on both charts. We prove that the horizontal functions regular on both charts
form a torsor `V` over `R` and that `A₀ = V[X]`, with `δ` the derivative: this is the statement
that the classical truncation of the stack of local systems on the projective line is the
classifying stack.

The rows of a matrix of coefficients reduce this to vector bundles: each element of `L` is in a
row, and rows in a torsor form a finitely generated projective module.

## Main results

* `LanglandsStatement.ProjectiveLine.TorsorConnection.twistSections_eq_bot`,
  `LanglandsStatement.ProjectiveLine.TorsorConnection.sup_comap_eq_top`
* `LanglandsStatement.ProjectiveLine.TorsorConnection.derivation_eq_zero`
* `LanglandsStatement.ProjectiveLine.TorsorConnection.isTorsor_horizontal`
-/

noncomputable section

open TensorProduct Polynomial ClassicalLanglands

namespace LanglandsStatement.ProjectiveLine

variable {k H R L A₀ A₁ : Type*} [Field k] [CommRing H] [HopfAlgebra k H]
  [CommRing R] [Algebra k R]
  [CommRing L] [Algebra k L] [Algebra R L] [IsScalarTower k R L]
  [CommRing A₀] [Algebra k A₀] [Algebra R A₀] [IsScalarTower k R A₀]
  [Algebra R[X] A₀] [IsScalarTower k R[X] A₀] [IsScalarTower R R[X] A₀]
  [CommRing A₁] [Algebra k A₁] [Algebra R A₁] [IsScalarTower k R A₁]
  [Algebra R[X] A₁] [IsScalarTower k R[X] A₁] [IsScalarTower R R[X] A₁]
  {C : RightComodule k H L} {C₀ : RightComodule k H A₀} {C₁ : RightComodule k H A₁}

/-- A chart of a torsor on the line inside the functions on the overlap: a torsor algebra over
`R[X]`, embedded equivariantly, with `X` going to the unit `u` and every function on the overlap
having a multiple by a power of `u` in the chart. -/
structure IsChart (hC : C.IsAlgebraCoaction) (hC₀ : C₀.IsAlgebraCoaction) (u : Lˣ)
    (j : A₀ →ₐ[R] L) : Prop where
  /-- It is a torsor over the affine line. -/
  isTorsor : hC₀.IsTorsor R[X]
  /-- It is a subalgebra of the functions on the overlap. -/
  injective : Function.Injective j
  /-- The embedding is equivariant. -/
  equivariant : C₀.IsEquivariant C (j.restrictScalars k).toLinearMap
  /-- The coordinate is the unit. -/
  coord : j (algebraMap R[X] A₀ X) = u
  /-- The overlap is a localisation. -/
  exists_mul_mem : ∀ x, ∃ n : ℕ, (u : L) ^ n * x ∈ j.range

/-- A torsor with connection on the projective line, in two charts. -/
structure TorsorConnection (hC : C.IsAlgebraCoaction) (hC₀ : C₀.IsAlgebraCoaction)
    (hC₁ : C₁.IsAlgebraCoaction) (u : Lˣ) (j₀ : A₀ →ₐ[R] L) (j₁ : A₁ →ₐ[R] L)
    (δ : Derivation R L L) : Prop where
  /-- The chart at zero. -/
  zero : IsChart hC hC₀ u j₀
  /-- The chart at infinity. -/
  infinity : IsChart hC hC₁ u⁻¹ j₁
  /-- The base is fixed. -/
  isInvariantOver : C.IsInvariantOver R
  /-- The connection is the derivative in the coordinate. -/
  deriv_coord : δ u = 1
  /-- It commutes with the group. -/
  equivariant : C.IsEquivariant C ((δ : L →ₗ[R] L).restrictScalars k)
  /-- It is regular on the chart at zero. -/
  deriv_mem : ∀ x ∈ j₀.range, δ x ∈ j₀.range
  /-- It is regular on the chart at infinity. -/
  sq_mul_deriv_mem : ∀ x ∈ j₁.range, (u : L) * (u * δ x) ∈ j₁.range

namespace IsChart

variable {hC : C.IsAlgebraCoaction} {hC₀ : C₀.IsAlgebraCoaction} {u : Lˣ} {j : A₀ →ₐ[R] L}
  (h : IsChart hC hC₀ u j)
include h

omit [IsScalarTower R R[X] A₀] in
/-- The coordinate is in the chart. -/
theorem coord_mem : (u : L) ∈ j.range := ⟨_, h.coord⟩

omit [IsScalarTower R R[X] A₀] in
/-- The coordinate is invariant. -/
theorem coord_invariant : (u : L) ∈ C.invariants := by
  rw [← h.coord]
  exact h.equivariant.map_mem_invariants (h.isTorsor.isInvariantOver X)

omit [IsScalarTower R R[X] A₀] in
/-- The chart is stable. -/
theorem isStable_range : C.IsStable ((Subalgebra.toSubmodule j.range).restrictScalars k) := by
  rintro _ ⟨a, rfl⟩
  let jr : A₀ →ₗ[k] (Subalgebra.toSubmodule j.range).restrictScalars k :=
    (j.restrictScalars k).toLinearMap.codRestrict _ fun a ↦ ⟨a, rfl⟩
  refine ⟨jr.rTensor H (C₀.coact a), ?_⟩
  rw [← LinearMap.rTensor_comp_apply]
  exact h.equivariant.apply a

omit [IsScalarTower R R[X] A₀] in
/-- Finitely many functions on the overlap have a common multiple in the chart. -/
theorem exists_forall_mul_mem {n : ℕ} (v : Fin n → L) :
    ∃ N : ℕ, ∀ i, (u : L) ^ N * v i ∈ j.range := by
  choose d hd using fun i ↦ h.exists_mul_mem (v i)
  refine ⟨Finset.univ.sup d, fun i ↦ ?_⟩
  rw [← Nat.sub_add_cancel (Finset.le_sup (f := d) (Finset.mem_univ i)), pow_add, mul_assoc]
  exact j.range.mul_mem (j.range.pow_mem h.coord_mem _) (hd i)

omit [IsScalarTower R R[X] A₀] in
/-- An equivariant row in the chart is one on the overlap. -/
theorem map_mem_rows (hR : C.IsInvariantOver R) {n : ℕ} {c : Fin n → Fin n → H} {w : Fin n → A₀}
    (hw : w ∈ hC₀.equivariantRows c h.isTorsor.isInvariantOver) :
    (fun i ↦ j (w i)) ∈ hC.equivariantRows c hR := by
  rw [RightComodule.IsAlgebraCoaction.mem_equivariantRows] at hw ⊢
  intro i
  have := h.equivariant.apply (w i)
  rw [hw i, map_sum] at this
  simpa using this.symm

omit [IsScalarTower R R[X] A₀] in
/-- An equivariant row on the overlap with entries in the chart comes from one in the chart. -/
theorem exists_row (hR : C.IsInvariantOver R) {n : ℕ} {c : Fin n → Fin n → H} {v : Fin n → L}
    (hv : v ∈ hC.equivariantRows c hR) (hmem : ∀ i, v i ∈ j.range) :
    ∃ w : hC₀.equivariantRows c h.isTorsor.isInvariantOver,
      ∀ i, j ((w : Fin n → A₀) i) = v i := by
  choose a ha using hmem
  refine ⟨⟨a, (RightComodule.IsAlgebraCoaction.mem_equivariantRows hC₀ _).2 fun i ↦
    Module.Flat.rTensor_preserves_injective_linearMap (M := H)
      (j.restrictScalars k).toLinearMap h.injective ?_⟩, ha⟩
  rw [h.equivariant.apply, map_sum]
  have ha' : ∀ l, j (a l) = v l := ha
  simp [ha', (RightComodule.IsAlgebraCoaction.mem_equivariantRows hC hR).1 hv i]

end IsChart

namespace TorsorConnection

variable {hC : C.IsAlgebraCoaction} {hC₀ : C₀.IsAlgebraCoaction} {hC₁ : C₁.IsAlgebraCoaction}
  {u : Lˣ} {j₀ : A₀ →ₐ[R] L} {j₁ : A₁ →ₐ[R] L} {δ : Derivation R L L}
  (h : TorsorConnection hC hC₀ hC₁ u j₀ j₁ δ)

section Rows

variable {n : ℕ} {c : Fin n → Fin n → H}
include h

omit [IsScalarTower R R[X] A₀] [IsScalarTower R R[X] A₁] in
/-- An invariant multiple of an equivariant row is one. -/
theorem mul_mem_rows {a : L} (ha : a ∈ C.invariants) {v : Fin n → L}
    (hv : v ∈ hC.equivariantRows c h.isInvariantOver) :
    (fun i ↦ a * v i) ∈ hC.equivariantRows c h.isInvariantOver := by
  rw [RightComodule.IsAlgebraCoaction.mem_equivariantRows] at hv ⊢
  intro j
  simp [hC.coact_mul, RightComodule.mem_invariants.mp ha, hv j, Finset.mul_sum]

omit [IsScalarTower R R[X] A₀] [IsScalarTower R R[X] A₁] in
/-- The derivative of an equivariant row is one. -/
theorem deriv_mem_rows {v : Fin n → L} (hv : v ∈ hC.equivariantRows c h.isInvariantOver) :
    (fun i ↦ δ (v i)) ∈ hC.equivariantRows c h.isInvariantOver := by
  rw [RightComodule.IsAlgebraCoaction.mem_equivariantRows] at hv ⊢
  intro j
  have := h.equivariant.apply (v j)
  rw [hv j, map_sum] at this
  simpa using this.symm

variable [Algebra ℚ R]

/-- **Vector bundles.** In the rows of a matrix of coefficients none vanishes at infinity, and
every one is the sum of one regular at zero and one vanishing at infinity. -/
theorem rows_trivial (hc : FDComod.IsComatrix (k := k) c) {v : Fin n → L}
    (hv : v ∈ hC.equivariantRows c h.isInvariantOver) :
    ((∀ i, v i ∈ j₀.range) → (∀ i, (u : L) * v i ∈ j₁.range) → v = 0) ∧
      ∃ a b : Fin n → L, (∀ i, a i ∈ j₀.range) ∧ (∀ i, (u : L) * b i ∈ j₁.range) ∧
        a + b = v := by
  set E := hC.equivariantRows c h.isInvariantOver with hE
  have hinv : ((u⁻¹ : Lˣ) : L) ∈ C.invariants := h.infinity.coord_invariant
  let mulRow : ∀ a : L, a ∈ C.invariants → (↥E →ₗ[R] ↥E) := fun a ha ↦
    (LinearMap.pi fun i ↦ LinearMap.mulLeft R a ∘ₗ LinearMap.proj i).restrict
      fun w hw ↦ h.mul_mem_rows ha hw
  let T : ↥E ≃ₗ[R] ↥E := LinearEquiv.ofLinearMap (mulRow _ h.zero.coord_invariant) (mulRow _ hinv)
    (LinearMap.ext fun w ↦ Subtype.ext (funext fun i ↦ by
      simp only [LinearMap.comp_apply, LinearMap.id_apply, mulRow]
      show (_ : L) * (_ * (w : Fin n → L) i) = (w : Fin n → L) i
      simp))
    (LinearMap.ext fun w ↦ Subtype.ext (funext fun i ↦ by
      simp only [LinearMap.comp_apply, LinearMap.id_apply, mulRow]
      show (_ : L) * (_ * (w : Fin n → L) i) = (w : Fin n → L) i
      simp))
  have hT : ∀ (m : ℤ) (w : ↥E) i, ((T ^ m) w : Fin n → L) i = ((u ^ m : Lˣ) : L) * (w : Fin n → L) i := by
    intro m w i
    induction m using Int.induction_on generalizing w with
    | zero => simp
    | succ m ih =>
      rw [← Pencil.zpow_apply, ih, zpow_add, zpow_one, Units.val_mul, mul_assoc]
      rfl
    | pred m ih =>
      conv_lhs => rw [show w = T (T.symm w) from (T.apply_symm_apply w).symm, Pencil.zpow_apply,
        sub_add_cancel, ih]
      rw [sub_eq_add_neg, zpow_add, zpow_neg_one, Units.val_mul, mul_assoc]
      rfl
  let chart : ∀ S : Subalgebra R L, Submodule R ↥E := fun S ↦
    (Submodule.pi Set.univ fun _ ↦ Subalgebra.toSubmodule S).comap E.subtype
  have hchart : ∀ S w, w ∈ chart S ↔ ∀ i, (w : Fin n → L) i ∈ S := fun S w ↦ by
    simp [chart]
  have htwist : ∀ (m : ℤ) w, w ∈ Pencil.twistChart T (chart j₁.range) m ↔
      ∀ i, ((u ^ m : Lˣ) : L) * (w : Fin n → L) i ∈ j₁.range := fun m w ↦ by
    simp [Submodule.mem_comap, hchart, hT]
  let D : ↥E →ₗ[R] ↥E := (LinearMap.pi fun i ↦ (δ : L →ₗ[R] L) ∘ₗ LinearMap.proj i).restrict
    fun w hw ↦ h.deriv_mem_rows hw
  have hδ : ∀ w, D (T w) = w + T (D w) := fun w ↦ Subtype.ext (funext fun i ↦ by
    show δ ((u : L) * (w : Fin n → L) i) = (w : Fin n → L) i + (u : L) * δ ((w : Fin n → L) i)
    simp [h.deriv_coord, add_comm])
  have hP : ∀ w ∈ chart j₀.range, T w ∈ chart j₀.range := fun w hw ↦
    (hchart _ _).2 fun i ↦ j₀.range.mul_mem h.zero.coord_mem ((hchart _ _).1 hw i)
  have hQ : ∀ w ∈ chart j₁.range, T.symm w ∈ chart j₁.range := fun w hw ↦
    (hchart _ _).2 fun i ↦ j₁.range.mul_mem h.infinity.coord_mem ((hchart _ _).1 hw i)
  have hδP : ∀ w ∈ chart j₀.range, D w ∈ chart j₀.range := fun w hw ↦
    (hchart _ _).2 fun i ↦ h.deriv_mem _ ((hchart _ _).1 hw i)
  have hδQ : ∀ w ∈ chart j₁.range, T (T (D w)) ∈ chart j₁.range := fun w hw ↦
    (hchart _ _).2 fun i ↦ h.sq_mul_deriv_mem _ ((hchart _ _).1 hw i)
  -- the charts are the rows in the torsors
  have hinc₀ : ∀ w : hC₀.equivariantRows c h.zero.isTorsor.isInvariantOver,
      (fun i ↦ j₀ ((w : Fin n → A₀) i)) ∈ E := fun w ↦ h.zero.map_mem_rows h.isInvariantOver w.2
  have hinc₁ : ∀ w : hC₁.equivariantRows c h.infinity.isTorsor.isInvariantOver,
      (fun i ↦ j₁ ((w : Fin n → A₁) i)) ∈ E := fun w ↦ h.infinity.map_mem_rows h.isInvariantOver w.2
  let J : hC₀.equivariantRows c h.zero.isTorsor.isInvariantOver →ₗ[R] ↥E :=
    ((LinearMap.pi fun i ↦ j₀.toLinearMap ∘ₗ LinearMap.proj i) ∘ₗ
      (hC₀.equivariantRows c h.zero.isTorsor.isInvariantOver).subtype.restrictScalars R).codRestrict
        E hinc₀
  have hJ : Function.Injective J := fun a b hab ↦ Subtype.ext (funext fun i ↦ h.zero.injective
    (congrFun (congrArg (Subtype.val : ↥E → Fin n → L) hab) i))
  have hJP : LinearMap.range J = chart j₀.range := by
    refine le_antisymm ?_ fun w hw ↦ ?_
    · rintro _ ⟨a, rfl⟩
      exact (hchart _ _).2 fun i ↦ ⟨_, rfl⟩
    · obtain ⟨w', hw'⟩ := h.zero.exists_row h.isInvariantOver w.2 ((hchart _ _).1 hw)
      exact ⟨w', Subtype.ext (funext hw')⟩
  have hJX : ∀ a, J ((X : R[X]) • a) = T (J a) := fun a ↦ Subtype.ext (funext fun i ↦ by
    show j₀ ((X : R[X]) • (a : Fin n → A₀) i) = (u : L) * j₀ ((a : Fin n → A₀) i)
    rw [Algebra.smul_def, map_mul, h.zero.coord])
  have hup : ∀ (w : ↥E), ∃ N : ℕ, (T ^ N) w ∈ chart j₀.range := fun w ↦ by
    obtain ⟨N, hN⟩ := h.zero.exists_forall_mul_mem (w : Fin n → L)
    refine ⟨N, (hchart _ _).2 fun i ↦ ?_⟩
    rw [← zpow_natCast, hT, zpow_natCast, Units.val_pow_eq_pow_val]
    exact hN i
  have hdown : ∀ (w : ↥E), ∃ N : ℕ, (T.symm ^ N) w ∈ chart j₁.range := fun w ↦ by
    obtain ⟨N, hN⟩ := h.infinity.exists_forall_mul_mem (w : Fin n → L)
    refine ⟨N, (hchart _ _).2 fun i ↦ ?_⟩
    rw [show T.symm = T⁻¹ from rfl, inv_pow, ← zpow_natCast, ← zpow_neg, hT, zpow_neg,
      zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val]
    exact hN i
  -- generators of the chart at infinity
  classical
  have := h.zero.isTorsor.finite_equivariantRows hc
  have := h.zero.isTorsor.projective_equivariantRows hc
  have := h.infinity.isTorsor.finite_equivariantRows hc
  obtain ⟨s, g, hg⟩ :=
    Module.Finite.exists_fin' R[X] (hC₁.equivariantRows c h.infinity.isTorsor.isInvariantOver)
  let F : Finset ↥E := Finset.univ.image fun l ↦
    (⟨_, hinc₁ (g (Pi.single l 1))⟩ : ↥E)
  have hF : chart j₁.range ≤
      Submodule.span R {y | ∃ f ∈ F, ∃ i : ℕ, y = (T.symm ^ i) f} := fun w hw ↦ by
    obtain ⟨w', hw'⟩ := h.infinity.exists_row h.isInvariantOver w.2 ((hchart _ _).1 hw)
    obtain ⟨a, rfl⟩ := hg w'
    have key : ∀ b, (⟨_, hinc₁ (g b)⟩ : ↥E) ∈
        Submodule.span R {y | ∃ f ∈ F, ∃ i : ℕ, y = (T.symm ^ i) f} := by
      let G : (Fin s → R[X]) →ₗ[R] ↥E :=
        ((LinearMap.pi fun i ↦ j₁.toLinearMap ∘ₗ LinearMap.proj i) ∘ₗ
          ((hC₁.equivariantRows c h.infinity.isTorsor.isInvariantOver).subtype ∘ₗ
            g).restrictScalars R).codRestrict E fun b ↦ hinc₁ (g b)
      intro b
      show G b ∈ _
      rw [show b = ∑ l, Pi.single l (b l) from (Finset.univ_sum_single b).symm, map_sum]
      refine Submodule.sum_mem _ fun l _ ↦ ?_
      induction b l using Polynomial.induction_on' with
      | add p q hp hq => rw [Pi.single_add, map_add]; exact add_mem hp hq
      | monomial i r =>
        rw [show (monomial i r : R[X]) = r • (X : R[X]) ^ i by
            rw [← C_mul_X_pow_eq_monomial, ← smul_eq_C_mul], Pi.single_smul, map_smul]
        refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, Finset.mem_image_of_mem _
          (Finset.mem_univ l), i, Subtype.ext (funext fun m ↦ ?_)⟩)
        rw [show T.symm = T⁻¹ from rfl, inv_pow, ← zpow_natCast, ← zpow_neg, hT, zpow_neg,
          zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val]
        show j₁ ((g (Pi.single l ((X : R[X]) ^ i)) : Fin n → A₁) m) =
          ((u⁻¹ : Lˣ) : L) ^ i * j₁ ((g (Pi.single l 1) : Fin n → A₁) m)
        rw [show Pi.single l ((X : R[X]) ^ i) = (X : R[X]) ^ i • Pi.single (M := fun _ ↦ R[X]) l 1
            by rw [← Pi.single_smul, smul_eq_mul, mul_one],
          map_smul, Submodule.coe_smul, Pi.smul_apply, Algebra.smul_def, map_mul, map_pow,
          map_pow, h.infinity.coord]
    have hw'' : w = ⟨_, hinc₁ (g a)⟩ := Subtype.ext (funext fun i ↦ (hw' i).symm)
    exact hw'' ▸ key a
  refine ⟨fun h₀ h₁ ↦ ?_, ?_⟩
  · obtain ⟨N, hN⟩ := Pencil.exists_inf_twistChart_eq_bot J F hJ hJP hJX hF fun f _ ↦ hup f
    have hbot := Pencil.twistSections_eq_bot hQ hδ hδP hδQ N hN
    have hmem : (⟨v, hv⟩ : ↥E) ∈ Pencil.twistSections T (chart j₀.range) (chart j₁.range) :=
      ⟨(hchart _ _).2 h₀, (hchart _ _).2 h₁⟩
    rw [hbot, Submodule.mem_bot] at hmem
    exact congrArg (Subtype.val : ↥E → Fin n → L) hmem
  · obtain ⟨N, hN⟩ := Pencil.exists_sup_twistChart_eq_top J hQ hJP hJX (fun w _ ↦ hdown w) hup
    have htop := Pencil.sup_comap_eq_top hQ hδ hδP hδQ hP N hN
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 (htop ▸ Submodule.mem_top (x := (⟨v, hv⟩ : ↥E)))
    exact ⟨a, b, (hchart _ _).1 ha, (hchart _ _).1 hb,
      congrArg (Subtype.val : ↥E → Fin n → L) hab⟩

end Rows

variable [Algebra ℚ R]
include h

/-- No function regular at zero vanishes at infinity. -/
theorem twistSections_eq_bot : Pencil.twistSections (Pencil.mulEquiv R u)
    (Subalgebra.toSubmodule j₀.range) (Subalgebra.toSubmodule j₁.range) = ⊥ := by
  refine eq_bot_iff.2 fun x ⟨hx₀, hx₁⟩ ↦ ?_
  have hst : C.IsStable ((Pencil.twistSections (Pencil.mulEquiv R u)
      (Subalgebra.toSubmodule j₀.range) (Subalgebra.toSubmodule j₁.range)).restrictScalars k) := by
    intro y hy
    refine (RightComodule.mem_range_rTensor_iff_contract _ _).2 fun φ ↦ ⟨?_, ?_⟩
    · exact (RightComodule.mem_range_rTensor_iff_contract _ _).1 (h.zero.isStable_range y hy.1) φ
    · have h1 := (RightComodule.mem_range_rTensor_iff_contract _ _).1
        (h.infinity.isStable_range _ hy.2) φ
      have hu : TensorProduct.rid k L (φ.lTensor L (C.coact ((u : L) * y))) =
          (u : L) * TensorProduct.rid k L (φ.lTensor L (C.coact y)) := by
        rw [hC.coact_mul, RightComodule.mem_invariants.mp h.zero.coord_invariant]
        induction C.coact y using TensorProduct.induction_on with
        | zero => simp
        | tmul a b => simp [mul_comm]
        | add a b ha hb => simp only [mul_add, map_add, ha, hb]
      have h1' : TensorProduct.rid k L (φ.lTensor L (C.coact ((u : L) * y))) ∈ j₁.range := h1
      rw [hu] at h1'
      exact h1'
  obtain ⟨n, c, v, hc, hv, hvS, hx⟩ := C.exists_equivariant_row hst (x := x) ⟨hx₀, hx₁⟩
  have h0 : v = 0 := (h.rows_trivial hc ((RightComodule.IsAlgebraCoaction.mem_equivariantRows hC
    h.isInvariantOver).2 hv)).1 (fun i ↦ (hvS i).1) fun i ↦ (hvS i).2
  have : Submodule.span k (Set.range v) ≤ ⊥ := Submodule.span_le.2 (by
    rintro _ ⟨i, rfl⟩; simp [h0])
  simpa using this hx

/-- Every function on the overlap is one regular at zero plus one vanishing at infinity. -/
theorem sup_comap_eq_top : Subalgebra.toSubmodule j₀.range ⊔
    (Subalgebra.toSubmodule j₁.range).comap (Pencil.mulEquiv R u).toLinearMap = ⊤ := by
  refine eq_top_iff.2 fun x _ ↦ ?_
  obtain ⟨n, c, v, hc, hv, -, hx⟩ := C.exists_equivariant_row (S := ⊤)
    (fun y _ ↦ (RightComodule.mem_range_rTensor_iff_contract _ _).2 fun _ ↦ trivial)
    (x := x) trivial
  obtain ⟨a, b, ha, hb, hab⟩ := (h.rows_trivial hc
    ((RightComodule.IsAlgebraCoaction.mem_equivariantRows hC h.isInvariantOver).2 hv)).2
  have : Submodule.span k (Set.range v) ≤ (Subalgebra.toSubmodule j₀.range ⊔
      (Subalgebra.toSubmodule j₁.range).comap
        (Pencil.mulEquiv R u).toLinearMap).restrictScalars k := Submodule.span_le.2 (by
    rintro _ ⟨i, rfl⟩
    exact Submodule.mem_sup.2 ⟨a i, ha i, b i, hb i, congrFun hab i⟩)
  exact this hx

/-- The connection on the torsor algebra is locally bounded. -/
theorem isLocallyBoundedConnection :
    Pencil.IsLocallyBoundedConnection u j₀.range j₁.range δ where
  coord_mem := h.zero.coord_mem
  inv_mem := h.infinity.coord_mem
  deriv_coord := h.deriv_coord
  deriv_mem := h.deriv_mem
  sq_mul_deriv_mem := h.sq_mul_deriv_mem
  bot x := ⟨⊤, 0, trivial, fun _ _ ↦ trivial, by
    rw [inf_top_eq]
    refine eq_bot_iff.2 fun y hy ↦ h.twistSections_eq_bot ▸ ⟨hy.1, ?_⟩
    simpa [Pencil.twistChart] using hy.2⟩
  top x := ⟨⊤, 0, trivial, fun _ _ ↦ trivial, by
    refine (h.sup_comap_eq_top.ge).trans (sup_le_sup_left (fun y hy ↦ ?_) _)
    simpa [Pencil.twistChart] using hy⟩
  exhaustive x _ := h.infinity.exists_mul_mem x

/-- The functions regular on both charts are horizontal. -/
theorem derivation_eq_zero {x : L} (hx : x ∈ j₀.range ⊓ j₁.range) : δ x = 0 :=
  h.isLocallyBoundedConnection.derivation_eq_zero hx

omit [Algebra ℚ R] [IsScalarTower R R[X] A₀] [IsScalarTower R R[X] A₁] in
/-- The horizontal functions are stable under the group. -/
theorem isStable_horizontal :
    C.IsStable (Subalgebra.toSubmodule ((j₀.range ⊓ j₁.range).restrictScalars k)) :=
  h.zero.isStable_range.inf h.infinity.isStable_range

/-- **The torsor comes from the base.** The horizontal functions regular on both charts form a
torsor over `R`; by `Pencil.IsLocallyBoundedConnection.mem_range_aeval` the chart at zero is
their polynomials in the coordinate. -/
theorem isTorsor_horizontal :
    letI : Algebra R ↥((j₀.range ⊓ j₁.range).restrictScalars k) := (j₀.range ⊓ j₁.range).algebra
    haveI : IsScalarTower k R ↥((j₀.range ⊓ j₁.range).restrictScalars k) :=
      IsScalarTower.of_algebraMap_eq fun a ↦ Subtype.ext (IsScalarTower.algebraMap_apply k R L a)
    (hC.isAlgebraCoaction_restrict ((j₀.range ⊓ j₁.range).restrictScalars k)
      h.isStable_horizontal).IsTorsor R := by
  let : Algebra R ↥((j₀.range ⊓ j₁.range).restrictScalars k) := (j₀.range ⊓ j₁.range).algebra
  have : IsScalarTower k R ↥((j₀.range ⊓ j₁.range).restrictScalars k) :=
    IsScalarTower.of_algebraMap_eq fun a ↦ Subtype.ext (IsScalarTower.algebraMap_apply k R L a)
  have hb := h.isLocallyBoundedConnection
  let e := AlgEquiv.ofInjective j₀ h.zero.injective
  let ι : ↥((j₀.range ⊓ j₁.range).restrictScalars k) →ₐ[R] A₀ :=
    e.symm.toAlgHom.comp (Subalgebra.inclusion (inf_le_left : j₀.range ⊓ j₁.range ≤ _))
  have hι : ∀ v, j₀ (ι v) = (v : L) := fun v ↦ congrArg Subtype.val (e.apply_symm_apply _)
  have hcomp : ∀ p : (↥((j₀.range ⊓ j₁.range).restrictScalars k))[X], j₀ (eval₂RingHom (ι : _ →+* A₀) (algebraMap R[X] A₀ X) p) =
      eval₂ ((j₀.range ⊓ j₁.range).restrictScalars k).val.toRingHom (u : L) p := fun p ↦ by
    rw [coe_eval₂RingHom, ← RingHom.coe_coe, Polynomial.hom_eval₂, RingHom.coe_coe, h.zero.coord]
    congr 1
    exact RingHom.ext hι
  refine h.zero.isTorsor.of_polynomial _ ι (LinearMap.ext fun v ↦ ?_) ⟨fun p q hpq ↦ ?_, fun a ↦ ?_⟩
  · refine Module.Flat.rTensor_preserves_injective_linearMap (M := H)
      (j₀.restrictScalars k).toLinearMap h.zero.injective ?_
    have h1 := (hC.isEquivariant_val _ h.isStable_horizontal).apply v
    simp only [LinearMap.comp_apply, AlgHom.coe_toLinearMap, AlgHom.restrictScalars_apply,
      ← LinearMap.rTensor_comp_apply, h.zero.equivariant.apply]
    rw [show (j₀.restrictScalars k).toLinearMap ∘ₗ (ι.restrictScalars k).toLinearMap =
      ((j₀.range ⊓ j₁.range).restrictScalars k).val.toLinearMap from LinearMap.ext hι]
    exact h1.trans (congrArg C.coact (hι v).symm)
  · exact hb.injective_aeval ((hcomp p).symm.trans ((congrArg j₀ hpq).trans (hcomp q)))
  · obtain ⟨p, hp⟩ := hb.mem_range_aeval.2 (⟨a, rfl⟩ : j₀ a ∈ j₀.range)
    exact ⟨p, h.zero.injective ((hcomp p).trans hp)⟩

end TorsorConnection

end LanglandsStatement.ProjectiveLine
