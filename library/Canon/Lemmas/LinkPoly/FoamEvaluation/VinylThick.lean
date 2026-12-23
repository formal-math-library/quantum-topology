/-
The trace quotient of a bimodule with a thick edge on top.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.VinylBimodule
import Canon.Lemmas.Soergel.Demazure
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Algebra.Module.LinearMap.Rat
import Mathlib.Tactic.Module

/-!
# A thick edge on top

The trace quotient of `B ⊗ M`, for the bimodule `B` of a thick edge between the strands `i` and
`j`, is described by the elements of `M` on which the two sides agree on the polynomials symmetric
in `xᵢ`, `xⱼ`.  This description does not change when the two sides of `M` are exchanged, which
gives the invariance of trace quotients of words under rotation.

* `GlFoam.Vinyl.thickInvariants`, `GlFoam.Vinyl.thickKernel`: the description.
* `GlFoam.Vinyl.nonempty_traceQuotient_thick_equiv`: it is the trace quotient.
* `GlFoam.Vinyl.toOp_mem_thickKernel_iff`: exchanging the sides of `M`.
-/

open MvPolynomial

namespace GlFoam

namespace Vinyl

variable {k : ℕ}

/-- On the regular bimodule the left and right variables act equally. -/
theorem regular_left_smul (p : Fin k) (m : regular k) :
    (X (.inl p) : Sides k) • m = (X (.inr p) : Sides k) • m :=
  toPolynomial.injective <| by simp [fold]

/-- On the regular bimodule exchanging the sides changes no action. -/
theorem regular_rename_swap_smul (s : Sides k) (m : regular k) :
    rename Sum.swap s • m = s • m := by
  refine toPolynomial.injective ?_
  rw [toPolynomial_smul, toPolynomial_smul, fold, rename_rename,
    show (Sum.elim id id ∘ Sum.swap : Fin k ⊕ Fin k → Fin k) = Sum.elim id id from
      funext fun x => by cases x <;> rfl]

variable (i j : Fin k)

/-- The sum of the right variables of a thick edge. -/
noncomputable def sumRight : Sides k := X (.inr i) + X (.inr j)

/-- The product of the right variables of a thick edge. -/
noncomputable def prodRight : Sides k := X (.inr i) * X (.inr j)

/-- The difference of the right variables of a thick edge. -/
noncomputable def diffRight : Sides k := X (.inr i) - X (.inr j)

/-- Exchanging the sides sends the left sum to the right one. -/
theorem rename_swap_sumLeft : rename Sum.swap (sumLeft i j) = sumRight i j := by
  simp [sumLeft, sumRight]

/-- Exchanging the sides sends the left product to the right one. -/
theorem rename_swap_prodLeft : rename Sum.swap (prodLeft i j) = prodRight i j := by
  simp [prodLeft, prodRight]

/-- Exchanging the sides sends the right sum to the left one. -/
theorem rename_swap_sumRight : rename Sum.swap (sumRight i j) = sumLeft i j := by
  simp [sumLeft, sumRight]

/-- Exchanging the sides sends the right product to the left one. -/
theorem rename_swap_prodRight : rename Sum.swap (prodRight i j) = prodLeft i j := by
  simp [prodLeft, prodRight]

/-- The elements on which the two sides agree on the polynomials symmetric in `xᵢ`, `xⱼ`. -/
noncomputable def thickInvariants (M : Bimodule k) : Submodule (Sides k) M where
  carrier := {m | (∀ p, p ≠ i → p ≠ j → (X (.inl p) : Sides k) • m = (X (.inr p) : Sides k) • m) ∧
    sumLeft i j • m = sumRight i j • m ∧ prodLeft i j • m = prodRight i j • m}
  add_mem' ha hb :=
    ⟨fun p hi hj => by rw [smul_add, smul_add, ha.1 p hi hj, hb.1 p hi hj],
      by rw [smul_add, smul_add, ha.2.1, hb.2.1], by rw [smul_add, smul_add, ha.2.2, hb.2.2]⟩
  zero_mem' := by simp
  smul_mem' s m hm :=
    ⟨fun p hi hj => by rw [smul_comm, hm.1 p hi hj, smul_comm],
      by rw [smul_comm, hm.2.1, smul_comm], by rw [smul_comm, hm.2.2, smul_comm]⟩

/-- A map into the polynomials that is linear for the right variables and for the left
polynomials symmetric in `xᵢ`, `xⱼ`. -/
structure IsThickDual {M : Bimodule k} (ψ : M →+ regular k) : Prop where
  right : ∀ p m, ψ ((X (.inr p) : Sides k) • m) = (X (.inr p) : Sides k) • ψ m
  left : ∀ p m, p ≠ i → p ≠ j → ψ ((X (.inl p) : Sides k) • m) = (X (.inl p) : Sides k) • ψ m
  sum : ∀ m, ψ (sumLeft i j • m) = sumLeft i j • ψ m
  prod : ∀ m, ψ (prodLeft i j • m) = prodLeft i j • ψ m

/-- The elements that every such map sends, after multiplication by `xᵢ - xⱼ`, to top coefficient
zero. -/
noncomputable def thickKernel (N : ℕ) (M : Bimodule k) :
    Submodule ℚ (thickInvariants i j M) where
  carrier := {m | ∀ ψ : M →+ regular k, IsThickDual i j ψ →
    topCoefficient N k (diffRight i j • ψ m.1) = 0}
  add_mem' ha hb ψ hψ := by simp [ha ψ hψ, hb ψ hψ]
  zero_mem' ψ _ := by simp
  smul_mem' q m hm ψ hψ := by
    rw [Submodule.coe_smul_of_tower, map_rat_smul ψ, smul_comm, map_rat_smul (topCoefficient N k),
      hm ψ hψ, smul_zero]

variable {i j}

/-- A bimodule map on `B ⊗ M` restricts to a dual of `M`. -/
theorem isThickDual_restrict (hij : i ≠ j) {M : Bimodule k}
    (φ : thick i j M →ₗ[Sides k] regular k) :
    IsThickDual i j (φ.toAddMonoidHom.comp ((thick.mk i j M).comp
      ((AddMonoidHom.id M.carrier).prod (0 : M.carrier →+ M.carrier)))) where
  right p m := by simp [← map_smul, thick.variable_right]
  left p m hi hj := by simp [← map_smul, thick.variable_left_of_ne hi hj]
  sum m := by simp [← map_smul, thick.sumLeft_smul hij]
  prod m := by simp [← map_smul, thick.prodLeft_smul hij]

/-- A dual of `M` extends to a bimodule map on `B ⊗ M`. -/
noncomputable def extendThickDual (hij : i ≠ j) {M : Bimodule k} (ψ : M →+ regular k)
    (hψ : IsThickDual i j ψ) : thick i j M →ₗ[Sides k] regular k :=
  ofVariables
    (ψ.comp thick.fst +
      ((smulAddHom (Sides k) (regular k) (X (.inl i))).comp (ψ.comp thick.snd)))
    fun x m => by
      rcases x with p | p
      · by_cases hi : p = i
        · subst hi
          simp only [thick.variable_left_self, AddMonoidHom.add_apply, AddMonoidHom.comp_apply,
            thick.fst_mk, thick.snd_mk, smulAddHom_apply, map_neg, map_add, hψ.sum, hψ.prod]
          simp only [sumLeft, prodLeft]
          module
        by_cases hj : p = j
        · subst hj
          simp only [thick.variable_left_other hij, AddMonoidHom.add_apply,
            AddMonoidHom.comp_apply, thick.fst_mk, thick.snd_mk, smulAddHom_apply, map_neg,
            map_add, hψ.sum, hψ.prod]
          simp only [sumLeft, prodLeft]
          module
        simp [thick.variable_left_of_ne hi hj, hψ.left p _ hi hj,
          smul_comm (X (.inl i) : Sides k)]
      · simp [thick.variable_right, hψ.right, smul_comm (X (.inl i) : Sides k)]

/-- An element of the thick invariants gives an invariant of `B ⊗ M`. -/
theorem mk_mem_invariants (hij : i ≠ j) {M : Bimodule k} {m : M}
    (hm : m ∈ thickInvariants i j M) :
    thick.mk i j M (-((X (.inr j) : Sides k) • m), m) ∈ invariants (thick i j M) := by
  obtain ⟨h1, h2, h3⟩ := hm
  rw [mem_invariants]
  intro p
  by_cases hi : p = i
  · subst hi
    rw [thick.variable_left_self, thick.variable_right]
    simp only [thick.fst_mk, thick.snd_mk, h2, h3, sumRight, prodRight]
    congr 1
    ext <;> dsimp <;> module
  by_cases hj : p = j
  · subst hj
    rw [thick.variable_left_other hij, thick.variable_right]
    simp only [thick.fst_mk, thick.snd_mk, smul_neg, smul_comm (sumLeft i p), h2, h3, sumRight,
      prodRight]
    congr 1
    ext <;> dsimp <;> module
  rw [thick.variable_left_of_ne hi hj, thick.variable_right]
  simp [smul_comm (X (.inl p) : Sides k) (X (.inr j) : Sides k), h1 p hi hj,
    smul_comm (X (.inr p) : Sides k) (X (.inr j) : Sides k)]

/-- An invariant of `B ⊗ M` is determined by its coefficient of `xᵢ ⊗ 1`. -/
theorem eq_mk_of_mem_invariants (hij : i ≠ j) {M : Bimodule k} {z : thick i j M}
    (hz : z ∈ invariants (thick i j M)) :
    thick.snd z ∈ thickInvariants i j M ∧
      z = thick.mk i j M (-((X (.inr j) : Sides k) • thick.snd z), thick.snd z) := by
  rw [mem_invariants] at hz
  have hi := hz i
  rw [thick.variable_left_self, thick.variable_right] at hi
  have hi1 := congrArg thick.fst hi
  have hi2 := congrArg thick.snd hi
  have hj := hz j
  rw [thick.variable_left_other hij, thick.variable_right] at hj
  have hj2 := congrArg thick.snd hj
  simp only [thick.fst_mk, thick.snd_mk] at hi1 hi2 hj2
  have hfst : thick.fst z = -((X (.inr j) : Sides k) • thick.snd z) := by rw [← hj2, neg_neg]
  have hsum : sumLeft i j • thick.snd z = sumRight i j • thick.snd z := by
    rw [sumRight, add_smul, ← hi2, hfst]
    abel
  refine ⟨⟨fun p h h' => ?_, hsum, ?_⟩, thick.ext (by rw [thick.fst_mk, hfst]) (by simp)⟩
  · have := congrArg thick.snd (hz p)
    rwa [thick.variable_left_of_ne h h', thick.variable_right] at this
  · rw [prodRight, mul_smul, eq_comm, ← neg_inj, ← smul_neg, ← hfst, hi1]

/-- The kernel of the trace quotient of `B ⊗ M` in terms of the coefficient of `xᵢ ⊗ 1`. -/
theorem mk_mem_pairingKernel_iff (N : ℕ) (hij : i ≠ j) {M : Bimodule k}
    (m : thickInvariants i j M) :
    (⟨_, mk_mem_invariants hij m.2⟩ : invariants (thick i j M)) ∈ pairingKernel N (thick i j M) ↔
      m ∈ thickKernel i j N M := by
  constructor
  · intro h ψ hψ
    have := h (extendThickDual hij ψ hψ)
    simp only [extendThickDual, ofVariables_apply, AddMonoidHom.add_apply,
      AddMonoidHom.comp_apply, thick.fst_mk, thick.snd_mk, smulAddHom_apply, map_neg,
      hψ.right, regular_left_smul] at this
    rw [diffRight, sub_smul, sub_eq_neg_add]
    simpa using this
  · intro h φ
    have := h _ (isThickDual_restrict hij φ)
    simp only [AddMonoidHom.comp_apply, AddMonoidHom.prod_apply, AddMonoidHom.id_apply,
      AddMonoidHom.zero_apply, LinearMap.toAddMonoidHom_coe] at this
    have hv : thick.mk i j M ((0 : M.carrier), m.1) =
        (X (.inl i) : Sides k) • thick.mk i j M (m.1, 0) := by
      rw [thick.variable_left_self]
      simp
    have hu : thick.mk i j M (-((X (.inr j) : Sides k) • m.1), (0 : M.carrier)) =
        -((X (.inr j) : Sides k) • thick.mk i j M (m.1, 0)) := by
      rw [thick.variable_right, ← map_neg]
      simp
    have hsplit : thick.mk i j M (-((X (.inr j) : Sides k) • m.1), m.1) =
        thick.mk i j M (-((X (.inr j) : Sides k) • m.1), 0) +
          thick.mk i j M (0, m.1) := by
      rw [← map_add]
      simp
    show topCoefficient N k (φ (thick.mk i j M (-((X (.inr j) : Sides k) • m.1), m.1))) = 0
    rw [hsplit, hu, hv]
    simp only [map_add, map_neg, map_smul, regular_left_smul]
    rw [diffRight, sub_smul] at this
    simpa [sub_eq_neg_add] using this

/-- The trace quotient of `B ⊗ M`. -/
theorem nonempty_traceQuotient_thick_equiv (N : ℕ) (hij : i ≠ j) (M : Bimodule k) :
    Nonempty (traceQuotient N (thick i j M) ≃ₗ[ℚ]
      thickInvariants i j M ⧸ thickKernel i j N M) := by
  let f : thickInvariants i j M →+ traceQuotient N (thick i j M) :=
    { toFun := fun m => Submodule.Quotient.mk ⟨_, mk_mem_invariants hij m.2⟩
      map_zero' := by
        rw [Submodule.Quotient.mk_eq_zero]
        convert zero_mem (pairingKernel N (thick i j M))
        simp only [ZeroMemClass.coe_zero, smul_zero, neg_zero]
        exact map_zero (thick.mk i j M)
      map_add' := fun m m' => by
        rw [← Submodule.Quotient.mk_add]
        congr 1
        refine Subtype.ext ?_
        simp only [Submodule.coe_add, smul_add, neg_add, ← map_add, Prod.mk_add_mk] }
  let g := f.toRatLinearMap
  have hsurj : Function.Surjective g := fun x => by
    obtain ⟨⟨z, hz⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨h1, h2⟩ := eq_mk_of_mem_invariants hij hz
    refine ⟨⟨_, h1⟩, ?_⟩
    exact congrArg Submodule.Quotient.mk (Subtype.ext h2.symm)
  have hker : LinearMap.ker g = thickKernel i j N M := by
    ext m
    rw [LinearMap.mem_ker]
    show Submodule.Quotient.mk _ = 0 ↔ _
    rw [Submodule.Quotient.mk_eq_zero]
    exact mk_mem_pairingKernel_iff N hij m
  exact ⟨((Submodule.quotEquivOfEq _ _ hker.symm).trans (g.quotKerEquivOfSurjective hsurj)).symm⟩

/-- The top coefficient does not change when two variables are exchanged. -/
theorem topCoefficient_rename_swap (N : ℕ) (f : regular k) :
    topCoefficient N k (toPolynomial.symm (rename (Equiv.swap i j) (toPolynomial f))) =
      topCoefficient N k f := by
  set d : Fin k →₀ ℕ := Finsupp.equivFunOnFinite.symm fun _ => N - 1 with hd
  have hmap : Finsupp.mapDomain (Equiv.swap i j) d = d := by
    ext p
    rw [Finsupp.mapDomain_equiv_apply]
    simp [hd]
  show coeff d (rename (Equiv.swap i j) (toPolynomial f)) = coeff d (toPolynomial f)
  conv_lhs => rw [← hmap]
  exact coeff_rename_mapDomain _ (Equiv.swap i j).injective _ _

/-- Divided differences recombine to the same top coefficient. -/
theorem topCoefficient_demazure (N : ℕ) (a b : MvPolynomial (Fin k) ℚ) :
    topCoefficient N k (toPolynomial.symm
        ((X i - X j) * (Soergel.demazure i j a - X j * Soergel.demazure i j b))) =
      topCoefficient N k (toPolynomial.symm ((X i - X j) * b)) := by
  have ha := Soergel.demazure_spec i j a
  have hb := Soergel.demazure_spec i j b
  have hval : (X i - X j) * (Soergel.demazure i j a - X j * Soergel.demazure i j b) =
      a - rename (Equiv.swap i j) a - X j * b + X j * rename (Equiv.swap i j) b := by
    linear_combination ha - X j * hb
  have hswap : ∀ f : MvPolynomial (Fin k) ℚ,
      topCoefficient N k (toPolynomial.symm (rename (Equiv.swap i j) f)) =
        topCoefficient N k (toPolynomial.symm f) := fun f => by
    simpa using topCoefficient_rename_swap (i := i) (j := j) N (toPolynomial.symm f)
  have h3 := hswap (X i * b)
  rw [map_mul, rename_X, Equiv.swap_apply_left] at h3
  rw [hval, sub_mul]
  simp only [map_add, map_sub, hswap, h3]
  abel

/-- A dual of `M` gives one of the opposite bimodule with the same values. -/
theorem exists_opThickDual (N : ℕ) (hij : i ≠ j) {M : Bimodule k} (ψ : M →+ regular k)
    (hψ : IsThickDual i j ψ) :
    ∃ χ : M.op →+ regular k, IsThickDual i j χ ∧ ∀ m,
      topCoefficient N k (diffRight i j • χ (M.toOp m)) =
        topCoefficient N k (diffRight i j • ψ m) := by
  let D := Soergel.demazure (k := ℚ) i j
  let θ : M →+ MvPolynomial (Fin k) ℚ :=
    D.toAddMonoidHom.comp (toPolynomial.toAddMonoidHom.comp ψ)
  let χ : M.op →+ regular k := toPolynomial.symm.toAddMonoidHom.comp
    ((θ.comp (smulAddHom (Sides k) M.carrier (X (.inl i))) -
      (AddMonoidHom.mulLeft (X j : MvPolynomial (Fin k) ℚ)).comp θ).comp
      M.toOp.symm.toAddMonoidHom)
  have hχ : ∀ m, toPolynomial (χ (M.toOp m)) =
      θ ((X (.inl i) : Sides k) • m) - X j * θ m := fun m => by
    simp [χ]
  have inv : ∀ (s : Sides k), rename (Equiv.swap i j) (fold k s) = fold k s →
      (∀ m, ψ (s • m) = s • ψ m) → ∀ m, θ (s • m) = fold k s * θ m := fun s hs h m => by
    simp only [θ, D, AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe,
      AddEquiv.coe_toAddMonoidHom, h, toPolynomial_smul]
    exact Soergel.demazure_invariant_mul hij hs _
  have θsum : ∀ m, θ (sumLeft i j • m) = (X i + X j) * θ m := fun m => by
    rw [inv _ ?_ hψ.sum]
    · simp [sumLeft, fold]
    · simp [sumLeft, fold, add_comm]
  have θprod : ∀ m, θ (prodLeft i j • m) = X i * X j * θ m := fun m => by
    rw [inv _ ?_ hψ.prod]
    · simp [prodLeft, fold]
    · simp [prodLeft, fold, mul_comm]
  have θright : ∀ s : Sides k, (∀ m, ψ (s • m) = s • ψ m) →
      rename (Equiv.swap i j) (fold k s) = fold k s →
      ∀ m, toPolynomial (χ (M.toOp (s • m))) = fold k s * toPolynomial (χ (M.toOp m)) := by
    intro s h hs m
    rw [hχ, hχ, smul_comm, inv s hs h, inv s hs h]
    ring
  refine ⟨χ, ⟨fun p m => ?_, fun p m hi hj => ?_, fun m => ?_, fun m => ?_⟩, fun m => ?_⟩
  · obtain ⟨m, rfl⟩ := M.toOp.surjective m
    refine toPolynomial.injective ?_
    rw [Bimodule.toOp_smul, toPolynomial_smul]
    simp only [rename_X, Sum.swap_inr, fold, Sum.elim_inr, id_eq]
    by_cases hi : p = i
    · subst hi
      have e : (X (.inl p) : Sides k) • (X (.inl p) : Sides k) • m =
          sumLeft p j • (X (.inl p) : Sides k) • m - prodLeft p j • m := by
        simp only [sumLeft, prodLeft]
        module
      rw [hχ, hχ, e, map_sub, θsum, θprod]
      ring
    by_cases hj : p = j
    · subst hj
      have e : (X (.inl i) : Sides k) • (X (.inl p) : Sides k) • m = prodLeft i p • m :=
        (mul_smul _ _ _).symm
      have e' : (X (.inl p) : Sides k) • m =
          sumLeft i p • m - (X (.inl i) : Sides k) • m := by
        simp only [sumLeft]
        module
      rw [hχ, hχ, e, e', map_sub, θprod, θsum]
      ring
    rw [θright _ (fun m => hψ.left p m hi hj) (by simp [fold, Equiv.swap_apply_of_ne_of_ne hi hj])]
    simp [fold]
  · obtain ⟨m, rfl⟩ := M.toOp.surjective m
    refine toPolynomial.injective ?_
    rw [Bimodule.toOp_smul, toPolynomial_smul]
    simp only [rename_X, Sum.swap_inl]
    rw [θright _ (fun m => hψ.right p m) (by simp [fold, Equiv.swap_apply_of_ne_of_ne hi hj])]
    simp [fold]
  · obtain ⟨m, rfl⟩ := M.toOp.surjective m
    refine toPolynomial.injective ?_
    rw [Bimodule.toOp_smul, toPolynomial_smul, rename_swap_sumLeft,
      θright _ (fun m => by simp [sumRight, add_smul, hψ.right])
        (by simp [sumRight, fold, add_comm])]
    simp [sumLeft, sumRight, fold]
  · obtain ⟨m, rfl⟩ := M.toOp.surjective m
    refine toPolynomial.injective ?_
    rw [Bimodule.toOp_smul, toPolynomial_smul, rename_swap_prodLeft,
      θright _ (fun m => by simp [prodRight, mul_smul, hψ.right])
        (by simp [prodRight, fold, mul_comm])]
    simp [prodLeft, prodRight, fold]
  · rw [← toPolynomial.symm_apply_apply (diffRight i j • χ (M.toOp m)),
      ← toPolynomial.symm_apply_apply (diffRight i j • ψ m), toPolynomial_smul, toPolynomial_smul,
      hχ]
    simp only [θ, D, AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe,
      AddEquiv.coe_toAddMonoidHom, diffRight, fold, map_sub, rename_X, Sum.elim_inr, id_eq]
    exact topCoefficient_demazure N _ _

/-- The double opposite of a bimodule is the bimodule. -/
theorem Bimodule.smul_toOp_toOp (M : Bimodule k) (s : Sides k) (m : M) :
    s • M.op.toOp (M.toOp m) = M.op.toOp (M.toOp (s • m)) := by
  rw [Bimodule.toOp_smul, Bimodule.toOp_smul, rename_rename, Sum.swap_swap_eq, rename_id_apply]

/-- The symmetric invariants of the opposite bimodule are those of the bimodule. -/
theorem toOp_mem_thickInvariants_iff {M : Bimodule k} (m : M) :
    M.toOp m ∈ thickInvariants i j M.op ↔ m ∈ thickInvariants i j M := by
  show (_ ∧ _ ∧ _) ↔ (_ ∧ _ ∧ _)
  simp only [Bimodule.toOp_smul, rename_X, Sum.swap_inl, Sum.swap_inr, rename_swap_sumLeft,
    rename_swap_sumRight, rename_swap_prodLeft, rename_swap_prodRight,
      EmbeddingLike.apply_eq_iff_eq]
  exact and_congr (forall₂_congr fun _ _ => imp_congr_right fun _ => eq_comm)
    (and_congr eq_comm eq_comm)

/-- Exchanging the sides of `M` keeps the kernel. -/
theorem toOp_mem_thickKernel_iff (N : ℕ) (hij : i ≠ j) {M : Bimodule k}
    (m : thickInvariants i j M) :
    (⟨M.toOp m.1, (toOp_mem_thickInvariants_iff m.1).2 m.2⟩ : thickInvariants i j M.op) ∈
        thickKernel i j N M.op ↔ m ∈ thickKernel i j N M := by
  constructor
  · intro h ψ hψ
    obtain ⟨χ, hχ, hv⟩ := exists_opThickDual N hij ψ hψ
    exact (hv m.1).symm.trans (h χ hχ)
  · intro h ψ hψ
    obtain ⟨χ, hχ, hv⟩ := exists_opThickDual N hij ψ hψ
    let ψ' : M →+ regular k := χ.comp (M.op.toOp.toAddMonoidHom.comp M.toOp.toAddMonoidHom)
    have hs : ∀ s m, ψ' (s • m) = χ (s • M.op.toOp (M.toOp m)) := fun s m => by
      rw [Bimodule.smul_toOp_toOp]
      rfl
    refine (hv (M.toOp m.1)).symm.trans (h ψ' ⟨?_, ?_, ?_, ?_⟩)
    · exact fun p m => (hs _ m).trans (hχ.right p _)
    · exact fun p m hi hj => (hs _ m).trans (hχ.left p _ hi hj)
    · exact fun m => (hs _ m).trans (hχ.sum _)
    · exact fun m => (hs _ m).trans (hχ.prod _)

end Vinyl

end GlFoam
