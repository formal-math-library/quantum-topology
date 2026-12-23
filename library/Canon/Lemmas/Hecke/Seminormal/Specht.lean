import Canon.Lemmas.Hecke.Seminormal.MatrixUnits
import Canon.Lemmas.Hecke.Seminormal.Invariant
import Canon.Lemmas.Hecke.Seminormal.Count
import Canon.Lemmas.Algebra.SimpleFamily
import Canon.Lemmas.Hecke.Rank

/-!
# The Specht modules of the Hecke algebra at a generic parameter

For a generic parameter `q` of a field `k` and a Young diagram `μ` with `m` cells,
`HeckeAlgebraB.Seminormal.Specht hq μ` is the seminormal module of `μ`: the free `k`-module on the
standard tableaux of shape `μ`, as a module over the Hecke algebra `HeckeAlgebraB k (q - 1) q m`.

The Hecke algebra acts on the family of all Specht modules through all families of linear
endomorphisms (`HeckeAlgebraB.Seminormal.Specht.action_surjective`); so the Specht modules of
are simple and pairwise non-isomorphic, and their endomorphisms are scalars. Since the squares
of the numbers of standard tableaux of the Young diagrams with `m` cells add up to `m!`, the
rank of the Hecke algebra, the action is also faithful
(`HeckeAlgebraB.Seminormal.Specht.action_bijective`): the Hecke algebra is the product of the
endomorphism algebras of its Specht modules, and every simple module is a Specht module
(`HeckeAlgebraB.Seminormal.Specht.exists_linearEquiv_of_isSimpleModule`).

On the Specht module of the diagram with one row the generators act as `q`, on that of the
diagram with one column as `-1`, and these are the only Specht modules with a non-zero vector
on which all generators act as `q`, respectively as `-1`.
-/

universe u

namespace HeckeAlgebraB

namespace Seminormal

open TensorRep

variable {k : Type u} [Field k] {q : k} {m : ℕ}

/-- The standard fillings of a finite set of cells form a finite type. -/
noncomputable instance fintypeStd (D : Finset (ℕ × ℕ)) (m : ℕ) : Fintype (Std D m) :=
  Fintype.ofFinite _

/-- The Young diagrams with `m` cells form a finite type. This is not a global instance, since
`YD m` is a subtype of Mathlib's type of Young diagrams; the files that sum over the Young
diagrams with `m` cells make it a local instance. -/
noncomputable def fintypeYD (m : ℕ) : Fintype (YD m) :=
  Fintype.ofFinite _

attribute [local instance] fintypeYD

/-- The Specht module of a Young diagram `μ` with `m` cells at a generic parameter `q`: the free
module on the standard tableaux of shape `μ`, on which the Hecke algebra acts by the seminormal
representation. -/
def Specht (_hq : IsGeneric q) (μ : YD m) : Type u := Std μ.1.cells m →₀ k

namespace Specht

variable (hq : IsGeneric q) (μ : YD m)

noncomputable instance : AddCommGroup (Specht hq μ) :=
  inferInstanceAs (AddCommGroup (Std μ.1.cells m →₀ k))

noncomputable instance : Module k (Specht hq μ) :=
  inferInstanceAs (Module k (Std μ.1.cells m →₀ k))

instance : Module.Finite k (Specht hq μ) :=
  inferInstanceAs (Module.Finite k (Std μ.1.cells m →₀ k))

instance : Module.Free k (Specht hq μ) :=
  inferInstanceAs (Module.Free k (Std μ.1.cells m →₀ k))

noncomputable instance : Module (HeckeAlgebraB k (q - 1) q m) (Specht hq μ) :=
  Module.compHom (Std μ.1.cells m →₀ k) (yrep hq μ).toRingHom

noncomputable instance : FunLike (Specht hq μ) (Std μ.1.cells m) k :=
  inferInstanceAs (FunLike (Std μ.1.cells m →₀ k) (Std μ.1.cells m) k)

/-- The basis of the Specht module formed by the standard tableaux. -/
noncomputable def basis : Module.Basis (Std μ.1.cells m) k (Specht hq μ) :=
  Finsupp.basisSingleOne

variable {hq μ}

/-- The Hecke algebra acts on the Specht module by the seminormal representation. -/
theorem smul_def (x : HeckeAlgebraB k (q - 1) q m) (v : Specht hq μ) :
    x • v = yrep hq μ x v :=
  rfl

/-- Two elements of the Specht module with the same coefficients are equal. -/
theorem ext {v w : Specht hq μ} (h : ∀ t, v t = w t) : v = w :=
  DFunLike.ext v w h

variable (hq μ)

instance : IsScalarTower k (HeckeAlgebraB k (q - 1) q m) (Specht hq μ) :=
  ⟨fun c x v => by
    have h : yrep hq μ (c • x) = c • yrep hq μ x := map_smul _ _ _
    exact congrArg (fun f : Module.End k (Std μ.1.cells m →₀ k) => f v) h⟩

/-- The dimension of the Specht module is the number of standard tableaux. -/
theorem finrank_eq : Module.finrank k (Specht hq μ) = Nat.card (Std μ.1.cells m) :=
  Module.finrank_eq_nat_card_basis (basis hq μ)

/-- The Specht module of a diagram with a standard tableau is not zero. -/
theorem nontrivial_of_nonempty [h : Nonempty (Std μ.1.cells m)] : Nontrivial (Specht hq μ) :=
  ⟨⟨basis hq μ h.some, 0, (basis hq μ).ne_zero _⟩⟩

end Specht

/-- **Joint surjectivity.** The Hecke algebra at a generic parameter acts on the family of the
Specht modules of all Young diagrams with `m` cells through all families of linear
endomorphisms. -/
theorem Specht.action_surjective (hq : IsGeneric q) (m : ℕ) :
    Function.Surjective
      (SimpleFamily.action k (HeckeAlgebraB k (q - 1) q m) (fun μ : YD m => Specht hq μ)) := by
  intro g
  obtain ⟨x, hx⟩ := exists_yrep_eq hq (fun μ => (g μ : Module.End k (Std μ.1.cells m →₀ k)))
  refine ⟨x, ?_⟩
  funext μ
  refine LinearMap.ext fun v => ?_
  rw [SimpleFamily.action_apply, Specht.smul_def, hx]
  rfl

/-- **Wedderburn decomposition.** The Hecke algebra at a generic parameter acts faithfully on the
family of its Specht modules, through all families of linear endomorphisms. -/
theorem Specht.action_bijective (hq : IsGeneric q) (m : ℕ) :
    Function.Bijective
      (SimpleFamily.action k (HeckeAlgebraB k (q - 1) q m) (fun μ : YD m => Specht hq μ)) := by
  have : Fintype (YD m) := Fintype.ofFinite _
  have hsum : ∑ μ : YD m, Nat.card (Std μ.1.cells m) ^ 2 = m.factorial := by
    rw [← sum_sq_card_std m,
      Finset.sum_subtype (YoungDiagram.ofCard m) (fun μ => YoungDiagram.mem_ofCard)]
  have hsurj := Specht.action_surjective hq m
  have := HeckeAlgebraB.free k (q - 1) q m
  have := HeckeAlgebraB.finite k (q - 1) q m
  have hfin : Module.finrank k (HeckeAlgebraB k (q - 1) q m) =
      Module.finrank k (Π μ : YD m, Module.End k (Specht hq μ)) := by
    rw [Module.finrank_pi_fintype, HeckeAlgebraB.finrank_eq_factorial, ← hsum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [Module.finrank_linearMap, Specht.finrank_eq, sq]
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (SimpleFamily.action k (HeckeAlgebraB k (q - 1) q m)
      (fun μ : YD m => Specht hq μ)).toLinearMap) hfin).2 hsurj, hsurj⟩

/-- Every Young diagram with `m` cells has a standard tableau. -/
instance nonempty_std_yd (μ : YD m) : Nonempty (Std μ.1.cells m) := by
  obtain ⟨μ, rfl⟩ := μ
  exact nonempty_std μ

instance Specht.nontrivial (hq : IsGeneric q) (μ : YD m) : Nontrivial (Specht hq μ) :=
  Specht.nontrivial_of_nonempty hq μ

/-- The Specht modules at a generic parameter are simple. -/
instance Specht.isSimpleModule (hq : IsGeneric q) (μ : YD m) :
    IsSimpleModule (HeckeAlgebraB k (q - 1) q m) (Specht hq μ) :=
  SimpleFamily.isSimpleModule_of_surjective (Specht.action_surjective hq m) μ

/-- The Specht modules of two different Young diagrams are not isomorphic. -/
theorem Specht.isEmpty_linearEquiv (hq : IsGeneric q) {μ ν : YD m} (h : μ ≠ ν) :
    IsEmpty (Specht hq μ ≃ₗ[HeckeAlgebraB k (q - 1) q m] Specht hq ν) :=
  SimpleFamily.isEmpty_linearEquiv_of_surjective (Specht.action_surjective hq m) h

/-- Every endomorphism of a Specht module that commutes with the Hecke algebra is a scalar. -/
theorem Specht.exists_end_eq_smul (hq : IsGeneric q) (μ : YD m)
    (φ : Module.End (HeckeAlgebraB k (q - 1) q m) (Specht hq μ)) : ∃ c : k, ∀ v, φ v = c • v :=
  SimpleFamily.exists_end_eq_smul_of_surjective (Specht.action_surjective hq m) μ φ

/-- Every simple module of the Hecke algebra at a generic parameter is isomorphic to a Specht
module. -/
theorem Specht.exists_linearEquiv_of_isSimpleModule (hq : IsGeneric q) (W : Type*)
    [AddCommGroup W] [Module (HeckeAlgebraB k (q - 1) q m) W]
    [IsSimpleModule (HeckeAlgebraB k (q - 1) q m) W] :
    ∃ μ : YD m, Nonempty (Specht hq μ ≃ₗ[HeckeAlgebraB k (q - 1) q m] W) :=
  SimpleFamily.exists_linearEquiv_of_bijective (Specht.action_bijective hq m) W

/-- A generator of the Hecke algebra acts on the Specht module by its seminormal operator. -/
theorem Specht.T_smul (hq : IsGeneric q) (μ : YD m) (i : Fin (m - 1)) (v : Specht hq μ) :
    T (q - 1) q i • v = sop q μ.1.cells m i v := by
  rw [Specht.smul_def, rep_T]

open scoped Classical in
/-- The coefficients of the value of a generator on an element of the Specht module. -/
theorem Specht.T_smul_apply (hq : IsGeneric q) (μ : YD m) (i : Fin (m - 1)) (v : Specht hq μ)
    (t : Std μ.1.cells m) :
    (T (q - 1) q i • v) t = wA q (wt q) (t.1 (posL i)) (t.1 (posR i)) * v t +
      wB q (wt q) (t.1 (posR i)) (t.1 (posL i)) *
        (if h : IsStd μ.1.cells (t.1 ∘ Equiv.swap (posL i) (posR i)) then v ⟨_, h⟩ else 0) := by
  rw [Specht.T_smul]
  exact sop_apply i v t

/-- On the Specht module of a Young diagram with one row, every generator acts as the
multiplication by `q`. -/
theorem Specht.T_smul_of_row (hq : IsGeneric q) (μ : YD m) (h : ∀ c ∈ μ.1.cells, c.1 = 0)
    (i : Fin (m - 1)) (v : Specht hq μ) : T (q - 1) q i • v = q • v := by
  rw [Specht.T_smul, sop_eq_of_row hq (ordConnected_cells μ.1)
    (fun a ha b hb => by rw [h a ha, h b hb]) i]
  rfl

/-- On the Specht module of a Young diagram with one column, every generator acts as the
multiplication by `-1`. -/
theorem Specht.T_smul_of_col (hq : IsGeneric q) (μ : YD m) (h : ∀ c ∈ μ.1.cells, c.2 = 0)
    (i : Fin (m - 1)) (v : Specht hq μ) : T (q - 1) q i • v = -v := by
  rw [Specht.T_smul, sop_eq_of_col hq (ordConnected_cells μ.1)
    (fun a ha b hb => by rw [h a ha, h b hb]) i]
  rfl

/-- If all generators multiply a non-zero vector of a Specht module by `q`, the Young diagram
has one row. -/
theorem Specht.row_of_T_smul (hq : IsGeneric q) (μ : YD m) {v : Specht hq μ} (hv : v ≠ 0)
    (h : ∀ i : Fin (m - 1), T (q - 1) q i • v = q • v) : ∀ c ∈ μ.1.cells, c.1 = 0 := by
  intro c hc
  by_contra hne
  refine hv (eq_zero_of_forall_sop_eq hq (ordConnected_cells μ.1) (v := v) (fun i => ?_)
    (a := (0, c.2)) (b := c) ?_ hc rfl (Nat.pos_of_ne_zero hne))
  · rw [← Specht.T_smul, h i]
    rfl
  · exact μ.1.isLowerSet (a := c) (b := (0, c.2)) (Prod.le_def.2 ⟨Nat.zero_le _, le_refl _⟩) hc

/-- If all generators multiply a non-zero vector of a Specht module by `-1`, the Young diagram
has one column. -/
theorem Specht.col_of_T_smul (hq : IsGeneric q) (μ : YD m) {v : Specht hq μ} (hv : v ≠ 0)
    (h : ∀ i : Fin (m - 1), T (q - 1) q i • v = -v) : ∀ c ∈ μ.1.cells, c.2 = 0 := by
  intro c hc
  by_contra hne
  refine hv (eq_zero_of_forall_sop_eq_neg hq (ordConnected_cells μ.1) (v := v) (fun i => ?_)
    (a := (c.1, 0)) (b := c) ?_ hc rfl (Nat.pos_of_ne_zero hne))
  · rw [← Specht.T_smul, h i]
    rfl
  · exact μ.1.isLowerSet (a := c) (b := (c.1, 0)) (Prod.le_def.2 ⟨le_refl _, Nat.zero_le _⟩) hc

end Seminormal

end HeckeAlgebraB
