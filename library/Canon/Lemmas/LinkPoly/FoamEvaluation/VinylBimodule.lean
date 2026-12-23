/-
Bott–Samelson bimodules of positive words and their trace quotient.
-/
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Prod
import Mathlib.Algebra.Module.Rat
import Mathlib.LinearAlgebra.BilinearMap

/-!
# Bimodules of closed positive webs

A bimodule over the polynomials in `k` variables is a module over the polynomials in two copies
of them, the left and the right one.  The trace quotient of a bimodule `M` for `N` consists of the
elements on which the two copies agree, modulo those that every bimodule map into the polynomials
sends to polynomials whose coefficient at `∏ xᵢ ^ (N - 1)` is zero.  It is a functor, and for the
Bott–Samelson bimodule of a word it is the common model of the state space of the closed web of
the word and of its cohomology of matrix factorisations.

* `GlFoam.Vinyl.Bimodule`, `GlFoam.Vinyl.regular`, `GlFoam.Vinyl.Bimodule.op`: bimodules.
* `GlFoam.Vinyl.thick`: tensoring on the left with the bimodule of a thick edge.
* `GlFoam.Vinyl.bottSamelson`: the bimodule of a word.
* `GlFoam.Vinyl.traceQuotient`, `GlFoam.Vinyl.traceMap`: the functor.
-/

namespace GlFoam

namespace Vinyl

/-- The polynomials in the left and the right copy of `k` variables. -/
abbrev Sides (k : ℕ) : Type := MvPolynomial (Fin k ⊕ Fin k) ℚ

/-- A bimodule over the polynomials in `k` variables. -/
structure Bimodule (k : ℕ) where
  /-- The elements. -/
  carrier : Type
  /-- The addition. -/
  [addCommGroup : AddCommGroup carrier]
  /-- The two actions of the variables. -/
  [module : Module (Sides k) carrier]

instance {k : ℕ} (M : Bimodule k) : AddCommGroup M.carrier := M.addCommGroup

noncomputable instance {k : ℕ} (M : Bimodule k) : Module (Sides k) M.carrier := M.module

instance {k : ℕ} : CoeSort (Bimodule k) Type := ⟨Bimodule.carrier⟩

variable {k : ℕ}

noncomputable instance (M : Bimodule k) : Module ℚ M :=
  Module.compHom M (algebraMap ℚ (Sides k))

instance (M : Bimodule k) : IsScalarTower ℚ (Sides k) M :=
  ⟨fun q s m => by rw [Algebra.smul_def, mul_smul]; rfl⟩

/-- Additive maps that commute with all variables are maps of bimodules. -/
noncomputable def ofVariables {M M' : Bimodule k} (f : M →+ M')
    (h : ∀ (x : Fin k ⊕ Fin k) m, f ((MvPolynomial.X x : Sides k) • m) =
      (MvPolynomial.X x : Sides k) • f m) :
    M →ₗ[Sides k] M' where
  toFun := f
  map_add' := map_add f
  map_smul' s m := by
    induction s using MvPolynomial.induction_on generalizing m with
    | C q =>
      rw [RingHom.id_apply, ← MvPolynomial.algebraMap_eq, algebraMap_smul, algebraMap_smul]
      exact map_rat_smul f q m
    | add p q hp hq =>
      rw [RingHom.id_apply] at *
      simp only [add_smul, map_add, hp, hq]
    | mul_X p x hp =>
      simp only [RingHom.id_apply] at *
      rw [mul_smul, hp, h, mul_smul]

/-- The linear map made from an additive map commuting with the variables acts as that map. -/
@[simp]
theorem ofVariables_apply {M M' : Bimodule k} (f : M →+ M')
    (h : ∀ (x : Fin k ⊕ Fin k) m, f ((MvPolynomial.X x : Sides k) • m) =
      (MvPolynomial.X x : Sides k) • f m)
    (m : M) : ofVariables f h m = f m := rfl

/-- Both copies of the variables are sent to the variables. -/
noncomputable def fold (k : ℕ) : Sides k →ₐ[ℚ] MvPolynomial (Fin k) ℚ :=
  MvPolynomial.rename (Sum.elim id id)

/-- The polynomials as a bimodule. -/
noncomputable def regular (k : ℕ) : Bimodule k where
  carrier := MvPolynomial (Fin k) ℚ
  module := Module.compHom _ (fold k).toRingHom

/-- An element of the regular bimodule as a polynomial. -/
noncomputable def toPolynomial {k : ℕ} : regular k ≃+ MvPolynomial (Fin k) ℚ :=
  AddEquiv.refl _

/-- On the regular bimodule both copies act through folding them to one. -/
@[simp]
theorem toPolynomial_smul (s : Sides k) (m : regular k) :
    toPolynomial (s • m) = fold k s * toPolynomial m := rfl

/-- The bimodule with the two sides exchanged. -/
noncomputable def Bimodule.op (M : Bimodule k) : Bimodule k where
  carrier := M.carrier
  module := Module.compHom M.carrier
    (MvPolynomial.rename (R := ℚ) (Sum.swap : Fin k ⊕ Fin k → Fin k ⊕ Fin k)).toRingHom

/-- An element of a bimodule in the opposite bimodule. -/
noncomputable def Bimodule.toOp (M : Bimodule k) : M ≃+ M.op := AddEquiv.refl M.carrier

/-- On the opposite bimodule the two copies of the variables act exchanged. -/
@[simp]
theorem Bimodule.toOp_smul (M : Bimodule k) (s : Sides k) (m : M) :
    s • M.toOp m = M.toOp (MvPolynomial.rename Sum.swap s • m) := rfl

/-! ### Tensoring on the left with the bimodule of a thick edge -/

section Thick

variable (i j : Fin k) (M : Bimodule k)

/-- The sum of the left variables of a thick edge. -/
noncomputable def sumLeft : Sides k := MvPolynomial.X (.inl i) + MvPolynomial.X (.inl j)

/-- The product of the left variables of a thick edge. -/
noncomputable def prodLeft : Sides k := MvPolynomial.X (.inl i) * MvPolynomial.X (.inl j)

/-- The action of the left variable at `i`: on `1 ⊗ u + xᵢ ⊗ v` multiplication by `xᵢ`. -/
noncomputable def thickOperator : Module.End (Sides k) (M.carrier × M.carrier) :=
  LinearMap.prod (-(prodLeft i j • LinearMap.snd (Sides k) M.carrier M.carrier))
    (LinearMap.fst (Sides k) M.carrier M.carrier +
      sumLeft i j • LinearMap.snd (Sides k) M.carrier M.carrier)

/-- The variables in terms of the operator and the variables of the bimodule beneath. -/
noncomputable def thickSubst : Sides k →ₐ[ℚ] Polynomial (Sides k) :=
  MvPolynomial.aeval (Sum.elim
    (fun p => if p = i then Polynomial.X
      else if p = j then Polynomial.C (sumLeft i j) - Polynomial.X
      else Polynomial.C (MvPolynomial.X (.inl p)))
    fun p => Polynomial.C (MvPolynomial.X (.inr p)))

/-- The tensor product of the bimodule `R ⊗ R` over the polynomials symmetric in `xᵢ`, `xⱼ` with a
bimodule: the pair `(u, v)` stands for `1 ⊗ u + xᵢ ⊗ v`. -/
noncomputable def thick : Bimodule k where
  carrier := M.carrier × M.carrier
  module := Module.compHom _
    ((Polynomial.aeval (R := Sides k) (thickOperator i j M)).toRingHom.comp
      (thickSubst i j).toRingHom)

namespace thick

/-- The element `1 ⊗ u + xᵢ ⊗ v`. -/
def mk : M × M →+ thick i j M := AddMonoidHom.id (M.carrier × M.carrier)

variable {i j M}

/-- The coefficient of `1 ⊗ 1`. -/
def fst : thick i j M →+ M := AddMonoidHom.fst M.carrier M.carrier

/-- The coefficient of `xᵢ ⊗ 1`. -/
def snd : thick i j M →+ M := AddMonoidHom.snd M.carrier M.carrier

/-- The first component of a pair in the thick bimodule. -/
@[simp] theorem fst_mk (u : M × M) : fst (mk i j M u) = u.1 := rfl

/-- The second component of a pair in the thick bimodule. -/
@[simp] theorem snd_mk (u : M × M) : snd (mk i j M u) = u.2 := rfl

/-- Elements of the thick bimodule with equal components are equal. -/
@[ext]
theorem ext {m m' : thick i j M} (h₀ : fst m = fst m') (h₁ : snd m = snd m') : m = m' :=
  Prod.ext h₀ h₁

/-- An element of the thick bimodule is the pair of its components. -/
@[simp] theorem mk_fst_snd (m : thick i j M) : mk i j M (fst m, snd m) = m := rfl

/-- A polynomial acts on the thick bimodule by evaluating at the operator of the pair of variables.
-/
theorem smul_def (s : Sides k) (m : M × M) :
    s • mk i j M m = mk i j M (Polynomial.aeval (thickOperator i j M) (thickSubst i j s) m) := rfl

/-- The action of the left variable `i` on a pair of the thick bimodule. -/
theorem variable_left_self (m : thick i j M) :
    (MvPolynomial.X (.inl i) : Sides k) • m =
      mk i j M (-(prodLeft i j • snd m), fst m + sumLeft i j • snd m) := by
  conv_lhs => rw [← mk_fst_snd m]
  rw [smul_def]
  simp [thickSubst, thickOperator]

/-- The action of the left variable `j` on a pair of the thick bimodule. -/
theorem variable_left_other (hij : i ≠ j) (m : thick i j M) :
    (MvPolynomial.X (.inl j) : Sides k) • m =
      mk i j M (sumLeft i j • fst m + prodLeft i j • snd m, -fst m) := by
  conv_lhs => rw [← mk_fst_snd m]
  rw [smul_def]
  simp [thickSubst, thickOperator, hij.symm, Module.algebraMap_end_apply]

/-- A left variable other than `i` and `j` acts componentwise. -/
theorem variable_left_of_ne {p : Fin k} (hi : p ≠ i) (hj : p ≠ j) (m : thick i j M) :
    (MvPolynomial.X (.inl p) : Sides k) • m = mk i j M
      ((MvPolynomial.X (.inl p) : Sides k) • fst m,
        (MvPolynomial.X (.inl p) : Sides k) • snd m) := by
  conv_lhs => rw [← mk_fst_snd m]
  rw [smul_def]
  simp [thickSubst, hi, hj, Module.algebraMap_end_apply]

/-- The right variables act componentwise. -/
theorem variable_right (p : Fin k) (m : thick i j M) :
    (MvPolynomial.X (.inr p) : Sides k) • m = mk i j M
      ((MvPolynomial.X (.inr p) : Sides k) • fst m,
        (MvPolynomial.X (.inr p) : Sides k) • snd m) := by
  conv_lhs => rw [← mk_fst_snd m]
  rw [smul_def]
  simp [thickSubst, Module.algebraMap_end_apply]

/-- The sum of the left variables `i` and `j` acts componentwise. -/
theorem sumLeft_smul (hij : i ≠ j) (m : thick i j M) :
    sumLeft i j • m = mk i j M (sumLeft i j • fst m, sumLeft i j • snd m) := by
  rw [sumLeft, add_smul, variable_left_self, variable_left_other hij, ← map_add, ← sumLeft]
  congr 1
  ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> abel

/-- The product of the left variables `i` and `j` acts componentwise. -/
theorem prodLeft_smul (hij : i ≠ j) (m : thick i j M) :
    prodLeft i j • m = mk i j M (prodLeft i j • fst m, prodLeft i j • snd m) := by
  rw [prodLeft, mul_smul, variable_left_other hij, variable_left_self]
  simp only [fst_mk, snd_mk]
  congr 1
  ext <;> simp only [prodLeft, smul_neg, neg_neg]
  abel

end thick

/-- A map of bimodules gives one of their tensor products with the bimodule of a thick edge. -/
noncomputable def thickMap {M M' : Bimodule k} (f : M →ₗ[Sides k] M') :
    thick i j M →ₗ[Sides k] thick i j M' where
  toFun m := thick.mk i j M' (f (thick.fst m), f (thick.snd m))
  map_add' m m' := by
    rw [← map_add]
    simp
  map_smul' s m := by
    have key : ∀ (q : Polynomial (Sides k)) (v : M.carrier × M.carrier),
        f.prodMap f (Polynomial.aeval (thickOperator i j M) q v) =
          Polynomial.aeval (thickOperator i j M') q (f.prodMap f v) := by
      intro q
      induction q using Polynomial.induction_on' with
      | add p q hp hq =>
        intro v
        rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, map_add, hp, hq]
      | monomial n a =>
        induction n with
        | zero => intro v; simp [Module.algebraMap_end_apply]
        | succ n ih =>
          intro v
          rw [← Polynomial.monomial_mul_X, map_mul, map_mul, Module.End.mul_apply,
            Module.End.mul_apply, ih, Polynomial.aeval_X, Polynomial.aeval_X]
          congr 1
          simp [thickOperator]
    exact key (thickSubst i j s) (thick.fst m, thick.snd m)

/-- The thick map of a bimodule map acts componentwise. -/
@[simp]
theorem thickMap_mk {M M' : Bimodule k} (f : M →ₗ[Sides k] M') (u : M × M) :
    thickMap i j f (thick.mk i j M u) = thick.mk i j M' (f u.1, f u.2) := rfl

end Thick

/-- The Bott–Samelson bimodule of a word, the letter `a` standing for a thick edge between the
strands `a` and `a + 1`; letters beyond the strands are left out. -/
noncomputable def bottSamelson (k : ℕ) : List ℕ → Bimodule k
  | [] => regular k
  | a :: w => if h : a + 1 < k then
      thick ⟨a, by omega⟩ ⟨a + 1, h⟩ (bottSamelson k w)
    else bottSamelson k w

/-- The bimodule of a word with a valid first letter is the thick bimodule of that of the rest. -/
theorem bottSamelson_cons {a : ℕ} {w : List ℕ} (h : a + 1 < k) :
    bottSamelson k (a :: w) = thick ⟨a, by omega⟩ ⟨a + 1, h⟩ (bottSamelson k w) := by
  rw [bottSamelson, dif_pos h]

/-- A letter out of range does not change the bimodule of a word. -/
theorem bottSamelson_cons_of_le {a : ℕ} {w : List ℕ} (h : ¬ a + 1 < k) :
    bottSamelson k (a :: w) = bottSamelson k w := by
  rw [bottSamelson, dif_neg h]

/-! ### The trace quotient -/

/-- The elements on which the left and the right variables agree. -/
noncomputable def invariants (M : Bimodule k) : Submodule (Sides k) M :=
  ⨅ p : Fin k, LinearMap.ker (LinearMap.lsmul (Sides k) M
    (MvPolynomial.X (.inl p) - MvPolynomial.X (.inr p)))

/-- An element is invariant when each left variable acts on it as the right one does. -/
theorem mem_invariants {M : Bimodule k} {m : M} : m ∈ invariants M ↔
    ∀ p, (MvPolynomial.X (.inl p) : Sides k) • m = (MvPolynomial.X (.inr p) : Sides k) • m := by
  simp [invariants, sub_eq_zero]

/-- The coefficient at the product of all variables to the power `N - 1`. -/
noncomputable def topCoefficient (N k : ℕ) : regular k →+ ℚ :=
  (MvPolynomial.lcoeff ℚ (Finsupp.equivFunOnFinite.symm fun _ : Fin k => N - 1)).toAddMonoidHom.comp
    toPolynomial.toAddMonoidHom

/-- The invariant elements that every map into the polynomials sends to top coefficient zero. -/
noncomputable def pairingKernel (N : ℕ) (M : Bimodule k) :
    Submodule (Sides k) (invariants M) where
  carrier := {m | ∀ φ : M →ₗ[Sides k] regular k, topCoefficient N k (φ m.1) = 0}
  add_mem' ha hb φ := by simp [ha φ, hb φ]
  zero_mem' φ := by simp
  smul_mem' s m hm φ := by simpa using hm (s • φ)

/-- The trace quotient of a bimodule. -/
abbrev traceQuotient (N : ℕ) (M : Bimodule k) : Type :=
  invariants M ⧸ pairingKernel N M

/-- Bimodule maps preserve invariant elements. -/
theorem map_mem_invariants {M M' : Bimodule k} (f : M →ₗ[Sides k] M') {m : M}
    (hm : m ∈ invariants M) : f m ∈ invariants M' := by
  rw [mem_invariants] at hm ⊢
  intro p
  rw [← map_smul, ← map_smul, hm]

/-- The map of trace quotients of a map of bimodules. -/
noncomputable def traceMap (N : ℕ) {M M' : Bimodule k} (f : M →ₗ[Sides k] M') :
    traceQuotient N M →ₗ[Sides k] traceQuotient N M' :=
  Submodule.mapQ _ _ (f.restrict fun _ => map_mem_invariants f)
    fun _ hm φ => hm (φ.comp f)

/-- The trace map of a bimodule map on the class of an invariant element. -/
@[simp]
theorem traceMap_mk (N : ℕ) {M M' : Bimodule k} (f : M →ₗ[Sides k] M') (m : invariants M) :
    traceMap N f (Submodule.Quotient.mk m) =
      Submodule.Quotient.mk ⟨f m.1, map_mem_invariants f m.2⟩ := rfl

end Vinyl

end GlFoam
