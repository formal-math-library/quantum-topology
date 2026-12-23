import Canon.Lemmas.ClassicalLanglands.LocalFrame.OperatorProduct
import Canon.Lemmas.ClassicalLanglands.SixOperations.TransferPresentation
import Canon.Lemmas.LanglandsStatement.Whittaker.EtaleTransfer
import Canon.Lemmas.RingTheory.Filtered.ExtTop
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# Transfer modules along a projection

Let `A → A'` carry coordinates to all but the last coordinate `z`. The transfer module of
`A → A'` is the cokernel of `P ↦ P ∂_z` on the operators of `A'`. If moreover `B → B'` is such a
map under it and the powers of `z` are a basis of `B'` over `B`, then the transfer module of
`A' → B'` is the sum of the operators `∂_z ∘ s` and of the extensions of operators `A → B`
preceded by powers of `z`: the base change to `A'` of the transfer module of `A → B`.

## Main results

* `DerivedGeometry.CoordinateSystem.shortExact_projectionSequence`: the presentation.
* `DerivedGeometry.CoordinateSystem.exists_eq_projectionSum_add`,
  `DerivedGeometry.CoordinateSystem.eq_zero_of_projectionSum_add`: the decomposition.
-/

noncomputable section

open MvPolynomial MulOpposite CategoryTheory

universe u

namespace MvPolynomial

variable {B B' σ : Type*} [CommRing B] [CommRing B'] [Algebra B B'] (b : Module.Basis ℕ B B')

/-- Polynomials over an algebra with a basis, in that basis. -/
theorem bijective_sum_smul_map :
    Function.Bijective fun x : ℕ →₀ MvPolynomial σ B =>
      x.sum fun i p => b i • MvPolynomial.map (algebraMap B B') p := by
  classical
  let L : (ℕ →₀ MvPolynomial σ B) →+ MvPolynomial σ B' := Finsupp.liftAddHom fun i =>
    (DistribSMul.toAddMonoidHom (MvPolynomial σ B') (b i)).comp
      (MvPolynomial.map (algebraMap B B')).toAddMonoidHom
  have hcoeff : ∀ (m : σ →₀ ℕ) x, coeff m (L x) =
      Finsupp.linearCombination B b (x.mapRange (coeff m) (coeff_zero m)) := fun m x => by
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy =>
      rw [map_add, coeff_add, hx, hy, ← map_add, Finsupp.mapRange_add fun p q => coeff_add m p q]
    | single i p => simp [L, coeff_map, Algebra.smul_def, mul_comm]
  show Function.Bijective L
  refine ⟨(injective_iff_map_eq_zero L).2 fun x hx => ?_, fun q => ?_⟩
  · refine Finsupp.ext fun i => MvPolynomial.ext _ _ fun m => ?_
    have h := hcoeff m x
    rw [hx, coeff_zero] at h
    simpa using DFunLike.congr_fun (linearIndependent_iff.1 b.linearIndependent _ h.symm) i
  · induction q using MvPolynomial.induction_on' with
    | monomial m y =>
      refine ⟨(b.repr y).mapRange (monomial m) (map_zero _), MvPolynomial.ext _ _ fun l => ?_⟩
      rw [hcoeff, coeff_monomial]
      split_ifs with h
      · rw [show ((b.repr y).mapRange (monomial m) (map_zero _)).mapRange (coeff l) (coeff_zero l) =
          b.repr y from Finsupp.ext fun i => by simp [h]]
        exact b.linearCombination_repr y
      · rw [show ((b.repr y).mapRange (monomial m) (map_zero _)).mapRange (coeff l) (coeff_zero l) =
          0 from Finsupp.ext fun i => by simp [coeff_monomial, h], map_zero]
    | add p q hp hq =>
      obtain ⟨x, rfl⟩ := hp
      obtain ⟨y, rfl⟩ := hq
      exact ⟨x + y, map_add L x y⟩

end MvPolynomial

namespace DerivedGeometry.CoordinateSystem

variable {k A A' : Type u} [Field k] [CommRing A] [Algebra k A] [CommRing A'] [Algebra k A']

/-- The derivation of the last coordinate, as an operator. -/
def lastDeriv {ι : Type*} (c' : CoordinateSystem k A' (ι ⊕ Unit)) : differentialOperators k A' :=
  ⟨(c'.deriv (.inr ()) : A' →ₗ[k] A'), 1, Derivation.isDifferentialOperatorLE_one _⟩

variable [Algebra A A'] [IsScalarTower k A A'] {n : ℕ} (c : CoordinateSystem k A (Fin n))
  (c' : CoordinateSystem k A' (Fin n ⊕ Unit))
  (hc : ∀ i, c'.coord (.inl i) = algebraMap A A' (c.coord i))

include hc in
theorem deriv_last_algebraMap (a : A) : c'.deriv (.inr ()) (algebraMap A A' a) = 0 :=
  LinearMap.congr_fun (c.deriv_inr_comp_algebraMap A' c' hc ()) a

include hc in
theorem derivMonomial_mapDomain_algebraMap [CharZero k] (m : Fin n →₀ ℕ) (a : A) :
    c'.derivMonomial (m.mapDomain Sum.inl) (algebraMap A A' a) =
      algebraMap A A' (c.derivMonomial m a) := by
  have h := LinearMap.congr_fun
    (c.operator_comp_algebraMap A' c' hc (monomial (m.mapDomain Sum.inl) 1)) a
  rw [← rename_monomial, aeval_rename, Sum.elim_comp_inl, aeval_X_left_apply,
    transferOperator_monomial, rename_monomial, operator_monomial, one_smul, one_smul] at h
  exact h

omit [Algebra A A'] [IsScalarTower k A A'] in
theorem lastDeriv_mul_derivMonomial (m : Fin n ⊕ Unit →₀ ℕ) :
    (lastDeriv c').1 * c'.derivMonomial m = c'.derivMonomial m * (lastDeriv c').1 := by
  show (c'.deriv (.inr ()) : A' →ₗ[k] A') * _ = _ * (c'.deriv (.inr ()) : A' →ₗ[k] A')
  rw [← c'.derivMonomial_single, ← c'.derivMonomial_add, ← c'.derivMonomial_add, add_comm]

omit [Field k] [Algebra k A'] in
/-- A polynomial is one without the last variable plus a multiple of it. -/
theorem exists_eq_rename_add_mul_X (q : MvPolynomial (Fin n ⊕ Unit) A') : ∃ r,
    q = rename Sum.inl (aeval (Sum.elim X fun _ => (0 : MvPolynomial (Fin n) A')) q) +
      r * X (.inr ()) := by
  induction q using MvPolynomial.induction_on with
  | C a => exact ⟨0, by simp⟩
  | add p q hp hq =>
    obtain ⟨r, hr⟩ := hp
    obtain ⟨s, hs⟩ := hq
    refine ⟨r + s, ?_⟩
    conv_lhs => rw [hr, hs]
    rw [map_add, map_add]
    ring
  | mul_X p i hp =>
    obtain ⟨r, hr⟩ := hp
    cases i with
    | inl i =>
      refine ⟨r * X (.inl i), ?_⟩
      conv_lhs => rw [hr]
      simp only [map_mul, aeval_X, Sum.elim_inl, rename_X]
      ring
    | inr j => exact ⟨p, by simp⟩

/-- `P ↦ P ∂_z` followed by `P ↦ P ∘ g`. -/
def projectionSequence (c : CoordinateSystem k A (Fin n))
    (c' : CoordinateSystem k A' (Fin n ⊕ Unit))
    (hc : ∀ i, c'.coord (.inl i) = algebraMap A A' (c.coord i)) :
    ShortComplex (ModuleCat.{u} (differentialOperators k A')) :=
  ShortComplex.mk (FilteredAlgebra.rightScalar (op (lastDeriv c')))
    (show ModuleCat.of (differentialOperators k A') (differentialOperators k A') ⟶
        ModuleCat.of (differentialOperators k A') (transferOperators k A A') from
      ModuleCat.ofHom (LinearMap.toSpanSingleton _ _ (transferUnit k A A')))
    (ModuleCat.hom_ext (LinearMap.ext fun P => Subtype.ext (LinearMap.ext fun a => by
      show P.1 (c'.deriv (.inr ()) (algebraMap A A' a)) = 0
      rw [c.deriv_last_algebraMap c' hc, map_zero])))

/-- **The transfer module of a projection is presented by the last derivation.** -/
theorem shortExact_projectionSequence [CharZero k] :
    (c.projectionSequence c' hc).ShortExact := by
  have hop : ∀ r : MvPolynomial (Fin n ⊕ Unit) A',
      ∃ P : differentialOperators k A', P.1 = c'.operator r :=
    fun r => ⟨⟨_, c'.mem_differentialOperators_iff.2 ⟨r, rfl⟩⟩, rfl⟩
  have hsur : ∀ P : differentialOperators k A', ∃ r, c'.operator r = P.1 :=
    fun P => c'.mem_differentialOperators_iff.1 P.2
  refine { exact := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).2 ?_,
           mono_f := (ModuleCat.mono_iff_injective _).2 ?_,
           epi_g := (ModuleCat.epi_iff_surjective _).2 ?_ }
  · show Function.Exact (fun P : differentialOperators k A' => P * lastDeriv c')
      fun P : differentialOperators k A' => P • transferUnit k A A'
    intro P
    constructor
    · intro hP
      obtain ⟨q, hq⟩ := hsur P
      have h0 : c'.operator q ∘ₗ (IsScalarTower.toAlgHom k A A').toLinearMap = 0 := by
        rw [hq]
        exact congrArg (fun t : transferOperators k A A' => t.1) hP
      obtain ⟨r, hr⟩ := exists_eq_rename_add_mul_X q
      rw [(c.operator_comp_eq_zero_iff A' c' hc q).1 h0, map_zero, zero_add] at hr
      obtain ⟨R, hR⟩ := hop r
      refine ⟨R, Subtype.ext ?_⟩
      show R.1 * (lastDeriv c').1 = P.1
      rw [hR, ← hq, hr, operator_mul_X]
      rfl
    · rintro ⟨R, rfl⟩
      exact congrArg (fun f => ModuleCat.Hom.hom f R) (c.projectionSequence c' hc).zero
  · show Function.Injective fun P : differentialOperators k A' => P * lastDeriv c'
    intro P Q h
    obtain ⟨p, hp⟩ := hsur P
    obtain ⟨q, hq⟩ := hsur Q
    have h' : P.1 * (lastDeriv c').1 = Q.1 * (lastDeriv c').1 := congrArg Subtype.val h
    rw [← hp, ← hq] at h'
    have h'' : p * X (.inr ()) = q * X (.inr ()) := c'.operator_injective (by
      rw [operator_mul_X, operator_mul_X]
      exact h')
    refine Subtype.ext ?_
    rw [← hp, ← hq, show p = q from MvPolynomial.ext _ _ fun m => by
      rw [← coeff_mul_X m (.inr ()) p, h'', coeff_mul_X]]
  · show Function.Surjective fun P : differentialOperators k A' => P • transferUnit k A A'
    intro t
    obtain ⟨l, hl⟩ := t.2
    obtain ⟨q, hq⟩ := c.exists_operator_comp_eq A' c' hc hl
    obtain ⟨R, hR⟩ := hop q
    refine ⟨R, Subtype.ext ?_⟩
    show R.1 ∘ₗ (IsScalarTower.toAlgHom k A A').toLinearMap = t.1
    rw [hR, hq]

variable [CharZero k] {B B' : Type u} [CommRing B] [Algebra k B] [Algebra A B]
  [IsScalarTower k A B] [CommRing B'] [Algebra k B'] [Algebra A' B'] [IsScalarTower k A' B']
  [Algebra B B'] [IsScalarTower k B B']

variable (B') in
/-- The extension of an operator which commutes with the last coordinate. -/
def projectionOperator : transferOperators k A B →+ transferOperators k A' B' :=
  ((c'.transferEquiv B').toAddEquiv.toAddMonoidHom.comp
    ((rename Sum.inl).toRingHom.toAddMonoidHom.comp
      (MvPolynomial.map (algebraMap B B')).toAddMonoidHom)).comp
      (c.transferEquiv B).symm.toAddEquiv.toAddMonoidHom

omit [Algebra A A'] [IsScalarTower k A A'] [IsScalarTower k B B'] in
theorem projectionOperator_transferEquiv (p : MvPolynomial (Fin n) B) :
    c.projectionOperator c' B' (c.transferEquiv B p) =
      c'.transferEquiv B' (rename Sum.inl (MvPolynomial.map (algebraMap B B') p)) := by
  show c'.transferEquiv B' (rename Sum.inl
    (MvPolynomial.map (algebraMap B B') ((c.transferEquiv B).symm (c.transferEquiv B p)))) = _
  rw [LinearEquiv.symm_apply_apply]

omit [Algebra A A'] [IsScalarTower k A A'] [Algebra B B'] [IsScalarTower k B B'] in
/-- Extended operators commute with the last coordinate. -/
theorem mulBefore_pow_transferEquiv_rename (i : ℕ) (q : MvPolynomial (Fin n) B') :
    mulBefore (c'.coord (.inr ()) ^ i) (c'.transferEquiv B' (rename Sum.inl q)) =
      algebraMap A' B' (c'.coord (.inr ()) ^ i) • c'.transferEquiv B' (rename Sum.inl q) := by
  classical
  have hd : pderiv (Sum.inr ()) (rename (Sum.inl : Fin n → Fin n ⊕ Unit) q) = 0 := by
    induction q using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => rw [map_add, map_add, hp, hq, add_zero]
    | mul_X p j hp => simp [hp]
  have h := c'.scalarCommutator_transferOperator B' (.inr ()) (rename Sum.inl q)
  rw [hd, map_zero] at h
  refine Subtype.ext (LinearMap.ext fun x => ?_)
  show c'.transferOperator B' (rename Sum.inl q) (c'.coord (.inr ()) ^ i * x) =
    algebraMap A' B' (c'.coord (.inr ()) ^ i) * c'.transferOperator B' (rename Sum.inl q) x
  induction i with
  | zero => simp
  | succ i ih =>
    have h' := LinearMap.congr_fun h (c'.coord (.inr ()) ^ i * x)
    rw [scalarCommutator_apply, LinearMap.zero_apply, sub_eq_zero, smul_eq_mul, ih,
      Algebra.smul_def] at h'
    rw [pow_succ', mul_assoc, h', map_mul]
    ring

omit [Algebra A A'] [IsScalarTower k A A'] [Algebra B B'] [IsScalarTower k B B'] in
/-- Preceding by the last derivation multiplies by the last variable. -/
theorem op_lastDeriv_smul_transferEquiv (p : MvPolynomial (Fin n ⊕ Unit) B') :
    op (lastDeriv c') • c'.transferEquiv B' p = c'.transferEquiv B' (p * X (.inr ())) := by
  induction p using MvPolynomial.induction_on' with
  | monomial m b =>
    refine Subtype.ext ?_
    show c'.transferOperator B' (monomial m b) ∘ₗ (lastDeriv c').1 =
      c'.transferOperator B' _
    rw [MvPolynomial.X, monomial_mul, mul_one, transferOperator_monomial,
      transferOperator_monomial, derivMonomial_add, derivMonomial_single]
    rfl
  | add p q hp hq => rw [map_add, smul_add, hp, hq, add_mul, map_add]

omit [Algebra A A'] [IsScalarTower k A A'] [Algebra B B'] [IsScalarTower k B B'] in
/-- Preceding by the last derivation is injective. -/
theorem eq_zero_of_op_lastDeriv_smul {t : transferOperators k A' B'}
    (ht : op (lastDeriv c') • t = 0) : t = 0 := by
  obtain ⟨p, rfl⟩ := (c'.transferEquiv B').surjective t
  rw [op_lastDeriv_smul_transferEquiv, LinearEquiv.map_eq_zero_iff] at ht
  rw [show p = 0 from MvPolynomial.ext _ _ fun m => by
    rw [← coeff_mul_X m (.inr ()) p, ht, coeff_zero, coeff_zero], map_zero]

variable {d : ℕ} (cB : CoordinateSystem k B (Fin d))
  (cB' : CoordinateSystem k B' (Fin d ⊕ Unit))
  (hcB : ∀ i, cB'.coord (.inl i) = algebraMap B B' (cB.coord i))
  (hz : cB'.coord (.inr ()) = algebraMap A' B' (c'.coord (.inr ())))

variable [Algebra A B'] [IsScalarTower A A' B'] [IsScalarTower A B B']

include hc hcB hz

omit [CharZero k] [IsScalarTower k A B] in
/-- The last derivations agree. -/
theorem deriv_last_algebraMap_tower (y : A') :
    cB'.deriv (.inr ()) (algebraMap A' B' y) = algebraMap A' B' (c'.deriv (.inr ()) y) := by
  classical
  let e₁ : Derivation k A' B' := (cB'.deriv (.inr ())).compAlgebraMap A'
  let e₂ : Derivation k A' B' := (Algebra.linearMap A' B').compDer (c'.deriv (.inr ()))
  have h : e₁ = e₂ := c'.derivation_ext fun j => by
    change cB'.deriv (.inr ()) (algebraMap A' B' (c'.coord j)) =
      algebraMap A' B' (c'.deriv (.inr ()) (c'.coord j))
    cases j with
    | inl i =>
      rw [hc, ← IsScalarTower.algebraMap_apply A A' B', IsScalarTower.algebraMap_apply A B B',
        cB.deriv_last_algebraMap cB' hcB, c.deriv_last_algebraMap c' hc, map_zero]
    | inr j => simp [← hz]
  exact Derivation.congr_fun h y

omit [CharZero k] [IsScalarTower k A B] in
theorem lastDeriv_smul_unit :
    lastDeriv cB' • transferUnit k A' B' = op (lastDeriv c') • transferUnit k A' B' :=
  Subtype.ext (LinearMap.ext fun y => c.deriv_last_algebraMap_tower c' hc cB cB' hcB hz y)

omit [IsScalarTower k A B] in
theorem lastDeriv_smul_monomial (m : Fin n ⊕ Unit →₀ ℕ) (b : B') :
    lastDeriv cB' • c'.transferEquiv B' (monomial m b) =
      c'.transferEquiv B' (monomial (m + Finsupp.single (.inr ()) 1) b +
        monomial m (cB'.deriv (.inr ()) b)) := by
  refine Subtype.ext (LinearMap.ext fun x => ?_)
  show cB'.deriv (.inr ()) (c'.transferOperator B' (monomial m b) x) =
    c'.transferOperator B' _ x
  rw [map_add, LinearMap.add_apply, transferOperator_monomial, transferOperator_monomial,
    transferOperator_monomial, add_comm m, c'.derivMonomial_add, c'.derivMonomial_single]
  simp [c.deriv_last_algebraMap_tower c' hc cB cB' hcB hz, mul_comm]

omit [IsScalarTower k A B] in
theorem coeff_lastDeriv_smul (r : MvPolynomial (Fin n ⊕ Unit) B') (m : Fin n ⊕ Unit →₀ ℕ) :
    coeff (m + Finsupp.single (.inr ()) 1)
      ((c'.transferEquiv B').symm (lastDeriv cB' • c'.transferEquiv B' r)) =
      coeff m r + cB'.deriv (.inr ()) (coeff (m + Finsupp.single (.inr ()) 1) r) := by
  classical
  induction r using MvPolynomial.induction_on' with
  | monomial l b =>
    rw [c.lastDeriv_smul_monomial c' hc cB cB' hcB hz, LinearEquiv.symm_apply_apply, coeff_add]
    simp only [coeff_monomial, add_left_inj, apply_ite (cB'.deriv (.inr ())), map_zero]
  | add p q hp hq =>
    simp only [map_add, smul_add, coeff_add, hp, hq]
    abel

variable (bB : Module.Basis ℕ B B')
  (hbB : ∀ i, bB i = algebraMap A' B' (c'.coord (.inr ()) ^ i))

omit hc hcB hz [Algebra A A'] [IsScalarTower k A A'] [Algebra A B']
  [IsScalarTower A A' B'] [IsScalarTower A B B'] in
/-- The extensions preceded by powers of the last coordinate. -/
def projectionSum : (ℕ →₀ transferOperators k A B) →+ transferOperators k A' B' :=
  Finsupp.liftAddHom fun i => (DistribSMul.toAddMonoidHom (transferOperators k A' B')
    (op (mulOperator (k := k) (c'.coord (.inr ()) ^ i)))).comp (c.projectionOperator c' B')

omit hc hcB hz [Algebra A A'] [IsScalarTower k A A'] [Algebra A B']
  [IsScalarTower A A' B'] [IsScalarTower A B B'] [IsScalarTower k B B'] in
include hbB in
theorem projectionSum_mapRange (x : ℕ →₀ MvPolynomial (Fin n) B) :
    c.projectionSum c' (x.mapRange (c.transferEquiv B) (map_zero _)) =
      c'.transferEquiv B' (rename Sum.inl
        (x.sum fun i p => bB i • MvPolynomial.map (algebraMap B B') p)) := by
  classical
  rw [Finsupp.sum, map_sum, map_sum, projectionSum, Finsupp.liftAddHom_apply,
    Finsupp.sum_mapRange_index fun i => map_zero _]
  refine Finset.sum_congr rfl fun i _ => ?_
  show mulBefore _ (c.projectionOperator c' B' (c.transferEquiv B (x i))) = _
  rw [c.projectionOperator_transferEquiv c', c'.mulBefore_pow_transferEquiv_rename, map_smul,
    map_smul, hbB]

include hbB in
/-- **Every operator is a sum of extensions before functions, up to the last derivation.** -/
theorem exists_eq_projectionSum_add (t : transferOperators k A' B') :
    ∃ (x : ℕ →₀ transferOperators k A B) (s : transferOperators k A' B'),
      t = c.projectionSum c' x + lastDeriv cB' • s := by
  suffices h : ∀ p : MvPolynomial (Fin n ⊕ Unit) B', ∃ (q : MvPolynomial (Fin n) B')
      (s : transferOperators k A' B'),
        c'.transferEquiv B' p = c'.transferEquiv B' (rename Sum.inl q) + lastDeriv cB' • s by
    obtain ⟨p, rfl⟩ := (c'.transferEquiv B').surjective t
    obtain ⟨q, s, hs⟩ := h p
    obtain ⟨x, rfl⟩ := (MvPolynomial.bijective_sum_smul_map bB).2 q
    exact ⟨_, s, by rw [hs, c.projectionSum_mapRange c' bB hbB]⟩
  intro p
  induction p using MvPolynomial.induction_on' with
  | monomial m b =>
    induction hl : m (.inr ()) generalizing m b with
    | zero =>
      refine ⟨monomial (m.comapDomain Sum.inl Sum.inl_injective.injOn) b, 0, ?_⟩
      rw [smul_zero, add_zero, rename_monomial]
      congr 3
      refine Finsupp.ext fun x => ?_
      rcases x with i | j
      · rw [Finsupp.mapDomain_apply Sum.inl_injective, Finsupp.comapDomain_apply]
      · rw [Finsupp.mapDomain_of_notMem_range _ _ (by simp), hl]
    | succ l ih =>
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + Finsupp.single (.inr ()) 1 :=
        ⟨_, (tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (by omega))).symm⟩
      obtain ⟨q, s, hs⟩ := ih m' (cB'.deriv (.inr ()) b) (by simpa using hl)
      refine ⟨-q, c'.transferEquiv B' (monomial m' b) - s, ?_⟩
      have hsub : lastDeriv cB' • (c'.transferEquiv B' (monomial m' b) - s) =
          lastDeriv cB' • c'.transferEquiv B' (monomial m' b) - lastDeriv cB' • s :=
        map_sub (DistribSMul.toAddMonoidHom (transferOperators k A' B') (lastDeriv cB')) _ _
      rw [map_neg, map_neg, hsub, c.lastDeriv_smul_monomial c' hc cB cB' hcB hz, map_add, hs]
      abel
  | add p q hp hq =>
    obtain ⟨x, s, hs⟩ := hp
    obtain ⟨y, r, hr⟩ := hq
    exact ⟨x + y, s + r, by rw [map_add, hs, hr, map_add, map_add, smul_add]; abel⟩

include hbB in
/-- **The sum is direct.** -/
theorem eq_zero_of_projectionSum_add (x : ℕ →₀ transferOperators k A B)
    (s : transferOperators k A' B') (h : c.projectionSum c' x + lastDeriv cB' • s = 0) :
    x = 0 ∧ s = 0 := by
  classical
  obtain ⟨x, rfl⟩ := Finsupp.mapRange_surjective (c.transferEquiv B) (map_zero _)
    (c.transferEquiv B).surjective x
  obtain ⟨r, rfl⟩ := (c'.transferEquiv B').surjective s
  rw [c.projectionSum_mapRange c' bB hbB] at h
  have hr : r = 0 := by
    by_contra hne
    obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image r.support (fun m => m (.inr ()))
      (support_nonempty.2 hne)
    have h' := congrArg
      (fun t => coeff (m + Finsupp.single (.inr ()) 1) ((c'.transferEquiv B').symm t)) h
    simp only [map_add, map_zero, coeff_add, coeff_zero, LinearEquiv.symm_apply_apply,
      c.coeff_lastDeriv_smul c' hc cB cB' hcB hz] at h'
    have h₁ : coeff (m + Finsupp.single (.inr ()) 1) r = 0 := by
      by_contra hc'
      have := hmax _ (mem_support_iff.2 hc')
      simp at this
    have h₂ : coeff (m + Finsupp.single (.inr ()) 1) (rename Sum.inl
        (x.sum fun i p => bB i • MvPolynomial.map (algebraMap B B') p)) = 0 :=
      coeff_rename_eq_zero _ _ _ fun u hu => by
        have := DFunLike.congr_fun hu (.inr ())
        simp [Finsupp.mapDomain_of_notMem_range] at this
    rw [h₁, h₂, map_zero, add_zero, zero_add] at h'
    exact mem_support_iff.1 hm h'
  rw [hr, map_zero, smul_zero, add_zero, LinearEquiv.map_eq_zero_iff,
    map_eq_zero_iff _ (rename_injective _ Sum.inl_injective)] at h
  rw [show x = 0 from (MvPolynomial.bijective_sum_smul_map bB).1 (h.trans (by simp))]
  exact ⟨Finsupp.mapRange_zero, by rw [hr, map_zero]⟩

omit hc [Algebra A A'] [IsScalarTower k A A'] [Algebra A B'] [IsScalarTower A A' B']
  [IsScalarTower A B B'] [IsScalarTower k A B] [IsScalarTower k A' B'] in
include hbB in
/-- Functions killed by the last derivation come from below. -/
theorem exists_algebraMap_eq_of_deriv_last_eq_zero {y : B'}
    (hy : cB'.deriv (.inr ()) y = 0) : ∃ b, algebraMap B B' b = y := by
  have hd : ∀ b, cB'.deriv (.inr ()) (algebraMap B B' b) = 0 := cB.deriv_last_algebraMap cB' hcB
  have hbz : ∀ i, bB i = cB'.coord (.inr ()) ^ i := fun i => by rw [hbB, hz, map_pow]
  have hkey : ∀ (j : ℕ) (x : B'),
      bB.repr (cB'.deriv (.inr ()) x) j = ((j + 1 : ℕ) : B) * bB.repr x (j + 1) := by
    intro j x
    rw [← bB.linearCombination_repr x]
    generalize bB.repr x = v
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add v w hv hw => simp only [map_add, Finsupp.add_apply, mul_add, hv, hw]
    | single i b =>
      have h : cB'.deriv (.inr ()) (b • bB i) = ((i : B) * b) • bB (i - 1) := by
        classical
        rw [Algebra.smul_def, Derivation.leibniz, hd, smul_zero, add_zero, hbz, hbz,
          Derivation.leibniz_pow, deriv_coord, if_pos rfl, Algebra.smul_def (_ * b), map_mul,
          map_natCast]
        simp only [smul_eq_mul, nsmul_eq_mul, mul_one]
        ring
      rw [Finsupp.linearCombination_single, h, map_smul, Module.Basis.repr_self, map_smul,
        Module.Basis.repr_self]
      rcases eq_or_ne i (j + 1) with rfl | hne
      · simp
      · rcases i with _ | i
        · simp
        · simp [show i ≠ j from fun h => hne (by rw [h])]
  have h0 : bB.repr y = Finsupp.single 0 (bB.repr y 0) := by
    refine Finsupp.ext fun j => ?_
    rcases j with _ | j
    · simp
    · have h := hkey j y
      rw [hy, map_zero, Finsupp.zero_apply] at h
      have hu : IsUnit ((j + 1 : ℕ) : B) := by
        rw [← map_natCast (algebraMap k B)]
        exact (Ne.isUnit (Nat.cast_ne_zero.2 (Nat.succ_ne_zero j))).map _
      rw [hu.mul_right_eq_zero.1 h.symm]
      simp
  refine ⟨bB.repr y 0, ?_⟩
  conv_rhs => rw [← bB.linearCombination_repr y, h0, Finsupp.linearCombination_single]
  rw [hbB, pow_zero, map_one, Algebra.smul_def, mul_one]

end DerivedGeometry.CoordinateSystem

end
