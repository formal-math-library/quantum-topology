import Canon.Lemmas.FurtherTheory.QuantumTorusUnit
import Canon.Lemmas.StatementNotions.ClusterRealisation.CartanConjugation
import Canon.Lemmas.StatementNotions.ClusterRealisation.CartanFunction

/-!
# The Cartan factor as a function of the logarithms over `D_n ⊗ D_n`

In the extension of `D_n ⊗ D_n` by the logarithms `H i` of the `K i ⊗ 1` and `H' i` of the
`1 ⊗ K' i` the function `q ^ (∑ c i j H i ⊗ H' j)` conjugates `D_n ⊗ D_n` by `adCartan`.  Where `q`
is no root of unity, it is up to a factor the only function of the logarithms that does so.  So in
any algebra over `D_n ⊗ D_n` a unit with this conjugation can be read as a function of the
logarithms in one way alone, if its value at the origin is to be `1`.

## Main results

* `FurtherTheory.ClusterRealisation.of_injective_and_ofFun_injective`: `D_n ⊗ D_n` and the functions
  of the logarithms in the extension.
* `FurtherTheory.ClusterRealisation.cartanFunction_mul_of`: the conjugation.
* `FurtherTheory.ClusterRealisation.eq_smul_cartanFunction`: the functions with this conjugation.
* `FurtherTheory.ClusterRealisation.existsUnique_realisation`: a unit with this conjugation as a
  function of the logarithms.
-/

namespace FurtherTheory.ClusterRealisation

open StatementNotions.ClusterRealisation QuantumGroup.ClusterRealisation Cluster Skein Matrix

variable {k : Type*} [Field k] {v : kˣ} {n : ℕ}

/-- The values of the `H i` of the first and of the `H' i` of the second factor among those of all
four families of logarithms. -/
abbrev outerLogarithms (w : Bool × Bool × Fin n → ℤ) : (Fin n → ℤ) × (Fin n → ℤ) :=
  (fun i => w (false, false, i), fun i => w (true, true, i))

/-- The monomial of a whole path and another one commute up to the exponential of a logarithm at the
weight of the latter. -/
theorem e_cartanPath_mul_e (x : Bool × Bool × Fin n) (a : DiscVertex n ⊕ DiscVertex n → ℤ) :
    (QuantumTorus.e v _ (cartanPath x) : DoubleTorus k v n) * QuantumTorus.e v _ a =
      (((v ^ 2) ^ logarithmValue x (logarithmShift n a) : kˣ) : k) •
        (QuantumTorus.e v _ a * QuantumTorus.e v _ (cartanPath x)) := by
  rw [QuantumTorus.e_mul_e_comm, logarithmValue_logarithmShift, form_doubleMatrix_swap a,
    ← zpow_natCast, ← zpow_mul]
  congr 4
  push_cast
  ring

/-- The image of `K i` in the first factor is the monomial of a whole path. -/
theorem firstFactor_imageK (i : Fin n) :
    firstFactor v (imageK v i) = QuantumTorus.e v _ (cartanPath (false, false, i)) := by
  rw [imageK, firstFactor, QuantumTorus.map_e]
  rfl

/-- The image of `K' i` in the second factor is the monomial of a whole path. -/
theorem secondFactor_imageK' (i : Fin n) :
    secondFactor v (imageK' v i) = QuantumTorus.e v _ (cartanPath (true, true, i)) := by
  rw [imageK', secondFactor, QuantumTorus.map_e]
  rfl

/-- The shift by the Cartan factor has infinite order. -/
theorem not_isOfFinOrder_cartanShift [NeZero n] :
    ¬ IsOfFinOrder (Equiv.ofBijective (cartanShift (n := n)) cartanShift_bijective) := by
  rw [isOfFinOrder_iff_pow_eq_one]
  rintro ⟨m, hm, h⟩
  have h1 : ∀ m : ℕ, (Equiv.ofBijective (cartanShift (n := n)) cartanShift_bijective ^ m)
      (Sum.elim (pathExponent false 0 1) 0) =
        Sum.elim (pathExponent false 0 1) (m • exponentK' (n := n) 0) := fun m => by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih]
      show cartanShift _ = _
      rw [cartanShift_eq, Sum.elim_comp_inl, Sum.elim_comp_inr, map_nsmul, pathWeight_exponentK',
        pathWeight_pathExponent _ _ (by omega), succ_nsmul]
      simp [pieceWeight, Pi.single_apply]
  have h2 := congrFun (h1 m) (.inr (wholePathCentre true 0))
  rw [h] at h2
  have h3 := wholePath_centre (n := n) true true 0 0
  rw [wholePath] at h3
  simp [h3] at h2
  omega

variable {K K' : Fin n → DoubleTorus k v n}

/-- **`D_n ⊗ D_n` and the functions of the logarithms lie in the extension** by the logarithms of
any two of the four families of elements `K i ⊗ 1`, `K' i ⊗ 1`, `1 ⊗ K i` and `1 ⊗ K' i`. -/
theorem of_injective_and_ofFun_injective {a b a' b' : Bool}
    (hK : ∀ i, K i = QuantumTorus.e v _ (cartanPath (a, b, i)))
    (hK' : ∀ i, K' i = QuantumTorus.e v _ (cartanPath (a', b', i)))
    (hv : ∀ j : ℕ, 0 < j → (v : k) ^ j ≠ 1) (hne : (a', b') ≠ (a, b) := by decide) :
    Function.Injective (LogExtension.of (v ^ 2) K K') ∧
      Function.Injective (LogExtension.ofFun (v ^ 2) K K') := by
  obtain ⟨T, F, hT, hF, hs, he⟩ := exists_logarithm_module_doubleTorus (n := n) hv
  let p (w : Bool × Bool × Fin n → ℤ) : (Fin n → ℤ) × (Fin n → ℤ) :=
    (fun i => w (a, b, i), fun i => w (a', b', i))
  let r : ((Fin n → ℤ) × (Fin n → ℤ) → k) →ₐ[k] ((Bool × Bool × Fin n → ℤ) → k) :=
    AlgHom.pi fun w => Pi.evalAlgHom k _ (p w)
  have hr : ∀ ⦃y z⦄, LogRel (v ^ 2) K K' y z → FreeAlgebra.lift k (Sum.elim T (F.comp r)) y =
      FreeAlgebra.lift k (Sum.elim T (F.comp r)) z := fun y z h => by
    cases h with
    | add x y => simp
    | mul x y => simp
    | scalar c => simp
    | add_fun f g => simp
    | mul_fun f g => simp
    | scalar_fun c =>
      rw [FreeAlgebra.lift_ι_apply, AlgHom.commutes]
      exact (F.comp r).commutes c
    | exp i =>
      rw [FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply, hK]
      exact he _
    | exp' i =>
      rw [FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply, hK']
      exact he _
    | shift f x w h h' =>
      rw [map_mul, map_mul, FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply,
        FreeAlgebra.lift_ι_apply]
      have hx : ∀ c ∈ ((QuantumTorus.basis v (quiverForm (doubleMatrix n))).repr x).support,
          p (logarithmShift n c) = w := fun c hc => by
        have hc' := Finsupp.mem_support_iff.1 hc
        refine Prod.ext ?_ ?_ <;>
        refine sub_eq_zero.1 (Matrix.eq_zero_of_mulVec_eq_zero (det_cartanA_ne_zero n)
          (funext fun i => ?_)) <;>
        rw [mulVec_sub, Pi.sub_apply, Pi.zero_apply, sub_eq_zero]
        · exact (logarithmValue_logarithmShift (a, b, i) c).trans
            (form_eq_of_e_mul_eq hv (fun _ _ => form_doubleMatrix_swap _ _) (hK i ▸ h i) hc')
        · exact (logarithmValue_logarithmShift (a', b', i) c).trans
            (form_eq_of_e_mul_eq hv (fun _ _ => form_doubleMatrix_swap _ _) (hK' i ▸ h' i) hc')
      rw [← (QuantumTorus.basis v (quiverForm (doubleMatrix n))).linearCombination_repr x,
        Finsupp.linearCombination_apply, Finsupp.sum]
      simp only [Sum.elim_inl, Sum.elim_inr, map_sum, map_smul, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun c hc => ?_
      rw [mul_smul_comm, smul_mul_assoc, QuantumTorus.basis_apply, AlgHom.comp_apply, hs, ← hx c hc]
      rfl
  have hφ : RingQuot.liftAlgHom k ⟨_, hr⟩ ∘ LogExtension.of (v ^ 2) K K' = T := funext fun x =>
    (RingQuot.liftAlgHom_mkAlgHom_apply k _ hr _).trans (FreeAlgebra.lift_ι_apply _ _)
  have hφ' : RingQuot.liftAlgHom k ⟨_, hr⟩ ∘ LogExtension.ofFun (v ^ 2) K K' = F ∘ r :=
    funext fun f =>
      (RingQuot.liftAlgHom_mkAlgHom_apply k _ hr _).trans (FreeAlgebra.lift_ι_apply _ _)
  have hsurj : Function.Surjective p := fun h =>
    ⟨fun x => if (x.1, x.2.1) = (a, b) then h.1 x.2.2 else h.2 x.2.2,
      Prod.ext (funext fun _ => if_pos rfl) (funext fun _ => if_neg hne)⟩
  exact ⟨.of_comp (hφ ▸ hT), .of_comp (hφ' ▸ hF.comp hsurj.injective_comp_right)⟩

variable (hK : ∀ i, K i = QuantumTorus.e v _ (cartanPath (false, false, i)))
  (hK' : ∀ i, K' i = QuantumTorus.e v _ (cartanPath (true, true, i)))
include hK hK'

/-- The monomials of whole paths are the exponentials of the logarithms. -/
theorem of_e_sum_cartanPath (s : Bool × Bool × Fin n → ℤ) :
    LogExtension.of (v ^ 2) K K'
        (QuantumTorus.e v _ (∑ x, shiftCoefficients s x • cartanPath x)) =
      LogExtension.ofFun (v ^ 2) K K' fun h => (((v ^ 2) ^ (CartanMatrix.A n *ᵥ h.2 ⬝ᵥ
        (outerLogarithms s).1 + CartanMatrix.A n *ᵥ h.1 ⬝ᵥ (outerLogarithms s).2) : kˣ) : k) := by
  have h1 := map_e_sum (T := LogExtension.of (v ^ 2) K K') (F := LogExtension.ofFun (v ^ 2) K K')
    (κ := fun i => cartanPath (false, false, i)) (fun i j => form_cartanPath _ _)
    (fun i => (congrArg _ (hK i).symm).trans (RingQuot.mkAlgHom_rel k (.exp i)))
    fun i => s (true, true, i)
  have h2 := map_e_sum (T := LogExtension.of (v ^ 2) K K') (F := LogExtension.ofFun (v ^ 2) K K')
    (κ := fun i => cartanPath (true, true, i)) (fun i j => form_cartanPath _ _)
    (fun i => (congrArg _ (hK' i).symm).trans (RingQuot.mkAlgHom_rel k (.exp' i)))
    fun i => s (false, false, i)
  have h3 : quiverForm (doubleMatrix n) (∑ i, s (false, false, i) • cartanPath (true, true, i))
      (∑ i, s (true, true, i) • cartanPath (false, false, i)) = 0 := by
    simp only [map_sum, map_zsmul, AddMonoidHom.finsetSum_apply, AddMonoidHom.coe_smul,
      Pi.smul_apply, form_cartanPath, smul_zero, Finset.sum_const_zero]
  have h4 := QuantumTorus.e_mul_e (q := v) (ω := quiverForm (doubleMatrix n))
    (∑ i, s (false, false, i) • cartanPath (true, true, i))
    (∑ i, s (true, true, i) • cartanPath (false, false, i))
  rw [h3, zpow_zero, Units.val_one, one_smul] at h4
  rw [sum_shiftCoefficients, ← h4, map_mul, h1, h2, ← map_mul]
  simp only [zpow_add, Units.val_mul]
  rfl

/-- **The function `q ^ (∑ c i j H i ⊗ H' j)` conjugates `D_n ⊗ D_n` by `adCartan`.** -/
theorem cartanFunction_mul_of (x : DoubleTorus k v n) :
    LogExtension.ofFun (v ^ 2) K K' (cartanFunction (v ^ 2)) * LogExtension.of (v ^ 2) K K' x =
      LogExtension.of (v ^ 2) K K' (adCartan v x) *
        LogExtension.ofFun (v ^ 2) K K' (cartanFunction (v ^ 2)) := by
  have he : ∀ a, LogExtension.ofFun (v ^ 2) K K' (cartanFunction (v ^ 2)) *
      LogExtension.of (v ^ 2) K K' (QuantumTorus.e v _ a) =
      LogExtension.of (v ^ 2) K K' (QuantumTorus.e v _ (cartanShift a)) *
        LogExtension.ofFun (v ^ 2) K K' (cartanFunction (v ^ 2)) := fun a => by
    have h1 := ofFun_cartanFunction_mul_of (v ^ 2) (K := K) (K' := K')
      (w := outerLogarithms (logarithmShift n a)) (x := QuantumTorus.e v _ a)
      (fun i => by rw [hK]; exact e_cartanPath_mul_e _ a)
      (fun i => by rw [hK']; exact e_cartanPath_mul_e _ a)
    set s := logarithmShift n a with hs
    set m := CartanMatrix.A n *ᵥ (outerLogarithms s).1 ⬝ᵥ (outerLogarithms s).2 with hm
    have h2 : quiverForm (doubleMatrix n) a (∑ x, shiftCoefficients s x • cartanPath x) =
        -(2 * m) := by
      have h := sum_shiftCoefficients s fun x => logarithmValue x s
      simp only [smul_eq_mul] at h
      rw [form_doubleMatrix_swap, neg_inj]
      simp only [map_sum, map_zsmul, AddMonoidHom.finsetSum_apply, AddMonoidHom.coe_smul,
        Pi.smul_apply, ← logarithmValue_logarithmShift, ← hs, smul_eq_mul]
      rw [h, cartanExponent_symm s s, ← two_mul, hm, dotProduct_comm]
      rfl
    have h3 : (QuantumTorus.e v _ (cartanShift a) : DoubleTorus k v n) =
        (((v ^ 2) ^ m : kˣ) : k) • (QuantumTorus.e v _ a *
          QuantumTorus.e v _ (∑ x, shiftCoefficients s x • cartanPath x)) := by
      rw [QuantumTorus.e_mul_e, h2, smul_smul, ← Units.val_mul, zpow_neg, zpow_mul, zpow_ofNat,
        mul_inv_cancel, Units.val_one, one_smul, cartanShift_eq_add]
    rw [h1, h3, map_smul, map_mul, of_e_sum_cartanPath hK hK', ← mul_smul_comm, ← map_smul]
    congr 3
    ext h
    simp only [Pi.smul_apply, smul_eq_mul, ← Units.val_mul, ← zpow_add]
    rw [add_comm m]
  exact LinearMap.congr_fun (f := (LinearMap.mulLeft k (LogExtension.ofFun (v ^ 2) K K'
      (cartanFunction (v ^ 2)))).comp (LogExtension.of (v ^ 2) K K').toLinearMap)
    (g := (LinearMap.mulRight k (LogExtension.ofFun (v ^ 2) K K' (cartanFunction (v ^ 2)))).comp
      ((LogExtension.of (v ^ 2) K K').toLinearMap.comp (adCartan v)))
    (QuantumTorus.linearMap_ext fun a => by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, adCartan,
        ← QuantumTorus.basis_apply, Module.Basis.constr_basis, QuantumTorus.basis_apply]
      exact he a) x

omit hK hK' in
/-- Every point of the root lattice is the shift of the logarithms by a monomial. -/
theorem exists_logarithmShift_eq (w : (Fin n → ℤ) × (Fin n → ℤ)) :
    ∃ a, outerLogarithms (logarithmShift n a) = w := by
  have h : ∀ c : Fin n → ℤ,
      pathWeight n (∑ i, c i • Pi.single (pathVertex false i 0) (1 : ℤ)) = c := fun c => by
    simp only [map_sum, map_zsmul, pathWeight_pathVertex]
    ext i
    simp [pieceWeight, Finset.sum_apply, Pi.single_apply]
  refine ⟨Sum.elim (∑ i, w.1 i • Pi.single (pathVertex false i 0) 1)
    (∑ i, (-w.2) i • Pi.single (pathVertex false i 0) 1), Prod.ext (funext fun i => ?_)
      (funext fun i => ?_)⟩
  · exact (one_mul _).trans (congrFun (h w.1) i)
  · exact (neg_one_mul _).trans (neg_eq_iff_eq_neg.2 (congrFun (h (-w.2)) i))

/-- **The Cartan factor among the functions of the logarithms.**  A function of the logarithms that
conjugates `D_n ⊗ D_n` by `adCartan` is a multiple of `q ^ (∑ c i j H i ⊗ H' j)`. -/
theorem eq_smul_cartanFunction (hv : ∀ j : ℕ, 0 < j → (v : k) ^ j ≠ 1)
    {f : (Fin n → ℤ) × (Fin n → ℤ) → k}
    (hf : ∀ x, LogExtension.ofFun (v ^ 2) K K' f * LogExtension.of (v ^ 2) K K' x =
      LogExtension.of (v ^ 2) K K' (adCartan v x) * LogExtension.ofFun (v ^ 2) K K' f) :
    f = f 0 • cartanFunction (v ^ 2) := by
  ext w
  obtain ⟨a, rfl⟩ := exists_logarithmShift_eq w
  set w := outerLogarithms (logarithmShift n a)
  have hs : ∀ g, LogExtension.ofFun (v ^ 2) K K' g *
      LogExtension.of (v ^ 2) K K' (QuantumTorus.e v _ a) =
        LogExtension.of (v ^ 2) K K' (QuantumTorus.e v _ a) *
          LogExtension.ofFun (v ^ 2) K K' fun h => g (h + w) := fun g =>
    (map_mul _ _ _).symm.trans ((RingQuot.mkAlgHom_rel k (.shift g _ w
      (fun i => by rw [hK]; exact e_cartanPath_mul_e _ a)
      fun i => by rw [hK']; exact e_cartanPath_mul_e _ a)).trans (map_mul _ _ _))
  have h : (fun h => f (h + w)) * cartanFunction (v ^ 2) =
      (fun h => cartanFunction (v ^ 2) (h + w)) * f :=
    (of_injective_and_ofFun_injective hK hK' hv).2 <|
      (((QuantumTorus.eUnit v (quiverForm (doubleMatrix n)) a).isUnit.map
        (LogExtension.of (v ^ 2) K K')).mul_right_inj).1 <| by
      rw [QuantumTorus.coe_eUnit, map_mul, map_mul, ← mul_assoc, ← mul_assoc, ← hs, ← hs, hf,
        cartanFunction_mul_of hK hK', mul_assoc, mul_assoc, ← map_mul, ← map_mul, mul_comm f]
  simpa [cartanFunction, mul_comm] using congrFun h 0

section Realisation

variable {B : Type*} [Ring B] [Algebra k B] {g : DoubleTorus k v n →ₐ[k] B} {s : Bˣ}

omit hK hK' in
/-- The powers of a unit that conjugates `D_n ⊗ D_n` by `adCartan` are independent over it. -/
theorem zpowSum_injective_of_adCartan [NeZero n] (hg : Function.Injective g)
    (hs : ∀ x, (s : B) * g x = g (adCartan v x) * s) : Function.Injective (zpowSum g s) := by
  obtain ⟨α, hα⟩ := exists_algEquiv_eq_adCartan (n := n) v
  refine zpowSum_injective hg (fun x => by rw [hα, hs]) (fun a => ?_) not_isOfFinOrder_cartanShift
  rw [hα, adCartan, ← QuantumTorus.basis_apply, Module.Basis.constr_basis]
  rfl

/-- Let the algebra that `D_n ⊗ D_n` and a unit generate be realised by functions of the logarithms
over `D_n ⊗ D_n`.  If the unit conjugates `D_n ⊗ D_n` by `adCartan` and is a function with the value
`1` at the origin, it is the function `q ^ (∑ c i j H i ⊗ H' j)`. -/
theorem apply_eq_cartanFunction (hv : ∀ j : ℕ, 0 < j → (v : k) ^ j ≠ 1)
    (hs : ∀ x, (s : B) * g x = g (adCartan v x) * s)
    {ψ : Algebra.adjoin k (Set.range g ∪ {(s : B), ((s⁻¹ : Bˣ) : B)}) →ₐ[k]
      LogExtension (v ^ 2) K K'}
    (hψ : (∀ x h, ψ ⟨g x, h⟩ = LogExtension.of (v ^ 2) K K' x) ∧
      ∀ h, ∃ f, f 0 = 1 ∧ ψ ⟨s, h⟩ = LogExtension.ofFun (v ^ 2) K K' f) (h) :
    ψ ⟨s, h⟩ = LogExtension.ofFun (v ^ 2) K K' (cartanFunction (v ^ 2)) := by
  obtain ⟨f, h0, hf⟩ := hψ.2 h
  have hx : ∀ x, g x ∈ Algebra.adjoin k (Set.range g ∪ {(s : B), ((s⁻¹ : Bˣ) : B)}) := fun x =>
    Algebra.subset_adjoin (.inl ⟨x, rfl⟩)
  rw [hf, eq_smul_cartanFunction hK hK' hv (f := f) fun x => ?_, h0, one_smul]
  rw [← hf, ← hψ.1 x (hx x), ← hψ.1 (adCartan v x) (hx _), ← map_mul, ← map_mul]
  exact congrArg ψ (Subtype.ext (hs x))

/-- **The realisation by functions of the logarithms.**  Where `q` is no root of unity, the algebra
that `D_n ⊗ D_n` and a unit with the conjugation `adCartan` generate has exactly one realisation in
which the unit is a function of the logarithms with the value `1` at the origin; it is faithful. -/
theorem existsUnique_realisation [NeZero n] (hv : ∀ j : ℕ, 0 < j → (v : k) ^ j ≠ 1)
    (hg : Function.Injective g) (hs : ∀ x, (s : B) * g x = g (adCartan v x) * s) :
    ∃ ψ : Algebra.adjoin k (Set.range g ∪ {(s : B), ((s⁻¹ : Bˣ) : B)}) →ₐ[k]
        LogExtension (v ^ 2) K K', Function.Injective ψ ∧ ∀ φ,
      ((∀ x h, φ ⟨g x, h⟩ = LogExtension.of (v ^ 2) K K' x) ∧
        ∀ h, ∃ f, f 0 = 1 ∧ φ ⟨s, h⟩ = LogExtension.ofFun (v ^ 2) K K' f) ↔ φ = ψ := by
  obtain ⟨α, hα⟩ := exists_algEquiv_eq_adCartan (n := n) v
  let c : (LogExtension (v ^ 2) K K')ˣ := Units.map (LogExtension.ofFun (v ^ 2) K K').toMonoidHom
    (MulEquiv.piUnits.symm fun h => (v ^ 2) ^ (CartanMatrix.A n *ᵥ h.1 ⬝ᵥ h.2))
  have hc : ∀ x, c.val * LogExtension.of (v ^ 2) K K' x =
      LogExtension.of (v ^ 2) K K' (adCartan v x) * c.val := cartanFunction_mul_of hK hK'
  obtain ⟨ψ, ⟨h1, h2⟩, hψ⟩ := existsUnique_algHom_of_conj (α := α)
    (fun x => by rw [hα, hs]) (fun x => by rw [hα, hc]) (zpowSum_injective_of_adCartan hg hs)
  refine ⟨ψ, injective_of_zpowSum_injective (α := α) (fun x => by rw [hα, hs])
    (zpowSum_injective_of_adCartan (of_injective_and_ofFun_injective hK hK' hv).1 hc) h1 h2,
    fun φ => ⟨fun h => hψ φ ⟨h.1, apply_eq_cartanFunction hK hK' hv hs h⟩, ?_⟩⟩
  rintro rfl
  exact ⟨h1, fun h => ⟨cartanFunction (v ^ 2), by simp [cartanFunction], h2 h⟩⟩

end Realisation

end FurtherTheory.ClusterRealisation
