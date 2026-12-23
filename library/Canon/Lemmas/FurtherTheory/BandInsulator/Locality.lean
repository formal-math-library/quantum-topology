import Canon.Lemmas.FurtherTheory.BandInsulator.FieldHamiltonian
import Canon.Lemmas.BandInsulator.FiniteRange
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Hamiltonians of finite range

On a system whose band is the whole lattice and in which every element moves a state of a single
cell to finitely many cells, the admissible gapped operators of finite range are Hamiltonians, and
every Hamiltonian is joined to one of them without closing the gap.

## Main definitions

* `FurtherTheory.BandInsulator.HasFiniteRange`: an operator couples each cell to the cells at
  differences in one finite set.

## Main results

* `FurtherTheory.BandInsulator.exists_hamiltonian_of_finiteRange`: such operators are Hamiltonians.
* `FurtherTheory.BandInsulator.exists_homotopic_finiteRange`: and represent every homotopy class.
-/

noncomputable section

open KTheory Matrix AltlandZirnbauer
open scoped InnerProductSpace

namespace FurtherTheory.BandInsulator

variable {d : ℕ} {σ : LatticeSymmetry d} {m : ℕ}

/-- A lattice function vanishes outside a finite set. -/
def IsFiniteState (f : σ.LatticeSpace m) : Prop :=
  (Function.support (f : σ.translations → EuclideanSpace ℂ (Fin m))).Finite

/-- The states of single cells are finite. -/
lemma isFiniteState_point (n : σ.translations) (x : EuclideanSpace ℂ (Fin m)) :
    IsFiniteState (σ.point n x) := by
  classical
  refine (Set.finite_singleton n).subset fun l hl => ?_
  by_contra h
  exact hl (by simp [LatticeSymmetry.point, lp.single_apply, show l ≠ n from h])

/-- Sums of finite states are finite. -/
lemma IsFiniteState.add {f f' : σ.LatticeSpace m} (h : IsFiniteState f) (h' : IsFiniteState f') :
    IsFiniteState (f + f') :=
  (h.union h').subset (by rw [lp.coeFn_add]; exact Function.support_add _ _)

/-- The zero state is finite. -/
lemma isFiniteState_zero : IsFiniteState (0 : σ.LatticeSpace m) := by
  rw [IsFiniteState, lp.coeFn_zero]
  simp [Function.support]

/-- Finite sums of finite states are finite. -/
lemma isFiniteState_sum {ι : Type*} (s : Finset ι) {f : ι → σ.LatticeSpace m}
    (h : ∀ i ∈ s, IsFiniteState (f i)) : IsFiniteState (∑ i ∈ s, f i) :=
  Finset.sum_induction _ IsFiniteState (fun _ _ => IsFiniteState.add) isFiniteState_zero h

/-- Multiples of finite states are finite. -/
lemma IsFiniteState.smul (z : ℂ) {f : σ.LatticeSpace m} (h : IsFiniteState f) :
    IsFiniteState (z • f) :=
  h.subset fun l hl hf => hl (by simp [hf])

/-- A finite state is the sum of its values. -/
lemma IsFiniteState.eq_sum {f : σ.LatticeSpace m} (h : IsFiniteState f) :
    f = ∑ a ∈ h.toFinset, σ.point a ((f : σ.translations → EuclideanSpace ℂ (Fin m)) a) := by
  classical
  refine lp.ext (funext fun l => ?_)
  simp only [lp.coeFn_sum, Finset.sum_apply, LatticeSymmetry.point, lp.single_apply,
    Pi.single_apply]
  rw [Finset.sum_ite_eq]
  split_ifs with hl
  · rfl
  · by_contra h0
    exact hl (h.mem_toFinset.2 h0)

/-- An additive map that keeps the states of single cells finite keeps all finite states finite. -/
lemma IsFiniteState.map {m' : ℕ} (Φ : σ.LatticeSpace m →+ σ.LatticeSpace m')
    (hΦ : ∀ a x, IsFiniteState (Φ (σ.point a x))) {f : σ.LatticeSpace m} (h : IsFiniteState f) :
    IsFiniteState (Φ f) := by
  rw [h.eq_sum, map_sum]
  exact isFiniteState_sum _ fun a _ => hΦ a _

variable (S : LatticeSystem σ)

/-- An operator couples each cell only to the cells at differences in one finite set. -/
def HasFiniteRange (X : S.space →L[ℂ] S.space) : Prop :=
  ∃ F : Finset σ.translations, ∀ n x l, l * n⁻¹ ∉ F →
    (S.frame (X (S.toSpace (σ.point n x))) : σ.translations → EuclideanSpace ℂ (Fin S.rank)) l = 0

/-- An operator commutes with the translations and the scalars. -/
def IsInvariant (X : S.space →L[ℂ] S.space) : Prop :=
  ∀ k, σ.extension.ext.rightHom k ∈ σ.translations → ∀ v, S.rep k (X v) = X (S.rep k v)

/-- An operator keeps finite states finite. -/
def IsLocalOp (X : S.space →L[ℂ] S.space) : Prop :=
  ∀ v, IsFiniteState (S.frame v) → IsFiniteState (S.frame (X v))

variable {S}

/-- Admissible operators commute with the translations and the scalars. -/
lemma isInvariant_of_rep_comm {X : S.space →L[ℂ] S.space}
    (h : ∀ e v, S.rep e (X v) =
      ((σ.hamiltonian (σ.extension.ext.rightHom e) : ℤ) : ℂ) • X (S.rep e v)) : IsInvariant S X :=
  fun k hk v => by rw [h k v, σ.hamiltonian_translation _ hk]; simp

/-- Translations carry the state of one cell to that of another. -/
lemma rep_splitting_point (hP : ∀ f, S.projOp f = f) (a n : σ.translations)
    (x : EuclideanSpace ℂ (Fin S.rank)) :
    S.rep (σ.splitting a) (S.toSpace (σ.point n x)) = S.toSpace (σ.point (a * n) x) := by
  classical
  refine S.frame.injective (lp.ext (funext fun l => ?_))
  rw [S.frame_translation, S.frame_toSpace, S.frame_toSpace, hP, hP]
  simp only [LatticeSymmetry.point, lp.single_apply, Pi.single_apply, inv_mul_eq_iff_eq_mul]

/-- An invariant operator is translation invariant in the frame. -/
lemma IsInvariant.apply_point (hP : ∀ f, S.projOp f = f) {X : S.space →L[ℂ] S.space}
    (hX : IsInvariant S X) (n : σ.translations) (x : EuclideanSpace ℂ (Fin S.rank))
    (l : σ.translations) :
    (S.frame (X (S.toSpace (σ.point n x))) : σ.translations → EuclideanSpace ℂ (Fin S.rank)) l =
      (S.frame (X (S.toSpace (σ.point 1 x))) : σ.translations → EuclideanSpace ℂ (Fin S.rank))
        (l * n⁻¹) := by
  have h := hX (σ.splitting n) (by rw [σ.rightHom_splitting]; exact n.2)
    (S.toSpace (σ.point 1 x))
  rw [rep_splitting_point hP, mul_one] at h
  rw [← h, S.frame_translation]
  exact congrArg _ (σ.basis.symm.injective (by simp [mul_comm]))

/-- Invariant local operators have finite range. -/
lemma IsInvariant.hasFiniteRange (hP : ∀ f, S.projOp f = f) {X : S.space →L[ℂ] S.space}
    (hX : IsInvariant S X) (hl : IsLocalOp S X) : HasFiniteRange S X := by
  classical
  have hF : ∀ i : Fin S.rank, IsFiniteState
      (S.frame (X (S.toSpace (σ.point 1 (EuclideanSpace.single i (1 : ℂ)))))) := fun i =>
    hl _ (by rw [S.frame_toSpace, hP]; exact isFiniteState_point _ _)
  refine ⟨Finset.univ.biUnion fun i => (hF i).toFinset, fun n x l hl' => ?_⟩
  rw [hX.apply_point hP]
  have hx : σ.point (1 : σ.translations) x =
      ∑ i, x i • σ.point 1 (EuclideanSpace.single i (1 : ℂ)) := by
    conv_lhs => rw [show x = ∑ i, x i • EuclideanSpace.single i (1 : ℂ) by
      ext j; simp [Pi.single_apply]]
    simp only [LatticeSymmetry.point]
    rw [← lp.lsingle_apply (𝕜 := ℂ), map_sum]
    simp [lp.lsingle_apply]
  let Φ : σ.LatticeSpace S.rank →+ σ.LatticeSpace S.rank :=
    AddMonoidHom.mk' (fun f => S.frame (X (S.toSpace f))) fun f f' => by
      simp [LatticeSystem.toSpace_add]
  show (Φ (σ.point 1 x) : σ.translations → EuclideanSpace ℂ (Fin S.rank)) (l * n⁻¹) = 0
  rw [hx, map_sum, lp.coeFn_sum, Finset.sum_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  have h0 : (S.frame (X (S.toSpace (σ.point 1 (EuclideanSpace.single i (1 : ℂ))))) :
      σ.translations → EuclideanSpace ℂ (Fin S.rank)) (l * n⁻¹) = 0 := by
    by_contra h
    exact hl' (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, (hF i).mem_toFinset.2 h⟩)
  show (S.frame (X (S.toSpace (x i • σ.point 1 _))) :
    σ.translations → EuclideanSpace ℂ (Fin S.rank)) (l * n⁻¹) = 0
  rw [S.toSpace_smul, map_smul, map_smul, lp.coeFn_smul, Pi.smul_apply, h0, smul_zero]

/-- An invariant operator of finite range has a continuous symbol. -/
lemma exists_symbol_of_finiteRange (hP : ∀ f, S.projOp f = f) {X : S.space →L[ℂ] S.space}
    (hX : IsInvariant S X) (hF : HasFiniteRange S X) :
    ∃ U : C(σ.Torus, EuclideanSpace ℂ (Fin S.rank) →L[ℂ] EuclideanSpace ℂ (Fin S.rank)),
      σ.HasBlochSymbol 1 (S.inFrame X) fun χ => U χ := by
  classical
  obtain ⟨F, hF⟩ := hF
  let A : σ.LatticeSpace S.rank →L[ℂ] σ.LatticeSpace S.rank :=
    S.frame.toContinuousLinearMap.comp (X.comp (toSpaceL S))
  let L : σ.translations → (EuclideanSpace ℂ (Fin S.rank) →L[ℂ] EuclideanSpace ℂ (Fin S.rank)) :=
    fun b => (lp.evalCLM ℂ (fun _ : σ.translations => EuclideanSpace ℂ (Fin S.rank)) 2 b).comp
      (A.comp (lp.singleContinuousLinearMap ℂ (fun _ : σ.translations =>
        EuclideanSpace ℂ (Fin S.rank)) 2 1))
  have h : ∀ n v l, (A (σ.point n v) : σ.translations → EuclideanSpace ℂ (Fin S.rank)) l =
      if l * n⁻¹ ∈ F then L (l * n⁻¹) v else 0 := fun n v l => by
    split_ifs with hl
    · exact hX.apply_point hP n v l
    · exact hF n v l hl
  refine ⟨⟨fun χ => ∑ a ∈ F, ((χ a : Circle) : ℂ) • L a, continuous_finsetSum _ fun a _ =>
    (σ.charFun a).continuous.smul continuous_const⟩, ?_⟩
  convert σ.hasBlochSymbol_of_finiteRange F L A (fun n v l => by rw [h n v l]) using 2 with χ
  · rfl
  · funext v
    show (∑ a ∈ F, ((χ a : Circle) : ℂ) • L a) v = _
    simp

/-- **Gapped admissible operators of finite range are Hamiltonians.** -/
theorem exists_hamiltonian_of_finiteRange (hP : ∀ f, S.projOp f = f) (X : S.space →L[ℂ] S.space)
    (hs : ∀ v w, ⟪X v, w⟫_ℂ = ⟪v, X w⟫_ℂ) (hu : IsUnit X)
    (hc : ∀ e v, S.rep e (X v) =
      ((σ.hamiltonian (σ.extension.ext.rightHom e) : ℤ) : ℂ) • X (S.rep e v))
    (hF : HasFiniteRange S X) : ∃ H : S.Hamiltonian, H.op = X :=
  ⟨⟨X, hs, hu, hc, exists_symbol_of_finiteRange hP (isInvariant_of_rep_comm hc) hF⟩, rfl⟩

/-! ### Conjugation by the elements of the extended group -/

variable (S) in
/-- The conjugate of an operator by an element, with the sign `c`. -/
def conjBy (e : σ.extension.carrier) (X : S.space →L[ℂ] S.space) : S.space →L[ℂ] S.space :=
  ⟨{ toFun := fun v =>
        ((σ.hamiltonian (σ.extension.ext.rightHom e) : ℤ) : ℂ) • S.rep e (X (S.rep e⁻¹ v))
     map_add' := fun v w => by simp
     map_smul' := fun z v => by
       simp only [RingHom.id_apply, S.rep_smul, map_smul, map_inv, Int.units_inv_eq_self]
       rw [smul_comm]
       congr 1
       rcases Int.units_eq_one_or (σ.antiunitary (σ.extension.ext.rightHom e)) with h | h <;>
         simp [h, signConj] },
    ((S.rep e).continuous.comp (X.continuous.comp (S.rep e⁻¹).continuous)).const_smul _⟩

/-- The conjugate of an operator, applied. -/
lemma conjBy_apply (e : σ.extension.carrier) (X : S.space →L[ℂ] S.space) (v : S.space) :
    conjBy S e X v =
      ((σ.hamiltonian (σ.extension.ext.rightHom e) : ℤ) : ℂ) • S.rep e (X (S.rep e⁻¹ v)) := rfl

/-- Signs pass through the representation. -/
lemma rep_sign_smul (e : σ.extension.carrier) (s : ℤˣ) (v : S.space) :
    S.rep e (((s : ℤ) : ℂ) • v) = ((s : ℤ) : ℂ) • S.rep e v := by
  rcases Int.units_eq_one_or s with h | h <;> simp [h]

/-- An element and its inverse cancel. -/
lemma rep_rep_inv (e : σ.extension.carrier) (v : S.space) : S.rep e (S.rep e⁻¹ v) = v := by
  rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one]
  rfl

/-- Conjugations compose. -/
lemma conjBy_mul (e e' : σ.extension.carrier) (X : S.space →L[ℂ] S.space) :
    conjBy S (e * e') X = conjBy S e (conjBy S e' X) := by
  refine ContinuousLinearMap.ext fun v => ?_
  simp only [conjBy_apply, map_mul, _root_.mul_inv_rev, mul_apply_eq_comp, rep_sign_smul, smul_smul,
    Units.val_mul, Int.cast_mul]

/-- Conjugation fixes exactly the operators with the graded relation. -/
lemma conjBy_eq_self_iff (e : σ.extension.carrier) (X : S.space →L[ℂ] S.space) :
    conjBy S e X = X ↔ ∀ v, S.rep e (X v) =
      ((σ.hamiltonian (σ.extension.ext.rightHom e) : ℤ) : ℂ) • X (S.rep e v) := by
  constructor
  · intro h v
    conv_rhs => rw [← h]
    rw [conjBy_apply, smul_smul, ← mul_apply_eq_comp (S.rep e⁻¹), ← map_mul, inv_mul_cancel,
      map_one, ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]
    simp
  · intro h
    refine ContinuousLinearMap.ext fun v => ?_
    rw [conjBy_apply, h, smul_smul, rep_rep_inv, ← Int.cast_mul, ← Units.val_mul,
      Int.units_mul_self]
    simp

/-- Conjugation by translations and scalars fixes invariant operators. -/
lemma IsInvariant.conjBy_eq {X : S.space →L[ℂ] S.space} (hX : IsInvariant S X)
    {k : σ.extension.carrier} (hk : σ.extension.ext.rightHom k ∈ σ.translations) :
    conjBy S k X = X :=
  (conjBy_eq_self_iff k X).2 fun v => by
    rw [hX k hk v, σ.hamiltonian_translation _ hk]
    simp

/-- Conjugation keeps the norm bounded. -/
lemma norm_conjBy_le (e : σ.extension.carrier) (X : S.space →L[ℂ] S.space) :
    ‖conjBy S e X‖ ≤ ‖X‖ := by
  have hn : ∀ (g : σ.extension.carrier) (v : S.space), ‖S.rep g v‖ = ‖v‖ := fun g v => by
    rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), norm_eq_sqrt_re_inner (𝕜 := ℂ), S.rep_inner]
    rcases Int.units_eq_one_or (σ.antiunitary (σ.extension.ext.rightHom g)) with h | h <;>
      simp [h, signConj]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
  refine le_trans (le_of_eq ?_) ((X.le_opNorm _).trans (le_of_eq (congrArg _ (hn e⁻¹ v))))
  rcases Int.units_eq_one_or (σ.hamiltonian (σ.extension.ext.rightHom e)) with h | h <;>
    simp [conjBy_apply, h, hn]

/-- Conjugation is additive. -/
lemma conjBy_sub (e : σ.extension.carrier) (X Y : S.space →L[ℂ] S.space) :
    conjBy S e (X - Y) = conjBy S e X - conjBy S e Y := by
  ext v
  simp [conjBy_apply, smul_sub]

/-- Conjugation respects real multiples of sums. -/
lemma conjBy_smul_sum {ι : Type*} (s : Finset ι) (e : σ.extension.carrier) (r : ℝ)
    (X : ι → S.space →L[ℂ] S.space) :
    conjBy S e ((r : ℂ) • ∑ i ∈ s, X i) = (r : ℂ) • ∑ i ∈ s, conjBy S e (X i) := by
  ext v
  simp only [conjBy_apply, _root_.smul_apply, FunLike.coe_sum, Finset.sum_apply,
    Complex.coe_smul, map_smul, map_sum, Finset.smul_sum, smul_comm r]

/-- Conjugation of a symmetric operator is symmetric. -/
lemma inner_conjBy {X : S.space →L[ℂ] S.space} (hX : ∀ v w, ⟪X v, w⟫_ℂ = ⟪v, X w⟫_ℂ)
    (e : σ.extension.carrier) (v w : S.space) : ⟪conjBy S e X v, w⟫_ℂ = ⟪v, conjBy S e X w⟫_ℂ := by
  have h₁ := S.rep_inner e (X (S.rep e⁻¹ v)) (S.rep e⁻¹ w)
  have h₂ := S.rep_inner e (S.rep e⁻¹ v) (X (S.rep e⁻¹ w))
  rw [rep_rep_inv] at h₁ h₂
  rw [conjBy_apply, conjBy_apply, inner_smul_left, inner_smul_right, h₁, h₂, hX]
  rcases Int.units_eq_one_or (σ.hamiltonian (σ.extension.ext.rightHom e)) with h | h <;> simp [h]

/-- The elements carry finite states to finite states if they do so for the states of one cell. -/
lemma isFiniteState_rep (hP : ∀ f, S.projOp f = f)
    (hS : ∀ e x, IsFiniteState (S.frame (S.rep e (S.toSpace (σ.point 1 x)))))
    (e : σ.extension.carrier) {v : S.space} (hv : IsFiniteState (S.frame v)) :
    IsFiniteState (S.frame (S.rep e v)) := by
  rw [← S.toSpace_frame v]
  refine hv.map (AddMonoidHom.mk' (fun f => S.frame (S.rep e (S.toSpace f))) fun f f' => by
    simp [LatticeSystem.toSpace_add]) fun a x => ?_
  show IsFiniteState (S.frame (S.rep e (S.toSpace (σ.point a x))))
  have h : S.rep e (S.toSpace (σ.point a x)) = S.rep (σ.splitting
      ⟨σ.extension.ext.rightHom e * a * (σ.extension.ext.rightHom e)⁻¹,
        σ.normal.conj_mem a a.2 _⟩) (S.rep e (S.toSpace (σ.point 1 x))) := by
    rw [← mul_apply_eq_comp, ← map_mul, ← σ.conj_splitting, inv_mul_cancel_right, map_mul,
      mul_apply_eq_comp, rep_splitting_point hP, mul_one]
  rw [h]
  refine ((hS e x).image (fun l => (⟨σ.extension.ext.rightHom e * a *
      (σ.extension.ext.rightHom e)⁻¹, σ.normal.conj_mem a a.2 _⟩ : σ.translations) * l)).subset
    fun l hl => ⟨_, fun h0 => hl ((S.frame_translation _ _ _).trans h0), mul_inv_cancel_left _ _⟩

/-! ### Symmetric trigonometric approximation -/

/-- The operator of a field whose entries are trigonometric polynomials keeps finite states
finite. -/
lemma isFiniteState_mulOp {K : C(σ.Torus, Matrix (Fin m) (Fin m) ℂ)}
    (hK : ∀ i j, σ.entry K i j ∈ Submodule.span ℂ (Set.range σ.charFun)) {f : σ.LatticeSpace m}
    (hf : IsFiniteState f) : IsFiniteState (σ.mulOp K f) := by
  classical
  refine hf.map (σ.mulOp K).toLinearMap.toAddMonoidHom fun a x => ?_
  have hc : ∀ w ∈ Submodule.span ℂ (Set.range σ.charFun),
      (Function.support (σ.coefficients (w * σ.charFun a) : σ.translations → ℂ)).Finite := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨b, rfl⟩ := hw
      refine (Set.finite_singleton (b * a)).subset fun l hl => ?_
      by_contra h
      refine hl ?_
      rw [← σ.charFun_mul, σ.coefficients_charFun]
      simp [lp.single_apply, show l ≠ b * a from h]
    | zero =>
      rw [zero_mul, map_zero, lp.coeFn_zero]
      simp [Function.support]
    | add u v _ _ hu hv =>
      rw [add_mul, map_add, lp.coeFn_add]
      exact (hu.union hv).subset (Function.support_add _ _)
    | smul z u _ hu =>
      rw [smul_mul_assoc, map_smul, lp.coeFn_smul]
      exact hu.subset fun l hl h0 => hl (by simp [h0])
  refine (Set.finite_iUnion fun i => Set.finite_iUnion fun j => hc _ (hK i j)).subset
    fun l hl => ?_
  by_contra h
  simp only [Set.mem_iUnion, not_exists, Function.mem_support, not_not] at h
  refine hl (PiLp.ext fun i => ?_)
  show (σ.mulOp K (σ.point a x) : σ.translations → EuclideanSpace ℂ (Fin m)) l i = 0
  rw [← σ.component_apply, σ.component_mulOp, lp.coeFn_sum, Finset.sum_apply]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [σ.component_point, map_smul, σ.scalarOp_single, lp.coeFn_smul, Pi.smul_apply, h i j,
    smul_zero]

/-- Continuous fields are approximated by Hermitian trigonometric polynomials if Hermitian. -/
lemma exists_trigonometric_near (K : C(σ.Torus, Matrix (Fin m) (Fin m) ℂ))
    (hK : ∀ χ, (K χ).IsHermitian) {ε : ℝ} (hε : 0 < ε) :
    ∃ K' : C(σ.Torus, Matrix (Fin m) (Fin m) ℂ), (∀ χ, (K' χ).IsHermitian) ∧
      (∀ i j, σ.entry K' i j ∈ Submodule.span ℂ (Set.range σ.charFun)) ∧
      ‖σ.mulOp (K' - K)‖ < ε := by
  let δ : ℝ := ε / ((m : ℝ) * m + 1)
  have hδ : 0 < δ := by positivity
  choose w hw hwd using fun i j =>
    Metric.mem_closure_iff.1 (σ.dense_span_charFun (σ.entry K i j)) δ hδ
  have hstar : ∀ u ∈ Submodule.span ℂ (Set.range σ.charFun),
      star u ∈ Submodule.span ℂ (Set.range σ.charFun) := by
    intro u hu
    induction hu using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨b, rfl⟩ := hu
      refine Submodule.subset_span ⟨b⁻¹, ContinuousMap.ext fun χ => ?_⟩
      simp [LatticeSymmetry.charFun_apply,
        show χ b⁻¹ = (χ b)⁻¹ from MonoidHom.map_inv (χ : σ.translations →* Circle) b,
        ← Circle.coe_inv_eq_conj]
    | zero => simp
    | add u v _ _ hu hv => rw [star_add]; exact add_mem hu hv
    | smul z u _ hu => rw [star_smul]; exact Submodule.smul_mem _ _ hu
  let K' : C(σ.Torus, Matrix (Fin m) (Fin m) ℂ) :=
    ⟨fun χ i j => ((1 / 2 : ℂ) • (w i j + star (w j i))) χ,
      continuous_matrix fun i j => ((1 / 2 : ℂ) • (w i j + star (w j i))).continuous⟩
  refine ⟨K', fun χ => Matrix.IsHermitian.ext fun i j => ?_, fun i j => ?_, ?_⟩
  · show star (((1 / 2 : ℂ) • (w j i + star (w i j))) χ) = ((1 / 2 : ℂ) • (w i j + star (w j i))) χ
    simp
    ring
  · exact Submodule.smul_mem _ _ (add_mem (hw i j) (hstar _ (hw j i)))
  · have hb : ∀ i j, ‖σ.entry (K' - K) i j‖ ≤ δ := fun i j => by
      have e : σ.entry (K' - K) i j =
          (1 / 2 : ℂ) • ((w i j - σ.entry K i j) + star (w j i - σ.entry K j i)) := by
        ext χ
        have h := (hK χ).apply i j
        show ((1 / 2 : ℂ) • (w i j + star (w j i))) χ - K χ i j =
          ((1 / 2 : ℂ) • ((w i j - σ.entry K i j) + star (w j i - σ.entry K j i))) χ
        simp [LatticeSymmetry.entry_apply, ← h]
        ring
      rw [e, norm_smul]
      have h1 := (hwd i j).le
      have h2 := (hwd j i).le
      rw [dist_eq_norm'] at h1 h2
      refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg _)).trans ?_
      rw [norm_star]
      norm_num
      linarith
    refine (σ.norm_mulOp_le _).trans_lt ((Finset.sum_le_sum fun i _ =>
      Finset.sum_le_sum fun j _ => hb i j).trans_lt ?_)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, δ]
    rw [← mul_assoc, mul_div, div_lt_iff₀ (by positivity)]
    nlinarith

/-- **Every Hamiltonian is joined to one of finite range.** -/
theorem exists_homotopic_finiteRange (hP : ∀ f, S.projOp f = f)
    (hS : ∀ e x, IsFiniteState (S.frame (S.rep e (S.toSpace (σ.point 1 x)))))
    (H : S.Hamiltonian) :
    ∃ H' : S.Hamiltonian, HasFiniteRange S H'.op ∧
      (⟨S, H⟩ : GappedSystem σ).Homotopic ⟨S, H'⟩ := by
  classical
  obtain ⟨u, hu⟩ := H.isUnit
  let ε : ℝ := 1 / (‖(↑u⁻¹ : S.space →L[ℂ] S.space)‖ + 1)
  have hε : 0 < ε := by positivity
  obtain ⟨K, hKh, hKt, hKd⟩ := exists_trigonometric_near H.field
    (fun χ => H.isGapped_field.herm χ) hε
  let X₀ : S.space →L[ℂ] S.space :=
    (toSpaceL S).comp ((σ.mulOp K).comp S.frame.toContinuousLinearMap)
  have hX₀ : ∀ v, S.frame (X₀ v) = σ.mulOp K (S.frame v) := fun v =>
    (S.frame_toSpace _).trans (hP _)
  have hnear : ‖X₀ - H.op‖ ≤ ‖σ.mulOp (K - H.field)‖ :=
    ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => by
      rw [← S.frame.norm_map, ← S.frame.norm_map v, _root_.sub_apply, map_sub, hX₀, frame_op,
        ← _root_.sub_apply, ← σ.mulOp_sub]
      exact ContinuousLinearMap.le_opNorm _ _
  have hsym₀ : ∀ v w, ⟪X₀ v, w⟫_ℂ = ⟪v, X₀ w⟫_ℂ := fun v w => by
    rw [← S.frame.inner_map_map, ← S.frame.inner_map_map v, hX₀, hX₀,
      ← ContinuousLinearMap.adjoint_inner_left, σ.adjoint_mulOp K K fun χ => (hKh χ).eq.symm]
  have hinv₀ : IsInvariant S X₀ := by
    intro k hk v
    let n : σ.translations := ⟨_, hk⟩
    obtain ⟨z, hz⟩ : k * (σ.splitting n)⁻¹ ∈ σ.extension.ext.inl.range := by
      rw [σ.extension.ext.range_inl_eq_ker_rightHom, MonoidHom.mem_ker, map_mul, map_inv,
        σ.rightHom_splitting]
      exact mul_inv_cancel _
    rw [← inv_mul_cancel_right k (σ.splitting n), ← hz]
    simp only [map_mul, mul_apply_eq_comp, S.rep_inl, map_smul]
    refine congrArg _ (S.frame.injective ?_)
    let Z : C(σ.Torus, Matrix (Fin S.rank) (Fin S.rank) ℂ) :=
      ⟨fun χ => ((χ n : Circle) : ℂ) • (1 : Matrix (Fin S.rank) (Fin S.rank) ℂ),
        (σ.charFun n).continuous.smul continuous_const⟩
    let M : C(σ.Torus, Matrix (Fin S.rank) (Fin S.rank) ℂ) :=
      ⟨fun χ => Z χ * K χ, Z.continuous.matrix_mul K.continuous⟩
    have hZ : ∀ w, S.frame (S.rep (σ.splitting n) w) = σ.mulOp Z (S.frame w) := fun w =>
      lp.ext (funext fun l => (S.frame_translation n l w).trans
        (σ.mulOp_charFun Z n (fun _ => rfl) _ l).symm)
    rw [hZ, hX₀, hX₀, hZ, ← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply,
      σ.mulOp_comp Z K M (fun _ => rfl), σ.mulOp_comp K Z M fun χ => by
        show (((χ n : Circle) : ℂ) • (1 : Matrix (Fin S.rank) (Fin S.rank) ℂ)) * K χ =
          K χ * (((χ n : Circle) : ℂ) • (1 : Matrix (Fin S.rank) (Fin S.rank) ℂ))
        simp]
  have hloc₀ : IsLocalOp S X₀ := fun v hv => by
    rw [hX₀]
    exact isFiniteState_mulOp hKt hv
  have := σ.finiteIndex
  have := σ.normal
  let _ : Fintype (σ.sym ⧸ σ.translations) := Fintype.ofFinite _
  let lift : σ.sym ⧸ σ.translations → σ.extension.carrier := fun q =>
    Function.surjInv σ.extension.ext.rightHom_surjective q.out
  let X : S.space →L[ℂ] S.space :=
    (((Fintype.card (σ.sym ⧸ σ.translations) : ℝ)⁻¹ : ℝ) : ℂ) • ∑ q, conjBy S (lift q) X₀
  have hlift : ∀ q, σ.extension.ext.rightHom (lift q) = q.out := fun q =>
    Function.surjInv_eq _ _
  have hfix : ∀ e, conjBy S e X = X := by
    intro e
    let g : σ.sym ⧸ σ.translations := QuotientGroup.mk (σ.extension.ext.rightHom e)
    have hterm : ∀ q, conjBy S e (conjBy S (lift q) X₀) = conjBy S (lift (g * q)) X₀ := fun q => by
      rw [← conjBy_mul, show e * lift q = lift (g * q) * ((lift (g * q))⁻¹ * (e * lift q)) from
        (mul_inv_cancel_left _ _).symm, conjBy_mul, hinv₀.conjBy_eq]
      rw [map_mul, map_inv, map_mul, hlift, hlift, ← QuotientGroup.eq, QuotientGroup.out_eq',
        QuotientGroup.mk_mul, QuotientGroup.out_eq']
    simp only [X, conjBy_smul_sum]
    exact congrArg _ (Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun q => hterm q)
  have hcomm := fun e => (conjBy_eq_self_iff e X).1 (hfix e)
  have hsym : ∀ v w, ⟪X v, w⟫_ℂ = ⟪v, X w⟫_ℂ := fun v w => by
    simp only [X, _root_.smul_apply, FunLike.coe_sum, Finset.sum_apply, inner_smul_left,
      inner_smul_right, sum_inner, inner_sum, inner_conjBy hsym₀]
    simp
  have hloc : IsLocalOp S X := fun v hv => by
    simp only [X, _root_.smul_apply, FunLike.coe_sum, Finset.sum_apply, map_smul, map_sum]
    refine (isFiniteState_sum _ fun q _ => ?_).smul _
    rw [conjBy_apply, map_smul]
    exact (isFiniteState_rep hP hS _ (hloc₀ _ (isFiniteState_rep hP hS _ hv))).smul _
  have hnearX : ‖X - H.op‖ < ε := by
    have hcard : (Fintype.card (σ.sym ⧸ σ.translations) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.2 Fintype.card_ne_zero
    have e : X - H.op = (((Fintype.card (σ.sym ⧸ σ.translations) : ℝ)⁻¹ : ℝ) : ℂ) •
        ∑ q, conjBy S (lift q) (X₀ - H.op) := by
      simp only [X, conjBy_sub, Finset.sum_sub_distrib, smul_sub,
        fun q => (conjBy_eq_self_iff (lift q) H.op).2 (H.rep_comm _), Finset.sum_const,
        Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
      rw [Complex.ofReal_inv, Complex.ofReal_natCast, inv_mul_cancel₀ hcard, one_smul]
    have hn : ‖X - H.op‖ ≤ ‖X₀ - H.op‖ := by
      rw [e, norm_smul]
      refine (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum
        fun q _ => norm_conjBy_le _ _)) (norm_nonneg _)).trans (le_of_eq ?_)
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc]
      rw [Complex.ofReal_inv, Complex.ofReal_natCast, norm_inv, Complex.norm_natCast,
        inv_mul_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero), one_mul]
    exact (hn.trans hnear).trans_lt hKd
  have hunit : ∀ t : unitInterval,
      IsUnit ((1 - (t : ℝ) : ℂ) • H.op + ((t : ℝ) : ℂ) • X) := fun t => by
    have e : (1 - (t : ℝ) : ℂ) • H.op + ((t : ℝ) : ℂ) • X =
        (u : S.space →L[ℂ] S.space) *
          (1 - ((t : ℝ) : ℂ) • ((↑u⁻¹ : S.space →L[ℂ] S.space) * (H.op - X))) := by
      rw [mul_sub, mul_smul_comm, ← mul_assoc, Units.mul_inv, one_mul, mul_one, hu]
      module
    rw [e]
    refine u.isUnit.mul (isUnit_one_sub_of_norm_lt_one ?_)
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg t.2.1]
    refine lt_of_le_of_lt (mul_le_mul t.2.2 (norm_mul_le _ _) (norm_nonneg _) zero_le_one) ?_
    rw [one_mul, norm_sub_rev]
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left hnearX.le (norm_nonneg _)) ?_
    rw [mul_one_div, div_lt_one (by positivity)]
    linarith
  have hu' : IsUnit X := by simpa using hunit 1
  have hrange := (isInvariant_of_rep_comm hcomm).hasFiniteRange hP hloc
  obtain ⟨H', hH'⟩ := exists_hamiltonian_of_finiteRange hP X hsym hu' hcomm hrange
  have hc : ∀ (r : ℝ) (Y : S.Hamiltonian) (e : σ.extension.carrier) (v : S.space),
      S.rep e ((r : ℂ) • Y.op v) = ((σ.hamiltonian (σ.extension.ext.rightHom e) : ℤ) : ℂ) •
        (r : ℂ) • Y.op (S.rep e v) := fun r Y e v => by
    rw [Complex.coe_smul, map_smul, Y.rep_comm, smul_comm, ← Complex.coe_smul]
  let path : unitInterval → S.Hamiltonian := fun t =>
    { op := (1 - (t : ℝ) : ℂ) • H.op + ((t : ℝ) : ℂ) • X
      isSymmetric := fun v w => by
        have h1 : ⟪H.op v, w⟫_ℂ = ⟪v, H.op w⟫_ℂ := H.isSymmetric v w
        simp [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, hsym, h1,
          -Complex.coe_smul]
      isUnit := hunit t
      rep_comm := fun e v => by
        simp only [_root_.add_apply, _root_.smul_apply, map_add, smul_add, ← hH']
        rw [← Complex.ofReal_one, ← Complex.ofReal_sub, hc, hc]
      symbol := by
        let L : C(σ.Torus, Matrix (Fin S.rank) (Fin S.rank) ℂ) :=
          (1 - (t : ℝ) : ℂ) • H.field + ((t : ℝ) : ℂ) • H'.field
        refine ⟨⟨fun χ => LinearMap.toContinuousLinearMap (toEuclideanLin (L χ)),
          (LinearMap.continuous_of_finiteDimensional
            ((toEuclideanLin (𝕜 := ℂ) (m := Fin S.rank) (n := Fin S.rank)).trans
              LinearMap.toContinuousLinearMap).toLinearMap).comp L.continuous⟩, ?_⟩
        have h' := σ.hasBlochSymbol_symbolOp 1 L
        simp only [LatticeSymmetry.anti, map_one,
          show decide ((1 : ℤˣ) = -1) = false from rfl] at h'
        refine (?_ : S.inFrame ((1 - (t : ℝ) : ℂ) • H.op + ((t : ℝ) : ℂ) • X) =
          σ.symbolOp 1 L) ▸ h'
        funext f
        show S.frame (((1 - (t : ℝ) : ℂ) • H.op + ((t : ℝ) : ℂ) • X) (S.toSpace f)) = _
        rw [σ.symbolOp_one, show σ.mulOp L = _ from σ.mulOp_add _ _, σ.mulOp_smul, σ.mulOp_smul,
          ← hH']
        simp only [_root_.add_apply, _root_.smul_apply, map_add, map_smul, H.inFrame_op,
          H'.inFrame_op] }
  refine ⟨H', hH' ▸ hrange, S, path, ?_, ?_, ?_⟩
  · exact ((continuous_const.sub (Complex.continuous_ofReal.comp continuous_subtype_val)).smul
      continuous_const).add ((Complex.continuous_ofReal.comp continuous_subtype_val).smul
      continuous_const)
  · exact congrArg (GappedSystem.mk S) (hamiltonian_ext (by simp [path]))
  · exact congrArg (GappedSystem.mk S) (hamiltonian_ext (by simp [path, hH']))

end FurtherTheory.BandInsulator

end
