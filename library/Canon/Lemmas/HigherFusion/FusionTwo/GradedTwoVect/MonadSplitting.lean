/-
Separable monads on graded 2-vector spaces split.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.GradedTwoVect.SeparableAlgebra
import Canon.Lemmas.HigherFusion.FusionTwo.GradedTwoVect.Adjoints
import Canon.CategoryTheory.Bicategory.Linear.FiniteSemisimpleTwoCategory
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.SimpleModule.IsAlgClosed

/-!
# Separable monads split in the 2-category of graded 2-vector spaces

Over an algebraically closed field the algebra of a separable monad is a product of matrix
algebras, in which the idempotents of the summands become diagonal after a change of basis. The
rows of the blocks are the basis of a functor into the set of blocks, which splits the monad.

## Main results

* `HigherFusion.GradedTwoVect.exists_matrix_form`: the algebra in adapted bases.
* `HigherFusion.GradedTwoVect.separableMonadsSplit`: separable monads split.
-/

universe u v

open CategoryTheory Bicategory Matrix
open scoped Classical

noncomputable section

namespace HigherFusion.GradedTwoVect

variable {k : Type u} [Field k] {G : Type v}

/-- Orthogonal idempotent matrices with sum one are diagonal in a suitable basis. -/
theorem exists_adapted_basis {d : ℕ} {I : Type} [Fintype I]
    (P : I → Matrix (Fin d) (Fin d) k) (hP : ∀ x y, P x * P y = if x = y then P x else 0)
    (hsum : ∑ x, P x = 1) :
    ∃ (J : Type) (_ : Fintype J) (s : J → I) (U : Matrix (Fin d) J k) (V : Matrix J (Fin d) k),
      U * V = 1 ∧ V * U = 1 ∧ ∀ x, V * P x * U = Matrix.diagonal fun j => if s j = x then 1
          else 0 := by
  let W : I → Submodule k (Fin d → k) := fun x => LinearMap.range (P x).mulVecLin
  let B : ∀ x, Module.Basis (Fin (Module.finrank k (W x))) k (W x) := fun x =>
    Module.finBasis k (W x)
  let J : Type := Σ x, Fin (Module.finrank k (W x))
  let U : Matrix (Fin d) J k := Matrix.of fun l j => (B j.1 j.2).1 l
  let V : Matrix J (Fin d) k := Matrix.of fun j l =>
    (B j.1).repr ⟨P j.1 *ᵥ Pi.single l 1, ⟨Pi.single l 1, rfl⟩⟩ j.2
  have hfix : ∀ (x : I) (j : J), P x *ᵥ (B j.1 j.2).1 = if x = j.1 then (B j.1 j.2).1 else 0 :=
    fun x j => by
      obtain ⟨v, hv⟩ := (B j.1 j.2).2
      rw [← hv]
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hP]
      split_ifs with h
      · rw [h]
      · simp
  have hV : ∀ (j : J) (v : Fin d → k), (V *ᵥ v) j = (B j.1).repr ⟨P j.1 *ᵥ v, ⟨v, rfl⟩⟩ j.2 :=
    fun j v => by
      have hv : (⟨P j.1 *ᵥ v, ⟨v, rfl⟩⟩ : W j.1) =
          ∑ l, v l • (⟨P j.1 *ᵥ Pi.single l 1, ⟨Pi.single l 1, rfl⟩⟩ : W j.1) := Subtype.ext (by
        rw [Submodule.coe_sum]
        simp only [SetLike.val_smul, ← Matrix.mulVec_smul, ← Matrix.mulVec_sum]
        congr 1
        conv_lhs => rw [pi_eq_sum_univ v]
        exact Finset.sum_congr rfl fun l _ => by
          ext m
          simp [Pi.single_apply, eq_comm])
      rw [hv, map_sum, Finsupp.finsetSum_apply]
      simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
      exact Finset.sum_congr rfl fun l _ => mul_comm _ _
  have hVU : ∀ x, V * P x * U = Matrix.diagonal fun j : J => if j.1 = x then 1 else 0 :=
    fun x => by
      ext j j'
      rw [Matrix.mul_assoc]
      change (V *ᵥ fun l => (P x * U) l j') j = _
      have hcol : (fun l => (P x * U) l j') = P x *ᵥ (B j'.1 j'.2).1 := rfl
      rw [hcol, hfix, hV]
      by_cases hx : x = j'.1
      · subst hx
        simp only [if_true]
        obtain ⟨x, a⟩ := j
        obtain ⟨y, b⟩ := j'
        by_cases hxy : x = y
        · subst hxy
          have : (⟨P x *ᵥ (B x b).1, ⟨_, rfl⟩⟩ : W x) = B x b :=
            Subtype.ext ((hfix x ⟨x, b⟩).trans (if_pos rfl))
          rw [this, Module.Basis.repr_self, Matrix.diagonal_apply, Finsupp.single_apply]
          simp [J, Sigma.ext_iff, eq_comm]
        · have : (⟨P x *ᵥ (B y b).1, ⟨_, rfl⟩⟩ : W x) = 0 :=
            Subtype.ext ((hfix x ⟨y, b⟩).trans (if_neg hxy))
          rw [this, map_zero, Matrix.diagonal_apply, if_neg]
          · rfl
          · exact fun h => hxy (congrArg Sigma.fst h)
      · have : (⟨P j.1 *ᵥ (if x = j'.1 then (B j'.1 j'.2).1 else 0), ⟨_, rfl⟩⟩ : W j.1) = 0 :=
          Subtype.ext (by simp [hx])
        rw [this, map_zero, Matrix.diagonal_apply]
        split_ifs with h h' <;> first | rfl | (subst h; exact absurd h'.symm hx)
  refine ⟨J, inferInstance, Sigma.fst, U, V, ?_, ?_, fun x => by convert hVU x⟩
  · refine Matrix.ext_of_mulVec_single fun l => ?_
    rw [← Matrix.mulVec_mulVec, Matrix.one_mulVec]
    have key : ∀ x, ∑ a, (V *ᵥ Pi.single l 1) ⟨x, a⟩ • (B x a).1 = P x *ᵥ Pi.single l 1 :=
      fun x => by
        have h := congrArg (W x).subtype ((B x).sum_repr ⟨P x *ᵥ Pi.single l 1, _, rfl⟩)
        rw [map_sum] at h
        refine Eq.trans (Finset.sum_congr rfl fun a _ => ?_) h
        rw [hV, map_smul]
        rfl
    calc U *ᵥ (V *ᵥ Pi.single l 1)
        = ∑ j : J, (V *ᵥ Pi.single l 1) j • (B j.1 j.2).1 := by
          funext m
          rw [Finset.sum_apply]
          exact Finset.sum_congr rfl fun j _ => mul_comm _ _
      _ = ∑ x, P x *ᵥ Pi.single l 1 := by
          rw [Fintype.sum_sigma]
          exact Finset.sum_congr rfl fun x _ => key x
      _ = _ := by rw [← Matrix.sum_mulVec, hsum, Matrix.one_mulVec]
  · have : ∑ x, V * P x * U = V * U := by
      rw [← Matrix.sum_mul, ← Matrix.mul_sum, hsum, Matrix.mul_one]
    rw [← this]
    simp only [hVU]
    ext j j'
    rw [Matrix.sum_apply]
    by_cases h : j = j'
    · subst h
      simp
    · simp [h]

variable [IsAlgClosed k] {X : GradedTwoVect k G} {p : X ⟶ X} [MonObj p]

/-- The algebra of a separable monad in adapted bases: matrix units `M` and coefficients `Φ`. -/
theorem exists_matrix_form (hp : IsSeparableMonad p) :
    ∃ (n : ℕ) (J : Fin n → Type) (_ : ∀ i, Fintype (J i)) (_ : ∀ i, Nonempty (J i))
      (s : ∀ i, J i → X.ι) (Φ : MonadVec p ≃ₐ[k] ∀ i, Matrix (J i) (J i) k),
      ∀ x, Φ (unitVec p x) = fun i => Matrix.diagonal fun j => if s i j = x then 1 else 0 := by
  have := isSemisimpleRing_monadVec hp
  obtain ⟨n, d, hd, ⟨e⟩⟩ :=
    IsSemisimpleRing.exists_algEquiv_pi_matrix_of_isAlgClosed k (MonadVec p)
  have hP : ∀ i x y, e (unitVec p x) i * e (unitVec p y) i =
      if x = y then e (unitVec p x) i else 0 := fun i x y => by
    rw [← Pi.mul_apply, ← map_mul, unitVec_mul_unitVec]
    split_ifs <;> simp
  have hsum : ∀ i, ∑ x, e (unitVec p x) i = 1 := fun i => by
    rw [← Finset.sum_apply, ← map_sum, sum_unitVec, map_one]
    rfl
  choose J hJ s U V hUV hVU hd' using fun i =>
    exists_adapted_basis (fun x => e (unitVec p x) i) (hP i) (hsum i)
  let c : ∀ i, Matrix (Fin (d i)) (Fin (d i)) k ≃ₐ[k] Matrix (J i) (J i) k := fun i =>
    { toFun := fun M => V i * M * U i
      invFun := fun N => U i * N * V i
      left_inv := fun M => by
        simp only [← Matrix.mul_assoc, hUV, Matrix.one_mul]
        rw [Matrix.mul_assoc, hUV, Matrix.mul_one]
      right_inv := fun N => by
        simp only [← Matrix.mul_assoc, hVU, Matrix.one_mul]
        rw [Matrix.mul_assoc, hVU, Matrix.mul_one]
      map_mul' := fun M N => by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (U i), hUV, Matrix.one_mul]
      map_add' := fun M N => by simp only [Matrix.mul_add, Matrix.add_mul]
      commutes' := fun r => by
        simp only [Algebra.algebraMap_eq_smul_one, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.mul_one, hVU] }
  refine ⟨n, J, hJ, fun i => ?_, s, e.trans (AlgEquiv.piCongrRight c), fun x => ?_⟩
  · by_contra hne
    have : IsEmpty (J i) := not_nonempty_iff.1 hne
    have h := congrFun (congrFun (hUV i) ⟨0, Nat.pos_of_ne_zero (hd i).out⟩)
      ⟨0, Nat.pos_of_ne_zero (hd i).out⟩
    simp [Matrix.mul_apply] at h
  · funext i
    exact hd' i x

variable (k G) in
/-- Separable monads split in the 2-category of graded 2-vector spaces over an algebraically closed
field. -/
theorem separableMonadsSplit : SeparableMonadsSplit (GradedTwoVect k G) := by
  intro X p _ hp
  obtain ⟨n, J, _, hne, s, Φ, hΦ⟩ := exists_matrix_form hp
  let M : ∀ i, J i → J i → MonadVec p := fun i j j' =>
    Φ.symm (Pi.single i (Matrix.single j j' 1))
  have hM : ∀ i j j', Φ (M i j j') = Pi.single i (Matrix.single j j' 1) := fun i j j' =>
    Φ.apply_symm_apply _
  have hM_ends : ∀ i j j' (b : p.basis), M i j j' b ≠ 0 →
      p.src b = s i j ∧ p.tgt b = s i j' := by
    intro i j j' b hb
    have h₁ : unitVec p (s i j) * M i j j' = M i j j' := Φ.injective (by
      rw [map_mul, hΦ, hM]
      funext i'
      rw [Pi.mul_apply]
      rcases eq_or_ne i' i with rfl | hi
      · rw [Pi.single_eq_same]
        ext a c
        rw [Matrix.diagonal_mul]
        by_cases ha : j = a
        · subst ha
          simp
        · simp [ha]
      · simp [hi])
    have h₂ : M i j j' * unitVec p (s i j') = M i j j' := Φ.injective (by
      rw [map_mul, hΦ, hM]
      funext i'
      rw [Pi.mul_apply]
      rcases eq_or_ne i' i with rfl | hi
      · rw [Pi.single_eq_same]
        ext a c
        rw [Matrix.mul_diagonal]
        by_cases hc : j' = c
        · subst hc
          simp
        · simp [hc]
      · simp [hi])
    constructor
    · by_contra h
      exact hb ((congrFun h₁ b).symm.trans ((unitVec_mul_apply _ _ b).trans (if_neg h)))
    · by_contra h
      exact hb ((congrFun h₂ b).symm.trans ((mul_unitVec_apply _ _ b).trans (if_neg h)))
  have hΦ_ends : ∀ (b : p.basis) i j j', Φ (vec b) i j j' ≠ 0 →
      p.src b = s i j ∧ p.tgt b = s i j' := by
    intro b i j j' hb
    have h₁ : unitVec p (p.src b) * (vec b : MonadVec p) = vec b := by
      ext d
      rw [unitVec_mul_apply]
      refine ite_eq_left_iff.2 fun h => ?_
      exact (if_neg fun e : b = d => h (e ▸ rfl)).symm
    have h₂ : (vec b : MonadVec p) * unitVec p (p.tgt b) = vec b := by
      ext d
      rw [mul_unitVec_apply]
      refine ite_eq_left_iff.2 fun h => ?_
      exact (if_neg fun e : b = d => h (e ▸ rfl)).symm
    constructor
    · by_contra h
      refine hb ?_
      rw [← h₁, map_mul, hΦ, Pi.mul_apply, Matrix.diagonal_mul, if_neg (Ne.symm h), zero_mul]
    · by_contra h
      refine hb ?_
      rw [← h₂, map_mul, hΦ, Pi.mul_apply, Matrix.mul_diagonal, if_neg (Ne.symm h), mul_zero]
  have hdeg : ∀ i (j j' : J i), X.deg (s i j') = X.deg (s i j) := by
    intro i j j'
    by_contra h
    have h0 : M i j j' = 0 := monadVec_ext fun b => by
      by_contra hb
      obtain ⟨h₁, h₂⟩ := hM_ends i j j' b hb
      exact h (by rw [← h₁, ← h₂]; exact p.deg_tgt b)
    have := congrArg (fun a => Φ a i j j') h0
    simp [hM] at this
  let T : GradedTwoVect k G := ⟨Fin n, fun i => X.deg (s i (hne i).some)⟩
  let l : X ⟶ T := ⟨Σ i, J i, fun u => s u.1 u.2, Sigma.fst, fun u => hdeg _ _ _⟩
  have hl : ∀ q : (l ≫ transpose l).basis, q.fst.1 = q.snd.1 := fun q => q.meet
  let pair : ∀ i, J i → J i → (l ≫ transpose l).basis := fun i j j' =>
    Meet.mk ⟨i, j⟩ ⟨i, j'⟩ rfl
  have hpair : ∀ q : (l ≫ transpose l).basis, ∃ i j j', q = pair i j j' := by
    rintro ⟨⟨⟨i, j⟩, ⟨i', j'⟩⟩, h⟩
    obtain rfl : i = i' := h
    exact ⟨i, j, j', rfl⟩
  let coe : (l ≫ transpose l).basis → MonadVec p := fun q =>
    if h : q.fst.1 = q.snd.1 then M q.fst.1 q.fst.2 (h ▸ q.snd.2) else 0
  have coe_pair : ∀ i j j', coe (pair i j j') = M i j j' := fun i j j' => dif_pos rfl
  let co : p.basis → (l ≫ transpose l).basis → k := fun b q =>
    if h : q.fst.1 = q.snd.1 then Φ (vec b) q.fst.1 q.fst.2 (h ▸ q.snd.2) else 0
  have co_pair : ∀ b i j j', co b (pair i j j') = Φ (vec b) i j j' := fun b i j j' => dif_pos rfl
  let ψh : l ≫ transpose l ⟶ p := ⟨fun q b => coe q b, fun q b h => by
    obtain ⟨i, j, j', rfl⟩ := hpair q
    refine (congrFun (coe_pair i j j') b).trans ?_
    by_contra hb
    exact h ⟨(hM_ends i j j' b hb).1.symm, (hM_ends i j j' b hb).2.symm⟩⟩
  let ψi : p ⟶ l ≫ transpose l := ⟨co, fun b q h => by
    obtain ⟨i, j, j', rfl⟩ := hpair q
    rw [co_pair]
    by_contra hb
    exact h (hΦ_ends b i j j' hb)⟩
  have sum_pair : ∀ F : (l ≫ transpose l).basis → k,
      ∑ q, F q = ∑ i, ∑ j, ∑ j', F (pair i j j') := fun F => by
    let e : (Σ i, J i × J i) ≃ (l ≫ transpose l).basis :=
      { toFun := fun q => pair q.1 q.2.1 q.2.2
        invFun := fun q => ⟨q.fst.1, q.fst.2, hl q ▸ q.snd.2⟩
        left_inv := fun _ => rfl
        right_inv := fun q => by
          obtain ⟨i, j, j', rfl⟩ := hpair q
          rfl }
    rw [← e.sum_comp, Fintype.sum_sigma]
    simp only [Fintype.sum_prod_type]
    rfl
  let ψ : l ≫ transpose l ≅ p :=
    { hom := ψh
      inv := ψi
      hom_inv_id := by
        ext q q'
        obtain ⟨i, j, j', rfl⟩ := hpair q
        obtain ⟨i', a, a', rfl⟩ := hpair q'
        rw [comp_mat, id_mat]
        calc _ = ∑ b, M i j j' b * Φ (vec b) i' a a' := Finset.sum_congr rfl fun b _ =>
              congrArg₂ (· * ·) (congrFun (coe_pair i j j') b) (co_pair b i' a a')
          _ = Φ (M i j j') i' a a' := by
              conv_rhs => rw [eq_sum_vec (M i j j')]
              simp [Finset.sum_apply, Matrix.sum_apply]
          _ = _ := by
              rw [hM]
              rcases eq_or_ne i' i with rfl | hi
              · rw [Pi.single_eq_same, Matrix.single_apply]
                by_cases h : j = a ∧ j' = a'
                · obtain ⟨rfl, rfl⟩ := h
                  simp
                · rw [if_neg h, if_neg]
                  intro e
                  have e₁ := congrArg Meet.fst e
                  have e₂ := congrArg Meet.snd e
                  exact h ⟨eq_of_heq (Sigma.mk.inj_iff.1 e₁).2, eq_of_heq (Sigma.mk.inj_iff.1 e₂).2⟩
              · rw [Pi.single_eq_of_ne hi, if_neg]
                · rfl
                · exact fun e => hi (congrArg (fun q : (l ≫ transpose l).basis => q.fst.1) e).symm
      inv_hom_id := by
        ext b b'
        rw [comp_mat, id_mat, sum_pair]
        calc _ = ∑ i, ∑ j, ∑ j', Φ (vec b) i j j' * M i j j' b' :=
              Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
                Finset.sum_congr rfl fun j' _ =>
                  congrArg₂ (· * ·) (co_pair b i j j') (congrFun (coe_pair i j j') b')
          _ = (∑ i, ∑ j, ∑ j', Φ (vec b) i j j' • M i j j') b' := by
              simp only [sum_apply, smul_apply]
          _ = vec b b' := by
              refine congrFun (Φ.injective ?_) b'
              simp only [map_sum, map_smul, hM]
              funext i
              simp only [Finset.sum_apply, Pi.smul_apply]
              rw [Finset.sum_eq_single i (fun i' _ hi => by simp [Ne.symm hi]) (by simp)]
              simp only [Pi.single_eq_same]
              conv_rhs => rw [Matrix.matrix_eq_sum_single (Φ (vec b) i)]
              exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j' _ => by simp
          _ = _ := rfl }
  refine ⟨T, l, transpose l, ⟨transposeAdj l, ψ, ?_, ?_⟩, IsSplitEpi.mk' ⟨?_, ?_⟩⟩
  · ext x b
    rw [comp_mat, sum_pair]
    calc _ = ∑ i, ∑ j, ∑ j', (if j = j' ∧ s i j = x then 1 else 0) * M i j j' b := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
            Finset.sum_congr rfl fun j' _ => congrArg₂ (· * ·) ?_ (congrFun (coe_pair i j j') b)
          simp only [transposeAdj, transposeUnit, Hom₂.mat]
          by_cases h : j = j' ∧ s i j = x
          · rw [if_pos h, if_pos]
            obtain ⟨rfl, rfl⟩ := h
            exact ⟨rfl, rfl⟩
          · rw [if_neg h, if_neg]
            intro e
            exact h ⟨eq_of_heq (Sigma.mk.inj_iff.1 e.1).2, e.2⟩
      _ = (∑ i, ∑ j, if s i j = x then M i j j else 0) b := by
          simp only [sum_apply]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_eq_single j (fun j' _ h => by simp [Ne.symm h]) (by simp)]
          by_cases h : s i j = x
          · rw [if_pos (⟨rfl, h⟩ : j = j ∧ s i j = x), one_mul]
            exact (congrFun (if_pos h : (if s i j = x then M i j j else 0) = _) b).symm
          · rw [if_neg (fun e : j = j ∧ s i j = x => h e.2), zero_mul]
            exact (congrFun (if_neg h : (if s i j = x then M i j j else 0) = _) b).symm
      _ = unitVec p x b := by
          refine congrFun (Φ.injective ?_) b
          simp only [map_sum, apply_ite Φ, map_zero, hM, hΦ]
          funext i
          simp only [Finset.sum_apply]
          rw [Finset.sum_eq_single i (fun i' _ hi => Finset.sum_eq_zero fun j _ => by
            split_ifs <;> simp [Ne.symm hi]) (by simp)]
          ext a a'
          simp only [Matrix.sum_apply]
          rw [Finset.sum_eq_single a]
          · by_cases h : s i a = x <;> by_cases h' : a = a' <;> simp_all
          · intro j _ hj
            split_ifs <;> simp [hj]
          · simp
  · ext q b
    obtain ⟨q₁, q₂, hq⟩ : ∃ q₁ q₂, ∃ h, q = Meet.mk (f := l ≫ transpose l)
        (g := l ≫ transpose l) q₁ q₂ h := ⟨q.fst, q.snd, q.meet, rfl⟩
    obtain ⟨hq, rfl⟩ := hq
    obtain ⟨i, j, j', rfl⟩ := hpair q₁
    obtain ⟨i', a, a', rfl⟩ := hpair q₂
    have hs : s i j' = s i' a := hq
    simp only [associator_eq, leftUnitor_eq, monoIso_hom, monoIso_inv, Units.val_one, inv_one,
      whiskerLeft_monoHom, monoHom_comp_mat, one_mul]
    refine Eq.trans ?_ (Eq.symm ?_ : (M i j j' * M i' a a') b = _)
    swap
    · rw [← Category.assoc, comp_mat, mul_apply]
      refine Eq.trans ?_ ((Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun c' _ => ?_ :
        (∑ c, ∑ c', if p.tgt c = p.src c' then M i j j' c * M i' a a' c' * mulCoeff p c c' b
          else 0) = _))
      · rw [← sum_meet (f := p) (g := p) fun c c' =>
          M i j j' c * M i' a a' c' * mulCoeff p c c' b]
        refine Finset.sum_congr rfl fun r _ => congrArg₂ (· * ·) ?_ (mulCoeff_of_meet p r b).symm
        refine (sum_whisker _ r ψh ψh).2.trans ?_
        exact congrArg₂ (· * ·) (congrFun (coe_pair i j j') _) (congrFun (coe_pair i' a a') _)
      · by_cases hm : p.tgt c = p.src c'
        · simp [hm]
        · simp [hm, mulCoeff]
    rw [comp_mat]
    simp only [monoHom_comp_mat, one_mul, whiskerLeft_mat, whiskerRight_mat, whiskerLeftEquiv,
      assocEquiv, idCompEquiv, pair, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, Meet.mk_fst,
      Meet.mk_snd]
    by_cases hu : (⟨i, j'⟩ : Σ i, J i) = ⟨i', a⟩
    · obtain ⟨rfl, hja⟩ := Sigma.mk.inj_iff.1 hu
      obtain rfl := eq_of_heq hja
      let c₀ : (l ≫ 𝟙 T ≫ transpose l).basis := Meet.mk (f := l) (g := 𝟙 T ≫ transpose l) ⟨i, j⟩
        (Meet.mk (f := 𝟙 T) (g := transpose l) i ⟨i, a'⟩ rfl) rfl
      refine (Finset.sum_eq_single c₀ (fun c _ hc => ?_)
        (fun h => absurd (Finset.mem_univ _) h)).trans ?_
      · refine mul_eq_zero_of_left ?_ _
        simp only [ite_eq_right_iff]
        exact fun e₁ e₄ => if_neg fun e => hc (Meet.ext e₁.symm (Meet.ext e.2.symm e₄.symm))
      · refine Eq.trans ?_ (congrFun (show M i j a' = M i j j' * M i j' a' from
          Φ.injective (by
            rw [map_mul, hM, hM, hM, ← Pi.single_mul, Matrix.single_mul_single_same, one_mul])) b)
        refine (congrArg₂ (· * ·) ?_ (congrFun (coe_pair i j a') b)).trans (one_mul _)
        exact (if_pos rfl).trans ((if_pos rfl).trans (if_pos ⟨rfl, rfl⟩))
    · refine (Finset.sum_eq_zero fun c _ => ?_).trans ?_
      · refine mul_eq_zero_of_left ?_ _
        simp only [ite_eq_right_iff]
        exact fun _ _ => if_neg fun e => hu e.1
      refine (congrFun (show M i j j' * M i' a a' = 0 from Φ.injective ?_) b).symm
      rw [map_mul, hM, hM, map_zero]
      rcases eq_or_ne i i' with rfl | hi
      · rw [← Pi.single_mul, Matrix.single_mul_single_of_ne, Pi.single_zero]
        exact fun h => hu (by rw [h])
      · funext m
        rcases eq_or_ne m i with rfl | hm
        · simp [Pi.mul_apply, Pi.single_eq_of_ne hi]
        · simp [Pi.mul_apply, Pi.single_eq_of_ne hm]
  · exact ⟨fun i q => if q.fst = (⟨i, (hne i).some⟩ : Σ i, J i) ∧
        q.snd = (⟨i, (hne i).some⟩ : Σ i, J i) then 1 else 0, fun i q h => if_neg fun e => h
      ⟨(congrArg Sigma.fst e.1).symm, (congrArg Sigma.fst e.2).symm⟩⟩
  · ext i i'
    rw [comp_mat, id_mat]
    refine (Finset.sum_eq_single (Meet.mk (f := transpose l) (g := l) ⟨i, (hne i).some⟩
      ⟨i, (hne i).some⟩ rfl) (fun q _ hq => ?_) (by simp)).trans ?_
    · exact mul_eq_zero_of_left (if_neg fun e => hq (Meet.ext e.1 e.2)) _
    · simp only [transposeAdj, transposeCounit, Hom₂.mat]
      refine (congrArg₂ (· * ·) (if_pos ⟨trivial, trivial⟩) rfl).trans ((one_mul _).trans ?_)
      by_cases h : i = i'
      · rw [if_pos h]
        exact if_pos ⟨trivial, h⟩
      · rw [if_neg h]
        exact if_neg fun e => h e.2

end HigherFusion.GradedTwoVect

end
