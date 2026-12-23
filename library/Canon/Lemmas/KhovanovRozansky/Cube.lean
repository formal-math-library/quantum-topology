import Canon.KhovanovRozansky.Complex
import Canon.Lemmas.MatrixFactorization.Splitting
import Canon.Lemmas.MatrixFactorization.Root

/-!
# The cube of resolutions of a tensor product of two-term complexes

The tensor product of `c` complexes of graded factorizations, each split into two summands with
one possibly nonzero matrix entry, and of factorizations placed in degree zero is split over the
vertices of the cube `Fin c → Bool` (`KhovanovRozansky.complex.exists_splitting_cube`): the
summand at a vertex is the right-nested tensor product `nestedTensor` of the chosen summands and
of the factorizations, the matrix of the differential vanishes away from the edges of the cube,
and the entry on an edge is, up to sign, the entry of the factor of that direction tensored with
identities (`IsNestedEdge`).
-/

open CategoryTheory MatrixFactorization

namespace KhovanovRozansky

namespace complex

variable {ι : Type} {n : ℕ}

/-- The tensor product of a list of graded factorizations, bracketed to the right; the empty
product is the polynomial ring. -/
noncomputable def nestedTensor :
    List (Σ w : MvPolynomial ι ℚ, GradedFactorization ι n w) →
      Σ w : MvPolynomial ι ℚ, GradedFactorization ι n w
  | [] => ⟨0, GradedFactorization.zeroDifferential ι n Unit (fun _ => 0) fun _ => 0⟩
  | [p] => p
  | p :: q :: l => ⟨p.1 + (nestedTensor (q :: l)).1, p.2.tensor (nestedTensor (q :: l)).2⟩

/-- The tensor product of a nonempty list with one more factor in front. -/
theorem nestedTensor_cons_of_ne_nil
    (p : Σ w : MvPolynomial ι ℚ, GradedFactorization ι n w)
    (l : List (Σ w : MvPolynomial ι ℚ, GradedFactorization ι n w)) (hl : l ≠ []) :
    nestedTensor (p :: l) = ⟨p.1 + (nestedTensor l).1, p.2.tensor (nestedTensor l).2⟩ := by
  cases l with
  | nil => exact absurd rfl hl
  | cons q l => rfl

/-- `IsNestedEdge E l l' P P' F`: the lists `l` and `l'` of graded factorizations differ in one
place, where `l` has the source and `l'` the target of the linear map `E`; `P` and `P'` are their
right-nested tensor products, and `F` is, up to sign, the tensor product of `E` at that place
with the identities of all other factors. -/
inductive IsNestedEdge {w₀ w₀' : MvPolynomial ι ℚ} {A : GradedFactorization ι n w₀}
    {B : GradedFactorization ι n w₀'} (E : A.carrier →ₗ[MvPolynomial ι ℚ] B.carrier) :
    List (Σ w : MvPolynomial ι ℚ, GradedFactorization ι n w) →
      List (Σ w : MvPolynomial ι ℚ, GradedFactorization ι n w) →
      ∀ (P P' : Σ w : MvPolynomial ι ℚ, GradedFactorization ι n w),
        (P.2.carrier →ₗ[MvPolynomial ι ℚ] P'.2.carrier) → Prop
  /-- the map itself, for lists with one factor -/
  | single : IsNestedEdge E [⟨w₀, A⟩] [⟨w₀', B⟩] ⟨w₀, A⟩ ⟨w₀', B⟩ E
  /-- the map at the first place, tensored with the identity of the product of the others -/
  | head (r : List (Σ w : MvPolynomial ι ℚ, GradedFactorization ι n w)) (hr : r ≠ []) :
      IsNestedEdge E (⟨w₀, A⟩ :: r) (⟨w₀', B⟩ :: r)
        ⟨w₀ + (nestedTensor r).1, A.tensor (nestedTensor r).2⟩
        ⟨w₀' + (nestedTensor r).1, B.tensor (nestedTensor r).2⟩
        (TensorProduct.map E LinearMap.id)
  /-- one more factor in front: the identity of that factor tensored with the map -/
  | cons (M : Σ w : MvPolynomial ι ℚ, GradedFactorization ι n w)
      {l l' : List (Σ w : MvPolynomial ι ℚ, GradedFactorization ι n w)}
      {P P' : Σ w : MvPolynomial ι ℚ, GradedFactorization ι n w}
      {F : P.2.carrier →ₗ[MvPolynomial ι ℚ] P'.2.carrier} :
      IsNestedEdge E l l' P P' F →
        IsNestedEdge E (M :: l) (M :: l') ⟨M.1 + P.1, M.2.tensor P.2⟩
          ⟨M.1 + P'.1, M.2.tensor P'.2⟩ (TensorProduct.map LinearMap.id F)
  /-- the opposite sign -/
  | neg {l l' : List (Σ w : MvPolynomial ι ℚ, GradedFactorization ι n w)}
      {P P' : Σ w : MvPolynomial ι ℚ, GradedFactorization ι n w}
      {F : P.2.carrier →ₗ[MvPolynomial ι ℚ] P'.2.carrier} :
      IsNestedEdge E l l' P P' F → IsNestedEdge E l l' P P' (-F)

namespace IsNestedEdge

variable {w₀ w₀' : MvPolynomial ι ℚ} {A : GradedFactorization ι n w₀}
  {B : GradedFactorization ι n w₀'} {E : A.carrier →ₗ[MvPolynomial ι ℚ] B.carrier}
  {l l' : List (Σ w : MvPolynomial ι ℚ, GradedFactorization ι n w)}
  {P P' : Σ w : MvPolynomial ι ℚ, GradedFactorization ι n w}
  {F : P.2.carrier →ₗ[MvPolynomial ι ℚ] P'.2.carrier}

/-- Being an edge only depends on the map. -/
theorem of_eq (h : IsNestedEdge E l l' P P' F) {F' : P.2.carrier →ₗ[MvPolynomial ι ℚ] P'.2.carrier}
    (e : F' = F) : IsNestedEdge E l l' P P' F' :=
  e ▸ h

/-- The edge at the first place, with the product of the other factors given up to equality. -/
theorem head_of_eq (E : A.carrier →ₗ[MvPolynomial ι ℚ] B.carrier)
    (r : List (Σ w : MvPolynomial ι ℚ, GradedFactorization ι n w)) (hr : r ≠ [])
    (Q : Σ w : MvPolynomial ι ℚ, GradedFactorization ι n w) (hQ : Q = nestedTensor r) :
    IsNestedEdge E (⟨w₀, A⟩ :: r) (⟨w₀', B⟩ :: r) ⟨w₀ + Q.1, A.tensor Q.2⟩
      ⟨w₀' + Q.1, B.tensor Q.2⟩ (TensorProduct.map E LinearMap.id) := by
  subst hQ
  exact head r hr

/-- An edge stays an edge when its map is multiplied by a sign. -/
theorem negOnePow_zsmul (h : IsNestedEdge E l l' P P' F) (a : ℤ) :
    IsNestedEdge E l l' P P' ((a.negOnePow : ℤ) • F) := by
  rcases Int.even_or_odd a with ha | ha
  · rw [Int.negOnePow_even a ha, Units.val_one, one_smul]
    exact h
  · rw [Int.negOnePow_odd a ha, Units.val_neg, Units.val_one, neg_smul, one_smul]
    exact h.neg

/-- The map of an edge has every root of the map it is built from. -/
theorem hasRoot (h : IsNestedEdge E l l' P P' F) {ρ : MvPolynomial ι ℚ}
    (hρ : GradedFactorization.HasRoot A B E ρ) : GradedFactorization.HasRoot P.2 P'.2 F ρ := by
  induction h with
  | single => exact hρ
  | head r hr => exact hρ.tensor_left _
  | cons M _ ih => exact ih.tensor_right _
  | neg _ ih => exact ih.neg

end IsNestedEdge

/-- The tensor product of complexes concentrated in degree zero is split with one summand, the
tensor product of the factorizations, in degree zero. -/
theorem exists_splitting_singles :
    ∀ T₀ : List (Σ w : MvPolynomial ι ℚ, GradedFactorization ι n w),
      ∃ S : Splitting (Piece.tensorList (T₀.map fun q => Piece.ofFactorization q.2)).2
          (Fin 0 → Bool),
        (∀ t, S.deg t = 0) ∧ ∀ t, (⟨_, S.obj t⟩ :
          Σ w : MvPolynomial ι ℚ, GradedFactorization ι n w) = nestedTensor T₀
  | [] => ⟨(Splitting.single _ 0).reindex zeroEquiv, fun _ => rfl, fun _ => rfl⟩
  | [q] => ⟨(Splitting.single q.2 0).reindex zeroEquiv, fun _ => rfl, fun _ => rfl⟩
  | q :: q' :: T => by
    obtain ⟨S', hdeg, hobj⟩ := exists_splitting_singles (q' :: T)
    refine ⟨((Splitting.single q.2 0).tensor S').reindex unitConsEquiv, fun t => ?_,
      fun t => ?_⟩
    · show (0 : ℤ) + S'.deg t = 0
      rw [hdeg, add_zero]
    · exact congrArg (fun F : Σ w : MvPolynomial ι ℚ, GradedFactorization ι n w =>
        (⟨q.1 + F.1, q.2.tensor F.2⟩ : Σ w : MvPolynomial ι ℚ, GradedFactorization ι n w))
        (hobj t)

/-- The factorizations whose tensor product sits at the vertex `t` of the cube of the complexes
`f i`, each split into two summands, and of the factorizations `T₀`: the summand `t i` of every
`f i`, followed by `T₀`. -/
def vertexList (T₀ : List (Σ w : MvPolynomial ι ℚ, GradedFactorization ι n w)) {c : ℕ}
    (f : Fin c → Σ P : Piece ι n, Splitting P.2 Bool) (t : Fin c → Bool) :
    List (Σ w : MvPolynomial ι ℚ, GradedFactorization ι n w) :=
  List.ofFn (fun i => (⟨(f i).1.1, (f i).2.obj (t i)⟩ :
    Σ w : MvPolynomial ι ℚ, GradedFactorization ι n w)) ++ T₀

/-- The list of factors at a vertex with no coordinates. -/
theorem vertexList_zero (T₀ : List (Σ w : MvPolynomial ι ℚ, GradedFactorization ι n w))
    (f : Fin 0 → Σ P : Piece ι n, Splitting P.2 Bool) (t : Fin 0 → Bool) :
    vertexList T₀ f t = T₀ := by
  rw [vertexList, List.ofFn_zero, List.nil_append]

/-- The list of factors at a vertex with one more coordinate in front. -/
theorem vertexList_cons (T₀ : List (Σ w : MvPolynomial ι ℚ, GradedFactorization ι n w)) {c : ℕ}
    (f : Fin (c + 1) → Σ P : Piece ι n, Splitting P.2 Bool) (b : Bool) (t : Fin c → Bool) :
    vertexList T₀ f (Fin.cons b t)
      = ⟨(f 0).1.1, (f 0).2.obj b⟩ :: vertexList T₀ (fun i => f i.succ) t := by
  rw [vertexList, List.ofFn_succ]
  rfl

/-- The length of the list of factors at a vertex. -/
theorem length_vertexList (T₀ : List (Σ w : MvPolynomial ι ℚ, GradedFactorization ι n w))
    {c : ℕ} (f : Fin c → Σ P : Piece ι n, Splitting P.2 Bool) (t : Fin c → Bool) :
    (vertexList T₀ f t).length = c + T₀.length := by
  rw [vertexList, List.length_append, List.length_ofFn]

/-- The cube of resolutions: the tensor product of `c` complexes, each split into two summands
with only the matrix entry from the first to the second possibly nonzero, and of complexes
concentrated in degree zero is split into the `2 ^ c` tensor products of summands; the degree of
a vertex is the sum of the degrees of its summands, the matrix of the differential vanishes away
from the edges, and on the edge in direction `i` it is, up to sign, the matrix entry of the
`i`-th complex tensored with identities. -/
theorem exists_splitting_cube
    (T₀ : List (Σ w : MvPolynomial ι ℚ, GradedFactorization ι n w)) :
    ∀ (c : ℕ) (f : Fin c → Σ P : Piece ι n, Splitting P.2 Bool),
      (∀ i, ∀ b b' : Bool, ¬(b = false ∧ b' = true) → (f i).2.mat b b' = 0) →
      ∀ L : List (Piece ι n),
        L = List.ofFn (fun i => (f i).1) ++ T₀.map (fun q => Piece.ofFactorization q.2) →
        ∃ S : Splitting (Piece.tensorList L).2 (Fin c → Bool),
          (∀ t, S.deg t = ∑ i, (f i).2.deg (t i)) ∧
          (∀ t, (⟨_, S.obj t⟩ : Σ w : MvPolynomial ι ℚ, GradedFactorization ι n w)
            = nestedTensor (vertexList T₀ f t)) ∧
          (∀ t t', (∀ i, t i = false → t' ≠ Function.update t i true) → S.mat t t' = 0) ∧
          ∀ t i, t i = false →
            IsNestedEdge ((f i).2.mat false true).1 (vertexList T₀ f t)
              (vertexList T₀ f (Function.update t i true)) ⟨_, S.obj t⟩
              ⟨_, S.obj (Function.update t i true)⟩ (S.mat t (Function.update t i true)).1 := by
  intro c
  induction c with
  | zero =>
    intro f _ L hL
    rw [List.ofFn_zero, List.nil_append] at hL
    subst hL
    obtain ⟨S₀, hdeg, hobj⟩ := exists_splitting_singles T₀
    refine ⟨S₀, fun t => ?_, fun t => ?_, fun t t' _ => ?_, fun t i => i.elim0⟩
    · rw [hdeg]
      rfl
    · rw [vertexList_zero]
      exact hobj t
    · exact S₀.mat_eq_zero (by rw [hdeg, hdeg]; norm_num)
  | succ c ih =>
    intro f hf L hL
    have hp : ∀ b b' : Bool, ¬(b = false ∧ b' = true) → (f 0).2.mat b b' = 0 := hf 0
    obtain ⟨L', hL'⟩ : ∃ L', L' = List.ofFn (fun i : Fin c => (f i.succ).1) ++
        T₀.map (fun q => Piece.ofFactorization q.2) := ⟨_, rfl⟩
    have hL2 : L = (f 0).1 :: L' := by rw [hL, hL', List.ofFn_succ]; rfl
    subst hL2
    have IH := ih (fun i => f i.succ) (fun i => hf i.succ) L' hL'
    have hlen := congrArg List.length hL'
    simp only [List.length_append, List.length_map, List.length_ofFn] at hlen
    rcases L' with _ | ⟨q, L''⟩
    · simp only [List.length_nil] at hlen
      have hc : c = 0 := by omega
      have hT0 : T₀ = [] := List.length_eq_zero_iff.mp (by omega)
      subst hc hT0
      have hv : ∀ t : Fin 1 → Bool, vertexList [] f t = [⟨(f 0).1.1, (f 0).2.obj (t 0)⟩] :=
        fun t => by simp [vertexList]
      refine ⟨(f 0).2.reindex oneEquiv, fun t => ?_, fun t => ?_, fun t t' H => ?_,
        fun t i hti => ?_⟩
      · show (f 0).2.deg (t 0) = _
        simp
      · rw [hv]
        rfl
      · show (f 0).2.mat (t 0) (t' 0) = 0
        refine hp _ _ fun h => H 0 h.1 ?_
        funext i
        rw [Subsingleton.elim (α := Fin 1) i 0, Function.update_self, h.2]
      · have hi : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
        subst hi
        obtain rfl : t = fun _ => false := funext fun j => by
          rw [Subsingleton.elim (α := Fin 1) j 0]
          exact hti
        have hu : Function.update (fun _ : Fin 1 => false) 0 true = fun _ => true :=
          funext fun j => by rw [Subsingleton.elim (α := Fin 1) j 0, Function.update_self]
        rw [hu, hv, hv]
        exact IsNestedEdge.single
    · obtain ⟨S', hdeg, hobj, hzero, hedge⟩ := IH
      simp only [List.length_cons] at hlen
      have hcons : ∀ t : Fin (c + 1) → Bool, ∃ b t₁, t = Fin.cons b t₁ :=
        fun t => ⟨t 0, Fin.tail t, (Fin.cons_self_tail t).symm⟩
      have hne : ∀ t₁ : Fin c → Bool, vertexList T₀ (fun i => f i.succ) t₁ ≠ [] := by
        intro t₁ h0
        have h1 := congrArg List.length h0
        rw [length_vertexList, List.length_nil] at h1
        omega
      refine ⟨(f 0).2.cons S', fun t => ?_, fun t => ?_, fun t t' H => ?_,
        fun t i hti => ?_⟩
      · obtain ⟨b, t₁, rfl⟩ := hcons t
        show (f 0).2.deg b + S'.deg t₁ = _
        rw [hdeg]
        exact (Fin.sum_univ_succ (fun i : Fin (c + 1) =>
          (f i).2.deg (Fin.cons (α := fun _ => Bool) b t₁ i))).symm
      · obtain ⟨b, t₁, rfl⟩ := hcons t
        rw [vertexList_cons, nestedTensor_cons_of_ne_nil _ _ (hne t₁), ← hobj t₁]
        rfl
      · obtain ⟨b, t₁, rfl⟩ := hcons t
        obtain ⟨b', t₁', rfl⟩ := hcons t'
        refine (Splitting.cons_mat (f 0).2 S' b b' t₁ t₁').trans ?_
        have h1 : GradedFactorization.tensorMap ((f 0).2.mat b b') (S'.delta t₁ t₁') = 0 := by
          by_cases hb : b = false ∧ b' = true
          · obtain ⟨rfl, rfl⟩ := hb
            have hne' : t₁ ≠ t₁' := by
              rintro rfl
              exact H 0 rfl (by rw [Fin.update_cons_zero])
            rw [S'.delta_of_ne hne', GradedFactorization.tensorMap_zero_right]
          · rw [hp b b' hb, GradedFactorization.tensorMap_zero_left]
        have h2 : GradedFactorization.tensorMap ((f 0).2.delta b b') (S'.mat t₁ t₁') = 0 := by
          by_cases hb : b = b'
          · subst hb
            rw [hzero t₁ t₁' ?_, GradedFactorization.tensorMap_zero_right]
            intro j hj e
            exact H j.succ hj (by rw [e, ← Fin.cons_update])
          · rw [(f 0).2.delta_of_ne hb, GradedFactorization.tensorMap_zero_left]
        rw [h1, h2, smul_zero, add_zero]
        rfl
      · obtain ⟨b, t₁, rfl⟩ := hcons t
        induction i using Fin.cases with
        | zero =>
          have hb : b = false := hti
          subst hb
          rw [Fin.update_cons_zero, vertexList_cons, vertexList_cons]
          have e : (((f 0).2.cons S').mat (Fin.cons false t₁) (Fin.cons true t₁)).1
              = TensorProduct.map ((f 0).2.mat false true).1 LinearMap.id := by
            rw [Splitting.cons_mat_of_ne (f 0).2 S' Bool.false_ne_true t₁]
            rfl
          exact (IsNestedEdge.head_of_eq _ _ (hne t₁) ⟨_, S'.obj t₁⟩ (hobj t₁)).of_eq e
        | succ j =>
          have hm : (f 0).2.mat b b = 0 :=
            hp b b fun h => Bool.false_ne_true (h.1.symm.trans h.2)
          rw [← Fin.cons_update, vertexList_cons, vertexList_cons]
          have e : (((f 0).2.cons S').mat (Fin.cons b t₁)
                (Fin.cons b (Function.update t₁ j true))).1
              = (((f 0).2.deg b).negOnePow : ℤ) • TensorProduct.map LinearMap.id
                  (S'.mat t₁ (Function.update t₁ j true)).1 := by
            rw [Splitting.cons_mat_of_eq (f 0).2 S' hm]
            rfl
          exact (((hedge t₁ j hti).cons ⟨(f 0).1.1, (f 0).2.obj b⟩).negOnePow_zsmul _).of_eq e

end complex

end KhovanovRozansky
