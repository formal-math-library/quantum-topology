import Canon.Lemmas.FurtherNotions.FredholmK.OneBundle.Absorption
import Canon.Lemmas.FurtherNotions.FredholmK.OneBundle.Family
import Canon.Lemmas.FurtherNotions.FredholmK.OneBundle.Select

/-!
# Infinitely many copies of a bundle

On infinitely many copies of a bundle with fibres of finite dimension, Fredholm families absorb an
involution that they contain.

## Main definitions

* `FurtherNotions.TwistedHilbertBundle.copiesOn`: copies of a bundle on a set of sites.
* `FurtherNotions.TwistedHilbertBundle.copies`: infinitely many copies of a bundle.
* `FurtherNotions.TwistedHilbertBundle.OddFredholm.copies`: a family of involutions on every copy.
* `FurtherNotions.TwistedHilbertBundle.absorption`: the Fredholm families on infinitely many copies as
  an example of `FurtherNotions.Absorption`.
-/

noncomputable section

open KTheory TopologicalSpace
open scoped InnerProductSpace

namespace FurtherNotions

instance {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [SeparableSpace V] :
    SeparableSpace (Copies ℕ V) := by
  have h : IsSeparable (⋃ n : ℕ, Set.range (Copies.single (H := V) n)) :=
    isSeparable_iUnion.2 fun n => isSeparable_range (Copies.single n).continuous
  refine isSeparable_univ_iff.1 ((h.span (R := ℂ)).closure.mono fun f _ =>
    mem_closure_of_tendsto (lp.hasSum_single (E := fun _ : ℕ => V) (p := 2) (by norm_num) f)
      (.of_forall fun s => ?_))
  exact sum_mem fun n _ => Submodule.subset_span (Set.mem_iUnion.2 ⟨n, f n, rfl⟩)

namespace TwistedHilbertBundle

variable {τ : EquivariantTwist} (W : TwistedHilbertBundle τ)

/-- Copies of a bundle on a set of sites. -/
def copiesOn (ι : Type) : TwistedHilbertBundle τ where
  fiber := Copies ι W.fiber
  op e := ⟨fun x => Copies.map (W.op e x), Copies.continuous_map.comp (W.op e).continuous⟩
  op_mul e e' x f := Copies.ext fun i => W.op_mul e e' x (f i)
  op_inl z x f := Copies.ext fun i => W.op_inl z x (f i)
  op_lift n x f := Copies.ext fun i => W.op_lift n x (f i)
  inner_op e x f g := by
    have hc (s : ℤˣ) : Continuous (signConj s) := by
      rcases Int.units_eq_one_or s with rfl | rfl
      · simpa [signConj] using continuous_id
      · simpa [signConj] using Complex.continuous_conj
    exact (Copies.hasSum_inner _ _).unique
      (((Copies.hasSum_inner f g).map (signConj _) (hc _)).congr_fun fun i => W.inner_op e x _ _)
  grading := ⟨fun x => Copies.mapC (W.grading x), Copies.continuous_mapC.comp W.grading.continuous⟩
  isSelfAdjoint_grading x := Copies.isSelfAdjoint_mapC (W.isSelfAdjoint_grading x)
  grading_grading x f := Copies.ext fun i => W.grading_grading x (f i)
  op_grading e x f := Copies.ext fun i => W.op_grading e x (f i)

/-- Infinitely many copies of a bundle. -/
abbrev copies : TwistedHilbertBundle τ := W.copiesOn ℕ

instance [SeparableSpace W.fiber] : SeparableSpace W.copies.fiber :=
  inferInstanceAs (SeparableSpace (Copies ℕ W.fiber))

/-- Infinitely many copies are one copy and infinitely many. -/
def copiesSplitting : W.copies.Splitting W W.copies where
  fst := .const _ (Copies.eval 0)
  snd := .const _ (Copies.pull Nat.succ Nat.succ_injective)
  norm_sq _ v := Copies.norm_sq_add_norm_pull_sq Nat.succ_injective Nat.succ_ne_zero
    (fun _ h => Nat.exists_eq_succ_of_ne_zero h |>.imp fun _ => Eq.symm) v
  surjective _ v w := Copies.exists_eq_of_pull Nat.succ_injective Nat.succ_ne_zero v w
  fst_op _ _ _ := rfl
  snd_op _ _ _ := rfl
  fst_grading _ _ := rfl
  snd_grading _ _ := rfl

variable {W}

lemma mapC_mul_self {J : W.OddFredholm} {x : τ.space} (hJ : J.toFun x * J.toFun x = 1) :
    Copies.mapC (J.toFun x) * Copies.mapC (J.toFun x) = (1 : Copies ℕ W.fiber →L[ℂ] _) :=
  ContinuousLinearMap.ext fun f => Copies.ext fun i => DFunLike.congr_fun hJ (f i)

/-- A family of involutions on every copy. -/
def OddFredholm.copies (J : W.OddFredholm) (hJ : ∀ x, J.toFun x * J.toFun x = 1) :
    W.copies.OddFredholm where
  toFun := ⟨fun x => Copies.mapC (J.toFun x), Copies.continuous_mapC.comp J.toFun.continuous⟩
  isSelfAdjoint x := Copies.isSelfAdjoint_mapC (J.isSelfAdjoint x)
  odd x := fun f : Copies ℕ W.fiber => Copies.ext fun i => J.odd x (f i)
  isCompactOperator x := by
    have h : IsCompactOperator (Copies.mapC (J.toFun x) * Copies.mapC (J.toFun x) - 1 :
        Copies ℕ W.fiber →L[ℂ] Copies ℕ W.fiber) := by
      rw [mapC_mul_self (hJ x), sub_self]
      exact isCompactOperator_zero
    exact h
  op_toFun e x := fun f : Copies ℕ W.fiber => Copies.ext fun i => J.op_toFun e x (f i)

/-- A constant family of operators. -/
abbrev constant (A : Copies ℕ W.fiber →L[ℂ] Copies ℕ W.fiber) :
    C(τ.space, W.copies.fiber →L[ℂ] W.copies.fiber) := .const τ.space A

/-- A family of operators repeated in every row. -/
def rowwise (u : C(τ.space, W.copies.fiber →L[ℂ] W.copies.fiber)) :
    C(τ.space, W.copies.fiber →L[ℂ] W.copies.fiber) :=
  ⟨fun x => Copies.rowwise (u x), Copies.continuous_rowwise.comp u.continuous⟩

section Sites

variable {j : ℕ → ℕ} (hj : Function.Injective j)

lemma isEven_push : W.copies.IsEven W.copies (constant (Copies.push hj)) := by
  have h : W.copies.IsEven W.copies (constant (Copies.pull j hj)) :=
    ⟨fun _ _ _ => rfl, fun _ _ => rfl⟩
  exact h.adj

lemma star_push : star (constant (W := W) (Copies.push hj)) = constant (Copies.pull j hj) :=
  ContinuousMap.ext fun _ => star_star (Copies.pull j hj)

lemma star_push_mul :
    star (constant (W := W) (Copies.push hj)) * constant (Copies.push hj) = 1 := by
  rw [star_push]
  exact ContinuousMap.ext fun _ => ContinuousLinearMap.ext fun f => Copies.pull_push _ f

lemma push_mul_copies (J : W.OddFredholm) (hJ : ∀ x, J.toFun x * J.toFun x = 1) :
    constant (Copies.push hj) * (J.copies hJ).toFun =
      (J.copies hJ).toFun * constant (Copies.push hj) :=
  ContinuousMap.ext fun x => ContinuousLinearMap.ext fun f => Copies.push_mapC hj (J.toFun x) f

end Sites

lemma isDoubling_copies :
    IsDoubling (constant (W := W) Copies.toFirst) (constant Copies.toNext) where
  star_mul_left := star_push_mul _
  star_mul_right := star_push_mul _
  add_eq := by
    rw [star_push, star_push]
    exact ContinuousMap.ext fun _ => ContinuousLinearMap.ext fun f => Copies.toFirst_add_toNext f

variable {u : C(τ.space, W.copies.fiber →L[ℂ] W.copies.fiber)}

lemma isEven_rowwise (hu : W.copies.IsEven W.copies u) : W.copies.IsEven W.copies (rowwise u) where
  map_op e x := fun f : Copies ℕ W.fiber => Copies.ext_row fun m =>
    (Copies.row_rowwise _ _ m).trans ((hu.map_op e x (Copies.row m f)).trans
      (congrArg (Copies.map (W.op e x)) (Copies.row_rowwise (u x) f m).symm))
  map_grading x := fun f : Copies ℕ W.fiber => Copies.ext_row fun m =>
    (Copies.row_rowwise _ _ m).trans ((hu.map_grading x (Copies.row m f)).trans
      (congrArg (Copies.mapC (W.grading x)) (Copies.row_rowwise (u x) f m).symm))

lemma rowwise_mem_unitary (hu : u ∈ unitary C(τ.space, W.copies.fiber →L[ℂ] W.copies.fiber)) :
    rowwise u ∈ unitary C(τ.space, W.copies.fiber →L[ℂ] W.copies.fiber) := by
  rw [Unitary.mem_iff] at hu ⊢
  exact ⟨ContinuousMap.ext fun x => Copies.star_rowwise_mul (DFunLike.congr_fun hu.1 x),
    ContinuousMap.ext fun x => Copies.rowwise_mul_star (DFunLike.congr_fun hu.2 x)⟩

lemma diag_rowwise (u : C(τ.space, W.copies.fiber →L[ℂ] W.copies.fiber)) :
    diag (constant Copies.toFirst) (constant Copies.toNext) u (rowwise u) = rowwise u := by
  rw [diag, star_push, star_push]
  exact ContinuousMap.ext fun x => ContinuousLinearMap.ext fun f => Copies.rowwise_eq (u x) f

lemma exists_select [CompactSpace τ.space] [FiniteDimensional ℂ W.fiber]
    (a b : C(τ.space, W.copies.fiber →L[ℂ] W.copies.fiber)) : ∃ (p q : ℕ → ℕ)
      (hp : Function.Injective p) (hq : Function.Injective q),
      Calkin.mk τ.space W.copies.fiber
        (star (a * constant (Copies.push hq)) * constant (Copies.push hp)) = 0 ∧
      Calkin.mk τ.space W.copies.fiber
        (star (b * constant (Copies.push hq)) * constant (Copies.push hp)) = 0 := by
  obtain ⟨p, q, hp, hq, h⟩ := Copies.exists_isCompactOperator (V := W.fiber)
    (A := Sum.elim (star a) (star b)) ((star a).continuous.sumElim (star b).continuous)
  have e (A : Copies ℕ W.fiber →L[ℂ] Copies ℕ W.fiber) : star (A * Copies.push hq) *
      Copies.push hp = Copies.pull q hq ∘L star A ∘L Copies.push hp := by
    rw [star_mul, show star (Copies.push hq) = Copies.pull q hq from star_star _]
    rfl
  refine ⟨p, q, hp, hq, Calkin.mk_eq_zero_iff.2 fun x => ?_, Calkin.mk_eq_zero_iff.2 fun x => ?_⟩
  · exact (congrArg (fun A : _ →L[ℂ] _ => IsCompactOperator A) (e (a x))).mpr (h (Sum.inl x))
  · exact (congrArg (fun A : _ →L[ℂ] _ => IsCompactOperator A) (e (b x))).mpr (h (Sum.inr x))

/-- The Fredholm families on infinitely many copies, with an involution on every copy. -/
def absorption [CompactSpace τ.space] [FiniteDimensional ℂ W.fiber] (J : W.OddFredholm)
    (hJ : ∀ x, J.toFun x * J.toFun x = 1) :
    Absorption C(τ.space, W.copies.fiber →L[ℂ] W.copies.fiber) (Calkin τ.space W.copies.fiber) where
  even := W.copies.even
  family := W.copies.family
  proj := Calkin.mk _ _
  proj_star := Calkin.mk_star
  star_eq := by
    rintro _ ⟨F, rfl⟩
    exact ContinuousMap.ext F.isSelfAdjoint
  conj_mem a ha hu F hF := conj_mem_family ha hu hF
  joinedIn F hF F' hF' h := joinedIn_family hF hF' h
  J := (J.copies hJ).toFun
  J_mem := ⟨_, rfl⟩
  s := constant Copies.toFirst
  t := constant Copies.toNext
  s_mem := isEven_push _
  t_mem := isEven_push _
  isDoubling := isDoubling_copies
  s_mul_J := push_mul_copies _ J hJ
  t_mul_J := push_mul_copies _ J hJ
  diag_mem F hF := diag_mem_family isDoubling_copies (isEven_push _) (isEven_push _) hF ⟨_, rfl⟩
  exists_repeat u hu hu₁ :=
    ⟨rowwise u, isEven_rowwise hu, rowwise_mem_unitary hu₁, diag_rowwise u⟩
  exists_select a _ b _ := by
    obtain ⟨p, q, hp, hq, h₁, h₂⟩ := exists_select a b
    exact ⟨_, isEven_push hp, _, isEven_push hq, star_push_mul hp, star_push_mul hq,
      push_mul_copies hq J hJ, h₁, h₂⟩

end TwistedHilbertBundle

end FurtherNotions
