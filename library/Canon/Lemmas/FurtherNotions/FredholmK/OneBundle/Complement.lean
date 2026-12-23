import Canon.Lemmas.FurtherNotions.FredholmK.OneBundle.Copies

/-!
# Complements of subbundles

If the orthogonal complement of a subbundle embeds in infinitely many copies of another bundle, the
whole bundle and the subbundle become equivalent when these copies are added.

## Main definitions

* `FurtherNotions.TwistedHilbertBundle.Complement`: a subbundle and an embedding of its complement.
* `FurtherNotions.TwistedHilbertBundle.Complement.splitting`: the equivalence.

## Main results

* `FurtherNotions.TwistedHilbertBundle.Complement.isIso`: it carries Fredholm families along.
-/

noncomputable section

open KTheory
open scoped InnerProductSpace

namespace FurtherNotions

open HilbertSum

namespace TwistedHilbertBundle

variable {τ : EquivariantTwist} {W L B : TwistedHilbertBundle τ}

namespace OddFredholm

lemma inner_left (F : L.OddFredholm) (x : τ.space) (v w : L.fiber) :
    ⟪F.toFun x v, w⟫_ℂ = ⟪v, F.toFun x w⟫_ℂ :=
  (F.isSelfAdjoint x).isSymmetric v w

/-- The adjoints of maps that carry one family to another carry the second to the first. -/
lemma adj_toFun {F : B.OddFredholm} {G : L.OddFredholm} {η : C(τ.space, B.fiber →L[ℂ] L.fiber)}
    (hη : ∀ x v, G.toFun x (η x v) = η x (F.toFun x v)) (x : τ.space) (v : L.fiber) :
    adj η x (G.toFun x v) = F.toFun x (adj η x v) :=
  ext_inner_right ℂ fun w => by
    rw [adj_inner_left, G.inner_left, hη, F.inner_left, adj_inner_left]

end OddFredholm

/-- An isometric family `η` of maps to a bundle, and a family `κ` of maps that embeds the orthogonal
complement of its range in infinitely many copies of another bundle. -/
structure Complement (η : C(τ.space, B.fiber →L[ℂ] L.fiber))
    (κ : C(τ.space, L.fiber →L[ℂ] W.copies.fiber)) : Prop where
  isEven_left : B.IsEven L η
  isEven_right : L.IsEven W.copies κ
  adj_apply : ∀ x v, adj η x (η x v) = v
  apply_apply : ∀ x v, κ x (η x v) = 0
  add_eq : ∀ x v, η x (adj η x v) + adj κ x (κ x v) = v

namespace Complement

/-- The projection to the embedded complement, in every row of copies. -/
def proj (κ : C(τ.space, L.fiber →L[ℂ] W.copies.fiber)) :
    C(τ.space, W.copies.fiber →L[ℂ] W.copies.fiber) :=
  ⟨fun x => κ x ∘L adj κ x, κ.continuous.clm_comp (adj κ).continuous⟩

/-- The isometry that makes room for the complement. -/
def room (κ : C(τ.space, L.fiber →L[ℂ] W.copies.fiber)) :
    C(τ.space, W.copies.fiber →L[ℂ] W.copies.fiber) :=
  FurtherNotions.room (constant Copies.toNext) (rowwise (proj κ))

variable {η : C(τ.space, B.fiber →L[ℂ] L.fiber)} {κ : C(τ.space, L.fiber →L[ℂ] W.copies.fiber)}

lemma room_apply (x : τ.space) (v : W.copies.fiber) : room κ x v =
    v - rowwise (proj κ) x v + constant Copies.toNext x (rowwise (proj κ) x v) := rfl

lemma star_rowwise_proj : star (rowwise (proj κ)) = rowwise (proj κ) := by
  have e (K : L.fiber →L[ℂ] Copies ℕ W.fiber) : star (K ∘L K.adjoint) = K ∘L K.adjoint := by
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_comp,
      ContinuousLinearMap.adjoint_adjoint]
  exact ContinuousMap.ext fun x => (Copies.rowwise_star _).symm.trans
    (congrArg Copies.rowwise (e (κ x)))

variable (h : Complement η κ)

include h

lemma rowwise_proj_mul_self : rowwise (proj κ) * rowwise (proj κ) = rowwise (proj κ) := by
  have e : proj κ * proj κ = proj κ := by
    ext x v
    show κ x (adj κ x (κ x (adj κ x v))) = κ x (adj κ x v)
    have e := congrArg (κ x) (h.add_eq x (adj κ x v))
    rwa [map_add, h.apply_apply, zero_add] at e
  exact ContinuousMap.ext fun x => (Copies.rowwise_mul _ _).symm.trans
    (congrArg Copies.rowwise (DFunLike.congr_fun e x))

/-- The isometry and the complement fill the copies. -/
lemma room_apply_star (x : τ.space) (v : W.copies.fiber) : room κ x (star (room κ) x v) +
    constant Copies.toFirst x (κ x (adj κ x (constant (Copies.row 0) x v))) = v := by
  have e := room_mul_star_room (s := constant Copies.toFirst) (t := constant Copies.toNext)
    (e := proj κ) star_rowwise_proj h.rowwise_proj_mul_self (diag_rowwise (proj κ))
  rw [star_push] at e
  exact DFunLike.congr_fun (DFunLike.congr_fun e x) v

lemma adj_adj_apply (x : τ.space) (v : W.copies.fiber) : adj η x (adj κ x v) = 0 :=
  ext_inner_right ℂ fun w => by
    rw [adj_inner_left, adj_inner_left, h.apply_apply, inner_zero_right, inner_zero_left]

/-- The isometry makes room for the complement. -/
lemma inner_toFirst_room (x : τ.space) (v : L.fiber) (w : W.copies.fiber) :
    ⟪constant Copies.toFirst x (κ x v), room κ x w⟫_ℂ = 0 := by
  have e := isDoubling_copies.star_left_mul_room (diag_rowwise (proj κ))
  rw [star_push] at e
  have e₁ : constant (Copies.row 0) x (room κ x w) =
      constant (Copies.row 0) x w - κ x (adj κ x (constant (Copies.row 0) x w)) :=
    DFunLike.congr_fun (DFunLike.congr_fun e x) w
  have e₂ := h.add_eq x (adj κ x (constant (Copies.row 0) x w))
  rw [h.adj_adj_apply, map_zero, zero_add] at e₂
  have e₃ : ⟪constant Copies.toFirst x (κ x v), room κ x w⟫_ℂ =
      ⟪κ x v, constant (Copies.row 0) x (room κ x w)⟫_ℂ := Copies.inner_push _ _ _
  rw [e₃, ← adj_inner_right, e₁, map_sub, e₂, sub_self, inner_zero_right]

lemma isEven_room : W.copies.IsEven W.copies (room κ) := by
  have h₁ := h.isEven_right.adj
  have hr : W.copies.IsEven W.copies (rowwise (proj κ)) := isEven_rowwise
    ⟨fun e x v => (congrArg (κ _) (h₁.map_op e x v)).trans (h.isEven_right.map_op e x _),
      fun x v => (congrArg (κ x) (h₁.map_grading x v)).trans (h.isEven_right.map_grading x _)⟩
  have ht : W.copies.IsEven W.copies (constant Copies.toNext) := isEven_push _
  refine ⟨fun e x v => ?_, fun x v => ?_⟩
  · rw [room_apply, room_apply, hr.map_op, ht.map_op, map_add, map_sub]
  · rw [room_apply, room_apply, hr.map_grading, ht.map_grading, map_add, map_sub]

/-- The squares of the norms of the two parts of a vector add up. -/
lemma norm_adj_sq_add (x : τ.space) (v : L.fiber) :
    ‖adj η x v‖ ^ 2 + ‖κ x v‖ ^ 2 = ‖v‖ ^ 2 := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ) (κ x v),
    ← inner_self_eq_norm_sq (𝕜 := ℂ) v, adj_inner_left, ← adj_inner_right, ← map_add,
    ← inner_add_right, h.add_eq]

/-- **A bundle with infinitely many copies of another is a subbundle with them.** -/
def splitting : (L.prod W.copies).Splitting B W.copies where
  fst := ⟨fun x => adj η x ∘L WithLp.fstL 2 ℂ L.fiber W.copies.fiber,
    (adj η).continuous.clm_comp continuous_const⟩
  snd := ⟨fun x => constant Copies.toFirst x ∘L κ x ∘L WithLp.fstL 2 ℂ L.fiber W.copies.fiber +
      room κ x ∘L WithLp.sndL 2 ℂ L.fiber W.copies.fiber,
    (continuous_const.clm_comp (κ.continuous.clm_comp continuous_const)).add
      ((room κ).continuous.clm_comp continuous_const)⟩
  norm_sq x z := by
    have hn {a : C(τ.space, W.copies.fiber →L[ℂ] W.copies.fiber)} (ha : star a * a = 1)
        (v : W.copies.fiber) : ‖a x v‖ = ‖v‖ :=
      (ContinuousLinearMap.norm_map_iff_adjoint_comp_self _).2 (DFunLike.congr_fun ha x) v
    have h₁ := hn isDoubling_copies.star_mul_left
    have h₂ : ∀ v, ‖room κ x v‖ = ‖v‖ := hn (isDoubling_copies.star_room_mul_room
      star_rowwise_proj h.rowwise_proj_mul_self (diag_rowwise (proj κ)))
    show ‖adj η x (WithLp.fst z)‖ ^ 2 +
      ‖constant Copies.toFirst x (κ x (WithLp.fst z)) + room κ x (WithLp.snd z)‖ ^ 2 = ‖z‖ ^ 2
    rw [norm_add_sq (𝕜 := ℂ), h.inner_toFirst_room, h₁, h₂, map_zero, mul_zero, add_zero,
      ← add_assoc, h.norm_adj_sq_add]
    exact (WithLp.prod_norm_sq_eq_of_L2 z).symm
  surjective x v w := by
    refine ⟨WithLp.toLp 2 (η x v + adj κ x (constant (Copies.row 0) x w), star (room κ) x w),
      ?_, ?_⟩
    · show adj η x (η x v + _) = _
      rw [map_add, h.adj_apply, h.adj_adj_apply, add_zero]
    · show constant Copies.toFirst x (κ x (η x v + _)) + _ = _
      rw [map_add, h.apply_apply, zero_add, add_comm]
      exact h.room_apply_star x w
  fst_op e x z := (congrArg (adj η _) (fst_map (L.op e x) (W.copies.op e x) z)).trans
    (h.isEven_left.adj.map_op e x _)
  snd_op e x z := by
    have h₁ : W.copies.IsEven W.copies (constant Copies.toFirst) := isEven_push _
    show constant Copies.toFirst (τ.act (τ.extension.ext.rightHom e) x)
        (κ _ (map (L.op e x) (W.copies.op e x) z).fst) +
        room κ _ (map (L.op e x) (W.copies.op e x) z).snd =
      W.copies.op e x (constant Copies.toFirst x (κ x z.fst) + room κ x z.snd)
    rw [fst_map, snd_map, h.isEven_right.map_op, h₁.map_op, h.isEven_room.map_op, map_add]
  fst_grading x z := (congrArg (adj η x) (fst_mapC (L.grading x) (W.copies.grading x) z)).trans
    (h.isEven_left.adj.map_grading x _)
  snd_grading x z := by
    have h₁ : W.copies.IsEven W.copies (constant Copies.toFirst) := isEven_push _
    show constant Copies.toFirst x (κ x (mapC (L.grading x) (W.copies.grading x) z).fst) +
        room κ x (mapC (L.grading x) (W.copies.grading x) z).snd =
      W.copies.grading x (constant Copies.toFirst x (κ x z.fst) + room κ x z.snd)
    rw [fst_mapC, snd_mapC, h.isEven_right.map_grading, h₁.map_grading, h.isEven_room.map_grading,
      map_add]

variable {J : W.OddFredholm} (hJ : ∀ x, J.toFun x * J.toFun x = 1) {G : L.OddFredholm}
  {F : B.OddFredholm} (hη : ∀ x v, G.toFun x (η x v) = η x (F.toFun x v))
  (hκ : ∀ x v, (J.copies hJ).toFun x (κ x v) = κ x (G.toFun x v))

omit h in
include hκ in
lemma room_toFun (x : τ.space) (v : W.copies.fiber) :
    room κ x ((J.copies hJ).toFun x v) = (J.copies hJ).toFun x (room κ x v) := by
  have e₁ (v : W.copies.fiber) : proj κ x ((J.copies hJ).toFun x v) =
      (J.copies hJ).toFun x (proj κ x v) :=
    (congrArg (κ x) (OddFredholm.adj_toFun hκ x v)).trans (hκ x _).symm
  have e₂ : rowwise (proj κ) x ((J.copies hJ).toFun x v) =
      (J.copies hJ).toFun x (rowwise (proj κ) x v) := Copies.ext_row fun m =>
    (Copies.row_rowwise _ _ m).trans ((e₁ (Copies.row m v)).trans
      (congrArg ((J.copies hJ).toFun x) (Copies.row_rowwise (proj κ x) v m).symm))
  have e₃ (v : W.copies.fiber) : constant Copies.toNext x ((J.copies hJ).toFun x v) =
      (J.copies hJ).toFun x (constant Copies.toNext x v) :=
    DFunLike.congr_fun (DFunLike.congr_fun (push_mul_copies Copies.next_injective J hJ) x) v
  rw [room_apply, room_apply, e₂, e₃, map_add, map_sub]

include hη hκ in
/-- **The equivalence carries Fredholm families along.** -/
theorem isIso : TwistedFredholm.IsIso (.prod ⟨L, G⟩ ⟨W.copies, J.copies hJ⟩)
    (.prod ⟨B, F⟩ ⟨W.copies, J.copies hJ⟩) := by
  refine TwistedFredholm.isDirectSum_iff.1 (h.splitting.isDirectSum
    (P := .prod ⟨L, G⟩ ⟨W.copies, J.copies hJ⟩) (Q := ⟨B, F⟩) (R := ⟨W.copies, J.copies hJ⟩)
    (fun x z => ?_) fun x z => ?_)
  · exact (congrArg (adj η x) (fst_mapC (G.toFun x) ((J.copies hJ).toFun x) z)).trans
      (OddFredholm.adj_toFun hη x _)
  · have e (v : W.copies.fiber) : constant Copies.toFirst x ((J.copies hJ).toFun x v) =
        (J.copies hJ).toFun x (constant Copies.toFirst x v) :=
      DFunLike.congr_fun (DFunLike.congr_fun (push_mul_copies (Copies.pair_injective 0) J hJ) x) v
    show constant Copies.toFirst x (κ x (mapC (G.toFun x) ((J.copies hJ).toFun x) z).fst) +
        room κ x (mapC (G.toFun x) ((J.copies hJ).toFun x) z).snd =
      (J.copies hJ).toFun x (constant Copies.toFirst x (κ x z.fst) + room κ x z.snd)
    rw [fst_mapC, snd_mapC, ← hκ, e, room_toFun hJ hκ, map_add]

end Complement

end TwistedHilbertBundle

end FurtherNotions
