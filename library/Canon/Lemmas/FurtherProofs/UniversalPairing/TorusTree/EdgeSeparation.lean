/-
Edges of a tree that are separated in the profinite completion.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.Tori.Completion
import Canon.Lemmas.FurtherProofs.UniversalPairing.TorusTree.Matching

/-!
# Edges that are separated in the completion

Whether the edges at a vertex are separated in a profinite completion does not depend on the group
whose quotients are used to form this completion.  At a vertex with one edge, whose group is the
commutative group of the vertex, there is nothing to separate.

## Main results

* `UniversalPairing.separatesEdges_of_forall_exists`: from single elements to groups of edges.
* `UniversalPairing.SeparatesEdges.of_isCompletionMap`: another form of the completion.
* `UniversalPairing.separatesEdges_of_forall_commute`: vertices with one edge.
-/

open Function MulAction

namespace UniversalPairing

variable {X Y : Type} [Group X] [Group Y] {j : Y →* permLimit X} {V : Type*} [MulAction Y V]
  {T : SimpleGraph V} {v : V}

theorem mem_inf_stabilizer {a b : V} {y : Y} :
    y ∈ stabilizer Y a ⊓ stabilizer Y b ↔ y • (a, b) = (a, b) :=
  (Prod.ext_iff (x := y • (a, b)) (y := (a, b))).symm

/-- Edges are separated if one element of the group of each edge is. -/
theorem separatesEdges_of_forall_exists
    (h : ∀ a, T.Adj v a → ∃ x : Y, x • (v, a) = (v, a) ∧ ∀ b, T.Adj v b → ∀ p : permLimit Y,
      (∀ k, ∃ u ∈ stabilizer Y v, permProj Y k p = u) →
      (∀ k, ∃ y ∈ stabilizer Y v ⊓ stabilizer Y b, permProj Y k (p * toPermLimit Y x * p⁻¹) = y) →
      ∃ u ∈ stabilizer Y v, u • a = b ∧
        ∀ k, ∃ y ∈ stabilizer Y v ⊓ stabilizer Y b, permProj Y k p = (y * u : Y))
    (hcomm : ∀ a, T.Adj v a → ∀ x y : Y, x • (v, a) = (v, a) → y • (v, a) = (v, a) → Commute x y) :
    SeparatesEdges (toPermLimit Y) T v := by
  intro a b ha hb s hs hsab
  obtain ⟨x, hx, hxb⟩ := h a ha
  obtain ⟨y, hy, hxy⟩ := hsab.exists_right hx
  obtain ⟨u, hu, hua, hus⟩ := hxb b hb s (fun k => (hs k).imp fun u hu => ⟨hu.1, hu.2.symm⟩)
    fun k => ⟨y, mem_inf_stabilizer.2 hy, by rw [← hxy]; rfl⟩
  refine ⟨u, Prod.ext hu hua, fun z hz => Subtype.ext (funext fun k => ?_)⟩
  obtain ⟨w, hw, hsw⟩ := hus k
  have h1 : Commute w (u * z * u⁻¹) := hcomm b hb _ _ (mem_inf_stabilizer.1 hw) <| Prod.ext
    (by
      change (u * z * u⁻¹) • v = v
      rw [mul_smul, mul_smul, inv_smul_eq_iff.2 (show v = u • v from hu.symm),
        show z • v = v from congrArg Prod.fst hz, hu])
    (by
      change (u * z * u⁻¹) • b = b
      rw [mul_smul, mul_smul, inv_smul_eq_iff.2 hua.symm,
        show z • a = a from congrArg Prod.snd hz, hua])
  change permProj Y k s * (z : Y ⧸ permKernel Y k) * (permProj Y k s)⁻¹ = ((u * z * u⁻¹ : Y) : _)
  rw [hsw, ← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul,
    show w * u * z * (w * u)⁻¹ = w * (u * z * u⁻¹) * w⁻¹ by group, h1.eq, mul_inv_cancel_right]

/-- Edges are separated if single elements of their groups are. -/
theorem HasSeparatedEdges.separatesEdges (h : HasSeparatedEdges Y T v)
    (hne : ∀ a, T.Adj v a → ∃ x : Y, x • (v, a) = (v, a) ∧ x ≠ 1)
    (hcomm : ∀ a, T.Adj v a → ∀ x y : Y, x • (v, a) = (v, a) → y • (v, a) = (v, a) → Commute x y) :
    SeparatesEdges (toPermLimit Y) T v :=
  separatesEdges_of_forall_exists (fun a ha => (hne a ha).imp fun x hx =>
    ⟨hx.1, fun _ hb p => h hb ha x (mem_inf_stabilizer.2 hx.1) hx.2 p⟩) hcomm

/-- A completion of a group is isomorphic to the limit of the finite quotients of this group, level
by level. -/
theorem IsCompletionMap.exists_inverse (hj : IsCompletionMap j) :
    ∃ J : permLimit X →* permLimit Y, Injective J ∧ (∀ y, J (j y) = toPermLimit Y y) ∧
      ∀ k p q, permProj X k p = permProj X k q → permProj Y k (J p) = permProj Y k (J q) := by
  have hl : ∀ k, ∃ L : X ⧸ permKernel X k ≃* Y ⧸ permKernel Y k,
      ∀ y, L (permProj X k (j y)) = y := fun k => by
    let e := QuotientGroup.quotientKerEquivOfSurjective _ (hj.surjective k)
    refine ⟨e.symm.trans (QuotientGroup.quotientMulEquivOfEq (hj.ker_eq k)), fun y => ?_⟩
    have h1 : e (y : Y ⧸ ((permProj X k).comp j).ker) = permProj X k (j y) := rfl
    rw [MulEquiv.trans_apply, ← h1, e.symm_apply_apply]
    rfl
  choose L hL using hl
  have hstep : ∀ k (x : X ⧸ permKernel X (k + 1)),
      permStep Y k (L (k + 1) x) = L k (permStep X k x) := fun k x => by
    obtain ⟨y, rfl⟩ := hj.surjective (k + 1) x
    change permStep Y k (L (k + 1) (permProj X (k + 1) (j y))) = L k (permStep X k _)
    rw [hL]
    change _ = L k (permStep X k (permProj X (k + 1) (j y)))
    rw [permStep_permProj, hL]
    rfl
  refine ⟨{ toFun p := ⟨fun k => L k (permProj X k p), fun k => ?_⟩
            map_one' := Subtype.ext (funext fun k => by simp)
            map_mul' p q := Subtype.ext (funext fun k => by simp) }, fun p q h => ?_, fun y => ?_,
    fun k p q h => congrArg (L k) h⟩
  · rw [hstep, permStep_permProj]
  · exact Subtype.ext (funext fun k => (L k).injective (congrFun (congrArg Subtype.val h) k))
  · exact Subtype.ext (funext fun k => hL k y)

/-- Edges that are separated in the limit of the finite quotients of a group are separated in every
completion. -/
theorem SeparatesEdges.of_isCompletionMap (hj : IsCompletionMap j)
    (h : SeparatesEdges (toPermLimit Y) T v) : SeparatesEdges j T v := by
  obtain ⟨J, hJ, hJj, hJk⟩ := hj.exists_inverse
  intro a b ha hb s hs hsab
  obtain ⟨z, hz, hzw⟩ := h a b ha hb (J s) (fun k => by
    obtain ⟨y, hy, h1⟩ := hs k
    exact ⟨y, hy, by rw [← hJj]; exact hJk k _ _ h1⟩)
    ⟨fun hx => (hsab.exists_right hx).imp fun y hy => ⟨hy.1, by
      rw [← hJj, hy.2, map_mul, map_mul, map_inv, hJj]⟩,
    fun hy => (hsab.exists_left hy).imp fun x hx => ⟨hx.1, by
      rw [← hJj, hx.2, map_mul, map_mul, map_inv, hJj]⟩⟩
  refine ⟨z, hz, fun x hx => hJ ?_⟩
  rw [map_mul, map_mul, map_inv, hJj, hJj]
  exact hzw x hx

/-- At a vertex with one neighbour and a commutative group the edges are separated. -/
theorem separatesEdges_of_forall_commute (h1 : ∀ a b, T.Adj v a → T.Adj v b → a = b)
    (h2 : ∀ x y : Y, x • v = v → y • v = v → Commute x y) : SeparatesEdges j T v := by
  intro a b ha hb s hs _
  refine ⟨1, by rw [one_smul, h1 a b ha hb], fun x hx => ?_⟩
  rw [one_mul, inv_one, mul_one, mul_inv_eq_iff_eq_mul]
  exact (commute_of_mem_limitClosure hs fun z hz =>
    (h2 z x hz (congrArg Prod.fst hx)).map j).eq

end UniversalPairing
