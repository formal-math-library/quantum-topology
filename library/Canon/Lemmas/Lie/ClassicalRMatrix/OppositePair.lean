import Canon.Lemmas.Lie.ClassicalRMatrix.MaximalSolvable
import Mathlib.Algebra.Lie.CartanSubalgebra
import Mathlib.Algebra.Lie.InvariantForm
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal

/-!
# Two maximal solvable subalgebras that span

Let `b` and `b'` be maximal solvable subalgebras of a Lie algebra with nondegenerate Killing form
over an algebraically closed field of characteristic zero, each containing its orthogonal `n`,
`n'`. If `b + b' = L`, then `h = b ∩ b'` is a Cartan subalgebra and `L = n ⊕ h ⊕ n'`.

The centraliser of `h` is shown to be `h` through an element of Casimir type of its pieces in
`n` and `n'`: it is nilpotent on `L`, and its trace is twice the dimension of the piece in `n`.

## Main results

* `LieAlgebra.OppositePair.isCartanSubalgebra`: the intersection is a Cartan subalgebra.
* `LieAlgebra.OppositePair.sup_eq_top`: the decomposition.
-/

noncomputable section

open Module Module.End LinearMap

attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace LieAlgebra

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]

/-- Dual bases of two subspaces that pair nondegenerately. -/
theorem exists_dual_families [FiniteDimensional K L] (B : LinearMap.BilinForm K L)
    (U V : Submodule K L) (hU : ∀ u ∈ U, (∀ v ∈ V, B u v = 0) → u = 0)
    (hV : ∀ v ∈ V, (∀ u ∈ U, B u v = 0) → v = 0) :
    ∃ (p : Module.Basis (Fin (finrank K U)) K U) (m : Fin (finrank K U) → L),
      (∀ i, m i ∈ V) ∧ (∀ u ∈ U, ∑ i, B u (m i) • (p i : L) = u) ∧
        ∀ v ∈ V, ∑ i, B (p i : L) v • m i = v := by
  classical
  let p := Module.finBasis K U
  let α : U →ₗ[K] Module.Dual K V := (B.compl₂ V.subtype).comp U.subtype
  let β : V →ₗ[K] Module.Dual K U := (B.flip.compl₂ U.subtype).comp V.subtype
  have hα : Function.Injective α := (injective_iff_map_eq_zero α).mpr fun u hu ↦
    Subtype.ext (hU u u.2 fun v hv ↦ LinearMap.congr_fun hu ⟨v, hv⟩)
  have hβ : Function.Injective β := (injective_iff_map_eq_zero β).mpr fun v hv ↦
    Subtype.ext (hV v v.2 fun u hu ↦ LinearMap.congr_fun hv ⟨u, hu⟩)
  have h1 := LinearMap.finrank_le_finrank_of_injective hα
  have h2 := LinearMap.finrank_le_finrank_of_injective hβ
  rw [Subspace.dual_finrank_eq] at h1 h2
  have hβ' : Function.Surjective β :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [Subspace.dual_finrank_eq]; omega)).mp hβ
  choose m hm using fun i ↦ hβ' (p.coord i)
  refine ⟨p, fun i ↦ (m i : L), fun i ↦ (m i).2, ?_, ?_⟩
  · intro u hu
    have hcoord : ∀ i, B u (m i : L) = p.coord i ⟨u, hu⟩ :=
      fun i ↦ LinearMap.congr_fun (hm i) ⟨u, hu⟩
    simp only [hcoord]
    have h3 := congrArg Subtype.val (p.sum_repr ⟨u, hu⟩)
    simpa [Submodule.coe_sum, -Module.Basis.sum_repr] using h3
  · intro v hv
    have key : β (∑ i, B (p i : L) v • m i) = β ⟨v, hv⟩ := by
      refine p.ext fun j ↦ ?_
      rw [map_sum, LinearMap.sum_apply]
      simp only [map_smul, hm, LinearMap.smul_apply, Module.Basis.coord_apply,
        Module.Basis.repr_self, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_ite_eq Finset.univ j]
      simp [β]
    have := congrArg V.subtype (hβ key)
    simpa [map_sum] using this

/-- A sum of products `ad x ∘ ad y` over families reproducing a subalgebra commutes with it. -/
theorem commute_sum_ad_mul_ad {ι : Type*} [Fintype ι] (B : LinearMap.BilinForm K L)
    (hB : ∀ x y z, B ⁅x, y⁆ z = B x ⁅y, z⁆) (hsymm : ∀ x y, B x y = B y x)
    (C : LieSubalgebra K L) (x y : ι → L) (hx : ∀ i, x i ∈ C) (hy : ∀ i, y i ∈ C)
    (hrx : ∀ w ∈ C, ∑ i, B (y i) w • x i = w) (hry : ∀ w ∈ C, ∑ i, B (x i) w • y i = w)
    {z : L} (hz : z ∈ C) :
    Commute (ad K L z) (∑ i, ad K L (x i) * ad K L (y i)) := by
  have hl : ∀ i, ad K L z * (ad K L (x i) * ad K L (y i)) -
      ad K L (x i) * ad K L (y i) * ad K L z =
        ad K L ⁅z, x i⁆ * ad K L (y i) + ad K L (x i) * ad K L ⁅z, y i⁆ := by
    intro i
    simp only [LieHom.map_lie, LieRing.of_associative_ring_bracket]
    noncomm_ring
  have h1 : ∑ i, ad K L ⁅z, x i⁆ * ad K L (y i) =
      ∑ i, ∑ k, B (y k) ⁅z, x i⁆ • (ad K L (x k) * ad K L (y i)) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    conv_lhs => rw [← hrx _ (C.lie_mem hz (hx i))]
    simp [Finset.sum_mul]
  have h2 : ∑ i, ad K L (x i) * ad K L ⁅z, y i⁆ =
      ∑ i, ∑ k, B (x k) ⁅z, y i⁆ • (ad K L (x i) * ad K L (y k)) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    conv_lhs => rw [← hry _ (C.lie_mem hz (hy i))]
    simp [Finset.mul_sum]
  rw [Commute, SemiconjBy, ← sub_eq_zero, Finset.mul_sum, Finset.sum_mul,
    ← Finset.sum_sub_distrib, Finset.sum_congr rfl (fun i _ ↦ hl i), Finset.sum_add_distrib, h1, h2,
    Finset.sum_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [← add_smul, hsymm (y k), ← lie_skew z (x i), map_neg, LinearMap.neg_apply, hB,
    neg_add_cancel, zero_smul]

variable [FiniteDimensional K L]

/-- The orthogonal of a subalgebra for the Killing form. -/
def killingOrth (b : LieSubalgebra K L) : Submodule K L :=
  (killingForm K L).orthogonal b.toSubmodule

omit [FiniteDimensional K L] in
theorem mem_killingOrth {b : LieSubalgebra K L} {x : L} :
    x ∈ killingOrth b ↔ ∀ y ∈ b, killingForm K L y x = 0 := Iff.rfl

omit [FiniteDimensional K L] in
theorem lie_mem_killingOrth {b : LieSubalgebra K L} {x y : L} (hy : y ∈ b)
    (hx : x ∈ killingOrth b) : ⁅y, x⁆ ∈ killingOrth b := fun z hz ↦ by
  change killingForm K L z ⁅y, x⁆ = 0
  rw [← LieModule.traceForm_apply_lie_apply]
  exact hx _ (b.lie_mem hz hy)

/-- Two maximal solvable subalgebras spanning `L`, each containing its orthogonal. -/
structure OppositePair (b b' : LieSubalgebra K L) : Prop where
  maximal : Maximal (fun S : LieSubalgebra K L ↦ IsSolvable S) b
  maximal' : Maximal (fun S : LieSubalgebra K L ↦ IsSolvable S) b'
  orth_le : killingOrth b ≤ b.toSubmodule
  orth_le' : killingOrth b' ≤ b'.toSubmodule
  span : b.toSubmodule ⊔ b'.toSubmodule = ⊤

namespace OppositePair

variable {b b' : LieSubalgebra K L}

omit [FiniteDimensional K L] in
theorem symm (h : OppositePair b b') : OppositePair b' b :=
  ⟨h.maximal', h.maximal, h.orth_le', h.orth_le, by rw [sup_comm, h.span]⟩

variable [CharZero K] [IsAlgClosed K] [IsKilling K L]

theorem isNilpotent_of_mem_orth (h : OppositePair b b') {x : L} (hx : x ∈ killingOrth b) :
    _root_.IsNilpotent (ad K L x) :=
  (isNilpotent_ad_iff_forall_killingForm_eq_zero h.maximal (h.orth_le hx)).mpr fun y hy ↦ by
    rw [LieModule.traceForm_comm]; exact hx y hy

theorem mem_orth_of_isNilpotent (h : OppositePair b b') {x : L} (hxb : x ∈ b)
    (hx : _root_.IsNilpotent (ad K L x)) : x ∈ killingOrth b := fun y hy ↦ by
  change killingForm K L y x = 0
  rw [LieModule.traceForm_comm]
  exact (isNilpotent_ad_iff_forall_killingForm_eq_zero h.maximal hxb).mp hx y hy

omit [FiniteDimensional K L] [CharZero K] [IsAlgClosed K] in
theorem eq_zero_of_mem_orth_of_mem_orth (h : OppositePair b b') {x : L}
    (hx : x ∈ killingOrth b) (hx' : x ∈ killingOrth b') : x = 0 := by
  refine (IsKilling.killingForm_nondegenerate K L).2 x fun y ↦ ?_
  obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp
    (show y ∈ b.toSubmodule ⊔ b'.toSubmodule by rw [h.span]; trivial)
  simp only [map_add, LinearMap.add_apply]
  rw [hx u hu, hx' v hv, add_zero]

theorem eq_zero_of_mem_orth_of_mem (h : OppositePair b b') {x : L}
    (hx : x ∈ killingOrth b) (hx' : x ∈ b') : x = 0 :=
  h.eq_zero_of_mem_orth_of_mem_orth hx
    (h.symm.mem_orth_of_isNilpotent hx' (h.isNilpotent_of_mem_orth hx))

theorem lie_mem_orth_of_mem (h : OppositePair b b') {x y : L} (hx : x ∈ b) (hy : y ∈ b) :
    ⁅x, y⁆ ∈ killingOrth b := by
  have : IsSolvable b := h.maximal.prop
  exact h.mem_orth_of_isNilpotent (b.lie_mem hx hy)
    (LieModule.isNilpotent_toEnd_lie_and_mul (K := K) (L := b) (M := L) ⟨x, hx⟩ ⟨y, hy⟩).1

theorem lie_eq_zero (h : OppositePair b b') {x y : L} (hx : x ∈ b ⊓ b') (hy : y ∈ b ⊓ b') :
    ⁅x, y⁆ = 0 :=
  h.eq_zero_of_mem_orth_of_mem_orth (h.lie_mem_orth_of_mem hx.1 hy.1)
    (h.symm.lie_mem_orth_of_mem hx.2 hy.2)

/-- `n + h + n' = L`. -/
theorem sup_eq_top (h : OppositePair b b') :
    killingOrth b ⊔ (b.toSubmodule ⊓ b'.toSubmodule) ⊔ killingOrth b' = ⊤ := by
  set N := killingOrth b
  set N' := killingOrth b'
  set H := b.toSubmodule ⊓ b'.toSubmodule
  have hd1 : N ⊓ H = ⊥ := (Submodule.eq_bot_iff _).mpr fun x hx ↦
    h.eq_zero_of_mem_orth_of_mem hx.1 hx.2.2
  have hd2 : (N ⊔ H) ⊓ N' = ⊥ := (Submodule.eq_bot_iff _).mpr fun x hx ↦
    h.symm.eq_zero_of_mem_orth_of_mem hx.2
      ((sup_le h.orth_le inf_le_left : N ⊔ H ≤ b.toSubmodule) hx.1)
  have hrefl : (killingForm K L).IsRefl := (LieModule.traceForm_isSymm K L L).isRefl
  have hn : ∀ c : LieSubalgebra K L,
      finrank K c.toSubmodule + finrank K (killingOrth c) = finrank K L := by
    intro c
    rw [killingOrth, LinearMap.BilinForm.finrank_add_finrank_orthogonal hrefl,
      LinearMap.BilinForm.orthogonal_top_eq_bot (IsKilling.killingForm_nondegenerate K L),
      inf_bot_eq, finrank_bot, add_zero]
  have e1 := Submodule.finrank_sup_add_finrank_inf_eq N H
  have e2 := Submodule.finrank_sup_add_finrank_inf_eq (N ⊔ H) N'
  have e3 := Submodule.finrank_sup_add_finrank_inf_eq b.toSubmodule b'.toSubmodule
  rw [h.span, finrank_top] at e3
  rw [hd1, finrank_bot] at e1
  rw [hd2, finrank_bot] at e2
  have e4 : finrank K b.toSubmodule + finrank K N = finrank K L := hn b
  have e5 : finrank K b'.toSubmodule + finrank K N' = finrank K L := hn b'
  have e6 : finrank K L + finrank K H = finrank K b.toSubmodule + finrank K b'.toSubmodule := e3
  refine Submodule.eq_top_of_finrank_eq ?_
  omega

theorem exists_decomposition (h : OppositePair b b') (x : L) :
    ∃ p ∈ killingOrth b, ∃ k ∈ b ⊓ b', ∃ m ∈ killingOrth b', p + k + m = x := by
  have hx : x ∈ killingOrth b ⊔ (b.toSubmodule ⊓ b'.toSubmodule) ⊔ killingOrth b' := by
    rw [h.sup_eq_top]; trivial
  obtain ⟨u, hu, m, hm, rfl⟩ := Submodule.mem_sup.mp hx
  obtain ⟨p, hp, k, hk, rfl⟩ := Submodule.mem_sup.mp hu
  exact ⟨p, hp, k, hk, m, hm, rfl⟩

/-- The elements of the intersection act semisimply. -/
theorem lie_eq_smul (h : OppositePair b b') {x : L} (hx : x ∈ b ⊓ b') {a : K} {y : L}
    (hy : y ∈ (ad K L x).maxGenEigenspace a) : ⁅x, y⁆ = a • y := by
  obtain ⟨s, hs, hnil, -⟩ := exists_semisimple_part (K := K) x
  have h0 : x - s = 0 := by
    have hsb : s ∈ b := replica_mem h.maximal (φ := AddMonoidHom.id K) hx.1 hs
    have hsb' : s ∈ b' := replica_mem h.maximal' (φ := AddMonoidHom.id K) hx.2 hs
    exact h.eq_zero_of_mem_orth_of_mem_orth (h.mem_orth_of_isNilpotent (sub_mem hx.1 hsb) hnil)
      (h.symm.mem_orth_of_isNilpotent (sub_mem hx.2 hsb') hnil)
  rw [sub_eq_zero.mp h0, hs a y hy]

variable (b b') in
/-- The centraliser of the intersection. -/
def centralizer : LieSubalgebra K L where
  carrier := {x | ∀ k ∈ b ⊓ b', ⁅k, x⁆ = 0}
  add_mem' hx hy k hk := by rw [lie_add, hx k hk, hy k hk, add_zero]
  zero_mem' k _ := lie_zero k
  smul_mem' c x hx k hk := by rw [lie_smul, hx k hk, smul_zero]
  lie_mem' hx hy k hk := by rw [leibniz_lie, hx k hk, hy k hk, zero_lie, lie_zero, add_zero]

theorem mem_centralizer_of_add (h : OppositePair b b') {p k m : L} (hp : p ∈ killingOrth b)
    (hk : k ∈ b ⊓ b') (hm : m ∈ killingOrth b') (hx : p + k + m ∈ centralizer b b') :
    p ∈ centralizer b b' ∧ m ∈ centralizer b b' := by
  have key : ∀ q ∈ b ⊓ b', ⁅q, p⁆ = 0 ∧ ⁅q, m⁆ = 0 := by
    intro q hq
    have h0 := hx q hq
    rw [lie_add, lie_add, h.lie_eq_zero hq hk, add_zero] at h0
    have h1 := lie_mem_killingOrth hq.1 hp
    have h2 := lie_mem_killingOrth hq.2 hm
    have h3 : ⁅q, p⁆ = 0 := by
      refine h.eq_zero_of_mem_orth_of_mem_orth h1 ?_
      rw [eq_neg_of_add_eq_zero_left h0]
      exact neg_mem h2
    rw [h3, zero_add] at h0
    exact ⟨h3, h0⟩
  exact ⟨fun q hq ↦ (key q hq).1, fun q hq ↦ (key q hq).2⟩

/-- `L` is the sum of the centraliser and the image of the intersection. -/
theorem mem_centralizer_sup_lie (h : OppositePair b b') (y : L) :
    y ∈ (centralizer b b').toSubmodule ⊔
      Submodule.span K {z | ∃ k ∈ b ⊓ b', ∃ w : L, ⁅k, w⁆ = z} := by
  classical
  set R := Submodule.span K {z | ∃ k ∈ b ⊓ b', ∃ w : L, ⁅k, w⁆ = z}
  -- clear finitely many elements at a time
  have main : ∀ s : Finset L, (∀ k ∈ s, k ∈ b ⊓ b') →
      ∀ y, ∃ c, (∀ k ∈ s, ⁅k, c⁆ = 0) ∧ y - c ∈ R := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact fun _ y ↦ ⟨y, by simp, by simp⟩
    | @insert q s _ ih =>
      intro hs y
      obtain ⟨c, hc, hyc⟩ := ih (fun k hk ↦ hs k (Finset.mem_insert_of_mem hk)) y
      have hq := hs q (Finset.mem_insert_self q s)
      let W : Submodule K L :=
        { carrier := {w | ∀ k ∈ s, ⁅k, w⁆ = 0}
          add_mem' := fun hx hy k hk ↦ by rw [lie_add, hx k hk, hy k hk, add_zero]
          zero_mem' := fun k _ ↦ lie_zero k
          smul_mem' := fun a x hx k hk ↦ by rw [lie_smul, hx k hk, smul_zero] }
      have hW : ∀ w ∈ W, ad K L q w ∈ W := by
        intro w hw k hk
        rw [ad_apply, leibniz_lie, h.lie_eq_zero (hs k (Finset.mem_insert_of_mem hk)) hq,
          zero_lie, hw k hk, lie_zero, add_zero]
      have htop : (⨆ μ, (ad K L q).genEigenspace μ ⊤) = ⊤ := iSup_maxGenEigenspace_eq_top _
      have hdec := Submodule.inf_iSup_genEigenspace hW ⊤
      rw [htop, inf_top_eq] at hdec
      have hcW : c ∈ W := hc
      rw [hdec] at hcW
      have : ∃ c', (∀ k ∈ insert q s, ⁅k, c'⁆ = 0) ∧ c - c' ∈ R := by
        clear hyc hc
        induction hcW using Submodule.iSup_induction' with
        | zero => exact ⟨0, by simp, by simp⟩
        | add u v _ _ hu hv =>
          obtain ⟨cu, hcu, hu'⟩ := hu
          obtain ⟨cv, hcv, hv'⟩ := hv
          refine ⟨cu + cv, fun k hk ↦ by rw [lie_add, hcu k hk, hcv k hk, add_zero], ?_⟩
          rw [add_sub_add_comm]
          exact add_mem hu' hv'
        | mem a u hu =>
          by_cases ha : a = 0
          · subst ha
            refine ⟨u, fun k hk ↦ ?_, by simp⟩
            rcases Finset.mem_insert.mp hk with rfl | hk
            · rw [h.lie_eq_smul hq hu.2, zero_smul]
            · exact hu.1 k hk
          · refine ⟨0, by simp, ?_⟩
            rw [sub_zero]
            refine Submodule.subset_span ⟨q, hq, a⁻¹ • u, ?_⟩
            rw [lie_smul, h.lie_eq_smul hq hu.2, inv_smul_smul₀ ha]
      obtain ⟨c', hc', hcc'⟩ := this
      refine ⟨c', hc', ?_⟩
      have := add_mem hyc hcc'
      rwa [sub_add_sub_cancel] at this
  obtain ⟨s, hs⟩ := IsNoetherian.noetherian (b.toSubmodule ⊓ b'.toSubmodule)
  have hsub : ∀ k ∈ s, k ∈ b ⊓ b' := fun k hk ↦ hs.le (Submodule.subset_span (R := K) hk)
  obtain ⟨c, hc, hyc⟩ := main s hsub y
  refine Submodule.mem_sup.mpr ⟨c, fun k hk ↦ ?_, y - c, hyc, add_sub_cancel _ _⟩
  have hk' : k ∈ Submodule.span K (s : Set L) := hs.symm ▸ hk
  induction hk' using Submodule.span_induction with
  | mem u hu => exact hc u hu
  | zero => exact zero_lie c
  | add u v hu' hv' hu hv =>
    rw [add_lie, hu (hs.le hu'), hv (hs.le hv'), add_zero]
  | smul a u hu' hu => rw [smul_lie, hu (hs.le hu'), smul_zero]

/-- The Killing form is nondegenerate on the centraliser. -/
theorem eq_zero_of_forall_centralizer (h : OppositePair b b') {x : L} (hx : x ∈ centralizer b b')
    (h0 : ∀ y ∈ centralizer b b', killingForm K L x y = 0) : x = 0 := by
  refine (IsKilling.killingForm_nondegenerate K L).1 x fun y ↦ ?_
  obtain ⟨c, hc, r, hr, rfl⟩ := Submodule.mem_sup.mp (h.mem_centralizer_sup_lie y)
  rw [map_add, h0 c hc, zero_add]
  induction hr using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨k, hk, w, rfl⟩ := hu
    rw [← LieModule.traceForm_apply_lie_apply, ← lie_skew, hx k hk, neg_zero, map_zero,
      LinearMap.zero_apply]
  | zero => simp
  | add u v _ _ hu hv => rw [map_add, hu, hv, add_zero]
  | smul a u _ hu => rw [map_smul, hu, smul_zero]

omit [FiniteDimensional K L] [CharZero K] [IsAlgClosed K] [IsKilling K L] in
theorem killingForm_orth_left (_h : OppositePair b b') {x y : L} (hx : x ∈ killingOrth b)
    (hy : y ∈ b) : killingForm K L x y = 0 := by
  rw [LieModule.traceForm_comm]; exact hx y hy

/-- An element of the intersection orthogonal to it is zero. -/
theorem eq_zero_of_forall_inf (h : OppositePair b b') {x : L} (hx : x ∈ b ⊓ b')
    (h0 : ∀ y ∈ b ⊓ b', killingForm K L x y = 0) : x = 0 := by
  refine (IsKilling.killingForm_nondegenerate K L).1 x fun y ↦ ?_
  obtain ⟨p, hp, k, hk, m, hm, rfl⟩ := h.exists_decomposition y
  rw [map_add, map_add, h0 k hk, hp x hx.1, hm x hx.2]
  simp

/-- The centraliser of the intersection meets `n` in zero. -/
theorem orth_inf_centralizer_eq_bot (h : OppositePair b b') :
    killingOrth b ⊓ (centralizer b b').toSubmodule = ⊥ := by
  classical
  set Z := centralizer b b'
  set U := killingOrth b ⊓ Z.toSubmodule
  set V := killingOrth b' ⊓ Z.toSubmodule
  set κ := killingForm K L
  have hκ : ∀ x y z : L, κ ⁅x, y⁆ z = κ x ⁅y, z⁆ := LieModule.traceForm_apply_lie_apply K L L
  have hκs : ∀ x y : L, κ x y = κ y x := LieModule.traceForm_comm K L L
  have hU : ∀ u ∈ U, (∀ v ∈ V, κ u v = 0) → u = 0 := by
    intro u hu h0
    refine h.eq_zero_of_forall_centralizer hu.2 fun y hy ↦ ?_
    obtain ⟨p, hp, k, hk, m, hm, rfl⟩ := h.exists_decomposition y
    rw [map_add, map_add, h.killingForm_orth_left hu.1 (h.orth_le hp),
      h.killingForm_orth_left hu.1 hk.1,
      h0 m ⟨hm, (h.mem_centralizer_of_add hp hk hm hy).2⟩]
    simp
  have hV : ∀ v ∈ V, (∀ u ∈ U, κ u v = 0) → v = 0 := by
    intro v hv h0
    refine h.eq_zero_of_forall_centralizer hv.2 fun y hy ↦ ?_
    obtain ⟨p, hp, k, hk, m, hm, rfl⟩ := h.exists_decomposition y
    rw [map_add, map_add, h.symm.killingForm_orth_left hv.1 (h.orth_le' hm),
      h.symm.killingForm_orth_left hv.1 hk.2, hκs v p,
      h0 p ⟨hp, (h.mem_centralizer_of_add hp hk hm hy).1⟩]
    simp
  obtain ⟨p, m, hm, hp₁, hm₁⟩ := exists_dual_families κ U V hU hV
  set H := b.toSubmodule ⊓ b'.toSubmodule
  obtain ⟨q, q', hq', hq₁, hq₂⟩ := exists_dual_families κ H H
    (fun u hu h0 ↦ h.eq_zero_of_forall_inf hu h0)
    (fun u hu h0 ↦ h.eq_zero_of_forall_inf hu fun y hy ↦ by rw [hκs]; exact h0 y hy)
  have hHZ : ∀ x ∈ H, x ∈ Z := fun x hx k hk ↦ h.lie_eq_zero hk hx
  let I := (Fin (finrank K U) ⊕ Fin (finrank K H)) ⊕ Fin (finrank K U)
  let X : I → L := Sum.elim (Sum.elim (fun i ↦ p i) (fun i ↦ q i)) m
  let Y : I → L := Sum.elim (Sum.elim m q') (fun i ↦ p i)
  have hX : ∀ i, X i ∈ Z := by
    rintro ((i | i) | i)
    exacts [(p i).2.2, hHZ _ (q i).2, (hm i).2]
  have hY : ∀ i, Y i ∈ Z := by
    rintro ((i | i) | i)
    exacts [(hm i).2, hHZ _ (hq' i), (p i).2.2]
  -- pairings of the three pieces
  have hor : ∀ {x y : L}, x ∈ killingOrth b → y ∈ b → κ x y = 0 :=
    fun hx hy ↦ h.killingForm_orth_left hx hy
  have hor' : ∀ {x y : L}, x ∈ killingOrth b' → y ∈ b' → κ x y = 0 :=
    fun hx hy ↦ h.symm.killingForm_orth_left hx hy
  have hcross : ∀ w ∈ Z, ∃ u ∈ U, ∃ k ∈ H, ∃ v ∈ V, u + k + v = w ∧
      (∀ z ∈ U, κ z w = κ z v) ∧ (∀ z ∈ H, κ z w = κ z k) ∧ ∀ z ∈ V, κ z w = κ u z := by
    intro w hw
    obtain ⟨u, hu, k, hk, v, hv, rfl⟩ := h.exists_decomposition w
    have hmem := h.mem_centralizer_of_add hu hk hv hw
    refine ⟨u, ⟨hu, hmem.1⟩, k, hk, v, ⟨hv, hmem.2⟩, rfl, ?_, ?_, ?_⟩
    · intro z hz
      rw [map_add, map_add, hor hz.1 (h.orth_le hu), hor hz.1 hk.1]; simp
    · intro z hz
      rw [map_add, map_add, hu z hz.1, hv z hz.2]; simp
    · intro z hz
      rw [map_add, map_add, hor' hz.1 (h.orth_le' hv), hor' hz.1 hk.2, hκs z u]; simp
  have hrX : ∀ w ∈ Z, ∑ i, κ (Y i) w • X i = w := by
    intro w hw
    obtain ⟨u, hu, k, hk, v, hv, hsum, hzU, hzH, hzV⟩ := hcross w hw
    simp only [I, X, Y, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
    rw [Finset.sum_congr rfl (fun i _ ↦ by rw [hzV _ (hm i)]), hp₁ u hu,
      Finset.sum_congr rfl (fun i _ ↦ by rw [hzH _ (hq' i), hκs]), hq₁ k hk,
      Finset.sum_congr rfl (fun i _ ↦ by rw [hzU _ (p i).2]), hm₁ v hv, hsum]
  have hrY : ∀ w ∈ Z, ∑ i, κ (X i) w • Y i = w := by
    intro w hw
    obtain ⟨u, hu, k, hk, v, hv, hsum, hzU, hzH, hzV⟩ := hcross w hw
    simp only [I, X, Y, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
    rw [Finset.sum_congr rfl (fun i _ ↦ by rw [hzU _ (p i).2]), hm₁ v hv,
      Finset.sum_congr rfl (fun i _ ↦ by rw [hzH _ (q i).2]), hq₂ k hk,
      Finset.sum_congr rfl (fun i _ ↦ by rw [hzV _ (hm i)]), hp₁ u hu, ← hsum]
    abel
  -- the element `E`
  set E : Module.End K L :=
    ∑ i, (ad K L (p i : L) * ad K L (m i) + ad K L (m i) * ad K L (p i : L)) with hE
  have hEz : ∀ z ∈ Z, Commute (ad K L z) E := by
    intro z hz
    have hall := commute_sum_ad_mul_ad κ hκ hκs Z X Y hX hY hrX hrY hz
    have hH : Commute (ad K L z) (∑ i, ad K L (q i : L) * ad K L (q' i)) := by
      refine Commute.sum_right _ _ _ fun i _ ↦ Commute.mul_right ?_ ?_ <;>
        rw [commute_iff_lie_eq, ← LieHom.map_lie]
      · rw [← lie_skew, hz _ (q i).2, neg_zero, map_zero]
      · rw [← lie_skew, hz _ (hq' i), neg_zero, map_zero]
    have hsplit : ∑ i, ad K L (X i) * ad K L (Y i) =
        E + ∑ i, ad K L (q i : L) * ad K L (q' i) := by
      simp only [hE, I, X, Y, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
        Finset.sum_add_distrib]
      abel
    rw [hsplit] at hall
    simpa using hall.sub_right hH
  -- `[p, m]` sums to zero
  let Us : LieSubalgebra K L :=
    { toSubmodule := U
      lie_mem' := fun {x y} hx hy ↦
        ⟨lie_mem_killingOrth (h.orth_le hx.1) hy.1, Z.lie_mem hx.2 hy.2⟩ }
  set w := ∑ i, ⁅(p i : L), m i⁆ with hw
  have hwZ : w ∈ Z := sum_mem fun i _ ↦ Z.lie_mem (p i).2.2 (hm i).2
  have hw0 : w = 0 := by
    refine h.eq_zero_of_forall_centralizer hwZ fun y hy ↦ ?_
    obtain ⟨u, hu, k, hk, v, hv, rfl, -, -, -⟩ := hcross y hy
    have hk0 : κ w k = 0 := by
      rw [hw, map_sum, LinearMap.sum_apply]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [hκ, ← lie_skew, (hm i).2 k hk, neg_zero, map_zero]
    have hu0 : κ w u = 0 := by
      have hmaps : ∀ x ∈ U, ad K L u x ∈ U := fun x hx ↦ Us.lie_mem hu hx
      have hnil : _root_.IsNilpotent ((ad K L u).restrict hmaps) :=
        Module.End.isNilpotent.restrict hmaps (h.isNilpotent_of_mem_orth hu.1)
      have htr : LinearMap.trace K U ((ad K L u).restrict hmaps) = κ w u := by
        rw [LinearMap.trace_eq_matrix_trace K p, Matrix.trace, hw, map_sum, LinearMap.sum_apply]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Matrix.diag_apply, LinearMap.toMatrix_apply]
        have hcoord : ∀ x : U, p.repr x i = κ (x : L) (m i) := by
          intro x
          have h1 : ∑ j, κ (x : L) (m j) • p j = x := by
            apply Subtype.ext
            simpa using hp₁ x x.2
          conv_lhs => rw [← h1, p.repr_sum_self]
        rw [hcoord]
        change κ ⁅u, (p i : L)⁆ (m i) = _
        rw [hκ, hκs u]
      rw [← htr]
      exact (LinearMap.isNilpotent_trace_of_isNilpotent hnil).eq_zero
    have hv0 : κ w v = 0 := by
      let Vs : LieSubalgebra K L :=
        { toSubmodule := V
          lie_mem' := fun {x y} hx hy ↦
            ⟨lie_mem_killingOrth (h.orth_le' hx.1) hy.1, Z.lie_mem hx.2 hy.2⟩ }
      have hmapsV : ∀ x ∈ V, ad K L v x ∈ V := fun x hx ↦ Vs.lie_mem hv hx
      have hnil : _root_.IsNilpotent ((ad K L v).restrict hmapsV) :=
        Module.End.isNilpotent.restrict hmapsV (h.symm.isNilpotent_of_mem_orth hv.1)
      -- `m` is a basis of `V`
      have hspan : ∀ x : V, x = ∑ i, κ (p i : L) (x : L) • (⟨m i, hm i⟩ : V) := fun x ↦
        Subtype.ext (by simpa using (hm₁ x x.2).symm)
      let T : V →ₗ[K] (Fin (finrank K U) → K) :=
        LinearMap.pi fun i ↦ (κ (p i : L)).comp V.subtype
      let S : (Fin (finrank K U) → K) →ₗ[K] V :=
        (Fintype.linearCombination K fun i ↦ (⟨m i, hm i⟩ : V))
      have hST : S ∘ₗ T = LinearMap.id := LinearMap.ext fun x ↦ by
        simpa [S, T, Fintype.linearCombination_apply] using (hspan x).symm
      set A := (ad K L v).restrict hmapsV
      have htr : LinearMap.trace K V A = -κ w v := by
        conv_lhs =>
          rw [show A = S ∘ₗ (T ∘ₗ A) by rw [← LinearMap.comp_assoc, hST, LinearMap.id_comp]]
        rw [LinearMap.trace_comp_comm',
          LinearMap.trace_eq_matrix_trace K (Pi.basisFun K _), Matrix.trace, hw, map_sum,
          LinearMap.sum_apply, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Matrix.diag_apply, LinearMap.toMatrix_apply, Pi.basisFun_repr, Pi.basisFun_apply]
        simp only [LinearMap.comp_apply, S, Fintype.linearCombination_apply_single, one_smul, T,
          LinearMap.pi_apply, Submodule.subtype_apply]
        change κ (p i : L) ⁅v, m i⁆ = _
        rw [hκ (p i : L) (m i) v, ← lie_skew (m i) v, map_neg, neg_neg]
      have := (LinearMap.isNilpotent_trace_of_isNilpotent hnil).eq_zero
      rw [htr, neg_eq_zero] at this
      exact this
    rw [map_add, map_add, hk0, hu0, hv0]
    simp
  -- `E` is nilpotent
  have hnilE : _root_.IsNilpotent E := by
    refine Module.End.isNilpotent_iff_of_finite.mpr fun y ↦ ?_
    have h0 : ∀ a : K, a ≠ 0 → E.maxGenEigenspace a = ⊥ := by
      intro a ha
      by_contra hne
      let M : LieSubmodule K Us L :=
        { toSubmodule := E.maxGenEigenspace a
          lie_mem := fun {x y} hy ↦
            mapsTo_maxGenEigenspace_of_comm (hEz _ x.2.2).symm a hy }
      have : Nontrivial M := by
        rw [LieSubmodule.nontrivial_iff_ne_bot, ne_eq, ← LieSubmodule.toSubmodule_eq_bot]
        exact hne
      have : LieModule.IsNilpotent Us M := by
        rw [LieModule.isNilpotent_iff_forall' (R := K)]
        intro x
        obtain ⟨k, hk⟩ := h.isNilpotent_of_mem_orth x.2.1
        refine ⟨k, LinearMap.ext fun z ↦ Subtype.ext ?_⟩
        have hpow : ∀ i : ℕ, (((LieModule.toEnd K Us M x) ^ i) z : L) =
            (ad K L (x : L) ^ i) (z : L) := by
          intro i
          induction i with
          | zero => rfl
          | succ i hi =>
            rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, ← hi]
            rfl
        rw [hpow, hk]; rfl
      have := LieModule.nontrivial_max_triv_of_isNilpotent K Us M
      obtain ⟨⟨⟨v, hv⟩, hvmax⟩, hv0⟩ := exists_ne (0 : LieModule.maxTrivSubmodule K Us M)
      have hkill : ∀ i, ⁅(p i : L), v⁆ = 0 := fun i ↦ by
        have h' := (LieModule.mem_maxTrivSubmodule K Us M ⟨v, hv⟩).mp hvmax ⟨(p i : L), (p i).2⟩
        exact congrArg Subtype.val h'
      have hEv : E v = 0 := by
        simp only [hE, LinearMap.sum_apply, LinearMap.add_apply, Module.End.mul_apply, ad_apply,
          hkill, lie_zero, add_zero]
        have : ∀ i, ⁅(p i : L), ⁅m i, v⁆⁆ = ⁅⁅(p i : L), m i⁆, v⁆ := fun i ↦ by
          rw [leibniz_lie, hkill, lie_zero, add_zero]
        simp only [this, ← sum_lie, ← hw, hw0, zero_lie]
      have hv0' : v ≠ 0 := fun e ↦ hv0 (Subtype.ext (Subtype.ext e))
      have hv1 : v ∈ E.maxGenEigenspace 0 := eigenspace_le_maxGenEigenspace (by simpa using hEv)
      exact hv0' (Submodule.disjoint_def.mp
        (E.independent_maxGenEigenspace.pairwiseDisjoint ha) v hv hv1)
    have htop : E.maxGenEigenspace 0 = ⊤ := by
      refine eq_top_iff.mpr ((show (⊤ : Submodule K L) ≤ ⨆ a, E.maxGenEigenspace a from
        (iSup_maxGenEigenspace_eq_top _).ge).trans (iSup_le fun a ↦ ?_))
      rcases eq_or_ne a 0 with rfl | ha
      · exact le_rfl
      · rw [h0 a ha]; exact bot_le
    obtain ⟨k, hk⟩ := (mem_maxGenEigenspace _ _ _).mp
      (show y ∈ E.maxGenEigenspace 0 by rw [htop]; trivial)
    exact ⟨k, by simpa using hk⟩
  have htrE : LinearMap.trace K L E = 2 * (finrank K U : K) := by
    have h1 : ∀ i, κ (p i : L) (m i) = 1 := by
      intro i
      have h2 := hp₁ _ (p i).2
      have h3 : ∑ j, κ (p i : L) (m j) • p j = p i := Subtype.ext (by simpa using h2)
      have h4 := congrArg (fun x ↦ p.repr x i) h3
      simpa [p.repr_sum_self, -map_sum] using h4
    rw [hE, map_sum, Finset.sum_congr rfl fun i _ ↦ ?_, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_comm]
    rw [map_add]
    change κ (p i : L) (m i) + κ (m i) (p i : L) = 2
    rw [hκs (m i), h1 i]
    norm_num
  have hzero := (LinearMap.isNilpotent_trace_of_isNilpotent hnilE).eq_zero
  rw [htrE, mul_eq_zero, Nat.cast_eq_zero] at hzero
  exact Submodule.finrank_eq_zero.mp (hzero.resolve_left two_ne_zero)

/-- The centraliser of the intersection is the intersection. -/
theorem centralizer_le (h : OppositePair b b') : centralizer b b' ≤ b ⊓ b' := by
  intro x hx
  obtain ⟨p, hp, k, hk, m, hm, rfl⟩ := h.exists_decomposition x
  obtain ⟨hpz, hmz⟩ := h.mem_centralizer_of_add hp hk hm hx
  have hp0 : p = 0 := (Submodule.eq_bot_iff _).mp h.orth_inf_centralizer_eq_bot p ⟨hp, hpz⟩
  have hm0 : m = 0 := by
    refine (Submodule.eq_bot_iff _).mp h.symm.orth_inf_centralizer_eq_bot m ⟨hm, ?_⟩
    exact fun q hq ↦ hmz q ⟨hq.2, hq.1⟩
  simpa [hp0, hm0] using hk

/-- The intersection is a Cartan subalgebra. -/
theorem isCartanSubalgebra (h : OppositePair b b') : (b ⊓ b').IsCartanSubalgebra := by
  refine ⟨?_, ?_⟩
  · have : IsLieAbelian (b ⊓ b' : LieSubalgebra K L) :=
      ⟨fun x y ↦ Subtype.ext (h.lie_eq_zero x.2 y.2)⟩
    infer_instance
  · refine le_antisymm (fun x hx ↦ h.centralizer_le fun k hk ↦ ?_)
      (LieSubalgebra.le_normalizer _)
    rw [LieSubalgebra.mem_normalizer_iff'] at hx
    have hkx := hx k hk
    have hx0 : x ∈ (ad K L k).maxGenEigenspace 0 :=
      (mem_maxGenEigenspace _ _ _).mpr ⟨2, by simp [pow_succ, h.lie_eq_zero hk hkx]⟩
    rw [h.lie_eq_smul hk hx0, zero_smul]

end OppositePair

end LieAlgebra
