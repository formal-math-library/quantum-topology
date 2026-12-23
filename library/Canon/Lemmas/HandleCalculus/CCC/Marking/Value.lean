/-
Related markings have one value.
-/
import Canon.Lemmas.HandleCalculus.CCC.Marking.Code
import Canon.Lemmas.HandleCalculus.CCC.TripleCode.Bigon
import Canon.Lemmas.HandleCalculus.CCC.TripleCode.Reversal
import Canon.Lemmas.HandleCalculus.CCC.TripleCode.Triangle
import Mathlib.Data.List.TakeWhile

/-!
# The value is invariant under the changes that an isotopy makes

For a Hopf triplet of involutory algebras with elements that have the properties of cotraces,
markings related by renumbering, base points, reversals, bigons and triangles have one value.

## Main definitions and results

* `HandleCalculus.Marking.flip`: one curve reversed.
* `HandleCalculus.Marking.value_comap_bigon`, `value_flip`, `value_triangle`.
* `HandleCalculus.Marking.Related.value_eq`.
-/

open Function HopfAlgebra

noncomputable section

namespace HandleCalculus

namespace Marking

variable {I : Type*} {col : I → Fin 3} {X Y : Type}

open Classical in
/-- The marking with the curve `i` reversed. -/
def flip (M : Marking col X) (i : I) : Marking col X where
  miss := M.miss
  curve := M.curve
  time x c := if M.curve x c = i then -M.time x c else M.time x c
  sign x := if M.On x i then -M.sign x else M.sign x
  col_curve := M.col_curve
  time_inj x y c hx hy hc ht := M.time_inj x y c hx hy hc (by
    rw [hc] at ht
    split_ifs at ht
    · exact neg_injective ht
    · exact ht)

/-- A flip keeps the incidences. -/
theorem on_flip {M : Marking col X} {x : X} {i j : I} : (M.flip i).On x j ↔ M.On x j :=
  Iff.rfl

/-- The positions after a flip. -/
theorem pos_flip {M : Marking col X} {x : X} {i j : I} (h : M.On x j) [Decidable (j = i)] :
    (M.flip i).pos x j = if j = i then -M.pos x j else M.pos x j := by
  simp only [pos, flip]
  rw [h.2]
  congr

/-- The lists after a flip. -/
theorem curveList_flip [Finite X] (M : Marking col X) (i j : I) [Decidable (j = i)] :
    (M.flip i).curveList j = if j = i then (M.curveList j).reverse else M.curveList j := by
  refine (eq_curveList ?_ fun x => ?_).symm
  · split_ifs with h
    · refine List.pairwise_reverse.2 (pairwise_curveList.imp_of_mem fun ha hb hab => ?_)
      rw [pos_flip (mem_curveList.1 ha), pos_flip (mem_curveList.1 hb), if_pos h, if_pos h]
      exact neg_lt_neg hab
    · refine pairwise_curveList.imp_of_mem fun ha hb hab => ?_
      rw [pos_flip (mem_curveList.1 ha), pos_flip (mem_curveList.1 hb), if_neg h, if_neg h]
      exact hab
  · rw [on_flip, ← mem_curveList]
    split_ifs <;> simp

/-- The list of the remaining crossings of a marking, for a list with the others in one block. -/
theorem map_val_curveList_comap [Finite X] {M : Marking col X} {p : X → Prop} {i : I}
    {u w v : List X} (hl : M.curveList i = u ++ (w ++ v)) (hw : ∀ z ∈ w, ¬p z)
    (huv : ∀ z ∈ u ++ v, p z) :
    ((M.comap (Subtype.val : {z // p z} → X) Subtype.val_injective).curveList i).map Subtype.val =
      u ++ v := by
  have hsub : List.Sublist (u ++ v) (M.curveList i) := by
    rw [hl]
    exact (List.Sublist.refl u).append (List.sublist_append_right w v)
  have hleft : (((M.comap (Subtype.val : {z // p z} → X) Subtype.val_injective).curveList i).map
      Subtype.val).Pairwise fun a b => M.pos a i < M.pos b i :=
    List.pairwise_map.2 ((pairwise_curveList (M := M.comap (Subtype.val : {z // p z} → X)
      Subtype.val_injective) (i := i)).imp fun h => h)
  refine ((List.perm_ext_iff_of_nodup (nodup_curveList.map Subtype.val_injective)
    (nodup_curveList.sublist hsub)).2 fun z => ?_).eq_of_pairwise
      (fun a b _ _ hab hba => (lt_asymm hab hba).elim) hleft (pairwise_curveList.sublist hsub)
  constructor
  · intro hz
    obtain ⟨⟨y, hp⟩, hy, rfl⟩ := List.mem_map.1 hz
    have hyi := mem_curveList.1 hy
    rw [on_comap] at hyi
    have h : y ∈ M.curveList i := mem_curveList.2 hyi
    rw [hl, List.mem_append, List.mem_append] at h
    rcases h with h | h | h
    · exact List.mem_append_left _ h
    · exact absurd hp (hw y h)
    · exact List.mem_append_right _ h
  · intro hz
    exact List.mem_map.2 ⟨⟨z, huv z hz⟩, mem_curveList.2 (show M.On z i from
      mem_curveList.1 (hsub.subset hz)), rfl⟩

/-- The crossings that neither of two adjacent crossings is. -/
theorem map_val_curveList_comap_pair [Finite X] {M : Marking col X} {p : X → Prop} {i : I}
    {a b : X} (hp : ∀ z, p z ↔ z ≠ a ∧ z ≠ b) {u v : List X}
    (hl : M.curveList i = u ++ ([a, b] ++ v)) :
    ((M.comap (Subtype.val : {z // p z} → X) Subtype.val_injective).curveList i).map Subtype.val =
      u ++ v := by
  have hnd := nodup_curveList (M := M) (i := i)
  rw [hl] at hnd
  simp only [List.nodup_append, List.nodup_cons, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false] at hnd
  refine map_val_curveList_comap hl (fun z hz => ?_) fun z hz => (hp z).2 ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl <;> simp [hp]
  · rcases List.mem_append.1 hz with hz | hz
    · exact ⟨hnd.2.2 z hz a (.inl (.inl rfl)), hnd.2.2 z hz b (.inl (.inr rfl))⟩
    · exact ⟨fun e => hnd.2.1.2.2 a (.inl rfl) z hz e.symm,
        fun e => hnd.2.1.2.2 b (.inr rfl) z hz e.symm⟩

variable [Finite I] {k A B C : Type*} [Field k] [Ring A] [HopfAlgebra k A] [FiniteDimensional k A]
  [Ring B] [HopfAlgebra k B] [FiniteDimensional k B]
  [Ring C] [HopfAlgebra k C] [FiniteDimensional k C]
  (P : A →ₗ[k] B →ₗ[k] k) (Q : B →ₗ[k] C →ₗ[k] k) (R : C →ₗ[k] A →ₗ[k] k)
  (ΛA : A) (ΛB : B) (ΛC : C)

/-- Moving positions by periods keeps the value. -/
theorem value_base [Finite X] (hA : IsCotrace k ΛA) (hB : IsCotrace k ΛB) (hC : IsCotrace k ΛC)
    {M N : Marking col X} (hM : M.IsWindowed) (hN : N.IsWindowed) (hmiss : N.miss = M.miss)
    (hsign : N.sign = M.sign) (hcurve : ∀ x c, c ≠ M.miss x → N.curve x c = M.curve x c)
    (htime : ∀ x c, c ≠ M.miss x → ∃ z : ℤ, N.time x c = M.time x c + z) :
    N.value P Q R ΛA ΛB ΛC = M.value P Q R ΛA ΛB ΛC := by
  classical
  obtain ⟨miss', curve', time', sign', hcol', hinj'⟩ := N
  dsimp only at hmiss hsign hcurve htime
  subst hmiss hsign
  set N : Marking col X := ⟨M.miss, curve', time', M.sign, hcol', hinj'⟩
  have hon : ∀ x i, N.On x i ↔ M.On x i := fun x i =>
    and_congr_right fun hc => by rw [show N.curve x (col i) = _ from hcurve x _ hc]
  have hrot : ∀ i, ∃ u v, M.curveList i = u ++ v ∧ N.curveList i = v ++ u := by
    intro i
    have hz : ∀ x, M.On x i → ∃ z : ℤ, N.pos x i = M.pos x i + z := fun x hx =>
      htime x (col i) hx.1
    choose! z hz using hz
    have hp := pairwise_curveList (M := M) (i := i)
    have hstep : ∀ x y, M.On x i → M.On y i → M.pos x i < M.pos y i →
        z y ≤ z x ∧ z x ≤ z y + 1 := by
      intro x y hx hy hlt
      have h1 := abs_lt.1 (hM i x y hx hy)
      have h2 := abs_lt.1 (hN i x y ((hon x i).2 hx) ((hon y i).2 hy))
      rw [hz x hx, hz y hy] at h2
      constructor
      · by_contra hc
        have : ((z x : ℝ) + 1) ≤ z y := by exact_mod_cast not_le.1 hc
        linarith [h2.1]
      · by_contra hc
        have : ((z y : ℝ) + 2) ≤ z x := by
          exact_mod_cast (by omega : z y + 2 ≤ z x)
        linarith [h2.2, h1.1]
    rcases hl : M.curveList i with _ | ⟨x₀, l⟩
    · refine ⟨[], [], rfl, (eq_curveList (by simp) fun x => ?_).symm⟩
      rw [hon, ← mem_curveList, hl]
      simp
    have hx₀ : M.On x₀ i := mem_curveList.1 (hl ▸ List.mem_cons_self ..)
    let q : X → Bool := fun x => decide (z x = z x₀)
    refine ⟨(x₀ :: l).takeWhile q, (x₀ :: l).dropWhile q, List.takeWhile_append_dropWhile.symm,
      (eq_curveList ?_ fun x => ?_).symm⟩
    swap
    · rw [List.mem_append, or_comm, ← List.mem_append, List.takeWhile_append_dropWhile, ← hl,
        mem_curveList, hon]
    have hval : ∀ x ∈ x₀ :: l, M.On x i ∧ z x ≤ z x₀ ∧ z x₀ ≤ z x + 1 := fun x hx => by
      have hxon : M.On x i := mem_curveList.1 (hl ▸ hx)
      refine ⟨hxon, ?_⟩
      rcases List.mem_cons.1 hx with rfl | hx'
      · exact ⟨le_rfl, by omega⟩
      · rw [hl, List.pairwise_cons] at hp
        exact hstep x₀ x hx₀ hxon (hp.1 x hx')
    have htake : ∀ x ∈ (x₀ :: l).takeWhile q, z x = z x₀ := fun x hx =>
      of_decide_eq_true (List.mem_takeWhile_imp hx :)
    have hdrop : ∀ x ∈ (x₀ :: l).dropWhile q, z x = z x₀ - 1 := by
      intro x hx
      rcases hd : (x₀ :: l).dropWhile q with _ | ⟨y, t⟩
      · simp [hd] at hx
      have hy : ¬ q y = true := by
        have h := List.head?_dropWhile_not q (x₀ :: l)
        rw [hd] at h
        simpa using h
      have hyv := hval y ((List.dropWhile_suffix q).subset (hd ▸ List.mem_cons_self ..))
      have hy' : z y ≠ z x₀ := fun e => hy (decide_eq_true e)
      have hxv := hval x ((List.dropWhile_suffix q).subset hx)
      have hxy : z x ≤ z y := by
        rw [hd] at hx
        rcases List.mem_cons.1 hx with rfl | hx'
        · exact le_rfl
        · have hs : (y :: t).Pairwise fun a b => M.pos a i < M.pos b i :=
            hd ▸ (hl ▸ hp).sublist (List.dropWhile_suffix q).sublist
          exact (hstep y x hyv.1 hxv.1 ((List.pairwise_cons.1 hs).1 x hx')).1
      omega
    have hp' := hl ▸ hp
    refine List.pairwise_append.2 ⟨?_, ?_, fun a ha b hb => ?_⟩
    · refine ((hp'.sublist (List.dropWhile_suffix q).sublist)).imp_of_mem fun {a b} ha hb h => ?_
      rw [hz a (hval a ((List.dropWhile_suffix q).subset ha)).1,
        hz b (hval b ((List.dropWhile_suffix q).subset hb)).1, hdrop a ha, hdrop b hb]
      linarith
    · refine ((hp'.sublist (List.takeWhile_prefix q).sublist)).imp_of_mem fun {a b} ha hb h => ?_
      rw [hz a (hval a ((List.takeWhile_prefix q).subset ha)).1,
        hz b (hval b ((List.takeWhile_prefix q).subset hb)).1, htake a ha, htake b hb]
      linarith
    · have ha' := (hval a ((List.dropWhile_suffix q).subset ha)).1
      have hb' := (hval b ((List.takeWhile_prefix q).subset hb)).1
      rw [hz a ha', hz b hb', hdrop a ha, htake b hb]
      have := abs_lt.1 (hM i a b ha' hb')
      push_cast
      linarith [this.2]
  have hword : ∀ a b i, M.curveWord a b i ~r N.curveWord a b i := fun a b i => by
    obtain ⟨u, v, hu, hv⟩ := hrot i
    rw [curveWord, curveWord, hu, hv, List.filterMap_append, List.filterMap_append]
    exact List.isRotated_append
  have := Fintype.ofFinite X
  let _ := Fintype.ofFinite I
  let e : ∀ c, Fin (Fintype.card {i // col i = c}) ≃ {i // col i = c} := fun c =>
    (Fintype.equivFin _).symm
  rw [value_eq_toCode P Q R ΛA ΛB ΛC M e, value_eq_toCode P Q R ΛA ΛB ΛC N e]
  exact TripleCode.value_isRotated P Q R ΛA ΛB ΛC hA hB hC (L := M.toCode e) (L' := N.toCode e)
    (fun i => hword 2 1 _) (fun i => hword 2 0 _) (fun i => hword 0 1 _) rfl rfl rfl

/-- A bigon of crossings that miss the third colour keeps the value. -/
theorem value_comap_bigon_two [Finite X] (hP : Hopf.IsDoubletPairing P)
    (hSA : Hopf.IsInvolutory k A) {M : Marking col X} {p : X → Prop} {x y : X}
    (hp : ∀ z, p z ↔ z ≠ x ∧ z ≠ y) (hm : M.miss x = 2) (hmy : M.miss y = 2)
    (hcurve : ∀ c, c ≠ 2 → M.curve y c = M.curve x c) (hsign : M.sign y = -M.sign x)
    (hadj : ∀ c, c ≠ 2 → M.Adjacent x y (M.curve x c)) (hlt : M.time x 0 < M.time y 0) :
    (M.comap (Subtype.val : {z // p z} → X) Subtype.val_injective).value P Q R ΛA ΛB ΛC =
      M.value P Q R ΛA ΛB ΛC := by
  classical
  have := Fintype.ofFinite X
  let _ := Fintype.ofFinite I
  let e : ∀ c, Fin (Fintype.card {i // col i = c}) ≃ {i // col i = c} := fun c =>
    (Fintype.equivFin _).symm
  set M' := M.comap (Subtype.val : {z // p z} → X) Subtype.val_injective with hM'
  have h0 : (0 : Fin 3) ≠ M.miss x := by rw [hm]; decide
  have h1 : (1 : Fin 3) ≠ M.miss x := by rw [hm]; decide
  have h0' : (0 : Fin 3) ≠ M.miss y := by rw [hmy]; decide
  have h1' : (1 : Fin 3) ≠ M.miss y := by rw [hmy]; decide
  have hfree : ∀ z, M.miss z ≠ 2 → p z := fun z hz =>
    (hp z).2 ⟨fun e => hz (e ▸ hm), fun e => hz (e ▸ hmy)⟩
  let eBC : {z : {z // p z} // M'.miss z = 0} ≃ {z // M.miss z = 0} :=
    { toFun := fun z => ⟨z.1.1, z.2⟩
      invFun := fun z => ⟨⟨z.1, hfree z.1 (by rw [z.2]; decide)⟩, z.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let eCA : {z : {z // p z} // M'.miss z = 1} ≃ {z // M.miss z = 1} :=
    { toFun := fun z => ⟨z.1.1, z.2⟩
      invFun := fun z => ⟨⟨z.1, hfree z.1 (by rw [z.2]; decide)⟩, z.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let old : {z : {z // p z} // M'.miss z = 2} → {z // M.miss z = 2} := fun z => ⟨z.1.1, z.2⟩
  let L₀ : TripleCode (Fintype.card {i // col i = 0}) (Fintype.card {i // col i = 1})
      (Fintype.card {i // col i = 2}) {z : {z // p z} // M'.miss z = 2} {z // M.miss z = 0}
      {z // M.miss z = 1} :=
    ⟨fun i => ((M'.toCode e).curveA i).map (Sum.map id eCA),
      fun i => ((M'.toCode e).curveB i).map (Sum.map id eBC),
      fun i => ((M'.toCode e).curveC i).map (Sum.map eBC eCA), fun z => M'.sign z.1,
      fun z => M.sign z.1, fun z => M.sign z.1⟩
  have h₀ : L₀.value P Q R ΛA ΛB ΛC = M'.value P Q R ΛA ΛB ΛC := by
    rw [value_eq_toCode P Q R ΛA ΛB ΛC M' e]
    exact TripleCode.value_equiv P Q R ΛA ΛB ΛC (M'.toCode e) L₀ (Equiv.refl _) (Equiv.refl _)
      (Equiv.refl _) (Equiv.refl _) eBC eCA (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  rw [← h₀, value_eq_toCode P Q R ΛA ΛB ΛC M e]
  let i₀ : Fin (Fintype.card {i // col i = 0}) := (e 0).symm ⟨M.curve x 0, M.col_curve x 0 h0⟩
  let j₀ : Fin (Fintype.card {i // col i = 1}) := (e 1).symm ⟨M.curve x 1, M.col_curve x 1 h1⟩
  have hi₀ : (e 0 i₀).1 = M.curve x 0 := by simp [i₀]
  have hj₀ : (e 1 j₀).1 = M.curve x 1 := by simp [j₀]
  have hc0 : ∀ i, col (e 0 i).1 ≠ 2 ∧ col (e 0 i).1 ≠ 1 := fun i => by
    rw [(e 0 i).2]; decide
  have hc1 : ∀ i, col (e 1 i).1 ≠ 2 ∧ col (e 1 i).1 ≠ 0 := fun i => by
    rw [(e 1 i).2]; decide
  have hc2 : ∀ i, col (e 2 i).1 ≠ 0 ∧ col (e 2 i).1 ≠ 1 := fun i => by
    rw [(e 2 i).2]; decide
  let φA : {z : {z // p z} // M'.miss z = 2} ⊕ {z // M.miss z = 1} → X :=
    Sum.elim (fun z => z.1.1) Subtype.val
  let φB : {z : {z // p z} // M'.miss z = 2} ⊕ {z // M.miss z = 0} → X :=
    Sum.elim (fun z => z.1.1) Subtype.val
  have hA₀ : ∀ i, (L₀.curveA i).map φA = (M'.curveList (e 0 i).1).map Subtype.val := fun i => by
    rw [← map_forget_curveWord (show (2 : Fin 3) ≠ 1 by decide) (hc0 i).1 (hc0 i).2,
      List.map_map]
    simp only [toCode, List.map_map]
    exact List.map_congr_left fun s _ => by cases s <;> rfl
  have hB₀ : ∀ i, (L₀.curveB i).map φB = (M'.curveList (e 1 i).1).map Subtype.val := fun i => by
    rw [← map_forget_curveWord (show (2 : Fin 3) ≠ 0 by decide) (hc1 i).1 (hc1 i).2,
      List.map_map]
    simp only [toCode, List.map_map]
    exact List.map_congr_left fun s _ => by cases s <;> rfl
  have hxon : M.On x (M.curve x 0) := on_curve h0
  have hyon : M.On y (M.curve x 0) := hcurve 0 (by decide) ▸ on_curve h0'
  have hposlt : M.pos x (M.curve x 0) < M.pos y (M.curve x 0) := by
    simpa [pos, M.col_curve x 0 h0] using hlt
  obtain ⟨u, v, huv⟩ := exists_split hxon hyon hposlt (hadj 0 (by decide))
  have hyon₁ : M.On y (M.curve x 1) := hcurve 1 (by decide) ▸ on_curve h1'
  obtain ⟨sw, u', v', huv'⟩ : ∃ (sw : Bool) (u' v' : List X),
      M.curveList (M.curve x 1) = u' ++ ((bif sw then [y, x] else [x, y]) ++ v') := by
    have hne : x ≠ y := fun e => (lt_irrefl _) (e ▸ hlt)
    rcases lt_or_gt_of_ne (fun e => hne ((on_curve h1).pos_inj hyon₁ e)) with h | h
    · obtain ⟨u', v', h'⟩ := exists_split (on_curve h1) hyon₁ h (hadj 1 (by decide))
      exact ⟨false, u', v', h'⟩
    · obtain ⟨u', v', h'⟩ := exists_split hyon₁ (on_curve h1) h
        fun z hz => And.symm (hadj 1 (by decide) z hz)
      exact ⟨true, u', v', h'⟩
  have hcomA := map_val_curveList_comap_pair hp huv
  have hcomB : (M'.curveList (M.curve x 1)).map Subtype.val = u' ++ v' := by
    cases sw
    · exact map_val_curveList_comap_pair hp huv'
    · exact map_val_curveList_comap_pair (fun z => (hp z).trans and_comm) huv'
  have hA₁ := hA₀ i₀
  rw [hi₀, hcomA] at hA₁
  obtain ⟨U, V, hU, rfl, rfl⟩ := List.map_eq_append_iff.1 hA₁
  have hB₁ := hB₀ j₀
  rw [hj₀, hcomB] at hB₁
  obtain ⟨U', V', hU', rfl, rfl⟩ := List.map_eq_append_iff.1 hB₁
  have hbij : Bijective (Sum.elim old ![⟨x, hm⟩, ⟨y, hmy⟩]) := by
    constructor
    · rintro (a | a) (b | b) hab
      · exact congrArg Sum.inl (Subtype.ext (Subtype.ext (congrArg Subtype.val hab :)))
      · refine absurd (congrArg Subtype.val hab) ?_
        fin_cases b
        · exact ((hp _).1 a.1.2).1
        · exact ((hp _).1 a.1.2).2
      · refine absurd (congrArg Subtype.val hab).symm ?_
        fin_cases a
        · exact ((hp _).1 b.1.2).1
        · exact ((hp _).1 b.1.2).2
      · have hne : x ≠ y := fun e => (lt_irrefl _) (e ▸ hlt)
        fin_cases a <;> fin_cases b <;> simp_all [Ne.symm hne]
    · intro z
      by_cases hx : z.1 = x
      · exact ⟨.inr 0, Subtype.ext hx.symm⟩
      by_cases hy : z.1 = y
      · exact ⟨.inr 1, Subtype.ext hy.symm⟩
      exact ⟨.inl ⟨⟨z.1, (hp _).2 ⟨hx, hy⟩⟩, z.2⟩, rfl⟩
  refine (TripleCode.value_bigon P Q R ΛA ΛB ΛC hP hSA L₀ (M.toCode e) old ⟨x, hm⟩ ⟨y, hmy⟩ hbij
    i₀ j₀ hU hU' ?_ ?_ (fun i hi => ?_) (fun j hj => ?_) (funext fun i => ?_) (fun _ => rfl) hsign
    rfl rfl).symm
  · refine List.map_injective_iff.2 (forget_injective (show (2 : Fin 3) ≠ 1 by decide)) ?_
    refine (map_forget_curveWord (show (2 : Fin 3) ≠ 1 by decide) (hc0 i₀).1 (hc0 i₀).2).trans ?_
    rw [hi₀, huv]
    simp only [List.map_append, List.map_map, List.map_cons, List.map_nil]
    refine congrArg₂ (· ++ ·) ?_ (congrArg₂ (· ++ ·) rfl ?_) <;>
      exact List.map_congr_left fun s _ => by cases s <;> rfl
  · cases sw
    · refine .inl (List.map_injective_iff.2 (forget_injective (show (2 : Fin 3) ≠ 0 by decide)) ?_)
      refine (map_forget_curveWord (show (2 : Fin 3) ≠ 0 by decide) (hc1 j₀).1 (hc1 j₀).2).trans ?_
      rw [hj₀, huv']
      simp only [cond_false, List.map_append, List.map_map, List.map_cons, List.map_nil]
      refine congrArg₂ (· ++ ·) ?_ (congrArg₂ (· ++ ·) rfl ?_) <;>
        exact List.map_congr_left fun s _ => by cases s <;> rfl
    · refine .inr (List.map_injective_iff.2 (forget_injective (show (2 : Fin 3) ≠ 0 by decide)) ?_)
      refine (map_forget_curveWord (show (2 : Fin 3) ≠ 0 by decide) (hc1 j₀).1 (hc1 j₀).2).trans ?_
      rw [hj₀, huv']
      simp only [cond_true, List.map_append, List.map_map, List.map_cons, List.map_nil]
      refine congrArg₂ (· ++ ·) ?_ (congrArg₂ (· ++ ·) rfl ?_) <;>
        exact List.map_congr_left fun s _ => by cases s <;> rfl
  · refine List.map_injective_iff.2 (forget_injective (show (2 : Fin 3) ≠ 1 by decide)) ?_
    refine (map_forget_curveWord (show (2 : Fin 3) ≠ 1 by decide) (hc0 i).1 (hc0 i).2).trans ?_
    refine Eq.trans ?_ ((hA₀ i).symm.trans ((List.map_congr_left fun s _ => ?_).trans
      List.map_map.symm))
    · refine (map_val_curveList_comap (u := M.curveList (e 0 i).1) (w := []) (v := [])
        (by simp) (by simp) fun z hz => ?_).trans (by simp) |>.symm
      rw [List.append_nil, mem_curveList] at hz
      refine (hp z).2 ⟨?_, ?_⟩ <;> rintro rfl <;> apply hi <;>
        refine (e 0).injective (Subtype.ext (hi₀ ▸ ?_))
      · exact (by simpa [(e 0 i).2] using hz.2 : M.curve z 0 = _).symm
      · rw [← hcurve 0 (by decide)]
        exact (by simpa [(e 0 i).2] using hz.2 : M.curve z 0 = _).symm
    · cases s <;> rfl
  · refine List.map_injective_iff.2 (forget_injective (show (2 : Fin 3) ≠ 0 by decide)) ?_
    refine (map_forget_curveWord (show (2 : Fin 3) ≠ 0 by decide) (hc1 j).1 (hc1 j).2).trans ?_
    refine Eq.trans ?_ ((hB₀ j).symm.trans ((List.map_congr_left fun s _ => ?_).trans
      List.map_map.symm))
    · refine (map_val_curveList_comap (u := M.curveList (e 1 j).1) (w := []) (v := [])
        (by simp) (by simp) fun z hz => ?_).trans (by simp) |>.symm
      rw [List.append_nil, mem_curveList] at hz
      refine (hp z).2 ⟨?_, ?_⟩ <;> rintro rfl <;> apply hj <;>
        refine (e 1).injective (Subtype.ext (hj₀ ▸ ?_))
      · exact (by simpa [(e 1 j).2] using hz.2 : M.curve z 1 = _).symm
      · rw [← hcurve 1 (by decide)]
        exact (by simpa [(e 1 j).2] using hz.2 : M.curve z 1 = _).symm
    · cases s <;> rfl
  · refine List.map_injective_iff.2 (forget_injective (show (0 : Fin 3) ≠ 1 by decide)) ?_
    refine (map_forget_curveWord (show (0 : Fin 3) ≠ 1 by decide) (hc2 i).1 (hc2 i).2).trans ?_
    simp only [L₀, toCode, List.map_map]
    refine Eq.trans ?_ ((congrArg (List.map Subtype.val) (map_forget_curveWord (M := M')
      (show (0 : Fin 3) ≠ 1 by decide) (hc2 i).1 (hc2 i).2).symm).trans
        (List.map_map.trans (List.map_congr_left fun s _ => ?_)))
    · refine (map_val_curveList_comap (u := M.curveList (e 2 i).1) (w := []) (v := [])
        (by simp) (by simp) fun z hz => ?_).trans (by simp) |>.symm
      rw [List.append_nil, mem_curveList] at hz
      exact hfree z fun h => hz.1 ((e 2 i).2.trans h.symm)
    · cases s <;> rfl

omit [Finite I] in
/-- A shift keeps bigons. -/
theorem IsBigon.shift {M : Marking col X} {x y : X} (h : M.IsBigon x y) :
    M.shift.IsBigon x y :=
  ⟨h.ne, congrArg (· - 1) h.miss_eq,
    fun c hc => h.curve_eq (c + 1) fun e => hc (eq_sub_of_add_eq e), h.sign_eq,
    fun c hc z hz => by
      have := h.adjacent (c + 1) (fun e => hc (eq_sub_of_add_eq e)) z (on_shift.1 hz)
      simp only [pos_shift]
      exact this⟩

/-- A bigon that misses the third colour keeps the value, in either order on the first. -/
theorem IsBigon.value_comap_two [Finite X] (hP : Hopf.IsDoubletPairing P)
    (hSA : Hopf.IsInvolutory k A) {M : Marking col X} {p : X → Prop} {x y : X}
    (hb : M.IsBigon x y) (hp : ∀ z, p z ↔ z ≠ x ∧ z ≠ y) (hm : M.miss x = 2) :
    (M.comap (Subtype.val : {z // p z} → X) Subtype.val_injective).value P Q R ΛA ΛB ΛC =
      M.value P Q R ΛA ΛB ΛC := by
  have hmy : M.miss y = 2 := hb.miss_eq.trans hm
  have h0 : (0 : Fin 3) ≠ M.miss x := by rw [hm]; decide
  have hc : ∀ c, c ≠ 2 → M.curve y c = M.curve x c := fun c hc => hb.curve_eq c (hm ▸ hc)
  have hne : M.time x 0 ≠ M.time y 0 := fun e => hb.ne
    (M.time_inj x y 0 h0 (hmy ▸ hm ▸ h0) (hc 0 (by decide)).symm e)
  rcases hne.lt_or_gt with hlt | hlt
  · exact value_comap_bigon_two P Q R ΛA ΛB ΛC hP hSA hp hm hmy hc hb.sign_eq
      (fun c hc' => hb.adjacent c (hm ▸ hc')) hlt
  · exact value_comap_bigon_two P Q R ΛA ΛB ΛC hP hSA (fun z => (hp z).trans and_comm) hmy hm
      (fun c hc' => (hc c hc').symm) (by rw [hb.sign_eq, neg_neg])
      (fun c hc' z hz => by
        rw [hc c hc'] at hz ⊢
        exact And.symm (hb.adjacent c (hm ▸ hc') z hz)) hlt

/-- A bigon keeps the value. -/
theorem value_comap_bigon [Finite X] (h : Hopf.IsTriplet P Q R) (hSA : Hopf.IsInvolutory k A)
    (hSB : Hopf.IsInvolutory k B) (hSC : Hopf.IsInvolutory k C) {M : Marking col X}
    {p : X → Prop} {x y : X} (hb : M.IsBigon x y) (hp : ∀ z, p z ↔ z ≠ x ∧ z ≠ y) :
    (M.comap (Subtype.val : {z // p z} → X) Subtype.val_injective).value P Q R ΛA ΛB ΛC =
      M.value P Q R ΛA ΛB ΛC := by
  rcases (by decide : ∀ m : Fin 3, m = 0 ∨ m = 1 ∨ m = 2) (M.miss x) with hm | hm | hm
  · have hm' : M.shift.miss x = 2 := by
      simp only [Marking.shift, hm]
      decide
    have e := hb.shift.value_comap_two Q R P ΛB ΛC ΛA h.isDoubletPairing_snd hSB hp hm'
    refine Eq.trans (Eq.trans ?_ e) (value_shift P Q R ΛA ΛB ΛC M)
    exact (value_shift P Q R ΛA ΛB ΛC _).symm
  · have hm' : M.shift.shift.miss x = 2 := by
      simp only [Marking.shift, hm]
      decide
    have e := hb.shift.shift.value_comap_two R P Q ΛC ΛA ΛB h.isDoubletPairing_trd hSC hp hm'
    refine Eq.trans (Eq.trans ?_ e)
      ((value_shift Q R P ΛB ΛC ΛA M.shift).trans (value_shift P Q R ΛA ΛB ΛC M))
    exact (value_shift P Q R ΛA ΛB ΛC _).symm.trans (value_shift Q R P ΛB ΛC ΛA _).symm
  · exact hb.value_comap_two P Q R ΛA ΛB ΛC h.isDoubletPairing_fst hSA hp hm

/-- Reversing a curve of the first colour keeps the value. -/
theorem value_flip_zero [Finite X] (hR : Hopf.IsDoubletPairing R) (hSA : Hopf.IsInvolutory k A)
    (hSC : Hopf.IsInvolutory k C) (hA : antipode k ΛA = ΛA) (M : Marking col X) {i : I}
    (hi : col i = 0) : (M.flip i).value P Q R ΛA ΛB ΛC = M.value P Q R ΛA ΛB ΛC := by
  classical
  have := Fintype.ofFinite X
  let _ := Fintype.ofFinite I
  let e : ∀ c, Fin (Fintype.card {i // col i = c}) ≃ {i // col i = c} := fun c =>
    (Fintype.equivFin _).symm
  rw [value_eq_toCode P Q R ΛA ΛB ΛC M e, value_eq_toCode P Q R ΛA ΛB ΛC (M.flip i) e]
  have hoff : ∀ (c : Fin 3) j, c ≠ 0 → (M.flip i).curveList (e c j).1 = M.curveList (e c j).1 :=
    fun c j hc => by rw [curveList_flip, if_neg fun h => hc ((e c j).2.symm.trans ((congrArg col h).trans hi))]
  let i₀ := (e 0).symm ⟨i, hi⟩
  have hi₀ : (e 0 i₀).1 = i := by simp [i₀]
  have hmem : ∀ s, s ∈ (M.toCode e).curveA i₀ ↔ M.On (forget s) i := fun s =>
    (mem_curveWord (show (2 : Fin 3) ≠ 1 by decide) (by rw [hi₀, hi]; decide)
      (by rw [hi₀, hi]; decide)).trans (by rw [hi₀])
  refine TripleCode.value_reverse P Q R ΛA ΛB ΛC hR hSA hSC hA (M.toCode e) ((M.flip i).toCode e)
    (M.isSimple_toCode e) ((M.flip i).isSimple_toCode e) i₀ ?_ (fun j hj => ?_)
    (funext fun j => ?_) (funext fun j => ?_) (funext fun x => ?_) (fun x hx => ?_)
    (fun x hx => ?_) (fun x hx => ?_) fun x hx => ?_
  · simp only [toCode, curveWord, curveList_flip, hi₀, if_true, List.filterMap_reverse]
    rfl
  · simp only [toCode, curveWord, curveList_flip]
    rw [if_neg fun h => hj ((e 0).eq_symm_apply.2 (Subtype.ext h))]
    rfl
  · simp only [toCode, curveWord, hoff 1 j (by decide)]
    rfl
  · simp only [toCode, curveWord, hoff 2 j (by decide)]
    rfl
  · refine if_neg fun h => ?_
    exact h.1 (hi.trans x.2.symm)
  · exact if_pos ((hmem _).1 hx)
  · exact if_neg fun h => hx ((hmem _).2 h)
  · exact if_pos ((hmem _).1 hx)
  · exact if_neg fun h => hx ((hmem _).2 h)

/-- Reversing a curve keeps the value. -/
theorem value_flip [Finite X] (h : Hopf.IsTriplet P Q R) (hSA : Hopf.IsInvolutory k A)
    (hSB : Hopf.IsInvolutory k B) (hSC : Hopf.IsInvolutory k C) (hA : antipode k ΛA = ΛA)
    (hB : antipode k ΛB = ΛB) (hC : antipode k ΛC = ΛC) (M : Marking col X) (i : I) :
    (M.flip i).value P Q R ΛA ΛB ΛC = M.value P Q R ΛA ΛB ΛC := by
  classical
  rcases (by decide : ∀ m : Fin 3, m = 0 ∨ m = 1 ∨ m = 2) (col i) with hc | hc | hc
  · exact value_flip_zero P Q R ΛA ΛB ΛC h.isDoubletPairing_trd hSA hSC hA M hc
  · rw [← value_shift P Q R ΛA ΛB ΛC (M.flip i)]
    have e : (M.flip i).shift.value Q R P ΛB ΛC ΛA = (M.shift.flip i).value Q R P ΛB ΛC ΛA := by
      refine value_eq_of_curveList Q R P ΛB ΛC ΛA (Equiv.refl _) (fun _ => rfl) (Equiv.refl _)
        (fun _ => rfl) (fun x => ?_) fun j => ?_
      · simp only [Equiv.refl_apply, shift, flip]
        exact if_congr on_shift.symm rfl rfl
      · simp only [Equiv.refl_apply, Equiv.coe_refl, List.map_id, curveList_shift, curveList_flip]
    rw [e, value_flip_zero Q R P ΛB ΛC ΛA h.isDoubletPairing_fst hSB hSA hB M.shift
      (by simp [hc]), value_shift]
  · rw [← value_shift P Q R ΛA ΛB ΛC (M.flip i), ← value_shift Q R P ΛB ΛC ΛA (M.flip i).shift]
    have e : (M.flip i).shift.shift.value R P Q ΛC ΛA ΛB =
        (M.shift.shift.flip i).value R P Q ΛC ΛA ΛB := by
      refine value_eq_of_curveList R P Q ΛC ΛA ΛB (Equiv.refl _) (fun _ => rfl) (Equiv.refl _)
        (fun _ => rfl) (fun x => ?_) fun j => ?_
      · simp only [Equiv.refl_apply, shift, flip]
        exact if_congr ((on_shift (M := M.shift)).trans on_shift).symm rfl rfl
      · simp only [Equiv.refl_apply, Equiv.coe_refl, List.map_id, curveList_shift, curveList_flip]
    rw [e, value_flip_zero R P Q ΛC ΛA ΛB h.isDoubletPairing_snd hSC hSB hC M.shift.shift
      (by simp [hc]), value_shift, value_shift]

/-- Reversing several curves keeps the value. -/
theorem value_reversal [Finite X] (h : Hopf.IsTriplet P Q R) (hSA : Hopf.IsInvolutory k A)
    (hSB : Hopf.IsInvolutory k B) (hSC : Hopf.IsInvolutory k C) (hA : antipode k ΛA = ΛA)
    (hB : antipode k ΛB = ΛB) (hC : antipode k ΛC = ΛC) {M N : Marking col X} {R' : I → Bool}
    (hR : M.IsReversal N R') : N.value P Q R ΛA ΛB ΛC = M.value P Q R ΛA ΛB ΛC := by
  classical
  have := Fintype.ofFinite I
  have key : ∀ s : Finset I, ∃ M' : Marking col X, M'.miss = M.miss ∧ M'.curve = M.curve ∧
      (∀ x, M'.sign x = M.reversalSign (fun i => decide (i ∈ s)) x * M.sign x) ∧
      (∀ i, M'.curveList i = if i ∈ s then (M.curveList i).reverse else M.curveList i) ∧
      M'.value P Q R ΛA ΛB ΛC = M.value P Q R ΛA ΛB ΛC := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      exact ⟨M, rfl, rfl, fun x => by simp [reversalSign], fun i => by simp, rfl⟩
    | insert a s ha ih =>
      obtain ⟨M', hm, hc, hs, hl, hv⟩ := ih
      refine ⟨M'.flip a, hm, hc, fun x => ?_, fun i => ?_,
        (value_flip P Q R ΛA ΛB ΛC h hSA hSB hSC hA hB hC M' a).trans hv⟩
      · have hon : M'.On x a ↔ M.On x a := by simp only [On, hm, hc]
        have hne : ∀ d : Fin 3, d ≠ 0 → M.miss x + d ≠ M.miss x := fun d hd => by simpa using hd
        have h1 := M.col_curve x _ (hne 1 (by decide))
        have h2 := M.col_curve x _ (hne 2 (by decide))
        have hiff : M.On x a ↔ M.curve x (M.miss x + 1) = a ∨ M.curve x (M.miss x + 2) = a := by
          constructor
          · intro hx
            rcases (by decide : ∀ m c : Fin 3, c ≠ m → c = m + 1 ∨ c = m + 2) (M.miss x) (col a)
              hx.1 with e | e
            · exact .inl (e ▸ hx.2)
            · exact .inr (e ▸ hx.2)
          · rintro (e | e)
            · exact e ▸ on_curve (hne 1 (by decide))
            · exact e ▸ on_curve (hne 2 (by decide))
        have hexcl : ¬(M.curve x (M.miss x + 1) = a ∧ M.curve x (M.miss x + 2) = a) := by
          rintro ⟨e₁, e₂⟩
          rw [e₁] at h1
          rw [e₂, h1] at h2
          exact absurd (add_left_cancel h2) (by decide)
        simp only [flip, hon, hs, reversalSign, Finset.mem_insert, Bool.decide_or]
        by_cases hx : M.On x a
        · rw [if_pos hx]
          rcases hiff.1 hx with e | e
          · have e' : M.curve x (M.miss x + 2) ≠ a := fun e' => hexcl ⟨e, e'⟩
            simp [e, e', ha]
          · have e' : M.curve x (M.miss x + 1) ≠ a := fun e' => hexcl ⟨e', e⟩
            simp [e, e', ha]
        · rw [if_neg hx]
          have e₁ : M.curve x (M.miss x + 1) ≠ a := fun e => hx (hiff.2 (.inl e))
          have e₂ : M.curve x (M.miss x + 2) ≠ a := fun e => hx (hiff.2 (.inr e))
          simp [e₁, e₂]
      · rw [curveList_flip, hl]
        by_cases e : i = a
        · subst e; simp [ha]
        · simp [e]
  obtain ⟨M', hm, hc, hs, hl, hv⟩ := key (Finset.univ.filter fun i => R' i = true)
  have hon : ∀ x i, N.On x i ↔ M.On x i := fun x i => hR.on_iff
  refine (value_eq_of_curveList P Q R ΛA ΛB ΛC (Equiv.refl _) (fun _ => rfl) (Equiv.refl _)
    (fun x => (congrFun hR.miss_eq x).trans (congrFun hm x).symm) (fun x => ?_) fun i => ?_).trans
    hv
  · rw [Equiv.refl_apply, hR.sign_eq, hs]
    simp [reversalSign]
  · simp only [Equiv.refl_apply, Equiv.coe_refl, List.map_id, hl, Finset.mem_filter,
      Finset.mem_univ, true_and]
    refine (eq_curveList ?_ fun x => ?_).symm
    · split_ifs with hi
      · refine List.pairwise_reverse.2 (pairwise_curveList.imp_of_mem fun ha hb hab => ?_)
        simpa [hi] using hR.pos_lt i _ _ (mem_curveList.1 ha) (mem_curveList.1 hb) hab
      · refine pairwise_curveList.imp_of_mem fun ha hb hab => ?_
        simpa [hi] using hR.pos_lt i _ _ (mem_curveList.1 ha) (mem_curveList.1 hb) hab
    · rw [hon, ← mem_curveList]
      split_ifs <;> simp

/-- A triangle move keeps the value. -/
theorem value_triangle [Finite X] (h : Hopf.IsTriplet P Q R) (hSA : Hopf.IsInvolutory k A)
    (hSB : Hopf.IsInvolutory k B) (hSC : Hopf.IsInvolutory k C) {M N : Marking col X}
    {p : Fin 3 → X} (ht : M.IsTriangle N p) :
    N.value P Q R ΛA ΛB ΛC = M.value P Q R ΛA ΛB ΛC := by
  classical
  obtain ⟨miss', curve', time', sign', hcol', hinj'⟩ := N
  obtain ⟨hmissc, hcc, hadj, ⟨δ, hδ⟩, hmiss, hsign, hcurve, htc, hkeep⟩ := ht
  dsimp only at hmiss hsign hcurve htc
  subst hmiss hsign
  set N : Marking col X := ⟨M.miss, curve', time', M.sign, hcol', hinj'⟩
  have hon : ∀ x i, N.On x i ↔ M.On x i := fun x i =>
    and_congr_right fun hc => by rw [show N.curve x (col i) = _ from hcurve x _ hc]
  have hne1 : ∀ k, k ≠ M.miss (p (k + 1)) := fun k => by simp [hmissc]
  have hne2 : ∀ k, k ≠ M.miss (p (k + 2)) := fun k => by simp [hmissc]
  -- the two lists of the curve of each colour
  have hsides : ∀ k, ∃ u v, M.curveList (M.curve (p (k + 1)) k) =
        u ++ ((if M.sign (p k) = δ then [p (k + 2), p (k + 1)] else [p (k + 1), p (k + 2)]) ++ v) ∧
      N.curveList (M.curve (p (k + 1)) k) =
        u ++ ((if M.sign (p k) = -δ then [p (k + 2), p (k + 1)] else [p (k + 1), p (k + 2)]) ++ v) := by
    intro k
    set i := M.curve (p (k + 1)) k with hi
    have hci : col i = k := M.col_curve _ _ (hne1 k)
    have ha : M.On (p (k + 1)) i := on_curve (hne1 k)
    have hb : M.On (p (k + 2)) i := by rw [hi, hcc]; exact on_curve (hne2 k)
    have hN : ∀ y, M.On y i → N.pos y i = time' y k := fun y _ => by simp [pos, N, hci]
    have hM : ∀ y, M.pos y i = M.time y k := fun y => by simp [pos, hci]
    have hneg : M.sign (p k) = -δ ↔ ¬M.sign (p k) = δ := by
      rcases Int.units_eq_one_or (M.sign (p k)) with e | e <;>
        rcases Int.units_eq_one_or δ with e' | e' <;> simp [e, e']
    have hkeep' : ∀ {a b : X}, (a = p (k + 1) ∧ b = p (k + 2)) ∨ (a = p (k + 2) ∧ b = p (k + 1)) →
        M.pos a i < M.pos b i → ∀ x y, M.On x i → M.On y i → M.pos x i < M.pos y i →
        ¬(x = a ∧ y = b) → N.pos x i < N.pos y i := by
      intro a b hab hlt x y hx hy hxy hne
      refine hkeep i x y hx hy hxy fun ⟨⟨m, hm⟩, m', hm'⟩ => ?_
      have hxm : m ≠ k := fun e => hx.1 (by rw [hm, e, hmissc, hci])
      have hym : m' ≠ k := fun e => hy.1 (by rw [hm', e, hmissc, hci])
      have hmm : m ≠ m' := fun e => by rw [hm, hm', e] at hxy; exact lt_irrefl _ hxy
      rcases (by decide : ∀ a b k : Fin 3, a ≠ k → b ≠ k → a ≠ b →
          (a = k + 1 ∧ b = k + 2) ∨ (a = k + 2 ∧ b = k + 1)) m m' k hxm hym hmm with
        ⟨e, e'⟩ | ⟨e, e'⟩ <;> rcases hab with ⟨ea, eb⟩ | ⟨ea, eb⟩ <;>
        subst e e' ea eb hm hm'
      · exact hne ⟨rfl, rfl⟩
      · exact lt_asymm hxy hlt
      · exact lt_asymm hxy hlt
      · exact hne ⟨rfl, rfl⟩
    have hnep : p (k + 1) ≠ p (k + 2) := fun e => by
      have := congrArg M.miss e
      simp [hmissc] at this
    by_cases hs : M.sign (p k) = δ
    · have hlt : M.pos (p (k + 2)) i < M.pos (p (k + 1)) i := by rw [hM, hM]; exact (hδ k).2 hs
      obtain ⟨u, v, huv⟩ := exists_split hb ha hlt fun z hz => And.symm (hadj k z hz)
      have hNlt : N.pos (p (k + 1)) i < N.pos (p (k + 2)) i := by
        rw [hN _ ha, hN _ hb]; exact (htc k).2 ((hδ k).2 hs)
      refine ⟨u, v, by rw [if_pos hs]; exact huv, ?_⟩
      rw [if_neg fun e => hneg.1 e hs]
      exact curveList_swap huv (fun x => hon x i) hNlt (hkeep' (.inr ⟨rfl, rfl⟩) hlt)
    · have hlt : M.pos (p (k + 1)) i < M.pos (p (k + 2)) i :=
        (lt_or_gt_of_ne fun e => hnep (ha.pos_inj hb e)).resolve_right
          fun e => hs ((hδ k).1 (by rwa [hM, hM] at e))
      obtain ⟨u, v, huv⟩ := exists_split ha hb hlt (hadj k)
      have hNlt : N.pos (p (k + 2)) i < N.pos (p (k + 1)) i :=
        (lt_or_gt_of_ne fun e => hnep
          (((hon _ i).2 hb).pos_inj ((hon _ i).2 ha) e).symm).resolve_right fun e => hs ((hδ k).1
            ((htc k).1 (by rwa [hN _ ha, hN _ hb] at e)))
      refine ⟨u, v, by rw [if_neg hs]; exact huv, ?_⟩
      rw [if_pos (hneg.2 hs)]
      exact curveList_swap huv (fun x => hon x i) hNlt (hkeep' (.inl ⟨rfl, rfl⟩) hlt)
  have hother : ∀ k i, col i = k → i ≠ M.curve (p (k + 1)) k → N.curveList i = M.curveList i := by
    intro k i hci hne
    refine (eq_curveList (pairwise_curveList.imp_of_mem fun {a b} ha hb hab => ?_)
      fun x => mem_curveList.trans (hon x i).symm).symm
    refine hkeep i a b (mem_curveList.1 ha) (mem_curveList.1 hb) hab fun hh => ?_
    obtain ⟨⟨m, hm⟩, -⟩ := hh
    have hx := mem_curveList.1 ha
    have hmk : m ≠ k := fun e => hx.1 (by rw [hm, e, hmissc, hci])
    rcases (by decide : ∀ a k : Fin 3, a ≠ k → a = k + 1 ∨ a = k + 2) m k hmk with e | e <;>
      apply hne <;> rw [← hx.2, hci, hm, e]
    exact (hcc k).symm
  have := Fintype.ofFinite X
  let _ := Fintype.ofFinite I
  let e : ∀ c, Fin (Fintype.card {i // col i = c}) ≃ {i // col i = c} := fun c =>
    (Fintype.equivFin _).symm
  rw [value_eq_toCode P Q R ΛA ΛB ΛC M e, value_eq_toCode P Q R ΛA ΛB ΛC N e]
  let iA := (e 0).symm ⟨M.curve (p 1) 0, M.col_curve _ _ (hne1 0)⟩
  let iB := (e 1).symm ⟨M.curve (p 2) 1, M.col_curve _ _ (hne1 1)⟩
  let iC := (e 2).symm ⟨M.curve (p 0) 2, M.col_curve _ _ (hne1 2)⟩
  have hiA : (e 0 iA).1 = M.curve (p 1) 0 := by simp [iA]
  have hiB : (e 1 iB).1 = M.curve (p 2) 1 := by simp [iB]
  have hiC : (e 2 iC).1 = M.curve (p 0) 2 := by simp [iC]
  obtain ⟨uA, vA, hAM, hAN⟩ := hsides 0
  obtain ⟨uB, vB, hBM, hBN⟩ := hsides 1
  obtain ⟨uC, vC, hCM, hCN⟩ := hsides 2
  have hp : ∀ k, M.miss (p k) = k := hmissc
  refine TripleCode.value_triangle ΛA ΛB ΛC h hSA hSB hSC (M.toCode e) (N.toCode e)
    (M.isSimple_toCode e) ⟨p 2, hp 2⟩ ⟨p 0, hp 0⟩ ⟨p 1, hp 1⟩ iA iB iC δ
    (uA := uA.filterMap (M.toPair 2 1)) (vA := vA.filterMap (M.toPair 2 1))
    (uB := uB.filterMap (M.toPair 2 0)) (vB := vB.filterMap (M.toPair 2 0))
    (uC := uC.filterMap (M.toPair 0 1)) (vC := vC.filterMap (M.toPair 0 1))
    ?_ ?_ ?_ ?_ ?_ ?_ (fun i hi => ?_) (fun i hi => ?_) (fun i hi => ?_) rfl rfl rfl
  · show M.curveWord 2 1 _ = _
    rw [curveWord, hiA, show M.curveList (M.curve (p 1) 0) = _ from hAM]
    simp only [toCode]
    split_ifs with hh <;> simp [hh, List.filterMap_append, toPair, hp]
  · show M.curveWord 2 0 _ = _
    rw [curveWord, hiB, show M.curveList (M.curve (p 2) 1) = _ from hBM]
    simp only [toCode]
    split_ifs with hh <;> simp [hh, List.filterMap_append, toPair, hp]
  · show M.curveWord 0 1 _ = _
    rw [curveWord, hiC, show M.curveList (M.curve (p 0) 2) = _ from hCM]
    simp only [toCode]
    split_ifs with hh <;> simp [hh, List.filterMap_append, toPair, hp]
  · show N.curveWord 2 1 _ = _
    rw [curveWord, hiA, show N.curveList (M.curve (p 1) 0) = _ from hAN]
    simp only [toCode]
    split_ifs with hh <;> simp [hh, List.filterMap_append, toPair, hp, N] <;> rfl
  · show N.curveWord 2 0 _ = _
    rw [curveWord, hiB, show N.curveList (M.curve (p 2) 1) = _ from hBN]
    simp only [toCode]
    split_ifs with hh <;> simp [hh, List.filterMap_append, toPair, hp, N] <;> rfl
  · show N.curveWord 0 1 _ = _
    rw [curveWord, hiC, show N.curveList (M.curve (p 0) 2) = _ from hCN]
    simp only [toCode]
    split_ifs with hh <;> simp [hh, List.filterMap_append, toPair, hp, N] <;> rfl
  · simp only [toCode, curveWord]
    rw [hother 0 _ (e 0 i).2 fun hh => hi ((e 0).eq_symm_apply.2 (Subtype.ext hh))]
    rfl
  · simp only [toCode, curveWord]
    rw [hother 1 _ (e 1 i).2 fun hh => hi ((e 1).eq_symm_apply.2 (Subtype.ext hh))]
    rfl
  · simp only [toCode, curveWord]
    rw [hother 2 _ (e 2 i).2 fun hh => hi ((e 2).eq_symm_apply.2 (Subtype.ext hh))]
    rfl

omit [Finite I] in
/-- Related markings have finitely many crossings together. -/
theorem Related.finite_iff {M : Marking col X} {N : Marking col Y} (h : M.Related N) :
    Finite X ↔ Finite Y := by
  induction h with
  | equiv e _ => exact e.finite_iff
  | base => exact Iff.rfl
  | reversal => exact Iff.rfl
  | @bigon X M x y _ =>
    refine ⟨fun _ => inferInstance, fun hf => ?_⟩
    refine Set.finite_univ_iff.1 (((Set.finite_coe_iff.1
      (show Finite {z | z ≠ x ∧ z ≠ y} from hf)).union (Set.toFinite {x, y})).subset fun z _ => ?_)
    by_cases hz : z ≠ x ∧ z ≠ y
    · exact .inl hz
    · exact .inr (by simpa [or_iff_not_imp_left] using hz)
  | triangle => exact Iff.rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih ih' => exact ih.trans ih'

/-- Related markings have one value. -/
theorem Related.value_eq (h : Hopf.IsTriplet P Q R) (hSA : Hopf.IsInvolutory k A)
    (hSB : Hopf.IsInvolutory k B) (hSC : Hopf.IsInvolutory k C) (hA : IsCotrace k ΛA)
    (hB : IsCotrace k ΛB) (hC : IsCotrace k ΛC) {M : Marking col X} {N : Marking col Y}
    (hr : M.Related N) [Finite X] [Finite Y] :
    N.value P Q R ΛA ΛB ΛC = M.value P Q R ΛA ΛB ΛC := by
  revert ‹Finite X› ‹Finite Y›
  induction hr with
  | equiv e he =>
    intro _ _
    exact value_eq_of_equiv P Q R ΛA ΛB ΛC (Equiv.refl _) (fun _ => rfl) e he.miss_eq he.sign_eq
      he.curve_eq he.pos_lt
  | base hM hN hmiss hsign hcurve htime =>
    intro _ _
    exact value_base P Q R ΛA ΛB ΛC hA hB hC hM hN hmiss hsign hcurve htime
  | reversal R' hR =>
    intro _ _
    exact value_reversal P Q R ΛA ΛB ΛC h hSA hSB hSC hA.antipode_eq hB.antipode_eq hC.antipode_eq
      hR
  | bigon hb =>
    intro _ _
    exact value_comap_bigon P Q R ΛA ΛB ΛC h hSA hSB hSC hb fun _ => Iff.rfl
  | triangle p ht =>
    intro _ _
    exact value_triangle P Q R ΛA ΛB ΛC h hSA hSB hSC ht
  | symm _ ih =>
    intro _ _
    exact ih.symm
  | trans h₁ _ ih ih' =>
    intro _ _
    have := h₁.finite_iff.1 ‹_›
    exact ih'.trans ih

end Marking

end HandleCalculus

end
