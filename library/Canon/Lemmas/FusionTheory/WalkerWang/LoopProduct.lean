import Canon.Lemmas.FusionTheory.WalkerWang.VisitSlots

/-!
# The product of two strings on one loop

If at every visit two strings with labels `s` and `t`, one after the other, are a sum over the
channels of `s` and `t` of one string, in junctions changed by unitary matrices that are inverse
to each other at the two ends of each edge, then `B_p^s B_p^t` is the sum of the `B_p^u` with the
fusion multiplicities as coefficients.

## Main results

* `FusionTheory.walkerWangLoopOp_mul_of_fuse`
-/

-- the sums over local configurations need a larger search for instances
set_option synthInstance.maxSize 1024

namespace FusionTheory

open CombinatorialMapB

universe u

variable {M D : Type u} [Fintype M] [DecidableEq M] {V E F : Type*}
  [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {T : FusionTheory M} {Γ : CombinatorialMapB D V E F}
  {b : {dir : E → D // Γ.IsBranching dir}} {P : Type*} {L : Γ.PlaquetteSystem P}

variable (Γ) in
/-- Fusing at the slots of two strings `s`, `t` along the edges `S`: `Φ` from a channel and a
junction to two junctions, one where there are none. -/
def fuseSlot (S : Finset E) (s t : M)
    (Φ : D → (Σ u, T.V s t u) × (Σ a b c, T.V a b c) →
      (Σ a b c, T.V a b c) × (Σ a b c, T.V a b c) → ℂ) (d : D) :
    Option ((Σ u, T.V s t u) × (Σ a b c, T.V a b c)) →
      Option (Σ a b c, T.V a b c) × Option (Σ a b c, T.V a b c) → ℂ
  | none, (none, none) => 1
  | some il, (some j, some k) =>
      if Γ.edge d ∈ S ∧ il.2.1 = il.1.1 then Φ d il (j, k) else 0
  | _, _ => 0

omit [DecidableEq D] [Fintype V] [DecidableEq V] [Fintype E] in
/-- The diagonal of the contraction of two fusings. -/
theorem sum_fuseSlot_mul {S : Finset E} {s t : M}
    {Φ : D → (Σ u, T.V s t u) × (Σ a b c, T.V a b c) →
      (Σ a b c, T.V a b c) × (Σ a b c, T.V a b c) → ℂ} {e : E} {d d' : D}
    (hd : Γ.edge d = e) (hd' : Γ.edge d' = e)
    (hΦ : e ∈ S → ∀ il il', il.2.1 = il.1.1 → il'.2.1 = il'.1.1 →
      ∑ jk, Φ d il jk * Φ d' il' jk = if il = il' then 1 else 0)
    (y y' : Option ((Σ u, T.V s t u) × (Σ a b c, T.V a b c))) :
    ∑ x, fuseSlot Γ S s t Φ d y x * fuseSlot Γ S s t Φ d' y' x =
      if y = y' then Option.elim y (1 : ℂ) (fun il => if e ∈ S ∧ il.2.1 = il.1.1 then 1 else 0)
      else 0 := by
  simp only [Fintype.sum_prod_type, Fintype.sum_option]
  rcases y with _ | il <;> rcases y' with _ | il'
  · simp [fuseSlot]
  · simp [fuseSlot]
  · simp [fuseSlot]
  · simp only [fuseSlot, hd, hd', mul_zero, zero_add, Finset.sum_const_zero, Option.some.injEq,
      Option.elim]
    by_cases h : e ∈ S ∧ il.2.1 = il.1.1
    · by_cases h' : e ∈ S ∧ il'.2.1 = il'.1.1
      · simp only [if_pos h, if_pos h', ← hΦ h.1 il il' h.2 h'.2, Fintype.sum_prod_type]
      · rw [if_neg (c := il = il') fun e' => h' (e' ▸ h)]
        simp [if_neg h']
    · simp [if_neg h]

omit [DecidableEq D] [Fintype V] [DecidableEq V] [Fintype E] in
/-- Where there is no string there are no junctions. -/
theorem fuseSlot_none (S : Finset E) (s t : M)
    (Φ : D → (Σ u, T.V s t u) × (Σ a b c, T.V a b c) →
      (Σ a b c, T.V a b c) × (Σ a b c, T.V a b c) → ℂ) (d : D)
    (x : Option (Σ a b c, T.V a b c) × Option (Σ a b c, T.V a b c)) :
    fuseSlot Γ S s t Φ d none x = if x = (none, none) then 1 else 0 := by
  rcases x with ⟨_ | _, _ | _⟩ <;> rfl

omit [DecidableEq D] [Fintype V] [DecidableEq V] [Fintype E] in
/-- A fused string gives two junctions. -/
theorem exists_of_fuseSlot_some_ne_zero {S : Finset E} {s t : M}
    {Φ : D → (Σ u, T.V s t u) × (Σ a b c, T.V a b c) →
      (Σ a b c, T.V a b c) × (Σ a b c, T.V a b c) → ℂ} {d : D}
    {il : (Σ u, T.V s t u) × (Σ a b c, T.V a b c)}
    {x : Option (Σ a b c, T.V a b c) × Option (Σ a b c, T.V a b c)}
    (h : fuseSlot Γ S s t Φ d (some il) x ≠ 0) : ∃ j k, x = (some j, some k) := by
  rcases x with ⟨_ | j, _ | k⟩
  case some.some => exact ⟨j, k, rfl⟩
  all_goals exact absurd rfl h

variable (T B Γ b L) in
/-- The local tensor of the sum over channels of one string: at a vertex of the loop one channel
for all its junctions. -/
noncomputable def channelTensor (B : T.Braiding) (p : P) (s t : M) (v : V)
    (ℓ' ℓ : T.LocalConfig Γ v)
    (g : {d // Γ.vert d = v} → Option ((Σ u, T.V s t u) × (Σ a b c, T.V a b c))) : ℂ :=
  if v ∈ plaquetteVertices Γ L p then
    ∑ i : Σ u, T.V s t u, ∑ l : {d // Γ.vert d = v} → Option (Σ a b c, T.V a b c),
      if g = fun d => (l d).map (Prod.mk i) then T.loopTensor B Γ b L p i.1 v ℓ' ℓ l else 0
  else if ℓ' = ℓ ∧ ∀ d, g d = none then 1 else 0

variable (hΓ : Γ.IsTrivalent)
include hΓ

omit [Fintype E] [DecidableEq E] in
/-- The slots of a non-zero channel tensor have one channel, at a vertex of the loop with a
junction at the entry. -/
theorem exists_channel_of_ne_zero {B : T.Braiding} {p : P} {s t : M}
    {x : Γ.SidePoint L.mid L.corner} (hx : x ∈ L.loop p) (hx0 : x.2.1 = false)
    {ℓ' ℓ : T.LocalConfig Γ (Γ.vert x.1)}
    {g : {d // Γ.vert d = Γ.vert x.1} → Option ((Σ u, T.V s t u) × (Σ a b c, T.V a b c))}
    (h : channelTensor T Γ b L B p s t _ ℓ' ℓ g ≠ 0) :
    ∃ i l, (∀ d, g d = (l d).map (Prod.mk i)) ∧ (l ⟨x.1, rfl⟩).isSome ∧
      (l ⟨(L.exitPoint x).1, L.vert_exitPoint hx0⟩).isSome ∧
        T.loopTensor B Γ b L p i.1 _ ℓ' ℓ l ≠ 0 := by
  have hv : Γ.vert x.1 ∈ plaquetteVertices Γ L p :=
    List.mem_toFinset.2 (List.mem_map.2 ⟨x, hx, rfl⟩)
  rw [channelTensor, if_pos hv] at h
  obtain ⟨i, -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨l, -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  split_ifs at h with hg
  · have h' := h
    rw [loopTensor_eq_visitTensor hΓ hx hx0, visitTensor] at h'
    obtain ⟨y', -, h'⟩ := Finset.exists_ne_zero_of_sum_ne_zero h'
    obtain ⟨y, -, h'⟩ := Finset.exists_ne_zero_of_sum_ne_zero h'
    obtain ⟨j', -, h'⟩ := Finset.exists_ne_zero_of_sum_ne_zero h'
    obtain ⟨j, -, h'⟩ := Finset.exists_ne_zero_of_sum_ne_zero h'
    split_ifs at h' with hc
    · refine ⟨i, l, congrFun hg, ?_, ?_, h⟩
      · simp [hc.2.2 ⟨x.1, rfl⟩, visitBond]
      · have hne := (L.dart_ne_exitPoint_dart hx hx hx0 hx0).symm
        simp [hc.2.2 ⟨(L.exitPoint x).1, L.vert_exitPoint hx0⟩, visitBond, hne]
    · exact absurd rfl h'
  · exact absurd rfl h

omit [Fintype E] [DecidableEq E] in
/-- The channel tensor at slots of the channel `i` is the tensor of that string. -/
theorem channelTensor_map {B : T.Braiding} {p : P} {s t : M} (i : Σ u, T.V s t u) (v : V)
    (ℓ' ℓ : T.LocalConfig Γ v) (l : {d // Γ.vert d = v} → Option (Σ a b c, T.V a b c))
    (h : T.loopTensor B Γ b L p i.1 v ℓ' ℓ l ≠ 0) :
    channelTensor T Γ b L B p s t v ℓ' ℓ (fun d => (l d).map (Prod.mk i)) =
      T.loopTensor B Γ b L p i.1 v ℓ' ℓ l := by
  by_cases hv : v ∈ plaquetteVertices Γ L p
  · obtain ⟨k, ⟨hk, rfl⟩, -⟩ := existsUnique_visit hΓ hv
    obtain ⟨d, hd⟩ : ∃ d, (l d).isSome := by
      have h' := h
      rw [loopTensor_eq_visitTensor hΓ (L.entryPoint_mem_loop p k) (L.entryPoint_side p k),
        visitTensor] at h'
      obtain ⟨y', -, h'⟩ := Finset.exists_ne_zero_of_sum_ne_zero h'
      obtain ⟨y, -, h'⟩ := Finset.exists_ne_zero_of_sum_ne_zero h'
      obtain ⟨j', -, h'⟩ := Finset.exists_ne_zero_of_sum_ne_zero h'
      obtain ⟨j, -, h'⟩ := Finset.exists_ne_zero_of_sum_ne_zero h'
      split_ifs at h' with hc
      · exact ⟨⟨_, rfl⟩, by simp [hc.2.2 ⟨(L.entryPoint p k).1, rfl⟩, visitBond]⟩
      · exact absurd rfl h'
    obtain ⟨j, hj⟩ := Option.isSome_iff_exists.1 hd
    rw [channelTensor, if_pos hv, Finset.sum_eq_single i, Finset.sum_eq_single l]
    · exact if_pos rfl
    · refine fun l' _ hne => if_neg fun he => hne (funext fun d' => ?_)
      exact (Option.map_injective (fun _ _ e => (Prod.mk.inj e).2) (congrFun he d')).symm
    · simp
    · refine fun i' _ hne => Finset.sum_eq_zero fun l' _ => if_neg fun he => hne ?_
      have := congrFun he d
      rw [hj] at this
      rcases hl : l' d with _ | j'
      · simp [hl] at this
      · rw [hl] at this
        exact (Prod.mk.inj (Option.some.inj this)).1.symm
    · simp
  · rw [channelTensor, loopTensor, if_neg hv, if_neg hv]
    exact if_congr (and_congr Iff.rfl (forall_congr' fun d => Option.map_eq_none_iff)) rfl rfl

/-- The network of the channel tensors is the sum of the strings over the channels. -/
theorem tensorNetwork_channelTensor {B : T.Braiding} (p : P) (s t : M) :
    tensorNetwork Γ b (channelTensor T Γ b L B p s t) =
      ∑ u, (Fintype.card (T.V s t u) : ℂ) • T.walkerWangLoopOp B Γ b L p u := by
  have hsum : ∑ u, (Fintype.card (T.V s t u) : ℂ) • T.walkerWangLoopOp B Γ b L p u =
      ∑ i : Σ u, T.V s t u, T.walkerWangLoopOp B Γ b L p i.1 := by
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun u _ => ?_
    dsimp only
    rw [Finset.sum_const, Finset.card_univ]
    exact Nat.cast_smul_eq_nsmul ℂ _ (T.walkerWangLoopOp B Γ b L p u)
  rw [hsum]
  simp only [walkerWangLoopOp_eq_tensorNetwork hΓ, tensorNetwork, ← map_sum]
  congr 1
  ext c' c
  simp only [Matrix.sum_apply, Matrix.of_apply]
  rw [← Fintype.sum_prod_type']
  symm
  refine Finset.sum_bij_ne_zero
    (fun ig _ _ => fun e => (ig.2 e).map (Prod.mk ig.1)) (fun _ _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · rintro ⟨i, g⟩ _ hg ⟨i', g'⟩ _ hg' h
    obtain ⟨n, hn⟩ : ∃ n, L.visitCount p = n + 1 :=
      ⟨_, (Nat.succ_pred_eq_of_pos (L.visitCount_pos p)).symm⟩
    obtain ⟨j, hj⟩ := Option.isSome_iff_exists.1
      ((bonds_of_prod_loopTensor_ne_zero hΓ hn hg).1 0)
    obtain ⟨j', hj'⟩ := Option.isSome_iff_exists.1
      ((bonds_of_prod_loopTensor_ne_zero hΓ hn hg').1 0)
    have h0 := congrFun h (Γ.edge (L.entryPoint p ((0 : Fin (n + 1)) : ℕ)).1)
    dsimp only at h0 hj hj' ⊢
    rw [hj, hj'] at h0
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h0
    obtain rfl := h0.1
    exact Prod.ext rfl (funext fun e =>
      Option.map_injective (fun _ _ e => (Prod.mk.inj e).2) (congrFun h e))
  · intro G _ hG
    obtain ⟨n, hn⟩ : ∃ n, L.visitCount p = n + 1 :=
      ⟨_, (Nat.succ_pred_eq_of_pos (L.visitCount_pos p)).symm⟩
    have hloc := fun v => Finset.prod_ne_zero_iff.1 hG v (Finset.mem_univ v)
    have hvis := fun k : Fin (n + 1) => exists_channel_of_ne_zero hΓ
      (L.entryPoint_mem_loop p k) (L.entryPoint_side p k) (hloc _)
    choose i l hl ha hz hne using hvis
    have hstep : ∀ k : Fin (n + 1), i (k + 1) = i k := by
      intro k
      obtain ⟨j, hj⟩ := Option.isSome_iff_exists.1 (hz k)
      obtain ⟨j', hj'⟩ := Option.isSome_iff_exists.1 (ha (k + 1))
      have e1 := hl k ⟨_, L.vert_exitPoint (L.entryPoint_side p k)⟩
      have e2 := hl (k + 1) ⟨(L.entryPoint p (k + 1 : Fin (n + 1))).1, rfl⟩
      simp only [hj, hj', Option.map_some, edge_exitPoint_entryPoint hn k] at e1 e2
      rw [e1] at e2
      exact (Prod.mk.inj (Option.some.inj e2)).1.symm
    have hconst : ∀ k, i k = i 0 := by
      intro k
      induction k using Fin.induction with
      | zero => rfl
      | succ k ih => rw [← Fin.coeSucc_eq_succ, hstep, ih]
    have hmap : (fun e => ((G e).map Prod.snd).map (Prod.mk (i 0))) = G := by
      funext e
      obtain ⟨d, rfl⟩ := Γ.edge_surjective e
      by_cases hv : Γ.vert d ∈ plaquetteVertices Γ L p
      · obtain ⟨k, ⟨hk, hkv⟩, -⟩ := existsUnique_visit hΓ hv
        have hd := hl ⟨k, hn ▸ hk⟩ ⟨d, hkv.symm⟩
        simp only at hd
        rw [hd, hconst ⟨k, hn ▸ hk⟩]
        cases l ⟨k, hn ▸ hk⟩ ⟨d, hkv.symm⟩ <;> rfl
      · have h := hloc (Γ.vert d)
        rw [channelTensor, if_neg hv] at h
        split_ifs at h with hc
        · rw [show G (Γ.edge d) = none from hc.2 ⟨d, rfl⟩]
          rfl
        · exact absurd rfl h
    refine ⟨(i 0, fun e => (G e).map Prod.snd), Finset.mem_univ _, ?_, hmap⟩
    refine Finset.prod_ne_zero_iff.2 fun v _ => ?_
    by_cases hv : v ∈ plaquetteVertices Γ L p
    · obtain ⟨k, ⟨hk, rfl⟩, -⟩ := existsUnique_visit hΓ hv
      have h := hne ⟨k, hn ▸ hk⟩
      rw [hconst ⟨k, hn ▸ hk⟩] at h
      convert h using 2
      funext d
      dsimp only
      rw [hl ⟨k, hn ▸ hk⟩ d]
      cases l ⟨k, hn ▸ hk⟩ d <;> rfl
    · have h := hloc v
      rw [channelTensor, if_neg hv] at h
      rw [loopTensor, if_neg hv]
      split_ifs at h with hc
      · rw [if_pos ⟨hc.1, fun d => by simp [show G (Γ.edge d.1) = none from hc.2 d]⟩]
        exact one_ne_zero
      · exact absurd rfl h
  · rintro ⟨i, g⟩ _ hg
    exact Finset.prod_congr rfl fun v _ => (channelTensor_map hΓ i v _ _ _
      (Finset.prod_ne_zero_iff.1 hg v (Finset.mem_univ v))).symm

omit [Fintype E] in
/-- At a visited vertex the product of the tensors of two strings comes from the channel tensor
by the fusings. -/
theorem mulTensor_loopTensor_eq_fuse {B : T.Braiding} {p : P} {s t : M}
    {Φ : D → (Σ u, T.V s t u) × (Σ a b c, T.V a b c) →
      (Σ a b c, T.V a b c) × (Σ a b c, T.V a b c) → ℂ}
    {x : Γ.SidePoint L.mid L.corner} (hx : x ∈ L.loop p) (hx0 : x.2.1 = false)
    (hfuse : ∀ y'' y j' j k' k : Σ a b c, T.V a b c,
      ∑ y', T.visitMatrix B Γ b L s x (y'', j') (y', j) *
          T.visitMatrix B Γ b L t x (y', k') (y, k) =
        ∑ i : Σ u, T.V s t u, ∑ l', ∑ l, Φ (L.exitPoint x).1 (i, l') (j', k') *
          Φ x.1 (i, l) (j, k) * T.visitMatrix B Γ b L i.1 x (y'', l') (y, l))
    (ℓ' ℓ : T.LocalConfig Γ (Γ.vert x.1))
    (X : {d // Γ.vert d = Γ.vert x.1} →
      Option (Σ a b c, T.V a b c) × Option (Σ a b c, T.V a b c)) :
    mulTensor Γ (T.loopTensor B Γ b L p s) (T.loopTensor B Γ b L p t) _ ℓ' ℓ X =
      ∑ Y, channelTensor T Γ b L B p s t _ ℓ' ℓ Y *
        ∏ d, fuseSlot Γ (loopEdges Γ L p) s t Φ d.1 (Y d) (X d) := by
  have hv : Γ.vert x.1 ∈ plaquetteVertices Γ L p :=
    List.mem_toFinset.2 (List.mem_map.2 ⟨x, hx, rfl⟩)
  obtain ⟨w, hwv, hwa, hwz, hw⟩ := exists_third_dart hΓ hx hx0
  have hR : ∑ Y, channelTensor T Γ b L B p s t _ ℓ' ℓ Y *
        ∏ d, fuseSlot Γ (loopEdges Γ L p) s t Φ d.1 (Y d) (X d) =
      ∑ y'', ∑ y, if stateConfig Γ b.1 _ y'' = ℓ' ∧ stateConfig Γ b.1 _ y = ℓ then
        ∑ i : Σ u, T.V s t u, ∑ l', ∑ l, T.visitMatrix B Γ b L i.1 x (y'', l') (y, l) *
          ∏ d, fuseSlot Γ (loopEdges Γ L p) s t Φ d.1
            ((T.visitBond Γ L x l' l d.1).map (Prod.mk i)) (X d)
      else 0 := by
    simp only [channelTensor, if_pos hv, Finset.sum_mul, ite_mul, zero_mul]
    rw [Finset.sum_comm]
    refine (Finset.sum_congr rfl fun i _ => ?_).trans ?_ (b := ∑ i : Σ u, T.V s t u,
      ∑ l, T.loopTensor B Γ b L p i.1 _ ℓ' ℓ l *
        ∏ d, fuseSlot Γ (loopEdges Γ L p) s t Φ d.1 ((l d).map (Prod.mk i)) (X d))
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Finset.sum_ite_eq' Finset.univ, if_pos (Finset.mem_univ _)]
    · simp only [loopTensor_eq_visitTensor hΓ hx hx0, sum_visitTensor_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y'' _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      split_ifs <;> simp
  rw [hR]
  simp only [mulTensor, loopTensor_eq_visitTensor hΓ hx hx0,
    visitTensor_eq_slotEntry hx hx0 hwv hwa hwz hw, sum_stateConfig_mul_stateConfig hΓ]
  refine Finset.sum_congr rfl fun y'' _ => Finset.sum_congr rfl fun y _ =>
    if_congr Iff.rfl ?_ rfl
  have hza : (L.exitPoint x).1 ≠ x.1 := (L.dart_ne_exitPoint_dart hx hx hx0 hx0).symm
  have hprod : ∀ (i : Σ u, T.V s t u) l' l, (∏ d : {d // Γ.vert d = Γ.vert x.1},
      fuseSlot Γ (loopEdges Γ L p) s t Φ d.1
        ((T.visitBond Γ L x l' l d.1).map (Prod.mk i)) (X d)) =
      fuseSlot Γ (loopEdges Γ L p) s t Φ x.1 (some (i, l)) (X ⟨x.1, rfl⟩) *
        fuseSlot Γ (loopEdges Γ L p) s t Φ (L.exitPoint x).1 (some (i, l'))
          (X ⟨_, L.vert_exitPoint hx0⟩) *
        fuseSlot Γ (loopEdges Γ L p) s t Φ w none (X ⟨w, hwv⟩) := by
    intro i l' l
    rw [prod_darts_eq_mul_three (a := ⟨x.1, rfl⟩) (z := ⟨_, L.vert_exitPoint hx0⟩)
      (w := ⟨w, hwv⟩) (fun ⟨d, hd⟩ => by simpa using hw d hd)
      (fun e => hza (congrArg Subtype.val e).symm) (fun e => hwa (congrArg Subtype.val e).symm)
      (fun e => hwz (congrArg Subtype.val e).symm)]
    simp [visitBond, hza, hwa, hwz]
  simp only [hprod]
  by_cases hpat : ∃ j' j k' k, X ⟨x.1, rfl⟩ = (some j, some k) ∧
      X ⟨_, L.vert_exitPoint hx0⟩ = (some j', some k') ∧ X ⟨w, hwv⟩ = (none, none)
  · obtain ⟨j', j, k', k, ha, hz, ho⟩ := hpat
    simp only [ha, hz, ho, slotEntry, fuseSlot, mul_one]
    simp only [← L.edge_nextEntry hx0, edge_mem_loopEdges hx hx0,
      edge_mem_loopEdges (L.nextEntry_mem_loop hx) (L.visitLength_spec hx0).2, true_and]
    refine (hfuse y'' y j' j k' k).trans (Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun l' _ => Finset.sum_congr rfl fun l _ => ?_)
    by_cases h : l'.1 = i.1 ∧ l.1 = i.1
    · rw [if_pos h.1, if_pos h.2]
      ring
    · rw [show T.visitMatrix B Γ b L i.1 x (y'', l') (y, l) = 0 from by_contra fun hK =>
        h ⟨(stateLabel_of_visitMatrix_ne_zero L hΓ hx hx0 hK).2.1.1,
          (stateLabel_of_visitMatrix_ne_zero L hΓ hx hx0 hK).1.1⟩, zero_mul, mul_zero]
  · rw [Finset.sum_eq_zero, Finset.sum_eq_zero]
    · refine fun i _ => Finset.sum_eq_zero fun l' _ => Finset.sum_eq_zero fun l _ =>
        by_contra fun hne => hpat ?_
      have hne := right_ne_zero_of_mul hne
      obtain ⟨j', k', hz⟩ :=
        exists_of_fuseSlot_some_ne_zero (right_ne_zero_of_mul (left_ne_zero_of_mul hne))
      obtain ⟨j, k, ha⟩ :=
        exists_of_fuseSlot_some_ne_zero (left_ne_zero_of_mul (left_ne_zero_of_mul hne))
      have ho := right_ne_zero_of_mul hne
      rw [fuseSlot_none] at ho
      exact ⟨j', j, k', k, ha, hz, by_contra fun h => ho (if_neg h)⟩
    · refine fun y₁ _ => by_contra fun hne => hpat ?_
      obtain ⟨j, j', a1, z1, o1⟩ := exists_of_slotEntry_ne_zero (left_ne_zero_of_mul hne)
      obtain ⟨k, k', a2, z2, o2⟩ := exists_of_slotEntry_ne_zero (right_ne_zero_of_mul hne)
      exact ⟨j', j, k', k, Prod.ext a1 a2, Prod.ext z1 z2, Prod.ext o1 o2⟩

/-- **The product of two strings on one loop.** -/
theorem walkerWangLoopOp_mul_of_fuse {B : T.Braiding} (hdual : ∀ a, T.dual (T.dual a) = a)
    (p : P) (s t : M)
    (Φ : D → (Σ u, T.V s t u) × (Σ a b c, T.V a b c) →
      (Σ a b c, T.V a b c) × (Σ a b c, T.V a b c) → ℂ)
    (hΦ : ∀ x ∈ L.loop p, x.2.1 = false → ∀ il il', il.2.1 = il.1.1 → il'.2.1 = il'.1.1 →
      ∑ jk, Φ x.1 il jk * Φ (Γ.flip x.1) il' jk = if il = il' then 1 else 0)
    (hfuse : ∀ x ∈ L.loop p, x.2.1 = false → ∀ y'' y j' j k' k : Σ a b c, T.V a b c,
      ∑ y', T.visitMatrix B Γ b L s x (y'', j') (y', j) *
          T.visitMatrix B Γ b L t x (y', k') (y, k) =
        ∑ i : Σ u, T.V s t u, ∑ l', ∑ l, Φ (L.exitPoint x).1 (i, l') (j', k') *
          Φ x.1 (i, l) (j, k) * T.visitMatrix B Γ b L i.1 x (y'', l') (y, l)) :
    T.walkerWangLoopOp B Γ b L p s * T.walkerWangLoopOp B Γ b L p t =
      ∑ u, (Fintype.card (T.V s t u) : ℂ) • T.walkerWangLoopOp B Γ b L p u := by
  rw [← tensorNetwork_channelTensor hΓ, walkerWangLoopOp_eq_tensorNetwork hΓ,
    walkerWangLoopOp_eq_tensorNetwork hΓ,
    tensorNetwork_mul hdual (determinesLabels_loopTensor hΓ p t)]
  refine tensorNetwork_eq_of_gauge (fun d => fuseSlot Γ (loopEdges Γ L p) s t Φ d)
    (fun e y => Option.elim y 1
      fun il => if e ∈ loopEdges Γ L p ∧ il.2.1 = il.1.1 then 1 else 0) ?_ ?_ ?_
  · intro e y y'
    refine sum_fuseSlot_mul (b.2.1 e) ((Γ.edge_flip_apply _).trans (b.2.1 e)) (fun he => ?_) y y'
    obtain ⟨x, hx, hx0, hxe⟩ := exists_of_mem_loopEdges he
    rcases (Γ.edge_eq_iff x.1 (b.1 e)).1 (hxe.trans (b.2.1 e).symm) with h | h
    · rw [h]
      exact hΦ x hx hx0
    · intro il il' hl hl'
      rw [h, Γ.flip_flip]
      simpa [mul_comm, eq_comm (a := il)] using hΦ x hx hx0 il' il hl' hl
  · intro c' c g hg e
    cases hge : g e with
    | none => rfl
    | some il =>
      have h := Finset.prod_ne_zero_iff.1 hg (Γ.vert (b.1 e)) (Finset.mem_univ _)
      have hd : g (Γ.edge (b.1 e)) = some il := by rw [b.2.1 e]; exact hge
      rw [channelTensor] at h
      split_ifs at h with hv hc
      · obtain ⟨i, -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
        obtain ⟨l, -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
        split_ifs at h with hl
        · have h1 := congrFun hl ⟨b.1 e, rfl⟩
          simp only [hd] at h1
          rcases hle : l ⟨b.1 e, rfl⟩ with _ | j
          · simp [hle] at h1
          · rw [hle, Option.map_some, Option.some.injEq] at h1
            have h2 := edge_mem_of_loopTensor_ne_zero hΓ h hle
            simp only [b.2.1 e] at h2
            subst h1
            exact if_pos h2
        · exact absurd rfl h
      · have := hc.2 ⟨b.1 e, rfl⟩
        simp [hd] at this
      · exact absurd rfl h
  · intro v ℓ' ℓ X
    by_cases hv : v ∈ plaquetteVertices Γ L p
    · obtain ⟨i, ⟨hi, rfl⟩, -⟩ := existsUnique_visit hΓ hv
      exact mulTensor_loopTensor_eq_fuse hΓ (L.entryPoint_mem_loop p i) (L.entryPoint_side p i)
        (hfuse _ (L.entryPoint_mem_loop p i) (L.entryPoint_side p i)) ℓ' ℓ X
    · simp only [mulTensor, loopTensor, channelTensor, if_neg hv, ite_mul, zero_mul, one_mul,
        mul_ite, mul_one, mul_zero]
      rw [Finset.sum_eq_single ℓ, Finset.sum_eq_single fun _ => none]
      · by_cases he : ℓ' = ℓ
        · simp only [he, true_and, implies_true, if_true]
          by_cases hX : ∀ d, X d = (none, none)
          · rw [if_pos fun d => by rw [hX d], if_pos fun d => by rw [hX d]]
            exact (Finset.prod_eq_one fun d _ =>
              (fuseSlot_none (Γ := Γ) _ s t Φ d.1 (X d)).trans (if_pos (hX d))).symm
          · push Not at hX
            obtain ⟨d, hd⟩ := hX
            rw [Finset.prod_eq_zero (Finset.mem_univ d) 
              ((fuseSlot_none (Γ := Γ) _ s t Φ d.1 (X d)).trans (if_neg hd))]
            split_ifs with h1 h2
            · exact absurd (Prod.ext (h2 d) (h1 d)) hd
            all_goals rfl
        · simp [he]
      · intro Y _ hY
        exact if_neg fun h => hY (funext h.2)
      · simp
      · intro ℓ'' _ hne
        rw [if_neg fun h => hne h.1]
      · simp

end FusionTheory
