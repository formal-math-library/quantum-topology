/-
Two strings on one loop with an open edge.
-/
import Canon.Lemmas.FusionTheory.WalkerWang.Assembly
import Canon.Lemmas.FurtherTheorems.WalkerWang.OpenNetwork

/-!
# Two strings on one loop with an open edge

Two strings along one loop, one after the other, are a sum over their channels of one string. With
an edge of the loop left open this still holds, with the changes of the junctions at the two ends
of that edge: the other edges of the loop carry the channel from one end to the other.

## Main results

* `FurtherTheorems.WalkerWang.openMatrix_loopTensor_mul`
-/

-- the sums over configurations need a larger search for instances
set_option synthInstance.maxSize 1024

namespace FurtherTheorems.WalkerWang

open CombinatorialMapB FusionTheory

universe u

/-- A function on a cycle that is constant along all steps but one is constant. -/
theorem eq_of_forall_step {α : Type*} {n : ℕ} (m : Fin (n + 1)) (i : Fin (n + 1) → α)
    (h : ∀ k, k + 1 ≠ m → i (k + 1) = i k) (k : Fin (n + 1)) : i k = i m := by
  have key : ∀ j : Fin (n + 1), i (m + j) = i m := by
    intro j
    induction j using Fin.induction with
    | zero => rw [add_zero]
    | succ j ih =>
      rw [← Fin.coeSucc_eq_succ, ← add_assoc, h, ih]
      rw [add_assoc, Fin.coeSucc_eq_succ]
      exact fun e => Fin.succ_ne_zero j (left_eq_add.1 e.symm)
  simpa using key (k - m)

variable {M D : Type u} [Fintype M] [DecidableEq M] {V E F : Type*}
  [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {T : FusionTheory M} {B : T.Braiding} {Γ : CombinatorialMapB D V E F}
  {b : {dir : E → D // Γ.IsBranching dir}} {P : Type*} {L : Γ.PlaquetteSystem P}

variable (hΓ : Γ.IsTrivalent)
include hΓ

omit [Fintype E] in
/-- At every vertex the product of the tensors of two strings on one loop comes from the channel
tensor by the fusings. -/
theorem mulTensor_loopTensor_eq_channel {p : P} {s t : M}
    {Φ : D → (Σ u, T.V s t u) × (Σ a b c, T.V a b c) →
      (Σ a b c, T.V a b c) × (Σ a b c, T.V a b c) → ℂ}
    (hfuse : ∀ x ∈ L.loop p, x.2.1 = false → ∀ y'' y j' j k' k : Σ a b c, T.V a b c,
      ∑ y', T.visitMatrix B Γ b L s x (y'', j') (y', j) *
          T.visitMatrix B Γ b L t x (y', k') (y, k) =
        ∑ i : Σ u, T.V s t u, ∑ l', ∑ l, Φ (L.exitPoint x).1 (i, l') (j', k') *
          Φ x.1 (i, l) (j, k) * T.visitMatrix B Γ b L i.1 x (y'', l') (y, l))
    (v : V) (ℓ' ℓ : T.LocalConfig Γ v)
    (X : {d // Γ.vert d = v} → Option (Σ a b c, T.V a b c) × Option (Σ a b c, T.V a b c)) :
    mulTensor Γ (T.loopTensor B Γ b L p s) (T.loopTensor B Γ b L p t) v ℓ' ℓ X =
      ∑ Y, channelTensor T Γ b L B p s t v ℓ' ℓ Y *
        ∏ d, fuseSlot Γ (loopEdges Γ L p) s t Φ d.1 (Y d) (X d) := by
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

omit [Fintype V] [Fintype E] in
/-- The slots of a non-zero channel tensor have junctions on the edges of the loop alone, with the
label of the channel. -/
theorem edge_mem_of_channelTensor_ne_zero {p : P} {s t : M} {v : V} {ℓ' ℓ : T.LocalConfig Γ v}
    {Y : {d // Γ.vert d = v} → Option ((Σ u, T.V s t u) × (Σ a b c, T.V a b c))}
    (h : channelTensor T Γ b L B p s t v ℓ' ℓ Y ≠ 0) {d : {d // Γ.vert d = v}}
    {il : (Σ u, T.V s t u) × (Σ a b c, T.V a b c)} (hd : Y d = some il) :
    Γ.edge d.1 ∈ loopEdges Γ L p ∧ il.2.1 = il.1.1 := by
  rw [channelTensor] at h
  split_ifs at h with hv hc
  · obtain ⟨i, -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    obtain ⟨l, -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    split_ifs at h with hl
    · have h1 := congrFun hl d
      rw [hd] at h1
      rcases hle : l d with _ | j
      · simp [hle] at h1
      · rw [hle, Option.map_some, Option.some.injEq] at h1
        have h2 := edge_mem_of_loopTensor_ne_zero hΓ h hle
        subst h1
        exact h2
    · exact absurd rfl h
  · simp [hc.2 d] at hd
  · exact absurd rfl h

omit [Fintype E] [DecidableEq E] in
/-- All slots of a non-zero term of the network of channels with an open edge have one channel. -/
theorem exists_channel_of_prod_ne_zero {p : P} {s t : M} {n : ℕ} (hn : L.visitCount p = n + 1)
    (m : Fin (n + 1)) {ℓ' ℓ : ∀ v, T.LocalConfig Γ v}
    {Y : D → Option ((Σ u, T.V s t u) × (Σ a b c, T.V a b c))}
    (hY : (∏ v, channelTensor T Γ b L B p s t v (ℓ' v) (ℓ v) fun d => Y d.1) ≠ 0)
    (hlink : ∀ d, Γ.edge d ≠ Γ.edge (L.entryPoint p m).1 → Y d = Y (Γ.flip d)) :
    ∃ i, ∀ d il, Y d = some il → il.1 = i := by
  have hloc := fun v => Finset.prod_ne_zero_iff.1 hY v (Finset.mem_univ v)
  have hvis := fun k : Fin (n + 1) => exists_channel_of_ne_zero hΓ
    (L.entryPoint_mem_loop p k) (L.entryPoint_side p k) (hloc _)
  choose i l hl ha hz hne using hvis
  have hconst := eq_of_forall_step m i fun k hk => by
    obtain ⟨j, hj⟩ := Option.isSome_iff_exists.1 (hz k)
    obtain ⟨j', hj'⟩ := Option.isSome_iff_exists.1 (ha (k + 1))
    have e1 := hl k ⟨_, L.vert_exitPoint (L.entryPoint_side p k)⟩
    have e2 := hl (k + 1) ⟨(L.entryPoint p (k + 1 : Fin (n + 1))).1, rfl⟩
    have hflip : Γ.flip (L.exitPoint (L.entryPoint p k)).1 =
        (L.entryPoint p (k + 1 : Fin (n + 1))).1 := by
      rcases (Γ.edge_eq_iff _ _).1 (edge_exitPoint_entryPoint (L := L) hn k) with e | e
      · exact absurd e (L.dart_ne_exitPoint_dart (L.entryPoint_mem_loop p _)
          (L.entryPoint_mem_loop p _) (L.entryPoint_side p _) (L.entryPoint_side p _))
      · exact e.symm
    have h := hlink (L.exitPoint (L.entryPoint p k)).1 (by
      rw [edge_exitPoint_entryPoint hn k]
      exact fun e => hk (Fin.ext (L.entryPoint_injOn p (hn.symm ▸ Fin.isLt _)
        (hn.symm ▸ Fin.isLt _) (L.eq_of_edge_eq (L.entryPoint_mem_loop p _)
          (L.entryPoint_mem_loop p _) (L.entryPoint_side p _) (L.entryPoint_side p _) e))))
    rw [hflip] at h
    simp only [hj, hj', Option.map_some] at e1 e2
    rw [e1, e2] at h
    exact (Prod.mk.inj (Option.some.inj h)).1.symm
  refine ⟨i m, fun d il hd => ?_⟩
  by_cases hv : Γ.vert d ∈ plaquetteVertices Γ L p
  · obtain ⟨k, ⟨hk, hkv⟩, -⟩ := existsUnique_visit hΓ hv
    have h := hl ⟨k, hn ▸ hk⟩ ⟨d, hkv.symm⟩
    rw [hd] at h
    rcases hlk : l ⟨k, hn ▸ hk⟩ ⟨d, hkv.symm⟩ with _ | j
    · simp [hlk] at h
    · rw [hlk, Option.map_some, Option.some.injEq] at h
      rw [h]
      exact hconst _
  · have h := hloc (Γ.vert d)
    rw [channelTensor, if_neg hv] at h
    split_ifs at h with hc
    · simp [hc.2 ⟨d, rfl⟩] at hd
    · exact absurd rfl h

omit [Fintype E] [DecidableEq E] in
/-- A non-zero channel tensor at slots of one channel comes from a non-zero tensor of its
string. -/
theorem loopTensor_ne_zero_of_channelTensor {p : P} {s t : M} {i : Σ u, T.V s t u} {v : V}
    {ℓ' ℓ : T.LocalConfig Γ v} {l : {d // Γ.vert d = v} → Option (Σ a b c, T.V a b c)}
    (h : channelTensor T Γ b L B p s t v ℓ' ℓ (fun d => (l d).map (Prod.mk i)) ≠ 0) :
    T.loopTensor B Γ b L p i.1 v ℓ' ℓ l ≠ 0 := by
  by_cases hv : v ∈ plaquetteVertices Γ L p
  · obtain ⟨k, ⟨hk, rfl⟩, -⟩ := existsUnique_visit hΓ hv
    obtain ⟨i', l', hl, ha, -, hne⟩ := exists_channel_of_ne_zero hΓ (L.entryPoint_mem_loop p k)
      (L.entryPoint_side p k) h
    obtain ⟨j, hj⟩ := Option.isSome_iff_exists.1 ha
    have h0 := hl ⟨_, rfl⟩
    rw [hj, Option.map_some] at h0
    obtain ⟨j', -, hj'⟩ := Option.map_eq_some_iff.1 h0
    obtain rfl : i = i' := (Prod.mk.inj hj').1
    have hll : l' = l := funext fun d =>
      (Option.map_injective (fun _ _ e => (Prod.mk.inj e).2) (hl d)).symm
    rwa [hll] at hne
  · rw [channelTensor, if_neg hv] at h
    rw [loopTensor, if_neg hv]
    split_ifs at h with hc
    · rw [if_pos ⟨hc.1, fun d => Option.map_eq_none_iff.1 (hc.2 d)⟩]
      exact one_ne_zero
    · exact absurd rfl h

/-- The network of channels with an open edge of the loop: one channel at both ends, and then the
network of the string with its label. -/
theorem openMatrix_channelTensor {p : P} {s t : M} {n : ℕ} (hn : L.visitCount p = n + 1)
    (m : Fin (n + 1)) {dir : E → D} (hdir : ∀ e, Γ.edge (dir e) = e)
    (i i' : Σ u, T.V s t u) (l l' : Σ a b c, T.V a b c) :
    openMatrix dir (Γ.edge (L.entryPoint p m).1) (channelTensor T Γ b L B p s t)
        (some (i, l)) (some (i', l')) =
      if i = i' then openMatrix dir (Γ.edge (L.entryPoint p m).1) (T.loopTensor B Γ b L p i.1)
        (some l) (some l') else 0 := by
  have hlink : ∀ {R : Type _} {Y : D → R},
      (∀ e, e ≠ Γ.edge (L.entryPoint p m).1 → Y (dir e) = Y (Γ.flip (dir e))) →
        ∀ d, Γ.edge d ≠ Γ.edge (L.entryPoint p m).1 → Y d = Y (Γ.flip d) := by
    intro R Y h d hd
    have h' := h _ hd
    rcases (Γ.edge_eq_iff (dir (Γ.edge d)) d).1 (hdir _) with e | e
    · rwa [← e] at h'
    · rw [e, Γ.flip_flip]
      exact h'.symm
  have hne : ∀ {ℓ' ℓ : ∀ v, T.LocalConfig Γ v}
      {Y : D → Option ((Σ u, T.V s t u) × (Σ a b c, T.V a b c))} {y y'},
      (if (∀ e, e ≠ Γ.edge (L.entryPoint p m).1 → Y (dir e) = Y (Γ.flip (dir e))) ∧
          Y (dir (Γ.edge (L.entryPoint p m).1)) = y ∧
          Y (Γ.flip (dir (Γ.edge (L.entryPoint p m).1))) = y' then
        ∏ v, channelTensor T Γ b L B p s t v (ℓ' v) (ℓ v) fun d => Y d.1 else 0) ≠ 0 →
      ∃ i₀, ∀ d il, Y d = some il → il.1 = i₀ := by
    intro ℓ' ℓ Y y y' h
    split_ifs at h with hc
    · exact exists_channel_of_prod_ne_zero hΓ hn m h (hlink hc.1)
    · exact absurd rfl h
  ext ℓ' ℓ
  simp only [openMatrix, Matrix.of_apply, openContraction]
  by_cases hi : i = i'
  · subst hi
    rw [if_pos rfl]
    simp only [Matrix.of_apply]
    symm
    refine Finset.sum_bij_ne_zero (fun g _ _ => fun d => (g d).map (Prod.mk i))
      (fun _ _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro g _ _ g' _ _ h
      exact funext fun d =>
        Option.map_injective (fun _ _ e => (Prod.mk.inj e).2) (congrFun h d)
    · intro Y _ hY
      obtain ⟨i₀, hi₀⟩ := hne hY
      split_ifs at hY with hc
      · obtain rfl : i = i₀ := hi₀ _ _ hc.2.1
        have hmap : (fun d => ((Y d).map Prod.snd).map (Prod.mk i)) = Y := by
          funext d
          rcases hd : Y d with _ | il
          · rfl
          · simp [← hi₀ d il hd]
        refine ⟨fun d => (Y d).map Prod.snd, Finset.mem_univ _, ?_, hmap⟩
        rw [if_pos ⟨fun e he => congrArg (Option.map Prod.snd) (hc.1 e he),
          congrArg (Option.map Prod.snd) hc.2.1, congrArg (Option.map Prod.snd) hc.2.2⟩]
        refine Finset.prod_ne_zero_iff.2 fun v _ => loopTensor_ne_zero_of_channelTensor hΓ ?_
        have h := Finset.prod_ne_zero_iff.1 hY v (Finset.mem_univ v)
        rwa [← hmap] at h
      · exact absurd rfl hY
    · intro g _ hg
      split_ifs at hg with hc
      · rw [if_pos hc, if_pos ⟨fun e he => congrArg (Option.map (Prod.mk i)) (hc.1 e he),
          congrArg (Option.map (Prod.mk i)) hc.2.1, congrArg (Option.map (Prod.mk i)) hc.2.2⟩]
        exact Finset.prod_congr rfl fun v _ => (channelTensor_map hΓ i v _ _ _
          (Finset.prod_ne_zero_iff.1 hg v (Finset.mem_univ v))).symm
      · exact absurd rfl hg
  · rw [if_neg hi]
    refine Finset.sum_eq_zero fun Y _ => by_contra fun hY => hi ?_
    obtain ⟨i₀, hi₀⟩ := hne hY
    split_ifs at hY with hc
    · exact (hi₀ _ _ hc.2.1).trans (hi₀ _ _ hc.2.2).symm
    · exact absurd rfl hY

/-- **Two strings on one loop with an open edge.** The strings `s` and `t` are the sum over their
channels of one string, with the fusion of the two junctions at each end of the open edge. -/
theorem openMatrix_loopTensor_mul {A : T.BondGauge}
    {w : M → Bool → Bool → (Σ a b c, T.V a b c) → ℝ} (hA : IsBondGauge A w)
    (hf : FusesAtVisits B Γ b L A) {p : P} {s t : M} {x : Γ.SidePoint L.mid L.corner}
    (hx : x ∈ L.loop p) (hx0 : x.2.1 = false) {dir : E → D} (hdir : ∀ e, Γ.edge (dir e) = e)
    (hdx : dir (Γ.edge x.1) = x.1) (j k j' k' : Σ a b c, T.V a b c) :
    openMatrix dir (Γ.edge x.1) (T.loopTensor B Γ b L p s) (some j) (some j') *
        openMatrix dir (Γ.edge x.1) (T.loopTensor B Γ b L p t) (some k) (some k') =
      ∑ i : Σ u, T.V t s u, ∑ l, ∑ l',
        (A s t (entryAlong Γ b L x) x.2.2.1 (j, k) (i, l) *
          star (A s t (entryAlong Γ b L x) x.2.2.1 (j', k') (i, l'))) •
          openMatrix dir (Γ.edge x.1) (T.loopTensor B Γ b L p i.1) (some l) (some l') := by
  classical
  let e : (Σ u, T.V s t u) ≃ Σ u, T.V t s u :=
    Equiv.sigmaCongrRight fun u => Fintype.equivOfCardEq (B.card_V_comm s t u)
  let Φ (d : D) (il : (Σ u, T.V s t u) × (Σ a b c, T.V a b c))
      (jk : (Σ a b c, T.V a b c) × (Σ a b c, T.V a b c)) : ℂ :=
    if ∃ x ∈ L.loop p, x.2.1 = false ∧ x.1 = d then
      A s t (loopAlong Γ b L p (Γ.edge d)) (loopSheet Γ L p (Γ.edge d)) jk (e il.1, il.2)
    else star (A s t (loopAlong Γ b L p (Γ.edge d)) (loopSheet Γ L p (Γ.edge d)) jk (e il.1, il.2))
  have hentry : ∀ y ∈ L.loop p, y.2.1 = false → ∀ il jk,
      Φ y.1 il jk = A s t (entryAlong Γ b L y) y.2.2.1 jk (e il.1, il.2) := by
    intro y hy hy0 il jk
    simp only [Φ, if_pos (show ∃ z ∈ L.loop p, z.2.1 = false ∧ z.1 = y.1 from ⟨y, hy, hy0, rfl⟩),
      loopAlong_entry hy hy0, loopSheet_entry hy hy0]
  have hflip : ∀ y ∈ L.loop p, y.2.1 = false → ∀ il jk,
      Φ (Γ.flip y.1) il jk = star (A s t (entryAlong Γ b L y) y.2.2.1 jk (e il.1, il.2)) := by
    intro y hy hy0 il jk
    simp only [Φ, if_neg (not_entry_flip hy hy0), Γ.edge_flip_apply, loopAlong_entry hy hy0,
      loopSheet_entry hy hy0]
  obtain ⟨n, hn⟩ : ∃ n, L.visitCount p = n + 1 :=
    ⟨_, (Nat.succ_pred_eq_of_pos (L.visitCount_pos p)).symm⟩
  obtain ⟨m, hm, rfl⟩ := L.exists_entryPoint_eq hx hx0
  have hfuse : ∀ x ∈ L.loop p, x.2.1 = false → ∀ y'' y j' j k' k : Σ a b c, T.V a b c,
      ∑ y', T.visitMatrix B Γ b L s x (y'', j') (y', j) *
          T.visitMatrix B Γ b L t x (y', k') (y, k) =
        ∑ i : Σ u, T.V s t u, ∑ l', ∑ l, Φ (L.exitPoint x).1 (i, l') (j', k') *
          Φ x.1 (i, l) (j, k) * T.visitMatrix B Γ b L i.1 x (y'', l') (y, l) := by
    intro x hx hx0 y'' y j' j k' k
    rw [hf p x hx hx0, ← e.sum_comp]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Φ, if_pos (show ∃ y ∈ L.loop p, y.2.1 = false ∧ y.1 = x.1 from ⟨x, hx, hx0, rfl⟩),
      if_neg (not_entry_exit hx hx0), loopAlong_entry hx hx0, loopAlong_exit hx hx0,
      loopSheet_entry hx hx0, loopSheet_exit hx hx0]
    rfl
  have hΦ : ∀ e' : E, e' ∈ loopEdges Γ L p → ∀ il il', il.2.1 = il.1.1 → il'.2.1 = il'.1.1 →
      ∑ jk, Φ (dir e') il jk * Φ (Γ.flip (dir e')) il' jk = if il = il' then 1 else 0 := by
    intro e' he il il' hl hl'
    obtain ⟨y, hy, hy0, rfl⟩ := exists_of_mem_loopEdges he
    have key : ∀ il il' : (Σ u, T.V s t u) × (Σ a b c, T.V a b c), il.2.1 = il.1.1 →
        il'.2.1 = il'.1.1 →
        ∑ jk, Φ y.1 il jk * Φ (Γ.flip y.1) il' jk = if il = il' then 1 else 0 := by
      intro il il' hl hl'
      simp only [hentry y hy hy0, hflip y hy hy0]
      rw [hA.orthonormal s t _ _ (e il.1, il.2) (e il'.1, il'.2) hl hl']
      exact if_congr (by simp [Prod.ext_iff]) rfl rfl
    rcases (Γ.edge_eq_iff (dir (Γ.edge y.1)) y.1).1 (hdir _) with h | h
    · rw [← h]
      exact key il il' hl hl'
    · have h' : dir (Γ.edge y.1) = Γ.flip y.1 := ((congrArg Γ.flip h).trans (Γ.flip_flip _)).symm
      rw [h', Γ.flip_flip, Finset.sum_congr rfl fun jk _ => mul_comm _ _, key il' il hl' hl]
      exact if_congr eq_comm rfl rfl
  refine (openMatrix_mulTensor dir _ _ _ (some j, some k) (some j', some k')).symm.trans ?_
  rw [openMatrix_eq_sum hdir _ (fun d => fuseSlot Γ (loopEdges Γ L p) s t Φ d)
    (fun e y => Option.elim y 1
      fun il => if e ∈ loopEdges Γ L p ∧ il.2.1 = il.1.1 then 1 else 0)
    (mulTensor_loopTensor_eq_channel hΓ hfuse)]
  · have hS := edge_mem_loopEdges hx hx0
    have hin : ∀ il j k, fuseSlot Γ (loopEdges Γ L p) s t Φ (L.entryPoint p m).1 (some il)
        (some j, some k) = A s t (entryAlong Γ b L (L.entryPoint p m)) (L.entryPoint p m).2.2.1
          (j, k) (e il.1, il.2) := by
      intro il j k
      simp only [fuseSlot, hS, true_and, hentry _ hx hx0]
      exact ite_eq_left_iff.2 fun h => (by_contra fun h' => h (hA.labels (Ne.symm h')).2.2.1)
    have hout : ∀ il j k, fuseSlot Γ (loopEdges Γ L p) s t Φ (Γ.flip (L.entryPoint p m).1)
        (some il) (some j, some k) = star (A s t (entryAlong Γ b L (L.entryPoint p m))
          (L.entryPoint p m).2.2.1 (j, k) (e il.1, il.2)) := by
      intro il j k
      simp only [fuseSlot, Γ.edge_flip_apply, hS, true_and, hflip _ hx hx0]
      exact ite_eq_left_iff.2 fun h => (by_contra fun h' =>
        h (hA.labels (star_ne_zero.1 (Ne.symm h'))).2.2.1)
    have hnone : ∀ d j k, fuseSlot Γ (loopEdges Γ L p) s t Φ d none (some j, some k) = 0 :=
      fun _ _ _ => rfl
    rw [hdx]
    simp only [Fintype.sum_option, hnone, zero_mul, mul_zero, zero_smul, Finset.sum_const_zero,
      zero_add, hin, hout]
    rw [← e.sum_comp]
    simp only [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.sum_eq_single i]
    · refine Finset.sum_congr rfl fun l' _ => congrArg _ ?_
      exact (openMatrix_channelTensor hΓ hn ⟨m, hn ▸ hm⟩ hdir i i l l').trans (if_pos rfl)
    · intro i' _ hi
      refine Finset.sum_eq_zero fun l' _ => ?_
      rw [show openMatrix dir (Γ.edge (L.entryPoint p m).1) (channelTensor T Γ b L B p s t)
          (some (i, l)) (some (i', l')) = 0 from
        (openMatrix_channelTensor hΓ hn ⟨m, hn ▸ hm⟩ hdir i i' l l').trans (if_neg (Ne.symm hi)),
        smul_zero]
    · simp
  · intro e' _ y y'
    exact sum_fuseSlot_mul (hdir e') ((Γ.edge_flip_apply _).trans (hdir e')) (hΦ e') y y'
  · intro v ℓ' ℓ Y hY d
    rcases hd : Y d with _ | il
    · rfl
    · exact if_pos (edge_mem_of_channelTensor_ne_zero hΓ hY hd)

end FurtherTheorems.WalkerWang
