import Canon.Lemmas.FusionTheory.WalkerWang.Network

/-!
# The slots of the local tensors at a visited vertex

A visited vertex has three darts: the entry, the exit and one more. The tensor of a visit and of
a product of two visits are read off from the three slots.

## Main definitions

* `FusionTheory.loopEdges`: the edges that the loop of a plaquette runs along.
* `FusionTheory.slotEntry`: the entry of a visit matrix at three slots.
-/

-- the sums over local configurations need a larger search for instances
set_option synthInstance.maxSize 1024

namespace FusionTheory

open CombinatorialMapB

universe u

variable {M D : Type u} [Fintype M] [DecidableEq M] {V E F : Type*}
  [Fintype D] [DecidableEq D] [DecidableEq V] [DecidableEq E]
  {T : FusionTheory M} {Γ : CombinatorialMapB D V E F}
  {b : {dir : E → D // Γ.IsBranching dir}} {P : Type*} {L : Γ.PlaquetteSystem P}

variable (Γ L) in
/-- The edges that the loop of the plaquette `p` runs along. -/
noncomputable def loopEdges (p : P) : Finset E :=
  (((L.loop p).filter fun x => !x.2.1).map fun x => Γ.edge x.1).toFinset

/-- The value of a matrix on states and junctions at three slots: the entry, the exit and the
other dart, which has no junction. -/
def slotEntry {S J R : Type*} [Zero R] (K : Matrix (S × J) (S × J) R) (y' y : S) :
    Option J → Option J → Option J → R
  | some j, some j', none => K (y', j') (y, j)
  | _, _, _ => 0

omit [Fintype D] [DecidableEq D] [DecidableEq V] [DecidableEq E] [Fintype M] [DecidableEq M] in
/-- A non-zero entry at three slots has junctions at entry and exit only. -/
theorem exists_of_slotEntry_ne_zero {S J R : Type*} [Zero R] {K : Matrix (S × J) (S × J) R}
    {y' y : S} {a z o : Option J} (h : slotEntry K y' y a z o ≠ 0) :
    ∃ j j', a = some j ∧ z = some j' ∧ o = none := by
  rcases a with _ | j <;> rcases z with _ | j' <;> rcases o with _ | _ <;>
    simp_all [slotEntry]

omit [DecidableEq V] in
/-- The edge of an entry point is an edge of the loop. -/
theorem edge_mem_loopEdges {p : P} {x : Γ.SidePoint L.mid L.corner}
    (hx : x ∈ L.loop p) (hx0 : x.2.1 = false) : Γ.edge x.1 ∈ loopEdges Γ L p := by
  simp only [loopEdges, List.mem_toFinset, List.mem_map, List.mem_filter]
  exact ⟨x, ⟨hx, by simp [hx0]⟩, rfl⟩

omit [DecidableEq V] in
/-- An edge of the loop is the edge of an entry point. -/
theorem exists_of_mem_loopEdges {p : P} {e : E} (h : e ∈ loopEdges Γ L p) :
    ∃ x ∈ L.loop p, x.2.1 = false ∧ Γ.edge x.1 = e := by
  simp only [loopEdges, List.mem_toFinset, List.mem_map, List.mem_filter] at h
  obtain ⟨x, ⟨hx, hx0⟩, hxe⟩ := h
  exact ⟨x, hx, by simpa using hx0, hxe⟩

variable (hΓ : Γ.IsTrivalent)
include hΓ

omit [DecidableEq V] [DecidableEq E] in
/-- The vertex of a visit has one dart besides those of entry and exit. -/
theorem exists_third_dart {p : P} {x : Γ.SidePoint L.mid L.corner} (hx : x ∈ L.loop p)
    (hx0 : x.2.1 = false) :
    ∃ w, Γ.vert w = Γ.vert x.1 ∧ w ≠ x.1 ∧ w ≠ (L.exitPoint x).1 ∧
      ∀ d, Γ.vert d = Γ.vert x.1 → d = x.1 ∨ d = (L.exitPoint x).1 ∨ d = w := by
  have hne := L.dart_ne_exitPoint_dart hx hx hx0 hx0
  have h1 : Γ.vert (Γ.rot x.1) = Γ.vert x.1 := Γ.vert_rot_apply x.1
  have h2 : Γ.vert (Γ.rot (Γ.rot x.1)) = Γ.vert x.1 := (Γ.vert_rot_apply _).trans h1
  rcases hΓ.eq_or_eq_or_eq_of_vert_eq (L.vert_exitPoint hx0) with e | e | e
  · exact absurd e.symm hne
  · refine ⟨Γ.rot (Γ.rot x.1), h2, hΓ.rot_rot_ne _, fun h => hΓ.rot_rot_ne_rot x.1 (h.trans e), fun d hd => ?_⟩
    rw [e]
    exact hΓ.eq_or_eq_or_eq_of_vert_eq hd
  · refine ⟨Γ.rot x.1, h1, hΓ.rot_ne _,
      fun h => hΓ.rot_rot_ne_rot x.1 (h.trans e).symm, fun d hd => ?_⟩
    rw [e]
    rcases hΓ.eq_or_eq_or_eq_of_vert_eq hd with a | a | a
    · exact Or.inl a
    · exact Or.inr (Or.inr a)
    · exact Or.inr (Or.inl a)

omit hΓ [DecidableEq E] in
/-- A product over the darts at a vertex with three given darts. -/
theorem prod_darts_eq_mul_three {R : Type*} [CommMonoid R] {v : V} {a z w : {d // Γ.vert d = v}}
    (hw : ∀ d, d = a ∨ d = z ∨ d = w) (haz : a ≠ z) (haw : a ≠ w) (hzw : z ≠ w)
    (φ : {d // Γ.vert d = v} → R) : ∏ d, φ d = φ a * φ z * φ w := by
  have huniv : (Finset.univ : Finset {d // Γ.vert d = v}) = {a, z, w} := by
    ext d
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact hw d
  rw [huniv, Finset.prod_insert (by simp [haz, haw]), Finset.prod_pair hzw, mul_assoc]

variable [Fintype E]

omit hΓ [Fintype E] [DecidableEq E] in
/-- The tensor of a visit from the slots at its three darts. -/
theorem visitTensor_eq_slotEntry {B : T.Braiding} {p : P} {x : Γ.SidePoint L.mid L.corner}
    (hx : x ∈ L.loop p) (hx0 : x.2.1 = false) {w : D} (hwv : Γ.vert w = Γ.vert x.1)
    (hwa : w ≠ x.1) (hwz : w ≠ (L.exitPoint x).1)
    (hw : ∀ d, Γ.vert d = Γ.vert x.1 → d = x.1 ∨ d = (L.exitPoint x).1 ∨ d = w) (s : M)
    (ℓ' ℓ : T.LocalConfig Γ (Γ.vert x.1))
    (g : {d // Γ.vert d = Γ.vert x.1} → Option (Σ a b c, T.V a b c)) :
    T.visitTensor B Γ b L s x _ ℓ' ℓ g = ∑ y', ∑ y,
      if stateConfig Γ b.1 _ y' = ℓ' ∧ stateConfig Γ b.1 _ y = ℓ then
        slotEntry (T.visitMatrix B Γ b L s x) y' y (g ⟨x.1, rfl⟩)
          (g ⟨_, L.vert_exitPoint hx0⟩) (g ⟨w, hwv⟩)
      else 0 := by
  have hza : (L.exitPoint x).1 ≠ x.1 := (L.dart_ne_exitPoint_dart hx hx hx0 hx0).symm
  rcases ha : g ⟨x.1, rfl⟩ with _ | j <;> rcases hz : g ⟨_, L.vert_exitPoint hx0⟩ with _ | j' <;>
    rcases ho : g ⟨w, hwv⟩ with _ | j''
  case some.some.none =>
    refine visitTensor_apply hx hx0 s ℓ' ℓ g fun ⟨d, hd⟩ => ?_
    rcases hw d hd with rfl | rfl | rfl
    · simpa [visitBond] using ha
    · simpa [visitBond, hza] using hz
    · simpa [visitBond, hwa, hwz] using ho
  all_goals
    simp only [slotEntry, ite_self, Finset.sum_const_zero]
    refine Finset.sum_eq_zero fun y' _ => Finset.sum_eq_zero fun y _ =>
      Finset.sum_eq_zero fun k' _ => Finset.sum_eq_zero fun k _ => if_neg fun h => ?_
    have a := h.2.2 ⟨x.1, rfl⟩
    have z := h.2.2 ⟨_, L.vert_exitPoint hx0⟩
    have o := h.2.2 ⟨w, hwv⟩
    simp [ha, hz, ho, visitBond, hza, hwa, hwz] at a z o

omit [DecidableEq E] [Fintype E] in
/-- A sum over local configurations of a product of two sums over states is a sum over the
states between them. -/
theorem sum_stateConfig_mul_stateConfig {v : V} {R : Type*} [CommSemiring R]
    (A A' : (Σ a b c, T.V a b c) → (Σ a b c, T.V a b c) → R) (ℓ'' ℓ : T.LocalConfig Γ v) :
    ∑ ℓ' : T.LocalConfig Γ v,
      (∑ y', ∑ y, if stateConfig Γ b.1 v y' = ℓ'' ∧ stateConfig Γ b.1 v y = ℓ' then A y' y
        else 0) *
      (∑ y', ∑ y, if stateConfig Γ b.1 v y' = ℓ' ∧ stateConfig Γ b.1 v y = ℓ then A' y' y
        else 0) =
      ∑ y'', ∑ y, if stateConfig Γ b.1 v y'' = ℓ'' ∧ stateConfig Γ b.1 v y = ℓ then
        ∑ y', A y'' y' * A' y' y else 0 := by
  calc ∑ ℓ' : T.LocalConfig Γ v,
      (∑ y', ∑ y, if stateConfig Γ b.1 v y' = ℓ'' ∧ stateConfig Γ b.1 v y = ℓ' then A y' y
        else 0) *
      (∑ y', ∑ y, if stateConfig Γ b.1 v y' = ℓ' ∧ stateConfig Γ b.1 v y = ℓ then A' y' y
        else 0) =
      ∑ ℓ' : T.LocalConfig Γ v, ∑ y₁, if stateConfig Γ b.1 v y₁ = ℓ' then
        (∑ y'', if stateConfig Γ b.1 v y'' = ℓ'' then A y'' y₁ else 0) *
          ∑ y₂, (if stateConfig Γ b.1 v y₂ = ℓ' then
            ∑ y, (if stateConfig Γ b.1 v y = ℓ then A' y₂ y else 0) else 0) else 0 := by
        refine Finset.sum_congr rfl fun ℓ' _ => ?_
        rw [Finset.sum_comm, Finset.sum_mul]
        refine Finset.sum_congr rfl fun y₁ _ => ?_
        by_cases h : stateConfig Γ b.1 v y₁ = ℓ'
        · rw [if_pos h]
          congr 1
          · simp only [h, and_true]
          · refine Finset.sum_congr rfl fun y₂ _ => ?_
            split_ifs with h' <;> simp [h']
        · simp [h]
    _ = ∑ y₁, (∑ y'', if stateConfig Γ b.1 v y'' = ℓ'' then A y'' y₁ else 0) *
          ∑ y, (if stateConfig Γ b.1 v y = ℓ then A' y₁ y else 0) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y₁ _ => ?_
        rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ _)]
        refine congrArg _ ((Finset.sum_eq_single y₁ (fun y₂ _ hne => if_neg fun e => hne
          (stateConfig_injective b.2 hΓ v e)) (by simp)).trans (if_pos rfl))
    _ = _ := by
        simp only [Finset.sum_mul_sum, ite_and]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y'' _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => ?_
        split_ifs <;> simp

omit [DecidableEq E] [Fintype E] in
/-- The local tensor at the vertex of an entry point is the tensor of its visit. -/
theorem loopTensor_eq_visitTensor [Fintype V] {B : T.Braiding} {p : P}
    {x : Γ.SidePoint L.mid L.corner} (hx : x ∈ L.loop p) (hx0 : x.2.1 = false) (s : M)
    (ℓ' ℓ : T.LocalConfig Γ (Γ.vert x.1))
    (g : {d // Γ.vert d = Γ.vert x.1} → Option (Σ a b c, T.V a b c)) :
    T.loopTensor B Γ b L p s _ ℓ' ℓ g = T.visitTensor B Γ b L s x _ ℓ' ℓ g := by
  obtain ⟨i, hi, rfl⟩ := L.exists_entryPoint_eq hx hx0
  exact loopTensor_vert_entryPoint hΓ hi s ℓ' ℓ g

omit hΓ [Fintype E] in
/-- A junction in a non-zero local tensor is on an edge of the loop and has the string label. -/
theorem edge_mem_of_loopTensor_ne_zero (hΓ : Γ.IsTrivalent) {B : T.Braiding} {p : P} {s : M}
    {v : V} {ℓ' ℓ : T.LocalConfig Γ v}
    {g : {d // Γ.vert d = v} → Option (Σ a b c, T.V a b c)}
    (h : T.loopTensor B Γ b L p s v ℓ' ℓ g ≠ 0) {d : {d // Γ.vert d = v}}
    {j : Σ a b c, T.V a b c} (hd : g d = some j) : Γ.edge d.1 ∈ loopEdges Γ L p ∧ j.1 = s := by
  rcases loopTensor_ne_zero h with ⟨-, -, hn⟩ | ⟨i, hi, hiv, y', y, j₁, j₀, -, -, hb, hK⟩
  · simp [hn d] at hd
  · obtain ⟨⟨e1, -⟩, ⟨f1, -⟩, -⟩ := stateLabel_of_visitMatrix_ne_zero L hΓ
      (L.entryPoint_mem_loop p i) (L.entryPoint_side p i) hK
    rw [hb d] at hd
    unfold visitBond at hd
    split_ifs at hd with ha hz
    · cases hd
      rw [ha]
      exact ⟨edge_mem_loopEdges (L.entryPoint_mem_loop p i) (L.entryPoint_side p i), e1⟩
    · cases hd
      rw [hz, ← L.edge_nextEntry (L.entryPoint_side p i)]
      exact ⟨edge_mem_loopEdges (L.nextEntry_mem_loop (L.entryPoint_mem_loop p i))
        (L.visitLength_spec (L.entryPoint_side p i)).2, f1⟩

omit hΓ [DecidableEq E] [Fintype E] in
/-- Integrating the tensor of a visit against a function of its slots. -/
theorem sum_visitTensor_mul {B : T.Braiding} (x : Γ.SidePoint L.mid L.corner) (s : M) (v : V)
    (ℓ' ℓ : T.LocalConfig Γ v)
    (Φ : ({d // Γ.vert d = v} → Option (Σ a b c, T.V a b c)) → ℂ) :
    ∑ g, T.visitTensor B Γ b L s x v ℓ' ℓ g * Φ g = ∑ y', ∑ y,
      if stateConfig Γ b.1 v y' = ℓ' ∧ stateConfig Γ b.1 v y = ℓ then
        ∑ j', ∑ j, T.visitMatrix B Γ b L s x (y', j') (y, j) *
          Φ fun d => T.visitBond Γ L x j' j d.1
      else 0 := by
  simp only [visitTensor, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y' _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases h : stateConfig Γ b.1 v y' = ℓ' ∧ stateConfig Γ b.1 v y = ℓ
  · rw [if_pos h, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j' _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_eq_single (fun d : {d // Γ.vert d = v} => T.visitBond Γ L x j' j d.1)]
    · simp [h]
    · exact fun g _ hne => if_neg fun hh => hne (funext hh.2.2)
    · simp
  · rw [if_neg h]
    exact Finset.sum_eq_zero fun g _ => Finset.sum_eq_zero fun j' _ =>
      Finset.sum_eq_zero fun j _ => if_neg fun hh => h ⟨hh.1, hh.2.1⟩

omit hΓ [DecidableEq E] [Fintype E] in
/-- Integrating the tensor of a visit against a function of its slots, junctions first. -/
theorem sum_visitTensor_mul' {B : T.Braiding} (x : Γ.SidePoint L.mid L.corner) (s : M) (v : V)
    (ℓ' ℓ : T.LocalConfig Γ v)
    (Φ : ({d // Γ.vert d = v} → Option (Σ a b c, T.V a b c)) → ℂ) :
    ∑ g, T.visitTensor B Γ b L s x v ℓ' ℓ g * Φ g =
      ∑ jj : (Σ a b c, T.V a b c) × (Σ a b c, T.V a b c),
        (∑ y', ∑ y, if stateConfig Γ b.1 v y' = ℓ' ∧ stateConfig Γ b.1 v y = ℓ then
          T.visitMatrix B Γ b L s x (y', jj.1) (y, jj.2) else 0) *
        Φ fun d => T.visitBond Γ L x jj.1 jj.2 d.1 := by
  rw [sum_visitTensor_mul]
  simp only [Finset.sum_mul, ite_mul, zero_mul]
  symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y' _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  split_ifs with h
  · exact Fintype.sum_prod_type _
  · exact Finset.sum_const_zero

end FusionTheory
