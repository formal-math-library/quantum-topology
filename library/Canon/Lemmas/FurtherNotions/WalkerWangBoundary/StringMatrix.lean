/-
The entries of a string with two ends.
-/
import Canon.Lemmas.FurtherNotions.WalkerWangBoundary.StringTensor

/-!
# The matrix of a string with two ends

The network of a string along the first visits of a curve has junctions exactly on the edges
between these visits. So its entry between two configurations is a sum over such junctions of
products of entries of the matrices of the visits, or the sum of the entries of the product of the
steps between the states of the two configurations.

## Main definitions

* `FurtherNotions.WalkerWang.AgreeOff`: two configurations agree away from the string.
* `FurtherNotions.WalkerWang.AreStates`: the states of a configuration along the string.
* `FurtherNotions.WalkerWang.visitProduct`: the contribution of given junctions to an entry.
* `FurtherNotions.WalkerWang.stringTransfer`: the product of the steps.

## Main results

* `FurtherNotions.WalkerWang.tensorNetwork_stringTensor`: the entries of the string.
* `FurtherNotions.WalkerWang.sum_stringTransfer`: they are sums of entries of the product of the steps.
-/

-- the sums over states and junctions need a larger search for instances
set_option synthInstance.maxSize 1024

namespace FurtherNotions.WalkerWang

open CombinatorialMapB FusionTheory

universe u

/-- A sum over families of optional values of a function that vanishes unless the values are
present exactly at the points `ε i` is a sum over one value for each `i`. -/
theorem sum_eq_sum_extend {E ι J N : Type*} [Fintype E] [DecidableEq E] [Fintype ι] [DecidableEq ι]
    [Fintype J] [AddCommMonoid N] {ε : ι → E} (hε : Function.Injective ε)
    (Φ : (E → Option J) → N)
    (hΦ : ∀ g, Φ g ≠ 0 → (∀ i, (g (ε i)).isSome) ∧ ∀ e, (∀ i, ε i ≠ e) → g e = none) :
    ∑ g, Φ g = ∑ h : ι → J, Φ (Function.extend ε (fun i => some (h i)) fun _ => none) := by
  symm
  refine Finset.sum_bij_ne_zero (fun h _ _ => Function.extend ε (fun i => some (h i)) fun _ => none)
    (fun _ _ _ => Finset.mem_univ _) ?_ ?_ fun _ _ _ => rfl
  · intro h _ _ k _ _ e
    funext i
    simpa [hε.extend_apply] using congrFun e (ε i)
  · intro g _ hg
    obtain ⟨hs, hn⟩ := hΦ g hg
    have heq : Function.extend ε (fun i => some ((g (ε i)).get (hs i))) (fun _ => none) = g := by
      funext e
      by_cases he : ∃ i, ε i = e
      · obtain ⟨i, rfl⟩ := he
        rw [hε.extend_apply, Option.some_get]
      · rw [Function.extend_apply' _ _ _ he, hn e fun i hi => he ⟨i, hi⟩]
    exact ⟨_, Finset.mem_univ _, by rwa [heq], heq⟩

variable {M D : Type u} [Fintype M] [DecidableEq M] {V E F : Type*}
  [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {T : FusionTheory M} {B : T.Braiding} {Γ : CombinatorialMapB D V E F}
  {b : {dir : E → D // Γ.IsBranching dir}} {P : Type*} {L : Γ.PlaquetteSystem P} {p : P} {m : ℕ}

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
/-- The edges between successive visits of less than one round are distinct. -/
theorem edge_entryPoint_injective (hm : m < L.visitCount p) :
    Function.Injective fun i : Fin (m + 1) => Γ.edge (L.entryPoint p i).1 := fun i k h =>
  Fin.ext (L.entryPoint_injOn p (by omega) (by omega)
    (L.eq_of_edge_eq (L.entryPoint_mem_loop p i) (L.entryPoint_mem_loop p k)
      (L.entryPoint_side p i) (L.entryPoint_side p k) h))

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
/-- The edge of the exit of a visit is that of the next entry. -/
theorem edge_exitPoint_eq (i : ℕ) :
    Γ.edge (L.exitPoint (L.entryPoint p i)).1 = Γ.edge (L.entryPoint p (i + 1)).1 := by
  rw [L.entryPoint_succ, L.edge_nextEntry (L.entryPoint_side p i)]

omit [Fintype V] [Fintype E] [DecidableEq E] in
/-- The vertex of each of the first `m` visits is a vertex of the string. -/
theorem vert_mem_stringVertices {i : ℕ} (hi : i < m) :
    Γ.vert (L.entryPoint p i).1 ∈ stringVertices L p m :=
  Finset.mem_image.2 ⟨i, Finset.mem_range.2 hi, rfl⟩

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
/-- The junctions on the edges of the first visits, at the darts of a visit. -/
theorem extend_eq_visitBond_of_lt (hm : m < L.visitCount p) (h : Fin (m + 1) → Σ a b c, T.V a b c)
    (i : Fin m) (d : D) (hd : Γ.vert d = Γ.vert (L.entryPoint p i).1) :
    Function.extend (fun i : Fin (m + 1) => Γ.edge (L.entryPoint p i).1)
        (fun i => some (h i)) (fun _ => none) (Γ.edge d) =
      T.visitBond Γ L (L.entryPoint p i) (h i.succ) (h i.castSucc) d := by
  have hinj := edge_entryPoint_injective hm
  unfold visitBond
  split_ifs with ha hz
  · subst ha
    exact hinj.extend_apply _ _ i.castSucc
  · subst hz
    rw [edge_exitPoint_eq]
    exact hinj.extend_apply _ _ i.succ
  · refine Function.extend_apply' _ _ _ ?_
    rintro ⟨k, hk⟩
    exact L.edge_ne_of_dart_ne L.trivalent (L.entryPoint_mem_loop p i) (L.entryPoint_mem_loop p k)
      (L.entryPoint_side p i) (L.entryPoint_side p k) hd ha hz hk.symm

omit [Fintype E] in
/-- A non-zero term of the network has junctions exactly on the edges of the first visits. -/
theorem bonds_of_prod_stringTensor_ne_zero (hm0 : 0 < m) (hm : m < L.visitCount p) {s : M}
    {ℓ' ℓ : ∀ v, T.LocalConfig Γ v} {g : E → Option (Σ a b c, T.V a b c)}
    (hg : (∏ v, stringTensor B b L p m s v (ℓ' v) (ℓ v) fun d => g (Γ.edge d.1)) ≠ 0) :
    (∀ i : Fin (m + 1), (g (Γ.edge (L.entryPoint p i).1)).isSome) ∧
      ∀ e, (∀ i : Fin (m + 1), Γ.edge (L.entryPoint p i).1 ≠ e) → g e = none := by
  classical
  have hΓ := L.trivalent
  have hv := fun v => Finset.prod_ne_zero_iff.1 hg v (Finset.mem_univ v)
  -- the bonds at a visited vertex
  have hvisit : ∀ i < m, ∃ j' j, ∀ d : {d // Γ.vert d = Γ.vert (L.entryPoint p i).1},
      g (Γ.edge d.1) = T.visitBond Γ L (L.entryPoint p i) j' j d.1 := by
    intro i hi
    have h := hv (Γ.vert (L.entryPoint p i).1)
    rw [stringTensor, if_pos (vert_mem_stringVertices hi)] at h
    rcases loopTensor_ne_zero h with ⟨hW, -⟩ | ⟨k, hk, hkv, -, -, j', j, -, -, hb, -⟩
    · exact absurd (vert_entryPoint_mem p i) hW
    · obtain rfl : k = i :=
        (existsUnique_visit hΓ (vert_entryPoint_mem p i)).unique ⟨hk, hkv⟩ ⟨by omega, rfl⟩
      exact ⟨j', j, hb⟩
  refine ⟨fun i => ?_, fun e he => ?_⟩
  · rcases Nat.lt_or_ge i m with hi | hi
    · obtain ⟨j', j, h⟩ := hvisit i hi
      rw [h ⟨_, rfl⟩, visitBond, if_pos rfl]
      rfl
    · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      obtain rfl : i = Fin.last _ := Fin.ext (by simpa using by omega)
      obtain ⟨j', j, h⟩ := hvisit k (by omega)
      rw [Fin.val_last, ← edge_exitPoint_eq, h ⟨_, L.vert_exitPoint (L.entryPoint_side p k)⟩,
        visitBond]
      split_ifs with h1 h2
      · rfl
      · rfl
      · exact absurd rfl h2
  · obtain ⟨d, rfl⟩ := Γ.edge_surjective e
    by_cases hW : Γ.vert d ∈ stringVertices L p m
    · obtain ⟨i, hi, hiv⟩ := Finset.mem_image.1 hW
      rw [Finset.mem_range] at hi
      obtain ⟨j', j, h⟩ := hvisit i hi
      rw [h ⟨d, hiv.symm⟩, visitBond, if_neg, if_neg]
      · rintro rfl
        exact he ⟨i + 1, by omega⟩ (edge_exitPoint_eq i).symm
      · rintro rfl
        exact he ⟨i, by omega⟩ rfl
    · have h := hv (Γ.vert d)
      rw [stringTensor, if_neg hW] at h
      split_ifs at h with hc
      · have hd := hc.2 ⟨d, rfl⟩
        rw [if_neg] at hd
        · exact hd.1
        · simp only [endEdges, Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨fun e' => he 0 e'.symm, fun e' => he (Fin.last m) e'.symm⟩
      · exact absurd rfl h

/-- The contribution of the junctions `h` on the edges of the first visits to an entry of the
string: the product over the visits of the entries of their matrices between the states of the two
configurations. -/
noncomputable def visitProduct (B : T.Braiding) (b : {dir : E → D // Γ.IsBranching dir})
    (L : Γ.PlaquetteSystem P) (p : P) (s : M) (c' c : (x : E ⊕ V) → T.SiteBasis Γ x)
    (h : Fin (m + 1) → Σ a b c, T.V a b c) : ℂ :=
  ∏ i : Fin m, ∑ y', ∑ y,
    if stateConfig Γ b.1 _ y' = localConfig Γ b.1 c' (Γ.vert (L.entryPoint p i).1) ∧
        stateConfig Γ b.1 _ y = localConfig Γ b.1 c (Γ.vert (L.entryPoint p i).1) then
      T.visitMatrix B Γ b L s (L.entryPoint p i) (y', h i.succ) (y, h i.castSucc)
    else 0

/-- Two configurations agree away from the edges of the first `m` visits of a curve and the
vertices of these visits. -/
def AgreeOff (b : {dir : E → D // Γ.IsBranching dir}) (L : Γ.PlaquetteSystem P) (p : P) (m : ℕ)
    (c' c : (x : E ⊕ V) → T.SiteBasis Γ x) : Prop :=
  (∀ e, (∀ i ≤ m, Γ.edge (L.entryPoint p i).1 ≠ e) →
      T.dartLabel Γ c' (b.1 e) = T.dartLabel Γ c (b.1 e)) ∧
    ∀ v, v ∉ stringVertices L p m → c' (Sum.inr v) = c (Sum.inr v)

omit [Fintype V] [Fintype E] in
/-- An edge of the first visits other than the first and the last has both ends visited. -/
theorem edge_entryPoint_ne {d : D} (hd : Γ.vert d ∉ stringVertices L p m)
    (he : Γ.edge d ∉ endEdges L p m) {k : ℕ} (hk : k ≤ m) :
    Γ.edge (L.entryPoint p k).1 ≠ Γ.edge d := by
  intro h
  simp only [endEdges, Finset.mem_insert, Finset.mem_singleton, not_or] at he
  have hk0 : k ≠ 0 := fun h0 => he.1 (by rw [← h, h0]; rfl)
  have hkm : k ≠ m := fun h0 => he.2 (by rw [← h, h0])
  rcases (Γ.edge_eq_iff _ _).1 h with e | e
  · exact hd (e ▸ vert_mem_stringVertices (by omega))
  · obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
    rw [L.entryPoint_succ, L.nextEntry_dart (L.entryPoint_side p i), Γ.flip_flip] at e
    refine hd (e ▸ ?_)
    rw [L.vert_exitPoint (L.entryPoint_side p i)]
    exact vert_mem_stringVertices (by omega)

omit [Fintype V] [DecidableEq V] [Fintype E] in
/-- The new labels in a non-zero entry of the matrix of a visit: the old ones, except where a
junction shows the new one. -/
theorem stateLabel_eq_elim {x : Γ.SidePoint L.mid L.corner} (hx : x ∈ L.loop p)
    (hx0 : x.2.1 = false) {s : M} {y' y j' j : Σ a b c, T.V a b c}
    (hK : T.visitMatrix B Γ b L s x (y', j') (y, j) ≠ 0) {d : D} (hd : Γ.vert d = Γ.vert x.1) :
    stateLabel Γ b.1 y' d = (T.visitBond Γ L x j' j d).elim (stateLabel Γ b.1 y d)
      (junctionNew (loopAlong Γ b L p (Γ.edge d))) := by
  rcases hb : T.visitBond Γ L x j' j d with _ | k
  · rw [visitBond] at hb
    split_ifs at hb with ha hz
    exact (stateLabel_of_visitMatrix_ne_zero L L.trivalent hx hx0 hK).2.2 d hd ha hz
  · exact (labels_of_visitBond_eq_some L.trivalent hx hx0 hK hb).2.2

omit [Fintype V] [Fintype E] in
/-- The labels at a visit with a non-zero factor. -/
theorem labels_of_visitProduct_ne_zero {s : M} {c' c : (x : E ⊕ V) → T.SiteBasis Γ x}
    {h : Fin (m + 1) → Σ a b c, T.V a b c} (hh : visitProduct B b L p s c' c h ≠ 0) (i : Fin m)
    (d : D) (hd : Γ.vert d = Γ.vert (L.entryPoint p i).1) :
    T.dartLabel Γ c' (b.1 (Γ.edge d)) =
      (T.visitBond Γ L (L.entryPoint p i) (h i.succ) (h i.castSucc) d).elim
        (T.dartLabel Γ c (b.1 (Γ.edge d))) (junctionNew (loopAlong Γ b L p (Γ.edge d))) := by
  obtain ⟨y', -, hy⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    (Finset.prod_ne_zero_iff.1 hh i (Finset.mem_univ _))
  obtain ⟨y, -, hy⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy
  split_ifs at hy with hc
  · have l' : stateLabel Γ b.1 y' d = T.dartLabel Γ c' (b.1 (Γ.edge d)) :=
      congrFun (congrArg Prod.fst hc.1) ⟨d, hd⟩
    have l : stateLabel Γ b.1 y d = T.dartLabel Γ c (b.1 (Γ.edge d)) :=
      congrFun (congrArg Prod.fst hc.2) ⟨d, hd⟩
    rw [← l', ← l]
    exact stateLabel_eq_elim (L.entryPoint_mem_loop p i) (L.entryPoint_side p i) hy hd
  · exact absurd rfl hy

omit [Fintype E] in
/-- The product of the local tensors at the junctions `h` on the edges of the first visits. -/
theorem prod_stringTensor_extend (hm0 : 0 < m) (hm : m < L.visitCount p) (s : M)
    (c' c : (x : E ⊕ V) → T.SiteBasis Γ x) (h : Fin (m + 1) → Σ a b c, T.V a b c) :
    (∏ v, stringTensor B b L p m s v (localConfig Γ b.1 c' v) (localConfig Γ b.1 c v) fun d =>
      Function.extend (fun i : Fin (m + 1) => Γ.edge (L.entryPoint p i).1)
        (fun i => some (h i)) (fun _ => none) (Γ.edge d.1)) =
      open scoped Classical in
      if AgreeOff b L p m c' c then visitProduct B b L p s c' c h else 0 := by
  classical
  have hΓ := L.trivalent
  have hinj := edge_entryPoint_injective hm
  have hin : ∏ v ∈ stringVertices L p m, stringTensor B b L p m s v (localConfig Γ b.1 c' v)
      (localConfig Γ b.1 c v) (fun d =>
        Function.extend (fun i : Fin (m + 1) => Γ.edge (L.entryPoint p i).1)
          (fun i => some (h i)) (fun _ => none) (Γ.edge d.1)) = visitProduct B b L p s c' c h := by
    refine (Finset.prod_bij (fun (i : Fin m) _ => Γ.vert (L.entryPoint p i).1)
      (fun i _ => vert_mem_stringVertices i.isLt) ?_ ?_ fun i _ => ?_).symm
    · intro i _ k _ e
      exact Fin.ext ((existsUnique_visit hΓ (vert_entryPoint_mem (L := L) p i)).unique
        ⟨by omega, rfl⟩ ⟨by omega, e.symm⟩)
    · intro v hv
      obtain ⟨i, hi, hiv⟩ := Finset.mem_image.1 hv
      exact ⟨⟨i, Finset.mem_range.1 hi⟩, Finset.mem_univ _, hiv⟩
    · rw [stringTensor, if_pos (vert_mem_stringVertices i.isLt),
        loopTensor_vert_entryPoint hΓ (by omega)]
      exact (visitTensor_apply (L.entryPoint_mem_loop p i) (L.entryPoint_side p i) s _ _ _
        fun d => extend_eq_visitBond_of_lt hm h i d.1 d.2).symm
  rw [← Finset.prod_mul_prod_compl (stringVertices L p m), hin]
  by_cases hh : visitProduct B b L p s c' c h = 0
  · rw [hh, zero_mul, ite_self]
  -- the new label of an edge with a visited end
  have hlab : ∀ (i : Fin m) (d : D), Γ.vert d = Γ.vert (L.entryPoint p i).1 →
      T.dartLabel Γ c' (b.1 (Γ.edge d)) =
        (Function.extend (fun i : Fin (m + 1) => Γ.edge (L.entryPoint p i).1)
          (fun i => some (h i)) (fun _ => none) (Γ.edge d)).elim
          (T.dartLabel Γ c (b.1 (Γ.edge d))) (junctionNew (loopAlong Γ b L p (Γ.edge d))) :=
    fun i d hd => by
      rw [extend_eq_visitBond_of_lt hm h i d hd]
      exact labels_of_visitProduct_ne_zero hh i d hd
  have hedge : ∀ k : Fin (m + 1), T.dartLabel Γ c' (b.1 (Γ.edge (L.entryPoint p k).1)) =
      junctionNew (loopAlong Γ b L p (Γ.edge (L.entryPoint p k).1)) (h k) := by
    intro k
    have hk := hinj.extend_apply (fun i => some (h i)) (fun _ => none) k
    rcases Nat.lt_or_ge k m with hkm | hkm
    · rw [hlab ⟨k, hkm⟩ _ rfl, hk]
      rfl
    · have hk0 : (k : ℕ) = (k - 1 : ℕ) + 1 := by omega
      have he := edge_exitPoint_eq (L := L) (p := p) (k - 1)
      rw [← hk0] at he
      rw [← he] at hk ⊢
      rw [hlab ⟨k - 1, by omega⟩ _ (L.vert_exitPoint (L.entryPoint_side p _)), hk]
      rfl
  have hend : ∀ e ∈ endEdges L p m, ∃ k : Fin (m + 1), Γ.edge (L.entryPoint p k).1 = e := by
    intro e he
    simp only [endEdges, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl
    exacts [⟨0, rfl⟩, ⟨Fin.last m, rfl⟩]
  have hinner : ∀ d, Γ.vert d ∉ stringVertices L p m → Γ.edge d ∉ endEdges L p m →
      ∀ k : Fin (m + 1), Γ.edge (L.entryPoint p k).1 ≠ Γ.edge d := fun d hd he k =>
    edge_entryPoint_ne hd he (by omega)
  have hcompl : ∏ v ∈ (stringVertices L p m)ᶜ, stringTensor B b L p m s v (localConfig Γ b.1 c' v)
      (localConfig Γ b.1 c v) (fun d =>
        Function.extend (fun i : Fin (m + 1) => Γ.edge (L.entryPoint p i).1)
          (fun i => some (h i)) (fun _ => none) (Γ.edge d.1)) =
      if AgreeOff b L p m c' c then 1 else 0 := by
    split_ifs with hall
    · refine Finset.prod_eq_one fun v hv => ?_
      rw [stringTensor, if_neg (Finset.mem_compl.1 hv), if_pos]
      refine ⟨hall.2 v (Finset.mem_compl.1 hv), fun d => ?_⟩
      have hdv : Γ.vert d.1 ∉ stringVertices L p m := by
        rw [d.2]
        exact Finset.mem_compl.1 hv
      split_ifs with he
      · obtain ⟨k, hk⟩ := hend _ he
        refine ⟨h k, ?_, ?_⟩
        · rw [← hk]
          exact hinj.extend_apply ..
        · simp only [localConfig, ← hk]
          exact hedge k
      · have hn := hinner d.1 hdv he
        exact ⟨Function.extend_apply' _ _ _ fun ⟨k, hk⟩ => hn k hk,
          hall.1 _ fun i hi => hn ⟨i, by omega⟩⟩
    · refine by_contra fun hne => hall ?_
      have hv : ∀ v, v ∉ stringVertices L p m → _ := fun v hv =>
        Finset.prod_ne_zero_iff.1 hne v (Finset.mem_compl.2 hv)
      refine ⟨fun e he => ?_, fun v hvm => ?_⟩
      · have hn : ∀ i : Fin (m + 1), Γ.edge (L.entryPoint p i).1 ≠ e := fun i => he i (by omega)
        by_cases hve : Γ.vert (b.1 e) ∈ stringVertices L p m
        · obtain ⟨i, hi, hiv⟩ := Finset.mem_image.1 hve
          have hl := hlab ⟨i, Finset.mem_range.1 hi⟩ (b.1 e) hiv.symm
          rw [b.2.1 e, Function.extend_apply' _ _ _ fun ⟨k, hk⟩ => hn k hk] at hl
          exact hl
        · have hl := label_of_stringTensor_ne_zero (hv _ hve) ⟨b.1 e, rfl⟩
          simp only [localConfig, b.2.1 e] at hl
          rw [Function.extend_apply' _ _ _ fun ⟨k, hk⟩ => hn k hk] at hl
          exact hl
      · have h2 := hv v hvm
        rw [stringTensor, if_neg hvm] at h2
        split_ifs at h2 with hc
        · exact hc.1
        · exact absurd rfl h2
  rw [hcompl, mul_ite, mul_one, mul_zero]

/-- **The entries of a string with two ends.** -/
theorem tensorNetwork_stringTensor (hm0 : 0 < m) (hm : m < L.visitCount p) (s : M) :
    tensorNetwork Γ b (stringTensor B b L p m s) =
      Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.of fun c' c =>
        open scoped Classical in
        if AgreeOff b L p m c' c then ∑ h : Fin (m + 1) → Σ a b c, T.V a b c,
          visitProduct B b L p s c' c h else 0) := by
  classical
  rw [tensorNetwork]
  congr 2
  funext c' c
  rw [sum_eq_sum_extend (edge_entryPoint_injective hm) _
    fun g hg => bonds_of_prod_stringTensor_ne_zero hm0 hm hg]
  simp only [prod_stringTensor_extend hm0 hm, Finset.sum_ite_irrel, Finset.sum_const_zero]

omit [Fintype V] [Fintype E] [DecidableEq E] in
/-- The first visits are in bijection with their vertices. -/
theorem bijective_stringVertices (hm : m < L.visitCount p) :
    Function.Bijective fun i : Fin m =>
      (⟨_, vert_mem_stringVertices i.isLt⟩ : stringVertices L p m) :=
  ⟨fun i k e => Fin.ext ((existsUnique_visit L.trivalent (vert_entryPoint_mem (L := L) p i)).unique
      ⟨by omega, rfl⟩ ⟨by omega, (congrArg Subtype.val e).symm⟩),
    fun v => by
      obtain ⟨i, hi, hiv⟩ := Finset.mem_image.1 v.2
      exact ⟨⟨i, Finset.mem_range.1 hi⟩, Subtype.ext hiv⟩⟩

/-- The states `X` are those of the configuration `c` at the first `m` visits of the curve `p`. -/
def AreStates (b : {dir : E → D // Γ.IsBranching dir}) (L : Γ.PlaquetteSystem P) (p : P) (m : ℕ)
    (c : (x : E ⊕ V) → T.SiteBasis Γ x) (X : stringVertices L p m → Σ a b c, T.V a b c) : Prop :=
  ∀ v : stringVertices L p m, stateConfig Γ b.1 v.1 (X v) = localConfig Γ b.1 c v.1

omit [Fintype V] [Fintype E] [DecidableEq E] in
/-- The states at the roots of the vertices of the first visits are the states there. -/
theorem forall_isStateAt_iff_areStates {c' c : (x : E ⊕ V) → T.SiteBasis Γ x}
    {X' X : stringVertices L p m → Σ a b c, T.V a b c} :
    (∀ (w : stringVertices L p m) (r : D), Γ.vert r = w → Γ.IsRoot b.1 r →
      T.IsStateAt Γ b.1 c' r (X' w) ∧ T.IsStateAt Γ b.1 c r (X w)) ↔
    AreStates b L p m c' X' ∧ AreStates b L p m c X := by
  have hΓ := L.trivalent
  constructor
  · intro h
    refine ⟨fun v => ?_, fun v => ?_⟩ <;>
    · obtain ⟨r, ⟨hr1, hr2⟩, -⟩ := b.2.existsUnique_isRoot hΓ v.1
      have a1 := h v r hr1 hr2
      rw [isStateAt_iff_localConfig_eq b.2 hΓ hr2, isStateAt_iff_localConfig_eq b.2 hΓ hr2,
        hr1] at a1
      first | exact a1.1.symm | exact a1.2.symm
  · intro h u r hr1 hr2
    rw [isStateAt_iff_localConfig_eq b.2 hΓ hr2, isStateAt_iff_localConfig_eq b.2 hΓ hr2, hr1]
    exact ⟨(h.1 u).symm, (h.2 u).symm⟩

/-- The product of the steps of a string along the first `m` visits, on the states of their
vertices and the junction at the moving end. -/
noncomputable def stringTransfer (B : T.Braiding) (b : {dir : E → D // Γ.IsBranching dir})
    (L : Γ.PlaquetteSystem P) (p : P) (m : ℕ) (s : M) :
    Matrix ((stringVertices L p m → Σ a b c, T.V a b c) × (Σ a b c, T.V a b c))
      ((stringVertices L p m → Σ a b c, T.V a b c) × (Σ a b c, T.V a b c)) ℂ :=
  ((List.ofFn fun i : Fin m => liftAt
    (⟨_, vert_mem_stringVertices i.isLt⟩ : stringVertices L p m)
    (T.visitMatrix B Γ b L s (L.entryPoint p i))).reverse).prod

omit [Fintype V] [Fintype E] in
/-- The sum of the entries of the transfer matrix between the states of two configurations. -/
theorem sum_stringTransfer (hm : m < L.visitCount p) (s : M)
    (c' c : (x : E ⊕ V) → T.SiteBasis Γ x) :
    (∑ X' : stringVertices L p m → Σ a b c, T.V a b c,
      ∑ X : stringVertices L p m → Σ a b c, T.V a b c,
        if ∀ (w : stringVertices L p m) (r : D), Γ.vert r = w → Γ.IsRoot b.1 r →
            T.IsStateAt Γ b.1 c' r (X' w) ∧ T.IsStateAt Γ b.1 c r (X w) then
          ∑ ψ' : Σ a b c, T.V a b c, ∑ ψ : Σ a b c, T.V a b c,
            stringTransfer B b L p m s (X', ψ') (X, ψ)
        else 0) =
      ∑ h : Fin (m + 1) → Σ a b c, T.V a b c, visitProduct B b L p s c' c h := by
  have hΓ := L.trivalent
  have hw := bijective_stringVertices hm
  have htr : ∀ X' X : stringVertices L p m → Σ a b c, T.V a b c,
      ∑ ψ' : Σ a b c, T.V a b c, ∑ ψ : Σ a b c, T.V a b c,
        stringTransfer B b L p m s (X', ψ') (X, ψ) =
      ∑ h : Fin (m + 1) → Σ a b c, T.V a b c, ∏ i : Fin m,
        T.visitMatrix B Γ b L s (L.entryPoint p i)
          (X' ⟨_, vert_mem_stringVertices i.isLt⟩, h i.succ)
          (X ⟨_, vert_mem_stringVertices i.isLt⟩, h i.castSucc) := by
    intro X' X
    have hoff : ∀ u, (∀ i : Fin m,
        (⟨_, vert_mem_stringVertices i.isLt⟩ : stringVertices L p m) ≠ u) → X' u = X u :=
      fun u hu => absurd (hw.2 u) fun ⟨i, hi⟩ => hu i hi
    simp only [stringTransfer, prod_liftAt_apply _ hw.1, if_pos hoff]
    refine Eq.trans (Finset.sum_congr rfl fun ψ' _ => Finset.sum_comm) (Finset.sum_comm.trans ?_)
    refine Finset.sum_congr rfl fun h _ => ?_
    simp only [ite_and, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  have hst : ∀ (c : (x : E ⊕ V) → T.SiteBasis Γ x) (X : stringVertices L p m → Σ a b c, T.V a b c),
      AreStates b L p m c X ↔
        ∀ i : Fin m, stateConfig Γ b.1 _ (X ⟨_, vert_mem_stringVertices i.isLt⟩) =
          localConfig Γ b.1 c (Γ.vert (L.entryPoint p i).1) :=
    fun c X => ⟨fun h i => h ⟨_, vert_mem_stringVertices i.isLt⟩, fun h v => by
      obtain ⟨i, rfl⟩ := hw.2 v
      exact h i⟩
  simp only [htr, forall_isStateAt_iff_areStates, hst, ← forall_and]
  refine Eq.trans (b := ∑ h : Fin (m + 1) → Σ a b c, T.V a b c,
    ∑ X' : stringVertices L p m → Σ a b c, T.V a b c,
      ∑ X : stringVertices L p m → Σ a b c, T.V a b c, ∏ i : Fin m,
        if stateConfig Γ b.1 _ (X' ⟨_, vert_mem_stringVertices i.isLt⟩) =
              localConfig Γ b.1 c' (Γ.vert (L.entryPoint p i).1) ∧
            stateConfig Γ b.1 _ (X ⟨_, vert_mem_stringVertices i.isLt⟩) =
              localConfig Γ b.1 c (Γ.vert (L.entryPoint p i).1) then
          T.visitMatrix B Γ b L s (L.entryPoint p i)
            (X' ⟨_, vert_mem_stringVertices i.isLt⟩, h i.succ)
            (X ⟨_, vert_mem_stringVertices i.isLt⟩, h i.castSucc)
        else 0) ?_ ?_
  · simp only [Finset.prod_ite_zero, Finset.mem_univ, forall_const]
    symm
    refine Eq.trans (Finset.sum_comm.trans (Finset.sum_congr rfl fun X' _ => Finset.sum_comm)) ?_
    refine Finset.sum_congr rfl fun X' _ => Finset.sum_congr rfl fun X _ => ?_
    split_ifs <;> simp
  · refine Finset.sum_congr rfl fun h _ => ?_
    let w := Equiv.ofBijective _ hw
    rw [visitProduct, Fintype.prod_sum]
    refine Fintype.sum_equiv (Equiv.arrowCongr w (Equiv.refl _)).symm _ _ fun X' => ?_
    rw [Fintype.prod_sum]
    exact Fintype.sum_equiv (Equiv.arrowCongr w (Equiv.refl _)).symm _ _ fun X => rfl

end FurtherNotions.WalkerWang
