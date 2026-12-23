import Canon.Lemmas.Graph.SmallNorm.Extended
import Canon.Lemmas.Graph.SmallNorm.Spider

/-!
# Recognising a model graph from coordinates

* `SmallNormGraph.iso_or_iso_of_nat`: an injective numbering with downward closed range that
  carries the adjacency numbers identifies a graph with a model on `Fin n` or on `ℕ`.
* `SmallNormGraph.Spider.eq_of_pos`: adjacency numbers read on the coordinates of a spider.
* `SmallNormGraph.Spider.exists_embedding`: vertices with prescribed coordinates.
* `SmallNormGraph.Spider.relabel`: renaming the arms.
-/

namespace SmallNormGraph

variable {V : Type*} {A : V → V → ℕ}

/-- Two vertices are joined in the support exactly when their adjacency number is not `0`. -/
theorem support_adj_iff (symm : ∀ v w, A v w = A w v) (loopless : ∀ v, A v v = 0) {v w : V} :
    (support A).Adj v w ↔ A v w ≠ 0 := by
  rw [support, SimpleGraph.fromRel_adj, symm w v, or_self]
  exact and_iff_right_of_imp fun h e => h (e ▸ loopless v)

/-- In a graph without multiple edges the adjacency number is read on the support. -/
theorem eq_of_adj_iff (symm : ∀ v w, A v w = A w v) (loopless : ∀ v, A v v = 0)
    (simple : ∀ v w, A v w ≤ 1) {v w : V} {m : ℕ} (hm : m ≤ 1)
    (h : (support A).Adj v w ↔ m = 1) : A v w = m := by
  rw [support_adj_iff symm loopless] at h
  have := simple v w
  by_cases h1 : m = 1
  · have := h.2 h1; omega
  · have : A v w = 0 := by_contra fun h2 => h1 (h.1 h2)
    omega

/-- An injective numbering with range the numbers below `n` identifies the graph with a model. -/
theorem iso_of_nat_range {B : ℕ → ℕ → ℕ} (g : V → ℕ) (hg : Function.Injective g)
    (hB : ∀ v w, A v w = B (g v) (g w)) {n : ℕ} (hn : ∀ i, (∃ v, g v = i) ↔ i < n) :
    Iso A (onFin B n) := by
  have hbij : Function.Bijective (fun v => (⟨g v, (hn _).1 ⟨v, rfl⟩⟩ : Fin n)) := by
    refine ⟨fun v w h => hg (Fin.ext_iff.1 h), fun i => ?_⟩
    obtain ⟨v, hv⟩ := (hn i).2 i.2
    exact ⟨v, Fin.ext hv⟩
  refine ⟨(Equiv.ofBijective _ hbij).symm, fun a b => ?_⟩
  rw [hB]
  exact congr_arg₂ B (congrArg Fin.val ((Equiv.ofBijective _ hbij).apply_symm_apply a))
    (congrArg Fin.val ((Equiv.ofBijective _ hbij).apply_symm_apply b))

/-- An injective numbering with downward closed range identifies the graph with a model on
`Fin n` or on the natural numbers. -/
theorem iso_or_iso_of_nat {B : ℕ → ℕ → ℕ} (g : V → ℕ) (hg : Function.Injective g)
    (hdown : ∀ v i, i ≤ g v → ∃ w, g w = i) (hB : ∀ v w, A v w = B (g v) (g w)) :
    (∃ n, (∀ i, (∃ v, g v = i) ↔ i < n) ∧ Iso A (onFin B n)) ∨ Iso A B := by
  classical
  by_cases h : ∃ i, ¬ ∃ v, g v = i
  · refine .inl ⟨Nat.find h, ?_⟩
    have hr : ∀ i, (∃ v, g v = i) ↔ i < Nat.find h := fun i =>
      ⟨fun ⟨v, hv⟩ => Nat.lt_of_not_le fun hle => Nat.find_spec h (hdown v _ (hv ▸ hle)),
        fun hi => not_not.1 (Nat.find_min h hi)⟩
    exact ⟨hr, iso_of_nat_range g hg hB hr⟩
  · have hbij : Function.Bijective g := ⟨hg, fun i => not_not.1 (not_exists.1 h i)⟩
    refine .inr ⟨(Equiv.ofBijective g hbij).symm, fun a b => ?_⟩
    rw [hB]
    exact congr_arg₂ B ((Equiv.ofBijective g hbij).apply_symm_apply a)
      ((Equiv.ofBijective g hbij).apply_symm_apply b)

variable {G : SimpleGraph V} {ι : Type*} {c : V} {a : ι → V} {κ : V → Option (ι × ℕ)}

/-- Renaming the arms of a spider. -/
theorem Spider.relabel (h : Spider G c a κ) {ι' : Type*} (e : ι ≃ ι') :
    Spider G c (a ∘ e.symm) (fun v => (κ v).map (Prod.map e id)) where
  inj v w hvw := h.inj (Option.map_injective
    (e.injective.prodMap Function.injective_id) hvw)
  center := by simp [h.center]
  first i := by simp [h.first]
  pos v i k hv := by
    obtain ⟨⟨j, l⟩, hjl, hjl'⟩ := Option.map_eq_some_iff.1 hv
    simp only [Prod.map_apply, id, Prod.mk.injEq] at hjl'
    exact hjl'.2 ▸ h.pos v j l hjl
  adj v w := by
    rw [h.adj]
    rcases κ v with _ | ⟨i, k⟩ <;> rcases κ w with _ | ⟨j, l⟩ <;> simp [SpiderAdj]
  down v i k hv l hl hlk := by
    obtain ⟨⟨j, m⟩, hjm, hjm'⟩ := Option.map_eq_some_iff.1 hv
    simp only [Prod.map_apply, id, Prod.mk.injEq] at hjm'
    obtain ⟨rfl, rfl⟩ := hjm'
    obtain ⟨w, hw⟩ := h.down v j m hjm l hl hlk
    exact ⟨w, by simp [hw]⟩

/-- The arm `i` of the spider has a vertex at distance `k` from the centre. -/
def Reaches (κ : V → Option (ι × ℕ)) (i : ι) (k : ℕ) : Prop :=
  ∃ v, κ v = some (i, k)

/-- Occupied positions of an arm are downward closed. -/
theorem Spider.reaches_of_le (h : Spider G c a κ) {i : ι} {k l : ℕ} (hr : Reaches κ i k)
    (hl : 1 ≤ l) (hlk : l ≤ k) : Reaches κ i l :=
  hr.elim fun v hv => h.down v i k hv l hl hlk

/-- An arm without a vertex at position `k` has none beyond. -/
theorem Spider.lt_of_not_reaches (h : Spider G c a κ) {i : ι} {k : ℕ} (hk : 1 ≤ k)
    (hr : ¬ Reaches κ i k) {v : V} {l : ℕ} (hv : κ v = some (i, l)) : l < k :=
  Nat.lt_of_not_le fun hle => hr (h.reaches_of_le ⟨v, hv⟩ hk hle)

/-- The first position of every arm is occupied. -/
theorem Spider.reaches_one (h : Spider G c a κ) (i : ι) : Reaches κ i 1 :=
  ⟨a i, h.first i⟩

/-- Reaching is carried along a renaming of the arms. -/
theorem reaches_relabel {ι' : Type*} (κ : V → Option (ι × ℕ)) (e : ι ≃ ι') (i : ι') (k : ℕ) :
    Reaches (fun v => (κ v).map (Prod.map e id)) i k ↔ Reaches κ (e.symm i) k := by
  refine exists_congr fun v => ?_
  rcases h : κ v with _ | ⟨j, l⟩
  · simp [h]
  · simp [h, Equiv.eq_symm_apply]

/-- Adjacency numbers of a graph without multiple edges read on the coordinates of a spider. -/
theorem Spider.eq_of_pos (h : Spider (support A) c a κ) (symm : ∀ v w, A v w = A w v)
    (loopless : ∀ v, A v v = 0) (simple : ∀ v w, A v w ≤ 1) (P : Option (ι × ℕ) → Prop)
    (hP : ∀ v, P (κ v)) {W : Type*} (B : W → W → ℕ) (hB1 : ∀ i j, B i j ≤ 1)
    (pos : Option (ι × ℕ) → W)
    (hpos : ∀ k l, P k → P l → (SpiderAdj k l ↔ B (pos k) (pos l) = 1)) (v w : V) :
    A v w = B (pos (κ v)) (pos (κ w)) :=
  eq_of_adj_iff symm loopless simple (hB1 _ _) ((h.adj v w).trans (hpos _ _ (hP v) (hP w)))

/-- A finite set of occupied coordinates containing the edges of a model gives a copy of that
model inside the graph. -/
theorem Spider.exists_embedding (h : Spider (support A) c a κ) (symm : ∀ v w, A v w = A w v)
    (loopless : ∀ v, A v v = 0) {W : Type*} (B : W → W → ℕ) (hB1 : ∀ i j, B i j ≤ 1)
    (key : W → Option (ι × ℕ)) (hkey : Function.Injective key)
    (hex : ∀ i, ∃ v, κ v = key i) (hedge : ∀ i j, B i j = 1 → SpiderAdj (key i) (key j)) :
    ∃ f : W ↪ V, ∀ i j, B i j ≤ A (f i) (f j) := by
  choose f hf using hex
  refine ⟨⟨f, fun i j hij => hkey (by rw [← hf i, ← hf j, hij])⟩, fun i j => ?_⟩
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (hB1 i j) with h0 | h1
  · simp [h0]
  · rw [h1]
    refine Nat.pos_of_ne_zero ((support_adj_iff symm loopless).1 ((h.adj _ _).2 ?_))
    show SpiderAdj (κ (f i)) (κ (f j))
    rw [hf, hf]
    exact hedge i j h1

end SmallNormGraph
