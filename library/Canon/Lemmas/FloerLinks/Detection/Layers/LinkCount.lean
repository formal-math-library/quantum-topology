/-
Layered squares on a curve of any number of circles: the layers and the count of their top states.
-/
import Canon.Lemmas.Grid.CubicalTiles.ExactSides

/-!
# Layers of a layered chain on a curve of any number of circles

The levels of a layered system of tiles are layers, each over the cells of the lower ones, and
their top states are, starting from all states, the states that are top in all tiles of lower
level (`Grid.Diagram.IsLayeredSystem.exists_level_isLayer`).  No Alexander grading and no
condition on the number of components enters.  For a layered chain of squares exact on the
negative side of its signs, the signed count of the last of these sets is not zero
(`Grid.Cubical.Records.exists_isLayeredSystem_sum_sign_ne_zero`).
-/

namespace Grid

variable {n : ℕ} {ι : Type*}

/-- The states with one point in each positive and none in each negative tile of level below
`j`. -/
def levelTopStates (T : ι → RectB n) (σ : ι → ℤˣ) (lev : ι → ℕ) (j : ℕ) :
    Set (Equiv.Perm (Fin n)) :=
  {x | ∀ t, lev t < j → (tileColumns (T t) x).card = if σ t = 1 then 1 else 0}

/-- Below level `0` there is no condition. -/
theorem levelTopStates_zero (T : ι → RectB n) (σ : ι → ℤˣ) (lev : ι → ℕ) :
    levelTopStates T σ lev 0 = Set.univ := by
  ext x
  simp [levelTopStates]

/-- Above all levels these are the top states. -/
theorem levelTopStates_eq_topStates [Fintype ι] (T : ι → RectB n) (σ : ι → ℤˣ) (lev : ι → ℕ)
    {j : ℕ} (hj : ∀ t, lev t < j) : levelTopStates T σ lev j = topStates T σ Set.univ := by
  ext x
  simp [levelTopStates, topStates, hj]

namespace Diagram

variable [Fintype ι] {G : Diagram n} {T : ι → RectB n} {σ : ι → ℤˣ} {a : ι → ℤ} {lev : ι → ℕ}

/-- **Every level is a layer** over the cells of the lower levels, and carries the top states of
the lower levels to those of one level more. -/
theorem IsLayeredSystem.exists_level_isLayer (h : G.IsLayeredSystem T σ a lev) (j : ℕ) :
    ∃ (r : ℕ) (T' : Fin r → RectB n) (σ' : Fin r → ℤˣ) (a' : Fin r → ℤ),
      IsLayer (layeredCells G T lev j) T' σ' a' ∧
        layeredCells G T lev j ∪ cornerCells T' = layeredCells G T lev (j + 1) ∧
        topStates T' σ' (levelTopStates T σ lev j) = levelTopStates T σ lev (j + 1) := by
  set e := (Fintype.equivFin {t // lev t = j}).symm
  have hsum : ∀ f : ι → ℤ, ∑ k, f (e k) = ∑ t ∈ Finset.univ.filter (fun t => lev t = j), f t :=
    fun f => (e.sum_comp fun t : {t // lev t = j} => f t).trans
      (Finset.sum_subtype _ (fun t => by simp) f).symm
  have hcor : ∀ p, p ∈ cornerCells (fun k => T (e k)) ↔ ∃ t, lev t = j ∧ IsTileCorner (T t) p :=
    fun p => ⟨fun ⟨k, hk⟩ => ⟨_, (e k).2, hk⟩,
      fun ⟨t, ht, hp⟩ => ⟨e.symm ⟨t, ht⟩, by simpa using hp⟩⟩
  refine ⟨_, fun k => T (e k), fun k => σ (e k), fun k => a (e k),
    ⟨fun k p hp => ⟨?_, ?_⟩, fun p hp => ?_, fun p hp hp' => ?_⟩, ?_, ?_⟩
  · rintro (hm | ⟨t', -, ht'⟩)
    · exact h.free_marks _ p hm hp
    · exact h.free _ t' p ht' hp
  · rintro ⟨k', hk'⟩
    exact h.free _ _ p hk' hp
  · rw [hsum fun t => (σ t : ℤ) * cornerChain (T t) p]
    exact h.balanced j p hp
  · rw [hsum fun t => a t * cornerChain (T t) p]
    exact h.weights j p hp' ((hcor p).1 hp)
  · ext p
    simp only [layeredCells, Set.mem_union, Set.mem_ofPred_eq, hcor, Nat.lt_succ_iff_lt_or_eq,
      or_and_right, exists_or, or_assoc]
  · ext x
    simp only [topStates, levelTopStates, Set.mem_ofPred_eq, Nat.lt_succ_iff_lt_or_eq]
    refine ⟨fun ⟨h₁, h₂⟩ t ht => ht.elim (h₁ t) fun ht' => by simpa using h₂ (e.symm ⟨t, ht'⟩),
      fun hx => ⟨fun t ht => hx t (.inl ht), fun k => hx _ (.inr (e k).2)⟩⟩

end Diagram

namespace Cubical

variable [Fintype ι] {cols rows : Fin n → Vertex} {G : Diagram n} {S : Finset Vertex}
  {next : Equiv.Perm Vertex} {sq : ι → Square} {τ : ι → ℤˣ} {a : ι → ℤ} {lev : ι → ℕ}
  {lo hi : Vertex}

open Classical in
/-- **The count of a layered chain on any curve.**  A layered chain of distinct squares, exact on
the negative side of its signs in a box, gives a layered system of the diagram of the curve whose
signed count of top states is not zero. -/
theorem Records.exists_isLayeredSystem_sum_sign_ne_zero (h : Records G cols rows S next)
    (hcv : IsCurve S next) (hc : IsLayeredChain S next sq τ a lev) (hsq : Function.Injective sq)
    (hlt : lo.x < hi.x ∧ lo.y < hi.y ∧ lo.z < hi.z) (hbox : ∀ v ∈ S, v ∈ box lo hi)
    (hinner : ∀ t, (sq t).IsInner lo hi)
    (hused : ∀ v ∈ S, v.level % 2 = 1 → ∃ t, (sq t).IsRowEnd v)
    (hside : IsExactSide lo hi sq τ) :
    ∃ (T : ι → RectB n) (σ : ι → ℤˣ) (a' : ι → ℤ), G.IsLayeredSystem T σ a' lev ∧
      ∑ x ∈ Finset.univ.filter (fun x => x ∈ topStates T σ Set.univ),
        (Equiv.Perm.sign x : ℤ) ≠ 0 := by
  obtain ⟨T, σ, a', hT, hσ, hsys⟩ := h.exists_isLayeredSystem hcv hc
  exact ⟨T, σ, a', hsys,
    h.sum_sign_ne_zero_of_isExactSide hsq hlt hbox hinner hused hT hσ hside⟩

end Cubical

end Grid
