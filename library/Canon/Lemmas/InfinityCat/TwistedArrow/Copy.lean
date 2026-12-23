import Canon.AlgebraicTopology.SimplicialSet.CategoryOfSimplices

/-!
# The two copies of a vertex in a doubled simplex

The doubling `edgewise ⦋m⦌ = ⦋m⦌ᵒᵖ ⋆ ⦋m⦌` has two copies of every vertex `a` of `⦋m⦌`, at the
positions `m - a` and `m + 1 + a`. The doubling of a map keeps the halves and acts on vertices.

## Main definitions and results

* `SimplexCategory.leftCopy`, `SimplexCategory.rightCopy`: the two copies.
* `SimplexCategory.exists_comp_edgewise_map_eq`: factorisation through the doubling of a
  monomorphism.
-/

universe u

open CategoryTheory MonoidalCategory Simplicial Opposite

namespace SimplexCategory

variable {d m : SimplexCategory}

/-- A monotone map with values in the range of a monomorphism factors through it. -/
lemma exists_comp_eq_of_forall_mem_range {a b : SimplexCategory} (e : a ⟶ b)
    (he : StrictMono e.toOrderHom) (y : d ⟶ b)
    (hy : ∀ i, ∃ j, e.toOrderHom j = y.toOrderHom i) : ∃ z : d ⟶ a, z ≫ e = y := by
  choose f hf using hy
  refine ⟨Hom.mk ⟨f, fun i j h => he.le_iff_le.1 ?_⟩, ?_⟩
  · rw [hf, hf]
    exact y.toOrderHom.monotone h
  · ext i : 3
    exact hf i

/-- Maps into the source of a monomorphism are determined by their composites with it. -/
lemma comp_injective {a b : SimplexCategory} (e : a ⟶ b) (he : StrictMono e.toOrderHom)
    {z w : d ⟶ a} (h : z ≫ e = w ≫ e) : z = w := by
  ext i : 3
  exact he.injective (congrArg (fun f : d ⟶ b => f.toOrderHom i) h)

/-- The copy of a vertex in the first half of the doubled simplex. -/
def leftCopy (a : Fin (m.len + 1)) : Fin ((edgewise.obj m).len + 1) :=
  (AugmentedSimplexCategory.inl' (rev.obj m) m).toOrderHom a.rev

/-- The copy of a vertex in the second half of the doubled simplex. -/
def rightCopy (a : Fin (m.len + 1)) : Fin ((edgewise.obj m).len + 1) :=
  (AugmentedSimplexCategory.inr' m m).toOrderHom a

/-- The position of the first copy. -/
lemma leftCopy_val (a : Fin (m.len + 1)) : (leftCopy a : ℕ) = m.len - a := by
  rw [leftCopy, AugmentedSimplexCategory.inl'_eval]
  simp [Fin.val_rev]

/-- The position of the second copy. -/
lemma rightCopy_val (a : Fin (m.len + 1)) : (rightCopy a : ℕ) = m.len + 1 + a := by
  rw [rightCopy, AugmentedSimplexCategory.inr'_eval]
  simp [Nat.add_comm]

/-- The first half precedes the second one. -/
lemma leftCopy_lt_rightCopy (a b : Fin (m.len + 1)) : leftCopy a < rightCopy b := by
  rw [Fin.lt_def, leftCopy_val, rightCopy_val]
  omega

/-- The order of the first copies is reversed. -/
lemma leftCopy_lt_leftCopy {a b : Fin (m.len + 1)} : leftCopy a < leftCopy b ↔ b < a := by
  rw [Fin.lt_def, leftCopy_val, leftCopy_val, Fin.lt_def]
  omega

/-- The order of the second copies. -/
lemma rightCopy_lt_rightCopy {a b : Fin (m.len + 1)} : rightCopy a < rightCopy b ↔ a < b := by
  rw [Fin.lt_def, rightCopy_val, rightCopy_val, Fin.lt_def]
  omega

/-- The first copies of different vertices differ. -/
lemma leftCopy_injective : Function.Injective (leftCopy (m := m)) := fun a b h => by
  refine Fin.ext ?_
  have := congrArg Fin.val h
  rw [leftCopy_val, leftCopy_val] at this
  omega

/-- The second copies of different vertices differ. -/
lemma rightCopy_injective : Function.Injective (rightCopy (m := m)) := fun a b h => by
  refine Fin.ext ?_
  have := congrArg Fin.val h
  rw [rightCopy_val, rightCopy_val] at this
  omega

/-- Every position is one of the two copies of a vertex. -/
lemma exists_copy (p : Fin ((edgewise.obj m).len + 1)) :
    (∃ a, leftCopy a = p) ∨ ∃ a, rightCopy a = p := by
  have hp : (p : ℕ) < m.len + m.len + 1 + 1 := p.isLt
  by_cases h : (p : ℕ) ≤ m.len
  · refine Or.inl ⟨⟨m.len - p, by omega⟩, Fin.ext ?_⟩
    rw [leftCopy_val]
    dsimp
    omega
  · refine Or.inr ⟨⟨(p : ℕ) - (m.len + 1), by omega⟩, Fin.ext ?_⟩
    rw [rightCopy_val]
    dsimp
    omega

/-- The doubling of a map on the first copies. -/
lemma edgewise_map_leftCopy (f : d ⟶ m) (a : Fin (d.len + 1)) :
    (edgewise.map f).toOrderHom (leftCopy a) = leftCopy (f.toOrderHom a) := by
  have h := congrArg WithInitial.down (AugmentedSimplexCategory.inl_comp_tensorHom
    (show WithInitial.of (rev.obj d) ⟶ .of (rev.obj m) from rev.map f)
    (show WithInitial.of d ⟶ .of m from f))
  have h' := congrArg (fun g => (Hom.toOrderHom g) a.rev) h
  refine h'.trans ?_
  change (AugmentedSimplexCategory.inl' (rev.obj m) m).toOrderHom
    ((rev.map f).toOrderHom a.rev) = _
  rw [rev_map_apply, Fin.rev_rev]
  rfl

/-- The doubling of a map on the second copies. -/
lemma edgewise_map_rightCopy (f : d ⟶ m) (a : Fin (d.len + 1)) :
    (edgewise.map f).toOrderHom (rightCopy a) = rightCopy (f.toOrderHom a) := by
  have h := congrArg WithInitial.down (AugmentedSimplexCategory.inr_comp_tensorHom
    (show WithInitial.of (rev.obj d) ⟶ .of (rev.obj m) from rev.map f)
    (show WithInitial.of d ⟶ .of m from f))
  exact congrArg (fun g => (Hom.toOrderHom g) a) h

/-- The doubling of a monomorphism is one. -/
lemma strictMono_edgewise_map (f : d ⟶ m) (hf : StrictMono f.toOrderHom) :
    StrictMono (edgewise.map f).toOrderHom := by
  intro p q hpq
  rcases exists_copy p with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;> rcases exists_copy q with ⟨b, rfl⟩ | ⟨b, rfl⟩ <;>
    simp only [edgewise_map_leftCopy, edgewise_map_rightCopy]
  · exact leftCopy_lt_leftCopy.2 (hf (leftCopy_lt_leftCopy.1 hpq))
  · exact leftCopy_lt_rightCopy _ _
  · exact absurd hpq (leftCopy_lt_rightCopy b a).asymm
  · exact rightCopy_lt_rightCopy.2 (hf (rightCopy_lt_rightCopy.1 hpq))

/-- A face map is strictly monotone. -/
lemma strictMono_δ {n : ℕ} (j : Fin (n + 2)) : StrictMono (δ j).toOrderHom :=
  Fin.strictMono_succAbove j

/-- The inclusion of the first half is a monomorphism. -/
lemma strictMono_inl' : StrictMono (AugmentedSimplexCategory.inl' (rev.obj m) m).toOrderHom := by
  intro a b hab
  rw [← Fin.rev_rev a, ← Fin.rev_rev b]
  exact leftCopy_lt_leftCopy.2 (Fin.rev_lt_rev.2 hab)

/-- The inclusion of the second half is a monomorphism. -/
lemma strictMono_inr' : StrictMono (AugmentedSimplexCategory.inr' m m).toOrderHom :=
  fun _ _ hab => rightCopy_lt_rightCopy.2 hab

/-- The first half is natural. -/
lemma inl'_comp_edgewise_map (f : d ⟶ m) :
    AugmentedSimplexCategory.inl' (rev.obj d) d ≫ edgewise.map f =
      rev.map f ≫ AugmentedSimplexCategory.inl' (rev.obj m) m :=
  congrArg WithInitial.down (AugmentedSimplexCategory.inl_comp_tensorHom
    (show WithInitial.of (rev.obj d) ⟶ .of (rev.obj m) from rev.map f)
    (show WithInitial.of d ⟶ .of m from f))

/-- The second half is natural. -/
lemma inr'_comp_edgewise_map (f : d ⟶ m) :
    AugmentedSimplexCategory.inr' d d ≫ edgewise.map f =
      f ≫ AugmentedSimplexCategory.inr' m m :=
  congrArg WithInitial.down (AugmentedSimplexCategory.inr_comp_tensorHom
    (show WithInitial.of (rev.obj d) ⟶ .of (rev.obj m) from rev.map f)
    (show WithInitial.of d ⟶ .of m from f))

/-- A map to a doubled simplex whose values are copies of vertices in the image of a monomorphism
factors through its doubling. -/
lemma exists_comp_edgewise_map_eq {l : SimplexCategory} (f : d ⟶ m)
    (hf : StrictMono f.toOrderHom) (y : l ⟶ edgewise.obj m)
    (hy : ∀ i a, leftCopy a = y.toOrderHom i ∨ rightCopy a = y.toOrderHom i →
      ∃ c, f.toOrderHom c = a) : ∃ z, z ≫ edgewise.map f = y := by
  refine exists_comp_eq_of_forall_mem_range _ (strictMono_edgewise_map f hf) y fun i => ?_
  rcases exists_copy (y.toOrderHom i) with ⟨a, ha⟩ | ⟨a, ha⟩
  · obtain ⟨c, rfl⟩ := hy i a (Or.inl ha)
    exact ⟨leftCopy c, (edgewise_map_leftCopy f c).trans ha⟩
  · obtain ⟨c, rfl⟩ := hy i a (Or.inr ha)
    exact ⟨rightCopy c, (edgewise_map_rightCopy f c).trans ha⟩

/-- A map through a doubling takes values at copies of vertices in the image. -/
lemma exists_of_comp_edgewise_map {l : SimplexCategory} (f : d ⟶ m) (z : l ⟶ edgewise.obj d)
    (i : Fin (l.len + 1)) {a : Fin (m.len + 1)}
    (h : leftCopy a = (z ≫ edgewise.map f).toOrderHom i ∨
      rightCopy a = (z ≫ edgewise.map f).toOrderHom i) : ∃ c, f.toOrderHom c = a := by
  change leftCopy a = (edgewise.map f).toOrderHom (z.toOrderHom i) ∨
    rightCopy a = (edgewise.map f).toOrderHom (z.toOrderHom i) at h
  rcases exists_copy (z.toOrderHom i) with ⟨c, hc⟩ | ⟨c, hc⟩ <;> rw [← hc] at h <;>
    refine ⟨c, ?_⟩
  · rw [edgewise_map_leftCopy] at h
    rcases h with h | h
    · exact (leftCopy_injective h).symm
    · exact absurd h (leftCopy_lt_rightCopy _ _).ne'
  · rw [edgewise_map_rightCopy] at h
    rcases h with h | h
    · exact absurd h (leftCopy_lt_rightCopy _ _).ne
    · exact (rightCopy_injective h).symm

/-- A map through the doubling of a face with values in the first half comes from that half. -/
lemma exists_inl'_comp_eq {l : SimplexCategory} (f : d ⟶ m)
    (z : l ⟶ edgewise.obj d) (w : l ⟶ m)
    (h : z ≫ edgewise.map f = w ≫ AugmentedSimplexCategory.inl' (rev.obj m) m) :
    ∃ z' : l ⟶ d, z' ≫ AugmentedSimplexCategory.inl' (rev.obj d) d = z ∧ z' ≫ rev.map f = w := by
  obtain ⟨z', hz'⟩ := exists_comp_eq_of_forall_mem_range
    (AugmentedSimplexCategory.inl' (rev.obj d) d) strictMono_inl' z fun i => by
      rcases exists_copy (z.toOrderHom i) with ⟨c, hc⟩ | ⟨c, hc⟩
      · exact ⟨c.rev, hc⟩
      · have e : (edgewise.map f).toOrderHom (z.toOrderHom i) =
            (AugmentedSimplexCategory.inl' (rev.obj m) m).toOrderHom (w.toOrderHom i) :=
          congrArg (fun g : l ⟶ edgewise.obj m => g.toOrderHom i) h
        rw [← hc, edgewise_map_rightCopy, ← Fin.rev_rev (w.toOrderHom i)] at e
        exact absurd e (leftCopy_lt_rightCopy _ _).ne'
  refine ⟨z', hz', comp_injective _ strictMono_inl' ?_⟩
  exact (((Category.assoc _ _ _).trans (congrArg (z' ≫ ·) (inl'_comp_edgewise_map f).symm)).trans
    (Category.assoc _ _ _).symm).trans ((congrArg (· ≫ edgewise.map f) hz').trans h)

/-- A map through the doubling of a face with values in the second half comes from that half. -/
lemma exists_inr'_comp_eq {l : SimplexCategory} (f : d ⟶ m)
    (z : l ⟶ edgewise.obj d) (w : l ⟶ m)
    (h : z ≫ edgewise.map f = w ≫ AugmentedSimplexCategory.inr' m m) :
    ∃ z' : l ⟶ d, z' ≫ AugmentedSimplexCategory.inr' d d = z ∧ z' ≫ f = w := by
  obtain ⟨z', hz'⟩ := exists_comp_eq_of_forall_mem_range
    (AugmentedSimplexCategory.inr' d d) strictMono_inr' z fun i => by
      rcases exists_copy (z.toOrderHom i) with ⟨c, hc⟩ | ⟨c, hc⟩
      · have e : (edgewise.map f).toOrderHom (z.toOrderHom i) =
            (AugmentedSimplexCategory.inr' m m).toOrderHom (w.toOrderHom i) :=
          congrArg (fun g : l ⟶ edgewise.obj m => g.toOrderHom i) h
        rw [← hc, edgewise_map_leftCopy] at e
        exact absurd e (leftCopy_lt_rightCopy _ _).ne
      · exact ⟨c, hc⟩
  refine ⟨z', hz', comp_injective _ strictMono_inr' ?_⟩
  exact (((Category.assoc _ _ _).trans (congrArg (z' ≫ ·) (inr'_comp_edgewise_map f).symm)).trans
    (Category.assoc _ _ _).symm).trans ((congrArg (· ≫ edgewise.map f) hz').trans h)

end SimplexCategory
