import Canon.Lemmas.InfinityCat.JoinExtension

/-!
# Properties of chains of paths in a join

A property of the chains of paths in the chains of the join `Δ[n + 1] ⋆ P` that is natural in the
chain holds everywhere as soon as it holds on the faces, on the chains of paths through all the
levels and on those that continue into the cone on a chain of `P`.

## Main results

* `InfinityCat.ConeCylinder.join_induction`.
-/

universe v u

open CategoryTheory Simplicial Opposite CoherentNerve

namespace InfinityCat.ConeCylinder

variable {Q : Type (max u v)} [Category.{max u v} Q] {n : ℕ}

/-- A natural property holds on the join if it does on the faces and on the two kinds of chains
of paths through all the levels. -/
theorem join_induction
    (motive : ∀ (r : ℕ) (_ : ComposableArrows (WithInitial Q × Fin (n + 2)) r)
      (i j : Level.{v} r) (d : SimplexCategoryᵒᵖ), (Chains i j).obj d → Prop)
    (hpush : ∀ {l r : ℕ} (f : ⦋l⦌ ⟶ ⦋r⦌) (x : ComposableArrows (WithInitial Q × Fin (n + 2)) r),
      x ∈ (join Q (n + 1)).obj (op ⦋r⦌) → ∀ i j d (s : (Chains i j).obj d),
        motive r x _ _ d (Chains.push (vertexMap f) s) ↔
          motive l (x.whiskerLeft (SimplexCategory.toCat.map f).toFunctor) i j d s)
    (hp : ∀ {r : ℕ} x, x ∈ (joinFaces Q n).obj (op ⦋r⦌) → ∀ i j d s, motive r x i j d s)
    (hs : ∀ d q, motive (n + 1) (starChain Q n) ⟨0⟩ ⟨Fin.last (n + 1)⟩ d q)
    (hb : ∀ (m : ℕ) (ρ : ComposableArrows Q m) (j : Level.{v} m) d
      (b : (Chains (cubeVertex n ⟨0⟩) (topVertex n)).obj d) t,
      motive _ (joinChain n ρ) _ _ d (glue (j := j) b t))
    {r : ℕ} (x : ComposableArrows (WithInitial Q × Fin (n + 2)) r)
    (hx : x ∈ (join Q (n + 1)).obj (op ⦋r⦌)) (i j : Level.{v} r) (d : SimplexCategoryᵒᵖ)
    (s : (Chains i j).obj d) : motive r x i j d s := by
  have congr : ∀ {r : ℕ} (y : ComposableArrows (WithInitial Q × Fin (n + 2)) r) {d}
      {p q : Σ a b : Level.{v} r, (Chains a b).obj d}, p = q →
        motive r y p.1 p.2.1 d p.2.2 → motive r y q.1 q.2.1 d q.2.2 := by
    rintro r y d p _ rfl h
    exact h
  have hknown : ∀ {r : ℕ} {y : ComposableArrows (WithInitial Q × Fin (n + 2)) r},
      y ∈ (join Q (n + 1)).obj (op ⦋r⦌) → ∀ {a b d} (t : (Chains a b).obj d),
        Family.IsKnown (joinFaces Q n) y t → motive r y a b d t := fun {r y} hy {a b d} t ht => by
    obtain ⟨f, hf, hf'⟩ := Chains.exists_retraction t
    exact congr y (Chains.sigma_push_eq (vertexMap f) t fun k v hv => hf' v ⟨k, hv⟩)
      ((hpush f y hy a b d t).2 (hp _ (ht r f hf) a b d t))
  -- the chain of all levels
  have hstar : ∀ a b d (q : (Chains a b).obj d), motive (n + 1) (starChain Q n) a b d q := by
    intro a b d q
    by_cases h : ∃ c, c ∉ Chains.support q
    · obtain ⟨c, hc⟩ := h
      exact hknown starChain_mem q (isKnown_starChain_of_notMem hc)
    push_neg at h
    obtain rfl : a = ⟨0⟩ := le_antisymm (Chains.le_of_mem_support (h _)) (Fin.zero_le _)
    obtain rfl : b = ⟨Fin.last (n + 1)⟩ :=
      le_antisymm (Fin.le_last _) (Chains.mem_support_le (h _))
    exact hs d q
  -- the chains of all levels followed by a chain of the base
  have hjoin : ∀ m (ρ : ComposableArrows Q m) a b d (t : (Chains a b).obj d),
      motive _ (joinChain n ρ) a b d t := by
    intro m ρ a b d t
    by_cases h : ∃ c, levelVertex n m c ∉ Chains.support t
    · obtain ⟨c, hc⟩ := h
      exact hknown (joinChain_mem ρ) t (isKnown_joinChain_of_notMem hc)
    push_neg at h
    obtain rfl : a = levelVertex n m ⟨0⟩ :=
      le_antisymm (Chains.le_of_mem_support (h _)) (Fin.zero_le _)
    rcases eq_levelVertex_or_baseVertex b with ⟨c, rfl⟩ | ⟨c, rfl⟩
    · obtain ⟨q, rfl⟩ := exists_push_levelVertex t
      refine (hpush (levelsIncl n m) (joinChain n ρ) (joinChain_mem ρ) _ c d q).2 ?_
      rw [joinChain_levelsIncl]
      exact hstar _ c d q
    · rw [← glue_parts t]
      exact hb m ρ c d _ _
  by_cases hP : x ∈ (punctured Q (n + 1)).obj (op ⦋r⦌)
  · exact hp x ⟨hP, hx⟩ i j d s
  by_cases hall : ∀ k, (x.obj k).1 = .star
  · obtain ⟨h, rfl⟩ := exists_eq_starChain x hall
    exact (hpush h _ starChain_mem i j d s).1 (hstar _ _ d _)
  · obtain ⟨p, hb', hρ⟩ := exists_raiseTo x hall
    rw [eq_joinChain_joinIndex x hx p.1 hb' p.2 hρ]
    exact (hpush _ _ (joinChain_mem p.2) i j d s).1 (hjoin r p.2 _ _ d _)

end InfinityCat.ConeCylinder
