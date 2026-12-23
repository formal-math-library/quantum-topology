/-
The facets of a product collar.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.StackColouring
import Canon.Lemmas.LinkPoly.FoamEvaluation.MembraneFans

/-!
# The facets next to a bounding web

Near a bounding plane the four triangles over a segment of the web meet pairwise along regular
edges, so a triangle with a vertex in the plane lies in the facet of the side over a segment at
that point, and gets the pigments of this segment.

* `GlFoam.facet_collar_side`: the facet of the triangles next to the ends of a segment.
* `GlFoam.exists_segment_of_height`: the statement for one collar.
* `GlFoam.FoamBetween.exists_segment_of_top`, `GlFoam.FoamBetween.exists_segment_of_bottom`: the
  statements for the two planes.
-/

namespace GlFoam

open Triangulation

/-- The two triangles of a fan at the sides over the ends of a segment lie in the facet of its
first triangle. -/
theorem facet_collar_side {F : Foam ((ℝ × ℝ) × ℝ)} {Γ : PlaneWeb}
    {a b : Fin Γ.numEdges → ℝ × ℝ} (hab : ∀ e, s(a e, b e) = s(Γ.tail e, Γ.head e)) {z z' : ℝ}
    (hz : z ≠ z') (fan : Fin Γ.numEdges × Fin 4 → Fin F.numTriangles)
    (r : Fin Γ.numEdges → Fin 4 → Fin 3)
    (hr : ∀ e j k, F.vertex (fan (e, j)) (k + r e j) = collarFan (a e) (b e) z z' j k)
    (hcover : ∀ t k, (F.vertex t k).2 = z → t ∈ Set.range fan)
    (e : Fin Γ.numEdges) (x : ℝ × ℝ) (j : Fin 4) (hj : (j = 1 ∧ x = b e) ∨ (j = 3 ∧ x = a e)) :
    F.facet (fan (e, j)) = F.facet (fan (e, 0)) := by
  classical
  have hmid : ∀ e, (1 / 2 : ℝ) • (a e + b e) = (1 / 2 : ℝ) • (Γ.tail e + Γ.head e) := fun e => by
    rcases Sym2.eq_iff.1 (hab e) with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · rw [h₁, h₂]
    · rw [h₁, h₂, add_comm]
  have hne : ∀ e, a e ≠ b e := fun e h => by
    rcases Sym2.eq_iff.1 (hab e) with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact Γ.tail_ne_head e (by rw [← h₁, ← h₂, h])
    · exact Γ.tail_ne_head e (by rw [← h₁, ← h₂, h])
  set mid : Fin Γ.numEdges → (ℝ × ℝ) × ℝ := fun e => ((1 / 2 : ℝ) • (a e + b e), (z + z') / 2)
  have hmz : (z + z') / 2 ≠ z := fun h => hz (by linarith)
  have hmz' : (z + z') / 2 ≠ z' := fun h => hz (by linarith)
  have hside : ∀ e' j', (j' = 0 ∧ (x = a e' ∨ x = b e')) ∨ (j' = 1 ∧ x = b e') ∨
      (j' = 3 ∧ x = a e') → ∃ i, edge F.vertex (fan (e', j'), i) = s(mid e', (x, z)) := by
    intro e' j' h'
    have key : ∀ i i', i' = i + 1 → collarFan (a e') (b e') z z' j' i = (x, z) ∧
        collarFan (a e') (b e') z z' j' i' = mid e' ∨
        collarFan (a e') (b e') z z' j' i = mid e' ∧
          collarFan (a e') (b e') z z' j' i' = (x, z) →
        ∃ i, edge F.vertex (fan (e', j'), i) = s(mid e', (x, z)) := by
      intro i i' hi hh
      refine ⟨i + r e' j', ?_⟩
      unfold edge tail head
      dsimp only
      rw [hr, add_right_comm, hr, ← hi]
      rcases hh with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> rw [h₁, h₂]
      exact Sym2.eq_swap
    rcases h' with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact key 2 0 rfl (Or.inr ⟨rfl, rfl⟩)
    · exact key 1 2 rfl (Or.inl ⟨rfl, rfl⟩)
    · exact key 2 0 rfl (Or.inr ⟨rfl, rfl⟩)
    · exact key 1 2 rfl (Or.inl ⟨rfl, rfl⟩)
  obtain ⟨i₀, h₀⟩ := hside e 0 (Or.inl ⟨rfl, hj.elim (fun h => Or.inr h.2) fun h => Or.inl h.2⟩)
  obtain ⟨i₁, h₁⟩ := hside e j (Or.inr (hj.imp id id))
  have hfan : fan (e, 0) ≠ fan (e, j) := fun h => by
    have h2 : Finset.univ.image (F.vertex (fan (e, 0))) =
        Finset.univ.image (F.vertex (fan (e, j))) := by rw [h]
    have hmem : ∀ j' i, collarFan (a e) (b e) z z' j' i ∈
        Finset.univ.image (F.vertex (fan (e, j'))) := fun j' i =>
      Finset.mem_image.2 ⟨i + r e j', Finset.mem_univ _, hr e j' i⟩
    rcases hj with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · have hx := hmem 0 0
      rw [h2] at hx
      obtain ⟨i, -, hi⟩ := Finset.mem_image.1 hx
      obtain ⟨l, rfl⟩ : ∃ l, i = l + r e 1 := ⟨i - r e 1, by omega⟩
      rw [hr] at hi
      obtain rfl | rfl | rfl : l = 0 ∨ l = 1 ∨ l = 2 := by omega
      · simp [collarFan, (hne e).symm] at hi
      · simp [collarFan, hz.symm] at hi
      · simp [collarFan, hmz] at hi
    · have hx := hmem 0 1
      rw [h2] at hx
      obtain ⟨i, -, hi⟩ := Finset.mem_image.1 hx
      obtain ⟨l, rfl⟩ : ∃ l, i = l + r e 3 := ⟨i - r e 3, by omega⟩
      rw [hr] at hi
      obtain rfl | rfl | rfl : l = 0 ∨ l = 1 ∨ l = 2 := by omega
      · simp [collarFan, hz.symm] at hi
      · simp [collarFan, hne e] at hi
      · simp [collarFan, hmz] at hi
  refine Quot.sound ⟨hfan.symm, i₁, i₀, h₁.trans h₀.symm, ?_⟩
  rw [Triangulation.IsRegular, Finset.card_eq_two]
  refine ⟨(fan (e, j), i₁), (fan (e, 0), i₀), fun h => hfan (congrArg Prod.fst h).symm, ?_⟩
  ext s
  simp only [sidesAlong, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton]
  refine ⟨fun hs => ?_, fun hs => ?_⟩
  swap
  · rcases hs with rfl | rfl
    exacts [rfl, h₀.trans h₁.symm]
  rw [h₁] at hs
  have hends : ∀ y ∈ ({tail F.vertex s, head F.vertex s} : Finset _),
      y = mid e ∨ y = (x, z) := by
    intro y hy
    have : y ∈ edge F.vertex s := by simpa [edge] using hy
    rw [hs] at this
    simpa using this
  obtain ⟨⟨e', j'⟩, hf⟩ : s.1 ∈ Set.range fan := by
    have : (x, z) ∈ edge F.vertex s := by rw [hs]; simp
    rcases (Sym2.mem_iff.1 (by simpa [edge] using this)) with h | h
    · exact hcover s.1 s.2 (by rw [show F.vertex s.1 s.2 = (x, z) from h.symm])
    · exact hcover s.1 (s.2 + 1) (by rw [show F.vertex s.1 (s.2 + 1) = (x, z) from h.symm])
  obtain ⟨l, hl⟩ : ∃ l, s.2 = l + r e' j' := ⟨s.2 - r e' j', by omega⟩
  have ht : tail F.vertex s = collarFan (a e') (b e') z z' j' l := by
    rw [tail, ← hf, hl]; exact hr e' j' l
  have hh : head F.vertex s = collarFan (a e') (b e') z z' j' (l + 1) := by
    rw [head, ← hf, hl, add_right_comm]; exact hr e' j' (l + 1)
  have hm := hends _ (by simp : tail F.vertex s ∈ _)
  have hm' := hends _ (by simp : head F.vertex s ∈ _)
  rw [ht] at hm
  rw [hh] at hm'
  have hs' : s(collarFan (a e') (b e') z z' j' l, collarFan (a e') (b e') z z' j' (l + 1)) =
      s(mid e, (x, z)) := by rw [← ht, ← hh]; exact hs
  have hee : e' = e := by
    apply middle_inj Γ
    rw [← hmid, ← hmid]
    obtain rfl | rfl | rfl | rfl : j' = 0 ∨ j' = 1 ∨ j' = 2 ∨ j' = 3 := by omega
    all_goals
      obtain rfl | rfl | rfl : l = 0 ∨ l = 1 ∨ l = 2 := by omega
    all_goals
      simp [collarFan, mid, hmz.symm, hmz'.symm, hz.symm] at hs'
    all_goals simp only [one_div, smul_add]; tauto
  subst e'
  have hsj : s.1 = fan (e, j) ∨ s.1 = fan (e, 0) := by
    rw [← hf]
    obtain rfl | rfl | rfl | rfl : j' = 0 ∨ j' = 1 ∨ j' = 2 ∨ j' = 3 := by omega
    all_goals
      obtain rfl | rfl | rfl : l = 0 ∨ l = 1 ∨ l = 2 := by omega
    all_goals
      rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp [collarFan, mid, hmz.symm, hmz'.symm, hz.symm, hne e, (hne e).symm] at hs' ⊢
  have hinj : ∀ u u' : Fin F.numTriangles × Fin 3, u.1 = u'.1 →
      edge F.vertex u = edge F.vertex u' → u = u' := by
    intro u u' hu he
    refine Prod.ext hu ?_
    unfold edge tail head at he
    rw [hu] at he
    rcases Sym2.eq_iff.1 he with ⟨h, -⟩ | ⟨h, h'⟩
    · exact F.vertex_injective _ h
    · have e₁ := F.vertex_injective _ h
      have e₂ := F.vertex_injective _ h'
      omega
  rcases hsj with h | h
  · exact Or.inl (hinj _ _ h (hs.trans h₁.symm))
  · exact Or.inr (hinj _ _ h (hs.trans h₀.symm))

/-- In a product collar at the height `z`, with fans over the segments from `a e` to `b e`, a
triangle with a vertex in the plane lies in the facet of the first triangle of a fan at that
point. -/
theorem exists_segment_of_height {F : Foam ((ℝ × ℝ) × ℝ)} {Γ : PlaneWeb}
    {a b : Fin Γ.numEdges → ℝ × ℝ} (hab : ∀ e, s(a e, b e) = s(Γ.tail e, Γ.head e)) {z z' : ℝ}
    (hz : z ≠ z') (fan : Fin Γ.numEdges × Fin 4 → Fin F.numTriangles)
    (r : Fin Γ.numEdges → Fin 4 → Fin 3)
    (hr : ∀ e j k, F.vertex (fan (e, j)) (k + r e j) = collarFan (a e) (b e) z z' j k)
    (hcover : ∀ t k, (F.vertex t k).2 = z → t ∈ Set.range fan)
    (t : Fin F.numTriangles) (k : Fin 3) (hk : (F.vertex t k).2 = z) :
    ∃ e, (Γ.tail e = (F.vertex t k).1 ∨ Γ.head e = (F.vertex t k).1) ∧
      F.facet t = F.facet (fan (e, 0)) := by
  classical
  have hmz : (z + z') / 2 ≠ z := fun h => hz (by linarith)
  have hadj := facet_collar_side hab hz fan r hr hcover
  obtain ⟨⟨e, j⟩, rfl⟩ := hcover t k hk
  obtain ⟨l, rfl⟩ : ∃ l, k = l + r e j := ⟨k - r e j, by omega⟩
  rw [hr] at hk ⊢
  refine ⟨e, ?_, ?_⟩
  · have : (collarFan (a e) (b e) z z' j l).1 = a e ∨
        (collarFan (a e) (b e) z z' j l).1 = b e := by
      obtain rfl | rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
      all_goals obtain rfl | rfl | rfl : l = 0 ∨ l = 1 ∨ l = 2 := by omega
      all_goals simp [collarFan, hmz, hz.symm] at hk ⊢
    rcases Sym2.eq_iff.1 (hab e) with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> rw [← h₁, ← h₂] <;>
      rcases this with h | h <;> simp [h]
  · obtain rfl | rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
    · rfl
    · exact hadj e (b e) 1 (Or.inl ⟨rfl, rfl⟩)
    · obtain rfl | rfl | rfl : l = 0 ∨ l = 1 ∨ l = 2 := by omega
      all_goals simp [collarFan, hmz, hz.symm] at hk
    · exact hadj e (a e) 3 (Or.inr ⟨rfl, rfl⟩)

namespace FoamBetween

variable {Γ₀ Γ₁ Γ₂ : PlaneWeb}

/-- A triangle with a vertex in the upper plane lies in the facet over a segment at that point. -/
theorem exists_segment_of_top (F : FoamBetween Γ₀ Γ₁) (t : Fin F.numTriangles) (k : Fin 3)
    (hk : (F.vertex t k).2 = 1) :
    ∃ e, (Γ₁.tail e = (F.vertex t k).1 ∨ Γ₁.head e = (F.vertex t k).1) ∧
      F.toFoam.facet t = F.toFoam.facet (F.topSide e).1 := by
  obtain ⟨ε, hε, fan, hfan, hcover⟩ := F.upper_collar
  choose _hth r hr using hfan
  obtain ⟨e, he, hf⟩ := exists_segment_of_height (F := F.toFoam) (fun _ => rfl)
    (z := 1) (z' := 1 - ε) ((sub_lt_self _ hε.1).ne') fan r hr hcover t k hk
  refine ⟨e, he, hf.trans ?_⟩
  have e₀ := hr e 0 0
  have e₁ := hr e 0 1
  rw [zero_add] at e₀
  rw [add_comm] at e₁
  have ht : tail F.vertex (fan (e, 0), r e 0) = (Γ₁.tail e, 1) := e₀
  have hh : head F.vertex (fan (e, 0), r e 0) = (Γ₁.head e, 1) := e₁
  obtain ⟨e', he'⟩ := F.exists_topSide.choose_spec.2.1 (fan (e, 0), r e 0)
    (by rw [ht]) (by rw [hh])
  obtain rfl : e' = e := Γ₁.eq_of_ends (by
    have h₁ := (F.topSide_spec e').1
    have h₂ := (F.topSide_spec e').2.1
    rw [show F.topSide e' = (fan (e, 0), r e 0) from he'.symm, ht] at h₁
    rw [show F.topSide e' = (fan (e, 0), r e 0) from he'.symm, hh] at h₂
    simp only [Prod.mk.injEq, and_true] at h₁ h₂
    rw [h₁, h₂])
  exact congrArg F.toFoam.facet (congrArg Prod.fst he')

/-- A triangle with a vertex in the lower plane lies in the facet over a segment at that point. -/
theorem exists_segment_of_bottom (G : FoamBetween Γ₁ Γ₂) (t : Fin G.numTriangles) (k : Fin 3)
    (hk : (G.vertex t k).2 = 0) :
    ∃ e, (Γ₁.tail e = (G.vertex t k).1 ∨ Γ₁.head e = (G.vertex t k).1) ∧
      G.toFoam.facet t = G.toFoam.facet (G.bottomSide e).1 := by
  obtain ⟨ε, hε, fan, hfan, hcover⟩ := G.lower_collar
  choose _hth r hr using hfan
  obtain ⟨e, he, hf⟩ := exists_segment_of_height (F := G.toFoam) (fun _ => Sym2.eq_swap)
    (z := 0) (z' := ε) hε.1.ne fan r hr hcover t k hk
  refine ⟨e, he, hf.trans ?_⟩
  have e₀ := hr e 0 0
  have e₁ := hr e 0 1
  rw [zero_add] at e₀
  rw [add_comm] at e₁
  have ht : tail G.vertex (fan (e, 0), r e 0) = (Γ₁.head e, 0) := e₀
  have hh : head G.vertex (fan (e, 0), r e 0) = (Γ₁.tail e, 0) := e₁
  obtain ⟨e', he'⟩ := (exists_bottomSide G).choose_spec.2.1 (fan (e, 0), r e 0)
    (by rw [ht]) (by rw [hh])
  obtain rfl : e' = e := Γ₁.eq_of_ends (by
    have h₁ := (G.bottomSide_spec e').1
    have h₂ := (G.bottomSide_spec e').2.1
    rw [show G.bottomSide e' = (fan (e, 0), r e 0) from he'.symm, ht] at h₁
    rw [show G.bottomSide e' = (fan (e, 0), r e 0) from he'.symm, hh] at h₂
    simp only [Prod.mk.injEq, and_true] at h₁ h₂
    rw [h₁, h₂])
  exact congrArg G.toFoam.facet (congrArg Prod.fst he')

end FoamBetween

end GlFoam
