/-
The matching of the marks of two closed diagrams given by a matching of the marks inside.
-/
import Canon.Lemmas.FurtherTheorems.TangleCobordism.ClosureDatum
import Canon.Lemmas.FurtherTheorems.TangleCobordism.Matching

/-!
# The matching of the marks of two closed diagrams

Two marked tangle diagrams are closed by the mirror image of one marked tangle diagram.  A matching
of their marks and the identity of the marks outside are a matching of the marks of the two closed
diagrams.

## Main definitions

* `FurtherTheorems.TangleCobordism.IsMarkMatching`: a relation matches the marks of two diagrams.
* `FurtherTheorems.TangleCobordism.ClosureDatum.matchMarks`: the matching of the marks of the closed
  diagrams.
-/

open KhovanovRozansky FurtherTheorems.TangleMovie

namespace FurtherTheorems.TangleCobordism

variable {a b : ℕ} {ε : Fin a ⊕ Fin b → Bool} {D₀ D D' : MarkedCode ε}

/-- The relation `R` matches some marks of two marked diagrams, and the end points with
themselves. -/
structure IsMarkMatching (R : D.Mark → D'.Mark → Prop) : Prop where
  right_unique : ∀ y z z', R y z → R y z' → z = z'
  left_unique : ∀ y y' z, R y z → R y' z → y = y'
  boundary : ∀ q, R (D.marking.boundaryMark _ q) (D'.marking.boundaryMark _ q)

/-- A matching of marks, read backwards. -/
theorem IsMarkMatching.flip {R : D.Mark → D'.Mark → Prop} (h : IsMarkMatching R) :
    IsMarkMatching (flip R) :=
  ⟨fun z y y' h1 h2 => h.left_unique y y' z h1 h2, fun z z' y h1 h2 => h.right_unique y z z' h1 h2,
    h.boundary⟩

namespace ClosureDatum

variable {X Y : Σ P : Diagram.PD, P.Orientation} {m : LinkMarking X} {m' : LinkMarking Y}
  (c : ClosureDatum D₀ D m) (c' : ClosureDatum D₀ D' m') {R : D.Mark → D'.Mark → Prop}

/-- An end point of the mirror image is the one of the inside. -/
theorem mark₀_boundaryMark (q : Fin a ⊕ Fin b) :
    c.mark₀ (D₀.marking.boundaryMark _ q) = c.mark₁ (D.marking.boundaryMark _ q) :=
  (c.mark_eq_iff _ _).2 ⟨q, rfl, rfl⟩

/-- The arcs of the closed diagram are those of the inside and those of the mirror image,
reversed. -/
theorem exists_arc {x : m.MarkVar × m.MarkVar} (hx : x ∈ m.linkArcs) :
    (∃ y ∈ D₀.arcs, x = (c.mark₀ y.2, c.mark₀ y.1)) ∨
      ∃ y ∈ D.arcs, x = (c.mark₁ y.1, c.mark₁ y.2) := by
  obtain ⟨r, rfl⟩ := List.get_of_mem hx
  obtain ⟨q, hq⟩ := c.factor.symm.surjective (.inr (.inl r))
  have h : m.ends (.inr (.inl r)) = [(m.linkArcs.get r).1, (m.linkArcs.get r).2] := rfl
  have hk : m.kind (.inr (.inl r)) = .inr (.inl ()) := rfl
  rw [← hq] at h hk
  rcases q with (d | j | j) | (d | j | j)
  · exact absurd ((c.kind₀ _).symm.trans hk) Sum.inl_ne_inr
  · rw [c.ends₀] at h
    exact Or.inl ⟨_, List.get_mem _ j, Prod.ext (List.head_eq_of_cons_eq h).symm
      (List.head_eq_of_cons_eq (List.tail_eq_of_cons_eq h)).symm⟩
  · exact absurd (Sum.inr.inj ((c.kind₀ _).symm.trans hk)) Sum.inr_ne_inl
  · exact absurd ((c.kind₁ _).symm.trans hk) Sum.inl_ne_inr
  · rw [c.ends₁] at h
    exact Or.inr ⟨_, List.get_mem _ j, Prod.ext (List.head_eq_of_cons_eq h).symm
      (List.head_eq_of_cons_eq (List.tail_eq_of_cons_eq h)).symm⟩
  · exact absurd (Sum.inr.inj ((c.kind₁ _).symm.trans hk)) Sum.inr_ne_inl

/-- The same mark of the mirror image, or related marks of the inside. -/
def Related (R : D.Mark → D'.Mark → Prop) (x : m.MarkVar) (x' : m'.MarkVar) : Prop :=
  (∃ z, c.mark₀ z = x ∧ c'.mark₀ z = x') ∨ ∃ y y', R y y' ∧ c.mark₁ y = x ∧ c'.mark₁ y' = x'

variable {c c'}

/-- The marks of the inside are related as before. -/
theorem related_mark₁_iff (hR : IsMarkMatching R) {y : D.Mark} {y' : D'.Mark} :
    c.Related c' R (c.mark₁ y) (c'.mark₁ y') ↔ R y y' := by
  constructor
  · rintro (⟨z, h1, h2⟩ | ⟨z, z', h, h1, h2⟩)
    · obtain ⟨q, rfl, rfl⟩ := (c.mark_eq_iff _ _).1 h1
      obtain ⟨q', h3, rfl⟩ := (c'.mark_eq_iff _ _).1 h2
      obtain rfl := Sum.inl.inj h3
      exact hR.boundary q
    · rwa [← c.mark₁_injective h1, ← c'.mark₁_injective h2]
  · exact fun h => Or.inr ⟨y, y', h, rfl, rfl⟩

/-- A mark of the mirror image is related to itself only. -/
theorem related_mark₀_iff (hR : IsMarkMatching R) {z : D₀.Mark} {x' : m'.MarkVar} :
    c.Related c' R (c.mark₀ z) x' ↔ c'.mark₀ z = x' := by
  constructor
  · rintro (⟨z', h1, rfl⟩ | ⟨y, y', h, h1, rfl⟩)
    · rw [c.mark₀_injective h1]
    · obtain ⟨q, rfl, rfl⟩ := (c.mark_eq_iff _ _).1 h1.symm
      rw [mark₀_boundaryMark, hR.right_unique _ _ _ h (hR.boundary q)]
  · rintro rfl
    exact Or.inl ⟨z, rfl, rfl⟩

/-- Related marks, read backwards. -/
theorem related_flip_iff {x : m.MarkVar} {x' : m'.MarkVar} :
    c'.Related c (flip R) x' x ↔ c.Related c' R x x' := by
  simp only [Related, flip]
  exact or_congr (exists_congr fun _ => and_comm)
    (exists_comm.trans (exists_congr fun _ => exists_congr fun _ => and_congr_right fun _ =>
      and_comm))

/-- A mark is related to one mark at most. -/
theorem Related.right_unique (hR : IsMarkMatching R) {x : m.MarkVar} {x' x'' : m'.MarkVar}
    (h : c.Related c' R x x') (h' : c.Related c' R x x'') : x' = x'' := by
  have key : ∀ {z x''}, c.Related c' R (c.mark₀ z) x'' → c'.mark₀ z = x'' :=
    (related_mark₀_iff hR).1
  rcases h with ⟨z, rfl, rfl⟩ | ⟨y, y', h, rfl, rfl⟩
  · exact key h'
  · rcases h' with ⟨z, h1, rfl⟩ | ⟨z, z', h', h1, rfl⟩
    · exact (key (h1 ▸ Or.inr ⟨y, y', h, rfl, rfl⟩)).symm
    · rw [hR.right_unique _ _ _ h (c.mark₁_injective h1 ▸ h')]

/-- The matching of the marks of the closed diagrams: the marks of the mirror image with themselves,
those of the inside as before. -/
noncomputable def matchMarks (c : ClosureDatum D₀ D m) (c' : ClosureDatum D₀ D' m')
    (hR : IsMarkMatching R) : m.MarkVar ≃. m'.MarkVar :=
  pequivOfRel (c.Related c' R) (fun _ _ _ h h' => h.right_unique hR h')
    fun _ _ _ h h' => (related_flip_iff.2 h).right_unique hR.flip (related_flip_iff.2 h')

/-- Marks are matched when they are related. -/
theorem mem_matchMarks {hR : IsMarkMatching R} {x : m.MarkVar} {x' : m'.MarkVar} :
    x' ∈ c.matchMarks c' hR x ↔ c.Related c' R x x' :=
  mem_pequivOfRel

end ClosureDatum

end FurtherTheorems.TangleCobordism
