import Canon.Published2.GluingPattern.Labelling
import Canon.Published2.Pseudomanifold.Boundary
import Canon.Published2.Pseudomanifold.WithBoundary
import Canon.Published2.SimplicialComplex.Generated

/-!
# The simplicial complex of a labelled gluing pattern

The labels of a gluing pattern determine it, and its tetrahedra form a pseudomanifold with boundary
whose boundary consists of the boundary triangles of the pattern.
-/

namespace Published2.GluingPattern

variable {τ β V : Type*} {P : GluingPattern τ β} {v : τ → Fin 4 → V} {w : β → Fin 3 → V}

theorem triangleLabel_inl (t : τ) (a : Fin 4) {c : Fin 4} (hc : c ≠ a) :
    triangleLabel v w (.inl (t, a)) c = some (v t c) :=
  Function.update_of_ne hc _ _

theorem triangleLabel_inr (b : β) (c : Fin 3) :
    triangleLabel v w (.inr b) c.castSucc = some (w b c) :=
  Fin.snoc_castSucc (α := fun _ => Option V) _ _ _

theorem triangleLabel_apex (f : (τ × Fin 4) ⊕ β) : triangleLabel v w f (apex f) = none := by
  rcases f with ⟨t, a⟩ | b
  · exact Function.update_self _ _ _
  · exact Fin.snoc_last (n := 3) (α := fun _ => Option V) none (some ∘ w b)

namespace IsLabelling

/-- Two vertices of a triangle have different labels. -/
theorem triangleLabel_injective (h : IsLabelling P v w) (f : (τ × Fin 4) ⊕ β) :
    Function.Injective (triangleLabel v w f) := by
  intro c c' hc
  have := (h.triangleLabel_comp_iff f f (Equiv.swap c c')).1 <| funext fun x => by
    rcases eq_or_ne x c with rfl | h₁
    · simpa using hc.symm
    · rcases eq_or_ne x c' with rfl | h₂
      · simpa using hc
      · simp [Equiv.swap_apply_of_ne_of_ne h₁ h₂]
  rcases this with h | h
  · exact Equiv.swap_eq_one_iff.1 h.2
  · exact (P.partner_ne f h.1.symm).elim

/-- The four vertices of a tetrahedron have different labels. -/
theorem injective (h : IsLabelling P v w) (t : τ) : Function.Injective (v t) := by
  intro c c' hc
  obtain ⟨a, h₁, h₂⟩ : ∃ a, c ≠ a ∧ c' ≠ a := by
    clear hc
    revert c c'
    decide
  refine h.triangleLabel_injective (.inl (t, a)) ?_
  rw [triangleLabel_inl t a h₁, triangleLabel_inl t a h₂, hc]

/-- Glued triangles have the same labels. -/
theorem triangleLabel_partner (h : IsLabelling P v w) (f : (τ × Fin 4) ⊕ β) :
    triangleLabel v w (P.partner f) ∘ P.vertexMap f = triangleLabel v w f :=
  (h.triangleLabel_comp_iff f _ _).2 (.inr ⟨rfl, rfl⟩)

/-- The labels determine the gluing pattern. -/
theorem unique {Q : GluingPattern τ β} (hP : IsLabelling P v w) (hQ : IsLabelling Q v w) :
    P = Q := by
  have h (f) : P.partner f = Q.partner f ∧ P.vertexMap f = Q.vertexMap f :=
    ((hQ.triangleLabel_comp_iff f _ _).1 (hP.triangleLabel_partner f)).resolve_left fun h =>
      P.partner_ne f h.1
  obtain ⟨p, m⟩ := P
  obtain ⟨q, n⟩ := Q
  obtain rfl : p = q := funext fun f => (h f).1
  obtain rfl : m = n := funext fun f => (h f).2
  rfl

/-- A tetrahedron that contains the vertices of a face of another one is glued to it there. -/
theorem eq_or_exists_partner (h : IsLabelling P v w) {t t' : τ} {a : Fin 4}
    (ht : ∀ c ≠ a, v t c ∈ Set.range (v t')) :
    t' = t ∨ ∃ a', P.partner (.inl (t, a)) = .inl (t', a') := by
  choose! g hg using ht
  have hinj : Set.InjOn g {c | c ≠ a} := fun c hc c' hc' e =>
    h.injective t ((hg c hc).symm.trans ((congrArg _ e).trans (hg c' hc')))
  obtain ⟨σ, hσ⟩ : ∃ σ : Equiv.Perm (Fin 4), ∀ c ≠ a, σ c = g c := by
    obtain ⟨σ, hσ⟩ := Finset.exists_equiv_extend_of_card_eq (t := Finset.univ) (s := {c | c ≠ a})
      (f := g) (by simp) (Finset.subset_univ _) (by simpa using hinj)
    exact ⟨σ.trans (Equiv.subtypeUnivEquiv Finset.mem_univ), fun c hc => hσ c (by simpa using hc)⟩
  have := (h.triangleLabel_comp_iff (.inl (t, a)) (.inl (t', σ a)) σ).1 <| funext fun c => by
    rcases eq_or_ne c a with rfl | hc
    · exact (triangleLabel_apex (.inl (t', σ c))).trans (triangleLabel_apex (.inl (t, c))).symm
    · rw [Function.comp_apply, triangleLabel_inl _ _ hc, triangleLabel_inl _ _ (σ.injective.ne hc),
        hσ c hc, hg c hc]
  rcases this with h | h
  · exact .inl (Prod.ext_iff.1 (Sum.inl_injective h.1)).1
  · exact .inr ⟨_, h.1.symm⟩

/-- No tetrahedron is glued to itself. -/
theorem fst_ne (h : IsLabelling P v w) {t t' : τ} {a a' : Fin 4}
    (ht : P.partner (.inl (t, a)) = .inl (t', a')) : t' ≠ t := by
  rintro rfl
  have h₁ : P.vertexMap (.inl (t', a)) a = a' :=
    (P.vertexMap_apex (.inl (t', a))).trans (congrArg apex ht)
  have h₂ := congrFun (h.triangleLabel_partner (.inl (t', a))) a'
  rw [ht] at h₂
  rcases eq_or_ne a' a with rfl | ha
  · exact P.partner_ne _ ht
  · rw [Function.comp_apply, triangleLabel_inl _ _ ha, triangleLabel_inl _ _ fun h =>
      ha ((P.vertexMap _).injective (h.trans h₁.symm))] at h₂
    exact ha ((P.vertexMap _).injective
      ((h.injective t' (Option.some_injective _ h₂)).trans h₁.symm))

variable [DecidableEq V]

variable (v) in
/-- The labels of a tetrahedron. -/
private def facet (t : τ) : Finset V := Finset.univ.image (v t)

private theorem mem_facets_iff (h : IsLabelling P v w) {s : Finset V} :
    s ∈ PureComplex.facets (SimplicialComplex.generatedBy (Set.range (facet v))) 3 ↔
      ∃ t, facet v t = s := by
  have hcard (t : τ) : (facet v t).card = 4 := Finset.card_image_of_injective _ (h.injective t)
  constructor
  · rintro ⟨⟨-, _, ⟨t, rfl⟩, hs⟩, h₄⟩
    exact ⟨t, (Finset.eq_of_subset_of_card_le hs ((hcard t).trans h₄.symm).le).symm⟩
  · rintro ⟨t, rfl⟩
    exact ⟨⟨Finset.card_pos.1 ((hcard t).symm ▸ by decide), _, ⟨t, rfl⟩, subset_rfl⟩, hcard t⟩

/-- A ridge of the complex is a face of a tetrahedron. -/
private theorem exists_face (h : IsLabelling P v w) {r : Finset V} {t : τ} (hr : r ⊆ facet v t)
    (h₃ : r.card = 3) : ∃ a, (Finset.univ.erase a).image (v t) = r := by
  obtain ⟨u, -, rfl⟩ := Finset.subset_image_iff.1 hr
  rw [Finset.card_image_of_injective _ (h.injective t)] at h₃
  obtain ⟨a, rfl⟩ : ∃ a, u = Finset.univ.erase a := by
    clear hr
    revert u
    decide
  exact ⟨a, rfl⟩

/-- The tetrahedra at a face. -/
private theorem subset_facet_iff (h : IsLabelling P v w) {t t' : τ} {a : Fin 4} :
    (Finset.univ.erase a).image (v t) ⊆ facet v t' ↔
      t' = t ∨ ∃ a', P.partner (.inl (t, a)) = .inl (t', a') := by
  constructor
  · refine fun hs => h.eq_or_exists_partner fun c hc => ?_
    simpa [facet] using hs (Finset.mem_image_of_mem _ (Finset.mem_erase.2 ⟨hc, Finset.mem_univ c⟩))
  · rintro (rfl | ⟨a', ha⟩)
    · exact Finset.image_subset_image (Finset.subset_univ _)
    · have h₁ : P.vertexMap (.inl (t, a)) a = a' :=
        (P.vertexMap_apex (.inl (t, a))).trans (congrArg apex ha)
      refine Finset.image_subset_iff.2 fun c hc => ?_
      have hc := Finset.ne_of_mem_erase hc
      have h₂ := congrFun (h.triangleLabel_partner (.inl (t, a))) c
      rw [ha, Function.comp_apply, triangleLabel_inl _ _ hc, triangleLabel_inl _ _ fun h =>
        hc ((P.vertexMap _).injective (h.trans h₁.symm))] at h₂
      exact Finset.mem_image.2 ⟨_, Finset.mem_univ _, Option.some_injective _ h₂⟩

omit [DecidableEq V] in
/-- Two tetrahedra are glued at one face at most. -/
theorem eq_of_partner (h : IsLabelling P v w) {t t' : τ} {a b a' b' : Fin 4}
    (ha : P.partner (.inl (t, a)) = .inl (t', a')) (hb : P.partner (.inl (t, b)) = .inl (t', b')) :
    a = b := by
  classical
  by_contra hab
  have h₁ : facet v t ⊆ facet v t' := Finset.image_subset_iff.2 fun c _ => by
    rcases eq_or_ne c a with rfl | hc
    · exact h.subset_facet_iff.2 (.inr ⟨b', hb⟩)
        (Finset.mem_image_of_mem _ (Finset.mem_erase.2 ⟨hab, Finset.mem_univ c⟩))
    · exact h.subset_facet_iff.2 (.inr ⟨a', ha⟩)
        (Finset.mem_image_of_mem _ (Finset.mem_erase.2 ⟨hc, Finset.mem_univ c⟩))
  have h₂ := Finset.eq_of_subset_of_card_le h₁ <| by
    rw [facet, facet, Finset.card_image_of_injective _ (h.injective t),
      Finset.card_image_of_injective _ (h.injective t')]
  refine h.fst_ne ha (h.range_injective ?_)
  simpa [facet, ← Finset.coe_inj] using h₂.symm

/-- The labels of a boundary triangle are those of the face glued to it. -/
theorem image_boundary (h : IsLabelling P v w) {t : τ} {a : Fin 4} {b : β}
    (hb : P.partner (.inl (t, a)) = .inr b) :
    (Finset.univ.erase a).image (v t) = Finset.univ.image (w b) := by
  have h₁ := h.triangleLabel_partner (.inl (t, a))
  rw [hb] at h₁
  ext x
  have h₂ : (∃ c, triangleLabel v w (.inr b) c = some x) ↔
      ∃ c, triangleLabel v w (.inl (t, a)) c = some x := by
    rw [← h₁]
    exact (P.vertexMap (.inl (t, a))).surjective.exists
  have h₃ : triangleLabel v w (.inr b) (Fin.last 3) = none := triangleLabel_apex (.inr b)
  rw [Fin.exists_iff_castSucc, h₃] at h₂
  simp only [triangleLabel_inr, Option.some_inj, reduceCtorEq, false_or] at h₂
  simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
  rw [h₂]
  refine exists_congr fun c => ?_
  rcases eq_or_ne c a with rfl | hc
  · exact iff_of_false (fun h => h.1 rfl) fun h =>
      Option.some_ne_none x (h.symm.trans (triangleLabel_apex (.inl (t, c))))
  · rw [triangleLabel_inl _ _ hc, Option.some_inj]
    exact and_iff_right hc

/-- The tetrahedra of a labelled gluing pattern form a pseudomanifold with boundary. -/
theorem isPseudomanifoldWithBoundary (h : IsLabelling P v w) :
    Pseudomanifold.IsPseudomanifoldWithBoundary
      (SimplicialComplex.generatedBy (Set.range fun t => Finset.univ.image (v t))) 3 := by
  refine ⟨fun s ⟨_, _, ⟨t, rfl⟩, hs⟩ => ⟨_, h.mem_facets_iff.2 ⟨t, rfl⟩, hs⟩, ?_⟩
  rintro r ⟨⟨_, hs, hr⟩, h₃⟩
  obtain ⟨t, rfl⟩ := h.mem_facets_iff.1 hs
  obtain ⟨a, rfl⟩ := h.exists_face hr h₃
  refine (Set.encard_le_encard (t := {facet v t, (P.partner (.inl (t, a))).elim
    (fun f => facet v f.1) fun _ => facet v t}) ?_).trans <| (Set.encard_insert_le _ _).trans <| by
      rw [Set.encard_singleton, one_add_one_eq_two]
  rintro s ⟨hs, hrs⟩
  obtain ⟨t', rfl⟩ := h.mem_facets_iff.1 hs
  rcases h.subset_facet_iff.1 hrs with rfl | ⟨a', ha⟩
  · exact .inl rfl
  · exact .inr (by rw [ha]; rfl)

/-- The boundary of this pseudomanifold consists of the boundary triangles. -/
theorem boundary_eq (h : IsLabelling P v w) :
    Pseudomanifold.boundary
        (SimplicialComplex.generatedBy (Set.range fun t => Finset.univ.image (v t))) 3 =
      SimplicialComplex.generatedBy (Set.range fun b => Finset.univ.image (w b)) := by
  ext s
  constructor
  · rintro ⟨hne, r, ⟨-, _, ⟨t, rfl⟩, hr⟩, hsr, h₃, hu⟩
    obtain ⟨a, rfl⟩ := h.exists_face hr h₃
    rcases hp : P.partner (.inl (t, a)) with ⟨t', a'⟩ | b
    · have h₁ (t') := h.mem_facets_iff.2 ⟨t', rfl⟩
      have h₂ := hu.unique ⟨(h₁ t').1, h.subset_facet_iff.2 (.inr ⟨a', hp⟩), (h₁ t').2⟩
        ⟨(h₁ t).1, h.subset_facet_iff.2 (.inl rfl), (h₁ t).2⟩
      refine (h.fst_ne hp (h.range_injective ?_)).elim
      simpa [facet, ← Finset.coe_inj] using h₂
    · exact ⟨hne, _, ⟨b, rfl⟩, hsr.trans (h.image_boundary hp).subset⟩
  · rintro ⟨hne, _, ⟨b, rfl⟩, hs⟩
    obtain ⟨⟨t, a⟩, ha⟩ := h.exists_partner b
    have hp : P.partner (.inl (t, a)) = .inr b := by rw [← ha, P.partner_partner]
    replace hs := hs.trans (h.image_boundary hp).symm.subset
    have h₁ := h.mem_facets_iff.2 ⟨t, rfl⟩
    refine ⟨hne, _, ⟨hne.mono hs, _, ⟨t, rfl⟩, Finset.image_subset_image (Finset.subset_univ _)⟩,
      hs, ?_, facet v t, ⟨h₁.1, h.subset_facet_iff.2 (.inl rfl), h₁.2⟩, ?_⟩
    · rw [Finset.card_image_of_injective _ (h.injective t), Finset.card_erase_of_mem
        (Finset.mem_univ a), Finset.card_fin]
    · rintro u ⟨hu, hru, h₄⟩
      obtain ⟨t', rfl⟩ := h.mem_facets_iff.1 ⟨hu, h₄⟩
      rcases h.subset_facet_iff.1 hru with rfl | ⟨a', ha'⟩
      · rfl
      · exact (Sum.inr_ne_inl (hp.symm.trans ha')).elim

end IsLabelling

end Published2.GluingPattern
