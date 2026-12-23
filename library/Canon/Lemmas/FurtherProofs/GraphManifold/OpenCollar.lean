/-
Open collars of the boundary tori of the pieces.
-/
import Canon.Lemmas.FurtherProofs.GraphManifold.Collar
import Canon.Lemmas.FurtherProofs.GraphManifold.CollaredUnion
import Canon.Lemmas.FurtherProofs.GraphManifold.PantsSymmetry

/-!
# Open collars of the boundary tori

The collars of `GraphManifold.Code.Realises.exists_collar` are closed.  Without their inner ends
they are open, as the theorem of Seifert and van Kampen asks for.

## Main results

* `GraphManifold.exists_openCollar_pantsTorus`: open collars of the three boundary tori of the pair
  of pants times the circle, away from the other two.
* `GraphManifold.Code.Realises.hasOpenCollar`: an open collar of the boundary torus of a space that
  is made of the pieces of a tree.
-/

open Set Topology unitInterval Manifold3

noncomputable section

universe u

namespace FurtherProofs.GraphManifold

section General

variable {A B M N T : Type*} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace M]
  [TopologicalSpace T]

/-- A collar without its inner end is open. -/
theorem IsGluedAlong.exists_openCollar {a : A → M} {c : T × I → M} {s : T → A}
    (h : IsGluedAlong a c s fun x => (x, 0)) :
    ∃ α : T × CollarHeight → M, IsOpenEmbedding α ∧ (∀ t, α (t, .zero) = c (t, 1)) ∧
      range α = (range a)ᶜ := by
  let ι : CollarHeight → I := fun r => ⟨1 - r, by linarith [r.2.2], by linarith [r.2.1]⟩
  have hι : IsEmbedding ι :=
    .of_comp (by fun_prop) continuous_subtype_val
      ((Homeomorph.subLeft (1 : ℝ)).isEmbedding.comp .subtypeVal)
  have hr : range (c ∘ Prod.map id ι) = (range a)ᶜ := by
    ext m
    constructor
    · rintro ⟨⟨x, r⟩, rfl⟩ ⟨z, hz⟩
      obtain ⟨y, -, hy⟩ := (h.eq_iff z _).1 hz
      have h1 : 1 - (r : ℝ) = 0 := congrArg (fun q : T × I => (q.2 : ℝ)) hy
      linarith [r.2.2]
    · intro hm
      obtain ⟨⟨x, t⟩, rfl⟩ := (h.cover.symm.subset (mem_univ m)).resolve_left hm
      have h0 : (t : ℝ) ≠ 0 := fun h0 => hm ⟨s x, (h.eq_iff _ _).2 ⟨x, rfl, Prod.ext rfl
        (Subtype.ext h0)⟩⟩
      refine ⟨(x, ⟨1 - t, by linarith [t.2.2], ?_⟩), congrArg c (Prod.ext rfl (Subtype.ext ?_))⟩
      · linarith [lt_of_le_of_ne t.2.1 h0.symm]
      · show 1 - (1 - (t : ℝ)) = t
        ring
  refine ⟨c ∘ Prod.map id ι, ⟨h.right.isEmbedding.comp (IsEmbedding.id.prodMap hι), ?_⟩,
    fun t => congrArg c (Prod.ext rfl (Subtype.ext ?_)), hr⟩
  · rw [hr]
    exact h.left.isClosed_range.isOpen_compl
  · exact sub_zero 1

/-- Other coordinates of a subspace have an open collar, too. -/
theorem HasOpenCollar.comp_homeomorph {S : Type*} [TopologicalSpace S] {a : T → A}
    (h : HasOpenCollar a) (e : S ≃ₜ T) : HasOpenCollar (a ∘ e) := by
  obtain ⟨α, hα, h0⟩ := h
  exact ⟨α ∘ (e.prodCongr (.refl _)), hα.comp (e.prodCongr (.refl _)).isOpenEmbedding,
    fun t => h0 (e t)⟩

/-- An open subspace of a piece away from the seam is open in the glued space. -/
theorem IsGluedAlong.isOpenEmbedding_comp {f : A → M} {g : B → M} {a : N → A} {b : N → B}
    (h : IsGluedAlong f g a b) {α : T → A} (hα : IsOpenEmbedding α) (hd : ∀ y, a y ∉ range α) :
    IsOpenEmbedding (f ∘ α) := by
  refine ⟨h.left.isEmbedding.comp hα.isEmbedding, ?_⟩
  have h1 : range (f ∘ α) = (f '' (range α)ᶜ ∪ range g)ᶜ := by
    ext m
    constructor
    · rintro ⟨t, rfl⟩ (⟨x, hx, h2⟩ | ⟨z, hz⟩)
      · exact hx ⟨t, (h.left.injective h2).symm⟩
      · obtain ⟨y, hy, -⟩ := (h.eq_iff (α t) z).1 hz.symm
        exact hd y ⟨t, hy⟩
    · intro hm
      obtain ⟨x, rfl⟩ := (h.cover.symm.subset (mem_univ m)).resolve_right fun h => hm (.inr h)
      obtain ⟨t, rfl⟩ := not_not.1 fun hx => hm (.inl ⟨x, hx, rfl⟩)
      exact ⟨t, rfl⟩
  rw [h1]
  exact ((h.left.isClosedMap _ hα.isOpen_range.isClosed_compl).union
    h.right.isClosed_range).isOpen_compl

end General

/-- Every boundary torus of the pair of pants times the circle has an open collar away from the
others. -/
theorem exists_openCollar_pantsTorus (i : Fin 3) :
    ∃ α : (Circle × Circle) × CollarHeight → holedAnnulus 1 × Circle, IsOpenEmbedding α ∧
      (∀ t, α (t, .zero) = pantsTorus i t) ∧ ∀ k ≠ i, ∀ x, pantsTorus k x ∉ range α := by
  obtain ⟨a, c, h, h1, ha⟩ := exists_collar_pants
  obtain ⟨α, hα, h0, hr⟩ := h.exists_openCollar
  obtain ⟨e, he⟩ := exists_pants_perm (Equiv.swap 0 i)
  let e' : holedAnnulus 1 × Circle ≃ₜ holedAnnulus 1 × Circle := e.prodCongr (.refl _)
  have he' : ∀ k x, e' (pantsTorus k x) = pantsTorus (Equiv.swap 0 i k) x := fun k x =>
    Prod.ext (he k x.1) rfl
  refine ⟨e' ∘ α, e'.isOpenEmbedding.comp hα, fun t => ?_, ?_⟩
  · show e' (α (t, .zero)) = _
    rw [h0, h1, he', Equiv.swap_apply_left]
  · rintro k hk x ⟨q, hq⟩
    have h2 : pantsTorus (Equiv.swap 0 i k) x = α q := e'.injective (by
      rw [he', Equiv.swap_apply_self]
      exact hq.symm)
    have h3 : α q ∉ range a := hr.subset ⟨q, rfl⟩
    refine h3 (h2 ▸ ⟨_, ha _ (fun h4 => hk ?_) x⟩)
    rw [← Equiv.swap_apply_self 0 i k, h4, Equiv.swap_apply_left]

/-- The boundary torus of a space that is made of the pieces of a tree has an open collar. -/
theorem Code.Realises.hasOpenCollar {s : Code} {M : Type u} [TopologicalSpace M]
    {φ : Circle × Circle → M} (h : s.Realises M φ) : HasOpenCollar φ := by
  obtain ⟨a, c, h, h1⟩ := h.exists_collar
  obtain ⟨α, hα, h0, -⟩ := h.exists_openCollar
  exact ⟨α, hα, fun t => (h0 t).trans (h1 t)⟩

end FurtherProofs.GraphManifold
