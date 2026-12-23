/-
Open embeddings of framed four-manifolds which are put together from a family.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.PartOn

/-!
# Unions of embeddings

Finitely or infinitely many pieces are embedded in two others.  If they meet in both of them in the
same way, then the union of their images in the first piece is embedded in the second one.

## Main results

* `FurtherProofs.PropertyP.Piece.exists_partUnion`
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold TopologicalSpace

noncomputable section

namespace FurtherProofs.PropertyP.Piece

variable {G : Type} [Group G] {q : G → ℍ[ℝ]} {X Y : Piece G q} {A : Type}

/-- A map which is an embedding on the sets of a family is one on the union if it is injective
there. -/
theorem IsPartOn.iUnion {f : X → Y} {U : A → Set X} (h : ∀ a, IsPartOn f (U a))
    (hf : InjOn f (⋃ a, U a)) : IsPartOn f (⋃ a, U a) where
  isOpen := isOpen_iUnion fun a => (h a).isOpen
  smul_mem g x hx := by
    obtain ⟨a, hx⟩ := mem_iUnion.1 hx
    exact mem_iUnion_of_mem a ((h a).smul_mem g hx)
  injOn := hf
  contMDiffOn x hx := by
    obtain ⟨a, hx⟩ := mem_iUnion.1 hx
    exact ((h a).contMDiffAt hx).contMDiffWithinAt
  map_smul g x hx := by
    obtain ⟨a, hx⟩ := mem_iUnion.1 hx
    exact (h a).map_smul g hx
  exists_matrix {x} hx := by
    obtain ⟨a, hx⟩ := mem_iUnion.1 hx
    exact (h a).exists_matrix hx

/-- **Embeddings are put together** if the pieces `W a` meet in `X` as they do in `Y`. -/
theorem exists_partUnion {W : A → Piece G q} {l : ∀ a, W a → X} {r : ∀ a, W a → Y}
    (hl : ∀ a, IsPart (l a)) (hr : ∀ a, IsPart (r a))
    (h : ∀ a b x y, l a x = l b y ↔ r a x = r b y) {V : Opens X}
    (hV : ∀ (g : G), ∀ x ∈ V, g • x ∈ V) (hVl : (V : Set X) = ⋃ a, range (l a)) :
    ∃ f : X.restrict V hV → Y, IsPart f ∧ (∀ a x (hx : l a x ∈ V), f ⟨l a x, hx⟩ = r a x) ∧
      range f = ⋃ a, range (r a) := by
  classical
  have hmem : ∀ x ∈ V, ∃ a y, l a y = x := fun x hx => by simpa using hVl.subset hx
  rcases isEmpty_or_nonempty Y with hY | ⟨⟨y₀⟩⟩
  · have hV0 : ∀ x, x ∉ V := fun x hx => by
      obtain ⟨a, y, -⟩ := hmem x hx
      exact hY.false (r a y)
    have := Subtype.isEmpty_of_false hV0
    exact ⟨fun x => (hV0 x.1 x.2).elim, ⟨fun x => (hV0 x.1 x.2).elim, fun x => (hV0 x.1 x.2).elim,
      fun _ x => (hV0 x.1 x.2).elim, fun x => (hV0 x.1 x.2).elim⟩, fun a x => (hY.false (r a x)).elim,
      Subsingleton.elim _ _⟩
  let F : X → Y := fun x => if hx : ∃ a y, l a y = x then r _ hx.choose_spec.choose else y₀
  have hF : ∀ a x, F (l a x) = r a x := fun a x => by
    have hx : ∃ b y, l b y = l a x := ⟨a, x, rfl⟩
    exact (dif_pos hx).trans ((h _ _ _ _).1 hx.choose_spec.choose_spec)
  have h1 : ∀ a, IsPartOn F (range (l a)) := fun a => by
    rcases isEmpty_or_nonempty (W a) with hW | hW
    · rw [range_eq_empty]
      exact ⟨isOpen_empty, fun _ _ h => h.elim, fun _ h => h.elim, fun _ h => h.elim,
        fun _ _ h => h.elim, fun h => h.elim⟩
    obtain ⟨s, hs, hs1⟩ := (isPartOn_univ.2 (hl a)).exists_inverse
    rw [image_univ] at hs
    refine ((isPartOn_univ.2 (hr a)).comp hs (mapsTo_univ _ _)).congr ?_
    rintro _ ⟨x, rfl⟩
    exact (hF a x).trans (congrArg (r a) (hs1 x trivial)).symm
  have h2 : IsPartOn F V := by
    rw [hVl]
    refine IsPartOn.iUnion h1 ?_
    rintro x hx y hy hxy
    obtain ⟨a, x, rfl⟩ := mem_iUnion.1 hx
    obtain ⟨b, y, rfl⟩ := mem_iUnion.1 hy
    rw [hF, hF] at hxy
    exact (h _ _ _ _).2 hxy
  refine ⟨fun x => F x.1, isPartOn_iff_isPart_restrict.1 h2, fun a x _ => hF a x, ?_⟩
  refine Subset.antisymm ?_ (iUnion_subset fun a => ?_)
  · rintro _ ⟨x, rfl⟩
    obtain ⟨a, y, hy⟩ := hmem x.1 x.2
    exact mem_iUnion_of_mem a ⟨y, (hF a y).symm.trans (congrArg F hy)⟩
  · rintro _ ⟨x, rfl⟩
    exact ⟨⟨l a x, hVl.superset (mem_iUnion_of_mem a ⟨x, rfl⟩)⟩, hF a x⟩

end FurtherProofs.PropertyP.Piece
