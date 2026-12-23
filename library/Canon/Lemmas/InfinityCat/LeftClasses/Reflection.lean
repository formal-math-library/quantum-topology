import Canon.Lemmas.InfinityCat.LeftClasses.Basic
import Canon.Lemmas.InfinityCat.PresentableTensor.InitialPullback
import Canon.Lemmas.SSet.ArrowTriangle

/-!
# Reflections in left fibrations

Let `π : T ⟶ C` be a left fibration with a strongly initial vertex `c` and let `a` be an edge from
`c` to `d`.  If `d` has, up to homotopy, exactly one edge to each vertex over `z`, then composition
with the image of `a` identifies the morphisms from `π d` to `z` in the homotopy category with
those from `π c`.

## Main results

* `InfinityCat.LeftClass.existsUnique_comp_eq`: the universal property.
* `InfinityCat.isStronglyInitial_pullbackSimplex`: ends of lifts of universal arrows.
-/

universe u

open CategoryTheory Simplicial Opposite SSet Limits

namespace InfinityCat

namespace LeftClass

variable {C T : SSet.{u}} {π : T ⟶ C} {c : T _⦋0⦌}

/-- Homotopic edges have the same class. -/
theorem edgeClass_eq_of_compStruct {x y : T _⦋0⦌} {e e' : Edge x y}
    (t : Edge.CompStruct e (Edge.id y) e') : edgeClass e = edgeClass e' :=
  ((Category.comp_id _).symm.trans (congrArg (_ ≫ ·)
    (Truncated.HomotopyCategory.homMk_id _).symm)).trans
      (Truncated.HomotopyCategory.homMk_comp_homMk t.toTruncated)

/-- Edges of one class have images of one class. -/
theorem edgeClass_map_eq [Quasicategory T] (π : T ⟶ C) {x y : T _⦋0⦌} {e e' : Edge x y}
    (h : edgeClass e = edgeClass e') : edgeClass (e.map π) = edgeClass (e'.map π) := by
  obtain ⟨s⟩ := (TwoCells.nonempty_compStruct_iff e (Edge.id y) e').2
    ((congrArg (_ ≫ ·) (Truncated.HomotopyCategory.homMk_id _)).trans
      ((Category.comp_id _).trans h))
  exact edgeClass_eq_of_compStruct ((s.map π).ofEq rfl (by rw [Edge.map_id]) rfl)

/-- **The universal property of a reflection.**  An edge `a` from the strongly initial vertex to a
vertex with exactly one edge to each vertex over `z`, up to homotopy, induces a bijection on the
morphisms to `z`. -/
theorem existsUnique_comp_eq [Quasicategory C] (hπ : leftFibrations π) (hc : IsStronglyInitial c)
    {d : T _⦋0⦌} (a : Edge c d) {z : C _⦋0⦌}
    (h : ∀ t : T _⦋0⦌, π.app _ t = z → Nonempty (Edge d t) ∧
      ∀ f f' : Edge d t, edgeClass f = edgeClass f')
    (m : hoObj (π.app _ c) ⟶ hoObj z) :
    ∃! t : hoObj (π.app _ d) ⟶ hoObj z, edgeClass (a.map π) ≫ t = m := by
  have := hπ.innerFibration
  have := quasicategory_of_innerFibration π
  refine existsUnique_of_exists_of_unique ?_ fun t₁ t₂ h₁ h₂ ↦ ?_
  · obtain ⟨t, ht, rfl⟩ := exists_cls_eq hπ hc m
    obtain ⟨⟨f⟩, -⟩ := h t ht
    refine ⟨edgeClass ((f.map π).ofEq rfl ht), ?_⟩
    rw [cls_comp hπ hc (t := d) rfl ht f ((f.map π).ofEq rfl ht) rfl, cls_eq hc rfl a]
    rfl
  · obtain ⟨g₁, rfl⟩ := TwoCells.exists_homMk_eq t₁
    obtain ⟨g₂, rfl⟩ := TwoCells.exists_homMk_eq t₂
    obtain ⟨x₁, hx₁, f₁, hf₁⟩ := exists_edge_from hπ rfl g₁
    obtain ⟨x₂, hx₂, f₂, hf₂⟩ := exists_edge_from hπ rfl g₂
    have e₁ : cls hc hx₁ = m := by
      rw [cls_comp hπ hc rfl hx₁ f₁ g₁ hf₁, cls_eq hc rfl a]
      exact h₁
    have e₂ : cls hc hx₂ = m := by
      rw [cls_comp hπ hc rfl hx₂ f₂ g₂ hf₂, cls_eq hc rfl a]
      exact h₂
    obtain ⟨s, hs⟩ := exists_edge_of_cls_eq hπ hc hx₁ hx₂ (e₁.trans e₂.symm)
    obtain ⟨f₃, hf₃⟩ := TwoCells.exists_homMk_eq (edgeClass f₁ ≫ edgeClass s)
    obtain ⟨σ⟩ := (TwoCells.nonempty_compStruct_iff f₁ s f₃).2 hf₃.symm
    have key := edgeClass_map_eq π ((h x₂ hx₂).2 f₃ f₂)
    subst hx₂
    obtain rfl : f₂.map π = g₂ := Edge.ext hf₂
    exact (edgeClass_eq_of_compStruct ((σ.map π).ofEq hf₁ hs rfl)).trans key

end LeftClass

open SSet.ArrowVertex (pullbackSimplex fst_pullbackSimplex snd_pullbackSimplex)

/-- The end of a lift of a universal arrow that starts at a strongly initial vertex is strongly
initial in the base change. -/
theorem isStronglyInitial_pullbackSimplex {A S X : SSet.{u}} [Quasicategory A] [Quasicategory X]
    {π : S ⟶ X} (hπ : leftFibrations π) {s t : S _⦋0⦌} (hs : IsStronglyInitial s) {G : A ⟶ X}
    (f : Edge s t) {b : A _⦋0⦌} (ht : π.app _ t = G.app _ b) (e : Edge (π.app _ s) (G.app _ b))
    (hef : π.app _ f.edge = e.edge) (he : IsUniversalArrow G e) :
    IsStronglyInitial (pullbackSimplex t b ht) := by
  have h := snd_pullbackSimplex t b ht
  have key : ∀ (b' : A _⦋0⦌) (_ : b' = b) (e' : Edge (π.app _ s) (G.app _ b')),
      e'.edge = e.edge → IsUniversalArrow G e' := by
    rintro _ rfl e' he'
    rwa [Edge.ext he']
  exact isStronglyInitial_pullback_of_edge hπ hs _ (f.ofEq rfl (fst_pullbackSimplex t b ht).symm)
    (e.ofEq rfl (congrArg (G.app _) h.symm)) hef.symm (key _ h _ rfl)

end InfinityCat
