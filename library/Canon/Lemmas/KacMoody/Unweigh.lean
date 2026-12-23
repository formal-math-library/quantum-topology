/-
Forgetting the weights of diagrams of dots and crossings.
-/
import Canon.KacMoody.Half
import Canon.Bicategory.Presented

/-!
# Forgetting the weights of dots and crossings

A 2-category presented by dots and crossings that carry the weight of the region on their
right maps to the 2-category with one object presented by the same diagrams without weights.

* `KacMoody.unweigh`: the algebra map that forgets the weights of the generators; it sends
  diagrams to diagrams (`KacMoody.unweigh_mem_cells`) and relations to relations
  (`KacMoody.unweigh_mem_ideal`), so a 2-morphism that is zero with weights stays zero without.
-/

universe u v w

open PresentedBicategory CategoryTheory

namespace KacMoody

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [CommRing k] {α : I → X}

/-- Forgetting the weights of the generators of a diagram. -/
def unweigh (k : Type w) [CommRing k] (I : Type u) (X : Type v) :
    PreCell k I (HalfGen I × X) →ₐ[k] PreCell k I (HalfGen I) :=
  FreeAlgebra.lift k fun l => FreeAlgebra.ι k (l.1, l.2.1.1, l.2.2)

omit [AddCommGroup X] in
/-- Forgetting the weight of a layer. -/
@[simp]
theorem unweigh_ι (l : Layer I (HalfGen I × X)) :
    unweigh k I X (FreeAlgebra.ι k l) = FreeAlgebra.ι k (l.1, l.2.1.1, l.2.2) := by
  simp [unweigh]

/-- A diagram with weights, with its weights forgotten, is a diagram without weights. -/
theorem isDiag_unweigh {lam : X} {x y : List I} {d : List (Layer I (HalfGen I × X))}
    (hd : IsDiag (fun i mu => mu + α i) (Prod.snd : HalfGen I × X → X) (fun g => g.1.dom)
      (fun g => g.1.cod) lam x y d) :
    IsDiag (fun (_ : I) (a : Unit) => a) (fun _ : HalfGen I => ()) HalfGen.dom HalfGen.cod
      () x y (d.map fun l => (l.1, l.2.1.1, l.2.2)) := by
  induction d generalizing x with
  | nil => exact hd
  | cons l d ih =>
    obtain ⟨-, -, h3, h4⟩ := hd
    exact ⟨rfl, rfl, h3, ih h4⟩

/-- Forgetting the weights sends spans of diagrams to spans of diagrams. -/
theorem unweigh_mem_cells {lam : X} {x y : List I} {m : PreCell k I (HalfGen I × X)}
    (hm : m ∈ cells k (fun i mu => mu + α i) (Prod.snd : HalfGen I × X → X)
      (fun g => g.1.dom) (fun g => g.1.cod) lam x y) :
    unweigh k I X m ∈ cells k (fun (_ : I) (a : Unit) => a) (fun _ : HalfGen I => ())
      HalfGen.dom HalfGen.cod () x y := by
  have key : cells k (fun i mu => mu + α i) (Prod.snd : HalfGen I × X → X)
      (fun g => g.1.dom) (fun g => g.1.cod) lam x y ≤
      (cells k (fun (_ : I) (a : Unit) => a) (fun _ : HalfGen I => ())
        HalfGen.dom HalfGen.cod () x y).comap (unweigh k I X).toLinearMap := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨d, hd, rfl⟩
    have h := prod_mem_cells (k := k) (isDiag_unweigh hd)
    simpa [map_list_prod, List.map_map, Function.comp_def] using h
  exact key hm

omit [AddCommGroup X] in
/-- Forgetting the weights commutes with writing words on both sides. -/
theorem unweigh_whisk (u v : List I) (m : PreCell k I (HalfGen I × X)) :
    unweigh k I X (whisk k u v m) = whisk k u v (unweigh k I X m) := by
  have h : (unweigh k I X).comp (whisk k u v) = (whisk k u v).comp (unweigh k I X) := by
    ext l
    simp [whisk]
  exact DFunLike.congr_fun h m

/-- Forgetting the weights sends interchange elements to interchange elements. -/
theorem unweigh_mem_exch {mu : X} {x y : List I} {ρ : PreCell k I (HalfGen I × X)}
    (hρ : ρ ∈ exch k (fun i mu => mu + α i) (Prod.snd : HalfGen I × X → X)
      (fun g => g.1.dom) (fun g => g.1.cod) mu x y) :
    unweigh k I X ρ ∈ exch k (fun (_ : I) (a : Unit) => a) (fun _ : HalfGen I => ())
      HalfGen.dom HalfGen.cod () x y := by
  obtain ⟨p, g, q, g', r, h1, h2, rfl⟩ := hρ
  exact ⟨p, g.1, q, g'.1, r, isDiag_unweigh h1, isDiag_unweigh h2, by simp⟩

/-- Forgetting the weights sends the relations of a 2-category presented by dots and crossings
with weights into the relations of the 2-category with one object presented by `R`, when it
sends every given relation with weights into `R`. -/
theorem unweigh_mem_ideal {R : List I → List I → Set (PreCell k I (HalfGen I))}
    {R' : X → List I → List I → Set (PreCell k I (HalfGen I × X))}
    (hR : ∀ lam x y, ∀ ρ ∈ R' lam x y, unweigh k I X ρ ∈ R x y) {lam : X}
    {x y : List I} {m : PreCell k I (HalfGen I × X)}
    (hm : m ∈ ideal k (fun i mu => mu + α i) (Prod.snd : HalfGen I × X → X)
      (fun g => g.1.dom) (fun g => g.1.cod) R' lam x y) :
    unweigh k I X m ∈ ideal k (fun (_ : I) (a : Unit) => a) (fun _ : HalfGen I => ())
      HalfGen.dom HalfGen.cod (fun _ x y => R x y) () x y := by
  have key : ideal k (fun i mu => mu + α i) (Prod.snd : HalfGen I × X → X)
      (fun g => g.1.dom) (fun g => g.1.cod) R' lam x y ≤
      (ideal k (fun (_ : I) (a : Unit) => a) (fun _ : HalfGen I => ())
        HalfGen.dom HalfGen.cod (fun _ x y => R x y) () x y).comap
          (unweigh k I X).toLinearMap := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨u, v, x', y', ρ, a, b, hρ, hρc, ha, hb, rfl⟩
    refine Submodule.subset_span ⟨u, v, x', y', unweigh k I X ρ, unweigh k I X a,
      unweigh k I X b, ?_, unweigh_mem_cells hρc, unweigh_mem_cells ha, unweigh_mem_cells hb, ?_⟩
    · rcases hρ with hρ | hρ
      · exact Or.inl (hR _ _ _ ρ hρ)
      · exact Or.inr (unweigh_mem_exch hρ)
    · simp [unweigh_whisk]
  exact key hm

end KacMoody
