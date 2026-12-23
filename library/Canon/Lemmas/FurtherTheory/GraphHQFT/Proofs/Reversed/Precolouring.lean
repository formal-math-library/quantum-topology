/-
Precolourings in the form of Turaev and Virelizier.
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.OfSystem
import Canon.Lemmas.TensorCat.GCrossed.ReversedUnit

/-!
# Precolourings by crossed categories with products reversed

Turaev and Virelizier colour the tracks of the arcs of a `G`-graph by a crossed category whose
crossing `φ` composes in the opposite order: `u_ρ` has the degree of a meridian with linking number
`-1`, and a detour `β` gives an isomorphism from `u_{β ρ}` to `φ_{β⁻¹} u_ρ`.  These precolourings
are those by the crossed category with products reversed and degrees inverted.

* `FurtherTheory.GraphHQFT.CrossedPrecolouring`: precolourings as they define them.
* `FurtherTheory.GraphHQFT.bijective_reversedPrecolouring`: nothing is lost or added by reversing
  the products.
-/

open CategoryTheory MonoidalCategory MonoidalOpposite MulOpposite TensorCat
open ComplementaryLemmas.PivotalFunctor (mopMapMonoidal)

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]

namespace GGraph

variable {P : GGraph X x} (ψ : FundamentalGroup.Concat X x ≃* G)

/-- The element `μ_ρ` of a track `ρ` of an arc, as Turaev and Virelizier take it: along the track,
around the arc with linking number `-1`, and back. -/
def crossedDegree {p : P.Point} {r : Fin P.graph.arcs} (ρ : P.Track p (.inl r)) : G :=
  elem ψ (p := p) (q := p) ((ρ.trans (.mk (P.graph.meridian r).symm)).trans ρ.symm)

/-- It is inverse to the one of a meridian with linking number `+1`. -/
theorem crossedDegree_eq {p : P.Point} {r : Fin P.graph.arcs} (ρ : P.Track p (.inl r)) :
    crossedDegree ψ ρ = (degree ψ ρ)⁻¹ := by
  obtain ⟨g, hg⟩ := Quotient.exists_rep P.mapClass
  let Q : MappedGraph X x := ⟨P, g.1, g.2, hg⟩
  let m := Path.Homotopic.Quotient.mk (P.graph.meridian r)
  have h : ∀ σ : P.Track p (.inl r), elem ψ (p := p) (q := p) (σ.trans ρ.symm) =
      quot ψ (MappedGraph.image (P := Q) σ) (MappedGraph.image (P := Q) ρ) := fun σ =>
    Q.elem_trans_symm ψ (p := p) (q := p) σ ρ
  have hm : (ρ.trans m.symm).trans m = ρ := by
    rw [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.trans_refl]
  have h₁ := MappedGraph.image_trans (P := Q) (p := p) (ρ.trans m.symm) m
  rw [hm] at h₁
  refine (h (ρ.trans m.symm)).trans (.trans ?_ (congrArg _ (h (ρ.trans m))).symm)
  rw [quot_inv, ← quot_trans ψ _ _ (m.map Q.map)]
  exact congrArg₂ (quot ψ) h₁.symm (MappedGraph.image_trans (P := Q) (p := p) ρ m).symm

end GGraph

/-- A precolouring is given by its colours and isomorphisms. -/
theorem Precolouring.mk_eq {D : Type u} [Category.{v} D] [Preadditive D] [Linear k D]
    [MonoidalCategory D] {S : BraidedGCrossed k G D} {ψ : FundamentalGroup.Concat X x ≃* G}
    {P : GGraph X x} (N : Precolouring S ψ P) {i hr ht} (h : @i = @N.iso) :
    Precolouring.mk N.colour N.colour_mem @i hr ht = N := by
  subst h
  rfl

/-- A precolouring of the `G`-graph `P` as Turaev and Virelizier define it, by a graded category
with a crossing `φ` in their form. -/
structure CrossedPrecolouring (γ : Grading G C) (φ : GroupAction Gᵐᵒᵖ C)
    (ψ : FundamentalGroup.Concat X x ≃* G) (P : GGraph X x) where
  /-- The colour `u_ρ` of a track `ρ` of an arc. -/
  colour {p : P.Point} {r : Fin P.graph.arcs} (ρ : P.Track p (.inl r)) : C
  colour_mem {p : P.Point} {r : Fin P.graph.arcs} (ρ : P.Track p (.inl r)) :
    γ.component (GGraph.crossedDegree ψ ρ) (colour ρ)
  /-- The isomorphism `u_{β, ρ}` from `u_{β ρ}` to `φ_{β⁻¹} u_ρ`, where `ρ'` is the track `β ρ` and
  `b` the inverse of the element of `β`. -/
  iso {p q : P.Point} {r : Fin P.graph.arcs} (β : P.Detour p q) (ρ : P.Track q (.inl r))
    (ρ' : P.Track p (.inl r)) (hρ : β.trans ρ = ρ') (b : G) (hb : (GGraph.elem ψ β)⁻¹ = b) :
    colour ρ' ≅ (φ.F (op b)).obj (colour ρ)
  iso_refl {p : P.Point} {r : Fin P.graph.arcs} (ρ : P.Track p (.inl r)) (hρ hb) :
    iso (.refl p.1) ρ ρ hρ 1 hb = (φ.unitIso.app (colour ρ)).symm
  iso_trans {p q q' : P.Point} {r : Fin P.graph.arcs} (β : P.Detour p q)
    (δ : P.Detour q q') (ρ : P.Track q' (.inl r)) (ρ' : P.Track q (.inl r))
    (ρ'' : P.Track p (.inl r)) (b d : G) (hβ hδ hβδ hb hd hbd) :
    iso (β.trans δ) ρ ρ'' hβδ (d * b) hbd =
      iso β ρ' ρ'' hβ b hb ≪≫ (φ.F (op b)).mapIso (iso δ ρ ρ' hδ d hd) ≪≫
        (φ.γ (op b) (op d)).app (colour ρ)

namespace CrossedPrecolouring

attribute [local instance] mopPreadditiveStructure mopLinearStructure mopMapMonoidal

variable {γ : Grading G C} {φ : GroupAction Gᵐᵒᵖ C} {ψ : FundamentalGroup.Concat X x ≃* G}
  {P : GGraph X x} (B : GBraiding k γ φ)

/-- The precolouring by the crossed category with products reversed. -/
def reversed (U : CrossedPrecolouring γ φ ψ P) : Precolouring B.reversed ψ P where
  colour ρ := .mop (U.colour ρ)
  colour_mem ρ := by
    have h := U.colour_mem ρ
    rwa [GGraph.crossedDegree_eq] at h
  iso β ρ ρ' hρ a ha := (U.iso β ρ ρ' hρ a⁻¹ (congrArg _ ha)).mop
  iso_refl ρ hρ ha := (φ.eq_unitIso_iff fun b h => U.iso (.refl _) ρ ρ hρ b
    (by rw [ha, inv_one, h])).1 (U.iso_refl ρ hρ _)
  iso_trans β δ ρ ρ' ρ'' a b hβ hδ hβδ ha hb hab :=
    (φ.eq_comp_iff (fun c h => U.iso (β.trans δ) ρ ρ'' hβδ c (by rw [hab, mul_inv_rev, h])) _ _).1
      (U.iso_trans β δ ρ ρ' ρ'' a⁻¹ b⁻¹ hβ hδ hβδ _ _ _)

end CrossedPrecolouring

attribute [local instance] mopPreadditiveStructure mopLinearStructure mopMapMonoidal

/-- **The precolourings of Turaev and Virelizier are those by the crossed category with products
reversed**: reversing the products is a bijection between them. -/
theorem bijective_reversedPrecolouring {γ : Grading G C} {φ : GroupAction Gᵐᵒᵖ C}
    {ψ : FundamentalGroup.Concat X x ≃* G} {P : GGraph X x} (B : GBraiding k γ φ) :
    Function.Bijective (fun U => U.reversed B :
      CrossedPrecolouring γ φ ψ P → Precolouring B.reversed ψ P) := by
  constructor
  · rintro ⟨c, hc, i, hr, ht⟩ ⟨c', hc', i', hr', ht'⟩ h
    have h₁ : @c = @c' := by
      funext p r ρ
      have h := congrArg (fun N : Precolouring B.reversed ψ P => (N.colour ρ).unmop) h
      exact h
    subst h₁
    have h₂ : @i = @i' := by
      unfold CrossedPrecolouring.reversed at h
      injection h with _ h
      funext p q r β ρ ρ' hρ b hb
      obtain ⟨a, rfl⟩ : ∃ a, a⁻¹ = b := ⟨b⁻¹, inv_inv b⟩
      have h := congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun
        (congrFun h p) q) r) β) ρ) ρ') hρ) a) (inv_injective hb)
      exact congrArg Iso.unmop h
    subst h₂
    rfl
  · intro N
    choose i hi using fun p q r (β : P.Detour p q) (ρ : P.Track q (.inl r))
        (ρ' : P.Track p (.inl r)) (hρ : β.trans ρ = ρ') => exists_family_inv
      (T := fun b => (GGraph.elem ψ β)⁻¹ = b →
        (unmop (N.colour ρ') ≅ (φ.F (op b)).obj (unmop (N.colour ρ))))
      fun a h => (N.iso β ρ ρ' hρ a (inv_injective h)).unmop
    refine ⟨⟨fun ρ => unmop (N.colour ρ), fun ρ => ?_, fun {p q r} => i p q r, fun ρ hρ hb => ?_,
      fun β δ ρ ρ' ρ'' b d hβ hδ hβδ hb hd hbd => ?_⟩, N.mk_eq ?_⟩
    · rw [GGraph.crossedDegree_eq]
      exact N.colour_mem ρ
    · refine (φ.eq_unitIso_iff fun b h => i _ _ _ _ ρ ρ hρ b (hb.trans h)).2 ?_
      rw [hi]
      exact N.iso_refl ρ hρ _
    · obtain ⟨b, rfl⟩ : ∃ a, a⁻¹ = b := ⟨b⁻¹, inv_inv b⟩
      obtain ⟨d, rfl⟩ : ∃ a, a⁻¹ = d := ⟨d⁻¹, inv_inv d⟩
      refine (φ.eq_comp_iff (fun c h => i _ _ _ _ ρ ρ'' hβδ c (hbd.trans h)) _ _).2 ?_
      rw [hi, hi, hi]
      exact N.iso_trans β δ ρ ρ' ρ'' b d hβ hδ hβδ _ _ _
    · funext p q r β ρ ρ' hρ a ha
      exact congrArg Iso.mop (congrFun (hi p q r β ρ ρ' hρ a) (congrArg _ ha))

end FurtherTheory.GraphHQFT
