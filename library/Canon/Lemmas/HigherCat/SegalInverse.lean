import Canon.Lemmas.HigherCat.SegalAssoc
import Canon.Lemmas.HigherCat.DiscreteMapSpace
import Canon.Lemmas.HigherCat.KanEdge

/-!
# Inverses in a composition relation, and vertices of homotopy fibre products

Raw material for the description of the invertible arrows of a Segal space through tetrahedra
with two degenerate edges.

A family of sets of arrows with a composition relation that has composites, in which composites
are unique, associative and have units, behaves like a category: a left inverse and a right
inverse of an arrow agree, and if the composites `g ∘ f` and `h ∘ g` of three composable arrows
have inverses, then `f` has a left inverse and a right inverse.

A vertex of a homotopy fibre product has components whose images lie in the same path component
of the base, and over a Kan complex every such pair of vertices arises in this way.
-/

universe u v w

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Limits Opposite

namespace HigherCat

section relation

variable {O : Type v} {H : O → O → Type w}
  (C : ∀ {x y z : O}, H x y → H y z → H x z → Prop) (one : ∀ x : O, H x x)

/-- In a composition relation with unique composites, associativity and units, a left inverse
and a right inverse of the same arrow are equal. -/
theorem eq_of_isComposite_one_of_isComposite_one
    (hU : ∀ {x y z : O} {u : H x y} {v : H y z} {p p' : H x z}, C u v p → C u v p' → p = p')
    (hA : ∀ {x y z t : O} {u : H x y} {v : H y z} {w : H z t} {p : H x z} {q : H x t}
      {r : H y t}, C u v p → C p w q → C v w r → C u r q)
    (hL : ∀ {x y : O} (u : H x y), C (one x) u u) (hR : ∀ {x y : O} (u : H x y), C u (one y) u)
    {x y : O} {e : H x y} {g h : H y x} (hg : C e g (one x)) (hh : C h e (one y)) : g = h :=
  hU (hA hh (hL g) hg) (hR h)

/-- Two-out-of-six for a composition relation with composites, unique composites,
associativity and units: if the composite `a` of `f` and `g` has a left and a right inverse
and the composite `b` of `g` and `h` has a left inverse, then `f` has a left inverse and a
right inverse. -/
theorem exists_isComposite_one_of_isComposite
    (hE : ∀ {x y z : O} (u : H x y) (v : H y z), ∃ p : H x z, C u v p)
    (hU : ∀ {x y z : O} {u : H x y} {v : H y z} {p p' : H x z}, C u v p → C u v p' → p = p')
    (hA : ∀ {x y z t : O} {u : H x y} {v : H y z} {w : H z t} {p : H x z} {q : H x t}
      {r : H y t}, C u v p → C p w q → C v w r → C u r q)
    (hL : ∀ {x y : O} (u : H x y), C (one x) u u) (hR : ∀ {x y : O} (u : H x y), C u (one y) u)
    {x₀ x₁ x₂ x₃ : O} {f : H x₀ x₁} {g : H x₁ x₂} {h : H x₂ x₃} {a : H x₀ x₂} {b : H x₁ x₃}
    (hfg : C f g a) (hgh : C g h b) {k k' : H x₂ x₀} (hk : C a k (one x₀))
    (hk' : C k' a (one x₂)) {j : H x₃ x₁} (hj : C b j (one x₁)) :
    (∃ g' : H x₁ x₀, C f g' (one x₀)) ∧ ∃ h' : H x₁ x₀, C h' f (one x₁) := by
  obtain ⟨g', hg'⟩ := hE g k
  obtain ⟨l, hl⟩ := hE h j
  have hgl : C g l (one x₁) := hA hgh hj hl
  obtain ⟨r, hr⟩ := hE k' f
  have hrg : C r g (one x₂) := by
    obtain ⟨q, hq⟩ := hE r g
    obtain rfl := hU (hA hr hq hfg) hk'
    exact hq
  obtain rfl := eq_of_isComposite_one_of_isComposite_one (C := @C) (one := one) hU hA hL hR
    hgl hrg
  obtain ⟨h', hh'⟩ := hE g k'
  refine ⟨⟨g', hA hfg hk hg'⟩, h', ?_⟩
  obtain ⟨q, hq⟩ := hE h' f
  obtain rfl := hU (hA hh' hq hr) hgl
  exact hq

end relation

section vertices

variable {X Y Z : SSet.{u}} (f : X ⟶ Z) (g : Y ⟶ Z)

/-- The two components of a vertex of a homotopy fibre product have images in the same path
component of the base. -/
theorem hoPullback.π₀_mk_app_fst_eq (t : (hoPullback f g) _⦋0⦌) :
    SSet.π₀.mk (f.app (op ⦋0⦌) ((hoPullback.fst f g).app (op ⦋0⦌) t)) =
      SSet.π₀.mk (g.app (op ⦋0⦌) ((hoPullback.snd f g).app (op ⦋0⦌) t)) := by
  have h₀ : ((SSet.const t : Δ[0] ⟶ hoPullback f g) ≫ hoPullback.path f g) ≫ pathSpace.ev Z 0 =
      SSet.const (f.app (op ⦋0⦌) ((hoPullback.fst f g).app (op ⦋0⦌) t)) := by
    rw [Category.assoc, ← hoPullback.condition₀, SSet.const_comp]
    rfl
  have h₁ : ((SSet.const t : Δ[0] ⟶ hoPullback f g) ≫ hoPullback.path f g) ≫ pathSpace.ev Z 1 =
      SSet.const (g.app (op ⦋0⦌) ((hoPullback.snd f g).app (op ⦋0⦌) t)) := by
    rw [Category.assoc, ← hoPullback.condition₁, SSet.const_comp]
    rfl
  obtain ⟨e⟩ := (pathSpace.exists_hom_iff_nonempty_edge _ _).1
    ⟨(SSet.const t : Δ[0] ⟶ hoPullback f g) ≫ hoPullback.path f g, h₀, h₁⟩
  exact SSet.π₀.sound e

/-- Over a Kan complex, two vertices whose images lie in the same path component of the base
are the components of a vertex of the homotopy fibre product. -/
theorem hoPullback.exists_app_fst_eq_of_π₀_mk_eq [SSet.KanComplex Z] (a : X _⦋0⦌) (b : Y _⦋0⦌)
    (h : SSet.π₀.mk (f.app (op ⦋0⦌) a) = SSet.π₀.mk (g.app (op ⦋0⦌) b)) :
    ∃ t : (hoPullback f g) _⦋0⦌, (hoPullback.fst f g).app (op ⦋0⦌) t = a ∧
      (hoPullback.snd f g).app (op ⦋0⦌) t = b := by
  obtain ⟨e⟩ := nonempty_edge_of_π₀_mk_eq Z h
  obtain ⟨p, h₀, h₁⟩ := (pathSpace.exists_hom_iff_nonempty_edge _ _).2 ⟨e⟩
  refine ⟨SSet.yonedaEquiv (hoPullback.mk (SSet.const a) (SSet.const b) p
    (by rw [SSet.const_comp, h₀]) (by rw [SSet.const_comp, h₁])), ?_, ?_⟩
  · rw [← SSet.yonedaEquiv_comp, hoPullback.mk_fst, SSet.yonedaEquiv_const]
  · rw [← SSet.yonedaEquiv_comp, hoPullback.mk_snd, SSet.yonedaEquiv_const]

end vertices

section points

variable {X Z X' Z' : SSet.{u}} {f : X ⟶ Z} {f' : X' ⟶ Z'}

/-- The image of a vertex lying over a point of the base, under a map of cospans, lies over the
image of the point. -/
theorem const_app_comp_eq {s : X _⦋0⦌} {q : Δ[0] ⟶ Z}
    (w : (SSet.const s : Δ[0] ⟶ X) ≫ f = 𝟙 Δ[0] ≫ q) (a : X ⟶ X') (c : Z ⟶ Z') {q' : Δ[0] ⟶ Z'}
    (h₁ : f ≫ c = a ≫ f') (h₂ : q ≫ c = 𝟙 Δ[0] ≫ q') :
    (SSet.const (a.app (op ⦋0⦌) s) : Δ[0] ⟶ X') ≫ f' = 𝟙 Δ[0] ≫ q' := by
  rw [← SSet.const_comp, Category.assoc, ← h₁, reassoc_of% w, h₂]

/-- The map of homotopy fibres induced by a map of cospans sends the vertex given by a vertex
`s` with the constant path to the vertex given by the image of `s` with the constant path. -/
theorem hoPullback.map_app_yonedaEquiv_lift_const_app {s : X _⦋0⦌} {q : Δ[0] ⟶ Z}
    (w : (SSet.const s : Δ[0] ⟶ X) ≫ f = 𝟙 Δ[0] ≫ q) (a : X ⟶ X') (c : Z ⟶ Z') {q' : Δ[0] ⟶ Z'}
    (h₁ : f ≫ c = a ≫ f') (h₂ : q ≫ c = 𝟙 Δ[0] ≫ q') :
    (hoPullback.map a (𝟙 Δ[0]) c h₁ h₂).app (op ⦋0⦌) (SSet.yonedaEquiv (hoPullback.lift w)) =
      SSet.yonedaEquiv (hoPullback.lift (const_app_comp_eq w a c h₁ h₂)) :=
  hoPullback.map_app_yonedaEquiv_lift_const w a c h₁ h₂ rfl _

end points

section faces

variable (S : SimplicialObject SSet.{u}) (x y z t : (S _⦋0⦌) _⦋0⦌)

/-- The underlying triangle of the face `012` of a tetrahedron over four points is the face `3`
of its underlying tetrahedron. -/
theorem tetraSpace.fst_app_face₃_app (T : (tetraSpace S x y z t) _⦋0⦌) :
    (hoPullback.fst _ _).app (op ⦋0⦌) ((tetraSpace.face₃ S x y z t).app (op ⦋0⦌) T) =
      (S.δ 3).app (op ⦋0⦌) ((hoPullback.fst _ _).app (op ⦋0⦌) T) :=
  hoPullback.map_fst_app _ _ _ _ _ _ T

/-- The underlying triangle of the face `123` of a tetrahedron over four points is the face `0`
of its underlying tetrahedron. -/
theorem tetraSpace.fst_app_face₀_app (T : (tetraSpace S x y z t) _⦋0⦌) :
    (hoPullback.fst _ _).app (op ⦋0⦌) ((tetraSpace.face₀ S x y z t).app (op ⦋0⦌) T) =
      (S.δ 0).app (op ⦋0⦌) ((hoPullback.fst _ _).app (op ⦋0⦌) T) :=
  hoPullback.map_fst_app _ _ _ _ _ _ T

end faces

end HigherCat
