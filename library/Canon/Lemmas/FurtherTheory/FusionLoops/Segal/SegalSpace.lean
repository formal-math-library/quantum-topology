import Canon.Lemmas.HigherCat.PathArrow
import Canon.Lemmas.HigherCat.SegalAssoc

/-!
# Segal spaces

* `isInvertible_map_iff_of_isSegalSpace`: a map of Segal spaces that induces weak homotopy
  equivalences on all spaces of arrows preserves and reflects invertible arrows.
-/

namespace FurtherTheory.FusionLoops

open FurtherTheory.FusionLoops
open HigherCat

namespace HigherCat

universe v u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

/-! ### The Segal condition -/

/-- In a Segal space, the first instance of the Segal condition: the square formed by the faces
`d₂` and `d₀` from level `2` to level `1` and the faces `d₀` and `d₁` from level `1` to level
`0` is a homotopy pullback square. -/
theorem IsSegalSpace.isHomotopyPullback_δ {X : SimplicialObject SSet.{u}} (h : IsSegalSpace X) :
    IsHomotopyPullback (X.δ (2 : Fin 3)) (X.δ (0 : Fin 3)) (X.δ (0 : Fin 2)) (X.δ (1 : Fin 2)) := by
  have e₁ : SimplexCategory.subinterval (n := 1 + 1) 0 1 (by omega) = SimplexCategory.δ 2 := by
    ext i; fin_cases i <;> rfl
  have e₂ : SimplexCategory.subinterval (n := 1 + 1) 1 1 le_rfl = SimplexCategory.δ 0 := by
    ext i; fin_cases i <;> rfl
  have e₃ : SimplexCategory.const ⦋0⦌ ⦋1⦌ (Fin.last 1) = SimplexCategory.δ 0 := by
    ext i; fin_cases i; rfl
  have e₄ : SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 = SimplexCategory.δ 1 := by
    ext i; fin_cases i; rfl
  have h11 := h.2 1 1
  rw [e₁, e₂, e₃, e₄] at h11
  exact h11

/-! ### The Segal condition through chains of arrows -/

/-! ### Spaces of arrows -/

/-! ### Composition -/

/-- In a Segal space composition of homotopy classes of arrows is an operation: two composable
classes `u` and `v` have exactly one composite. The space of
composition witnesses over three objects is weakly equivalent, through the two short edges, to
the product of the two spaces of arrows, so that the relation `IsComposite` is the graph of the
composition map of the source. -/
theorem existsUnique_isComposite_of_isSegalSpace (X : SimplicialObject SSet.{u})
    (h : IsSegalSpace X) {x y z : (X _⦋0⦌) _⦋0⦌}
    (u : SSet.π₀ (mapSpace X x y)) (v : SSet.π₀ (mapSpace X y z)) :
    ∃! w : SSet.π₀ (mapSpace X x z), IsComposite X u v w := by
  have := h.1 0
  have := h.1 1
  have := h.1 2
  have hw := h.isHomotopyPullback_δ.isWeakEquivalence_lift
  exact existsUnique_exists_π₀_mk_app_eq (compSpace.first X x y z) (compSpace.second X x y z)
    (compSpace.composite X x y z)
    (isWeakEquivalence_lift_hoPullback_map_δ X hw _ _ _ _).bijective_mapπ₀ u v

/-- In a Segal space composition of homotopy classes of arrows is associative: if `p` is the
composite of `u` and `v`, `q` the composite of `p` and `w`, and
`r` the composite of `v` and `w`, then `q` is the composite of `u` and `r`. The three classes
are the spine of a tetrahedron, whose four faces are the four composition witnesses. -/
theorem isComposite_assoc_of_isSegalSpace (X : SimplicialObject SSet.{u})
    (h : IsSegalSpace X) {x y z t : (X _⦋0⦌) _⦋0⦌}
    {u : SSet.π₀ (mapSpace X x y)} {v : SSet.π₀ (mapSpace X y z)}
    {w : SSet.π₀ (mapSpace X z t)} {p : SSet.π₀ (mapSpace X x z)}
    {q : SSet.π₀ (mapSpace X x t)} {r : SSet.π₀ (mapSpace X y t)}
    (hp : IsComposite X u v p) (hq : IsComposite X p w q) (hr : IsComposite X v w r) :
    IsComposite X u r q := by
  have := h.1 0
  have := h.1 1
  have := h.1 2
  have := h.1 3
  obtain ⟨s, rfl, rfl, rfl⟩ := hr
  obtain ⟨a, rfl⟩ := SSet.π₀.mk_surjective u
  obtain ⟨c₃, c₁, c₂, e₁, e₂, e₃, e₄, e₅, e₆, e₇⟩ :=
    exists_faces_of_edge_of_triangle X x y z t (h.2 1 2) a s
  have h₃ := (existsUnique_isComposite_of_isSegalSpace X h _ _).unique
    (⟨c₃, e₁, e₂, rfl⟩ : IsComposite X _ _ _) hp
  have h₁ := (existsUnique_isComposite_of_isSegalSpace X h _ _).unique
    (⟨c₁, e₃.trans h₃, e₄, rfl⟩ : IsComposite X _ _ _) hq
  exact ⟨c₂, e₅, e₆, e₇.trans h₁⟩

/-- In a simplicial space whose level `0` is a Kan complex, identity arrows are left units for
composition of homotopy classes of arrows: every class `u` from `x` to `y` is a composite of
the class of the identity arrow of `x` and `u`. The witness is the degenerate triangle `s₀` on
an arrow in `u`. -/
theorem isComposite_idPoint_left (X : SimplicialObject SSet.{u}) (hX : SSet.KanComplex (X _⦋0⦌))
    {x y : (X _⦋0⦌) _⦋0⦌} (u : SSet.π₀ (mapSpace X x y)) :
    IsComposite X (SSet.π₀.mk (mapSpace.idPoint X x)) u u := by
  obtain ⟨p, rfl⟩ := SSet.π₀.mk_surjective u
  have key : ∃ t : (compSpace X x x y) _⦋0⦌,
      SSet.π₀.mk ((compSpace.first X x x y).app (op ⦋0⦌) t) =
          SSet.π₀.mk (mapSpace.idPoint X x) ∧
        (compSpace.second X x x y).app (op ⦋0⦌) t = p ∧
        (compSpace.composite X x x y).app (op ⦋0⦌) t = p :=
    exists_app_hoPullback_map_eq_of_σ_zero X _ _ _ _ _ _ (mapSpace.idPoint_comm X x) p
  obtain ⟨t, h₁, h₂, h₃⟩ := key
  exact ⟨t, h₁, congrArg SSet.π₀.mk h₂, congrArg SSet.π₀.mk h₃⟩

/-- In a simplicial space whose level `0` is a Kan complex, identity arrows are right units for
composition of homotopy classes of arrows: every class `u` from `x` to `y` is a composite of
`u` and the class of the identity arrow of `y`. The witness is the degenerate triangle `s₁` on
an arrow in `u`. -/
theorem isComposite_idPoint_right (X : SimplicialObject SSet.{u})
    (hX : SSet.KanComplex (X _⦋0⦌)) {x y : (X _⦋0⦌) _⦋0⦌} (u : SSet.π₀ (mapSpace X x y)) :
    IsComposite X u (SSet.π₀.mk (mapSpace.idPoint X y)) u := by
  obtain ⟨p, rfl⟩ := SSet.π₀.mk_surjective u
  have key : ∃ t : (compSpace X x y y) _⦋0⦌,
      (compSpace.first X x y y).app (op ⦋0⦌) t = p ∧
        SSet.π₀.mk ((compSpace.second X x y y).app (op ⦋0⦌) t) =
          SSet.π₀.mk (mapSpace.idPoint X y) ∧
        (compSpace.composite X x y y).app (op ⦋0⦌) t = p :=
    exists_app_hoPullback_map_eq_of_σ_one X _ _ _ _ _ _ (mapSpace.idPoint_comm X y) p
  obtain ⟨t, h₁, h₂, h₃⟩ := key
  exact ⟨t, congrArg SSet.π₀.mk h₁, h₂, congrArg SSet.π₀.mk h₃⟩

/-! ### Invertible arrows -/

/-! ### Invertible arrows through tetrahedra -/

/-! ### The space of invertible arrows -/

/-- The vertices of the space of invertible arrows of a simplicial space are its invertible
arrows. -/
theorem mem_invSpace_obj_zero_iff (X : SimplicialObject SSet.{u}) (e : (X _⦋1⦌) _⦋0⦌) :
    e ∈ (invSpace X).obj (op ⦋0⦌) ↔ IsInvertible X e := by
  have h : ∀ i : Fin 1, (X _⦋1⦌).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ i).op e = e := fun i => by
    rw [Subsingleton.elim i 0, SimplexCategory.const_eq_id]
    simp
  constructor
  · intro he
    have h₀ := he 0
    rwa [h] at h₀
  · intro he i
    rw [h]
    exact he

/-! ### Completeness -/

/-! ### Constant simplicial spaces -/

/-! ### A complete Segal space whose invertible arrows are not only the identities -/

/-! ### The classification diagram of a category -/

/-- A map of Segal spaces that induces weak homotopy equivalences on all spaces of arrows
reflects invertible arrows of the homotopy categories: the inverses of the image of an arrow
come from classes of arrows of the source, whose composites with the arrow are identity classes
because their images are. -/
theorem HoArrow.IsIso.of_map_of_isSegalSpace {Z Z' : SimplicialObject SSet.{u}}
    (h : IsSegalSpace Z) (h' : IsSegalSpace Z') (φ : Z ⟶ Z')
    (hφ : ∀ x y : (Z _⦋0⦌) _⦋0⦌, IsWeakEquivalence (mapSpace.map φ x y)) {u : HoArrow Z}
    (hu : (u.map φ).IsIso) : u.IsIso := by
  have key : ∀ {a b : (Z _⦋0⦌) _⦋0⦌} (p : SSet.π₀ (mapSpace Z a b))
      (q : SSet.π₀ (mapSpace Z b a)),
      HigherCat.IsComposite Z' (SSet.mapπ₀ (mapSpace.map φ a b) p)
        (SSet.mapπ₀ (mapSpace.map φ b a) q)
        (SSet.π₀.mk (mapSpace.idPoint Z' ((φ.app (op ⦋0⦌)).app (op ⦋0⦌) a))) →
      HigherCat.IsComposite Z p q (SSet.π₀.mk (mapSpace.idPoint Z a)) := by
    intro a b p q hpq
    obtain ⟨w, hw, -⟩ := existsUnique_isComposite_of_isSegalSpace Z h p q
    have h₁ := (existsUnique_isComposite_of_isSegalSpace Z' h' _ _).unique (hw.map φ) hpq
    rwa [← (hφ a a).bijective_mapπ₀.1 (h₁.trans (mapSpace.mapπ₀_map_idPoint φ a).symm)]
  obtain ⟨x, y, p⟩ := u
  obtain ⟨⟨v, hv⟩, ⟨v', hv'⟩⟩ := hu
  constructor
  · obtain ⟨x₁, y₁, z₁, u₁, v₁, w₁, h1, e1, e2, e3⟩ := hv
    cases e1
    cases e3
    cases e2
    obtain ⟨q, rfl⟩ := (hφ y x).bijective_mapπ₀.2 v₁
    exact ⟨⟨y, x, q⟩, _, _, _, _, _, _, key p q h1, rfl, rfl, rfl⟩
  · obtain ⟨x₁, y₁, z₁, u₁, v₁, w₁, h1, e1, e2, e3⟩ := hv'
    cases e2
    cases e3
    cases e1
    obtain ⟨q, rfl⟩ := (hφ y x).bijective_mapπ₀.2 u₁
    exact ⟨⟨y, x, q⟩, _, _, _, _, _, _, key q p h1, rfl, rfl, rfl⟩

/-- A map of Segal spaces that induces weak homotopy equivalences on all spaces of arrows
preserves and reflects invertible arrows: an arrow is invertible exactly when its image is. -/
theorem isInvertible_map_iff_of_isSegalSpace {Z Z' : SimplicialObject SSet.{u}}
    (h : IsSegalSpace Z) (h' : IsSegalSpace Z') (φ : Z ⟶ Z')
    (hφ : ∀ x y : (Z _⦋0⦌) _⦋0⦌, IsWeakEquivalence (mapSpace.map φ x y))
    (e : (Z _⦋1⦌) _⦋0⦌) :
    IsInvertible Z' ((φ.app (op ⦋1⦌)).app (op ⦋0⦌) e) ↔ IsInvertible Z e := by
  rw [← HoArrow.isIso_ofEdge_iff, ← HoArrow.isIso_ofEdge_iff, ← HoArrow.map_ofEdge]
  exact ⟨HoArrow.IsIso.of_map_of_isSegalSpace h h' φ hφ, HoArrow.IsIso.map φ⟩

end HigherCat

end FurtherTheory.FusionLoops
