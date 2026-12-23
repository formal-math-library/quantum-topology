import Canon.HigherCat.Adjoints
import Canon.Lemmas.FurtherTheory.FusionLoops.Pinned.HoPoint
import Canon.Lemmas.HigherCat.AdjunctionUnit

/-!
# Where the unit and the counit of an adjunction cell begin and end

A 4-simplex `ω` of a bisimplicial space `Y` presents an adjunction
(`HigherCat.AdmitsAdjoints.IsAdjunctionCell`) between its objects `ω_1` and `ω_2`.  Its other
objects are identified with these two along paths that the cell `T` from `ω_{012}` to `ω_{234}`
chooses: `ω_3` with `ω_1`, and `ω_0` with `ω_2`.  The arrows of the homotopy category of `Y_{1,•}`
may move the ends of a 1-morphism along paths; this file shows that the unit and the counit do so
only as far as that identification asks.

## Main results

* `RefinedNotions.AdjunctionEnds.exists_unit_counit_ends`: the unit, from the identity of `ω_1` to
  `ω_{13}`, fixes its end at `ω_1`, and its other end goes from `ω_1` to `ω_3` as `T` does; the
  counit, from `ω_{02}` to the identity of `ω_2`, fixes its end at `ω_2`, and its other end goes
  from `ω_0` to `ω_2` as `T` does.
* `RefinedNotions.AdjunctionEnds.ends_eq_id`: when `T` fixes these objects, the unit and the counit
  fix both of their ends.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat

namespace RefinedNotions.AdjunctionEnds

section Segal

open FurtherTheory.FusionLoops.HigherCat (HoPoint)
open FurtherTheory.FusionLoops.HigherCat.HoPoint

variable {Z : SimplicialObject SSet.{u}} (hZ : IsSegalSpace Z) {u v v' w : HoArrow Z}
include hZ

/-- A composite of morphisms of the homotopy category of a Segal space is their composite. -/
theorem comp_eq_of_isComposite {p q r : HoPoint hZ} {f : p ⟶ q} {g : q ⟶ r} {h : p ⟶ r}
    (H : HoArrow.IsComposite (arrow f) (arrow g) (arrow h)) : f ≫ g = h := by
  obtain ⟨x, y, z, f', g', h', H, hf, hg, hh⟩ := H
  obtain ⟨rfl, hf⟩ := Sigma.mk.inj hf
  obtain ⟨rfl, hf⟩ := Sigma.mk.inj (eq_of_heq hf)
  obtain ⟨-, hg⟩ := Sigma.mk.inj hg
  obtain ⟨rfl, hg⟩ := Sigma.mk.inj (eq_of_heq hg)
  obtain ⟨-, hh⟩ := Sigma.mk.inj hh
  obtain ⟨-, hh⟩ := Sigma.mk.inj (eq_of_heq hh)
  cases hf
  cases hg
  cases hh
  exact composite_eq hZ H

/-- In a Segal space an arrow followed by an identity is the arrow. -/
theorem eq_of_isComposite_id {x : (Z _⦋0⦌) _⦋0⦌} (h : HoArrow.IsComposite u (HoArrow.id x) w) :
    w = u := by
  obtain ⟨h₁, h₂, h₃⟩ := h.endpoints
  obtain ⟨a, ha⟩ : ∃ a, u.src = a := ⟨_, rfl⟩
  obtain ⟨k, rfl⟩ := exists_arrow_eq (hZ := hZ) w (p := ⟨a⟩) (q := ⟨x⟩) (h₂.trans ha) h₃
  obtain ⟨f, rfl⟩ := exists_arrow_eq (hZ := hZ) u (p := ⟨a⟩) (q := ⟨x⟩) ha h₁
  exact congrArg arrow ((comp_eq_of_isComposite hZ (g := 𝟙 _) h).symm.trans (Category.comp_id f))

/-- In a Segal space an identity followed by an arrow is the arrow. -/
theorem eq_of_id_isComposite {x : (Z _⦋0⦌) _⦋0⦌} (h : HoArrow.IsComposite (HoArrow.id x) u w) :
    w = u := by
  obtain ⟨h₁, h₂, h₃⟩ := h.endpoints
  obtain ⟨a, ha⟩ : ∃ a, u.tgt = a := ⟨_, rfl⟩
  obtain ⟨k, rfl⟩ := exists_arrow_eq (hZ := hZ) w (p := ⟨x⟩) (q := ⟨a⟩) h₂ (h₃.trans ha)
  obtain ⟨f, rfl⟩ := exists_arrow_eq (hZ := hZ) u (p := ⟨x⟩) (q := ⟨a⟩) h₁.symm ha
  exact congrArg arrow ((comp_eq_of_isComposite hZ (f := 𝟙 _) h).symm.trans (Category.id_comp f))

/-- In a Segal space a left inverse of an arrow is equal to every right inverse. -/
theorem eq_of_inverse {x y : (Z _⦋0⦌) _⦋0⦌} (h : HoArrow.IsComposite u v (HoArrow.id x))
    (h' : HoArrow.IsComposite v' u (HoArrow.id y)) : v' = v := by
  obtain ⟨h₁, h₂, h₃⟩ := h.endpoints
  obtain ⟨k₁, k₂, k₃⟩ := h'.endpoints
  obtain ⟨f, rfl⟩ := exists_arrow_eq (hZ := hZ) u (p := ⟨x⟩) (q := ⟨y⟩) h₂.symm k₃.symm
  obtain ⟨g, rfl⟩ := exists_arrow_eq (hZ := hZ) v (p := ⟨y⟩) (q := ⟨x⟩) h₁.symm h₃.symm
  obtain ⟨g', rfl⟩ := exists_arrow_eq (hZ := hZ) v' (p := ⟨y⟩) (q := ⟨x⟩) k₂.symm k₁
  refine congrArg arrow ?_
  rw [← Category.comp_id g', ← comp_eq_of_isComposite hZ (h := 𝟙 _) h, ← Category.assoc,
    comp_eq_of_isComposite hZ (h := 𝟙 _) h', Category.id_comp]

end Segal

variable {Y : SimplicialObject (SimplicialObject SSet.{u})}

section Ends

variable {n m : ℕ}

/-- The object of a simplex at a vertex. -/
def vertexOf (ω : ((Y _⦋n⦌) _⦋0⦌) _⦋0⦌) (i : Fin (n + 1)) : ((Y _⦋0⦌) _⦋0⦌) _⦋0⦌ :=
  ((Y.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op).app (op ⦋0⦌)).app (op ⦋0⦌) ω

/-- How an arrow between two simplices moves their objects at a vertex. -/
noncomputable def endOf (W : HoArrow (Y _⦋n⦌)) (i : Fin (n + 1)) : HoArrow (Y _⦋0⦌) :=
  W.map (Y.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op)

/-- The objects of a face are objects of the simplex. -/
theorem vertexOf_map (ω : ((Y _⦋n⦌) _⦋0⦌) _⦋0⦌) (θ : ⦋m⦌ ⟶ ⦋n⦌) (i : Fin (m + 1)) :
    vertexOf (((Y.map θ.op).app (op ⦋0⦌)).app (op ⦋0⦌) ω) i = vertexOf ω (θ.toOrderHom i) :=
  map_op_map_op θ _ ω

/-- A face of an arrow moves the objects as the arrow does. -/
theorem endOf_map (W : HoArrow (Y _⦋n⦌)) (θ : ⦋m⦌ ⟶ ⦋n⦌) (i : Fin (m + 1)) :
    endOf (W.map (Y.map θ.op)) i = endOf W (θ.toOrderHom i) := by
  rw [endOf, HoArrow.map_map, ← Functor.map_comp, ← op_comp]
  rfl

/-- The identity of a simplex fixes its objects. -/
theorem endOf_id (ω : ((Y _⦋n⦌) _⦋0⦌) _⦋0⦌) (i : Fin (n + 1)) :
    endOf (HoArrow.id ω) i = HoArrow.id (vertexOf ω i) :=
  HoArrow.map_id_arrow _ ω

/-- An arrow begins at the objects of its source. -/
theorem src_endOf (W : HoArrow (Y _⦋n⦌)) (i : Fin (n + 1)) : (endOf W i).src = vertexOf W.src i :=
  rfl

/-- An arrow ends at the objects of its target. -/
theorem tgt_endOf (W : HoArrow (Y _⦋n⦌)) (i : Fin (n + 1)) : (endOf W i).tgt = vertexOf W.tgt i :=
  rfl

/-- A composite moves the objects by the composites. -/
theorem isComposite_endOf {u v w : HoArrow (Y _⦋n⦌)} (h : HoArrow.IsComposite u v w)
    (i : Fin (n + 1)) : HoArrow.IsComposite (endOf u i) (endOf v i) (endOf w i) :=
  h.map _

/-- A horizontal composite begins as the first factor and ends as the second, and both factors move
the object between them in the same way. -/
theorem ends_of_isHorizontalComposite {s t : ((Y _⦋2⦌) _⦋0⦌) _⦋0⦌} {α β γ : HoArrow (Y _⦋1⦌)}
    (h : AdmitsAdjoints.IsHorizontalComposite Y s t α β γ) :
    endOf γ 0 = endOf α 0 ∧ endOf α 1 = endOf β 0 ∧ endOf γ 1 = endOf β 1 := by
  obtain ⟨W, -, -, rfl, rfl, rfl⟩ := h
  have face (j : Fin 3) (i : Fin 2) : endOf (W.map (Y.δ j)) i = endOf W (j.succAbove i) :=
    endOf_map W (SimplexCategory.δ j) i
  exact ⟨(face 1 0).trans (face 2 0).symm, (face 2 1).trans (face 0 0).symm,
    (face 1 1).trans (face 0 1).symm⟩

end Ends

section Cell

variable {ω : ((Y _⦋4⦌) _⦋0⦌) _⦋0⦌}

/-- An edge joins its two vertices. -/
theorem vertexOf_edgeOf {n : ℕ} (ω : ((Y _⦋n⦌) _⦋0⦌) _⦋0⦌) {a b : Fin (n + 1)} (h : a ≤ b) :
    vertexOf (edgeOf Y ω a b) 0 = vertexOf ω a ∧ vertexOf (edgeOf Y ω a b) 1 = vertexOf ω b :=
  ⟨vertexOf_map ω _ 0, (vertexOf_map ω _ 1).trans (congrArg (vertexOf ω) (sup_of_le_right h))⟩

/-- **The ends of the unit and of the counit.**  In an adjunction cell the unit `η`, whiskered with
`r'` to `ηr`, and the counit `ε`, whiskered with `r` to `rε`, satisfy the triangle identity for `r'`
after the identification `T'` of `r` with `r'`, the inverse of `T`.  Then `η` fixes its first object
and moves the second as `T` does; and `ε` moves its first object as `T` does and fixes the other. -/
theorem ends_of_triangle_identity (hY : IsSegalSpace (Y _⦋0⦌)) {T T' : HoArrow (Y _⦋2⦌)}
    {η ε ηr rε z : HoArrow (Y _⦋1⦌)} {x : ((Y _⦋2⦌) _⦋0⦌) _⦋0⦌} {r r' e : ((Y _⦋1⦌) _⦋0⦌) _⦋0⦌}
    {s t s' t' : ((Y _⦋2⦌) _⦋0⦌) _⦋0⦌} (hT : HoArrow.IsComposite T' T (HoArrow.id x))
    (hη : AdmitsAdjoints.IsHorizontalComposite Y s t (HoArrow.id r') η ηr)
    (hε : AdmitsAdjoints.IsHorizontalComposite Y s' t' ε (HoArrow.id r) rε)
    (hz : HoArrow.IsComposite ηr rε z)
    (hz' : HoArrow.IsComposite z (T'.map (Y.δ 2)) (HoArrow.id e)) :
    endOf η 0 = HoArrow.id (vertexOf r' 1) ∧ endOf η 1 = endOf T 1 ∧
      endOf ε 0 = endOf T 0 ∧ endOf ε 1 = HoArrow.id (vertexOf r 0) := by
  obtain ⟨h₁, h₂, h₃⟩ := ends_of_isHorizontalComposite hη
  obtain ⟨k₁, k₂, k₃⟩ := ends_of_isHorizontalComposite hε
  rw [endOf_id] at h₁ h₂ k₂ k₃
  have hz₀ : endOf z 0 = endOf ε 0 := by
    have h := isComposite_endOf hz 0
    rw [h₁, k₁] at h
    exact eq_of_id_isComposite hY h
  have hz₁ : endOf z 1 = endOf η 1 := by
    have h := isComposite_endOf hz 1
    rw [h₃, k₃] at h
    exact eq_of_isComposite_id hY h
  have key (i : Fin 2) : endOf z i = endOf T i.castSucc := by
    have h := isComposite_endOf hz' i
    have h' := isComposite_endOf hT i.castSucc
    rw [endOf_id] at h h'
    have e : endOf (T'.map (Y.δ 2)) i = endOf T' i.castSucc :=
      (endOf_map T' (SimplexCategory.δ 2) i).trans (by fin_cases i <;> rfl)
    rw [e] at h
    exact eq_of_inverse hY h' h
  exact ⟨h₂.symm, hz₁.symm.trans (key 1), hz₀.symm.trans (key 0), k₂⟩

/-- **An adjunction cell is an adjunction between its objects `ω_1` and `ω_2`.**  It has a unit from
the identity of `ω_1` to `ω_{13}` and a counit from `ω_{02}` to the identity of `ω_2`, and an
invertible cell `T` that identifies `ω_3` with `ω_1` and `ω_0` with `ω_2`: the unit fixes `ω_1` and
moves its other object to `ω_3` as `T` does, the counit fixes `ω_2` and moves `ω_0` there as `T`
does. -/
theorem exists_unit_counit_ends (hY : IsSegalSpace (Y _⦋0⦌))
    (h : AdmitsAdjoints.IsAdjunctionCell Y ω) :
    ∃ (T : HoArrow (Y _⦋2⦌)) (η ε : HoArrow (Y _⦋1⦌)), T.IsIso ∧
      T.src = triangleOf Y ω 0 1 2 ∧ T.tgt = triangleOf Y ω 2 3 4 ∧
      η.src = edgeOf Y ω 1 1 ∧ η.tgt = edgeOf Y ω 1 3 ∧
      ε.src = edgeOf Y ω 0 2 ∧ ε.tgt = edgeOf Y ω 2 2 ∧
      endOf η 0 = HoArrow.id (vertexOf ω 1) ∧ endOf η 1 = endOf T 1 ∧
      endOf ε 0 = endOf T 0 ∧ endOf ε 1 = HoArrow.id (vertexOf ω 2) := by
  obtain ⟨T, T', η, ε, -, -, -, -, ηr, rε, hTs, hTt, hT, hT', hηs, hηt, hεs, hεt, -, -, hηr, hrε, -,
    -, -, z, hz, hz'⟩ := h
  have e := ends_of_triangle_identity hY hT' hηr hrε hz hz'
  rw [(vertexOf_edgeOf ω (by decide)).1, (vertexOf_edgeOf ω (by decide)).2] at e
  exact ⟨T, η, ε, ⟨⟨T', hT⟩, T', hT'⟩, hTs, hTt, hηs, hηt, hεs, hεt, e⟩

/-- **Fixed ends.**  Under the triangle identity of `ends_of_triangle_identity`, when `T` fixes its
first two objects, the unit and the counit fix both of theirs. -/
theorem ends_eq_id (hY : IsSegalSpace (Y _⦋0⦌)) {T T' : HoArrow (Y _⦋2⦌)}
    {η ε ηr rε z : HoArrow (Y _⦋1⦌)} {x : ((Y _⦋2⦌) _⦋0⦌) _⦋0⦌} {r r' e : ((Y _⦋1⦌) _⦋0⦌) _⦋0⦌}
    {s t s' t' : ((Y _⦋2⦌) _⦋0⦌) _⦋0⦌} (hT : HoArrow.IsComposite T' T (HoArrow.id x))
    (hη : AdmitsAdjoints.IsHorizontalComposite Y s t (HoArrow.id r') η ηr)
    (hε : AdmitsAdjoints.IsHorizontalComposite Y s' t' ε (HoArrow.id r) rε)
    (hz : HoArrow.IsComposite ηr rε z)
    (hz' : HoArrow.IsComposite z (T'.map (Y.δ 2)) (HoArrow.id e))
    (h₀ : endOf T 0 = HoArrow.id (endOf T 0).src) (h₁ : endOf T 1 = HoArrow.id (endOf T 1).src)
    (i : Fin 2) :
    endOf η i = HoArrow.id (vertexOf η.src i) ∧ endOf ε i = HoArrow.id (vertexOf ε.src i) := by
  obtain ⟨k₁, k₂, k₃, k₄⟩ := ends_of_triangle_identity hY hT hη hε hz hz'
  have key {W : HoArrow (Y _⦋1⦌)} {i : Fin 2} {y : ((Y _⦋0⦌) _⦋0⦌) _⦋0⦌}
      (h : endOf W i = HoArrow.id y) : endOf W i = HoArrow.id (vertexOf W.src i) := by
    have : vertexOf W.src i = y := congrArg HoArrow.src h
    rw [h, this]
  fin_cases i
  · exact ⟨key k₁, key (k₃.trans h₀)⟩
  · exact ⟨key (k₂.trans h₁), key k₄⟩

end Cell

end RefinedNotions.AdjunctionEnds
