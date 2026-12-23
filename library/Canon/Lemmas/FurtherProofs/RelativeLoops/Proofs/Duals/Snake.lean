import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.Paste
import Canon.CobordismProgram.Noncompact.Proofs.HalfDualizable.TriangleData
import Canon.Lemmas.FurtherProofs.RelativeLoops.Proofs.Duals.Basic

/-!
# The unit and the counit of an adjunction on a 3-simplex

An adjunction between two edges `l` and `f` of a pinned plane is presented by a 4-simplex with the
edges `f`, `l`, `f`, `l`. Pasting the cells between its edges and those of any 3-simplex with the
edges `f`, `l`, `f` carries the unit and the counit to that simplex.

## Main results

* `FurtherProofs.RelativeLoops.exists_isSnake`
* `FurtherProofs.RelativeLoops.nonempty_iso_of_isAdjointPair`
-/

universe u

open CategoryTheory Simplicial Opposite

namespace FurtherProofs.RelativeLoops

open HigherCat HigherCat.Bridge CobordismLow.DimensionTwo.DualPart

variable {V : SimplicialObject (SimplicialObject SSet.{u})} (hV : IsPinned V)

section Four

variable {ω : levelPoint V 4} {a : hV.Cell (edgeOf V ω 1 2) (edgeOf V ω 3 4)}
  {b : hV.Cell (edgeOf V ω 0 1) (edgeOf V ω 2 3)} [IsIso a] [IsIso b]
  {η : hV.Cell (edgeOf V ω 1 1) (edgeOf V ω 1 3)} {ε : hV.Cell (edgeOf V ω 0 2) (edgeOf V ω 2 2)}

/-- A cell on the left adjoint is recovered from its composite with the counit. -/
theorem comp_leftZigzag_hcomp_comp (h : a ≫ hV.leftZigzag a b η ε = 𝟙 _)
    (k : hV.Cell (edgeOf V ω 1 2) (edgeOf V ω 1 2)) :
    a ≫ hV.leftZigzag a b η (hV.hcomp (ω := ω) (i := 0) (j := 1) (k := 2) (i' := 0) (j' := 1)
      (k' := 2) (by decide) (by decide) (by decide) (by decide) (𝟙 _) k ≫ ε) = k := by
  have hc : hV.copyCounit a b (hV.hcomp (ω := ω) (i := 0) (j := 1) (k := 2) (i' := 0) (j' := 1)
      (k' := 2) (by decide) (by decide) (by decide) (by decide) (𝟙 _) k ≫ ε) =
      hV.hcomp (ω := ω) (i := 2) (j := 3) (k := 4) (i' := 2) (j' := 3) (k' := 4) (by decide)
        (by decide) (by decide) (by decide) (𝟙 _) (inv a ≫ k ≫ a) ≫ hV.copyCounit a b ε := by
    rw [IsPinned.copyCounit, IsPinned.copyCounit, ← Category.assoc, ← Category.assoc,
      hV.hcomp_comp, hV.hcomp_comp]
    simp
  have hz : hV.leftZigzag a b η (hV.hcomp (ω := ω) (i := 0) (j := 1) (k := 2) (i' := 0) (j' := 1)
      (k' := 2) (by decide) (by decide) (by decide) (by decide) (𝟙 _) k ≫ ε) =
      (inv a ≫ k ≫ a) ≫ hV.leftZigzag a b η ε := by
    rw [IsPinned.leftZigzag, IsPinned.leftZigzag, hc]
    conv_lhs =>
      rw [← Category.comp_id (𝟙 (⟨edgeOf V ω 1 2⟩ : HoPoint (hV.segal 1))),
        ← hV.hcomp_comp (i' := 1) (j' := 2) (k' := 4) (hij' := by decide) (hjk' := by decide),
        ← hV.hcomp_assoc (hij := by decide) (hjk := by decide) (hij' := by decide)
          (hjk' := by decide), hV.hcomp_id, ← Category.assoc, hV.hcomp_comp, Category.comp_id,
        Category.id_comp]
    conv_rhs =>
      rw [← hV.hcomp_id_left (i := 3) (k := 4) (k' := 4) (by decide) (by decide)
        (inv a ≫ k ≫ a), ← Category.assoc, hV.hcomp_comp, Category.comp_id, Category.id_comp]
  rw [hz]
  simp only [Category.assoc, IsIso.hom_inv_id_assoc]
  rw [h, Category.comp_id]

/-- The unit and the counit of an adjunction, on a 3-simplex with isomorphic edges. -/
theorem exists_isSnake_of_isTriangleData (h : hV.IsTriangleData a b η ε) {Ω : levelPoint V 3}
    (p : hV.Cell (edgeOf V Ω 0 1) (edgeOf V ω 0 1)) (q : hV.Cell (edgeOf V Ω 1 2) (edgeOf V ω 1 2))
    (r : hV.Cell (edgeOf V Ω 2 3) (edgeOf V ω 2 3)) [IsIso p] [IsIso q] [IsIso r] :
    ∃ (η' : hV.Cell (edgeOf V Ω 1 1) (edgeOf V Ω 1 3))
      (ε' : hV.Cell (edgeOf V Ω 0 2) (edgeOf V Ω 2 2)), IsSnake hV η' ε' := by
  let κ₁ := hV.face _ (IsPinned.levelMap_edge_vertex Ω (i := 1) (j := 2) (by decide)).1
    (IsPinned.levelMap_edge_vertex ω (i := 1) (j := 2) (by decide)).1 q
  let κ₂ := hV.face _ (IsPinned.levelMap_edge_vertex Ω (i := 1) (j := 2) (by decide)).2
    (IsPinned.levelMap_edge_vertex ω (i := 1) (j := 2) (by decide)).2 q
  have : IsIso κ₂ := hV.isIso_face _ _ _ q
  let u := vertexCell hV 1 1 κ₁
  let v := vertexCell hV 2 2 κ₂
  have : IsIso v := hV.isIso_face _ _ _ κ₂
  let s := paste hV (i := 1) (j := 2) (k := 3) (i' := 1) (j' := 2) (k' := 3) (by decide)
    (by decide) (by decide) (by decide) q r
  let t := paste hV (i := 0) (j := 1) (k := 2) (i' := 0) (j' := 1) (k' := 2) (by decide)
    (by decide) (by decide) (by decide) p q
  have : IsIso s := isIso_paste hV
  have : IsIso t := isIso_paste hV
  have hp : paste hV (i := 0) (j := 1) (k := 1) (i' := 0) (j' := 1) (k' := 1) (by decide)
      (by decide) (by decide) (by decide) p u = p :=
    paste_degenerate_right hV (by decide) (by decide) κ₁ p
  have hr : paste hV (i := 2) (j := 2) (k := 3) (i' := 2) (j' := 2) (k' := 3) (by decide)
      (by decide) (by decide) (by decide) v r = r :=
    paste_degenerate_left hV (by decide) (by decide) κ₂ r
  have hw : paste hV (i := 0) (j := 2) (k := 3) (i' := 0) (j' := 2) (k' := 3) (by decide)
      (by decide) (by decide) (by decide) t r = paste hV (i := 0) (j := 1) (k := 3) (i' := 0)
        (j' := 1) (k' := 3) (by decide) (by decide) (by decide) (by decide) p s :=
    paste_assoc hV _ _ _ _ _ _ p q r
  refine ⟨u ≫ η ≫ inv s, t ≫ ε ≫ inv v, ?_, fun k k' e => ?_⟩
  · have h₁ : paste hV (ω := Ω) (ω' := Ω) (i := 0) (j := 1) (k := 1) (i' := 0) (j' := 1) (k' := 3)
        (by decide) (by decide) (by decide) (by decide) (𝟙 _) (u ≫ η ≫ inv s) ≫
          paste hV (i := 0) (j := 1) (k := 3) (i' := 0) (j' := 1) (k' := 3) (by decide) (by decide)
            (by decide) (by decide) p s =
        p ≫ paste hV (i := 0) (j := 1) (k := 1) (i' := 0) (j' := 1) (k' := 3) (by decide)
          (by decide) (by decide) (by decide) (𝟙 _) η := by
      conv_rhs => rw [← hp, paste_comp]
      rw [paste_comp]
      simp
    have h₂ : paste hV (ω := Ω) (ω' := Ω) (i := 0) (j := 2) (k := 3) (i' := 2) (j' := 2) (k' := 3)
        (by decide) (by decide) (by decide) (by decide) (t ≫ ε ≫ inv v) (𝟙 _) ≫ r =
        paste hV (i := 0) (j := 2) (k := 3) (i' := 0) (j' := 2) (k' := 3) (by decide)
          (by decide) (by decide) (by decide) t r ≫
          paste hV (i := 0) (j := 2) (k := 3) (i' := 2) (j' := 2) (k' := 3) (by decide)
            (by decide) (by decide) (by decide) ε (𝟙 _) := by
      conv_lhs => rw [← hr, paste_comp]
      rw [paste_comp]
      simp
    refine @IsIso.of_isIso_comp_right _ _ _ _ _ _ r _ ?_
    rw [← paste_self, ← paste_self, Category.assoc, h₂, hw, ← Category.assoc, h₁, Category.assoc,
      paste_self, paste_self]
    have : IsIso (hV.rightZigzag η ε) := h.right ▸ inferInstance
    exact IsIso.comp_isIso (f := p) (h := hV.rightZigzag η ε)
  · have h₃ : ∀ k : hV.Cell (edgeOf V Ω 1 2) (edgeOf V Ω 1 2),
        hV.hcomp (ω := Ω) (i := 0) (j := 1) (k := 2) (i' := 0) (j' := 1) (k' := 2) (by decide)
          (by decide) (by decide) (by decide) (𝟙 _) k ≫ t =
        t ≫ hV.hcomp (ω := ω) (i := 0) (j := 1) (k := 2) (i' := 0) (j' := 1) (k' := 2) (by decide)
          (by decide) (by decide) (by decide) (𝟙 _) (inv q ≫ k ≫ q) := fun k => by
      rw [← paste_self, ← paste_self, paste_comp, paste_comp]
      simp
    dsimp only at e
    rw [reassoc_of% (h₃ k), reassoc_of% (h₃ k'), cancel_epi, ← Category.assoc _ ε,
      ← Category.assoc _ ε, cancel_mono] at e
    have e' := (comp_leftZigzag_hcomp_comp hV h.left (inv q ≫ k ≫ q)).symm.trans
      ((congrArg (fun g => a ≫ hV.leftZigzag a b η g) e).trans
        (comp_leftZigzag_hcomp_comp hV h.left (inv q ≫ k' ≫ q)))
    rwa [cancel_epi, cancel_mono] at e'

end Four

variable {l f : levelPoint V 1}

/-- Two adjoint edges are those of a 4-simplex with the two triangle identities. -/
theorem exists_isTriangleData (h : AdmitsAdjoints.IsAdjointPair V l f) :
    ∃ (ω : levelPoint V 4) (a : hV.Cell (edgeOf V ω 1 2) (edgeOf V ω 3 4))
      (b : hV.Cell (edgeOf V ω 0 1) (edgeOf V ω 2 3)) (_ : IsIso a) (_ : IsIso b)
      (η : hV.Cell (edgeOf V ω 1 1) (edgeOf V ω 1 3))
      (ε : hV.Cell (edgeOf V ω 0 2) (edgeOf V ω 2 2)) (x : hV.Cell l (edgeOf V ω 1 2))
      (y : hV.Cell f (edgeOf V ω 2 3)), hV.IsTriangleData a b η ε ∧ IsIso x ∧ IsIso y := by
  obtain ⟨ω, hω, ⟨x, hx, hxs, hxt⟩, y, hy, hys, hyt⟩ := h
  obtain ⟨a, b, ha, hb, η, ε, hd⟩ :=
    CobordismProgram.Noncompact.exists_isTriangleData_of_isAdjunctionCell hV hω
  obtain ⟨x, rfl⟩ := HoPoint.exists_arrow_eq (hZ := hV.segal 1) x (p := ⟨l⟩)
    (q := ⟨edgeOf V ω 1 2⟩) hxs hxt
  obtain ⟨y, rfl⟩ := HoPoint.exists_arrow_eq (hZ := hV.segal 1) y (p := ⟨f⟩)
    (q := ⟨edgeOf V ω 2 3⟩) hys hyt
  exact ⟨ω, a, b, ha, hb, η, ε, x, y, hd, (HoPoint.isIso_iff x).2 hx, (HoPoint.isIso_iff y).2 hy⟩

/-- An adjunction gives a unit and a counit on every 3-simplex with the edges `f`, `l`, `f`. -/
theorem exists_isSnake (h : AdmitsAdjoints.IsAdjointPair V l f) {Ω : levelPoint V 3}
    (i₀ : Nonempty ((⟨edgeOf V Ω 0 1⟩ : HoPoint (hV.segal 1)) ≅ ⟨f⟩))
    (i₁ : Nonempty ((⟨edgeOf V Ω 1 2⟩ : HoPoint (hV.segal 1)) ≅ ⟨l⟩))
    (i₂ : Nonempty ((⟨edgeOf V Ω 2 3⟩ : HoPoint (hV.segal 1)) ≅ ⟨f⟩)) :
    ∃ (η : hV.Cell (edgeOf V Ω 1 1) (edgeOf V Ω 1 3))
      (ε : hV.Cell (edgeOf V Ω 0 2) (edgeOf V Ω 2 2)), IsSnake hV η ε := by
  obtain ⟨ω, a, b, _, _, η, ε, x, y, hd, _, _⟩ := exists_isTriangleData hV h
  exact exists_isSnake_of_isTriangleData hV hd (i₀.some.hom ≫ y ≫ inv b) (i₁.some.hom ≫ x)
    (i₂.some.hom ≫ y)

/-- The ends of two adjoint edges. -/
theorem nonempty_iso_of_isAdjointPair (h : AdmitsAdjoints.IsAdjointPair V l f) :
    Nonempty ((⟨endOf f⟩ : HoPoint (hV.segal 0)) ≅ ⟨startOf l⟩) ∧
      Nonempty ((⟨endOf l⟩ : HoPoint (hV.segal 0)) ≅ ⟨startOf f⟩) := by
  obtain ⟨ω, a, b, _, _, η, ε, x, y, -, _, _⟩ := exists_isTriangleData hV h
  have e : ∀ {i j : Fin 5} (hij : i ≤ j), _ := fun {i j} hij =>
    IsPinned.levelMap_edge_vertex ω hij
  have := hV.isIso_face _ rfl (e (i := 0) (j := 1) (by decide)).2 (y ≫ inv b)
  have := hV.isIso_face _ rfl (e (i := 1) (j := 2) (by decide)).1 x
  have := hV.isIso_face _ rfl (e (i := 1) (j := 2) (by decide)).2 x
  have := hV.isIso_face _ rfl (e (i := 2) (j := 3) (by decide)).1 y
  exact ⟨⟨asIso (hV.face _ rfl (e (i := 0) (j := 1) (by decide)).2 (y ≫ inv b)) ≪≫
      (asIso (hV.face _ rfl (e (i := 1) (j := 2) (by decide)).1 x)).symm⟩,
    ⟨asIso (hV.face _ rfl (e (i := 1) (j := 2) (by decide)).2 x) ≪≫
      (asIso (hV.face _ rfl (e (i := 2) (j := 3) (by decide)).1 y)).symm⟩⟩

end FurtherProofs.RelativeLoops
