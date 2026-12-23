/-
Every gluing of tetrahedra comes from one whose sides are glued in ordered pairs.
-/
import Canon.Bridge.Proofs.TuraevViro.StateSum
import Canon.Lemmas.SpineCalculus.TruncatedSpace

/-!
# Ordering the two sides of each face

`TuraevViro.GluedTetrahedra` lists the two sides of a face in an order, which
`Canon.GluedTriangulation` does not.  Choosing an order for every face shows that each
triangulation of the second kind comes from one of the first kind.

## Main results

* `Published2.Links.GluedTriangulation.surjective_toOtherTriangulation`: every triangulation
  `Canon.GluedTriangulation M` is that of some official triangulation by glued tetrahedra.
* `Published2.Links.GluedTriangulation.t2Space`: a glued space is Hausdorff.
-/

noncomputable section

open Function TuraevViro

namespace Published2.Links.GluedTriangulation

/-- The sides of the tetrahedra, as the first and second sides of the faces, for a chosen order. -/
def sideEquiv (G : Canon.TetrahedralGluing) : G.Face × Bool ≃ G.Tetrahedron × Fin 4 :=
  Equiv.ofBijective (fun z => if z.2 then G.partner (Quot.out z.1) else Quot.out z.1) <| by
    have hout : ∀ F : G.Face, G.face (Quot.out F) = F := Quot.out_eq
    constructor
    · rintro ⟨F, b⟩ ⟨F', b'⟩ h
      have hF : F = F' := by
        rw [← hout F, ← hout F', G.face_eq_iff]
        cases b <;> cases b' <;> simp only [if_true, if_false, Bool.false_eq_true] at h
        · exact .inl h.symm
        · exact .inr (by rw [h, G.partner_partner])
        · exact .inr h.symm
        · exact .inl (by rw [← G.partner_partner (Quot.out F'), ← h, G.partner_partner])
      subst hF
      cases b <;> cases b' <;> simp only [if_true, if_false, Bool.false_eq_true] at h
      · rfl
      · exact absurd h.symm (G.partner_ne _)
      · exact absurd h (G.partner_ne _)
      · rfl
    · intro p
      obtain h | h := (G.face_eq_iff _ p).1 (hout (G.face p))
      · exact ⟨(G.face p, false), h.symm⟩
      · exact ⟨(G.face p, true), h.symm⟩

/-- The second side of a face is the partner of the first. -/
theorem sideEquiv_true (G : Canon.TetrahedralGluing) (F : G.Face) :
    sideEquiv G (F, true) = G.partner (sideEquiv G (F, false)) :=
  rfl

variable {M : Type*} [TopologicalSpace M]

/-- The official triangulation with the tetrahedra and the gluings of `G`, the sides of each face
being put in the chosen order. -/
@[reducible]
def ordered (G : Canon.TetrahedralGluing) (e : GluedSpace (sideEquiv G)
    (fun F => G.vertexMap (sideEquiv G (F, false))) G.IsIdealCorner ≃ₜ M) : GluedTetrahedra M where
  Tet := G.Tetrahedron
  Face := G.Face
  side := sideEquiv G
  perm F := G.vertexMap (sideEquiv G (F, false))
  perm_apex _ := G.vertexMap_opposite _
  ideal := G.IsIdealCorner
  ideal_perm _ b hb := (G.isIdealCorner_glue _ b hb).symm
  homeo := e

/-- Forgetting the order of the sides gives the gluing back. -/
theorem toOtherGluing_ordered (G : Canon.TetrahedralGluing) (e : GluedSpace (sideEquiv G)
    (fun F => G.vertexMap (sideEquiv G (F, false))) G.IsIdealCorner ≃ₜ M) :
    (ordered G e).toOtherGluing = G := by
  have h1 : (ordered G e).toOtherGluing.partner = G.partner := funext fun p => by
    obtain ⟨⟨F, b⟩, rfl⟩ := (ordered G e).side.surjective p
    rw [(ordered G e).toOtherGluing_partner_side]
    cases b
    · exact sideEquiv_true G F
    · exact (G.partner_partner _).symm
  have h2 : (ordered G e).toOtherGluing.vertexMap = G.vertexMap := funext fun p => by
    obtain ⟨⟨F, b⟩, rfl⟩ := (ordered G e).side.surjective p
    rw [(ordered G e).toOtherGluing_vertexMap_side]
    cases b
    · rfl
    · exact (G.vertexMap_partner _).symm
  exact (Canon.TetrahedralGluing.mk.injEq ..).mpr
    ⟨rfl, HEq.rfl, heq_of_eq h1, heq_of_eq h2, HEq.rfl⟩

/-- Equal gluings have the same space, point by point. -/
theorem exists_homeomorph_of_eq {A B : Canon.TetrahedralGluing} (h : A = B) :
    ∃ k : A.GluedSpace ≃ₜ B.GluedSpace, ∀ (p : A.TruncatedPieces) (q : B.TruncatedPieces),
      HEq p.1.1 q.1.1 → (p.1.2 : Fin 4 → ℝ) = q.1.2 → k (Quot.mk _ p) = Quot.mk _ q := by
  subst h
  refine ⟨Homeomorph.refl _, fun p q h h' => congrArg (Quot.mk _) ?_⟩
  exact Subtype.ext (Sigma.ext (eq_of_heq h) (heq_of_eq (Subtype.ext h')))

/-- Triangulations with the same gluing and the same points are equal. -/
theorem eq_of_homeomorph_eq {A B : Canon.GluedTriangulation M}
    (h : A.toTetrahedralGluing = B.toTetrahedralGluing)
    (h' : ∀ (p : A.TruncatedPieces) (q : B.TruncatedPieces), HEq p.1.1 q.1.1 →
      (p.1.2 : Fin 4 → ℝ) = q.1.2 → A.homeomorph (Quot.mk _ p) = B.homeomorph (Quot.mk _ q)) :
    A = B := by
  obtain ⟨A, e, he⟩ := A
  obtain ⟨B, f, hf⟩ := B
  obtain rfl : A = B := h
  obtain rfl : e = f := by
    ext x
    induction x using Quot.ind with
    | mk p => exact h' p p HEq.rfl rfl
  rfl

/-- **Every triangulation `Canon.GluedTriangulation M` is that of an official triangulation of `M`
by glued tetrahedra**, the sides of each face being put in an order. -/
theorem surjective_toOtherTriangulation (hM : Canon.IsTopologicalManifoldWithBoundary 3 M) :
    Surjective fun T : GluedTetrahedra M =>
      (T.toOtherTriangulation hM : Canon.GluedTriangulation M) := by
  intro T
  let T₀ := ordered T.toTetrahedralGluing (Homeomorph.refl _)
  obtain ⟨k, hk⟩ := exists_homeomorph_of_eq
    (toOtherGluing_ordered T.toTetrahedralGluing (Homeomorph.refl _))
  refine ⟨ordered T.toTetrahedralGluing
    (T₀.otherSpaceHomeomorph.trans (k.trans T.homeomorph)), ?_⟩
  refine eq_of_homeomorph_eq (toOtherGluing_ordered _ _) fun p q h h' => ?_
  exact congrArg T.homeomorph (hk _ _ h h')

/-- The space glued from the truncated tetrahedra is Hausdorff. -/
theorem t2Space (G : Canon.TetrahedralGluing) : T2Space G.GluedSpace := by
  let T₀ := ordered G (Homeomorph.refl _)
  obtain ⟨k, -⟩ := exists_homeomorph_of_eq (toOtherGluing_ordered G (Homeomorph.refl _))
  have := SpineCalculus.t2Space T₀
  exact (T₀.otherSpaceHomeomorph.trans k).t2Space

end Published2.Links.GluedTriangulation

end
