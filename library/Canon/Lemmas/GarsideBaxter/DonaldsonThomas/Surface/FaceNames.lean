/-
Ideal triangulations with renamed faces.
-/
import Canon.FockGoncharov.HigherTeichmuller.FramingActions
import Canon.FockGoncharov.HigherTeichmuller.InnerCoordinates
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.Flip.SideIso
import Canon.Lemmas.Surface.IdealTriangulation

/-!
# Renaming the faces of an ideal triangulation

A triangulation with its faces named by another set has the same inner vertices, the same
exchange matrix, the same coordinates of framed local systems and the same rotation images.

## Main statements

* `GarsideBaxter.DonaldsonThomas.renamedFaces`: the triangulation with renamed faces.
* `GarsideBaxter.DonaldsonThomas.hasInnerCoordinates_renamedFaces`: the same coordinates.
* `GarsideBaxter.DonaldsonThomas.isRotationImage_renamedFaces`: the same rotation images.
-/

open Cluster FockGoncharov Surface

noncomputable section

namespace GarsideBaxter.DonaldsonThomas

variable {F F' E : Type*} {m : ℕ}

/-- The triangulation with the face `φ f` named `f`. -/
def renamedFaces {S : Type*} [TopologicalSpace S] (T : IdealTriangulation S F E) (φ : F' ≃ F) :
    IdealTriangulation S F' E where
  side := fun f => T.side (φ f)
  finite_faces := have := T.finite_faces; Finite.of_equiv F φ.symm
  side_surjective e := by
    obtain ⟨f, k, h⟩ := T.side_surjective e
    exact ⟨φ.symm f, k, by rw [φ.apply_symm_apply]; exact h⟩
  side_le_two p q r h h' := by
    rcases T.side_le_two (φ p.1, p.2) (φ q.1, q.2) (φ r.1, r.2) h h' with h | h | h <;>
      simp [Prod.ext_iff] at h <;> simp [Prod.ext_iff, h]
  toHomeomorph :=
    (IdealRealization.mapHomeomorph φ (Equiv.refl E) fun _ _ => rfl).trans T.toHomeomorph

/-- Renaming the faces turns no face and glues the same sides. -/
def faceRenaming (side : F → Fin 3 → E) (φ : F' ≃ F) :
    SideIso (fun f => side (φ f)) side where
  face := φ
  turn := fun _ => 0
  side_eq_iff := fun _ _ _ _ => by simp

/-- The inner vertices of a renamed triangulation. -/
def renamingEquiv (side : F → Fin 3 → E) (φ : F' ≃ F) :
    InnerVertex (fun f => side (φ f)) m ≃ InnerVertex side m :=
  (faceRenaming side φ).innerVertexEquiv

/-- A renamed vertex of a face. -/
theorem renamingEquiv_of_eq {side : F → Fin 3 → E} {φ : F' ≃ F}
    {v : InnerVertex (fun f => side (φ f)) m} {f : F'} {p : TriangleVertex m}
    (h : v.1 = Quot.mk _ (f, p)) : (renamingEquiv side φ v).1 = Quot.mk _ (φ f, p) := by
  change (faceRenaming side φ).vertexEquiv v.1 = _
  rw [h, SideIso.vertexEquiv_mk, SideIso.faceVertexEquiv_apply]
  rfl

/-- A vertex whose renamed vertex lies in a face lies in the renamed face. -/
theorem eq_of_renamingEquiv {side : F → Fin 3 → E} {φ : F' ≃ F}
    {v : InnerVertex (fun f => side (φ f)) m} {f : F'} {p : TriangleVertex m}
    (h : (renamingEquiv side φ v).1 = Quot.mk _ (φ f, p)) : v.1 = Quot.mk _ (f, p) := by
  refine (faceRenaming side φ).vertexEquiv.injective ?_
  rw [SideIso.vertexEquiv_mk, SideIso.faceVertexEquiv_apply]
  exact h

variable {M : Type*} [TopologicalSpace M] {P : Finset M} {K : Type*} [Field K]
  {L : FramedLocalSystem K m P}

/-- **Renaming the faces keeps the coordinates.** -/
theorem hasInnerCoordinates_renamedFaces (T : IdealTriangulation ↥((P : Set M)ᶜ) F E) (φ : F' ≃ F)
    (x : InnerVertex T.side m → K) :
    HasInnerCoordinates (renamedFaces T φ) L (fun v => x (renamingEquiv T.side φ v)) ↔
      HasInnerCoordinates T L x := by
  constructor
  · rintro ⟨h₁, h₂⟩
    refine ⟨fun f => ?_, fun f g k l hs hne => ?_⟩
    · obtain ⟨f, rfl⟩ := φ.surjective f
      obtain ⟨G, hG, hgen, hx⟩ := h₁ f
      refine ⟨G, hG, hgen, fun v p hv hp => ?_⟩
      obtain ⟨v, rfl⟩ := (renamingEquiv T.side φ).surjective v
      exact hx v p (eq_of_renamingEquiv hv) hp
    · obtain ⟨f, rfl⟩ := φ.surjective f
      obtain ⟨g, rfl⟩ := φ.surjective g
      obtain ⟨G, g0, g1, g2, g3, hx⟩ := h₂ f g k l hs fun h => hne (by simp_all)
      refine ⟨G, g0, g1, g2, g3, fun v p hv hp => ?_⟩
      obtain ⟨v, rfl⟩ := (renamingEquiv T.side φ).surjective v
      exact hx v p (eq_of_renamingEquiv hv) hp
  · rintro ⟨h₁, h₂⟩
    refine ⟨fun f => ?_, fun f g k l hs hne => ?_⟩
    · obtain ⟨G, hG, hgen, hx⟩ := h₁ (φ f)
      exact ⟨G, hG, hgen, fun v p hv hp => hx _ p (renamingEquiv_of_eq hv) hp⟩
    · obtain ⟨G, g0, g1, g2, g3, hx⟩ := h₂ (φ f) (φ g) k l hs fun h => hne (by simpa using h)
      exact ⟨G, g0, g1, g2, g3, fun v p hv hp => hx _ p (renamingEquiv_of_eq hv) hp⟩

/-- Renaming the faces keeps the rotation images. -/
theorem isRotationImage_renamedFaces (T : IdealTriangulation ↥((P : Set M)ᶜ) F E) (e : F' ≃ F)
    (L L' : FramedLocalSystem K m P) :
    IsRotationImage (renamedFaces T e) L L' ↔ IsRotationImage T L L' := by
  have hb : ∀ a, (renamedFaces T e).IsBoundaryEdge a ↔ T.IsBoundaryEdge a := fun a =>
    (e.prodCongr (Equiv.refl (Fin 3))).existsUnique_congr fun {_} => Iff.rfl
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · intro h f k hf
    obtain ⟨f, rfl⟩ := e.surjective f
    exact h f k ((hb _).2 hf)
  · exact fun h f k hf => h (e f) k ((hb _).1 hf)

end GarsideBaxter.DonaldsonThomas
