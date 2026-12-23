import Canon.Lemmas.FurtherTheory.PointDefects.Balls
import Canon.Lemmas.FurtherTheory.PointDefects.MappingCylinder

/-!
# Balls around points on isomorphic spheres

* `FurtherTheory.toHom_comp_isoHom_of_isPointBall`: an isomorphism of two spheres turns the ball
  around a point on the first into that on the second.
-/

open Finset CategoryTheory DefectTQFT DefectTQFT.StratifiedComplex FurtherTheory.RTDefect
open FurtherTheory.PointDefects

universe u

namespace FurtherTheory

/-- An isomorphism of the bases of two cones of the same kind extends to the cones. -/
theorem exists_iso_ballComplex {n : ℕ} {L : Fin (n + 1) → Type u} {K K' : StratifiedComplex L 1}
    (e : Iso K K') {a a' : ℕ} (ha : a ∉ K.vertices) (ha' : a' ∉ K'.vertices) (x : L 0) (ε : ℤˣ) :
    ∃ E : Iso (ballComplex K a x ε) (ballComplex K' a' x ε),
      IsAlong (R := K) (R' := K') E id id e.toHomeomorph := by
  obtain ⟨f, hf⟩ : ∃ f : Iso ((ballComplex K a x ε).link a) ((ballComplex K' a' x ε).link a'),
      ∀ y z, y.1 = z.1 → (f.toHomeomorph y).1 = (e.toHomeomorph z).1 := by
    rw [link_ballComplex ha, link_ballComplex ha']
    exact ⟨e.reverse, fun y z h => congrArg (fun y => (e.toHomeomorph y).1) (Subtype.ext h)⟩
  obtain ⟨E, -, hE⟩ := exists_iso_of_isConeAt isConeAt_ballComplex isConeAt_ballComplex f
    ((if_pos rfl).trans (if_pos rfl).symm)
    (orient_ballComplex_apex.trans orient_ballComplex_apex.symm)
  have hid : ∀ {P : StratifiedComplex L 1} (z : P.Space),
      markPoint id P.vertexFinset z.1 = z.1 := fun {P} z => by
    rw [markPoint_id]
    exact funext fun v => ite_eq_left_iff.2 fun hv => (z.2.2.1 v hv).symm
  refine ⟨E, fun z y hy => ?_⟩
  rw [hid] at hy ⊢
  have hz : z.1 ∈ ((ballComplex K a x ε).link a).points := by
    rw [link_ballComplex ha]
    exact z.2
  rw [hE ⟨z.1, hz⟩ y hy]
  exact hf _ z rfl

variable {n : ℕ} {E : DefectTQFT.DefectData.{u} (n + 1)} {S L : DefectObj E} {x : E.Label 0}
  {ε : ℤˣ} {B : DefectBordism (DefectObj.empty E) S} {T : DefectBordism (DefectObj.empty E) L}

/-- An isomorphism of spheres turns the ball around a point on the first sphere into the ball
around a point of the same label and sign on the second. -/
theorem toHom_comp_isoHom_of_isPointBall (hB : IsPointBall B x ε) (hT : IsPointBall T x ε)
    (e : Iso S.complex L.complex) : B.toHom ≫ isoHom e = T.toHom := by
  obtain ⟨a, ha⟩ := S.complex.finite_vertices.exists_notMem
  obtain ⟨b, hb⟩ := L.complex.finite_vertices.exists_notMem
  obtain ⟨r, hr, hrB, hBc⟩ := complex_eq_of_isPointBall hB ha
  obtain ⟨s, hs, hsT, hTc⟩ := complex_eq_of_isPointBall hT hb
  obtain ⟨F, hF⟩ := exists_iso_ballComplex e ha hb x ε
  obtain ⟨G, hG⟩ := exists_isAlong_map F hr hs
  have hm : ∀ {S : DefectObj E} {a : ℕ}, a ∉ S.complex.vertices →
      Marks S.complex (ballComplex S.complex a x ε) id := fun {S a} ha =>
    ⟨Set.injOn_id _, fun t ht => mem_faces_ballComplex.2 (.inr (by
      rwa [image_id, erase_eq_of_notMem fun h => ha (mem_vertices_of_mem ht h)]))⟩
  have hG' := hG (hm ha) (hm hb) hF
  have key : IsoAlong B.toPrebordism T.toPrebordism
      (Iso.refl (DefectObj.empty E).complex).toHomeomorph e.toHomeomorph := by
    have hout : ∀ {S : DefectObj E} {m m' : ℕ → ℕ}, (∀ v ∈ S.complex.vertices, m v = m' v) →
        ∀ w, markPoint m S.complex.vertexFinset w = markPoint m' S.complex.vertexFinset w :=
      fun {S m m'} h w => markPoint_congr (fun v hv => h v (mem_vertexFinset.1 hv)) w
    show ∃ G : Iso B.complex T.complex, IsAlong G B.inMap T.inMap _ ∧ IsAlong G B.outMap T.outMap _
    rw [hBc, hTc]
    exact ⟨G, fun z => (nomatch (show false = true from z.2.2.2.1)), fun z y hy => by
      rw [hout hsT]
      exact hG' z y (hy.trans (hout hrB _))⟩
  have := isoHom_comp_toHom key
  rwa [isoHom_refl, Category.id_comp, eq_comm] at this

end FurtherTheory
