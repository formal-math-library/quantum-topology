/-
The interior of an ideal triangulation in the proofs and the official one.
-/
import Canon.KnotResurgence.OneLoopTorsion.Proofs.Geometry.Interior
import Canon.Lemmas.SpineCalculus.BubbleMoveSpace
import Canon.Published2.FacePairing
import Canon.Published2.Triangulation.Interior

/-!
# The interior of an ideal triangulation

For an ideal triangulation of a space the proofs give a homeomorphism from the space glued from
ideal tetrahedra onto the complement of the cusp tori. Officially the tetrahedra of a triangulation
are truncated, and `Published2.Triangulation.interiorHomeomorph` goes from the space glued from
ideal tetrahedra to the complement of the truncation triangles. The two agree.

## Main definitions and results

* `Published2.Links.GluedTetrahedra.truncatedGluing`: the official gluing of truncated tetrahedra
  of a triangulation.
* `Published2.Links.GluedTetrahedra.gluedHomeomorph`: its space is the triangulated space.
* `Published2.Links.GluedTetrahedra.image_truncationTriangles`: the truncation triangles are the
  cusp tori.
* `Published2.Links.GluedTetrahedra.exists_gluedInteriorHomeomorph_eq`: the homeomorphisms agree.
-/

noncomputable section

open Set SpineCalculus TuraevViro.GluedTetrahedra
open TuraevViro (GlueStep)
open Published2.FacePairing (facePairing)
open Published2.Triangulation
open Canon.UpperHalfSpace3.FigureEight (reweigh reweigh_of_le_half reweigh_of_half_lt)

namespace Published2.Links.GluedTetrahedra

variable {M : Type*} [TopologicalSpace M] (T : TuraevViro.GluedTetrahedra M)

/-- The official gluing of truncated tetrahedra with the tetrahedra, the face pairing and the ideal
vertices of a triangulation. -/
@[reducible]
def truncatedGluing : TruncatedTetrahedralGluing where
  ι := T.Tet
  finite := inferInstance
  toTetrahedralGluing := facePairing T
  truncated := T.ideal
  truncated_glue _ _ hk := (BubbleMove.ideal_gluingPerm_iff T hk).symm

variable {T}

/-- Two points are glued officially when the triangulation glues one of them to the other. -/
theorem rel_iff {p q : (truncatedGluing T).Pieces} :
    (truncatedGluing T).rel p q ↔
      GlueStep T.side T.perm T.ideal p q ∨ GlueStep T.side T.perm T.ideal q p := by
  obtain ⟨t, x⟩ := p
  obtain ⟨t', y⟩ := q
  have hs (f : T.Face) : (T.perm f).symm (T.side (f, true)).2 = (T.side (f, false)).2 := by
    rw [Equiv.symm_apply_eq, T.perm_apex]
  constructor
  · rintro ⟨a, ha, rfl, hxy⟩
    obtain ⟨f, b, h⟩ := T.exists_side_eq (t, a)
    obtain rfl : (T.side (f, b)).1 = t := congrArg Prod.fst h
    obtain rfl : (T.side (f, b)).2 = a := congrArg Prod.snd h
    cases b
    · refine .inl ⟨f, rfl, ha, congrArg Prod.fst (T.neighbourSide_side_false f), ?_⟩
      simp only [facePairing, gluingPerm_side_false] at hxy
      exact funext fun k => by simpa using hxy ((T.perm f).symm k)
    · simp only [facePairing, gluingPerm_side_true] at hxy
      refine .inr ⟨f, congrArg Prod.fst (T.neighbourSide_side_true f), ?_, rfl,
        funext fun k => (hxy k).symm⟩
      exact hs f ▸ (hxy _).trans ha
  · rintro (⟨f, rfl, ha, rfl, hxy⟩ | ⟨f, rfl, ha, rfl, hxy⟩)
    · refine ⟨_, ha, congrArg Prod.fst (T.neighbourSide_side_false f), fun k => ?_⟩
      simp only [facePairing, gluingPerm_side_false]
      exact (congrFun hxy _).trans (congrArg x.1 ((T.perm f).symm_apply_apply k))
    · refine ⟨(T.side (f, true)).2, (congrFun hxy _).trans ((congrArg y.1 (hs f)).trans ha),
        congrArg Prod.fst (T.neighbourSide_side_true f), fun k => ?_⟩
      simp only [facePairing, gluingPerm_side_true]
      exact (congrFun hxy k).symm

variable (T) in
/-- The space glued from truncated tetrahedra is the triangulated space. -/
def gluedHomeomorph : GluedSpace (truncatedGluing T) ≃ₜ M :=
  { toFun := Quot.lift (Quot.mk (GlueStep T.side T.perm T.ideal)) fun _ _ h =>
      (rel_iff.1 h).elim Quot.sound fun h => (Quot.sound h).symm
    invFun := Quot.map id fun _ _ h => rel_iff.2 (.inl h)
    left_inv x := by induction x using Quot.ind with | mk p => rfl
    right_inv x := by induction x using Quot.ind with | mk p => rfl
    continuous_toFun := continuous_quot_lift _ continuous_quot_mk
    continuous_invFun := continuous_quot_lift _ continuous_quot_mk : Homeomorph _ _ }.trans T.homeo

/-- The homeomorphism is the map of the tetrahedra into the triangulated space. -/
theorem gluedHomeomorph_mk (p : (truncatedGluing T).Pieces) :
    gluedHomeomorph T (GluedSpace.mk _ p) = spacePoint T p :=
  rfl

/-- **The truncation triangles are the cusp tori**, for every triangulation. -/
theorem image_truncationTriangles :
    gluedHomeomorph T '' truncationTriangles (truncatedGluing T) = ⋃ h, T.cuspTorus h := by
  ext x
  simp only [mem_iUnion, mem_cuspTorus_iff]
  constructor
  · rintro ⟨_, ⟨p, ⟨a, ha, h⟩, rfl⟩, rfl⟩
    exact ⟨_, p.1, p.2, a, ha, rfl, h, rfl⟩
  · rintro ⟨_, t, p, a, ha, rfl, h, rfl⟩
    exact ⟨_, ⟨⟨t, p⟩, ⟨a, ha, h⟩, rfl⟩, rfl⟩

/-- The proofs shrink a tetrahedron with four ideal vertices by the official radial map. -/
theorem reweigh_eq_radial {I : Fin 4 → Prop} (hI : ∀ a, I a) {x : Fin 4 → ℝ}
    (hx : x ∈ stdSimplex ℝ (Fin 4)) (h1 : ∀ k, x k ≠ 1) :
    reweigh (cornerScale (-2 / 3)) x = radial shrinkFactor I x := by
  by_cases h : ∀ j, x j ≤ 1 / 2
  · rw [reweigh_of_le_half h, radial_of_le (fun _ => shrinkFactor_of_le) fun k _ => h k]
  push Not at h
  obtain ⟨k, hk⟩ := h
  funext j
  rw [reweigh_of_half_lt _ hx hk (h1 k), radial_of_ge (fun _ => shrinkFactor_of_le) hx (hI k) hk.le,
    shrinkFactor_of_ge hk.le]
  have h2 : 1 - x k ≠ 0 := sub_ne_zero.2 (h1 k).symm
  unfold cornerScale
  split_ifs with hj
  · subst hj
    field_simp
    ring
  · field_simp
    ring

variable (T) in
/-- The triangulated space without its cusp tori is the space glued from truncated tetrahedra
without the truncation triangles. -/
def complement : {x : GluedSpace (truncatedGluing T) // x ∉ truncationTriangles _} ≃ₜ
    ↥(⋃ h, T.cuspTorus h)ᶜ :=
  (gluedHomeomorph T).subtype fun x => by
    rw [← image_truncationTriangles, mem_compl_iff, (gluedHomeomorph T).injective.mem_set_image]

/-- **The homeomorphism onto the complement of the cusp tori is the official one.** For an oriented
ideal triangulation the space of the ideal tetrahedra in the proofs, whatever their shapes, is the
official complex without its ideal vertices, by the identity of the tetrahedra. The homeomorphism of
the proofs from this space onto the complement of the cusp tori is the official homeomorphism onto
the complement of the truncation triangles. -/
theorem exists_gluedInteriorHomeomorph_eq [TopologicalSpace T.Tet] [DiscreteTopology T.Tet]
    (h : T.IsOrientedIdeal) (z : T.Tet → ℂ) (g : T.Tet → Matrix.SpecialLinearGroup (Fin 2) ℂ)
    (c : T.Tet → Fin 4 → ℂ) :
    ∃ e : Quot (idealGluing T z g c).Glue ≃ₜ
        {x : (facePairing T).space // ¬IsIdealVertex (truncatedGluing T) x},
      (∀ u, (e (Quot.mk _ u) : (facePairing T).space) = Quot.mk _ ⟨u.1.1, u.1.2, u.2.1⟩) ∧
        gluedInteriorHomeomorph h z g c =
          e.trans ((interiorHomeomorph (truncatedGluing T)).trans (complement T)) := by
  let f := (interiorHomeomorph (truncatedGluing T)).trans (complement T)
  refine ⟨(gluedInteriorHomeomorph h z g c).trans f.symm, fun u => ?_, ?_⟩
  · have hu : radial stretchFactor (T.ideal u.1.1) (reweigh (cornerScale (-2 / 3)) u.1.2) =
        u.1.2 := by
      rw [reweigh_eq_radial (h.1 _) u.2.1 u.2.2]
      exact (stretch_shrink u.2.1 fun k _ => (u.2.1.2 ▸ Finset.single_le_sum
        (fun i _ => u.2.1.1 i) (Finset.mem_univ k) : u.1.2 k ≤ 1).lt_of_ne (u.2.2 k)).2
    refine (congrArg (stretch (truncatedGluing T)) ((gluedHomeomorph T).symm_apply_apply
      (GluedSpace.mk _ (shrunkPoint u)))).trans (congrArg (Quot.mk _) ?_)
    exact congrArg (Sigma.mk u.1.1) (Subtype.ext hu)
  · ext x
    exact congrArg Subtype.val (f.apply_symm_apply _).symm

end Published2.Links.GluedTetrahedra
