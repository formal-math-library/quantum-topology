/-
The cut of a one-holed torus may be exchanged for any other essential curve.
-/
import Canon.Lemmas.BordismPresentation.Markings.Proofs.Lego.PuncturedTorus
import Canon.Lemmas.Braid.SphereMotion.Follow
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.Image
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.Proofs.Pants
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.Proofs.OneHoledChart
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.TwistFixing

/-!
# One-holed tori

A maximal marking with one cut `c` in a one-holed torus has the same pair of pants on both sides of
`c`.  The curve `b`, which runs from one side to the other, crosses `c` once.  The twist about `c`
does not change the cuts, and the product of the twists about `c`, `b`, `c` is an S-move.  So both
twists lead to joined markings, and their products carry `c` to every essential curve.

## Main result

* `FurtherTheorems.MaximalMarkings.exists_oneHoled`
-/

open scoped Manifold ContDiff
open Metric Set Topology Surface.Planar FurtherTheory BordismPresentation
open BordismPresentation.Markings hiding IsJoined joinGroup
open Surface hiding Marking MarkingClass

noncomputable section

namespace FurtherTheorems.MaximalMarkings

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]
  {X : ESurface I S} {c d U : Set S} {M : Marking X}

omit [T2Space S] in
/-- The image under a product. -/
theorem image_mul (h k : homeoGroup X.orientation (∅ : Set S)) (M : Marking X) :
    image (h * k) M = image h (image k M) :=
  (eq_image (h * k) ((isImage_image k M).trans (isImage_image h _))).symm

/-- The image under a homeomorphism depends on the mapping class only, up to being joined. -/
theorem isJoined_image_of_mk_eq (hM : IsMaximal M) {h k : homeoGroup X.orientation (∅ : Set S)}
    (e : HomeoMod.mk h = HomeoMod.mk k) : IsJoined (image h M) (image k M) := by
  have hi : IsIsotopy (k * h⁻¹) := by
    have := ((HomeoMod.mk_eq_mk_iff.1 e.symm).mono_group homeoGroup_le_fixing).mul
      (.refl (homeoGroup_le_fixing (h⁻¹).2))
    simpa [IsIsotopy] using this
  have := (hM.image h).isJoined_image hi
  rwa [← image_mul, inv_mul_cancel_right] at this

/-- The homeomorphisms which carry a maximal marking to one joined to it. -/
def joinGroup (hM : IsMaximal M) : Subgroup (homeoGroup X.orientation (∅ : Set S)) where
  carrier := {h | IsJoined M (image h M)}
  one_mem' := by
    rw [mem_ofPred_eq, ← eq_image 1 (Marking.isImage_one M)]
    exact isMoveRelation_isJoined.isotopy hM (Setoid.refl M)
  mul_mem' {h k} hh hk := by
    rw [mem_ofPred_eq, image_mul]
    exact isMoveRelation_isJoined.trans hh (hk.image h)
  inv_mem' {h} hh := by
    have := isMoveRelation_isJoined.symm (hh.image h⁻¹)
    rwa [← image_mul, inv_mul_cancel, ← eq_image 1 (Marking.isImage_one M)] at this

/-- The twist about the cut keeps the cuts and points, and the product in an S-move leads to a
joined marking. -/
theorem twists_mem_joinGroup (hsame : ∀ A B : Marking X, IsMaximal A → IsMaximal B →
      A.curves = B.curves → A.points = B.points → IsJoined A B)
    (hM : IsMaximal M) (hc : c ∈ M.curves) {G D : Set (Set ℂ)} {φ : ℂ → S}
    (hφ : M.IsPantsChart G D φ) (hh : ∀ a ∈ pantsHoles, φ '' holeCircle a = c)
    {tc tb : homeoGroup X.orientation (∅ : Set S)}
    (htc : IsLeftDehnTwist X.orientation c (HomeoMod.mk tc))
    (htb : IsLeftDehnTwist X.orientation (φ '' longitude) (HomeoMod.mk tb)) :
    tc ∈ joinGroup hM ∧ tb ∈ joinGroup hM := by
  have h1 : tc ∈ joinGroup hM := by
    obtain ⟨F, hF, hFC⟩ := exists_rep_fixing X (isCutSystem M) (Or.inl hc) htc
    refine isMoveRelation_isJoined.trans (hsame _ _ hM (hM.image F) ?_ ?_)
      (isJoined_image_of_mk_eq hM hF)
    · rw [curves_image]
      refine ((image_congr fun k hk => ?_).trans (image_id _)).symm
      exact (image_congr fun x hx => hFC x ⟨k, hk, hx⟩).trans (image_id _)
    · rw [points_image]
      exact ((image_congr fun x hx => hFC x (M.points_subset hx)).trans (image_id _)).symm
  have h2 : (tc * tb * tc)⁻¹ ∈ joinGroup hM := isMoveRelation_isJoined.sMove hM (hM.image _)
    ⟨c, hc, G, D, φ, hφ, hh (-1) (by simp [pantsHoles]), hh 1 (by simp [pantsHoles]), tc, tb, htc,
      htb, by simpa using (isImage_image (tc * tb * tc)⁻¹ M).symm⟩
  refine ⟨h1, ?_⟩
  simpa [mul_assoc] using mul_mem (mul_mem (inv_mem h1) (inv_mem h2)) (inv_mem h1)

/-- **One-holed tori.**  A cut with the same pair of pants on both sides may be exchanged for every
essential curve of the one-holed torus. -/
theorem exists_oneHoled (hsame : ∀ A B : Marking X, IsMaximal A → IsMaximal B →
      A.curves = B.curves → A.points = B.points → IsJoined A B)
    (hM : IsMaximal M) (hc : c ∈ M.curves) (hU : IsOpen U)
    (hUM : IsCutComponent I (M.curves \ {c}) U) (hT : IsOfType U 1 0 1) (hcU : c ⊆ U) (hdU : d ⊆ U)
    (hess : IsEssentialCurve (Subtype.val ⁻¹' d : Set U)) :
    ∃ N : Marking X, IsMaximal N ∧ N.curves = insert d (M.curves \ {c}) ∧ IsJoined M N := by
  obtain ⟨φ, hφ, hφU, hh⟩ := exists_oneHoledChart hU hUM hT hc hcU
  obtain ⟨N, hN, hNc, hNp, G, D, hGD⟩ := exists_isPantsChart hM hφ
  have hUb : Disjoint U (I.boundary S) :=
    disjoint_left.2 fun x hx => (mem_region.1 (subset_region hUM hx)).1
  have hV : ((M.points ∪ X.markedPoints) ∩ c).Subsingleton := by
    have h : ∀ x ∈ (M.points ∪ X.markedPoints) ∩ c, x ∈ M.points := fun x hx =>
      hx.1.resolve_right fun hm =>
        disjoint_left.1 (M.disjoint_boundary c hc) hx.2 (X.markedPoints_subset hm)
    exact fun x hx y hy => (M.existsUnique_point c hc).unique ⟨h x hx, hx.2⟩ ⟨h y hy, hy.2⟩
  obtain ⟨tc, tb, htc, htb, hfc, hfb, horbit⟩ := exists_twists_orbit_oneHoled (X := X) hU hUb hT
    (M.isSimpleClosedCurve c hc) (isSimpleClosedCurve_longitude hc hφ hh hV) hcU
    ((image_longitude_subset hφ hh hV).trans (union_subset (hφU.trans_subset sdiff_subset) hcU))
    (crossOnce_longitude hc hφ hh hV)
  obtain ⟨htcN, htbN⟩ := twists_mem_joinGroup hsame hN (hNc ▸ hc) hGD hh htc htb
  obtain ⟨k, w, hw, hk, hfk, himg⟩ := horbit d hdU hess
  have hg : k * w ∈ joinGroup hN := mul_mem (hN.isJoined_image hk)
    ((Subgroup.closure_le _).2 (by rintro _ (rfl | rfl) <;> assumption) hw)
  refine ⟨image (k * w) N, hN.image _, ?_,
    isMoveRelation_isJoined.trans (hsame _ _ hM hN hNc.symm hNp.symm) hg⟩
  have hfix : k * w ∈ (Homeomorph.fixing Uᶜ).comap
      (homeoGroup X.orientation (∅ : Set S)).subtype := mul_mem hfk
    ((Subgroup.closure_le _).2 (by rintro _ (rfl | rfl); exacts [hfc, hfb]) hw)
  have hM' : M.curves = insert c (M.curves \ {c}) := by
    rw [insert_sdiff_singleton, insert_eq_of_mem hc]
  rw [curves_image, hNc, hM', image_insert_eq, himg, ← hM']
  congr 1
  refine (image_congr fun k hk => ?_).trans (image_id _)
  exact (image_congr fun x hx => hfix x fun hxU =>
    (mem_region.1 (subset_region hUM hxU)).2 k hk hx).trans (image_id _)

end FurtherTheorems.MaximalMarkings
