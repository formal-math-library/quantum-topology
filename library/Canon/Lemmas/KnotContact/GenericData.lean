/-
Generic data for the link of a conormal torus and a fibre sphere exist.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.Density
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.SimpleLines

/-!
# Generic data for enhanced knot contact homology

Every knot has generic data after an isotopy.  The point may be taken from any open set, and the
almost complex structure as near to a given one as one likes.

## Main result

* `KnotContact.exists_isRegularLinkStructure_tendsto`
-/

open Set

namespace KnotContact

/-- **Generic data exist.**  Let `K` be a knot, `U` an open set that is not empty, and `J` a
cylindrical structure that is the standard one far away.  After an isotopy of `K` there is a point
`p` of `U` off the knot, and there are structures that converge to `J` with all derivatives, such
that each of them is generic for the link of `K` and `p`. -/
theorem exists_isRegularLinkStructure_tendsto (K : SpaceKnot) {U : Set Space} (hU : IsOpen U)
    (hU' : U.Nonempty) {J : Phase → Phase →L[ℝ] Phase} (hJ : IsAdmissible J) :
    ∃ K' : SpaceKnot, K'.IsotopicB K ∧ ∃ p ∈ U, ∃ (R : ℝ) (J' : ℕ → Phase → Phase →L[ℝ] Phase),
      StructureTendsto R J' J ∧ ∀ n, IsRegularLinkStructure K' p (J' n) := by
  obtain ⟨K', hK, h, hl⟩ := exists_isotopicB_hasMorseChords K
  obtain ⟨p, hp, h', hl'⟩ := exists_point_hasMorseLinkChords h hl hU hU'
  obtain ⟨R, hR⟩ := (((K'.periodic 0).compact_of_continuous (by positivity)
    (K'.contDiff 0).continuous).isBounded).exists_norm_le
  obtain ⟨J', hJ', hreg⟩ := hJ.exists_isRegularStructure (ι := Unit) (K := fun _ => K')
    (p := fun _ => p) (fun _ => h') (fun _ => hl') (R := max R ‖p‖ + 1) fun _ =>
      ⟨fun s => (hR _ (mem_range_self s)).trans_lt (by linarith [le_max_left R ‖p‖]),
        by linarith [le_max_right R ‖p‖]⟩
  exact ⟨K', hK, p, hp, _, J', hJ', fun n => (hreg n ()).2.1⟩

end KnotContact
