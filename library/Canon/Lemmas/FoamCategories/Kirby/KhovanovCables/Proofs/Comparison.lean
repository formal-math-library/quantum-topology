/-
The satellite functor of a framed link is the cabling functor of its Khovanov homology.
-/
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.Proofs.CableGenerators

/-!
# Satellite functors and Khovanov homology

The homology of the satellite functor of a framed link is the functor of Hogancamp, Rose and
Wedrich: functorial Khovanov homology of the cables of the link in the 3-sphere, with the maps of
annuli and of dots.

## Main results

* `FoamCat.IsSatelliteFunctor.nonempty_iso_khovanovCabling`: both functors are isomorphic.
-/

open CategoryTheory
open scoped Manifold

noncomputable section

namespace FoamCat

variable {k : Type} [Field k] [CharZero k] {r : ℕ}

/-- **The satellite functor is Khovanov homology composed with cabling**: the functor `F` of
functorial `gl₂` homology takes tuples of powers of the essential circle to the homologies of the
cables of the framed link `L`, cups and caps to the maps of annuli in `S³ × [0, 1]` and dots to
halves of handles.  For a diagram `T` of `L`, in blackboard framing, it is isomorphic to the
homology of every satellite functor `Φ` of `T`.

The `gl₂` homology of a link is the Khovanov homology of its mirror image; so the cables run in a
tube `τ` of the mirror image of `L`, with the mirrored framing.  Its degrees are Khovanov's less
`(0, w)` for a cable of writhe `w`, a shift that depends on the parities of the tuple alone. -/
theorem IsSatelliteFunctor.nonempty_iso_khovanovCabling {T : FramedTangle r [] []}
    {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) r} (hT : T.IsDiagramOf L)
    {τ : Knot.Tube L.mirror} (hτ : ∀ i, (τ.corePair i).linkingNumber 0 1 = -T.framing i)
    {A : Lasagna.Theory.{0} k 2} {F : KirbyColour.MultilinearFunctor k r}
    (hF : KirbyColour.IsKhovanovCablingFunctor A τ F)
    {Φ : (Fin r → ShiftedDottedTL k) ⥤ TangleHomotopyCategory k 0}
    (hΦ : IsSatelliteFunctor T Φ (some fun w => (0, w))) :
    Nonempty (F.toFunctor ≅ Φ ⋙ tautologicalHomology k) := by
  obtain ⟨S, hF⟩ := hT.exists_cableSetting hτ hF
  obtain ⟨e, -, -, he⟩ := hF.isFoamKhRAlgebra
  obtain ⟨η, hbirth, hdeath, hdot⟩ := hF.actsByCobordisms
  let C (m) : FramedComparison k S m := (S.nonempty_comparison k _).some
  exact hΦ.nonempty_iso_of_embeddings (M := S.marking) (hM := S.towerAfter_stages)
    (a := S.valueClass e η) (b := fun t m => (C m).stagesClass t)
    (fun t m p => (KhRTwo.linkClass_injective e _ _).comp (η t m p).injective)
    (fun t m p => towerClass_injective _ (Canon.LinkHomology.isPlanar_diagram _) p)
    (fun t m p => (C m).range_valueClass e η t p)
    (fun t m i j hj => (C m).exists_cup he (C (KirbyColour.addPair m i)) hj (hbirth t m i j hj))
    (fun t m i j hj => (C m).exists_cap he (C (KirbyColour.addPair m i)) hj (hdeath t m i j hj))
    fun m i h => (C m).exists_dot he hF.isKhRTwo h fun t => hdot t m ⟨i, 0, h⟩

end FoamCat

end
