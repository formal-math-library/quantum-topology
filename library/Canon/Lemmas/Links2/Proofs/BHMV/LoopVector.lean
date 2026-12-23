import Canon.Bridge.Proofs.Export.TQFT.StandardHandlebodySpace
import Canon.Bridge.Proofs.GilmerMasbaum.LongitudeProduct
import Canon.Export.TQFT.HoleLongitude
import Canon.Lemmas.Export.TQFT.LongitudeOperator
import Canon.Lemmas.Links2.Proofs.BHMV.SpanSpace
import Canon.Lemmas.Links2.Proofs.BHMV.StateSpace

/-!
# The loop round one hole as a vector of the state space

`Canon.BHMVPlanar.loopVector` is a vector of the state space of the surface that bounds one
standard handlebody, written with Temperley–Lieb diagrams.  Under the isomorphism of the two state
spaces it is the official vector of every longitude of the hole: a vertical band on a round circle
about the hole, at any height and of any width.

## Main results

* `Published2.Links.BHMV.stateSpaceEquiv_loopVector`
-/

open Canon Canon.BHMVPlanar Function
open Canon.PlanarMatching (petalSize)
open Canon.StrandShift (rowOffset)
open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.BHMV

variable {g : ℕ}

/-- The vector of a matching in a row of petals does not depend on the value of a circle. -/
theorem petalVector_castHom_diagram {R : Type*} [CommRing R] (A : Rˣ) (δ ε : R) {a : Fin g → ℕ}
    {n : ℕ} (h : n = petalSize a) (D : PlanarMatching 0 n) :
    petalVector A δ a (TL.castHom rfl h (TL.diagram δ D)) =
      petalVector A ε a (TL.castHom rfl h (TL.diagram ε D)) := by
  subst h
  rw [TL.castHom_rfl, TL.castHom_rfl, petalVector_diagram (exists_link_petalNet a D).choose_spec,
    petalVector_diagram (exists_link_petalNet a D).choose_spec]

variable (A : ℂˣ) {δ : ℂ} (hδ : δ ≠ 0)

/-- An operator that adds the longitudes of a hole sends the vector of the empty link to that of
the loop round the hole. -/
theorem apply_emptyLink_of_adds {j : Fin g} {T : Module.End ℂ (bhmvStateSpace ℂ A [g])}
    (hT : (longitudeKind (genera := [g]) 0
      (⟨j, by simp⟩ : Fin [g][((0 : Fin [g].length) : ℕ)])).Adds T) :
    T (bhmvStateSpace.vector ℂ A (Canon.FramedLink.emptyLink _ _)) = loopVector A hδ j := by
  have hm : petalSize (0 : Fin g → ℕ) = 0 := by
    simp [StrandShift.petalSize_eq_rowOffset, rowOffset]
  have hs : update (0 : Fin g → ℕ) j ((0 : Fin g → ℕ) j + 1) = Pi.single j 1 := by simp [Pi.single]
  have hn : petalSize (update (0 : Fin g → ℕ) j ((0 : Fin g → ℕ) j + 1)) = 2 := by
    have h₁ := StrandShift.rowOffset_update_of_lt (0 : Fin g → ℕ) j ((0 : Fin g → ℕ) j + 1)
      (n := g) j.isLt
    rw [StrandShift.petalSize_eq_rowOffset] at hm ⊢
    simpa [hm] using h₁
  have hv : bhmvStateSpace.vector ℂ A (Canon.FramedLink.emptyLink _ _) =
      bhmvStateSpace.vector ℂ A (exists_link_petalNet (0 : Fin g → ℕ)
        ((PlanarMatching.id 0).cast rfl hm.symm)).choose := by
    refine congrArg Submodule.Quotient.mk (SkeinModule.mk_eq_mk_of_isIsotopic
      (isIsotopic_of_inSpace_support_eq (.trans ?_
        (exists_link_petalNet (0 : Fin g → ℕ) _).choose_spec.symm)))
    have : IsEmpty (Fin (petalSize (0 : Fin g → ℕ))) :=
      ⟨fun i => Nat.not_lt_zero _ (i.2.trans_eq hm)⟩
    simp [petalNet, Skein.Encircling.capSet, Skein.Encircling.planarLift, inSpace,
      Canon.FramedLink.support, Canon.FramedLink.emptyLink, Canon.FramedLink.map]
  rw [hv, apply_petalVector_diagram_of_adds (A := A) rfl hT hm hn (p := 0)
    (by simp [rowOffset]) (PlanarMatching.id 0), petalVector_castHom_diagram A _ δ]
  have hc := TL.stableClose_sh_cup_mul hδ (n := 0) (k := 0) one_pos 1
  rw [StrandShift.sh_zero, mul_one, ← TL.stableOf_id 0, TL.stableClose_stableOf,
    CategoryTheory.Category.id_comp] at hc
  have hL : ∀ {N M : ℕ} (e : N = M) (z : TL.StableTangle δ),
      TL.stableClose hδ M z = TL.castHom rfl e (TL.stableClose hδ N z) := by
    rintro N M rfl z
    rw [TL.castHom_rfl]
  rw [loopVector, ← hs, rowVector, LinearMap.comp_apply, LinearMap.comp_apply, hL hn.symm, hc]
  exact congrArg (fun D => Submodule.Quotient.mk (petalVector A δ _
    (TL.castHom rfl hn.symm (TL.diagram δ D)))) (PlanarMatching.id_comp _)

/-- **The loop round a hole is the vector of the longitudes of the hole**, of every height and
width. -/
theorem stateSpaceEquiv_loopVector (j : Fin g)
    {C : Skein.FramedLink (𝓡 3) (Export.standardHandlebodies [g])} {h w : ℝ}
    (hC : Export.IsHoleLongitude (genera := [g]) C 0 j h w) :
    stateSpaceEquiv [g] ℂ A (loopVector A hδ j) = Export.StandardStateSpace.ofLink ℂ A C := by
  obtain ⟨T, hT⟩ := Export.exists_longitude_operator [g] ℂ A 0 j
  have hadds := Export.adds_longitude
    (Export.exists_linearEquiv_standardStateSpace [g] ℂ A).choose_spec ⟨0, j⟩ (T := T)
    fun L C W h w hw hl hu hC habove hW => hT L W ⟨C, h, w, ⟨hw, hl, hu, hC⟩, habove, hW⟩
  rw [← apply_emptyLink_of_adds A hδ hadds, LinearEquiv.conj_apply_apply, LinearEquiv.symm_symm,
    show Exists.choose _ = stateSpaceEquiv [g] ℂ A from rfl, LinearEquiv.apply_symm_apply,
    stateSpaceEquiv_vector ℂ A thickens_empty (W := ∅) (by simp)]
  exact hT _ _ ⟨C, h, w, hC, fun x hx => by simp [← SetLike.mem_coe] at hx, by simp⟩

end Published2.Links.BHMV

end
