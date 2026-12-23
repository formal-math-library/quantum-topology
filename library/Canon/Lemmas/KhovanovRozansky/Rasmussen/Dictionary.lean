import Canon.Lemmas.KhovanovRozansky.Rasmussen.SoergelSide
import Canon.Lemmas.KhovanovRozansky.Rasmussen.RouquierModelCube
import Canon.Lemmas.KhovanovRozansky.Rasmussen.QuotientModel

/-!
# Rasmussen's complex of a braid word and the model of its Rouquier complex

Rasmussen's complex `C(n, D)` of the closed braid of a word `w`, the homology of `d₊` on the
cube of resolutions with the differential induced by `d₋ + d_v` and the filtration by the
exterior degree, is isomorphic as a bigraded filtered complex to the filtered complex of the
model of the Rouquier complex of `w`: the homology of the Koszul differential of Hochschild
homology with the differential induced by the exterior multiplication by the operators `π_i`
and the differential of the model.

The isomorphism is the composite of three steps. The projection of the cube of resolutions onto
the cube of quotients is an isomorphism on the homology of `d₊` (`QuotientHomology.lean`). The
quotients of the resolutions, with the maps of the crossings, are the model of the Rouquier
complex (`RouquierModelCube.lean`). Read set by set, this identifies the cube of quotients
with the Koszul chains of the model, with their differentials and degrees
(`QuotientModel.lean`).

## Main statements

* `KhovanovRozansky.Rasmussen.nonempty_iso_bfc_modelBFC`: the isomorphism of bigraded filtered
  complexes.
-/

namespace KhovanovRozansky.Rasmussen

/-- **Rasmussen's complex of a braid word is the filtered complex of the model of its Rouquier
complex**, as a bigraded filtered complex in the degrees of Rasmussen's statement. -/
theorem nonempty_iso_bfc_modelBFC (n : ℕ) {m : ℕ} (w : List (Fin (m - 1) × Bool)) :
    Nonempty (BFC.Iso (bfc n w) (modelBFC n w)) := by
  obtain ⟨θ, hl, hr, hd, hdeg⟩ := exists_linearEquiv_rouquierModel n w
  obtain ⟨e, he, hF⟩ := exists_homologyPlus_equiv_of_model hl hr hd hdeg
    (Soergel.isBalanced_rouquierModel ℚ m w n)
  exact ⟨⟨e, LinearMap.ext he, hF⟩⟩

end KhovanovRozansky.Rasmussen
