/-
All closed 1-morphisms on tori from the framed tori.
-/
import Canon.Lemmas.FurtherTheorems.TorusFrames.FramedTorus
import Canon.Lemmas.FurtherTheorems.TorusFrames.Induction
import Canon.Lemmas.FurtherTheorems.TorusFrames.Reindex

/-!
# All structures on tori from the framed tori

If the value of a theory at one framed torus is invertible for each component of the base, then so
are the values at all closed 1-morphisms on the torus, for every structure.

## Main results

* `FurtherTheorems.TorusFrames.closedInvertible_of_hasInvertibleFramedTorusValues`: this implication.
-/

noncomputable section

open Bundle Function CategoryTheory HigherCat HigherCat.TwoFold HigherBord HigherBord.Torus
open FurtherTheorems.ToriDetect

namespace FurtherTheorems.TorusFrames

variable {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
  {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (1 + 1)} {k : ℕ}
  {Z : (symmMonoidalFun (PBordStrGamma F E (1 + (k + 1)) (1 + 1)) C).Obj}

/-- **All structures on the torus from the framed tori.** -/
theorem closedInvertible_of_hasInvertibleFramedTorusValues (hC : IsSymmetricMonoidalComplete C)
    (hk : 1 ≤ k) (hZ : HasInvertibleFramedTorusValues Z) {κ : Type} [Fintype κ] (a : κ → ℕ)
    (ha : ∀ i, a i = 1) (hn : 1 + (k + 1) = ∑ i, a i + 1) : ClosedInvertible Z a := by
  obtain rfl : a = fun _ => 1 := funext ha
  have hκ : 1 + (k + 1) = Fintype.card κ + 1 := by simpa using hn
  have hk' : 1 + (k + 1) = Fintype.card (Fin (k + 1)) + 1 := by simp [add_comm]
  intro N hN s hs I hI
  obtain ⟨ℓ, hℓ⟩ := Framing.exists_isInvertible_iff (hn := hκ) (Z := Z) hC N hN
  obtain ⟨ℓ', hℓ'⟩ := ℓ.exists_isInvertible_iff_of_equiv (Z := Z) (hι := hk') (hκ := hκ) hC
    (Fintype.equivOfCardEq (by omega))
  have h0 : (0 : Fin (k + 1)) ≠ Fin.last k := by simp [Fin.ext_iff]; omega
  have key := hℓ.1 (hℓ'.1 (Framing.isInvertible_of_turnedOn hC h0 (fun x => ?_) ℓ'))
  · have hf := fits_affine N hN hs (e := 0) one_ne_zero hI
    exact N.cell_congr hf (hI.fits N hN hs) (funext fun v => by simp [affineFun, lineFun]) rfl ▸
      key s hs 1 0 I hf one_ne_zero hI
  · obtain ⟨y, b, hy, h⟩ := hZ (ZerothHomotopy.mk x)
    obtain ⟨ℓ, rfl, hℓ⟩ := exists_isInvertible_turnedOn hC hk hk' h
    exact ⟨ℓ, (Quotient.exact hy).symm, hℓ⟩

end FurtherTheorems.TorusFrames
