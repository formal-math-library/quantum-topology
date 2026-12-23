import Canon.Lemmas.KhovanovRozansky.Moves.CubeModelFree
import Canon.Lemmas.Soergel.BraidTowers

/-!
# Crossings and arcs on top of a free model of a cube of quotients

The cube of quotients of a braid diagram models the Rouquier complex of its word
(`KhovanovRozansky.CubeModel`), a crossing on top of the diagram being one of the functors `Fp`,
`Fm`.  This file puts a crossing of either sign, or an arc, on top of a free model.

## Main results

* `KhovanovRozansky.CubeModel.exists_isFree_crossing`: a free model stays one when a crossing of
  either sign is put on top of two strands.
* `KhovanovRozansky.CubeModel.exists_isFree_arc`: a free model stays one when an arc is put on
  top of a strand.
-/

open MvPolynomial MatrixFactorization Soergel Soergel.BimoduleComplex

namespace KhovanovRozansky

variable {m : ℕ} {ι T : Type}

namespace CubeModel

variable [Fintype T] [DecidableEq T] {Y : BimoduleComplex ℚ m} {C : QuotientCube ι T}
  {top bot : Fin m → ι} {a₀ b₀ : ℤ} {live : Set ι}

/-- A free model stays one when a crossing of either sign is put on top of the strands `i`,
`j`: a positive crossing of Khovanov and Rozansky is the functor `Fm`, a negative one the
functor `Fp`. -/
theorem exists_isFree_crossing (h : ∃ M : CubeModel Y C top bot a₀ b₀, M.IsFree live) (n : ℕ)
    (s : Bool) (i j : Fin m) (hij : i ≠ j) {i₁ i₂ i₃ i₄ : ι} (h₃ : top j = i₃)
    (h₄ : top i = i₄) {top' : Fin m → ι}
    (htop : top' = Function.update (Function.update top i i₁) j i₂)
    (h₁ : i₁ ∉ live) (h₂ : i₂ ∉ live) (h₁₂ : i₁ ≠ i₂) :
    ∃ M : CubeModel (crossingModel s i j Y) (C.tensor (QuotientCube.crossing n s i₁ i₂ i₃ i₄))
        top' bot (a₀ + if s then -(n : ℤ) else n) (b₀ + if s then 1 else -1),
      M.IsFree (live ∪ {i₁, i₂}) := by
  obtain ⟨M, hM⟩ := h
  subst h₃ h₄ htop
  cases s
  · exact ⟨M.fp n i j hij i₁ i₂, hM.fp n i j hij i₁ i₂ h₁ h₂ h₁₂⟩
  · exact ⟨M.fm n i j hij i₁ i₂, hM.fm n i j hij i₁ i₂ h₁ h₂ h₁₂⟩

/-- A free model stays one when an arc is put on top of a strand. -/
theorem exists_isFree_arc (h : ∃ M : CubeModel Y C top bot a₀ b₀, M.IsFree live) (p : Fin m)
    {i₁ j : ι} (hj : top p = j) {top' : Fin m → ι} (htop : top' = Function.update top p i₁)
    (h₁ : i₁ ∉ live) :
    ∃ M : CubeModel Y (C.tensor (QuotientCube.arc j i₁)) top' bot a₀ b₀,
      M.IsFree (live ∪ {i₁}) := by
  obtain ⟨M, hM⟩ := h
  subst hj htop
  exact ⟨M.arc p i₁, hM.arc p i₁ h₁⟩

end CubeModel

end KhovanovRozansky
