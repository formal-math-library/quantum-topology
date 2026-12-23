/-
Lemmas only: the parities of the generators of the auxiliary quadruple.
-/
import Canon.Lemmas.FloerTheory.SignedRectangles.Loops.AuxSymmetric
import Canon.Lemmas.FloerTheory.SignedRectangles.Parity.TopSigns

/-!
# The parities of the auxiliary quadruple

A generator of two of the four families is even when its sign is that of the tuples of upper
crossings.  As a disc of index one exchanges the signs and the signs at the vertices of a triangle
of index zero multiply to one, this is what is used of parities, for any complex structures
(Ozsváth and Szabó, *Holomorphic disks and topological invariants for closed three-manifolds*,
Section 9.1, with signs).

## Main definitions

* `FloerTheory.SignedRectangles.auxParity`: the even generators.

## Main results

* `FloerTheory.SignedRectangles.hasParities_auxParity`: what is used of the parities.
-/

open Set Function Manifold Manifold3 HeegaardFloer HeegaardFloer.CurveFamily
  HeegaardFloer.MaslovParity FloerAnalysis FloerAnalysis.Surgery
open FloerAnalysis.Degeneration (Gen Disc)
open FloerAnalysis.Weighted (Triangle)
open scoped Manifold ContDiff

noncomputable section

namespace FloerTheory.SignedRectangles

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {t : ℕ} (F : TriangleFrame S t) {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1)

/-- The generators with the sign of the upper crossings of their pair. -/
def auxParity (a b : Fin 4) : Set (Gen (F.auxFamilies hε hε' a) (F.auxFamilies hε hε' b)) :=
  {x | torusSign (F.auxFamilies hε hε' a) (F.auxFamilies hε hε' b) x.1 = auxPairSign a b}

/-- **The parities of the auxiliary quadruple**, at the three tops and for any structures. -/
theorem hasParities_auxParity (hε20 : ε < 1 / 20) (hr : ε ≤ F.radius)
    {θη : Gen (F.auxFamilies hε hε' 0) (F.auxFamilies hε hε' 1)}
    {θ : Gen (F.auxFamilies hε hε' 1) (F.auxFamilies hε hε' 2)}
    {θ' : Gen (F.auxFamilies hε hε' 2) (F.auxFamilies hε hε' 3)}
    (hθη : θη.1 = F.auxTopFirst ε) (hθ : θ.1 = F.topFirst ε) (hθ' : θ'.1 = F.topSecond ε)
    (J : Fin 4 → Fin 4 → ℝ → ∀ x : SymmetricProductSpace S (t + 1),
      TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x)
    (K₁ K₂ K₃ K₄ : ℂ → ∀ x : SymmetricProductSpace S (t + 1),
      TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x) :
    HasParities F hε hε' θη θ θ' J K₁ K₂ K₃ K₄ (auxParity F hε hε') := by
  have hε2 : ε < 1 / 2 := by linarith
  have hε4 : ε < 1 / 4 := by linarith
  have hc := F.isCurveFamily_auxFamilies hε hε' hε2 hr
  have hX : ∀ {a b : Fin 4}, a < b →
      Crosses (F.auxFamilies hε hε' a) (F.auxFamilies hε hε' b) := fun hab =>
    F.crosses_auxFamilies hε hε2 hr hab.ne
  have top : ∀ {a b : Fin 4}, a < b → ∀ x, x = F.auxTuple ε a b (fun _ => true)
      (F.squeezedTorus ε (auxMeetCoord a b)) →
      torusSign (F.auxFamilies hε hε' a) (F.auxFamilies hε hε' b) x = auxPairSign a b :=
    fun hab x hx => hx ▸ torusSign_auxTuple F hε hε' hε20 hr hab
      ((F.mem_auxMeets_iff hε hε' hε4 hr hab).2 (Or.inl rfl))
  have s01 := top (a := 0) (b := 1) (by decide) θη.1 hθη
  have s12 := top (a := 1) (b := 2) (by decide) θ.1 (hθ.trans (F.topFirst_eq_auxTuple ε))
  have s23 := top (a := 2) (b := 3) (by decide) θ'.1 (hθ'.trans (F.topSecond_eq_auxTuple ε))
  have tri : ∀ {a b c : Fin 4}, a < b → b < c → ∀ {K : ℂ → ∀ x : SymmetricProductSpace S (t + 1),
      TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x} {x y v},
      Nonempty (Triangle (F.auxFamilies hε hε' a) (F.auxFamilies hε hε' b)
        (F.auxFamilies hε hε' c) K x y v) →
      torusSign (F.auxFamilies hε hε' a) (F.auxFamilies hε hε' b) x.1 *
          torusSign (F.auxFamilies hε hε' b) (F.auxFamilies hε hε' c) y.1 *
          torusSign (F.auxFamilies hε hε' a) (F.auxFamilies hε hε' c) v.1 =
        auxPairSign a b * auxPairSign b c * auxPairSign a c := by
    intro a b c hab hbc K x y v ⟨d⟩
    rw [auxPairSign_mul hab hbc, ← negOnePow_eq_torusSign_triangle (hc a) (hc b) (hc c) (hX hab)
      (hX hbc) (hX (hab.trans hbc)) d.1.2, Int.negOnePow_zero]
  refine ⟨fun a b hab x y ⟨d⟩ => ?_, fun p h => ?_, fun p v h => ?_, fun q h => ?_,
    fun q v h => ?_, fun a b hab p hp x hx => ?_⟩
  · have hlt : a < b := by
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    have e := negOnePow_eq_torusSign (hc a) (hc b) (hX hlt) d.1.2 x.2 y.2
    simp only [auxParity, mem_ofPred_eq]
    revert e
    generalize torusSign _ _ x.1 = u, torusSign _ _ y.1 = w, auxPairSign a b = s
    revert u w s
    decide
  · have e := tri (by decide) (by decide) h
    rw [s01, s12] at e
    exact mul_left_cancel e
  · have e := tri (by decide) (by decide) h
    rw [s23] at e
    simp only [auxParity, mem_ofPred_eq]
    constructor <;> intro hm <;> rw [hm] at e
    exacts [mul_left_cancel e, mul_right_cancel (mul_right_cancel e)]
  · have e := tri (by decide) (by decide) h
    rw [s12, s23] at e
    exact mul_left_cancel e
  · have e := tri (by decide) (by decide) h
    rw [s01] at e
    simp only [auxParity, mem_ofPred_eq]
    constructor <;> intro hm <;> rw [hm] at e
    exacts [mul_left_cancel e, mul_left_cancel (mul_right_cancel e)]
  · have hlt : a < b := by
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    show torusSign _ _ x.1 = _
    rw [hx]
    exact torusSign_auxTuple F hε hε' hε20 hr hlt hp

end FloerTheory.SignedRectangles

end
