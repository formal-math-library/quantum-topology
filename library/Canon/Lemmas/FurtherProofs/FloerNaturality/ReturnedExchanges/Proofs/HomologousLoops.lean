/-
The image of the highest class under homologous loops, and for more families of circles.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Equivalences.Proofs.ChangeInverses
import Canon.Lemmas.FurtherProofs.FloerNaturality.ReturnedExchanges.Proofs.LoopImages
import Canon.Lemmas.FurtherProofs.FloerNaturality.TopMaps.Proofs.LoopSquares

/-!
# The image of the highest class under homologous loops

Whether a change of circles takes the highest class to its image under a loop depends on the
homology class of the loop and on the three families of circles only.

## Main results

* `FurtherProofs.FloerNaturality.HasLoopImage.congr`: homologous loops.
* `FurtherProofs.FloerNaturality.HasLoopImage.of_face`: more families of circles.
-/

open Set HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
open scoped ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {N : ℕ} {D : MultiDiagram N} {m : Fin D.k} [Fact (1 ≤ (3 : ℝ≥0∞))] {ι κ : Type*}
  [Fintype ι] [Fintype κ] {q : ι → D.Surface} {q' : κ → D.Surface}

/-- **Homologous loops** have one image. -/
theorem HasLoopImage.congr {Δ : MultiAnalyticData D} {i j l : Fin N} {hij : i ≠ j} {hjl : j ≠ l}
    {hil : i ≠ l} (h : HasLoopImage Δ m hij hjl hil q)
    (H : IsProductSetting D m .minus .minus .minus (torsionGenerators D m i j)
      (torsionGenerators D m j l) (torsionGenerators D m i l))
    (hq : ∀ c, q c ∉ ⋃ e, familySet D.curve e) (hq' : ∀ c, q' c ∉ ⋃ e, familySet D.curve e)
    (hcard : Even (Fintype.card ι + Fintype.card κ))
    (heven : ∀ g : D.Surface → ℤ, Manifold3.IsPeriodicDomain univ (Manifold3.circleSet (D.curve i))
      (Manifold3.circleSet (D.curve l)) (range D.w) g → Even (∑ c, g (q c) + ∑ c, g (q' c))) :
    HasLoopImage Δ m hij hjl hil q' := by
  obtain ⟨P, R, t, w, φ, hP, hR, ht, hw, hφ, h⟩ := h
  refine ⟨P, R, t, w, φ, hP, hR, ht, hw, hφ, ?_⟩
  have e := sub_mem_range_of_areEquivariantlyHomotopic
    (H.top.loopMap_congr H.one hR hq hq' hcard heven) (pathDifferential_lowTop H.one H.top hR hw)
  convert add_mem h e using 1
  abel

/-- **More families of circles** do not matter. -/
theorem HasLoopImage.of_face {n : ℕ} {e : Fin n → Fin N} (he : Function.Injective e) (hn : 2 ≤ n)
    {Δ : MultiAnalyticData D} {Δ' : MultiAnalyticData (D.face e he hn)} {a b c : Fin n}
    {hab : a ≠ b} {hbc : b ≠ c} {hac : a ≠ c}
    (h : HasLoopImage (D := D.face e he hn) Δ' m hab hbc hac q)
    (H : IsProductSetting (D.face e he hn) m .minus .minus .minus
      (torsionGenerators (D.face e he hn) m a b) (torsionGenerators (D.face e he hn) m b c)
      (torsionGenerators (D.face e he hn) m a c))
    (hq : ∀ c, q c ∉ ⋃ e, familySet D.curve e) :
    HasLoopImage Δ m (he.ne hab) (he.ne hbc) (he.ne hac) q := by
  obtain ⟨P₀, R₀, t₀, w₀, φ₀, hP₀, hR₀, ht₀, hw₀, hφ₀, h₀⟩ := id h
  obtain ⟨Q₀, θ₀, -, hQ₀, hθ₀, -⟩ := id hφ₀
  obtain ⟨P, hP⟩ := exists_regularPath Δ (he.ne hab)
  obtain ⟨Q, hQ⟩ := exists_regularPath Δ (he.ne hbc)
  obtain ⟨R, hR⟩ := exists_regularPath Δ (he.ne hac)
  have hP' := (isRegularPath_face he hn hab).2 hP
  have hQ' := (isRegularPath_face he hn hbc).2 hQ
  have hR' := (isRegularPath_face he hn hac).2 hR
  obtain ⟨t, ht⟩ := exists_isTopGenerator_common H.one H.fst hP₀ hP' ⟨t₀, ht₀⟩
  obtain ⟨θ, hθ⟩ := exists_isTopGenerator_common H.one H.snd hQ₀ hQ' ⟨θ₀, hθ₀⟩
  obtain ⟨w, hw⟩ := exists_isTopGenerator_common H.one H.top hR₀ hR' ⟨w₀, hw₀⟩
  obtain ⟨φ, hφ⟩ := exists_isUpperMap_of_isTopGenerator (f := .minus)
    (torsionGenerators D m (e a) (e b)) (torsionGenerators D m (e a) (e c)) hP hQ hR hθ
  refine ⟨P, R, t, w, φ, hP, hR, ht, hw, hφ, ?_⟩
  exact h.sub_mem_range H (fun x hx => hq x (iUnion_subset (fun b => subset_iUnion
    (familySet D.curve) (e b)) hx)) hP' hR' (hφ.face (hab := hab) he hn) ht hw

end FurtherProofs.FloerNaturality
