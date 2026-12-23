/-
Countably many generic properties of paths and families over triangles at once.
-/
import Canon.Lemmas.FloerAnalysis.HS.GenericChoice

/-!
# Generic paths and families for countably many properties

If each of countably many properties holds for generic paths and, with them, for generic families
over the triangles, then all of them hold together for generic paths and families: countable
intersections of dense `G_δ` sets of nearly symmetric paths and families are dense.

## Main results

* `FloerTheory.NegativeDefinite.holdsForGenericPaths_families_forall`: all at once.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer FloerAnalysis

noncomputable section

namespace FloerTheory.NegativeDefinite

variable {n : ℕ} {D : MultiDiagram n} {Δ : MultiAnalyticData D} {ι : Type*} [Countable ι]

/-- **Countably many generic properties of paths and families hold together.** -/
theorem holdsForGenericPaths_families_forall
    {Q : ι → (Fin n → Fin n → ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
        TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x) →
      (Fin n → Fin n → Fin n → ℂ → ∀ x : SymmetricProductSpace D.Surface D.d,
        TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x) → Prop}
    (h : ∀ a, Δ.HoldsForGenericPaths fun J =>
      Δ.HoldsForGenericTriangleFamilies J fun K _ => Q a J K) :
    Δ.HoldsForGenericPaths fun J =>
      Δ.HoldsForGenericTriangleFamilies J fun K _ => ∀ a, Q a J K := by
  choose S hS hQ using h
  obtain ⟨J₀, hJ₀⟩ := Δ.exists_isNearlySymmetric
  refine ⟨fun i j J => (∀ a, S a i j J) ∧ ∀ hij : i < j, (Δ.pairData i j hij.ne).IsPath J,
    fun i j hij => ?_, fun J hJ => ?_⟩
  · obtain ⟨G, hG, hd, hP⟩ :=
      (Δ.pairData i j hij.ne).toNearlySymmetricData.holdsForGenericPath_forall fun a => hS a i j hij
    exact ⟨G, hG, hd, fun F hF => ⟨hP F hF, fun _ => F.2.1⟩⟩
  · have hJp : ∀ i j (hij : i < j), (Δ.pairData i j hij.ne).IsPath (J i j) :=
      fun i j hij => (hJ i j hij).2 hij
    choose P hP hK using fun a => hQ a J fun i j hij => (hJ i j hij).1 a
    refine ⟨fun i j l L => ∀ a, P a i j l L, fun i j l hij hjl => ?_,
      fun K K' hKK hKK' a => hK a K K' (fun i j l hij hjl => hKK i j l hij hjl a)
        fun i j l hij hjl => hKK' i j l hij hjl a⟩
    exact holdsForGenericTriangleFamily_forall (hJ₀ i j).1 (hJ₀ j l).1 (hJp i j hij)
      (hJp j l hjl) (hJp i l (hij.trans hjl)) fun a => hP a i j l hij hjl

end FloerTheory.NegativeDefinite

end
