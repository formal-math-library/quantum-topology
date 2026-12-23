import Canon.Lemmas.FloerAnalysis.SURG.Proofs.MoveInputsOfTriangles
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.WindingDiagOdd
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.WindingRank
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerAnalysis.SURG.Proofs.WindingHooks

/-!
# Families with odd triangles beside the generators

The linearised equations are Fredholm at the complex structure, so the triangles beside one
generator of an admissible winding diagram are eventually odd in number along families tending to
it.  A generator of the cores has finitely many neighbours, so near the complex structure every
generic set of families meets those that have this for all generators and either basepoint.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.InfinityLarge.eventually_oddTriangles`: all generators at
  once.
* `FurtherProofs.DInvariant.FloerTheory.InfinityLarge.exists_nhds_oddTriangles`: the families. -/

noncomputable section

open scoped Manifold ContDiff Topology Real ENNReal

open Set Function Filter HeegaardFloer FloerAnalysis

open FloerAnalysis.Surgery FurtherProofs.DInvariant.FloerAnalysis.Surgery
  FloerAnalysis.Surgery.WindingFrame FurtherProofs.DInvariant.FloerAnalysis.Surgery.WindingFrame

namespace FurtherProofs.DInvariant.FloerTheory.InfinityLarge

open FurtherProofs.DInvariant

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {F : WindingFrame S d} {Hb H : Fin d → ℝ → ℝ} {a b : ℕ}
  (hW : Surgery.IsWindingData (F.band F.μ) F.lower F.core F.longFamily (F.level F.μ) F.μ F.s₀
    (fun _ => id) F.map Hb H)
  (hadmZ : ((F.tripleZ a b).pair 0 1 (by decide)).IsAdmissible)

include hW hadmZ

/-- **Odd triangles beside all generators**, eventually along families that tend to the complex
structure. -/
theorem eventually_oddTriangles {r : ℝ} (hr : |r| ≤ 1 / 4) (hr0 : r ≠ 0)
    (Δ : MultiAnalyticData (F.tripleAt a b hr hr0))
    {J : ℕ → Fin 3 → EndomorphismPath 𝓘(ℝ, Fin (F.tripleAt a b hr hr0).d → ℂ)
      (SymmetricProductSpace (F.tripleAt a b hr hr0).Surface (F.tripleAt a b hr hr0).d)}
    {K : ℕ → EndomorphismFamily 𝓘(ℝ, Fin (F.tripleAt a b hr hr0).d → ℂ)
      (SymmetricProductSpace (F.tripleAt a b hr hr0).Surface (F.tripleAt a b hr hr0).d)}
    (hJ : ∀ n k, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (J n k))
    (hlim : ∀ k, Tendsto (fun n => J n k) atTop
      (𝓝 (complexStructurePath
        (SymmetricProductSpace (F.tripleAt a b hr hr0).Surface (F.tripleAt a b hr hr0).d))))
    (hK : ∀ n, IsTriangleFamily (range ∘ (F.tripleAt a b hr hr0).curve 0)
      (range ∘ (F.tripleAt a b hr hr0).curve 1) (range ∘ (F.tripleAt a b hr hr0).curve 2)
      Δ.marked Δ.nearDiagonal Δ.metric (J n 0) (J n 1) (J n 2) 1 (K n))
    (hKlim : Tendsto K atTop (𝓝 fun _ => complexStructure
      (SymmetricProductSpace (F.tripleAt a b hr hr0).Surface (F.tripleAt a b hr hr0).d))) :
    ∀ᶠ n in atTop, F.HasOddDiagTriangles a b hr hr0 (K n) := by
  have : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  have hp' : (3 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  have hJ₀ := Δ.isNearlySymmetricPathFor_complexStructurePath
  have hf := Δ.hasTriangleFredholm h01 h12 h02 hJ₀ hJ₀ hJ₀ hp hp' 1
  have hi := Δ.hasTriangleFredholmIndex h01 h12 h02 hJ₀ hJ₀ hJ₀ hp hp' 1
  have hcross : {σ : Fin d → Circle | IsCrossingTuple (range ∘ F.lower) F.core σ}.Finite :=
    (Set.Finite.pi F.finite_core_lower).subset fun σ hσ j _ => ⟨hσ.choose j, hσ.choose_spec j⟩
  have : Finite ((F.tripleAt a b hr hr0).Generator 0 1) :=
    ((F.tripleAt a b hr hr0).pair 0 1 h01).finite_generator
  have : Finite ((F.tripleAt a b hr hr0).Generator 1 2) :=
    ((F.tripleAt a b hr hr0).pair 1 2 h12).finite_generator
  have : Finite ((F.tripleAt a b hr hr0).Generator 0 2) :=
    ((F.tripleAt a b hr hr0).pair 0 2 h02).finite_generator
  let Ok (n : ℕ) (σ : Fin d → Circle) (k : ℕ) : Prop :=
    ((r = -(1 / 4) ∧ a ≤ k) ∨ (r = 1 / 4 ∧ k ≤ a)) →
    ∀ (x : (F.tripleAt a b hr hr0).Generator 0 1) (y : (F.tripleAt a b hr hr0).Generator 1 2)
      (v : (F.tripleAt a b hr hr0).Generator 0 2),
      x.1 = SymmetricProductSpace.mk (fun j =>
        F.winding a b j (windingTuple (fun _ => id) F.μ (1 / 2) (1 / 4) a b F.s₀ σ k j)) →
      y.1 = F.theta a b → v.1 = SymmetricProductSpace.mk (fun j => F.core j (σ j)) →
      Odd (trianglesVanishingAt (F.tripleAt a b hr hr0) 0 1 2 (K n) x.1 y.1 v.1
        (F.diagTestPoints a b σ k hr hr0)).ncard
  have hone : ∀ σ ∈ {σ : Fin d → Circle | IsCrossingTuple (range ∘ F.lower) F.core σ},
      ∀ᶠ n in atTop, ∀ k ∈ Iic (a + b), Ok n σ k := fun σ hσ =>
    (finite_Iic (a + b)).eventually_all.2 fun k hk => eventually_imp_distrib_left.2 fun hb =>
      eventually_all.2 fun x => eventually_all.2 fun y => eventually_all.2 fun v =>
        eventually_imp_distrib_left.2 fun hx => eventually_imp_distrib_left.2 fun hy =>
          eventually_imp_distrib_left.2 fun hv =>
            F.hasOddCountAt_diag hσ hk hW hb hadmZ Δ (p := 3) (by norm_num) ENNReal.ofNat_ne_top
              hf hi hx hy hv J hJ hlim K hK hKlim
  filter_upwards [hcross.eventually_all.2 hone] with n hn σ k hσ hk
  exact hn σ hσ k hk

/-- **Families with odd triangles for both basepoints** in every generic set, for paths near the
complex structure. -/
theorem exists_nhds_oddTriangles (Δ : MultiAnalyticData (F.tripleW a b))
    (hz : F.zPoint ∈ Δ.marked) :
    ∃ O ∈ 𝓝 (complexStructurePath
      (SymmetricProductSpace (F.tripleW a b).Surface (F.tripleW a b).d)),
      ∀ J₁ ∈ O, ∀ J₂ ∈ O, ∀ J₃ ∈ O,
      IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric J₁ →
      IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric J₂ →
      IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric J₃ →
      ∀ P, HoldsForGenericTriangleFamily (range ∘ (F.tripleW a b).curve 0)
        (range ∘ (F.tripleW a b).curve 1) (range ∘ (F.tripleW a b).curve 2) Δ.marked
        Δ.nearDiagonal Δ.metric J₁ J₂ J₃ P →
        ∃ L, P L ∧ F.HasOddDiagTriangles a b (r := -(1 / 4)) (by norm_num) (by norm_num) L ∧
          F.HasOddDiagTriangles a b (r := 1 / 4) (by norm_num) (by norm_num) L := by
  obtain ⟨J₀, hJ₀⟩ := Δ.exists_isNearlySymmetric
  exact exists_nhds_forall_generic (hJ₀ 0 1).1 (hJ₀ 1 2).1 fun J hJ hlim L hL hLlim =>
    (eventually_oddTriangles hW hadmZ _ _ Δ hJ hlim hL hLlim).and
      (eventually_oddTriangles hW hadmZ _ _ (F.zData Δ hz) hJ hlim hL hLlim)

end FurtherProofs.DInvariant.FloerTheory.InfinityLarge

end
