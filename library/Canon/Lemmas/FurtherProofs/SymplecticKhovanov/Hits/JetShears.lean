/-
Shears at discs of a product along which functions have zeros at a moving point.
-/
import Canon.Lemmas.FurtherProofs.SeidelSmith.Signs.JoinedComplex
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Density.Clocks
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Hits.JetDirections

/-!
# Shears at discs with zeros at a moving point

Take a disc of a product that moves in the base and whose part there is cut out.  If the functions
have independent differentials along the first factor, then the shears over any open set that the
disc meets complete the range of the linearised equation together with the derivatives of these
functions along the disc at a moving point.

## Main definitions

* `SeidelSmith.verticalVectors`: the vectors along the first factor.

## Main results

* `SymplecticKhovanov.HasClock.exists_hasDirections`: **the shears**.
-/

open Set Filter Metric HeegaardFloer EmbeddedKahler FloerAnalysis SeidelSmith
open FloerAnalysis.GLUB (flatDeriv)
open FloerAnalysis.Orientation (IsTamedPath chartDeriv)
open FarFloer.Signs (blockMap)
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace SeidelSmith

/-- The vectors along the first factor of a product. -/
def verticalVectors (d n : ℕ) : Submodule ℂ (Fin (d + n) → ℂ) where
  carrier := {v | ((joinEquiv d n).symm v).2 = 0}
  add_mem' {v w} hv hw := by
    change ((joinEquiv d n).symm (v + w)).2 = 0
    rw [map_add, Prod.snd_add, show ((joinEquiv d n).symm v).2 = 0 from hv,
      show ((joinEquiv d n).symm w).2 = 0 from hw, add_zero]
  zero_mem' := by simp
  smul_mem' c v hv := by
    change ((joinEquiv d n).symm (c • v)).2 = 0
    rw [joinEquiv_symm_smul, Prod.smul_snd, show ((joinEquiv d n).symm v).2 = 0 from hv, smul_zero]

end SeidelSmith

namespace SymplecticKhovanov

attribute [local instance] instChartedSpaceJoined instIsManifoldJoined instIsComplexManifoldJoined

variable {d n : ℕ} {M B : Type*} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] [TopologicalSpace B] [ChartedSpace (Fin n → ℂ) B]
  [IsManifold 𝓘(ℝ, Fin n → ℂ) ∞ B]

/-- The derivatives of the charts of a product preserve the vectors along the first factor. -/
theorem chartDeriv_mem_verticalVectors_iff {z q : M × B}
    (hq : q ∈ (extChartAt 𝓘(ℝ, Fin (d + n) → ℂ) z).source) (v : Fin (d + n) → ℂ) :
    chartDeriv (d := d + n) z q v ∈ verticalVectors d n ↔ v ∈ verticalVectors d n := by
  obtain ⟨⟨a, b⟩, rfl⟩ := (joinEquiv d n).surjective v
  have h1 := (isInvertible_mfderiv_extChartAt (I := 𝓘(ℝ, Fin n → ℂ))
    (mem_extChartAt_source_join.1 hq).2).injective
  rw [chartDeriv_join hq, blockMap_join]
  change ((joinEquiv d n).symm _).2 = 0 ↔ ((joinEquiv d n).symm _).2 = 0
  rw [ContinuousLinearEquiv.symm_apply_apply, ContinuousLinearEquiv.symm_apply_apply]
  exact map_eq_zero_iff (chartDeriv (d := n) z.2 q.2) h1

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [FiniteDimensional ℝ P] {κ : Type*} [Fintype κ]
  {J : B → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M} {O U : Set (M × B)} {L V : Set M} {L' V' : Set B}
  {A : EndomorphismPath 𝓘(ℝ, Fin (d + n) → ℂ) (M × B)} {x y : M × B}

/-- **Shears at discs with zeros at a moving point.** -/
theorem HasClock.exists_hasDirections [IsManifold 𝓘(ℂ, Fin d → ℂ) ω M]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω B] [T2Space M] [T2Space B]
    {v : P × C(closedBall (0 : ℂ) 1, M × B)} (hc : HasClock n (basePart v.2))
    (hT : IsStraightPair (d := d + n) (L ×ˢ L') (V ×ˢ V'))
    {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin (d + n) → ℂ) (M × B))} {R : Set (ℝ × M × B)}
    (h𝒥 : ∀ K ∈ 𝒥, IsTamedPath (L ×ˢ L') (V ×ˢ V') K ∧ IsComplexOn K R) (hA𝒥 : A ∈ 𝒥)
    (hA : IsSheared J O A) (hfred : HasFredholmDiscs p (L ×ˢ L') (V ×ˢ V') A) (hp : 2 < p)
    (hp' : p ≠ ⊤) (hu : IsDiscBetween (L ×ˢ L') (V ×ˢ V') A x y v.2)
    (hI : IsAlmostComplexPath 𝓘(ℝ, Fin n → ℂ) (complexStructurePath (d := n) B))
    {φ' : WhitneyClass L' V' x.2 y.2} {k : ℕ}
    (hv : IsCutOutWithIndex (d := n) (complexStructurePath B) φ' (basePart v.2) k) (hU : IsOpen U)
    {q₀ : ℝ × ℝ} (hq₀ : q₀ ∈ HeegaardFloer.strip) (hmem : stripForm v.2 q₀ ∈ U)
    {N : Set (M × B)} (hN : IsOpen N) (hRN : ∀ b ∈ R, b.2 ∈ N) {f : κ → M × B → ℂ}
    (hf : ∀ i, IsHolomorphicFunction (complexStructurePath (d := d + n) (M × B)) N (f i))
    {o : κ → ℕ} (ho : ∀ i, o i ≤ 1) {q : P → ℂ} (hq : ContDiff ℝ ∞ q)
    (hW : ∀ b ∈ R, ∀ (k : ℕ) (c : κ → ℂ), ∃ e ∈ verticalVectors d n, ∀ i, o i = k →
      derivAt (E := Fin (d + n) → ℂ) (f i) b.2 e = c i)
    (hjet : IsJetPair R f o q v) :
    ∃ L₀ : LocalConditions p (κ → ℂ) (L ×ˢ L') (V ×ˢ V') 𝒥 {v | IsJetPair R f o q v} x y,
      L₀.HasDirections (fun Z : {Z // IsShear J U Z} => fun _ => Z.1) A v := by
  obtain ⟨W, hW', hWne, hWs, hWi⟩ := hc.exists_isOpen_injective hu hU hq₀ hmem
  refine hT.exists_hasDirections h𝒥 hA𝒥 hfred hp hp' hN hRN hf ho hq hjet hu
    (W := verticalVectors d n) (fun z q hq v h => (chartDeriv_mem_verticalVectors_iff hq v).1 h)
    (hW _ hjet.mem_region) (fun r hr hm hl => exists_isFibred_of_isCutOut hp' hA hI hv hr
      (fun q hq => by rw [hm q hq, diskExtension_basePart]) hl) hW' hWne hWs
    (fun z hz => ⟨fun h => (hWi z hz).2.1 (congrArg Prod.snd h),
      fun h => (hWi z hz).2.2.1 (congrArg Prod.snd h),
      fun t h => (hWi z hz).2.2.2.1 t (congrArg Prod.snd h)⟩) fun z hz w hw => ?_
  obtain ⟨Z₀, hc, hver, hZ, hcut⟩ := exists_shear_eq hA.isAlmostComplexPath_shearedPath hU
    (hWs hz).1 (hWi z hz).1 (hWi z hz).2.2.2.2 ((joinEquiv d n).symm w).1
  have hw' : w = joinEquiv d n (((joinEquiv d n).symm w).1, 0) :=
    (joinEquiv d n).symm_apply_eq.1 (Prod.ext rfl hw)
  exact ⟨Z₀, hc, hver, hZ.trans hw'.symm, hcut⟩

end SymplecticKhovanov
