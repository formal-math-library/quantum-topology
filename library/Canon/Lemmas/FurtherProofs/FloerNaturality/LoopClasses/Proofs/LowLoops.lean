/-
The actions of loops for paths that are regular in low index.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.Placement.Proofs.GenericNeck
import Canon.Lemmas.FurtherProofs.FloerNaturality.CoherentPaths.Proofs.JoiningMaps
import Canon.Lemmas.FurtherProofs.FloerNaturality.TopMaps.Proofs.LoopContinuation
import Canon.Lemmas.FurtherProofs.FloerNaturality.TopMaps.Proofs.LoopSquares

/-!
# Loops for paths that are regular in low index

The discs of a path that is regular in index at most one, weighted by finitely many points, are a
chain map, as they correspond to those of a regular path by a continuation map.

## Main results

* `FurtherProofs.FloerNaturality.isEquivariantChainMap_setLoops`: the chain map.
* `FurtherProofs.FloerNaturality.comp_setLoops`: it commutes with continuation maps.
-/

open Set HeegaardFloer FloerAnalysis FloerAnalysis.Degeneration FurtherTheory.FloerNaturality
  FloerAnalysis.FlavourLevels
open FurtherTheory.FloerNaturality.Associativity (HasFlavour)
open FurtherTheory.RibbonMaps (loopDiscs)
open scoped Manifold ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

/-- A map that corresponds up to homotopy to a chain map, by a surjective chain map, is a chain
map. -/
theorem comp_eq_of_comp_sub_eq {R M M' : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup M'] [Module R M'] {δ L : Module.End R M} {δ' L' : Module.End R M'}
    {k h : M →ₗ[R] M'} (hk : Function.Surjective k) (hkδ : k ∘ₗ δ = δ' ∘ₗ k)
    (hL : L ∘ₗ δ = δ ∘ₗ L) (hδ : δ ∘ₗ δ = 0)
    (hh : L' ∘ₗ k - k ∘ₗ L = δ' ∘ₗ h + h ∘ₗ δ) : L' ∘ₗ δ' = δ' ∘ₗ L' := by
  have e₁ : ∀ x, k (δ x) = δ' (k x) := LinearMap.congr_fun hkδ
  have e₂ : ∀ x, L (δ x) = δ (L x) := LinearMap.congr_fun hL
  have e₃ : ∀ x, δ (δ x) = 0 := LinearMap.congr_fun hδ
  have e₄ : ∀ x, L' (k x) = k (L x) + (δ' (h x) + h (δ x)) := fun x =>
    sub_eq_iff_eq_add'.1 (LinearMap.congr_fun hh x)
  have e₅ : ∀ y, δ' (δ' y) = 0 := fun y => by
    obtain ⟨x, rfl⟩ := hk y
    rw [← e₁, ← e₁, e₃, map_zero]
  ext y
  obtain ⟨x, rfl⟩ := hk y
  rw [LinearMap.comp_apply, LinearMap.comp_apply, ← e₁, e₄, e₄, e₂, e₃, e₁, map_add, map_add, e₅,
    map_zero, add_zero, zero_add]

variable {D : PointedDiagram} {A : AnalyticData D} {S : Set D.Generator} {f : Flavour}
  [Fact (1 ≤ (3 : ℝ≥0∞))] {ι : Type*} [Fintype ι] {q : ι → D.Surface} (hk : D.k = 1) (m : Fin D.k)
  (hS : IsDiscSetting D f S) {J J' : D.target.Path D.d} {K : ℝ → D.target.Path D.d} {T : ℝ}

include hk hS

/-- The weighted discs of a path act in the flavour. -/
theorem hasFlavour_setLoops (hJ : A.IsPath J) (hlow : IsLowRegular 3 S J) :
    HasFlavour f (setLoops m q J S) where
  neg x y n hn := by
    refine FurtherTheory.RibbonMaps.loopDiscs_of_neg (fun t n h => ?_) hn
    obtain ⟨⟨φ, hφ⟩, -, u, hu, rfl⟩ := t
    exact GLUA.isClassMultiplicity_nonneg A.toNearlySymmetricData hJ hu (D.w_notMem m) h
  finite h x y := by
    have := hlow.finite_disc (by norm_num) ENNReal.ofNat_ne_top hJ hk
      (fun a ha b h => (hS.closed a b h).1 ha) (hS.strong h) x.2 y.2
    refine (DiscLevels.finite_setOf_exists_isClassMultiplicity
      (fun t : Disc D.lower D.upper J x.1 y.1 => t.1.1) (D.w_notMem m)).subset fun n hn => ?_
    by_contra hc
    have : IsEmpty (DiscLevels.LevelDisc D.lower D.upper (D.w m) J x.1 y.1 n) :=
      ⟨fun t => hc ⟨t.1, t.2⟩⟩
    exact hn (Finset.sum_eq_zero fun i _ => finsum_of_isEmpty _)

variable (hq : ∀ c, q c ∈ offCurves (range ∘ D.lower) (range ∘ D.upper))
include hq

/-- **Continuation maps commute with the weighted discs** up to a homotopy. -/
theorem exists_comp_setLoops (H : IsLowRegularJoining A 3 S K J J' T) :
    ∃ h : (S × f.levels →₀ ZMod 2) →ₗ[ZMod 2] (S × f.levels →₀ ZMod 2),
      h ∘ₗ lowerLevel (ZMod 2) S f.levels = lowerLevel (ZMod 2) S f.levels ∘ₗ h ∧
        levelMap (setLoops m q J' S) f.levels ∘ₗ
            levelMap (stripCount D m (fun s t => K t s) S) f.levels -
          levelMap (stripCount D m (fun s t => K t s) S) f.levels ∘ₗ
            levelMap (setLoops m q J S) f.levels =
          levelDifferential (setCount D m J' S) f.levels ∘ₗ h +
            h ∘ₗ levelDifferential (setCount D m J S) f.levels := by
  have := D.finite_generator
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  have hp' : (3 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  have f₁ := hasFlavour_setLoops (q := q) hk m hS H.isPath_bot H.bot
  have f₂ := hasFlavour_setLoops (q := q) hk m hS H.isPath_top H.top
  have f₃ := hasFlavour_stripCount hk m hp hp' hS.closed hS.strong H
  have e := areHomotopicCoefficients_setLoops H hk m hp hp' hS.closed q hS.antichain hS.strong hq
  rw [f₃.levelMap_comp f₂, f₁.levelMap_comp f₃]
  exact e.symm.exists_sub_eq (f₁.convolve f₃)
    (hasFlavour_setCount hk m hp hp' hS.closed hS.strong H.isPath_bot H.bot)
    (hasFlavour_setCount hk m hp hp' hS.closed hS.strong H.isPath_top H.top)

/-- **The weighted discs are a chain map.** -/
theorem isEquivariantChainMap_setLoops (hJ : A.IsPath J) (hlow : IsLowRegular 3 S J) :
    IsEquivariantChainMap (lowerLevel (ZMod 2) S f.levels)
      (levelDifferential (setCount D m J S) f.levels) (lowerLevel (ZMod 2) S f.levels)
      (levelDifferential (setCount D m J S) f.levels) (levelMap (setLoops m q J S) f.levels) := by
  have := D.finite_generator
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  have hp' : (3 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  obtain ⟨J₀, hJ₀, hreg⟩ := exists_isPlusRegular A
  have hlow₀ : IsLowRegular 3 S J₀ := fun x _ y _ φ _ _ _ u hu hne =>
    A.isRegularDisc_of_isMinusRegular hJ₀ hreg ⟨hu.2.choose, hu.2.choose_spec.2⟩ hne
  obtain ⟨K, H, -⟩ := exists_isLowRegularJoining A hp hp' hlow₀ hlow hJ₀ hJ
  obtain ⟨l, w, hw⟩ := A.exists_range_eq_marked
  have I : DiscLevels.Inputs D.lower D.upper (D.w m) J₀ S :=
    A.levelInputs hp hp' hJ₀ hreg hk m hw hS.antichain
      (fun x y hx hc => (hS.closed x y hc).1 hx) fun x _ =>
        MinusParity.parity_eq_zero MinusParity.systemInputs D hk A hJ₀ hreg x
  have f₀ := hasFlavour_setCount (f := f) hk m hp hp' hS.closed hS.strong hJ₀ hlow₀
  have fL := hasFlavour_setLoops (q := q) hk m hS hJ₀ hlow₀
  have h₀ := isEquivariantChainMap_levelMap f₀ f₀ fL <| funext₃ fun x v n =>
    (CharTwo.add_eq_zero.1 (FurtherTheory.RibbonMaps.convolve_loopDiscs I D.isCurveFamily_lower
      D.isCurveFamily_upper D.crosses hq x v n)).symm
  have sq₀ : levelDifferential (setCount D m J₀ S) f.levels ∘ₗ
      levelDifferential (setCount D m J₀ S) f.levels = 0 := by
    refine (f₀.levelMap_comp f₀).trans ?_
    rw [show convolve (setCount D m J₀ S) (setCount D m J₀ S) = 0 from funext₃ fun x y n =>
      I.convolve_eq_zero D.isCurveFamily_lower D.isCurveFamily_upper D.crosses x y n]
    exact levelMap_zero _
  obtain ⟨g, hg, hb, -⟩ := H.exists_bijective_inducesOnHomology hk m hp hp' hS.closed f hS.antichain
    hS.strong
  obtain ⟨h, hU, he⟩ := exists_comp_setLoops hk m hS hq H
  refine ⟨(hasFlavour_setLoops hk m hS hJ hlow).levelMap_lowerLevel, ?_⟩
  exact comp_eq_of_comp_sub_eq hb.2 hg.1 h₀.2 sq₀ he

/-- **The weighted discs commute with continuation maps.** -/
theorem comp_setLoops (H : IsLowRegularJoining A 3 S K J J' T) :
    AreEquivariantlyHomotopic (lowerLevel (ZMod 2) S f.levels)
      (levelDifferential (setCount D m J S) f.levels) (lowerLevel (ZMod 2) S f.levels)
      (levelDifferential (setCount D m J' S) f.levels)
      (levelMap (setLoops m q J' S) f.levels ∘ₗ
        levelMap (stripCount D m (fun s t => K t s) S) f.levels)
      (levelMap (stripCount D m (fun s t => K t s) S) f.levels ∘ₗ
        levelMap (setLoops m q J S) f.levels) := by
  obtain ⟨g, hg, -⟩ := H.exists_bijective_inducesOnHomology hk m (by norm_num) ENNReal.ofNat_ne_top
    hS.closed f hS.antichain hS.strong
  have h : IsEquivariantChainMap _ _ _ _ _ := ⟨hg.2.1, hg.1⟩
  exact ⟨(isEquivariantChainMap_setLoops hk m hS hq H.isPath_top H.top).comp h,
    h.comp (isEquivariantChainMap_setLoops hk m hS hq H.isPath_bot H.bot),
    exists_comp_setLoops hk m hS hq H⟩

end FurtherProofs.FloerNaturality
