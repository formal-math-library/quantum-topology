/-
The triples of a twisted system with the meridian.
-/
import Mathlib.CategoryTheory.Sites.Sheafification
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.TwistedSmallZero
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.TwistedWindowProduct

/-!
# The triples of a twisted system with the meridian

In the halved bands of the tunnels two upper families are waves and their members at the meridian
stay out, so at a common point the two have periodic classes of degree zero with any turns in the
tunnels.  With the map to the circle and gradings of the outer pairs the three triples of the
lower circles and two upper families are triples with a meridian.

## Main results

* `KnotFloer.SurgeryFormula.IsTwistedSystem.hasDiscArcs_tunnels`: the periodic classes.
* `KnotFloer.SurgeryFormula.IsTwistedSystem.meridianTriple_first`, `meridianTriple_second`,
  `meridianTriple_third`: the triples.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function Manifold3 Manifold3.TunnelFilling FloerAnalysis FloerAnalysis.Surgery
  FurtherProofs.RationalSurgery.FloerAnalysis.Surgery HeegaardFloer HeegaardFloer.CurveFamily
open FloerAnalysis.Isotopy (IsBandFamily wave periodic_wave bandCurve waveGraph)

noncomputable section

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

open FurtherProofs.RationalSurgery

/-- The waves of the three upper families in the halved bands. -/
def upperWave (φ : ℝ) : Fin 3 → ℝ × ℝ :=
  ![firstWave φ, secondWave, 0]

/-- The waves are small. -/
theorem upperWave_small (φ : ℝ) (i : Fin 3) : |(upperWave φ i).1| + |(upperWave φ i).2| < 1 := by
  fin_cases i
  · have h1 := Real.abs_cos_le_one φ
    have h2 := Real.abs_sin_le_one φ
    simp [upperWave, firstWave, abs_div]
    linarith
  · norm_num [upperWave, secondWave]
  · norm_num [upperWave]

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace E3 Y] {K₀ : Knot.Link (𝓡 3) Y 1}
  {t : ℕ} {T : Knot.Tube K₀} {φT : Fin t → E3 → Y} {S : Type} [TopologicalSpace S]
  [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] {ι : S → Y} {F : WindingFrame S (t + 1)}
  {a₀ δ₀ : ℝ} {σ : ℝ × ℝ → ℝ} {q : ℕ} {n : ℤ} {m a : ℕ} {ε b c η φ : ℝ} {γ δ : Circle → S}
  {R : ℝ × ℝ → ℝ} {Hγ Hδ : ℝ → ℝ} {Mb : Fin (t + 1) → ℝ × ℝ → ℝ} {p : S}
  (hp : ∀ i, p ∉ circleSet (IsTwistedSystem.families F φ γ δ i))

omit [RiemannSurface S] [Nonempty S] in
/-- The surface of a frame is closed, of genus one for one entry. -/
private theorem closed_frame (F : WindingFrame S (t + 1)) :
    ∃ g, _root_.Surface.IsOfType S g 0 0 ∧ (2 ≤ t + 1 ∨ t + 1 = 1 ∧ g ≤ 1) :=
  ⟨t + 1, F.isOfType, by omega⟩

namespace IsTwistedSystem

variable (D : IsTwistedSystem T φT ι F a₀ δ₀ σ q n m a ε b c η φ γ δ)
  (hband : ∀ (j : Fin (t + 1)) (r : ℝ × ℝ), |r.2| ≤ 1 / 2 → F.band j r ≠ p)

include D hp hband

/-- **Periodic classes in the tunnels** of two upper families, of degree zero at a point off the
halved bands. -/
theorem hasDiscArcs_tunnels {i j : Fin 3} (hij : i ≠ j) {x : SymmetricProductSpace S (t + 1)}
    (hx : x ∈ torus (range ∘ families F φ γ δ i.succ))
    (hx' : x ∈ torus (range ∘ families F φ γ δ j.succ)) (N : Fin (t + 1) → ℤ)
    (hN : N F.μ = 0) :
    HasDiscArcs (families F φ γ δ i.succ) (families F φ γ δ j.succ) p x x (turnLengths N)
      (turnLengths (-N)) 0 := by
  have ha := D.isCurveFamily i.succ
  have hb := D.isCurveFamily j.succ
  have hab := D.crosses i.succ j.succ fun h => hij (Fin.succ_injective _ h)
  set G : {k : Fin (t + 1) // k ≠ F.μ} → ℝ × ℝ → S := fun k => tunnelBand F k.1 with hGdef
  have hG : IsBandFamily (∅ : Set S) G :=
    ⟨fun k => isBandFamily_tunnelBand.isBand k.1, fun k l r s hr hs h =>
      Subtype.ext (isBandFamily_tunnelBand.eq_of_apply_eq k.1 l.1 r s hr hs h),
      fun k r _ => notMem_empty _⟩
  have hcurve : ∀ (l : Fin 3) (k : {k : Fin (t + 1) // k ≠ F.μ}),
      families F φ γ δ l.succ k.1 = bandCurve G (upperWave φ l) k := fun l k => by
    funext u
    obtain ⟨s, rfl⟩ := Circle.exp_surjective u
    rw [bandCurve, Manifold.circleDescent_exp fun s => by
      show tunnelBand F k.1 (s + 2 * π, wave (upperWave φ l) (s + 2 * π)) = _
      rw [(periodic_wave _) s, (isBandFamily_tunnelBand.isBand k.1).periodic]
      rfl]
    obtain ⟨e₁, e₂, e₃⟩ := families_eq_wave (φ := φ) (γ := γ) (δ := δ) k.2 s
    fin_cases l
    exacts [e₁, e₂, e₃]
  have hhalf : ∀ {r : ℝ × ℝ}, |r.2| < 1 → |r.2 / 2| ≤ 1 / 2 := fun {r} hr => by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [abs_nonneg r.2]
  obtain ⟨φ₀, f, hf, hμ, hout, hja, hjb⟩ := hG.exists_periodicClass_of_bands
    (upperWave_small φ i) (upperWave_small φ j) ha hb hab (e := Subtype.val) Subtype.val_injective
    (hcurve i) (hcurve j) (fun k hk l r hr hm => by
      have hk' : k = F.μ := by_contra fun h => hk ⟨⟨k, h⟩, rfl⟩
      subst hk'
      rcases hm with ⟨v, hv⟩ | ⟨v, hv⟩
      · exact D.band_ne_families_succ l.2 (x := (r.1, r.2 / 2)) (hhalf hr) i v hv.symm
      · exact D.band_ne_families_succ l.2 (x := (r.1, r.2 / 2)) (hhalf hr) j v hv.symm)
    hx hx' N fun k hk => by
      rw [show k = F.μ from by_contra fun h => hk ⟨⟨k, h⟩, rfl⟩, hN]
  have hi := hp i.succ
  have hj := hp j.succ
  have h0 : f p = 0 := hout p
    (by simpa [offCurves, curveUnion, circleSet] using And.intro hi hj)
    fun k r hr => hband k.1 (r.1, r.2 / 2) (hhalf hr)
  have h := exists_hasDiscArcs_of_jumps ha hb hab hi hj hμ hf (N := N) hja hjb
  rw [h0] at h
  simpa using h

variable (hM : IsBandLifts F Mb)
  (hγ : IsFractionalLift F a₀ δ₀ q n ε b (fun j θ => b + turnLevel q n ε j θ) γ (Mb F.μ) R Hγ)
  (hδ : IsFractionalLift F a₀ δ₀ q (n + q * m) ε (b + c) (twistLevel q n m a ε (b + c)) δ
    (Mb F.μ) R Hδ)
  {M : ↥(torus (range ∘ F.lower) ∩ torus (range ∘ shiftedFamily F φ γ)) → ℤ}
  {M₂ : ↥(torus (range ∘ F.lower) ∩ torus (range ∘ fractionalFamily F δ)) → ℤ}
  {Me : ↥(torus (range ∘ F.lower) ∩ torus (range ∘ F.core)) → ℤ}
  (g₁ : ∀ x x' (φ' : WhitneyClass (torus (range ∘ F.lower))
    (torus (range ∘ shiftedFamily F φ γ)) x.1 x'.1) (μ k : ℤ),
    IsMaslovIndex (range ∘ F.lower) (range ∘ shiftedFamily F φ γ) φ' μ →
      IsClassMultiplicity (range ∘ F.lower) (range ∘ shiftedFamily F φ γ) p φ' k →
        M x - M x' = μ - 2 * k)
  (g₂ : ∀ x x' (φ' : WhitneyClass (torus (range ∘ F.lower))
    (torus (range ∘ fractionalFamily F δ)) x.1 x'.1) (μ k : ℤ),
    IsMaslovIndex (range ∘ F.lower) (range ∘ fractionalFamily F δ) φ' μ →
      IsClassMultiplicity (range ∘ F.lower) (range ∘ fractionalFamily F δ) p φ' k →
        M₂ x - M₂ x' = μ - 2 * k)
  (g₃ : ∀ x x' (φ' : WhitneyClass (torus (range ∘ F.lower))
    (torus (range ∘ F.core)) x.1 x'.1) (μ k : ℤ),
    IsMaslovIndex (range ∘ F.lower) (range ∘ F.core) φ' μ →
      IsClassMultiplicity (range ∘ F.lower) (range ∘ F.core) p φ' k →
        Me x - Me x' = μ - 2 * k)

include hM hγ hδ

include g₁ g₂ in
/-- **The first triple**, at each first corner. -/
theorem meridianTriple_first (hn : n ≠ 0) (w : ℤ) :
    MeridianTriple F.lower (shiftedFamily F φ γ) (fractionalFamily F δ) p F.μ
      (D.firstCorner (n * w)).1 M M₂ where
  closed := closed_frame F
  family₁ := F.isCurveFamily_lower
  family₂ := D.isCurveFamily_first
  family₃ := D.isCurveFamily 2
  crosses₁₂ := D.crosses_lower_first
  crosses₂₃ := D.crosses 1 2 (by decide)
  crosses₁₃ := D.crosses 0 2 (by decide)
  notMem₁ := hp 0
  notMem₂ := hp 1
  notMem₃ := hp 2
  periodic := D.hasDiscArcs_tunnels hp hband (i := 0) (j := 1) (by decide)
    (D.firstCorner (n * w)).2.1 (D.firstCorner (n * w)).2.2
  grading := g₁
  grading₃ := g₂
  map := by
    obtain ⟨h₂, h₃, -⟩ := isMeridianLift (φ := φ) hM hγ hδ
    exact ⟨F.map, fun _ _ => 0, _, _, fun k => if k = F.μ then n else 0,
      fun k => if k = F.μ then n + q * m else 0,
      fun k => ⟨continuous_const, fun s => by rw [F.map_lower, Circle.exp_zero]⟩, h₂.isLift,
      h₃.isLift, fun _ _ => rfl, h₂.degree, h₃.degree, fun k hk => if_neg hk, by simpa using hn,
      fun k hk => if_neg hk⟩

include g₂ g₃ in
/-- **The second triple**, at each second corner. -/
theorem meridianTriple_second (k : Fin q) :
    MeridianTriple F.lower (fractionalFamily F δ) F.core p F.μ (D.secondCorner k).1 M₂ Me where
  closed := closed_frame F
  family₁ := F.isCurveFamily_lower
  family₂ := D.isCurveFamily 2
  family₃ := F.isCurveFamily_core
  crosses₁₂ := D.crosses 0 2 (by decide)
  crosses₂₃ := D.crosses 2 3 (by decide)
  crosses₁₃ := D.crosses 0 3 (by decide)
  notMem₁ := hp 0
  notMem₂ := hp 2
  notMem₃ := hp 3
  periodic := D.hasDiscArcs_tunnels hp hband (i := 1) (j := 2) (by decide)
    (D.secondCorner k).2.1 (D.secondCorner k).2.2
  grading := g₂
  grading₃ := g₃
  map := by
    obtain ⟨-, h₃, h₄⟩ := isMeridianLift (φ := φ) hM hγ hδ
    refine ⟨F.map, fun _ _ => 0, _, _, fun k => if k = F.μ then n + q * m else 0,
      fun k => if k = F.μ then 1 else 0,
      fun k => ⟨continuous_const, fun s => by rw [F.map_lower, Circle.exp_zero]⟩, h₃.isLift,
      h₄.isLift, fun _ _ => rfl, h₃.degree, h₄.degree, fun k hk => if_neg hk, ?_,
      fun k hk => if_neg hk⟩
    simp only [if_pos]
    intro h
    have := abs_lt.1 D.slope_lt
    omega

include g₁ g₃ in
/-- **The third triple**, at each third corner. -/
theorem meridianTriple_third (hn : n ≠ 0) (k : Fin q) :
    MeridianTriple F.lower (shiftedFamily F φ γ) F.core p F.μ (D.thirdCorner k).1 M Me where
  closed := closed_frame F
  family₁ := F.isCurveFamily_lower
  family₂ := D.isCurveFamily_first
  family₃ := F.isCurveFamily_core
  crosses₁₂ := D.crosses_lower_first
  crosses₂₃ := D.crosses 1 3 (by decide)
  crosses₁₃ := D.crosses 0 3 (by decide)
  notMem₁ := hp 0
  notMem₂ := hp 1
  notMem₃ := hp 3
  periodic := D.hasDiscArcs_tunnels hp hband (i := 0) (j := 2) (by decide)
    (D.thirdCorner k).2.1 (D.thirdCorner k).2.2
  grading := g₁
  grading₃ := g₃
  map := by
    obtain ⟨h₂, -, h₄⟩ := isMeridianLift (φ := φ) hM hγ hδ
    exact ⟨F.map, fun _ _ => 0, _, _, fun k => if k = F.μ then n else 0,
      fun k => if k = F.μ then 1 else 0,
      fun k => ⟨continuous_const, fun s => by rw [F.map_lower, Circle.exp_zero]⟩, h₂.isLift,
      h₄.isLift, fun _ _ => rfl, h₂.degree, h₄.degree, fun k hk => if_neg hk, by simpa using hn,
      fun k hk => if_neg hk⟩

end IsTwistedSystem

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

end
