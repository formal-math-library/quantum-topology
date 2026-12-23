/-
The weight of a comparison in which nothing moves.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Dots.RegularValues
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.Operator

/-!
# Weights of comparisons

The suspension of a pair that does not move has the Floer complex of the pair over two corners, with
two systems of orientations, and its strips give a map between them.  A second map is a weight if
its commutators with the dots are homotopic to multiples of this one.

## Main results

* `SeidelSmith.IsEdgeMap.isWeight`
-/

open Set HeegaardFloer FloerAnalysis FloerAnalysis.Orientation EmbeddedKahler MeasureTheory
open SymplecticKhovanov
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace SeidelSmith

attribute [local instance] instChartedSpaceJoined instIsManifoldJoined instIsComplexManifoldJoined

variable {d : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω M] {L₀ L₁ : Set M}
  {J : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M} {deg : M → ℤ}
  {A : EndomorphismPath 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) (M × PlanePair)}
  {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) (M × PlanePair))}

/-- **The weight of a comparison in which nothing moves.**  The map `b` anticommutes with the
differentials and goes from every part to larger ones, and its commutators with dots at regular
values are homotopic to multiples of the map `φ` that the strips give. -/
theorem IsEdgeMap.isWeight {K : Type*} [Field K]
    {o : CoherentOrientation 𝒥 (restingSet L₀) (movingSet (fun _ => id) L₁)}
    {φ : Module.End K (↥(L₀ ∩ L₁) →₀ K)} (hφ : IsEdgeMap o A φ)
    (hA : IsComparison J (fun _ => id) L₀ L₁ (fun _ => deg) A) (hA𝒥 : A ∈ 𝒥)
    {f : FramedTori (d := d + (1 + 1)) (restingSet L₀) (movingSet (fun _ => id) L₁)}
    (hf : f.ExtendsLocally) {J₀ J₁ : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M}
    {o₀ : CoherentOrientation {J₀} L₀ L₁} (ho₀ : IsCornerSystem o A (true, true) o₀)
    {o₁ : CoherentOrientation {J₁} L₀ L₁} (ho₁ : IsCornerSystem o A (true, false) o₁) {S : Type*}
    [PartialOrder S] {st : M → S} (hst : ∀ p q u, IsDiscBetween (restingSet L₀)
      (movingSet (fun _ => id) L₁) A p q u → st q.1 ≤ st p.1) {I : S → Type*}
    {e : (Σ s, I s) ≃ ↥(L₀ ∩ L₁)} (he : ∀ x, st (e x).1 = x.1) {κ : Type*}
    {H : κ → PointCondition d M} {c : κ → ℂ} (hH : ∀ p, IsClosed ((H p).fibre (c p)))
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : 2 < q) (hq' : q ≠ ⊤)
    (hc : ∀ p, ((H p).comap (contMDiff_fst.comp contMDiff_ofJoined)).IsRegularValue q
      (restingSet L₀) (movingSet (fun _ => id) L₁) A (c p)) {b : Module.End K (↥(L₀ ∩ L₁) →₀ K)}
    (hb : signedDifferential K o₁ J₁ ∘ₗ b + b ∘ₗ signedDifferential K o₀ J₀ = 0)
    (hbe : ∀ x y, b (Finsupp.single y 1) x ≠ 0 → st y.1 ≤ st x.1 ∧ deg x = deg y) {w : K}
    (hbH : ∀ p, ∃ h : Module.End K (↥(L₀ ∩ L₁) →₀ K),
      (∀ x y, h (Finsupp.single y 1) x ≠ 0 → st y.1 ≤ st x.1 ∧ deg x = deg y + 1) ∧
      b ∘ₗ (H p).dot K o₀ J₀ (c p) - (H p).dot K o₁ J₁ (c p) ∘ₗ b -
          w • φ ∘ₗ (H p).dot K o₀ J₀ (c p) =
        signedDifferential K o₁ J₁ ∘ₗ h - h ∘ₗ signedDifferential K o₀ J₀) :
    IsWeight e (fun x => deg x) (signedDifferential K o₀ J₀) (signedDifferential K o₁ J₁)
      (fun p => (H p).dot K o₀ J₀ (c p)) (fun p => (H p).dot K o₁ J₁ (c p)) φ b w := by
  obtain ⟨O, hAs, hO⟩ := hA.exists_isSuspension
  obtain ⟨W, _, _, _, ι, θ, kα, kβ, K', hconf⟩ := hA.exists_isConfinedPair
  have hemb := hconf.isClosedEmbedding.isEmbedding
  have : T2Space (M × PlanePair) := hemb.t2Space
  obtain ⟨φ₀, hφ₀, hφd, key⟩ := hφ.exists_stateMaps hAs hO hA.hasIndices hA.degree_lt
    hconf.finite_inter (fun _ hp _ hq => hconf.finite_rigidStrips_of_hasIndices hA.hasIndices
      hconf.tamedPath.complex.1 hp hq) hA𝒥
    (hconf.signedDifferential_comp_self hA.hasIndices hf hA𝒥 o K) (image_id _) (image_id _) ho₀ ho₁
    hst he he
  obtain ⟨b₀, hb₀⟩ := exists_isTriangular (e := e) (e' := e) (deg := fun x => deg x)
    (deg' := fun x => deg x) (r := 0) (f := b) fun x y hxy => by
      simpa [he] using hbe _ _ hxy
  refine ⟨hφd, hb, φ₀, b₀, hφ₀, hb₀, fun d₀ d₀' hd hd' =>
    ⟨fun s => (key _ _ hd hd' s).1, fun p X₀ X₀' hX hX' s v hv => ?_⟩⟩
  let P : PointCondition (d + (1 + 1)) (M × PlanePair) :=
    (H p).comap (contMDiff_fst.comp contMDiff_ofJoined)
  have hPc : IsClosed (P.fibre (c p)) := (hH p).preimage continuous_fst
  obtain ⟨h, hhe, hh⟩ := hbH p
  refine ⟨(key _ _ hd hd' s).2 _ (c p) (fun _ hx _ hy =>
    hconf.finite_rigidMembers hA.hasIndices hq hq' hPc (hc p) hx hy)
    (hconf.dot_comp_signedDifferential hA.hasIndices hq hq' hPc (hc p) hf hA𝒥 o K) X₀ X₀' hX hX' v
    hv, ?_⟩
  obtain ⟨h₀, hh₀⟩ := exists_isTriangular (e := e) (e' := e) (deg := fun x => deg x)
    (deg' := fun x => deg x) (r := 1) (f := h) fun x y hxy => by simpa [he] using hhe _ _ hxy
  have h1 := ((hb₀.comp hX).sub (hX'.comp hb₀)).sub ((hφ₀.comp hX).smul w)
  rw [hh] at h1
  have h2 := LinearMap.congr_fun (congrFun (h1.unique ((hd'.comp hh₀).sub (hh₀.comp hd))) s) v
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, hv, map_zero, sub_zero] at h2
  exact ⟨h₀ s v, h2.symm⟩

end SeidelSmith
