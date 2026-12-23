/-
Cobordisms with fewer dots, and without dots.
-/
import Canon.Lemmas.GaugeAnalysis.WebChainMapValues
import Canon.Lemmas.GaugeAnalysis.WebCobordismIndex.Unique
import Canon.Lemmas.FurtherTheorems.DottedFoams.InducedMap

/-!
# Cobordisms with fewer dots

Sections that cut down the moduli spaces of a cobordism for some dots do so for fewer dots.
Without dots nothing is cut down: the moduli spaces of dimension at most one are to be regular, and
the map of chains counts the instantons of index zero.

## Main results

* `FurtherTheorems.DottedFoams.nonempty_dotCut_comp`: leaving out dots.
* `FurtherTheorems.DottedFoams.nonempty_dotCut_iff`: what is asked of a cobordism without dots.
* `FurtherTheorems.DottedFoams.chainMap_eq`: its map of chains.
* `FurtherTheorems.DottedFoams.inducesMap_iff`: its map on homology.
-/

open scoped Manifold ContDiff
open Set InstantonWeb

noncomputable section

namespace FurtherTheorems.DottedFoams

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {S U w S' U' w' : Set M} {S₄ U₄ w₄ : Set (ℝ × M)} {ι : Type} {δ : ι → ℝ × M}

section Cut

variable {A₃ : BifoldAtlas 3 I M S} {A₃' : BifoldAtlas 3 I M S'} {g₀ : BifoldMetric A₃}
  {π₀ : Perturbation A₃ U w} {g₁ : BifoldMetric A₃'} {π₁ : Perturbation A₃' U' w'}
  {X : CylinderCobordism g₀ π₀ g₁ π₁ S₄ U₄ w₄}

/-- **Dots may be left out:** the sections for the other dots cut down the moduli spaces. -/
theorem exists_dotCut_comp [Finite ι] {κ : Type} [Finite κ] (D : DotCut X δ) {e : κ → ι}
    (he : Function.Injective e) :
    ∃ D' : DotCut X (δ ∘ e), ∀ k, D'.dotSection k = D.dotSection (e k) := by
  refine ⟨⟨fun k => D.dotSection (e k), fun k => D.region_inner _,
    fun _ _ h => D.disjoint_region (he.ne h), fun T hT J hJ d h hd => ?_⟩, fun _ => rfl⟩
  obtain ⟨hr, N, hN⟩ := D.isTransverseAt T hT (e '' J) (by rintro _ ⟨k, hk, rfl⟩; exact hJ k hk)
    d (by rwa [ncard_image_of_injective J he]) hd
  refine ⟨hr, fun k => N (e k), fun v => ?_⟩
  obtain ⟨u, hu, h0, h'⟩ := hN (Function.extend e v 0)
  exact ⟨u, hu, h0, fun k hk => by simpa [he.extend_apply] using h' (e k) (mem_image_of_mem e hk)⟩

/-- **Dots may be left out.** -/
theorem nonempty_dotCut_comp [Finite ι] {κ : Type} [Finite κ] (D : DotCut X δ) {e : κ → ι}
    (he : Function.Injective e) : Nonempty (DotCut X (δ ∘ e)) :=
  (exists_dotCut_comp D he).nonempty

/-- Without dots the moduli spaces of dimension at most one are to be regular, and no more. -/
theorem nonempty_dotCut_iff [IsEmpty ι] : Nonempty (DotCut X δ) ↔ X.IsGoodUpTo 1 := by
  refine ⟨fun ⟨D⟩ T hT d hd h => (D.isTransverseAt T hT ∅ (fun _ h => h.elim) d ?_ h).1, fun hX =>
    ⟨⟨isEmptyElim, isEmptyElim, fun i => isEmptyElim i, fun T hT J _ d hd h => ?_⟩⟩⟩
  · simpa using hd
  · have hr : X.IsRegular T := hX T hT d (by simpa [Subsingleton.elim J ∅] using hd) h
    refine ⟨hr, isEmptyElim, fun _ => ?_⟩
    obtain ⟨u, hu, h0⟩ := hr 0 (GaugeAnalysis.WebCobordismIndex.zero_mem_obstructions X)
    exact ⟨u, hu, h0, fun i => isEmptyElim i⟩

end Cut

variable {a : FloerData I S U w} {b : FloerData I S' U' w'}
  {X : CylinderCobordism a.metric a.perturbation b.metric b.perturbation S₄ U₄ w₄} [IsEmpty ι]
  (D : DotCut X δ)

/-- **Without dots the map of chains is the one of the cobordism.** -/
theorem chainMap_eq : D.chainMap = X.chainMap := by
  refine congrArg (Finsupp.linearCombination (ZMod 2)) (funext fun x => finsum_congr fun y => ?_)
  have e : ∀ T : X.Triple,
      (∃ h : X.IsInstanton T, X.HasIndex T (Nat.card ι) ∧
        (∀ i, (D.dotSection i).Vanishes T.1) ∧
          Quot.mk _ ⟨T.2.1, h.1⟩ = x ∧ Quot.mk _ ⟨T.2.2, h.2.1⟩ = y) ↔
      ∃ h : X.IsInstanton T, X.HasIndex T 0 ∧
        Quot.mk _ ⟨T.2.1, h.1⟩ = x ∧ Quot.mk _ ⟨T.2.2, h.2.1⟩ = y := fun T => by
    simp
  exact congrArg (fun n : ℕ => Finsupp.single y (n : ZMod 2))
    (Nat.card_congr (Quot.congr (Equiv.subtypeEquivRight e) fun _ _ => Iff.rfl))

/-- **Without dots the map on homology is the one of the cobordism**, if the count is a chain
map. -/
theorem inducesMap_iff (h : X.chainMap ∘ₗ a.differential = b.differential ∘ₗ X.chainMap)
    {f : a.homology →ₗ[ZMod 2] b.homology} : D.InducesMap f ↔ X.InducesMap f := by
  rw [DotCut.inducesMap_iff_of_comm (by rwa [chainMap_eq]), chainMap_eq,
    CylinderCobordism.inducesMap_iff_of_comm (nonempty_dotCut_iff.1 ⟨D⟩) h]

end FurtherTheorems.DottedFoams
