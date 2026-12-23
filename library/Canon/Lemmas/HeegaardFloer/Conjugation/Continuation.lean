/-
Continuation moves under conjugation.
-/
import Canon.Lemmas.HeegaardFloer.Conjugation.ContinuationModuli
import Canon.Lemmas.HeegaardFloer.Conjugation.FamilyTransfer
import Canon.Lemmas.HeegaardFloer.Conjugation.Relabel
import Canon.Lemmas.HeegaardFloer.Conjugation.SphereFree
import Canon.Lemmas.HeegaardFloer.Conjugation.StripTransversality

/-!
# Conjugation carries continuation moves to continuation moves

When the data of nearly symmetric structures of a conjugate diagram are the images of those of
the diagram, the conjugate of a regular family over the strip in a neighbourhood of the complex
structure free of spheres is one of the same kind, between the conjugate paths, with the same
counts.  So at such conjugates the map of a continuation move is carried by `η` to the map of a
continuation move.

## Main results

* `HeegaardFloer.Conjugation.exists_stripFamily_carries`: conjugate regular families.
* `FloerAnalysis.exists_chainMove_continuation`: equivariance for continuation moves.
-/

open Set
open scoped Manifold ContDiff
open HeegaardFloer

noncomputable section

namespace HeegaardFloer
namespace Conjugation

open FloerAnalysis

variable {S S' : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S'] [Nonempty S'] {d d' : ℕ}
  {h : S ≃ₜ S'}

/-- The families with `K'_{s,t}` the conjugate of `K_{1-s,t}` correspond under conjugation. -/
theorem intertwinesConjugateFamily_conjFamily (hh : IsAntiBiholomorphic h)
    (K : StripFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)) :
    IntertwinesConjugateFamily (symDiffeomorph hh d) K (conjFamily hh K) := fun t s hs x v => by
  show symDeriv h x (K s t x v) =
    -(conjFamily hh K (1 - s) t (symHomeomorph h d x) (symDeriv h x v))
  have e := conjPath_symDeriv hh (fun r => K r t) (1 - s) x v
  rw [← conjFamily_time, sub_sub_cancel] at e
  exact ((congrArg Neg.neg e).trans (neg_neg _)).symm

/-- A path intertwined with the conjugate of another is the conjugate path on `[0, 1]`. -/
theorem eq_conjPath_of_intertwinesPaths (hh : IsAntiBiholomorphic h)
    {J : ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
    {J' : ℝ → ∀ x : SymmetricProductSpace S' d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
    (hJ : IntertwinesPaths h J fun r x => -J' (1 - r) x) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    J' r = conjPath hh J r := by
  obtain ⟨F, hF, hFJ⟩ := hJ
  obtain rfl : F = symHomeomorph h d := funext fun t => ((carries_iff_eq h t (F t)).1 (hF t)).symm
  funext y
  obtain ⟨x, rfl⟩ := (symHomeomorph h d).surjective y
  refine ContinuousLinearMap.ext fun u => ?_
  obtain ⟨v, rfl⟩ := surjective_symDeriv hh x u
  have e := hFJ (1 - r) ⟨by linarith [hr.2], by linarith [hr.1]⟩ x v
  simp only [sub_sub_cancel] at e
  refine Eq.trans ?_ (conjPath_symDeriv hh J r x v).symm
  exact (neg_neg _).symm.trans (congrArg Neg.neg e.symm)

omit [Nonempty S] [Nonempty S'] in
/-- Exchanged families of curves and corresponding data form conjugate triples. -/
theorem IsConjugateCurves.isConjugateTriple {a b : Fin d → Set S} {a' b' : Fin d → Set S'}
    (H : IsConjugateCurves h a b a' b') {B : Set S} {B' : Set S'} (hB : B' = h '' B)
    {V : Set (SymmetricProductSpace S d)} {V' : Set (SymmetricProductSpace S' d)}
    (hV : ∀ x x', Carries h x x' → (x' ∈ V' ↔ x ∈ V))
    {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}
    {g' : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S' => TangentSpace 𝓘(ℝ, ℂ) p}
    (hg : ∀ (x : S) (v w : ℂ),
      g'.inner (h x) (surfaceDeriv h x v) (surfaceDeriv h x w) = g.inner x v w) :
    IsConjugateTriple h a b B V g a' b' B' V' g' where
  anti := H.anti
  union_eq := by
    obtain ⟨σ, hσ⟩ := H.lower
    obtain ⟨τ, hτ⟩ := H.upper
    rw [image_iUnion]
    refine subset_antisymm (iUnion_subset fun k => union_subset ?_ ?_) (iUnion_subset fun k => ?_)
    · rw [hσ]
      exact subset_iUnion_of_subset (σ k) (image_mono subset_union_right)
    · rw [hτ]
      exact subset_iUnion_of_subset (τ k) (image_mono subset_union_left)
    · rw [image_union]
      refine union_subset (subset_iUnion_of_subset (τ.symm k) ?_)
        (subset_iUnion_of_subset (σ.symm k) ?_)
      · rw [hτ, τ.apply_symm_apply]
        exact subset_union_right
      · rw [hσ, σ.apply_symm_apply]
        exact subset_union_left
  torus_eq := by rw [image_union, H.image_upper, H.image_lower, union_comm]
  marked_eq := hB
  nearDiagonal_eq := by
    ext y
    obtain ⟨x, rfl⟩ := (symHomeomorph h d).surjective y
    rw [hV x _ ((carries_iff_eq h x _).2 rfl),
      (symHomeomorph h d).injective.mem_set_image]
  metric_eq := hg

/-- The conjugate of a regular family over the strip is regular for the exchanged curves. -/
theorem IsConjugateCurves.isRegularStripFamily_conjFamily {a b : Fin d → Set S}
    {a' b' : Fin d → Set S'} (H : IsConjugateCurves h a b a' b')
    {K : StripFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
    (hK : IsAlmostComplexFamily 𝓘(ℝ, Fin d → ℂ) K) (hreg : IsRegularStripFamily a b K) :
    IsRegularStripFamily a' b' (conjFamily H.anti K) := by
  have hK' := isAlmostComplexFamily_conjFamily H.anti hK
  have hint := intertwinesConjugateFamily_conjFamily H.anti K
  refine ⟨isTransverseStripFamily_of_intertwines hint hK hK' H.image_upper H.image_lower hreg.1,
    fun x' hx' y' hy' φ' hμ => ?_⟩
  obtain ⟨x, rfl⟩ := (symHomeomorph h d).surjective x'
  obtain ⟨y, rfl⟩ := (symHomeomorph h d).surjective y'
  obtain ⟨φ, rfl⟩ := (H.classEquiv x y).surjective φ'
  have hmem : ∀ q, symHomeomorph h d q ∈ torus a' ∩ torus b' → q ∈ torus a ∩ torus b :=
    fun q hq => by
      rw [← H.image_upper, ← H.image_lower] at hq
      exact ⟨(symHomeomorph h d).injective.mem_set_image.1 hq.2,
        (symHomeomorph h d).injective.mem_set_image.1 hq.1⟩
  have hfin := hreg.2 x (hmem x hx') y (hmem y hy') φ
    ((hasClassMaslovIndex_classEquiv_iff H φ 0).1 hμ)
  exact (hfin.image _).subset
    (image_continuationModuli hint hK hK' H.image_upper H.image_lower φ).ge

variable {a b : Fin d → Set S} {a' b' : Fin d' → Set S'} {B : Set S} {B' : Set S'}
  {V : Set (SymmetricProductSpace S d)} {V' : Set (SymmetricProductSpace S' d')}
  {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}
  {g' : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S' => TangentSpace 𝓘(ℝ, ℂ) p}

/-- A nearly symmetric path has a nearly symmetric conjugate for the image data. -/
theorem exists_conjugatePath (hd : d = d') (hh : IsAntiBiholomorphic h)
    (τ σ : Fin d' ≃ Fin d) (hτ : ∀ i, a' i = h '' b (τ i)) (hσ : ∀ i, b' i = h '' a (σ i))
    (hac : ∀ i, IsClosed (a i)) (hbc : ∀ i, IsClosed (b i))
    (had : Pairwise fun i j => Disjoint (a i) (a j))
    (hbd : Pairwise fun i j => Disjoint (b i) (b j)) (hB : B' = h '' B)
    (hV : ∀ x x', Carries h x x' → (x' ∈ V' ↔ x ∈ V))
    (hg : ∀ (x : S) (v w : ℂ),
      g'.inner (h x) (surfaceDeriv h x v) (surfaceDeriv h x w) = g.inner x v w)
    {J : ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
    (hJ : IsNearlySymmetricPathFor SymmetricProductSpace.mk V g J) :
    ∃ J' : ℝ → ∀ x : SymmetricProductSpace S' d',
        TangentSpace 𝓘(ℝ, Fin d' → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d' → ℂ) x,
      IsNearlySymmetricPathFor SymmetricProductSpace.mk V' g' J' ∧
        IntertwinesPaths h J fun r x => -J' (1 - r) x := by
  subst hd
  have H : IsConjugateCurves h a b a' b' := ⟨hh, ⟨τ, hτ⟩, ⟨σ, hσ⟩, hac, hbc, had, hbd⟩
  exact ⟨conjPath hh J, (H.isConjugateTriple hB hV hg).isNearlySymmetricPathFor_conjPath hJ,
    intertwinesPaths_conjPath hh J⟩

/-- **Conjugate regular families.**  For image data, a regular family in a neighbourhood of the
complex structure free of spheres has a conjugate one between the conjugate paths, with the same
counts. -/
theorem exists_stripFamily_carries (hd : d = d') (hh : IsAntiBiholomorphic h)
    (τ σ : Fin d' ≃ Fin d) (hτ : ∀ i, a' i = h '' b (τ i)) (hσ : ∀ i, b' i = h '' a (σ i))
    (hac : ∀ i, IsClosed (a i)) (hbc : ∀ i, IsClosed (b i))
    (had : Pairwise fun i j => Disjoint (a i) (a j))
    (hbd : Pairwise fun i j => Disjoint (b i) (b j)) (hB : B' = h '' B)
    (hV : ∀ x x', Carries h x x' → (x' ∈ V' ↔ x ∈ V))
    (hg : ∀ (x : S) (v w : ℂ),
      g'.inner (h x) (surfaceDeriv h x v) (surfaceDeriv h x w) = g.inner x v w)
    (z : S) {J₀ J₁ : ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
    {J₀' J₁' : ℝ → ∀ x : SymmetricProductSpace S' d',
      TangentSpace 𝓘(ℝ, Fin d' → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d' → ℂ) x}
    (h₀ : IntertwinesPaths h J₀ fun r x => -J₀' (1 - r) x)
    (h₁ : IntertwinesPaths h J₁ fun r x => -J₁' (1 - r) x)
    {U : Set (EndomorphismField 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))}
    (hU : GenericPaths.IsNeighbourhood SymmetricProductSpace.mk a b z
      {F | IsNearlySymmetric a b B V g F} U) {T : ℝ}
    {K : StripFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
    (hK : IsStripFamily a b B V g U J₀ J₁ T K) (hreg : IsRegularStripFamily a b K) :
    ∃ (U' : Set (EndomorphismField 𝓘(ℝ, Fin d' → ℂ) (SymmetricProductSpace S' d')))
      (K' : StripFamily 𝓘(ℝ, Fin d' → ℂ) (SymmetricProductSpace S' d')),
      GenericPaths.IsNeighbourhood SymmetricProductSpace.mk a' b' (h z)
          {F | IsNearlySymmetric a' b' B' V' g' F} U' ∧
        IsStripFamily a' b' B' V' g' U' J₀' J₁' T K' ∧ IsRegularStripFamily a' b' K' ∧
        ∀ x y x' y', Carries h x x' → Carries h y y' → ∀ n,
          continuationCount a' b' (h z) K' x' y' n = continuationCount a b z K x y n := by
  subst hd
  have H : IsConjugateCurves h a b a' b' := ⟨hh, ⟨τ, hτ⟩, ⟨σ, hσ⟩, hac, hbc, had, hbd⟩
  obtain ⟨U', hU', hUU'⟩ := (H.isConjugateTriple hB hV hg).exists_isNeighbourhood
    (by rw [← H.image_upper, ← H.image_lower, inter_comm,
      image_inter (symHomeomorph h d).injective]) hU
  obtain ⟨_, -, -, hK'⟩ := (H.isConjugateTriple hB hV hg).exists_isStripFamily_conjFamily
    (fun _ hr => eq_conjPath_of_intertwinesPaths hh h₀ hr)
    (fun _ hr => eq_conjPath_of_intertwinesPaths hh h₁ hr) isOpen_univ (mem_univ _)
    ⟨hK.1, fun s hs t => ⟨⟨(hK.2 s hs t).1.1, mem_univ _⟩, (hK.2 s hs t).2⟩⟩
  have hint := intertwinesConjugateFamily_conjFamily hh K
  refine ⟨U', conjFamily hh K, hU', ⟨hK'.1, fun s hs t => ⟨⟨(hK'.2 s hs t).1.1,
    hUU' _ (hK.2 (1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩ t).1.2⟩, (hK'.2 s hs t).2⟩⟩,
    H.isRegularStripFamily_conjFamily hK.1 hreg, ?_⟩
  intro x y x' y' hx hy n
  obtain rfl := (carries_iff_eq h x x').1 hx
  obtain rfl := (carries_iff_eq h y y').1 hy
  exact continuationCount_symHomeomorph H z hK.1 hK'.1 hint x y n

/-- For image data, a regular family of nearly symmetric structures has a conjugate one between
the conjugate paths, with the same counts. -/
theorem exists_stripFamily_univ_carries (hd : d = d') (hh : IsAntiBiholomorphic h)
    (τ σ : Fin d' ≃ Fin d) (hτ : ∀ i, a' i = h '' b (τ i)) (hσ : ∀ i, b' i = h '' a (σ i))
    (hac : ∀ i, IsClosed (a i)) (hbc : ∀ i, IsClosed (b i))
    (had : Pairwise fun i j => Disjoint (a i) (a j))
    (hbd : Pairwise fun i j => Disjoint (b i) (b j)) (hB : B' = h '' B)
    (hV : ∀ x x', Carries h x x' → (x' ∈ V' ↔ x ∈ V))
    (hg : ∀ (x : S) (v w : ℂ),
      g'.inner (h x) (surfaceDeriv h x v) (surfaceDeriv h x w) = g.inner x v w)
    (z : S) {J₀ J₁ : ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
    {J₀' J₁' : ℝ → ∀ x : SymmetricProductSpace S' d',
      TangentSpace 𝓘(ℝ, Fin d' → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d' → ℂ) x}
    (h₀ : IntertwinesPaths h J₀ fun r x => -J₀' (1 - r) x)
    (h₁ : IntertwinesPaths h J₁ fun r x => -J₁' (1 - r) x) {T : ℝ}
    {K : StripFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
    (hK : IsStripFamily a b B V g univ J₀ J₁ T K) (hreg : IsRegularStripFamily a b K) :
    ∃ K' : StripFamily 𝓘(ℝ, Fin d' → ℂ) (SymmetricProductSpace S' d'),
      IsStripFamily a' b' B' V' g' univ J₀' J₁' T K' ∧ IsRegularStripFamily a' b' K' ∧
        ∀ x y x' y', Carries h x x' → Carries h y y' → ∀ n,
          continuationCount a' b' (h z) K' x' y' n = continuationCount a b z K x y n := by
  subst hd
  have H : IsConjugateCurves h a b a' b' := ⟨hh, ⟨τ, hτ⟩, ⟨σ, hσ⟩, hac, hbc, had, hbd⟩
  obtain ⟨_, -, -, hK'⟩ := (H.isConjugateTriple hB hV hg).exists_isStripFamily_conjFamily
    (fun _ hr => eq_conjPath_of_intertwinesPaths hh h₀ hr)
    (fun _ hr => eq_conjPath_of_intertwinesPaths hh h₁ hr) isOpen_univ (mem_univ _) hK
  have hint := intertwinesConjugateFamily_conjFamily hh K
  refine ⟨conjFamily hh K, ⟨hK'.1, fun s hs t => ⟨⟨(hK'.2 s hs t).1.1, mem_univ _⟩,
    (hK'.2 s hs t).2⟩⟩, H.isRegularStripFamily_conjFamily hK.1 hreg, ?_⟩
  intro x y x' y' hx hy n
  obtain rfl := (carries_iff_eq h x x').1 hx
  obtain rfl := (carries_iff_eq h y y').1 hy
  exact continuationCount_symHomeomorph H z hK.1 hK'.1 hint x y n

end Conjugation

namespace IsConjugateDiagram

variable {M : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {D D' : AnalyticDiagram o} {h : D.Surface ≃ₜ D'.Surface}

/-- The circles of a diagram are closed and those of one family are disjoint. -/
theorem isClosed_and_disjoint (D : AnalyticDiagram o) :
    (∀ i, IsClosed ((range ∘ D.lower) i)) ∧ (∀ i, IsClosed ((range ∘ D.upper) i)) ∧
      (Pairwise fun i j => Disjoint ((range ∘ D.lower) i) ((range ∘ D.lower) j)) ∧
      Pairwise fun i j => Disjoint ((range ∘ D.upper) i) ((range ∘ D.upper) j) := by
  have hι := D.isDiagram.complexStructure.isEmbedding
  have hclosed : ∀ c : Circle → D.Surface, Continuous (D.inclusion ∘ c) →
      IsClosed (range c) := fun c hc => (isCompact_range (hι.continuous_iff.2 hc)).isClosed
  have hdisj : ∀ c c' : Circle → D.Surface,
      Disjoint (range (D.inclusion ∘ c)) (range (D.inclusion ∘ c')) →
        Disjoint (range c) (range c') := fun c c' hcc => by
    rw [range_comp, range_comp] at hcc
    exact (disjoint_image_iff hι.injective).1 hcc
  exact ⟨fun i => hclosed _ (D.isDiagram.lower_isSmoothEmbedding i).contMDiff.continuous,
    fun i => hclosed _ (D.isDiagram.upper_isSmoothEmbedding i).contMDiff.continuous,
    fun i j hij => hdisj _ _ (D.isDiagram.isPointed.lower_disjoint hij),
    fun i j hij => hdisj _ _ (D.isDiagram.isPointed.upper_disjoint hij)⟩

end IsConjugateDiagram
end HeegaardFloer

namespace FloerAnalysis

variable {X : BasedThreeManifold} {f : Flavour} {s : X.SpinClass}
  {n n₀ : FloerVertex X f s} {h : n.diagram.Surface ≃ₜ n₀.diagram.Surface}

/-- **Conjugation carries continuation moves to continuation moves.**  Let `n₀` be a conjugate of
`n` whose data are the images of those of `n`, and let the conjugates of the new path be paths of
the vertices.  Then there is a conjugate of the target of the move on the diagram of `n₀`, and
`η` carries the map of the move to that of a continuation move between the two conjugates. -/
theorem exists_chainMove_continuation (hs : SmoothEulerStructure.conj s = s)
    (hc : n.IsConjugate n₀ h) (hB : n₀.diagram.marked = h '' n.diagram.marked)
    (hV : ∀ x x', Carries h x x' → (x' ∈ n₀.diagram.nearDiagonal ↔ x ∈ n.diagram.nearDiagonal))
    (hg : ∀ (x : n.diagram.Surface) (v w : ℂ), n₀.diagram.metric.inner (h x)
      (Conjugation.surfaceDeriv h x v) (Conjugation.surfaceDeriv h x w) =
        n.diagram.metric.inner x v w)
    {J : n.diagram.StructurePath}
    {hP : J ∈ GenericPaths n.diagram}
    (hP₀ : ∀ J' : n₀.diagram.StructurePath, IsNearlySymmetricPathFor SymmetricProductSpace.mk
      n₀.diagram.nearDiagonal n₀.diagram.metric J' →
        IntertwinesPaths h J (fun r x => -J' (1 - r) x) → J' ∈ GenericPaths n₀.diagram)
    {φ : n.Chains →ₗ[ZMod 2]
      FloerVertex.Chains ({ n with path := J, mem_generic := hP } :
        FloerVertex X f s)}
    (hφ : (ElementaryMove.continuation n J hP).IsChainMap φ) :
    ∃ (m' : FloerVertex X f s) (k : n.diagram.Surface ≃ₜ m'.diagram.Surface)
      (ψ : n₀.Chains →ₗ[ZMod 2] m'.Chains),
      FloerVertex.IsConjugate
          ({ n with path := J, mem_generic := hP } : FloerVertex X f s)
          m' k ∧
        IsChainMoveComposite n₀ m' ψ ∧
          n.AreHomotopic m' (ψ ∘ₗ n.conjugationIso n₀ h)
            (FloerVertex.conjugationIso
              ({ n with path := J, mem_generic := hP } :
                FloerVertex X f s) m' k ∘ₗ φ) := by
  obtain ⟨U, hU, T, K, hK, hreg, hhom⟩ := hφ
  obtain ⟨τ, hτ⟩ := hc.1.exists_lower_equiv
  obtain ⟨σ, hσ⟩ := hc.1.exists_upper_equiv
  obtain ⟨hac, hbc, had, hbd⟩ := IsConjugateDiagram.isClosed_and_disjoint n.diagram
  have hd : n.diagram.genus + 1 - 1 = n₀.diagram.genus + 1 - 1 := by rw [hc.1.1]
  have hτ' : ∀ i, (range ∘ n₀.diagram.lower) i = h '' (range ∘ n.diagram.upper) (τ i) :=
    fun i => hc.1.range_eq_image (hτ i)
  have hσ' : ∀ i, (range ∘ n₀.diagram.upper) i = h '' (range ∘ n.diagram.lower) (σ i) :=
    fun i => hc.1.range_eq_image (hσ i)
  obtain ⟨J', hJ', hJJ'⟩ := Conjugation.exists_conjugatePath hd hc.1.isAntiBiholomorphic τ σ hτ'
    hσ' hac hbc had hbd hB hV hg hP.1
  let m' : FloerVertex X f s :=
    { n₀ with path := J', mem_generic := hP₀ J' hJ' hJJ' }
  obtain ⟨U', K', hU', hK', hreg', hcount⟩ := Conjugation.exists_stripFamily_carries hd
    hc.1.isAntiBiholomorphic τ σ hτ' hσ' hac hbc had hbd hB hV hg n.diagram.basepoint hc.2 hJJ'
    hU hK hreg
  rw [hc.1.2.2.2.2.2.2.2] at hcount hU'
  have hm : FloerVertex.IsConjugate
      ({ n with path := J, mem_generic := hP } : FloerVertex X f s)
      m' h := ⟨hc.1, hJJ'⟩
  have key := hc.homotopic_levelMap hm hs hs hs hs
    (c' := fun x y : n₀.diagram.spinGenerators s => continuationCount (range ∘ n₀.diagram.lower)
      (range ∘ n₀.diagram.upper) n₀.diagram.basepoint K' x.1.1 y.1.1)
    (fun x y x' y' hx hy i => hcount _ _ _ _ hx hy i) hhom
  exact ⟨m', h, _, hm, .move (.continuation n₀ J' (hP₀ J' hJ' hJJ')) _
    ⟨U', hU', T, K', hK', hreg', key.1⟩, key.2⟩

end FloerAnalysis
