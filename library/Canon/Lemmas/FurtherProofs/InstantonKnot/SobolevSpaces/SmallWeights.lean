/-
Transport on weighted Sobolev spaces does not depend on the weight.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Realisation
import Canon.Lemmas.InstantonFloer.Admissible.SlowSections
import Canon.Lemmas.InstantonFloer.TransportCompose
import Canon.Lemmas.FurtherProofs.InstantonKnot.SobolevSpaces.Spaces
import Canon.Lemmas.Topology.FineSubdivision

/-!
# Transport for all small weights

The orientation operators over a cylinder act on Sobolev spaces with a small exponential weight.
Along a family of operators there is a chain of framings with compact support.  These frame the
operators for all small weights, with the same relative signs, so transport along the family gives
the same sign for all small weights.

## Main definition

* `FurtherProofs.InstantonKnot.Official.IsSmallWeight`: weights with the framings and the relative
  signs of smooth sections.

## Main result

* `FurtherProofs.InstantonKnot.Official.isTransportSign_of_frequently`: transport for all small
  weights.
-/

open scoped ContDiff Topology
open Set Filter InstantonWeb InstantonFloer.Admissible
open FloerAnalysis.Orientation (Realisation)
open SingularInstanton (Border TransportSign relSign)
open ContinuousLinearMap (IsFredholm)

noncomputable section

namespace FurtherProofs.InstantonKnot.Official

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [CompactSpace M] [ChartedSpace H M] {S : Set M}
  {A : BifoldAtlas 3 I M S} {P : BifoldBundle A} {W E : Type*} [NormedAddCommGroup W]
  [NormedSpace ℝ W] [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*}
  {D : X → FramePairPath A → FramePairPath A}

/-- On the Sobolev spaces with the weight `exp (δ t)` the operators `D x` are the Fredholm operators
`L x`.  They have the framings and the relative signs which they have on smooth sections. -/
structure IsSmallWeight {δ : ℝ}
    (R : Realisation (sobolevSubmodule P δ 1) (sobolevSubmodule P δ 0) (classForms A) W E)
    (L : X → W →L[ℝ] E) (D : X → FramePairPath A → FramePairPath A) : Prop where
  realises (x : X) : IsFredholm (L x) ∧ R.Realises (extend P δ (D x)) (L x)
  isFraming_iff (x : X) {b : Border (FramePairPath A) (FramePairPath A)} : IsTestBorder P b →
    ((classBorder b).IsFraming (extend P δ (D x)) (sobolevSpace P δ 1) (sobolevSpace P δ 0)
        (classForms A) ↔
      b.IsFraming (D x) (weightedSections P) (weightedSections P) (testForms A))
  relSign_eq (x : X) {b c : Border (FramePairPath A) (FramePairPath A)} :
    IsTestBorder P b → IsTestBorder P c →
      relSign (extend P δ (D x)) (sobolevSpace P δ 1) (sobolevSpace P δ 0) (classForms A)
          (classBorder b) (classBorder c) =
        relSign (D x) (weightedSections P) (weightedSections P) (testForms A) b c

variable [CompleteSpace W] [CompleteSpace E] {p : ℝ → X}
  {b c : Border (FramePairPath A) (FramePairPath A)}

/-- Transport along a chain of borders which frame smooth sections. -/
private theorem IsSmallWeight.transportSign {δ : ℝ}
    {R : Realisation (sobolevSubmodule P δ 1) (sobolevSubmodule P δ 0) (classForms A) W E}
    {L : X → W →L[ℝ] E} (h : IsSmallWeight R L D) (hp : Continuous fun x => L (p x))
    (hb : IsTestBorder P b) (hc : IsTestBorder P c) {N : ℕ} {r : Fin (N + 2) → ℝ}
    {f : Fin (N + 1) → Border (FramePairPath A) (FramePairPath A)} (h0 : r 0 = 0)
    (h1 : r (Fin.last (N + 1)) = 1) (hr : StrictMono r)
    (hf : ∀ i, ∀ t ∈ Icc (r i.castSucc) (r i.succ), IsTestBorder P (f i) ∧ (f i).IsFraming
      (D (p t)) (weightedSections P) (weightedSections P) (testForms A)) :
    TransportSign (fun x => extend P δ (D (p x))) (sobolevSpace P δ 1) (sobolevSpace P δ 0)
      (classForms A) (classBorder b) (classBorder c)
      (relSign (D (p 0)) (weightedSections P) (weightedSections P) (testForms A) b (f 0) *
        (∏ i : Fin N, relSign (D (p (r i.succ.castSucc))) (weightedSections P)
          (weightedSections P) (testForms A) (f i.castSucc) (f i.succ)) *
        relSign (D (p 1)) (weightedSections P) (weightedSections P) (testForms A)
          (f (Fin.last N)) c) := by
  have hle (i : Fin (N + 1)) : r i.castSucc ≤ r i.succ := hr.monotone i.castSucc_lt_succ.le
  have hf' (i : Fin (N + 1)) : IsTestBorder P (f i) := (hf i _ (left_mem_Icc.2 (hle i))).1
  have hfr (i : Fin (N + 1)) (t : ℝ) (ht : t ∈ Icc (r i.castSucc) (r i.succ)) :=
    (h.isFraming_iff (p t) (hf' i)).2 (hf i t ht).2
  refine ⟨fun t _ => R.isLinearOn (h.realises _).2, N, r, fun i => classBorder (f i), h0, h1, hr,
    hfr, fun i w hw y => ?_, ?_⟩
  · exact R.continuousOn_solve (fun t _ => (h.realises (p t)).2) (fun t _ => (h.realises (p t)).1)
      hp.continuousOn (hfr i) w hw y
  · rw [h.relSign_eq _ hb (hf' 0), h.relSign_eq _ (hf' _) hc,
      Finset.prod_congr rfl fun i _ => h.relSign_eq _ (hf' i.castSucc) (hf' i.succ)]

variable {R : ∀ δ, Realisation (sobolevSubmodule P δ 1) (sobolevSubmodule P δ 0) (classForms A) W E}
  {L : ℝ → X → W →L[ℝ] E} (h : ∀ᶠ δ in 𝓝[>] (0 : ℝ), IsSmallWeight (R δ) (L δ) D)
  (hD : ∀ x, ∃ b, IsFraming P (D x) b)

include h hD

/-- Transport for one small weight is transport for all of them. -/
private theorem eventually_transportSign_of_transportSign : ∀ᶠ δ₀ in 𝓝[>] (0 : ℝ),
    ∀ δ ∈ Ioc 0 δ₀, ∀ δ' ∈ Ioc 0 δ₀, ∀ {p : ℝ → X}, (∀ δ, Continuous fun x => L δ (p x)) →
      ∀ {b c : Border (FramePairPath A) (FramePairPath A)}, IsTestBorder P b → IsTestBorder P c →
        ∀ s, TransportSign (fun x => extend P δ (D (p x))) (sobolevSpace P δ 1)
          (sobolevSpace P δ 0) (classForms A) (classBorder b) (classBorder c) s →
        TransportSign (fun x => extend P δ' (D (p x))) (sobolevSpace P δ' 1)
          (sobolevSpace P δ' 0) (classForms A) (classBorder b) (classBorder c) s := by
  obtain ⟨u, hu, h1⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h
  filter_upwards [Ioo_mem_nhdsGT hu] with δ₀ h₀ δ hδ δ' hδ' p hp b c hb hc s hs
  have h2 {ε : ℝ} (hε : ε ∈ Ioc 0 δ₀) : IsSmallWeight (R ε) (L ε) D :=
    h1 ⟨hε.1, hε.2.trans_lt h₀.2⟩
  obtain ⟨N, r, f, h3, h4, h5, h6⟩ := exists_strictMono_forall_mem_Icc_of_eventually
    (S := fun f t => IsTestBorder P f ∧
      f.IsFraming (D (p t)) (weightedSections P) (weightedSections P) (testForms A))
        fun t ht => by
    obtain ⟨f, hf, hf'⟩ := hD (p t)
    obtain ⟨ε, hf', hε⟩ := (hf'.and h).exists
    refine ⟨f, ((R δ).eventually_isFraming (fun s _ => ((h2 hδ).realises (p s)).2)
      (fun s _ => ((h2 hδ).realises (p s)).1) (hp δ).continuousOn ht
      (((h2 hδ).isFraming_iff _ hf).2 ((hε.isFraming_iff _ hf).1 hf'))).mono fun s hs =>
        ⟨hf, ((h2 hδ).isFraming_iff _ hf).1 hs⟩⟩
  rw [hs.eq_sign ((h2 hδ).transportSign (hp δ) hb hc h3 h4 h5 h6)]
  exact (h2 hδ').transportSign (hp δ') hb hc h3 h4 h5 h6

/-- **Transport does not depend on the weight**: what holds for arbitrarily small weights holds for
all small weights. -/
theorem isTransportSign_of_frequently {p : ℝ → ℝ → X} (hp : ∀ δ T, Continuous fun x => L δ (p T x))
    {b c : ℝ → Border (FramePairPath A) (FramePairPath A)} (hb : ∀ T, IsTestBorder P (b T))
    (hc : ∀ T, IsTestBorder P (c T)) {s : ℤ}
    (hs : ∃ᶠ δ in 𝓝[>] (0 : ℝ), ∀ᶠ T in atTop, TransportSign (fun x => extend P δ (D (p T x)))
      (sobolevSpace P δ 1) (sobolevSpace P δ 0) (classForms A) (classBorder (b T))
        (classBorder (c T)) s) :
    IsTransportSign P (fun T x => D (p T x)) b c s := by
  obtain ⟨δ₀, h1, hδ₀⟩ :=
    ((eventually_transportSign_of_transportSign h hD).and self_mem_nhdsWithin).exists
  obtain ⟨δ, hs, hδ⟩ := (hs.and_eventually (Ioc_mem_nhdsGT hδ₀)).exists
  filter_upwards [Ioc_mem_nhdsGT hδ₀] with δ' hδ'
  exact hs.mono fun T => h1 δ hδ δ' hδ' (fun δ => hp δ T) (hb T) (hc T) s

end FurtherProofs.InstantonKnot.Official
