/-
Collared framings in the section are the framings of curve systems with collared rectangles.
-/
import Canon.Lemmas.Skein.Fibred.SmoothlyFibred
import Canon.Lemmas.Skein.RelFibred.CollaredFraming
import Canon.Lemmas.Skein.RelFibred.SectionShadow
import Canon.Lemmas.Skein.RelFibred.Span.SectionFraming
import Canon.Lemmas.Surface.SmoothRelMulticurveComponents

/-!
# Collared framings in the section

Let `p : W → F` be a smoothly fibred map of an oriented three-manifold to a surface with
boundary, with a smooth section `s`, and let the framed points `ξ` be in standard position.  A
collared framing in the section of `C` (`Skein.RelFibred.IsSectionFraming`) is a framing of the
copy `s '' C` of a smooth relative multicurve `C` in the sense of
`Skein.Directed.IsRelFramingOf` whose rectangles are, near their ends, the collar bands at the
framed points.  Both directions hold for all inputs.

The condition on the ends does not matter for the skein module: over an `I`-bundle every framing
of the copy of a smooth relative multicurve has the class of a collared framing in the section of
an isotopic multicurve.

## Main results

* `Published2.Links.RelativeSkein.isSectionFraming_iff`: the equivalence.
* `Published2.Links.RelativeSkein.exists_isSectionFraming`: every framing has the class of a
  collared one.
-/

open scoped Manifold ContDiff Topology
open Set Skein Skein.Fibred Skein.RelFibred

namespace Published2.Links.RelativeSkein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [T2Space W] [ChartedSpace H W]
  [IsManifold I ∞ W] {F : Type*} [TopologicalSpace F] [T2Space F]
  [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F]
  {o : Manifold.Orientation I W} {p : W → F} {s : F → W} {k : ℕ}
  {ξ : Fin k → ℝ → W} {χ : Fin k → OpenPartialHomeomorph F (EuclideanHalfSpace 2)}
  {n m : ℕ} {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W} {δ : ℝ}

omit [T2Space F] [IsManifold (𝓡∂ 2) ∞ F] in
/-- A point of a collar band at a framed point lies on one of the collared rectangles, at the
same distance from the centre line. -/
theorem exists_eq_collarBand (h : IsRelLinkParam I univ ξ b a) (hcol : IsCollared s χ δ a)
    (hps : ∀ y, p (s y) = y) (hst : IsStandardEnds s ξ χ) (i : Fin k) {τ t : ℝ}
    (hτ : τ ∈ Icc 0 δ) (ht : |t| ≤ 1) :
    ∃ j, ∃ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, |q.2| = |t| ∧
      a j q = collarBand s (χ i) (τ, t) := by
  have hba := h.isRelBandGerm hst hcol
  obtain ⟨hδ, hδ', hc⟩ := hcol
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h00 : (0 : ℝ) ∈ Icc (0 : ℝ) δ := ⟨le_rfl, hδ.le⟩
  have ht' : t ∈ Icc (-1 : ℝ) 1 := abs_le.1 ht
  have ht'' : -t ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [ht'.2], by linarith [ht'.1]⟩
  obtain ⟨j, hj⟩ := hba.surjective i
  obtain ⟨i₁, i₂, hii⟩ := hc j
  have hchart : ∀ i', collarBand s (χ i') (0, 0) = collarBand s (χ i) (0, 0) → i' = i := by
    intro i' hi'
    have h1 := congrArg p hi'
    rw [proj_collarBand hps, proj_collarBand hps] at h1
    exact hst.eq_of_mem_source (hst.symm_halfPoint_mem_source i' zero_le_one (by simp))
      (h1 ▸ hst.symm_halfPoint_mem_source i zero_le_one (by simp))
  rcases hj with hj | hj
  · have h1 := (hii 0 h00 0 h0).1
    rw [neg_zero] at h1
    obtain rfl := hchart i₁ (h1.symm.trans hj)
    refine ⟨j, (τ, -t), ⟨⟨hτ.1, by linarith [hτ.2]⟩, ht''⟩, abs_neg t, ?_⟩
    rw [(hii τ hτ (-t) ht'').1, neg_neg]
  · have h1 := (hii 0 h00 0 h0).2
    rw [sub_zero] at h1
    obtain rfl := hchart i₂ (h1.symm.trans hj)
    exact ⟨j, (1 - τ, t), ⟨⟨by linarith [hτ.2], by linarith [hτ.1]⟩, ht'⟩, rfl,
      (hii τ hτ t ht').2⟩

omit [T2Space F] [IsManifold (𝓡∂ 2) ∞ F] in
/-- If the centre lines of a relative framed link with collared rectangles lie in the section,
then over the zone of the collars there are only the centre lines of the collars. -/
theorem isClean_of_section (h : IsRelLinkParam I univ ξ b a) (hcol : IsCollared s χ δ a)
    (hps : ∀ y, p (s y) = y) (hst : IsStandardEnds s ξ χ)
    (hsec : ∀ x ∈ relCoreSet b a, s (p x) = x) : IsClean p s χ δ b a := by
  intro x σ hσ hz
  have hmem : relGerm b a x (σ, 0) ∈ relCoreSet b a := mem_relCoreSet_iff.2 ⟨x, σ, hσ, rfl⟩
  obtain ⟨i, τ, hτ, t, ht, e⟩ := exists_of_mem_zone hz
  have hx : relGerm b a x (σ, 0) = collarBand s (χ i) (τ, t) := by
    rw [← hsec _ hmem, e]
    rfl
  obtain ⟨j, q, hq, hqt, hjq⟩ := exists_eq_collarBand h hcol hps hst i hτ ht
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  refine ⟨i, τ, hτ, ?_⟩
  have ht0 : t = 0 := by
    induction x using Fin.addCases with
    | left i' =>
      rw [relGerm_castAdd] at hx
      exact absurd (hx.trans hjq.symm) (h.2.2.2.2.2.1 i' j σ 0 (by simp) q hq)
    | right j' =>
      rw [relGerm_natAdd] at hx
      rw [window_eq_Icc (relPer_natAdd j')] at hσ
      have h1 := (h.2.2.2.2.1 j' j (σ, 0) ⟨hσ, h0⟩ q hq (hx.trans hjq.symm)).2
      rw [← h1] at hqt
      exact abs_eq_zero.1 (hqt.symm.trans abs_zero)
  rw [hx, ht0]

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- The shadow of a closed centre line in the section is a connected component of the shadow of
all centre lines. -/
theorem connectedComponentIn_shadow (h : IsRelLinkParam I univ ξ b a)
    (hps : IsSectioned I (𝓡∂ 2) p s) (hsec : ∀ x ∈ relCoreSet b a, s (p x) = x) (i : Fin n) :
    connectedComponentIn (p '' relCoreSet b a) (p (b i (0, 0))) =
      range fun σ => p (b i (σ, 0)) := by
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hinj : InjOn p (relCoreSet b a) := fun x hx x' hx' hxx => by
    rw [← hsec x hx, ← hsec x' hx', hxx]
  have hb : ∀ i σ, b i (σ, 0) ∈ relCoreSet b a := fun i σ => Or.inl ⟨i, σ, rfl⟩
  have ha : ∀ j, ∀ σ ∈ Icc (0 : ℝ) 1, a j (σ, 0) ∈ relCoreSet b a := fun j σ hσ =>
    Or.inr ⟨j, σ, hσ.1, hσ.2, rfl⟩
  -- the shadows of the centre lines as one family
  set K : Fin n ⊕ Fin m → Set F :=
    Sum.elim (fun i => range fun σ => p (b i (σ, 0))) fun j => (fun σ => p (a j (σ, 0))) '' Icc 0 1
    with hK
  have hKU : p '' relCoreSet b a = ⋃ k, K k := by
    rw [iUnion_sum]
    ext y
    simp only [hK, mem_image, mem_union, mem_iUnion, Sum.elim_inl, Sum.elim_inr, mem_range]
    constructor
    · rintro ⟨x, ⟨i, σ, rfl⟩ | ⟨j, σ, h0, h1, rfl⟩, rfl⟩
      · exact Or.inl ⟨i, σ, rfl⟩
      · exact Or.inr ⟨j, σ, ⟨h0, h1⟩, rfl⟩
    · rintro (⟨i, σ, rfl⟩ | ⟨j, σ, hσ, rfl⟩)
      · exact ⟨_, hb i σ, rfl⟩
      · exact ⟨_, ha j σ hσ, rfl⟩
  have hbc : ∀ i, Continuous fun σ : ℝ => p (b i (σ, 0)) := fun i =>
    hps.contMDiff_proj.continuous.comp ((h.1.1 i).continuous.comp
      (continuous_id.prodMk continuous_const))
  have hac : ∀ j, ContinuousOn (fun σ : ℝ => p (a j (σ, 0))) (Icc 0 1) := fun j =>
    hps.contMDiff_proj.continuous.comp_continuousOn ((h.2.2.1 j).continuousOn.comp
      (continuous_id.prodMk continuous_const).continuousOn fun σ hσ => ⟨hσ, h0⟩)
  have hper : ∀ i, (range fun σ : ℝ => p (b i (σ, 0))) =
      (fun σ : ℝ => p (b i (σ, 0))) '' Icc 0 1 := fun i => by
    have h1 : Function.Periodic (fun σ : ℝ => p (b i (σ, 0))) 1 := fun σ =>
      congrArg p (h.1.2.1 i σ 0)
    rw [← h1.image_Icc one_pos 0, zero_add]
  have hKcl : ∀ k, IsClosed (K k) := by
    rintro (i | j)
    · simp only [hK, Sum.elim_inl]
      rw [hper]
      exact (isCompact_Icc.image_of_continuousOn (hbc i).continuousOn).isClosed
    · exact (isCompact_Icc.image_of_continuousOn (hac j)).isClosed
  have hKcon : ∀ k, IsPreconnected (K k) := by
    rintro (i | j)
    · exact isPreconnected_range (hbc i)
    · exact isPreconnected_Icc.image _ (hac j)
  have hKdis : Pairwise (Function.onFun Disjoint K) := by
    have hbb : ∀ i i', i ≠ i' → Disjoint (K (Sum.inl i)) (K (Sum.inl i')) := by
      intro i i' hne
      rw [Set.disjoint_left]
      rintro _ ⟨σ, rfl⟩ ⟨σ', hσ'⟩
      exact hne (h.1.2.2.2.1 i i' σ 0 σ' 0 (by simp) (by simp)
        (hinj (hb i σ) (hb i' σ') hσ'.symm)).1
    have haa : ∀ j j', j ≠ j' → Disjoint (K (Sum.inr j)) (K (Sum.inr j')) := by
      intro j j' hne
      rw [Set.disjoint_left]
      rintro _ ⟨σ, hσ, rfl⟩ ⟨σ', hσ', h1⟩
      exact hne (h.2.2.2.2.1 j j' (σ, 0) ⟨hσ, h0⟩ (σ', 0) ⟨hσ', h0⟩
        (hinj (ha j σ hσ) (ha j' σ' hσ') h1.symm)).1
    have hab : ∀ i j, Disjoint (K (Sum.inl i)) (K (Sum.inr j)) := by
      intro i j
      rw [Set.disjoint_left]
      rintro _ ⟨σ, rfl⟩ ⟨σ', hσ', h1⟩
      exact h.2.2.2.2.2.1 i j σ 0 (by simp) (σ', 0) ⟨hσ', h0⟩
        (hinj (hb i σ) (ha j σ' hσ') h1.symm)
    rintro (i | j) (i' | j') hne
    · exact hbb i i' fun h => hne (by rw [h])
    · exact hab i j'
    · exact (hab i' j).symm
    · exact haa j j' fun h => hne (by rw [h])
  rw [hKU]
  exact Surface.connectedComponentIn_iUnion_of_mem hKcon hKcl hKdis (i := Sum.inl i) ⟨0, rfl⟩

/-- **Collared framings in the section.**  A subset `L` is a collared framing in the section of
the curve system `C` exactly when `C` is a smooth relative multicurve, with end points under the
centres of the framed points, and `L` has a parametrisation whose centre lines form the copy
`s '' C`, as for a framing of `s '' C` (`Skein.Directed.IsRelFramingOf`), and whose rectangles
are collar bands near their ends. -/
theorem isSectionFraming_iff (hp : IsSmoothlyFibred o p) (hps : IsSectioned I (𝓡∂ 2) p s)
    (hst : IsStandardEnds s ξ χ) {C : Set F} {L : Set W} :
    IsSectionFraming o p s ξ χ C L ↔
      Surface.IsSmoothRelMulticurve {x : F | ∃ i, s x = ξ i 0} C ∧
      ∃ (n m : ℕ) (b : Fin n → ℝ × ℝ → W) (a : Fin m → ℝ × ℝ → W),
        IsRelLinkParam I univ ξ b a ∧ L = bandSet b ∪ arcSet a ∧
        s '' C = {x | (∃ i σ, b i (σ, 0) = x) ∨ ∃ j σ, 0 ≤ σ ∧ σ ≤ 1 ∧ a j (σ, 0) = x} ∧
        ∃ δ, IsCollared s χ δ a := by
  constructor
  · intro h
    refine ⟨(h.isSmoothRelMulticurve_and_isRelFramingOf hp hps hst).1, ?_⟩
    obtain ⟨δ, n, m, b, a, hg, hsec, -, rfl, rfl⟩ := h
    refine ⟨n, m, b, a, hg.isRelLinkParam, rfl, ?_, δ, hg.isCollared⟩
    rw [image_image]
    exact (image_congr hsec).trans (image_id _)
  · rintro ⟨hC, n, m, b, a, h, rfl, hcore, δ, hcol⟩
    replace hcore : s '' C = relCoreSet b a := hcore
    have hsec : ∀ x ∈ relCoreSet b a, s (p x) = x := by
      rw [← hcore]
      rintro _ ⟨y, -, rfl⟩
      rw [hps.proj_section]
    have hCe : C = p '' relCoreSet b a := by
      rw [← hcore, image_image]
      exact ((image_congr fun y _ => hps.proj_section y).trans (image_id _)).symm
    have hinj : InjOn p (relCoreSet b a) := fun x hx x' hx' hxx => by
      rw [← hsec x hx, ← hsec x' hx', hxx]
    have hba := h.isRelBandGerm hst hcol
    refine ⟨δ, n, m, b, a, ⟨h, hcol, isClean_of_section h hcol hps.proj_section hst hsec,
      hba.isRegularOverOn_of_section hps hst hsec, ?_⟩, hsec, fun i => ?_, hCe, rfl⟩
    · rw [shadowCrossings_eq_empty_iff.2 hinj]
      exact finite_empty
    · rw [← connectedComponentIn_shadow h hps hsec i, ← hCe]
      refine hC.not_boundsSmoothDisk_connectedComponentIn ?_
      rw [hCe]
      exact ⟨_, Or.inl ⟨i, 0, rfl⟩, rfl⟩

/-- **Every framing has the class of a collared one.**  Over an `I`-bundle with framed points in
standard position let `L` be a framing of the copy `s '' C` of a smooth relative multicurve `C`.
Then the class of `L` in the relative skein module is the class of a collared framing in the
section of a multicurve which is isotopic to `C` relative to the boundary. -/
theorem exists_isSectionFraming (hI : Module.finrank ℝ E = 3)
    (hE : Manifold.IsIBundleWithZeroSection I (𝓡∂ 2) p s) (hξ : IsFramedPoints I univ ξ)
    (hst : IsStandardEnds s ξ χ)
    (hsrc : ∀ i, ∃ x₀ : W, s '' (χ i).source ⊆ (chartAt H x₀).source)
    (o : Manifold.Orientation I W) (R : Type*) [CommRing R] (A : Rˣ) {C : Set F} {L : Set W}
    (hC : Surface.IsSmoothRelMulticurve {x : F | ∃ i, s x = ξ i 0} C)
    (hL : Directed.IsRelFramingOf I univ ξ L (s '' C)) :
    ∃ C' L', Surface.SmoothIsotopicRelBoundary C C' ∧ IsSectionFraming o p s ξ χ C' L' ∧
      Directed.RelSkeinModule.mk o univ ξ R A L = Directed.RelSkeinModule.mk o univ ξ R A L' := by
  obtain ⟨C', δ, n, m, b, a, hiso, h, hcol, hcore, hmk⟩ :=
    exists_collared_framing hE hξ hst hsrc o R A hC hL
  exact ⟨C', bandSet b ∪ arcSet a, hiso,
    (isSectionFraming_iff (isSmoothlyFibred_of_isIBundleWithZeroSection hI hE o) hE.isSectioned
      hst).2 ⟨hiso.isSmoothRelMulticurve hC, n, m, b, a, h, rfl, hcore, δ, hcol⟩, hmk⟩

end Published2.Links.RelativeSkein
