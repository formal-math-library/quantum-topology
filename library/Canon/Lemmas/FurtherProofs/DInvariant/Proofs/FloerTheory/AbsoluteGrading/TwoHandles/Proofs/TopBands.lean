import Canon.Lemmas.FloerTheory.AbsoluteGrading.DiagramSystems
import Canon.Lemmas.FloerTheory.AbsoluteGrading.TwoHandles.Proofs.SubordinateValue
import Canon.Lemmas.FloerTheory.AbsoluteGrading.TwoHandles.Proofs.TranslateFunction
import Canon.Lemmas.FloerTheory.AbsoluteGrading.TwoHandles.Proofs.TranslateNormalForm
import Canon.Lemmas.FloerTheory.MirrorDegree.Proofs.Reparametrisation
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.TwoHandles.Proofs.TranslateTorsion

/-!
# Bands of translates

In subordinate position each circle that is no meridian is carried onto its partner by an isotopy
off the basepoint and the other circles.  At a generator with torsion the function swept by the
isotopy takes both values one and minus one next to a crossing, so the partner is the wave of a
band about the circle: the pair is in normal form.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.exists_unit_hasCircleJump`: unit jumps on
  another parametrisation.
* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.exists_bands_of_isTorsionAt`: the bands. -/

open scoped Manifold ContDiff Topology

open Set Function HeegaardFloer FloerAnalysis

open FloerAnalysis.Isotopy (IsBand isDiagramFamily_lower isDiagramFamily_upper)

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading

open _root_.FloerTheory _root_.FloerTheory.AbsoluteGrading

/-- A unit jump across a circle is a unit jump across every circle with the same points. -/
theorem exists_unit_hasCircleJump {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] {P : S → ℤ} {others : Set S} {γ γ' : Circle → S}
    (hγ : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ γ)
    (hγ' : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ γ') (hr : range γ' = range γ) {k : ℤ}
    (hk : k.natAbs = 1) (h : HasCircleJump P others γ k) :
    ∃ k' : ℤ, k'.natAbs = 1 ∧ HasCircleJump P others γ' k' := by
  obtain ⟨ε, hε, hv⟩ := MirrorDegree.exists_sign_velocity hγ hγ' hr
  refine ⟨ε * k, ?_, fun s hs => ?_⟩
  · rw [Int.natAbs_mul, hk, mul_one]
    cases ε
    exacts [absurd rfl hε, rfl, rfl]
  · obtain ⟨t, r, hst, hr', hvs⟩ := hv s
    rw [hst] at hs
    have hr0 : r ≠ 0 := fun h0 => hε (by rw [← hr', h0, sign_zero])
    rw [hst, hvs, ← hr']
    exact MirrorDegree.eventually_sides_smul hr0 (h t hs)

/-- **The normal form at a generator with torsion.**  Two systems in subordinate position have a
numbering in which the meridians meet their partners once and every other circle has a band off
the basepoint and the other circles in which its partner is the wave. -/
theorem exists_bands_of_isTorsionAt {B : PointedDiagram} (hk : B.k = 1) (m : Fin B.k) {n : ℕ}
    (hs : HasSubordinatePosition B.lower B.upper (B.w m) n) {θ : B.Generator}
    (ht : IsTorsionAt B θ) :
    ∃ (σ : Equiv.Perm (Fin B.d)) (L : Finset (Fin B.d)), L.card = n ∧
      (∀ i j, j ≠ σ i → Disjoint (range (B.lower i)) (range (B.upper j))) ∧
      (∀ i ∈ L, (range (B.lower i) ∩ range (B.upper (σ i))).ncard = 1) ∧
      ∀ i ∉ L, ∃ G : ℝ × ℝ → B.Surface, IsBand G ∧
        (∀ p : ℝ × ℝ, |p.2| < 1 →
          G p ∉ range B.w ∪ (otherCircles B.lower ∅ i ∪ otherCircles B.upper ∅ (σ i))) ∧
        range (B.lower i) = (range fun s => G (s, 0)) ∧
        range (B.upper (σ i)) = range fun s => G (s, Isotopy.lensHeight s) := by
  have : Subsingleton (Fin B.k) := by rw [hk]; infer_instance
  have : CompactSpace B.Surface := B.isOfType.compactSpace
  have : ConnectedSpace B.Surface := B.isOfType.connectedSpace
  have hdg : B.genus = B.d := by
    have := B.d_add_one
    omega
  have hb := isAttachingFamily_of_isDiagramFamily hk (isDiagramFamily_lower B) m
  have hc := isAttachingFamily_of_isDiagramFamily hk (isDiagramFamily_upper B) m
  have htr : IsTransversePair B.lower B.upper := fun i j s t e => by
    have h := sign_ne_zero.2 (B.transverse i j s t e)
    unfold crossingSign
    revert h
    generalize SignType.sign ((starRingEnd ℂ) (velocity (B.lower i) s) *
      velocity (B.upper j) t).im = σ
    cases σ <;> decide
  obtain ⟨σ, M, hM, hne, hone, htwo⟩ := exists_ambientIsotopy_translate hb hc hs
  refine ⟨σ, M, hM, hne, hone, fun i hi => ?_⟩
  obtain ⟨hcard, K, hK, hzK, hKb, hKc, A, hA⟩ := htwo i hi
  set W : Set B.Surface :=
    insert (B.w m) (otherCircles B.lower ∅ i ∪ otherCircles B.upper ∅ (σ i)) with hWdef
  have hcb : ∀ l, l ≠ i → Disjoint (range (B.lower l)) (range (B.upper (σ i))) := fun l hl =>
    hne l _ fun e => hl (σ.injective e).symm
  have hmemb : ∀ {l}, l ≠ i → range (B.lower l) ⊆ W := fun {l} hl x hx =>
    mem_insert_of_mem _ (Or.inl (Or.inr (mem_biUnion (x := l) hl hx)))
  have hclosed : ∀ {g : Fin B.d → Circle → B.Surface}, IsAttachingFamily g (B.w m) → ∀ k,
      IsClosed (otherCircles g ∅ k) := fun hg k =>
    isClosed_empty.union ((Set.toFinite _).isClosed_biUnion fun j _ =>
      (isCompact_range (hg.1 j).isEmbedding.continuous).isClosed)
  have hW : IsClosed W :=
    isClosed_singleton.union ((hclosed hb i).union (hclosed hc (σ i)))
  have hdisW : ∀ {T : Set B.Surface}, B.w m ∉ T → (∀ l, l ≠ i → Disjoint T (range (B.lower l))) →
      (∀ l, l ≠ σ i → Disjoint T (range (B.upper l))) → Disjoint T W := by
    intro T h₁ h₂ h₃
    refine disjoint_left.2 fun x hx hxW => ?_
    rcases hxW with rfl | (h | h) | (h | h)
    · exact h₁ hx
    · exact h
    · obtain ⟨l, hl, hxl⟩ := mem_iUnion₂.1 h
      exact disjoint_left.1 (h₂ l hl) hx hxl
    · exact h
    · obtain ⟨l, hl, hxl⟩ := mem_iUnion₂.1 h
      exact disjoint_left.1 (h₃ l hl) hx hxl
  have hiW : Disjoint (range (B.lower i)) W := hdisW
    (fun h => hb.2.2.2 (mem_iUnion.2 ⟨i, h⟩)) (fun l hl => B.lower_disjoint hl.symm) fun l hl =>
    hne i l hl
  obtain ⟨U, P, ε, hU, hWU, hε, htrack, hPU, hP, hjb, hjc⟩ := exists_translate_function
    (B.lower_isSmoothEmbedding i) hK hW ⟨_, mem_insert _ _⟩ (hdisW hzK hKb hKc) hiW A
    (by rw [hA]; exact finite_of_ncard_pos (by omega))
  rw [hA] at hP hjb
  have hPW : ∀ x ∈ W, P x = 0 := fun x hx => hPU x (hWU hx)
  obtain ⟨x, hx, hx1, hx2⟩ := exists_crossing_values_of_isTorsionAt hk ht (i := i) (j := σ i)
    (hne i) hcb A hA hU (fun k => hWU (Subsingleton.elim m k ▸ mem_insert _ _)) htrack hP hPU
    (fun l hl t => hPW _ (hmemb hl (mem_range_self t))) hε hjb hjc
  obtain ⟨k, hk1, hjc'⟩ := exists_unit_hasCircleJump
    (isSmoothEmbedding_comp_surfaceDiffeomorph (A.map 1) (B.lower_isSmoothEmbedding i))
    (B.upper_isSmoothEmbedding (σ i)) (by rw [range_comp, hA])
    (show (-ε).natAbs = 1 by rwa [Int.natAbs_neg])
    (hasCircleJump_of_forall_hasJump (others := range (B.lower i)) hjc)
  obtain ⟨G, hG, hGW, hcore, hwave⟩ := exists_translate_band (hdg ▸ B.isOfType) hb hc htr hcb
    (fun l hl => hne i l hl) hcard hP hPW (hasCircleJump_of_forall_hasJump hjb) hjc' hε hk1
    ⟨x, hx, hx1, hx2⟩
  refine ⟨G, hG, fun p _ h => hGW p ?_, hcore.symm, ?_⟩
  · rcases h with ⟨k, hk⟩ | h
    exacts [Or.inl (by rw [← hk, Subsingleton.elim k m]), Or.inr h]
  · rw [← hwave]
    simp only [wave_quarter_eq_lensHeight]

end FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading
