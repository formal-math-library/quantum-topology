/-
The relative Kauffman skein module does not depend on transversality.
-/
import Canon.Lemmas.FurtherNotions.TransverseEnds.Pictures
import Canon.Lemmas.Skein.RelativeKauffman.TurnBands

/-!
# Kauffman quadruples made transverse to the boundary

Let `N` be a region which can be pushed inwards near its framed points.  Then the links of directed
bands, their isotopies and their Kauffman skein relations can be made transverse to the boundary
(`Skein.IsMadeTransverse`), so that the relative Kauffman skein module is that of all links of
directed bands, whatever their contact with the boundary.

## Main results

* `FurtherNotions.TransverseEnds.IsPushable.isMadeTransverse`: links, isotopies and relations can be
  made transverse.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.TransverseEnds

open Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [T2Space W] [IsManifold I ∞ W] {N K : Set W} {k n m : ℕ} {ξ : Fin k → ℝ → W}

/-- A link made transverse to the boundary respects the directions of the framed points, if the
given one does. -/
theorem MakesTransverse.isDirectedRelLink {B : Set W} {Q : W → W} {b : Fin n → ℝ × ℝ → W}
    {a : Fin m → ℝ × ℝ → W} (h : MakesTransverse I N ξ (fun _ => 1) B Q b a) :
    IsDirectedRelLink I N ξ (Q '' (bandSet b ∪ arcSet a)) :=
  ⟨h.isRelLink fun _ => abs_one, n, m, b, _, by simpa using h.isRelLinkParam, h.image_eq⟩

/-- A link made transverse to the boundary is isotopic to the given one. -/
theorem MakesTransverse.relIsotopic {B : Set W} {Q : W → W} {b : Fin n → ℝ × ℝ → W}
    {a : Fin m → ℝ × ℝ → W} (h : MakesTransverse I N ξ (fun _ => 1) B Q b a)
    (hL : Directed.IsRelLink I N ξ (bandSet b ∪ arcSet a)) :
    Directed.RelIsotopic I N ξ ⟨_, hL⟩ (DirectedRelLink.toDirected ⟨_, h.isDirectedRelLink⟩) := by
  have h1 := h.relBandIsotopic
  simp only [one_mul] at h1
  exact Relation.EqvGen.rel _ _ h1

/-- **Links, isotopies and Kauffman skein relations can be made transverse** to the boundary of a
region which can be pushed inwards near its framed points. -/
theorem IsPushable.isMadeTransverse [FiniteDimensional ℝ E] (hN : IsPushable I N K)
    (hξ : IsFramedPoints I N ξ) (hK : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ξ i t ∈ K)
    (o : Manifold.Orientation I W) : IsMadeTransverse o N ξ := by
  have hone : ∀ i : Fin k, |(fun _ => 1 : Fin k → ℝ) i| = 1 := fun _ => abs_one
  have hturn : (fun i t => ξ i ((fun _ => 1 : Fin k → ℝ) i * t)) = ξ := by
    funext i t
    rw [one_mul]
  have hpar : ∀ {n m : ℕ} {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W},
      IsRelLinkParam I N ξ b a →
      IsRelLinkParam I N (fun i t => ξ i ((fun _ => 1 : Fin k → ℝ) i * t)) b a :=
        fun h => hturn.symm ▸ h
  refine ⟨fun L L' => ⟨fun h => h.toDirected hξ, fun h => ?_⟩, fun L => ?_,
    fun _ _ _ _ h => h.toDirected hξ, fun Lp Lm L0 Li h => ?_, fun _ _ h => h.toDirected hξ,
    fun L₁ L₂ h => ?_, fun L₁ L₂ h => ?_⟩
  · have h1 := hN.exists_classMap hξ hK hone
    rw [hturn] at h1
    obtain ⟨f, hf⟩ := h1
    have h2 := (hf L.toDirected L.2.1).symm.trans ((congrArg f (Quot.sound h)).trans
      (hf L'.toDirected L'.2.1))
    exact (Relation.EqvGen.is_equivalence _).eqvGen_iff.1 (Quot.eqvGen_exact h2)
  · obtain ⟨_, n, m, b, a, h, rfl⟩ := L
    obtain ⟨Q, hQ⟩ := hN.exists_makesTransverse (B := ∅) hξ hK hone (fun _ : Unit => ⟨n, m, b, a⟩)
      (fun _ => hpar h) isClosed_empty (fun _ _ _ => notMem_empty _) fun _ => rfl
    exact ⟨⟨_, (hQ ()).isDirectedRelLink⟩, (hQ ()).relIsotopic _⟩
  · obtain ⟨Lp, hLp⟩ := Lp
    obtain ⟨Lm, hLm⟩ := Lm
    obtain ⟨L0, n₀, m₀, b₀, a₀, h₀, hL₀⟩ := L0
    obtain ⟨Li, n₁, m₁, b₁, a₁, h₁, hL₁⟩ := Li
    obtain ⟨-, -, φ, hφ, hφN, ⟨n, m, b, a, hp, hL, ho, hu⟩,
      ⟨n', m', b', a', hp', hL', ho', hu'⟩, hpB, hmB,
      h0B, hiB, hpm, hp0, hpi⟩ := h
    simp only at hL hL' hpB hmB h0B hiB hpm hp0 hpi
    subst hL hL' hL₀ hL₁
    obtain ⟨Q, hQ⟩ := hN.exists_makesTransverse (B := φ '' standardBall) hξ hK hone
      (ι := Fin 4) ![⟨n, m, b, a⟩, ⟨n', m', b', a'⟩, ⟨n₀, m₀, b₀, a₀⟩, ⟨n₁, m₁, b₁, a₁⟩]
      (Fin.forall_fin_succ.2 ⟨hpar hp, Fin.forall_fin_succ.2 ⟨hpar hp', Fin.forall_fin_succ.2
        ⟨hpar h₀, Fin.forall_fin_succ.2 ⟨hpar h₁, finZeroElim⟩⟩⟩⟩)
      (isCompact_standardBall.image hφ.1.continuous).isClosed
      (fun i t ht => hξ.notMem_image_standardBall hφ hφN i ht)
      (Fin.forall_fin_succ.2 ⟨rfl, Fin.forall_fin_succ.2 ⟨hpm.symm, Fin.forall_fin_succ.2
        ⟨hp0.symm, Fin.forall_fin_succ.2 ⟨hpi.symm, finZeroElim⟩⟩⟩⟩)
    have hQp : MakesTransverse I N ξ (fun _ => 1) (φ '' standardBall) Q b a := hQ 0
    have hQm : MakesTransverse I N ξ (fun _ => 1) (φ '' standardBall) Q b' a' := hQ 1
    have hQ0 : MakesTransverse I N ξ (fun _ => 1) (φ '' standardBall) Q b₀ a₀ := hQ 2
    have hQi : MakesTransverse I N ξ (fun _ => 1) (φ '' standardBall) Q b₁ a₁ := hQ 3
    refine ⟨⟨_, hQp.isDirectedRelLink⟩, ⟨_, hQm.isDirectedRelLink⟩, ⟨_, hQ0.isDirectedRelLink⟩,
      ⟨_, hQi.isDirectedRelLink⟩, ⟨hQ0.isRelLink hone, hQi.isRelLink hone, φ, hφ, hφN,
        ⟨n, m, b, _, hQp.isRelBandSystem hone, hQp.image_eq,
          hQp.isArcCrossStrip (fun p hp => mem_image_of_mem φ (overStrip_mem_standardBall hp)) ho,
          hQp.isArcCrossStrip (fun p hp => mem_image_of_mem φ (underStrip_mem_standardBall hp)) hu⟩,
        ⟨n', m', b', _, hQm.isRelBandSystem hone, hQm.image_eq,
          hQm.isArcCrossStrip (fun p hp =>
            mem_image_of_mem φ (oppositeOverStrip_mem_standardBall hp.1 hp.2)) ho',
          hQm.isArcCrossStrip (fun p hp =>
            mem_image_of_mem φ (oppositeUnderStrip_mem_standardBall hp.1 hp.2)) hu'⟩,
        hQp.image_inter.trans hpB, hQm.image_inter.trans hmB, hQ0.image_inter.trans h0B,
        hQi.image_inter.trans hiB, ?_, ?_, ?_⟩,
      hQp.relIsotopic _, hQm.relIsotopic _, hQ0.relIsotopic _, hQi.relIsotopic _⟩
    · rw [hQp.image_sdiff, hQm.image_sdiff, hpm]
    · rw [hQp.image_sdiff, hQ0.image_sdiff, hp0]
    · rw [hQp.image_sdiff, hQi.image_sdiff, hpi]
  · obtain ⟨L₁, hL₁⟩ := L₁
    obtain ⟨L₂, n', m', b', a', h', hL₂⟩ := L₂
    obtain ⟨-, φ, hφ, hφN, ⟨n, m, b, a, hp, hL, hs⟩, hB, hB', hout⟩ := h
    simp only at hL hB hB' hout
    subst hL hL₂
    obtain ⟨Q, hQ⟩ := hN.exists_makesTransverse (B := φ '' standardBall) hξ hK hone
      (ι := Fin 2) ![⟨n, m, b, a⟩, ⟨n', m', b', a'⟩]
      (Fin.forall_fin_succ.2 ⟨hpar hp, Fin.forall_fin_succ.2 ⟨hpar h', finZeroElim⟩⟩)
      (isCompact_standardBall.image hφ.1.continuous).isClosed
      (fun i t ht => hξ.notMem_image_standardBall hφ hφN i ht)
      (Fin.forall_fin_succ.2 ⟨rfl, Fin.forall_fin_succ.2 ⟨hout.symm, finZeroElim⟩⟩)
    have hQ₁ : MakesTransverse I N ξ (fun _ => 1) (φ '' standardBall) Q b a := hQ 0
    have hQ₂ : MakesTransverse I N ξ (fun _ => 1) (φ '' standardBall) Q b' a' := hQ 1
    refine ⟨⟨_, hQ₁.isDirectedRelLink⟩, ⟨_, hQ₂.isDirectedRelLink⟩, ⟨hQ₂.isRelLink hone, φ, hφ, hφN,
      ⟨n, m, b, _, hQ₁.isRelBandSystem hone, hQ₁.image_eq, hQ₁.isArcCrossStrip (fun p hp =>
        mem_image_of_mem φ (flatStrip_mem_standardBall hp.1 hp.2)) hs⟩,
      hQ₁.image_inter.trans hB, hQ₂.image_inter.trans hB', ?_⟩, hQ₁.relIsotopic _,
      hQ₂.relIsotopic _⟩
    rw [hQ₁.image_sdiff, hQ₂.image_sdiff, hout]
  · have h1 := hN.exists_isRelTrivialUnion (L := L₁.1) (L' := L₂.1) (o := o) hξ hK hone
    rw [hturn] at h1
    obtain ⟨Q, hQ, h₁, h₂⟩ := h1 h
    exact ⟨⟨_, hQ.1, h₁.isRelLink_snd⟩, ⟨_, hQ.2.1, h₂.isRelLink_snd⟩, hQ,
      Relation.EqvGen.rel _ _ h₁,
      Relation.EqvGen.rel _ _ h₂, fun h0 => image_eq_empty.2 h0⟩

end FurtherNotions.TransverseEnds
