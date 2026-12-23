/-
Motions of loops in a covering by square roots.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Pants.PeriodEstimate
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.Cover

/-!
# Motions of loops in a covering by square roots

Loops in a manifold `W` which are moved to themselves, with square roots of given functions along
the motions, lift to the covering on which these functions have square roots.

## Main results

* `FurtherProofs.PropertyP.RootData.exists_isLoopMotion`: the lifted loops.
-/

open scoped ContDiff Manifold Topology
open Set Function

noncomputable section

namespace FurtherProofs.PropertyP.RootData

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [IsManifold I ∞ W] {ι : Type*} [Finite ι] {a : RootData ι W}

/-- A continuous map to the covering over a smooth map is smooth. -/
theorem contMDiffAt_of_proj {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {P : Type*}
    [TopologicalSpace P] [ChartedSpace H' P] {p : P → a.Cover} {x : P} (hp : ContinuousAt p x)
    (h : ContMDiffAt J I ∞ (fun x => a.proj (p x)) x) : ContMDiffAt J I ∞ p x := by
  have hl := isLocalDiffeomorph_proj I ∞ (p x)
  refine (hl.localInverse_contMDiffAt.comp x h).congr_of_eventuallyEq ?_
  filter_upwards [hp.eventually hl.localInverse_eventuallyEq_left] with y hy using hy.symm

variable {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]

/-- **Motions of loops with roots** lift to the covering. -/
theorem exists_isLoopMotion {a : RootData (Fin 2) W}
    {T : Fin 3 → (ℝ × ℝ) × Λ → W × (Fin 2 → ℂ)} {O : Set ((ℝ × ℝ) × Λ)} {L : Set Λ} {K : Set W}
    (hO : IsOpen O) (hT : ∀ j, ContMDiffOn 𝓘(ℝ, (ℝ × ℝ) × Λ) I ∞ (fun x => (T j x).1) O)
    (hT' : ∀ j, ContinuousOn (fun x => (T j x).2) O)
    (hTa : ∀ j, ∀ x ∈ O, ∀ i, (T j x).2 i ^ 2 = a.toFun i (T j x).1)
    (hL : IsCompact L) (hL0 : L.Nonempty) (hLO : Icc 0 1 ×ˢ L ⊆ O)
    (hK : ∀ j, ∀ p ∈ Icc 0 1 ×ˢ L, (T j p).1 ∈ K)
    (hd : ∀ j, ∀ p ∈ Icc 0 1 ×ˢ L, Bijective fun v : Λ =>
      mfderiv 𝓘(ℝ, (ℝ × ℝ) × Λ) I (fun x => (T j x).1) p (0, v))
    (hc : ∀ j, ∀ l ∈ L, ∀ r ∈ Ioo (0 : ℝ) 1, T j ((1, r), l) = T j ((0, r), l))
    (h0 : ∀ j, j ≠ 0 → ∀ l ∈ L, ∀ s ∈ Ioo (0 : ℝ) 1, T j ((s, 0), l) = T 0 ((s, 1), l))
    {g : Fin 3 → Fin 2 → ℤˣ}
    (hg : pairTwist (g 1) * pairTwist (g 2) = -(pairTwist (g 2) * pairTwist (g 1)))
    (h1 : ∀ j, j ≠ 0 → ∀ l ∈ L, ∀ s ∈ Ioo (0 : ℝ) 1, T j ((s, 1), l) =
      ((T 0 ((s, 1), l)).1, fun i => (g j i : ℤ) * (T 0 ((s, 1), l)).2 i)) :
    ∃ Q : Fin 3 → (ℝ × ℝ) × Λ → a.Cover, IsLoopMotion I pairTwist Q O L (a.proj ⁻¹' K) ∧
      ∀ j, ∀ x ∈ O, (Q j x).1 = T j x := by
  classical
  obtain ⟨l₀, hl₀⟩ := hL0
  have hx₀ : ((0, l₀) : (ℝ × ℝ) × Λ) ∈ O := hLO ⟨⟨le_rfl, zero_le_one⟩, hl₀⟩
  let Q : Fin 3 → (ℝ × ℝ) × Λ → a.Cover := fun j x =>
    if hx : x ∈ O then ⟨T j x, hTa j x hx⟩ else ⟨T 0 (0, l₀), hTa 0 _ hx₀⟩
  have hQ : ∀ j, ∀ x ∈ O, (Q j x).1 = T j x := fun j x hx =>
    congrArg Subtype.val (dif_pos hx : Q j x = _)
  have h00 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hI : ∀ {s r : ℝ} {l : Λ}, s ∈ Icc (0 : ℝ) 1 → r ∈ Icc (0 : ℝ) 1 → l ∈ L →
      ((s, r), l) ∈ O := fun hs hr hl => hLO ⟨⟨⟨hs.1, hr.1⟩, hs.2, hr.2⟩, hl⟩
  have hp : ∀ j, ∀ x ∈ O, (fun x => a.proj (Q j x)) =ᶠ[𝓝 x] fun x => (T j x).1 := fun j x hx => by
    filter_upwards [hO.mem_nhds hx] with y hy using congrArg Prod.fst (hQ j y hy)
  have hQs : ∀ j, ∀ x ∈ O, ContMDiffAt 𝓘(ℝ, (ℝ × ℝ) × Λ) I ∞ (Q j) x := fun j x hx => by
    have h2 := (hT j).contMDiffAt (hO.mem_nhds hx)
    refine contMDiffAt_of_proj (isClosedEmbedding_val.isInducing.continuousAt_iff.2 ?_)
      (h2.congr_of_eventuallyEq (hp j x hx))
    refine (h2.continuousAt.prodMk ((hT' j).continuousAt (hO.mem_nhds hx))).congr ?_
    filter_upwards [hO.mem_nhds hx] with y hy using (hQ j y hy).symm
  refine ⟨Q, ⟨hO, fun j x hx => (hQs j x hx).contMDiffWithinAt, hL, hLO, fun j x hx => ?_,
    fun j x hx => ?_, fun j l r hl hr => ?_, fun j l s hj hl hs => ?_, g, hg,
    fun j l s hj hl hs => ?_⟩, hQ⟩
  · show (Q j x).1.1 ∈ K
    rw [hQ j x (hLO hx)]
    exact hK j x hx
  · have h2 := mfderiv_comp x ((contMDiff_proj (I := I) (n := ∞) (Q j x)).mdifferentiableAt
      (by simp)) ((hQs j x (hLO hx)).mdifferentiableAt (by simp))
    have h3 := (hp j x (hLO hx)).mfderiv_eq (I := 𝓘(ℝ, (ℝ × ℝ) × Λ)) (I' := I)
    have h4 : Bijective (mfderiv I I a.proj (Q j x)) :=
      (isInvertible_mfderiv_proj (I := I) (Q j x)).bijective
    have h5 : (fun v : Λ => mfderiv 𝓘(ℝ, (ℝ × ℝ) × Λ) I (fun x => (T j x).1) x (0, v)) =
        mfderiv I I a.proj (Q j x) ∘ fun v : Λ => mfderiv 𝓘(ℝ, (ℝ × ℝ) × Λ) I (Q j) x (0, v) :=
      funext fun v => DFunLike.congr_fun (h3.symm.trans h2) ((0, v) : (ℝ × ℝ) × Λ)
    exact (h4.of_comp_iff' _).1 (h5 ▸ hd j x hx)
  · exact Subtype.ext (by rw [hQ j _ (hI h11 (Ioo_subset_Icc_self hr) hl),
      hQ j _ (hI h00 (Ioo_subset_Icc_self hr) hl), hc j l hl r hr])
  · exact Subtype.ext (by rw [hQ j _ (hI (Ioo_subset_Icc_self hs) h00 hl),
      hQ 0 _ (hI (Ioo_subset_Icc_self hs) h11 hl), h0 j hj l hl s hs])
  · refine Subtype.ext ((hQ j _ (hI (Ioo_subset_Icc_self hs) h11 hl)).trans
      ((h1 j hj l hl s hs).trans ?_))
    rw [← hQ 0 _ (hI (Ioo_subset_Icc_self hs) h11 hl)]
    rfl

end FurtherProofs.PropertyP.RootData
