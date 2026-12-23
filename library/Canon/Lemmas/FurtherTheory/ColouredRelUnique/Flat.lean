/-
Flat relative links over tangle states as bands of the surface.
-/
import Canon.Lemmas.Skein.Relative.GermTube
import Canon.Lemmas.Skein.StripGraph.Cells

/-!
# Flat relative framed links as bands of the surface

A relative framed link of a region of `F × ℝ` which lies at height zero is given by bands and
rectangles of the surface `F`, and what it says about them: they are embedded and immersed, lie in
the interior of the region off the ends, and end at the coloured points.

## Main results

* `FurtherTheory.ColouredRelUnique.exists_flatParam`.
* `FurtherTheory.ColouredRelUnique.flat_loop_facts`,
  `FurtherTheory.ColouredRelUnique.flat_arc_facts`,
  `FurtherTheory.ColouredRelUnique.flat_arc_ends`.
-/

open scoped Manifold ContDiff Topology
open Set Filter Skein Skein.KRel

noncomputable section

namespace FurtherTheory.ColouredRelUnique

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] [T2Space F] {P : Set F} {N : Set (F × ℝ)} {k n m : ℕ}
  {ξ : Fin k → ℝ → F × ℝ}

/-- **A link at height zero has planar parameters.** -/
theorem exists_flatParam {L : Set (F × ℝ)} {C : Set F} (hL : L ⊆ univ ×ˢ {0})
    (h : Directed.IsRelFramingOf ((𝓡 2).prod 𝓘(ℝ, ℝ)) N ξ L (C ×ˢ {0})) :
    ∃ (n m : ℕ) (b : Fin n → ℝ × ℝ → F) (a : Fin m → ℝ × ℝ → F),
      IsRelLinkParam ((𝓡 2).prod 𝓘(ℝ, ℝ)) N ξ (fun i q => (b i q, 0)) (fun j q => (a j q, 0)) ∧
      L = bandSet (fun i q => (b i q, (0 : ℝ))) ∪ arcSet (fun j q => (a j q, (0 : ℝ))) ∧
      C = {x | (∃ i s, b i (s, 0) = x) ∨ ∃ j s, 0 ≤ s ∧ s ≤ 1 ∧ a j (s, 0) = x} := by
  obtain ⟨-, n, m, B, A, ⟨⟨hB₁, hB₂, hB₃, hB₄, hB₅⟩, hBN, hA₁, hA₂, hA₃, hBA, hA₄, hA₅, hA₆⟩,
    rfl, hK⟩ := h
  have hb : ∀ i s t, |t| ≤ 1 → B i (s, t) = ((B i (s, t)).1, (0 : ℝ)) := fun i s t ht =>
    Prod.ext rfl (hL (.inl ⟨i, s, t, ht, rfl⟩)).2
  have ha : ∀ j, ∀ p ∈ bandRect, A j p = ((A j p).1, (0 : ℝ)) := fun j p hp =>
    Prod.ext rfl (hL (.inr ⟨j, p.1, p.2, hp.1.1, hp.1.2, abs_le.2 hp.2, rfl⟩)).2
  have hsm : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞
      fun q => ((B i q).1, (0 : ℝ)) := fun i =>
    (contMDiff_fst.comp (hB₁ i)).prodMk contMDiff_const
  have hS : UniqueDiffOn ℝ ((univ : Set ℝ) ×ˢ Icc (-1 : ℝ) 1) :=
    uniqueDiffOn_univ.prod (uniqueDiffOn_Icc (by norm_num))
  have h0 : |(0 : ℝ)| ≤ 1 := by norm_num
  refine ⟨n, m, fun i q => (B i q).1, fun j q => (A j q).1,
    ⟨⟨hsm, fun i s t => by simp only [hB₂], fun i s t ht => ?_, fun i i' s t s' t' ht ht' he => ?_,
      fun i s t ht => by dsimp only; rw [← hb i s t ht]; exact hB₅ i s t ht⟩,
      fun i s t ht => by dsimp only; rw [← hb i s t ht]; exact hBN i s t ht,
      fun j => (hA₁ j).congr fun p hp => (ha j p hp).symm, fun j p hp => ?_,
      fun j j' p hp p' hp' he => hA₃ j j' p hp p' hp' (by rwa [ha j p hp, ha j' p' hp']),
      fun i j s t ht p hp he => hBA i j s t ht p hp (by rwa [hb i s t ht, ha j p hp]),
      fun j p hp => by dsimp only; rw [← ha j p hp]; exact hA₄ j p hp, fun j => ?_, fun i => ?_⟩,
        ?_, ?_⟩
  · have hd : ∀ {f : ℝ × ℝ → F × ℝ}, ContMDiff 𝓘(ℝ, ℝ × ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ f →
        mfderivWithin 𝓘(ℝ, ℝ × ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) f (univ ×ˢ Icc (-1) 1) (s, t) =
          mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) f (s, t) := fun hf =>
      mfderivWithin_eq_mfderiv ((hS (s, t) ⟨trivial, abs_le.1 ht⟩).uniqueMDiffWithinAt)
        (hf.mdifferentiableAt (by simp))
    rw [← hd (hsm i), mfderivWithin_congr (fun q hq => (hb i q.1 q.2 (abs_le.2 hq.2)).symm)
      (hb i s t ht).symm, hd (hB₁ i)]
    exact hB₃ i s t ht
  · exact hB₄ i i' s t s' t' ht ht' (by rwa [hb i s t ht, hb i' s' t' ht'])
  · dsimp only
    rw [mfderivWithin_congr (s := Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) (fun q hq => (ha j q hq).symm)
      (ha j p hp).symm]
    exact hA₂ j p hp
  · obtain ⟨i, i', hii⟩ := hA₅ j
    refine ⟨i, i', fun t ht => ?_⟩
    dsimp only
    rw [← ha j (0, t) ⟨⟨le_rfl, zero_le_one⟩, ht⟩, ← ha j (1, t) ⟨⟨zero_le_one, le_rfl⟩, ht⟩]
    exact hii t ht
  · obtain ⟨j, hj⟩ := hA₆ i
    refine ⟨j, ?_⟩
    dsimp only
    rwa [← ha j (0, 0) ⟨⟨le_rfl, zero_le_one⟩, abs_le.1 h0⟩,
      ← ha j (1, 0) ⟨⟨zero_le_one, le_rfl⟩, abs_le.1 h0⟩]
  · refine congr_arg₂ (· ∪ ·) ?_ ?_ <;> ext x
    · refine exists_congr fun i => exists_congr fun s => exists_congr fun t =>
        and_congr_right fun ht => ?_
      dsimp only
      rw [← hb i s t ht]
    · refine exists_congr fun j => exists_congr fun s => exists_congr fun t => and_congr_right
        fun hs => and_congr_right fun hs' => and_congr_right fun ht => ?_
      dsimp only
      rw [← ha j (s, t) ⟨⟨hs, hs'⟩, abs_le.1 ht⟩]
  · ext x
    refine ⟨fun hx => ?_, fun hx => ?_⟩
    · rcases hK.subset
        (⟨hx, rfl⟩ : (x, (0 : ℝ)) ∈ C ×ˢ ({0} : Set ℝ)) with ⟨i, s, he⟩ | ⟨j, s, h, h', he⟩
      exacts [.inl ⟨i, s, congrArg Prod.fst he⟩, .inr ⟨j, s, h, h', congrArg Prod.fst he⟩]
    · rcases hx with ⟨i, s, he⟩ | ⟨j, s, hs, hs', he⟩
      · exact he ▸ (hK.symm.subset (.inl ⟨i, s, rfl⟩) : B i (s, 0) ∈ C ×ˢ ({0} : Set ℝ)).1
      · exact he ▸ (hK.symm.subset (.inr ⟨j, s, hs, hs', rfl⟩) : A j (s, 0) ∈ C ×ˢ ({0} : Set ℝ)).1

omit [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [IsManifold (𝓡 2) ∞ F] [T2Space F] in
/-- The inner points of a thickened set lie over inner points. -/
theorem mem_interior_of_prod {x : F} {t : ℝ} (h : (x, t) ∈ interior (P ×ˢ Icc (-1 : ℝ) 1)) :
    x ∈ interior P := by
  rw [interior_prod_eq] at h
  exact h.1

variable {b : Fin n → ℝ × ℝ → F} {a : Fin m → ℝ × ℝ → F}
  (h : IsRelLinkParam ((𝓡 2).prod 𝓘(ℝ, ℝ)) N ξ (fun i q => (b i q, 0)) (fun j q => (a j q, 0)))

include h

/-- **The closed bands of a flat link.** -/
theorem flat_loop_facts (i : Fin n) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ (b i) ∧ (∀ s t, b i (s + 1, t) = b i (s, t)) ∧
      (∀ s : ℝ, Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (b i) ((s, 0) : ℝ × ℝ))) ∧
      (∀ s s', b i (s, 0) = b i (s', 0) → ∃ z : ℤ, s' = s + z) ∧
      ∀ s, (b i (s, 0), (0 : ℝ)) ∈ interior N := by
  obtain ⟨⟨h₁, h₂, h₃, h₄, -⟩, hN, -⟩ := h
  have h0 : |(0 : ℝ)| ≤ 1 := by norm_num
  have hs : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ (b i) := contMDiff_fst.comp (h₁ i)
  refine ⟨hs, fun s t => congrArg Prod.fst (h₂ i s t), fun s v w hvw => h₃ i s 0 h0 ?_,
    fun s s' he => (h₄ i i s 0 s' 0 h0 h0 (congrArg (fun x => (x, (0 : ℝ))) he)).2.2,
    fun s => hN i s 0 h0⟩
  have hι : ContMDiff (𝓡 2) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ fun x : F => (x, (0 : ℝ)) :=
    contMDiff_id.prodMk contMDiff_const
  have hc := mfderiv_comp ((s, 0) : ℝ × ℝ)
    (hι.mdifferentiableAt (by simp) : MDifferentiableAt (𝓡 2) _ _ (b i (s, 0)))
    (hs.mdifferentiableAt (by simp))
  exact ((DFunLike.congr_fun hc v).trans (congrArg (mfderiv (𝓡 2) ((𝓡 2).prod 𝓘(ℝ, ℝ))
    (fun x : F => (x, (0 : ℝ))) (b i (s, 0))) hvw)).trans (DFunLike.congr_fun hc w).symm

/-- **The rectangles of a flat link.** -/
theorem flat_arc_facts (j : Fin m) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ (a j) bandRect ∧
      (∀ q ∈ bandRect, Function.Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (a j) bandRect q)) ∧
      InjOn (fun s => a j (s, 0)) (Icc 0 1) ∧
      ∀ s ∈ Ioo (0 : ℝ) 1, ∀ r ∈ Icc (-1 : ℝ) 1, (a j (s, r), (0 : ℝ)) ∈ interior N := by
  obtain ⟨-, -, h₁, h₂, h₃, -, h₄, -⟩ := h
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hs : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ (a j) bandRect :=
    (contMDiff_fst.comp_contMDiffOn (h₁ j))
  refine ⟨hs, fun q hq v w hvw => h₂ j q hq ?_,
    fun s hs s' hs' he => (Prod.ext_iff.1 (h₃ j j _ ⟨hs, h0⟩ _ ⟨hs', h0⟩ (Prod.ext he rfl)).2).1,
    fun s hs r hr => ?_⟩
  · have hι : ContMDiff (𝓡 2) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ fun x : F => (x, (0 : ℝ)) :=
      contMDiff_id.prodMk contMDiff_const
    have hu : UniqueDiffWithinAt ℝ bandRect q :=
      ((uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc (by norm_num))) q hq
    have hc := mfderiv_comp_mfderivWithin q
      (hι.mdifferentiableAt (by simp) : MDifferentiableAt (𝓡 2) _ _ (a j q))
      (hs.mdifferentiableOn (by simp) q hq) hu.uniqueMDiffWithinAt
    exact ((DFunLike.congr_fun hc v).trans (congrArg (mfderiv (𝓡 2) ((𝓡 2).prod 𝓘(ℝ, ℝ))
      (fun x : F => (x, (0 : ℝ))) (a j q)) hvw)).trans (DFunLike.congr_fun hc w).symm
  · obtain ⟨hm, hb⟩ := h₄ j (s, r) ⟨Ioo_subset_Icc_self hs, hr⟩
    by_contra hni
    rcases hb.1 (.inl ⟨subset_closure hm, hni⟩) with h' | h'
    · exact hs.1.ne' h'
    · exact hs.2.ne h'

omit h

/-- The strands of a cable lie inside the end of the strip. -/
theorem cableStrand_mem_Ioo {N : ℕ} (i : Fin N) {t : ℝ} (ht : |t| ≤ 1) :
    cableStrand N i t ∈ Ioo (-1 : ℝ) 1 := by
  have hi : (i : ℝ) + 1 ≤ N := by exact_mod_cast i.2
  have hN : (0 : ℝ) < N := by exact_mod_cast Fin.pos i
  have e : cableStrand N i t = (2 * (2 * (i : ℝ) + 1) + t) / (2 * N) - 1 := by
    unfold cableStrand cableCentre; field_simp; ring
  rw [e]
  obtain ⟨h1, h2⟩ := abs_le.1 ht
  constructor
  · have : (0 : ℝ) < (2 * (2 * (i : ℝ) + 1) + t) / (2 * N) :=
      div_pos (by linarith [i.1.cast_nonneg (α := ℝ)]) (by linarith)
    linarith
  · rw [sub_lt_iff_lt_add, div_lt_iff₀ (by linarith)]
    linarith

include h

/-- **The ends of the rectangles of a flat link at coloured points.** -/
theorem flat_arc_ends {nV nE : ℕ} {G : StripGraph F nV nE} {colour : Fin nE → ℕ}
    (hξ : G.IsPointCable colour ξ) (j : Fin m) (i : ℝ) (hi : i = 0 ∨ i = 1) :
    ∃ (e : Fin nE) (c : Bool) (y : ℝ → ℝ), (G.halfEdges (G.ends e c)).card = 1 ∧
      (∀ r ∈ Icc (-1 : ℝ) 1, y r ∈ Ioo (-1 : ℝ) 1) ∧
      ∀ r ∈ Icc (-1 : ℝ) 1, a j (i, r) = G.strip e (if c then 1 else 0, y r) := by
  obtain ⟨-, -, -, -, -, -, -, h₅, -⟩ := h
  obtain ⟨i₀, i₁, hii⟩ := h₅ j
  obtain ⟨φ, hφ⟩ := hξ
  have key : ∀ (l : Fin k) (g : ℝ → ℝ), (∀ r ∈ Icc (-1 : ℝ) 1, g r ∈ Icc (-1 : ℝ) 1) →
      ∀ (f : ℝ → F), (∀ r ∈ Icc (-1 : ℝ) 1, (f r, (0 : ℝ)) = ξ l (g r)) →
      ∃ (e : Fin nE) (c : Bool) (y : ℝ → ℝ), (G.halfEdges (G.ends e c)).card = 1 ∧
        (∀ r ∈ Icc (-1 : ℝ) 1, y r ∈ Ioo (-1 : ℝ) 1) ∧
        ∀ r ∈ Icc (-1 : ℝ) 1, f r = G.strip e (if c then 1 else 0, y r) := by
    intro l g hg f hf
    obtain ⟨σ, hσ, hl⟩ := hφ l
    refine ⟨_, _, fun r => cableStrand _ (φ l).2 (σ * g r),
      (Finset.mem_filter.1 (φ l).1.2).2, fun r hr => cableStrand_mem_Ioo _ ?_,
      fun r hr => congrArg Prod.fst ((hf r hr).trans (hl _ (hg r hr)))⟩
    have := abs_le.2 (hg r hr)
    rcases hσ with rfl | rfl <;> simpa using this
  rcases hi with rfl | rfl
  · exact key i₀ (fun r => -r) (fun r hr => ⟨by linarith [hr.2], by linarith [hr.1]⟩) _
      fun r hr => (hii r hr).1
  · exact key i₁ id (fun r hr => hr) _ fun r hr => (hii r hr).2

end FurtherTheory.ColouredRelUnique
