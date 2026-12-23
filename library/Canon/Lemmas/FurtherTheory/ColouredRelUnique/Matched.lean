/-
Two systems of curves that join the same ends have parametrisations with the same walks.
-/
import Canon.Lemmas.FurtherTheory.ColouredRelUnique.Partners
import Canon.Lemmas.Skein.BandLengthwise
import Canon.Lemmas.Skein.Fibred.Reparam
import Canon.Lemmas.Skein.Relative.CoreMatch
import Canon.Lemmas.Skein.Relative.IsoJunctionCollared

/-!
# Matched parametrisations of two flat links

The second of two flat links whose centre lines join the same ends of strands in every cell, like
two tangle states of one diagram, can be parametrised so that each of its closed bands and
rectangles has the walk through the cells of the corresponding band or rectangle of the first, with
the same times and the same ends.

## Main results

* `FurtherTheory.ColouredRelUnique.exists_matched_walks`.
-/

open scoped Manifold ContDiff Topology
open Set Skein Skein.StripGraph

noncomputable section

namespace FurtherTheory.ColouredRelUnique

/-- A smooth change of time which descends to the circle, followed by a turn or a shift of the
circle, is a change of time of a closed band. -/
theorem loopTime {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hd : ∀ s, 0 < deriv φ s)
    (hper : ∀ s, φ (s + 1) = φ s + 1) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (c : ℝ) :
    ContDiff ℝ ∞ (fun s => c + σ * φ s) ∧ (∀ s, deriv (fun s => c + σ * φ s) s ≠ 0) ∧
      (∀ s, ∃ z : ℤ, c + σ * φ (s + 1) = c + σ * φ s + z) ∧
      (∀ s s', (∃ z : ℤ, c + σ * φ s' = c + σ * φ s + z) → ∃ z : ℤ, s' = s + z) ∧
      ∀ u, ∃ s, ∃ z : ℤ, c + σ * φ s = u + z := by
  obtain ⟨z₁, rfl⟩ : ∃ z : ℤ, (z : ℝ) = σ := by
    rcases hσ with rfl | rfl
    exacts [⟨1, by simp⟩, ⟨-1, by simp⟩]
  have hσσ : (z₁ : ℝ) * z₁ = 1 := by rcases hσ with h | h <;> rw [h] <;> norm_num
  refine ⟨contDiff_const.add (contDiff_const.mul hφ), fun s => ?_, fun s => ⟨z₁, ?_⟩,
    fun s s' ⟨z, hz⟩ => ⟨z₁ * z, ?_⟩, fun u => ?_⟩
  · rw [(((hφ.differentiable (by simp) s).hasDerivAt.const_mul (z₁ : ℝ)).const_add c).deriv]
    exact mul_ne_zero (by rcases hσ with h | h <;> rw [h] <;> norm_num) (hd s).ne'
  · rw [hper s]
    ring
  · refine (strictMono_of_deriv_pos hd).injective ?_
    rw [SmoothReparam.apply_add_intCast hper]
    push_cast
    linear_combination (z₁ : ℝ) * hz - (φ s' - φ s) * hσσ
  · obtain ⟨s, hs⟩ := SmoothReparam.surjective_of_add_one hφ.continuous hper (z₁ * (u - c))
    refine ⟨s, 0, ?_⟩
    rw [hs]
    push_cast
    linear_combination (u - c) * hσσ

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] [T2Space F] {nV nE : ℕ} {G : StripGraph F nV nE} {colour : Fin nE → ℕ}
  {D : ∀ e, TemperleyLiebB.Diagram (colour e) (colour e)}

/-- **Two flat links that join the same ends have parametrisations with the same walks.**  The
closed bands of the first start at marked points; the second keeps its underlying set and gets the
numbering, the directions and, at the marked points, the times of the first. -/
theorem exists_matched_walks {k : ℕ} {ξ : Fin k → ℝ → F × ℝ} (hξ : G.IsPointCable colour ξ)
    {n m n' m' : ℕ} {b : Fin n → ℝ × ℝ → F} {a : Fin m → ℝ × ℝ → F}
    {b' : Fin n' → ℝ × ℝ → F} {a' : Fin m' → ℝ × ℝ → F}
    (h : IsRelLinkParam ((𝓡 2).prod 𝓘(ℝ, ℝ)) (G.pointSurface ×ˢ Icc (-1 : ℝ) 1) ξ
      (fun i q => (b i q, (0 : ℝ))) fun j q => (a j q, (0 : ℝ)))
    (h' : IsRelLinkParam ((𝓡 2).prod 𝓘(ℝ, ℝ)) (G.pointSurface ×ˢ Icc (-1 : ℝ) 1) ξ
      (fun i q => (b' i q, (0 : ℝ))) fun j q => (a' j q, (0 : ℝ)))
    (hC : IsPaired G colour {x | (∃ i s, b i (s, 0) = x) ∨ ∃ j s, 0 ≤ s ∧ s ≤ 1 ∧ a j (s, 0) = x}
      {x | (∃ i s, b' i (s, 0) = x) ∨ ∃ j s, 0 ≤ s ∧ s ≤ 1 ∧ a' j (s, 0) = x}) :
    ∃ (b₀ b₁ : Fin n → ℝ × ℝ → F) (a₁ : Fin m → ℝ × ℝ → F),
      IsRelLinkParam ((𝓡 2).prod 𝓘(ℝ, ℝ)) (G.pointSurface ×ˢ Icc (-1 : ℝ) 1) ξ
        (fun i q => (b₀ i q, (0 : ℝ))) (fun j q => (a j q, (0 : ℝ))) ∧
      bandSet (fun i q => (b₀ i q, (0 : ℝ))) = bandSet (fun i q => (b i q, (0 : ℝ))) ∧
      IsRelLinkParam ((𝓡 2).prod 𝓘(ℝ, ℝ)) (G.pointSurface ×ˢ Icc (-1 : ℝ) 1) ξ
        (fun i q => (b₁ i q, (0 : ℝ))) (fun j q => (a₁ j q, (0 : ℝ))) ∧
      bandSet (fun i q => (b₁ i q, (0 : ℝ))) = bandSet (fun i q => (b' i q, (0 : ℝ))) ∧
      arcSet (fun j q => (a₁ j q, (0 : ℝ))) = arcSet (fun j q => (a' j q, (0 : ℝ))) ∧
      (∀ j, ∀ p ∈ bandRect, p.1 = 0 ∨ p.1 = 1 → a₁ j p = a j p) ∧
      (∀ j, ∃ (N : ℕ) (t : Fin (N + 1) → ℝ) (cell : Fin N → Fin nV ⊕ Fin nE),
        IsGateWalk G colour t cell (fun s => a j (s, 0)) ∧
        IsGateWalk G colour t cell (fun s => a₁ j (s, 0)) ∧
        (∀ l, a j (t l, 0) = a₁ j (t l, 0)) ∧
        ∀ l v, cell l = .inl v → (G.halfEdges v).card ≠ 1) ∧
      ∀ i, ∃ (N : ℕ) (t : Fin (N + 1) → ℝ) (cell : Fin N → Fin nV ⊕ Fin nE), 2 ≤ N ∧
        IsGateWalk G colour t cell (fun s => b₀ i (s, 0)) ∧
        IsGateWalk G colour t cell (fun s => b₁ i (s, 0)) ∧
        (∀ l, b₀ i (t l, 0) = b₁ i (t l, 0)) ∧
        (∀ l v, cell l = .inl v → (G.halfEdges v).card ≠ 1) ∧
        ∀ l l' : Fin N, (l : ℕ) + 1 = N → (l' : ℕ) = 0 →
          Turns G colour (cell l) (cell l') (b₀ i (0, 0)) := by
  have hp : IsFlatParam G ξ b a := h
  have hp' : IsFlatParam G ξ b' a' := h'
  choose τ r Na ta cella φ hA hA0 using fun j => hp.exists_arc_partner hξ hp' hC j
  choose τ' c₀ c σ Nb tb cellb ψ hσ hN hB hturn hBm using
    fun i => hp.exists_loop_partner hξ hp' hC i
  have hI : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hAm : ∀ j, (fun s => a j (s, 0)) '' Icc 0 1 ∩ marks G colour =
      (fun s => a' (τ j) (s, 0)) '' Icc 0 1 ∩ marks G colour := fun j => by
    rw [(hA j).marks_eq, rectFlip_line_image]
  have hτ : τ.Bijective := by
    refine ⟨fun j₁ j₂ he => ?_, fun j' => ?_⟩
    · have hm : a j₁ (0, 0) ∈ (fun s => a j₁ (s, 0)) '' Icc 0 1 ∩ marks G colour :=
        ⟨mem_image_of_mem _ hI, (hp.rect_end hξ j₁).1.mem_marks⟩
      rw [hAm, he, ← hAm] at hm
      obtain ⟨u, hu, he⟩ := hm.1
      exact (hp.rect_inj hu hI he).1.symm
    · obtain ⟨j, hj | hj⟩ := hp.exists_end hξ (hp'.rect_end hξ j').1
      all_goals
        have hm : a' j' (0, 0) ∈ (fun s => a j (s, 0)) '' Icc 0 1 ∩ marks G colour :=
          ⟨hj ▸ mem_image_of_mem (fun s => a j (s, 0)) (by simp),
            (hp'.rect_end hξ j').1.mem_marks⟩
        rw [hAm] at hm
        obtain ⟨u, hu, he⟩ := hm.1
        exact ⟨j, (hp'.rect_inj hu hI he).1⟩
  have hτ' : τ'.Bijective := by
    refine ⟨fun i₁ i₂ he => ?_, fun i' => ?_⟩
    · obtain ⟨u, hu⟩ := hp.exists_loop_mark rfl hC.left i₁
      have hm : b i₁ (u, 0) ∈ range (fun s => b i₁ (s, 0)) ∩ marks G colour :=
        ⟨mem_range_self u, hu⟩
      rw [hBm, he, ← hBm] at hm
      obtain ⟨v, hv⟩ := hm.1
      exact (hp.band_inj hv).1.symm
    · obtain ⟨i, _, _, _, _, _, _, _, -, -, -, -, hm'⟩ :=
        hp'.exists_loop_partner hξ hp hC.symm i'
      obtain ⟨u, hu⟩ := hp'.exists_loop_mark rfl hC.right i'
      have hm : b' i' (u, 0) ∈ range (fun s => b' i' (s, 0)) ∩ marks G colour :=
        ⟨mem_range_self u, hu⟩
      rw [hm', hBm] at hm
      obtain ⟨v, hv⟩ := hm.1
      exact ⟨i, (hp'.band_inj hv).1⟩
  let eA := Equiv.ofBijective τ hτ
  let eB := Equiv.ofBijective τ' hτ'
  have hT := fun i => loopTime (hB i).contDiff (hB i).deriv_pos (hB i).map_add_one (hσ i) (c i)
  -- the closed bands of the first, from marked points on
  have h₀ : IsBandFamily ((𝓡 2).prod 𝓘(ℝ, ℝ)) fun i q => (b i (c₀ i + q.1, q.2), (0 : ℝ)) :=
    Fibred.isBandFamily_reparam h.1 (Equiv.refl _) (θ := fun i s => c₀ i + s)
      (fun i => contDiff_const.add contDiff_id) (fun i s => by simp)
      (fun i s => ⟨1, by push_cast; ring⟩) fun i s s' ⟨z, hz⟩ => ⟨z, by linarith⟩
  have hs₀ : bandSet (fun i q => (b i (c₀ i + q.1, q.2), (0 : ℝ))) =
      bandSet (fun i q => (b i q, (0 : ℝ))) :=
    Fibred.bandSet_reparam (b := fun i q => (b i q, (0 : ℝ))) h.1.2.1 (Equiv.refl _)
      (θ := fun i s => c₀ i + s)
      fun i u => ⟨u - c₀ i, 0, by push_cast; ring⟩
  -- the bands of the second, in the numbering and with the times of the first
  have h₁ : IsBandFamily ((𝓡 2).prod 𝓘(ℝ, ℝ))
      fun i q => (b' (τ' i) (c i + σ i * ψ i q.1, q.2), (0 : ℝ)) :=
    Fibred.isBandFamily_reparam h'.1 eB (θ := fun i s => c i + σ i * ψ i s) (fun i => (hT i).1)
      (fun i => (hT i).2.1) (fun i => (hT i).2.2.1) fun i => (hT i).2.2.2.1
  have hs₁ : bandSet (fun i q => (b' (τ' i) (c i + σ i * ψ i q.1, q.2), (0 : ℝ))) =
      bandSet (fun i q => (b' i q, (0 : ℝ))) :=
    Fibred.bandSet_reparam (b := fun i q => (b' i q, (0 : ℝ))) h'.1.2.1 eB
      (θ := fun i s => c i + σ i * ψ i s)
      fun i => (hT i).2.2.2.2
  have hmono : ∀ j, StrictMono (φ j) := fun j => strictMono_of_deriv_pos (hA j).deriv_pos
  have hφI : ∀ j, ∀ s ∈ Icc (0 : ℝ) 1, φ j s ∈ Icc (0 : ℝ) 1 := fun j s hs =>
    ⟨(hA j).map_zero ▸ (hmono j).monotone hs.1, (hA j).map_one ▸ (hmono j).monotone hs.2⟩
  have hp₁ : IsFlatParam G ξ (fun i q => b' (τ' i) (c i + σ i * ψ i q.1, q.2))
      fun j q => a' (τ j) (KRel.rectFlip (r j) (φ j q.1, q.2)) := by
    have h2 := (h'.of_bandSet_eq h₁ hs₁).rectFlip fun j' => r (eA.symm j')
    refine h2.of_rectMaps eA (σ := id) Function.injective_id h2.1.1 (fun i => ?_)
      (ρ := fun j q => (φ j q.1, q.2))
      (fun j => ((hA j).contDiff.comp contDiff_fst).prodMk contDiff_snd)
      (fun j q hq => ⟨hφI j _ hq.1, hq.2⟩) (fun j q _ q' _ he => ?_) (fun j q _ => ?_)
      (fun j q _ hq => ?_) fun j q _ => ?_
    · have h3 := h2.1.isAnnulusIn_thinBand i one_pos le_rfl
      rwa [thinBand_one] at h3
    · exact Prod.ext ((hmono j).injective (congrArg Prod.fst he)) (congrArg Prod.snd he :)
    · exact injective_fderiv_prodMap_id ((hA j).contDiff.differentiable (by simp) _)
        ((hA j).deriv_pos _).ne'
    · rcases hq with hq | hq
      · exact Prod.ext (by simp only [hq, (hA j).map_zero]) rfl
      · exact Prod.ext (by simp only [hq, (hA j).map_one]) rfl
    · simp [eA]
  refine ⟨fun i q => b i (c₀ i + q.1, q.2),
    fun i q => b' (τ' i) (c i + σ i * ψ i q.1, q.2),
    fun j q => a' (τ j) (KRel.rectFlip (r j) (φ j q.1, q.2)),
    h.of_bandSet_eq h₀ hs₀, hs₀, hp₁, hs₁, ?_, fun j p hpb hpe => ?_,
    fun j => ⟨Na j, ta j, cella j, (hA j).walk, (hA j).walk', (hA j).same, (hA j).cell_disc⟩,
    fun i => ⟨Nb i, tb i, cellb i, hN i, (hB i).walk, (hB i).walk', (hB i).same,
      (hB i).cell_disc, fun l l' hl hl' => ?_⟩⟩
  · ext x
    constructor
    · rintro ⟨j, s, u, hs0, hs1, hu, rfl⟩
      have hq := KRel.rectFlip_mem (r j) (p := (φ j s, u)) ⟨hφI j s ⟨hs0, hs1⟩, abs_le.1 hu⟩
      exact ⟨τ j, _, _, hq.1.1, hq.1.2, abs_le.2 hq.2, rfl⟩
    · rintro ⟨j', s, u, hs0, hs1, hu, rfl⟩
      obtain ⟨j, rfl⟩ := hτ.2 j'
      have hq := KRel.rectFlip_mem (r j) (p := (s, u)) ⟨⟨hs0, hs1⟩, abs_le.1 hu⟩
      obtain ⟨v, hv, hv'⟩ := intermediate_value_Icc zero_le_one
        (hA j).contDiff.continuous.continuousOn
        (show (KRel.rectFlip (r j) (s, u)).1 ∈ Icc (φ j 0) (φ j 1) by
          rw [(hA j).map_zero, (hA j).map_one]; exact hq.1)
      refine ⟨j, v, (KRel.rectFlip (r j) (s, u)).2, hv.1, hv.2, abs_le.2 hq.2, ?_⟩
      simp only [hv', Prod.mk.eta, KRel.rectFlip_rectFlip]
  · -- the ends of the rectangles are the same framed points
    obtain ⟨p₁, p₂⟩ := p
    obtain ⟨i₀, i₁, hi⟩ := h.2.2.2.2.2.2.2.1 j
    obtain ⟨i₀', i₁', hi'⟩ := hp₁.2.2.2.2.2.2.2.1 j
    have hz : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, zero_le_one⟩
    rcases hpe with rfl | rfl
    · have h1 := congrArg Prod.fst (hi 0 hz).1
      have h2 := congrArg Prod.fst (hi' 0 hz).1
      simp only [neg_zero, (hA j).map_zero] at h1 h2
      obtain rfl : i₀ = i₀' := centre_injective hξ (h1.symm.trans ((hA0 j).trans h2))
      exact congrArg Prod.fst ((hi' p₂ hpb.2).1.trans (hi p₂ hpb.2).1.symm)
    · have h1 := congrArg Prod.fst (hi 0 hz).2
      have h2 := congrArg Prod.fst (hi' 0 hz).2
      simp only [(hA j).map_one] at h1 h2
      obtain rfl : i₁ = i₁' := centre_injective hξ (h1.symm.trans ((hA j).end_eq.trans h2))
      exact congrArg Prod.fst ((hi' p₂ hpb.2).2.trans (hi p₂ hpb.2).2.symm)
  · simpa using hturn i l l' hl hl'

end FurtherTheory.ColouredRelUnique

end
