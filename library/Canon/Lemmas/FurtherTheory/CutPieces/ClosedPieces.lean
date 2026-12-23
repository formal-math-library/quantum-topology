/-
What is left of a closed surface when disjoint bands are taken out.
-/
import Canon.Lemmas.FurtherTheory.CutPieces.LevelFunction
import Canon.Lemmas.FurtherTheory.CutPieces.SmoothBands
import Canon.Lemmas.FurtherTheory.CutPieces.Sublevel
import Canon.Lemmas.SingularHomology.EulerParts
import Canon.Lemmas.SkeinStructure.Guts.EulerAnnuli
import Canon.Lemmas.Surface.StandardSmooth
import Canon.Lemmas.Surface.TorusType
import Canon.Lemmas.Surface.TypeEuler
import Canon.Lemmas.Topology.FinitePieces

/-!
# The pieces outside disjoint bands

## Main results

* `FurtherTheory.CutPieces.exists_closedPieces`: the standard surface of genus `g` without `k`
  disjoint open bands is a disjoint union of compact surfaces of types `(h j, n j, 0)`; the numbers
  `n j` add up to `2 k` and the numbers `1 - h j` to `1 - g + k`.
-/

open Set Function Topology Homeomorph AlgebraicTopology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.CutPieces

open Surface

variable {g : ℕ} {ι : Type*} [Finite ι] {b : ι → Circle × ℝ → standard g}

/-- The closed surface without disjoint open bands is the sublevel set of a bordism, whose level
has two circles for each band. -/
theorem exists_bordism_compl_bands (hb : ∀ i, IsOpenEmbedding (b i))
    (hd : Pairwise fun i j => Disjoint (range (b i)) (range (b j))) :
    ∃ (L : BordismB.ClosedOrientedManifold 1)
      (W : BordismB (BordismB.ClosedOrientedManifold.empty 1) L),
      Nonempty (W.carrier ≃ₜ ↥(⋃ i, b i '' (univ ×ˢ Ioo (-1 : ℝ) 1))ᶜ) ∧
        Nat.card (ConnectedComponents L.carrier) = 2 * Nat.card ι := by
  let C : Set ℂ := {w | Real.exp (-2) ≤ ‖w‖} ∩ {w | ‖w‖ ≤ Real.exp 2}
  have hC : IsCompact C := by
    refine (isCompact_closedBall (0 : ℂ) (Real.exp 2)).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const)) fun w hw => ?_
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hw.2
  have h0 : (0 : ℂ) ∉ C := fun h => by
    have h1 : Real.exp (-2) ≤ ‖(0 : ℂ)‖ := h.1
    rw [norm_zero] at h1
    exact not_lt.2 h1 (Real.exp_pos _)
  obtain ⟨F, hF, hloc⟩ := exists_homeomorph_localDiffeomorphAt hb hd hC h0
  have hr : ∀ i, range (fun p => F (b i p)) = range (b i) := fun i => by
    rw [← hF i, ← range_comp]
    rfl
  obtain ⟨f, hf, hreg, hle, hlev⟩ := exists_levelFunction
    (fun i => F.isOpenEmbedding.comp (hb i))
    (fun i j hij => by
      change Disjoint (range fun p => F (b i p)) (range fun p => F (b j p))
      rw [hr, hr]
      exact hd hij)
    (fun i w hw hlog => hloc i w ⟨by
        rw [mem_ofPred_eq, ← Real.le_log_iff_exp_le (norm_pos_iff.2 hw)]
        exact (abs_le.1 hlog).1, by
        rw [mem_ofPred_eq, ← Real.log_le_iff_le_exp (norm_pos_iff.2 hw)]
        exact (abs_le.1 hlog).2⟩)
  have : CompactSpace (standard g) := isCompact_iff_compactSpace.1 (isCompact_standard g)
  obtain ⟨L, W, ⟨eW⟩, ⟨eL⟩⟩ := exists_bordism_sublevel (standardOrientation g) hf hreg
  refine ⟨L, W, ⟨eW.trans (F.symm.subtype fun x => ?_)⟩, ?_⟩
  · have h1 : f x ≤ 0 ↔ x ∈ {x | f x ≤ 0} := Iff.rfl
    rw [mem_ofPred_eq, h1, hle, mem_compl_iff, mem_compl_iff, not_iff_not, mem_iUnion, mem_iUnion]
    refine exists_congr fun i => ?_
    rw [image_comp]
    constructor
    · rintro ⟨y, hy, rfl⟩
      rwa [F.symm_apply_apply]
    · intro h
      exact ⟨_, h, F.apply_symm_apply x⟩
  · -- the level consists of two circles for each band
    have hFb : ∀ i, IsOpenEmbedding (F ∘ b i) := fun i => F.isOpenEmbedding.comp (hb i)
    let D : ι × ℤˣ → Set (standard g) := fun q => range fun z : Circle => F (b q.1 (z, (q.2 : ℤ)))
    have hD : ∀ q : ι × ℤˣ, Continuous fun z : Circle => F (b q.1 (z, (q.2 : ℤ))) := fun q =>
      (hFb q.1).continuous.comp (by fun_prop)
    have hDe : {x | f x = 0} = ⋃ q, D q := by
      rw [hlev]
      ext x
      simp only [mem_iUnion]
      constructor
      · rintro ⟨i, ⟨z, t⟩, ht, rfl⟩
        rcases mul_self_eq_one_iff.1 ((sq t).symm.trans ht) with rfl | rfl
        · exact ⟨(i, 1), z, by simp⟩
        · exact ⟨(i, -1), z, by simp⟩
      · rintro ⟨⟨i, s⟩, z, rfl⟩
        refine ⟨i, (z, (s : ℤ)), ?_, rfl⟩
        rcases Int.units_eq_one_or s with rfl | rfl <;> simp
    rw [FinitePieces.card_connectedComponents_congr (eL.trans (Homeomorph.setCongr hDe)),
      FinitePieces.card_connectedComponents (fun q => isConnected_range (hD q))
        (fun q => (isCompact_range (hD q)).isClosed) fun q q' hq => ?_, Nat.card_prod,
      Nat.card_eq_fintype_card (α := ℤˣ), Fintype.card_units_int, mul_comm]
    refine disjoint_left.2 ?_
    rintro _ ⟨z, rfl⟩ ⟨z', h⟩
    have h1 : b q'.1 (z', ((q'.2 : ℤ) : ℝ)) = b q.1 (z, ((q.2 : ℤ) : ℝ)) := F.injective h
    have h2 : q'.1 = q.1 := by
      by_contra hne
      exact disjoint_left.1 (hd hne) ⟨_, h1⟩ ⟨_, rfl⟩
    rw [h2] at h1
    have h3 : ((q'.2 : ℤ) : ℝ) = ((q.2 : ℤ) : ℝ) := congrArg Prod.snd ((hb q.1).injective h1)
    exact hq (Prod.ext h2.symm (Units.ext (Int.cast_injective h3)).symm)

/-- **The pieces outside disjoint bands.**  The closed surface of genus `g` without `k` disjoint
open bands is a finite disjoint union of compact surfaces of types `(h j, n j, 0)`.  The numbers
`n j` of boundary circles add up to `2 k` and the numbers `1 - h j` to `1 - g + k`. -/
theorem exists_closedPieces (hb : ∀ i, IsOpenEmbedding (b i))
    (hd : Pairwise fun i j => Disjoint (range (b i)) (range (b j))) :
    ∃ (J : Type) (_ : Fintype J) (K : J → Set (standard g)) (h n : J → ℕ),
      (∀ j, IsClosed (K j)) ∧ Pairwise (Disjoint on K) ∧
      ⋃ j, K j = (⋃ i, b i '' (univ ×ˢ Ioo (-1 : ℝ) 1))ᶜ ∧ (∀ j, IsOfType ↥(K j) (h j) (n j) 0) ∧
      ∑ j, n j = 2 * Nat.card ι ∧ ∑ j, (1 - h j : ℤ) = 1 - g + Nat.card ι := by
  classical
  obtain ⟨L, W, ⟨e⟩, hL⟩ := exists_bordism_compl_bands hb hd
  set Q : Set (standard g) := (⋃ i, b i '' (univ ×ˢ Ioo (-1 : ℝ) 1))ᶜ with hQ
  have hQo : IsClosed Q := (isOpen_iUnion fun i =>
    (hb i).isOpenMap _ (isOpen_univ.prod isOpen_Ioo)).isClosed_compl
  have hj : IsEmbedding fun w => (e w : standard g) := IsEmbedding.subtypeVal.comp e.isEmbedding
  have hn : ∑ c, BordismB.endCount W c = 2 * Nat.card ι := by
    have h0 : Fintype.card (ConnectedComponents
        (BordismB.ClosedOrientedManifold.empty 1).carrier) = 0 :=
      Fintype.card_eq_zero_iff.2 ⟨fun c => by
        obtain ⟨y, -⟩ := ConnectedComponents.surjective_coe c
        exact isEmptyElim y⟩
    rw [BordismB.sum_endCount, h0, zero_add, ← Nat.card_eq_fintype_card, hL]
  refine ⟨ConnectedComponents W.carrier, inferInstance,
    fun c => (fun w => (e w : standard g)) '' (ConnectedComponents.mk ⁻¹' {c}),
    BordismB.genus W, BordismB.endCount W, fun c => ?_, fun c c' hc => ?_, ?_, fun c => ?_, hn, ?_⟩
  · exact (((isClosed_discrete {c}).preimage ConnectedComponents.continuous_coe).isCompact.image
      hj.continuous).isClosed
  · refine (disjoint_image_iff hj.injective).2 (disjoint_left.2 fun w hw hw' => hc ?_)
    exact hw.symm.trans hw'
  · rw [← image_iUnion, ← preimage_iUnion, iUnion_of_singleton, preimage_univ, image_univ]
    ext x
    exact ⟨fun ⟨w, hw⟩ => hw ▸ (e w).2, fun hx => ⟨e.symm ⟨x, hx⟩, by simp⟩⟩
  · exact (BordismB.isTyped W c).of_homeomorph (hj.homeomorphImage _)
  · -- the bands do not change the Euler characteristic
    let σ := (Finite.equivFin ι).symm
    let A : Fin (Nat.card ι) → C(Circle × unitInterval, standard g) := fun i =>
      ⟨fun p => b (σ i) (p.1, 2 * (p.2 : ℝ) - 1), (hb (σ i)).continuous.comp (by fun_prop)⟩
    have hA : ∀ i, Injective (A i) := fun i p q hpq => by
      have h := (hb (σ i)).injective hpq
      rw [Prod.mk.injEq] at h
      exact Prod.ext h.1 (Subtype.ext (by linarith [h.2]))
    have hAr : ∀ i p, A i p ∈ range (b (σ i)) := fun i p => ⟨_, rfl⟩
    have hmem : ∀ i p, A i p ∈ Q ↔ p.2 = 0 ∨ p.2 = 1 := fun i p => by
      rw [hQ, mem_compl_iff, mem_iUnion]
      constructor
      · intro h
        by_contra! h'
        have h0 : 0 < (p.2 : ℝ) := lt_of_le_of_ne p.2.2.1 fun h => h'.1 (Subtype.ext h.symm)
        have h1 : (p.2 : ℝ) < 1 := lt_of_le_of_ne p.2.2.2 fun h => h'.2 (Subtype.ext h)
        exact h ⟨σ i, _, ⟨mem_univ _, by constructor <;> simp only <;> linarith⟩, rfl⟩
      · rintro h ⟨i', q, ⟨-, hq⟩, hqp⟩
        obtain rfl : i' = σ i := by
          by_contra hne
          exact disjoint_left.1 (hd hne) ⟨q, hqp⟩ (hAr i p)
        rw [(hb _).injective hqp] at hq
        rcases h with h | h <;> norm_num [h] at hq
    have hcov : Q ∪ ⋃ i, range (A i) = univ := by
      refine eq_univ_of_forall fun x => ?_
      by_cases hx : x ∈ Q
      · exact Or.inl hx
      · rw [hQ, mem_compl_iff, not_not, mem_iUnion] at hx
        obtain ⟨i, ⟨z, t⟩, ⟨-, ht⟩, rfl⟩ := hx
        refine Or.inr (mem_iUnion.2 ⟨σ.symm i, (z, ⟨(t + 1) / 2, ?_, ?_⟩), ?_⟩)
        · linarith [ht.1]
        · linarith [ht.2]
        · change b (σ (σ.symm i)) (z, 2 * ((t + 1) / 2) - 1) = _
          rw [Equiv.apply_symm_apply, mul_div_cancel₀ _ two_ne_zero, add_sub_cancel_right]
    obtain ⟨N, hN⟩ := exists_isHomologyFinite_of_compactSpace (𝓡∂ 2) W.carrier
    have h1 := SkeinStructure.Guts.eulerCharacteristic_eq_of_annuli hQo A
      (fun i => ((A i).continuous.isClosedEmbedding (hA i)).isEmbedding)
      (fun i i' hi => disjoint_left.2 fun x ⟨p, hp⟩ ⟨q, hq⟩ =>
        disjoint_left.1 (hd (σ.injective.ne hi)) (hp ▸ hAr i p) (hq ▸ hAr i' q))
      hcov hmem (hN.of_homeomorph e)
    have hlc : LocallyConnectedSpace W.carrier :=
      ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) W.carrier
    have hχ := fun c => (BordismB.isTyped W c).eulerCharacteristic_eq_of_compact
    choose N' hN' using fun c => (hχ c).1
    have h2 := eulerCharacteristic_eq_sum_components (X := W.carrier)
      (N := Finset.univ.sup N') fun c => (hN' c).mono (Finset.le_sup (Finset.mem_univ c))
    rw [(isOfType_of_homeomorph_standard (.refl _)).eulerCharacteristic_eq_of_compact.2,
      ← eulerCharacteristic_eq_of_homeomorph e, h2, Finset.sum_congr rfl fun c _ => (hχ c).2,
      Finset.sum_sub_distrib, ← Nat.cast_sum, hn] at h1
    have h3 : ∑ c, (2 - 2 * (BordismB.genus W c : ℤ)) = 2 * ∑ c, (1 - BordismB.genus W c : ℤ) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun c _ => by ring
    rw [h3] at h1
    push_cast at h1
    linarith

end FurtherTheory.CutPieces

end
