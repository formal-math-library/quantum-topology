/-
No mixed pairs of discs for a small switch.
-/
import Canon.Lemmas.FloerApplications.Based.PositivityEnergy.Proofs
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Ends.Proofs.LeftRegular
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.Avoided
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.PairTori
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.SwitchSet
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.Proofs.SwitchedPairs

/-!
# No mixed pairs for a small switch

A disc of a scaled split path that avoids the neck is a holomorphic disc of the capped left piece
and a disc of a capped piece scaled by the cut-off of the first.  When the indices add to at most
one and the switch is in a small enough neighbourhood of its tuples, one of the two is constant:
otherwise the first has index one, as the left piece is nice, and the second would be a switched
disc of index at most zero.

## Main results

* `FloerTheory.BorderedUniqueness.notMem_points_leftBased_neck`: left discs avoid the neck.
* `FloerTheory.BorderedUniqueness.exists_switch_forall_eq`: the small neighbourhood.
-/

open scoped Manifold ContDiff Topology ENNReal
open Topology
open Set Metric Filter HeegaardFloer FloerAnalysis BorderedFloer BorderedFloer.Gluing
open FarFloer.Based FloerTheory.BorderedUniqueness.Cap
open Manifold3 (circleSet)
open SymmetricProductSpace (points)

noncomputable section

namespace FloerTheory.BorderedUniqueness

variable {W : PointedMatchedCircle 1} {L : AnalyticBorderedDiagram W.reverse}
  {H : AnalyticBorderedDiagram W} {i : Fin 2}

local instance : Nonempty (GluedSurface L H) := ⟨gluedBasepoint L H⟩

/-- Outside the interior of the left core there is only the part of the glued surface where the
points of left discs are avoided. -/
theorem mem_interior_leftCore_of_notMem {p : GluedSurface L H}
    (hp : p ∉ right L H '' (H.endChart.symm '' closedBall 0 (1 / 8))ᶜ) :
    p ∈ interior (leftCore L H) := by
  rcases exists_outer_or_neck L H p with ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩ | ⟨r, hr, θ, -, rfl⟩
  · exact left_mem_interior_leftCore L H (notMem_disc_of_ball (by norm_num) hx)
  · exact absurd ⟨y, notMem_disc_of_ball (by norm_num) hy, rfl⟩ hp
  refine absurd ?_ hp
  have hr16 : r < 1 := by linarith [hr.2]
  rw [neckAt_eq_right_symm L H ⟨by linarith [hr.1], hr16⟩]
  refine ⟨_, fun h => ?_, rfl⟩
  have hn := norm_neckAt (θ := -θ) (show (0 : ℝ) ≤ 1 / (16 * r) by
    exact div_nonneg zero_le_one (by linarith [hr.1]))
  rw [symm_mem_disc_iff H (hn.trans_lt (by
    rw [div_lt_one (by linarith [hr.1])]; linarith [hr.1])) (by norm_num), hn,
    div_le_iff₀ (by linarith [hr.1])] at h
  linarith [hr.2]

/-- **Left discs avoid the neck.**  The points of a holomorphic disc of the capped left piece
that avoids the basepoint are outside an open set that holds all points outside the interior of
the left core. -/
theorem notMem_points_leftBased_neck {a a' : (leftBased L H i).Generator}
    {ψ : WhitneyClass (torus (range ∘ (leftBased L H i).lower))
      (torus (range ∘ (leftBased L H i).upper)) a.1 a'.1}
    (hfree : IsWFree (range ∘ (leftBased L H i).lower) (range ∘ (leftBased L H i).upper)
      (leftBased L H i).w ψ)
    {v : C(closedBall (0 : ℂ) 1, SymmetricProductSpace (GluedSurface L H) L.genus)}
    (hv : v ∈ moduliSpace 𝓘(ℝ, Fin L.genus → ℂ)
      (complexStructurePath (SymmetricProductSpace (GluedSurface L H) L.genus))
      (torus (range ∘ (leftBased L H i).lower)) (torus (range ∘ (leftBased L H i).upper))
      a.1 a'.1 ψ)
    {p : GluedSurface L H} (hp : p ∈ right L H '' (H.endChart.symm '' closedBall 0 (1 / 8))ᶜ)
    (z : closedBall (0 : ℂ) 1) : p ∉ points (v z) := by
  set V := right L H '' (H.endChart.symm '' closedBall 0 (1 / 8))ᶜ
  have hVo : IsOpen V := (right L H).isOpen_image_of_subset_source
    (isCompact_disc H (by norm_num)).isClosed.isOpen_compl
    fun x hx => mem_right_of_notMem L H (by norm_num) hx
  have hX : Disjoint (circleSet (leftBased L H i).upper) V := by
    refine disjoint_left.2 ?_
    rintro q hq ⟨y, hy, rfl⟩
    obtain ⟨j, s, hs⟩ := mem_iUnion.1 hq
    exact left_ne_right L H (beta_notMem L j s) (mem_right_of_notMem L H (by norm_num) hy) hs
  refine notMem_points_of_standard ?_ hv hVo (fun _ _ _ _ _ => rfl) (fun q hq hqa hqb => ?_) hp
    (fun h => ?_) z
  · simp only [Function.comp_apply, iUnion_union_distrib, compl_union]
    exact (dense_compl_iUnion_range (leftBased L H i).isCurveFamily_lower).inter_of_isOpen_right
      (dense_compl_iUnion_range (leftBased L H i).isCurveFamily_upper)
      (isClosed_iUnion_of_finite fun k => ((leftBased L H i).isClosed_circles k).2).isOpen_compl
  · have hqo : q ∈ (circleSet (leftLower L H i) ∪ circleSet (leftBased L H i).upper)ᶜ :=
      fun h => h.elim (fun h => (mem_iUnion.1 h).elim fun k hk => hqa k hk)
        fun h => (mem_iUnion.1 h).elim fun k hk => hqb k hk
    have hw := basepoint_mem_connectedComponentIn_left L H i ⟨le_rfl, by norm_num⟩ hX hq hqo
    refine CLS.hasClassMultiplicity_of_mem_connectedComponentIn
      (fun k => ((leftBased L H i).isClosed_circles k).1)
      (fun k => ((leftBased L H i).isClosed_circles k).2)
      (p := gluedBasepoint L H) ?_ ?_ ((hfree 0 0).2 rfl)
    · rw [iUnion_union_distrib]
      exact connectedComponentIn_subset _ _ hw
    · rw [iUnion_union_distrib]
      exact connectedComponentIn_eq hw ▸ mem_connectedComponentIn hqo
  · obtain ⟨r, hr, hra⟩ := a'.2.2
    obtain ⟨k, rfl⟩ := SymmetricProductSpace.mem_points_mk.1 (hra ▸ h)
    exact disjoint_left.1 hX (mem_iUnion.2 ⟨k, hr k⟩) hp

variable {M : Set (GluedSurface L H)} (A : AnalyticData (gluedBased L H)) (hA : A.marked = M)
  {D₁ : (i : Fin 2) → AnalyticData (cappedBased L H i)}
  {J₁ : EndomorphismPath 𝓘(ℝ, Fin H.genus → ℂ)
    (SymmetricProductSpace (gluedBased L H).Surface H.genus)}

include A hA

/-- The switch set holds no generator of the capped left piece. -/
theorem generator_notMem_switchSet (g : (leftBased L H i).Generator) :
    g.1 ∉ switchSet L H M := by
  rintro (⟨p, hp, hpM⟩ | hnd)
  · obtain ⟨r, hr, hrg⟩ := g.2.2
    obtain ⟨k, rfl⟩ := SymmetricProductSpace.mem_points_mk.1 (hrg ▸ hp)
    rcases hpM with hM | hC
    · exact disjoint_left.1 A.isData.2.1 (hA.symm ▸ hM) (mem_iUnion.2 ⟨pieceUpper L H (.inl k),
        .inr ((congrArg range (upper_pieceUpper L H (.inl k))).ge (hr k))⟩)
    · obtain ⟨s, hs⟩ := hr k
      exact hC (hs ▸ left_mem_interior_leftCore L H (notMem_disc L (beta_notMem L k s)
        (closedBall_subset_ball (by norm_num))))
  · exact hnd (nodup_points_of_mem_torus (leftBased L H i).isCurveFamily_upper g.2.2)

variable (hL : IsNiceBordered L) (hLa : L.IsAdmissible) (hC : ∀ i, (cappedBased L H i).IsAdmissible)
  (hJ₁ : IsGoodRight L H D₁ J₁)

include hL hLa hC hJ₁

/-- **No mixed pairs for a small switch.**  A small enough neighbourhood of the switch set keeps
away from the generators of the capped left pieces and has this: two discs, the second scaled by a
cut-off of the first that is one outside it, have indices of sum at least two unless one is
constant. -/
theorem exists_switch_forall_eq :
    ∃ V, IsOpen V ∧ switchSet L H M ⊆ V ∧
      (∀ i, ∀ g : (leftBased L H i).Generator, g.1 ∉ closure V) ∧
      ∀ χ : SymmetricProductSpace (GluedSurface L H) L.genus → ℝ,
        ContMDiff 𝓘(ℝ, Fin L.genus → ℂ) 𝓘(ℝ, ℝ) ∞ χ → (∀ x, χ x ∈ Icc (0 : ℝ) 1) →
        (∀ x ∉ V, χ x = 1) →
      ∀ (i : Fin 2) (a a' : (leftBased L H i).Generator) (b b' : (cappedBased L H i).Generator)
        (v : C(closedBall (0 : ℂ) 1, SymmetricProductSpace (GluedSurface L H) L.genus))
        (ψ : WhitneyClass (torus (range ∘ (leftBased L H i).lower))
          (torus (range ∘ (leftBased L H i).upper)) a.1 a'.1) (μ : ℤ),
        v ∈ moduliSpace 𝓘(ℝ, Fin L.genus → ℂ)
          (complexStructurePath (SymmetricProductSpace (GluedSurface L H) L.genus))
          (torus (range ∘ (leftBased L H i).lower)) (torus (range ∘ (leftBased L H i).upper))
          a.1 a'.1 ψ →
        IsWFree (range ∘ (leftBased L H i).lower) (range ∘ (leftBased L H i).upper)
          (leftBased L H i).w ψ →
        IsMaslovIndex (range ∘ (leftBased L H i).lower) (range ∘ (leftBased L H i).upper) ψ μ →
      ∀ (w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace (GluedSurface L H) H.genus))
        (hw : IsWhitneyDisk (TR.lowerTorus (cappedBased L H i))
          (TR.upperTorus (cappedBased L H i)) b.1 b'.1 w) (ν : ℤ),
        IsWFree (range ∘ (cappedBased L H i).lower) (range ∘ (cappedBased L H i).upper)
          (cappedBased L H i).w (Quot.mk _ ⟨w, hw⟩ : WhitneyClass
            (TR.lowerTorus (cappedBased L H i)) (TR.upperTorus (cappedBased L H i)) b.1 b'.1) →
        IsMaslovIndex (range ∘ (cappedBased L H i).lower) (range ∘ (cappedBased L H i).upper)
          (Quot.mk _ ⟨w, hw⟩ : WhitneyClass
            (TR.lowerTorus (cappedBased L H i)) (TR.upperTorus (cappedBased L H i)) b.1 b'.1) ν →
        IsScaledDisc (D := cappedBased L H i) J₁ (fun z => χ (diskExtension v z)) w →
        μ + ν ≤ 1 → (∀ z, v z = a.1) ∨ ∀ z, w z = b.1 := by
  classical
  have : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
  have : CompactSpace (GluedSurface L H) := inferInstanceAs (CompactSpace (gluedBased L H).Surface)
  have : T2Space (GluedSurface L H) := inferInstanceAs (T2Space (gluedBased L H).Surface)
  set X := SymmetricProductSpace (GluedSurface L H) L.genus
  have : CompactSpace X :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  have : CompactSpace (SymmetricProductSpace (GluedSurface L H) H.genus) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  set Q := switchSet L H M
  have hQ : IsClosed Q := isClosed_switchSet (hA ▸ A.isData.1)
  set C₀ := {q : X | ∀ p ∈ points q, p ∉ right L H '' (H.endChart.symm '' closedBall 0 (1 / 8))ᶜ}
  have hC₀ : IsClosed C₀ := by
    rw [← isOpen_compl_iff]
    convert Bubble.isOpen_setOf_exists_mem (d := L.genus)
      ((right L H).isOpen_image_of_subset_source
        (isCompact_disc H (ρ := 1 / 8) (by norm_num)).isClosed.isOpen_compl
        fun x hx => mem_right_of_notMem L H (by norm_num) hx) using 1
    ext q
    simp only [C₀, mem_compl_iff, mem_ofPred_eq, not_forall, not_not, exists_prop]
    rfl
  choose U hUo hQU hU using fun i => exists_isOpen_forall_eq_of_switched (B := cappedBased L H i)
    (D := leftBased L H i) (nonempty_analyticData (leftBased L H i)).some
    (isAdmissible_leftBased L H i hLa) hC₀ hQ (fun g => generator_notMem_switchSet A hA g)
    (P := M) (hA ▸ A.isData.1)
    (fun p hp h => by
      rcases h with h | h <;> obtain ⟨k, hk⟩ := mem_iUnion.1 h
      · exact disjoint_left.1 A.isData.2.1 (hA.symm ▸ hp) (mem_iUnion.2
          ⟨pieceLower L H i (.inl k), .inl ((congrArg range (congrArg (lowerCircle L H)
            (Equiv.apply_symm_apply (lowerIndex L H) _))).ge hk)⟩)
      · exact disjoint_left.1 A.isData.2.1 (hA.symm ▸ hp) (mem_iUnion.2
          ⟨pieceUpper L H (.inl k),
            .inr ((congrArg range (upper_pieceUpper L H (.inl k))).ge hk)⟩))
    (fun q hq => by
      obtain ⟨hq₀, ⟨p, hp, hpM | hpC⟩ | hnd⟩ := hq
      · exact .inr ⟨p, hpM, hp⟩
      · exact absurd (mem_interior_leftCore_of_notMem (hq₀ p hp)) hpC
      · exact .inl hnd)
    (D₁ i) (hC i) (hJ₁.2 i).1
    (fun x y ψ hf u hu hnc => by
      obtain ⟨μ, hμ⟩ := (TR.existsUnique_isMaslovIndex ψ).exists
      refine ⟨μ, ?_, hμ⟩
      by_contra hlt
      obtain ⟨_, _, _, _, _, _, -, _, -, -, -, -, h1⟩ := Persistence.exists_regular_chart (D₁ i)
        (J₀ := ⟨J₁, (hJ₁.2 i).1⟩) (p := 4) (by norm_num) (by norm_num)
        (TR.hasDiscIndex_of_smooth (by norm_num) (by norm_num) (TR.hasSmoothDiscs (D₁ i)))
        (fun c c' v hv => isSmoothUpToBoundary_and_hasExponentialEnds_of_isPath (D₁ i)
          (hJ₁.2 i).1 hv.1 hv.2) hu hnc ((hJ₁.2 i).2 x y ψ μ (by omega) hf hμ u hu hnc) hμ
      exact hlt h1)
  have : ∀ i, Finite (leftBased L H i).Generator := fun i => (leftBased L H i).finite_generator
  have : NormalSpace (SymmetricProductSpace (gluedBased L H).Surface L.genus) :=
    inferInstanceAs (NormalSpace X)
  obtain ⟨Ve, hVe, hQVe, hVeg⟩ := normal_exists_closure_subset hQ
    (finite_range fun t : Σ i : Fin 2, (leftBased L H i).Generator => (t.2.1 : X)
      ).isClosed.isOpen_compl fun q hq ⟨t, ht⟩ =>
        generator_notMem_switchSet A hA t.2 ((show (t.2.1 : X) = q from ht).symm ▸ hq)
  refine ⟨(⋂ i, U i) ∩ Ve, (isOpen_iInter_of_finite hUo).inter hVe,
    subset_inter (subset_iInter hQU) hQVe,
    fun i g hg => hVeg (closure_mono inter_subset_right hg) ⟨⟨i, g⟩, rfl⟩,
    fun χ hχ hI h1 i a a' b b' v ψ μ hv hfree hμ w hw ν hwfree hν hscaled hsum => ?_⟩
  refine or_iff_not_imp_left.2 fun hva => ?_
  -- the left disc has index one
  have hμ1 : 1 ≤ μ := by
    by_contra hlt
    have hcap : ∃ y : H.Generator, i ∈ H.occupied y :=
      have ⟨eC, _⟩ := exists_cappedGenerator_equiv L H i
      ⟨(eC b).1, (eC b).2⟩
    obtain ⟨G, hG⟩ := exists_metric_forall_domain_nonneg_and_energy_le (leftBased L H i)
    obtain ⟨AD⟩ := nonempty_analyticData (leftBased L H i)
    obtain ⟨f, hf, hpos, hconst⟩ :=
      (hG AD _ AD.isPath_complexStructurePath a a' ψ).1 v hv
    have hw0 : f (gluedBasepoint L H) = 0 :=
      (hf.isWFree_iff fun m => (leftBased L H i).w_notMem m).1 hfree ⟨0, Nat.one_pos⟩
    rcases eq_zero_or_polygon_leftBased hL hcap hf
        (fun q hq => hpos q hq) hw0 hμ (by omega) with hf0 | ⟨h1, -⟩
    · exact hva (hconst fun q hq => hf0 q hq)
    · omega
  -- so the right disc is a switched disc of index at most zero
  exact hU i χ hχ hI (fun q hq => h1 q fun h => hq (mem_iInter.1 h.1 i)) a a' ψ v hfree hv
    (fun z p hp hpV => notMem_points_leftBased_neck hfree hv hpV z hp) b b' _ w ⟨hw, rfl⟩ hwfree
    hscaled fun ν' hν' => by
      have := (TR.existsUnique_isMaslovIndex (D := cappedBased L H i)
        (Quot.mk _ ⟨w, hw⟩)).unique hν' hν
      omega

end FloerTheory.BorderedUniqueness

end
