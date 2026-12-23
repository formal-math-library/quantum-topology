/-
Lemmas only: the block of triangles of a step back along a slide of lower circles.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Cap.BandBlock
import Canon.Lemmas.FloerTheory.BorderedUniqueness.HasUnitCycle
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.Supply.Parameters
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.Supply.Proofs.RotatedThin
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.Supply.Proofs.ThinMarks
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.Supply.UpperStep

/-!
# The block of a lower step

In the two triples of a slide of lower circles the upper circles stay and both lower families run
through the neck.  Disjoint band cores of an arc have disjoint places, and outside them finitely
many test points meet every region.  At given places and test points, regions of small translates
in the left place are thin triangles, further marks off them may be added, and the scaled products
of a right family form a block of triangles.  The thin triangles leave the left core only at times
off their upper side, where the right family has to be `i`.

## Main results

* `FloerTheory.BorderedUniqueness.blockMap_congr_sets`: the scaled product depends only on the cores.
* `FloerTheory.BorderedUniqueness.Cap.IsNeckBands.exists_lowerPlaces`: places and test points.
* `FloerTheory.BorderedUniqueness.Cap.exists_isTriangleBlock_lower`: the block at given places.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Metric SymmetricProductSpace HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
open Manifold3 BorderedFloer BorderedFloer.Gluing

noncomputable section

namespace FloerTheory.BorderedUniqueness

section Congr

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]

/-- The scaled product depends on the open sets only through the cores. -/
theorem blockMap_congr_sets {dL dR : ℕ} {U W U' W' : Set S} (hU : IsOpen U) (hW : IsOpen W)
    (hd : Disjoint U W) (hU' : IsOpen U') (hW' : IsOpen W') (hd' : Disjoint U' W') {C K : Set S}
    (hCU : C ⊆ U) (hCU' : C ⊆ U') (hKW : K ⊆ W) (hKW' : K ⊆ W')
    {χ : SymmetricProductSpace S dL → ℝ} (hχ : ∀ x, (∃ p ∈ points x, p ∉ C) → χ x = 0)
    {J : ∀ x : SymmetricProductSpace S dR,
      TangentSpace 𝓘(ℝ, Fin dR → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin dR → ℂ) x}
    (hJ : ∀ y : SymmetricProductSpace S dR, (∃ p ∈ points y, p ∉ K) →
      ∀ v : Fin dR → ℂ, J y v = Complex.I • v) :
    blockMap hU hW hd χ J = blockMap hU' hW' hd' χ J := by
  funext y
  refine ContinuousLinearMap.ext fun v => ?_
  by_cases hy : y ∈ Stab.appendTuple '' coreBox (dL := dL) (dR := dR) C K
  · obtain ⟨q, hq, rfl⟩ := hy
    have hs := coreBox_subset_source hU hW hd hCU hKW hq
    obtain ⟨u, rfl⟩ : ∃ u, appendDeriv q u = v := ⟨_, (appendDeriv_inverse hU hW hd hs).2 v⟩
    exact (blockMap_apply hU hW hd hs u.1 u.2).trans (blockMap_apply hU' hW' hd'
      (coreBox_subset_source hU' hW' hd' hCU' hKW' hq) u.1 u.2).symm
  · exact (blockPath_apply_of_notMem (J := fun _ => J) hU hW hd (fun _ _ => hJ) hχ
      (left_mem_Icc.2 zero_le_one) hy v).trans
        (blockPath_apply_of_notMem (J := fun _ => J) hU' hW' hd' (fun _ _ => hJ) hχ
          (left_mem_Icc.2 zero_le_one) hy v).symm

variable {S' : Type*} [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S'] [Nonempty S']
  {d m : ℕ}

/-- A block uses the structures on the punctured triangle only. -/
theorem IsTriangleBlock.congr {e : OpenPartialHomeomorph S S'} {U : Set S'}
    {a b c : Fin d → Circle → S} {k' : ℕ} {wR : Fin k' → S}
    {A B Γ : Fin (d + m) → Circle → S'} {k : ℕ} {w : Fin k → S'}
    {α β γ : Fin m → Circle → S'} {xL yL vL : Fin m → S'}
    {Ψ : Fin m → C(closedBall (0 : ℂ) 1, S')}
    {KR : ℂ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
    {J J' : ℂ → ∀ x : SymmetricProductSpace S' (d + m),
      TangentSpace 𝓘(ℝ, Fin (d + m) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (d + m) → ℂ) x}
    (h : IsTriangleBlock e U a b c wR A B Γ w α β γ xL yL vL Ψ KR J)
    (hJ : ∀ z ∈ puncturedTriangle, J z = J' z) :
    IsTriangleBlock e U a b c wR A B Γ w α β γ xL yL vL Ψ KR J' := by
  have hball : ∀ z ∈ ball (0 : ℂ) 1, J z = J' z := fun z hz =>
    hJ z (ball_subset_puncturedTriangle hz)
  have hstd : ∀ {p : S'}, Stab.IsFamilyStandardNear J p → Stab.IsFamilyStandardNear J' p :=
    fun ⟨O, hO, hp, hv⟩ => ⟨O, hO, hp, fun z hz s hs v => hball z hz ▸ hv z hz s hs v⟩
  exact { h with
    confining := { h.confining with
      standard := fun p hp => hstd (h.confining.standard p hp)
      standard_w := fun i => hstd (h.confining.standard_w i) }
    triangular := fun z hz q hq => hball z hz ▸ h.triangular z hz q hq
    product := by
      obtain ⟨O, hO, hΨ, hp⟩ := h.product
      exact ⟨O, hO, hΨ, fun z hz => hJ z hz ▸ hp z hz⟩ }

end Congr

namespace Cap

variable {W : PointedMatchedCircle 1} {L : AnalyticBorderedDiagram W.reverse}
  {H : AnalyticBorderedDiagram W}

/-- A family in two parts with the second renumbered is the family renumbered. -/
theorem exists_perm_append_comp {d m : ℕ} {T : Type*} (a : Fin d → T) (b : Fin m → T)
    (σ : Equiv.Perm (Fin m)) :
    ∃ e : Equiv.Perm (Fin (d + m)), Fin.append a (b ∘ σ) = Fin.append a b ∘ e := by
  refine ⟨finSumFinEquiv.permCongr (Equiv.sumCongr (Equiv.refl _) σ), funext fun k => ?_⟩
  refine Fin.addCases (fun j => ?_) (fun j => ?_) k <;> simp [Equiv.permCongr_apply]

namespace IsNeckBands

variable {K₀ : Set (GluedSurface L H)} {G : Fin (L.genus + H.genus) → ℝ × ℝ → GluedSurface L H}
  (hG : IsNeckBands L H K₀ G) (i : Fin 2)

local instance : Nonempty (GluedSurface L H) := ⟨gluedBasepoint L H⟩

omit hG in
/-- The left upper circles with the order of a lower step and those of the piece. -/
theorem upperPart_spec (σ : Equiv.Perm (Fin L.genus)) :
    IsCurveFamily (Fin.append (cappedBased L H i).upper (leftUpper L H ∘ σ)) ∧
      circleSet (Fin.append (cappedBased L H i).upper (leftUpper L H ∘ σ)) =
        circleSet (upperCircle L H) ∧
      circleSet (leftUpper L H ∘ σ) = circleSet (leftUpper L H) ∧
      (∀ l, range (leftUpper L H l) ⊆ interior (leftCore L H)) ∧
      circleSet (cappedBased L H i).upper ⊆ interior (rightCore L H) := by
  have hswap : Function.Bijective (Sum.swap : Fin H.genus ⊕ Fin L.genus → _) :=
    ⟨Sum.swap_leftInverse.injective, Sum.swap_rightInverse.surjective⟩
  have hs := hswap.comp (finSumFinEquiv (m := H.genus) (n := L.genus)).symm.bijective
  obtain ⟨e, heq⟩ := exists_perm_append_comp (cappedBased L H i).upper (leftUpper L H) σ
  have he : Fin.append (cappedBased L H i).upper (leftUpper L H ∘ σ) =
      upperCircle L H ∘ (Sum.swap ∘ finSumFinEquiv.symm ∘ e) := by
    rw [heq, append_upper]
    rfl
  have hf := hs.comp e.bijective
  have hP := isSplitPiece_cappedBased L H i
  refine ⟨he ▸ isCurveFamily_upperCircle L H hf.1, ?_,
    σ.surjective.iUnion_comp fun l => range (leftUpper L H l), fun l => ?_,
    iUnion_subset fun k => hP.upper_subset k⟩
  · rw [he]
    exact circleSet_comp (upperCircle L H) (Equiv.ofBijective _ hf)
  · exact (congrArg range (upper_pieceUpper L H (.inl l)).symm).trans_subset (hP.upper_left l)

include hG

/-- **Places of the band cores for two lower families.**  Disjoint band cores have disjoint open
places without the basepoint, with finitely many test points for each region of the two families
and the upper circles, and of their parts in the capped piece, that leaves the places. -/
theorem exists_lowerPlaces {ε δ : ℝ} (hδ : δ < 1)
    (hd : Disjoint (rightBandCore L H G i ε δ) (leftBandCore L H G i ε δ))
    {a b : Fin H.genus → Circle → GluedSurface L H}
    {α β : Fin L.genus → Circle → GluedSurface L H} (hA : IsCurveFamily (Fin.append a α))
    (hB : IsCurveFamily (Fin.append b β)) (hAB : Crosses (Fin.append a α) (Fin.append b β))
    {X : Set (GluedSurface L H)} (hXd : Dense Xᶜ) :
    let C := circleSet (Fin.append a α) ∪ circleSet (Fin.append b β) ∪
      circleSet (upperCircle L H)
    let C' := circleSet a ∪ circleSet b ∪ circleSet (cappedBased L H i).upper
    ∃ U V Q Q' : Set (GluedSurface L H), IsOpen U ∧ IsOpen V ∧ Disjoint U V ∧
      rightBandCore L H G i ε δ ⊆ V ∧ leftBandCore L H G i ε δ ⊆ U ∧
      gluedBasepoint L H ∉ U ∪ V ∧ Q.Finite ∧
      Disjoint Q (U ∪ V ∪ leftBandCore L H G i ε δ ∪ X ∪ C) ∧
      Q'.Finite ∧ Disjoint Q' (V ∪ X ∪ C') ∧
      (∀ p ∉ V ∪ U, ∀ᶠ q in 𝓝 p, q ∈ Cᶜ → ∃ z ∈ Q, q ∈ connectedComponentIn Cᶜ z) ∧
      ∀ p ∉ V, ∀ᶠ q in 𝓝 p, q ∈ C'ᶜ → ∃ z ∈ Q', q ∈ connectedComponentIn C'ᶜ z := by
  intro C C'
  have : CompactSpace (GluedSurface L H) := (isOfType_gluedSurface L H).compactSpace
  set R := rightBandCore L H G i ε δ
  set R' := leftBandCore L H G i ε δ
  have hR : IsCompact R := hG.isCompact_rightBandCore i ε δ
  have hR' : IsCompact R' := hG.isCompact_leftBandCore i ε δ
  have hup : IsClosed (circleSet (upperCircle L H)) := isClosed_iUnion_of_finite fun j =>
    (isCompact_range ((upperCircle_spec L H).1 j).isEmbedding.continuous).isClosed
  obtain ⟨Q, hQf, hQd, hQ⟩ := exists_finite_meets_of_crosses hA hB hAB hup (hR.union hR').isClosed
    (upper_subset_interior (G := G) i ε δ) hXd
  obtain ⟨Q', hQ'f, hQ'd, hQ'⟩ := exists_finite_meets_of_crosses (isCurveFamily_of_append hA)
    (isCurveFamily_of_append hB) (crosses_of_append hAB)
    (E := circleSet (cappedBased L H i).upper)
    (isClosed_iUnion_of_finite fun j =>
      (isCompact_range ((cappedBased L H i).isCurveFamily_upper.continuous j)).isClosed)
    hR.isClosed ((upperPart_spec i 1).2.2.2.2.trans (interior_mono subset_union_left)) hXd
  obtain ⟨V₀, U₀, hV₀, hU₀, hRV, hR'U, hVU⟩ := SeparatedNhds.of_isCompact_isCompact hR hR' hd
  have hb := hG.basepoint_notMem_bandCores i (ε := ε) hδ
  have hQR : ∀ z ∈ Q, z ∉ R ∪ R' := fun z hz h =>
    disjoint_left.1 hQd hz (Or.inl (Or.inl h))
  have hQ'R : ∀ z ∈ Q', z ∉ R := fun z hz h => disjoint_left.1 hQ'd hz (Or.inl (Or.inl h))
  have hRV' : R ⊆ V₀ \ insert (gluedBasepoint L H) (Q ∪ Q') := fun x hx => ⟨hRV hx, by
    rintro (rfl | h | h)
    exacts [hb (Or.inl hx), hQR x h (Or.inl hx), hQ'R x h hx]⟩
  have hR'U' : R' ⊆ U₀ \ insert (gluedBasepoint L H) Q := fun x hx => ⟨hR'U hx, by
    rintro (rfl | h)
    exacts [hb (Or.inr hx), hQR x h (Or.inr hx)]⟩
  refine ⟨U₀ \ insert (gluedBasepoint L H) Q, V₀ \ insert (gluedBasepoint L H) (Q ∪ Q'),
    Q, Q', hU₀.sdiff (hQf.insert _).isClosed,
    hV₀.sdiff ((hQf.union hQ'f).insert _).isClosed,
    hVU.symm.mono sdiff_subset sdiff_subset, hRV', hR'U',
    ?_, hQf, ?_, hQ'f, ?_, fun p hp => ?_, fun p hp => ?_⟩
  · rintro (⟨-, h⟩ | ⟨-, h⟩) <;> exact h (mem_insert _ _)
  · refine disjoint_left.2 fun z hz h => ?_
    rcases h with (((⟨-, h⟩ | ⟨-, h⟩) | h) | h) | h
    exacts [h (mem_insert_of_mem _ hz), h (mem_insert_of_mem _ (Or.inl hz)),
      hQR z hz (Or.inr h), disjoint_left.1 hQd hz (Or.inl (Or.inr h)),
      disjoint_left.1 hQd hz (Or.inr h)]
  · refine disjoint_left.2 fun z hz h => ?_
    rcases h with (⟨-, h⟩ | h) | h
    exacts [h (mem_insert_of_mem _ (Or.inr hz)), disjoint_left.1 hQ'd hz (Or.inl (Or.inr h)),
      disjoint_left.1 hQ'd hz (Or.inr h)]
  · have hpR : p ∉ R ∪ R' := fun h => hp (h.imp (fun h' => hRV' h') fun h' => hR'U' h')
    filter_upwards [(hR.union hR').isClosed.isOpen_compl.mem_nhds hpR] with q hq hqC
    obtain ⟨z, hz, hzq⟩ := hQ q hqC fun h => hq (interior_subset h)
    exact ⟨z, hz, connectedComponentIn_eq hzq ▸ mem_connectedComponentIn hqC⟩
  · filter_upwards [hR.isClosed.isOpen_compl.mem_nhds fun h => hp (hRV' h)] with q hq hqC
    obtain ⟨z, hz, hzq⟩ := hQ' q hqC fun h => hq (interior_subset h)
    exact ⟨z, hz, connectedComponentIn_eq hzq ▸ mem_connectedComponentIn hqC⟩

end IsNeckBands

local instance : Nonempty (GluedSurface L H) := ⟨gluedBasepoint L H⟩

/-- **The block of a lower step.**  Two disjoint places hold the cores and miss the basepoint, and
given test points meet the regions that leave them.  Thin marks in the left place and a compact set
of times off the upper side depend on the regions alone.  With any further marks in the left place
off the regions, every open set of times that holds these and the passage times of the marks has
small switches that give blocks free at the given, thin and further marks. -/
theorem exists_isTriangleBlock_lower (i : Fin 2) {U V : Set (GluedSurface L H)} (hU : IsOpen U)
    (hV : IsOpen V) (hUV : Disjoint U V) (hCU : leftCore L H ⊆ U) (hCV : rightCore L H ⊆ V)
    (hb : gluedBasepoint L H ∉ U ∪ V)
    (σ : Equiv.Perm (Fin L.genus)) {a b : Fin H.genus → Circle → GluedSurface L H}
    {α β : Fin L.genus → Circle → GluedSurface L H}
    (hA : IsCurveFamily (Fin.append a α)) (hB : IsCurveFamily (Fin.append b β))
    (hAB : Crosses (Fin.append a α) (Fin.append b β))
    (hBC : Crosses (Fin.append b β) (Fin.append (cappedBased L H i).upper (leftUpper L H ∘ σ)))
    (hAC : Crosses (Fin.append a α) (Fin.append (cappedBased L H i).upper (leftUpper L H ∘ σ)))
    (hsmooth : ∀ l, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ (fun θ : ℝ => α l (Circle.exp θ)) ∧
      ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => β l (Circle.exp θ))
    (hbase : gluedBasepoint L H ∉
      circleSet (Fin.append a α) ∪ circleSet (Fin.append b β))
    (h3 : circleSet α ∩ circleSet β ∩ circleSet (leftUpper L H) = ∅)
    {S E : Fin L.genus → Set (GluedSurface L H)} {Φ : Fin L.genus → GluedSurface L H → ℂ}
    {Ψ : Fin L.genus → ℂ → GluedSurface L H}
    {φ : Fin L.genus → OpenPartialHomeomorph (GluedSurface L H) ℂ}
    (hreg : ∀ l, HS.IsTranslateRegion (circleSet (leftUpper L H)) (leftUpper L H (σ l)) (α l) (β l)
      (S l) (E l) (Φ l) (Ψ l) (φ l))
    (hdisj : Pairwise (Function.onFun Disjoint S)) (hSU : ∀ l, S l ⊆ U)
    (hother : ∀ l, ∀ p ∈ S l, p ∈ circleSet α ∪ circleSet β → p ∈ range (α l) ∪ range (β l))
    {Q₀ Q' : Set (GluedSurface L H)} (hQ₀ : Q₀.Finite)
    (hQ₀d : Disjoint Q₀ (U ∪ V ∪ (circleSet (Fin.append a α) ∪ circleSet (Fin.append b β) ∪
      circleSet (upperCircle L H))))
    (hQ'f : Q'.Finite)
    (hQ'd : Disjoint Q' (V ∪ (circleSet a ∪ circleSet b ∪ circleSet (cappedBased L H i).upper)))
    (hregG : ∀ p ∉ V ∪ U, ∀ᶠ q in 𝓝 p,
      q ∈ (circleSet (Fin.append a α) ∪ circleSet (Fin.append b β) ∪
        circleSet (upperCircle L H))ᶜ →
      ∃ z ∈ Q₀, q ∈ connectedComponentIn (circleSet (Fin.append a α) ∪
        circleSet (Fin.append b β) ∪ circleSet (upperCircle L H))ᶜ z)
    (hregP : ∀ p ∉ V, ∀ᶠ q in 𝓝 p,
      q ∈ (circleSet a ∪ circleSet b ∪ circleSet (cappedBased L H i).upper)ᶜ →
      ∃ z ∈ Q', q ∈ connectedComponentIn
        (circleSet a ∪ circleSet b ∪ circleSet (cappedBased L H i).upper)ᶜ z)
    {X : Set (GluedSurface L H)} (hXi : interior X = ∅) :
    let C := circleSet (Fin.append a α) ∪ circleSet (Fin.append b β) ∪
      circleSet (upperCircle L H)
    ∃ (Ψ' : Fin L.genus → C(closedBall (0 : ℂ) 1, GluedSurface L H))
      (Q₁ : Set (GluedSurface L H)) (Ω : Set ℂ),
      Q₁.Finite ∧ Q₁ ⊆ U ∧ Disjoint Q₁ (X ∪ C) ∧ (∀ l, Disjoint (S l) Q₁) ∧
      (∀ l z, Ψ' l z ∈ S l) ∧ IsCompact Ω ∧ Ω ⊆ closedBall 0 1 ∧
      (∀ z ∈ Ω, ‖z‖ = 1 → z.re ≤ 0 → z.im < 0) ∧
      ∀ O : Set (GluedSurface L H), O.Finite → O ⊆ U → (∀ l, Disjoint (S l) O) → Disjoint O C →
      ∀ M : Set (GluedSurface L H), M.Finite → Q₀ ∪ Q₁ ∪ O ⊆ M →
        Disjoint M (circleSet α ∪ circleSet β ∪ circleSet (leftUpper L H)) →
        ∃ Z : Set ℂ, Z.Finite ∧ Z ⊆ ball (0 : ℂ) 1 ∧ ∀ T : Set ℂ, IsOpen T → Z ∪ Ω ⊆ T →
          ∃ N : Set (SymmetricProductSpace (GluedSurface L H) L.genus), IsClosed N ∧
            switchSet L H M ⊆ interior N ∧
            ∀ {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
                fun p : GluedSurface L H => TangentSpace 𝓘(ℝ, ℂ) p},
            (∀ (p : GluedSurface L H) (u w : ℂ),
              g.inner p (Complex.I * u) (Complex.I * w) = g.inner p u w) →
            ∀ {V₀ : Set (SymmetricProductSpace (GluedSurface L H) H.genus)}, IsOpen V₀ →
            SymmetricProductSpace.mk ''
              {p : Fin H.genus → GluedSurface L H | ¬ Function.Injective p} ⊆ V₀ →
            ∀ {KR : ℂ → ∀ x : SymmetricProductSpace (GluedSurface L H) H.genus,
              TangentSpace 𝓘(ℝ, Fin H.genus → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin H.genus → ℂ) x},
            (∀ z ∈ puncturedTriangle,
              IsNearlySymmetricPathFor SymmetricProductSpace.mk V₀ g fun _ => KR z) →
            (∀ z ∈ puncturedTriangle, ∀ y : SymmetricProductSpace (GluedSurface L H) H.genus,
              (∃ p ∈ points y, p ∉ rightCore L H) → ∀ u : Fin H.genus → ℂ,
                KR z y u = Complex.I • u) →
            (∀ z ∈ T ∩ puncturedTriangle, ∀ y (u : Fin H.genus → ℂ),
              KR z y u = Complex.I • u) →
            ∀ {χ : SymmetricProductSpace (GluedSurface L H) L.genus → ℝ},
            ContMDiff 𝓘(ℝ, Fin L.genus → ℂ) 𝓘(ℝ, ℝ) ∞ χ → (∀ q, χ q ∈ Icc (0 : ℝ) 1) →
            ∀ {V₁ : Set (SymmetricProductSpace (GluedSurface L H) L.genus)}, IsOpen V₁ →
            SymmetricProductSpace.mk ''
              {p : Fin L.genus → GluedSurface L H | ¬ Function.Injective p} ⊆ V₁ →
            (∀ q ∈ V₁, χ q = 0) → (∀ q, (∃ p ∈ points q, p ∉ leftCore L H) → q ∈ V₁) →
            (∀ q, (∃ p ∈ points q, p ∈ M) → q ∈ V₁) → (∀ q ∉ interior N, χ q = 1) →
            ∃ (k : ℕ) (w : Fin k → GluedSurface L H) (k' : ℕ) (wR : Fin k' → GluedSurface L H),
              range w = insert (gluedBasepoint L H) (Q₀ ∪ Q₁ ∪ O) ∧
              range wR = insert (gluedBasepoint L H) Q' ∧
              IsTriangleBlock (OpenPartialHomeomorph.ofSet V hV) U a b (cappedBased L H i).upper wR
                (Fin.append a α) (Fin.append b β)
                (Fin.append (cappedBased L H i).upper (leftUpper L H ∘ σ)) w
                α β (leftUpper L H ∘ σ) (fun l => Ψ l (-1)) (fun l => Ψ l Complex.I)
                (fun l => Ψ l (-Complex.I)) Ψ' KR
                fun z => castStructure (Nat.add_comm L.genus H.genus)
                  (blockMap (isOpen_leftPart L H) (isOpen_rightPart L H)
                    (disjoint_leftPart_rightPart L H) χ (KR z)) := by
  intro C
  have : CompactSpace (GluedSurface L H) := (isOfType_gluedSurface L H).compactSpace
  set C' := circleSet a ∪ circleSet b ∪ circleSet (cappedBased L H i).upper
  obtain ⟨hC, hupset, hγset, hupl, hupr⟩ := IsNeckBands.upperPart_spec (L := L) (H := H) i σ
  set γ := leftUpper L H ∘ σ
  have hγlow : ∀ l, range (γ l) ⊆ interior (leftCore L H) := fun l => hupl (σ l)
  have hsnd : ∀ {c : Fin L.genus → Circle → GluedSurface L H}
      {e : Fin H.genus → Circle → GluedSurface L H}, IsCurveFamily (Fin.append e c) →
      IsCurveFamily c := fun {c e} h => by
    have he : c = Fin.append e c ∘ Fin.natAdd H.genus :=
      funext fun l => (Fin.append_right e c l).symm
    rw [he]
    exact ⟨fun l => h.injective _, h.disjoint.comp_of_injective (Fin.natAdd_injective _ _),
      fun l => h.contMDiff _, fun l s => h.velocity_ne_zero _ s⟩
  have hcross : ∀ {e e' : Fin H.genus → Circle → GluedSurface L H}
      {c c' : Fin L.genus → Circle → GluedSurface L H},
      Crosses (Fin.append e c) (Fin.append e' c') → Crosses c c' :=
    fun {e e' c c'} h k l s t he => by
      have := h (Fin.natAdd H.genus k) (Fin.natAdd H.genus l) s t
      rw [Fin.append_right, Fin.append_right] at this
      exact this he
  have hsub : ∀ {e : Fin H.genus → Circle → GluedSurface L H}
      {c : Fin L.genus → Circle → GluedSurface L H}, circleSet c ⊆ circleSet (Fin.append e c) :=
    fun {e c} => iUnion_subset fun l => subset_iUnion_of_subset (Fin.natAdd H.genus l)
      (by simp [Fin.append_right])
  have hbC : gluedBasepoint L H ∉ C := by
    rintro (h | h)
    · exact hbase h
    · exact neckAt_notMem_upper L H ⟨by norm_num, by norm_num⟩ 0 h
  -- the test points of the thin triangles
  have hSc : ∀ l, IsCompact (S l) := fun l => (hreg l).region.image_eq ▸
    (isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn (hreg l).region.inv_continuousOn
  have hScl : IsClosed (⋃ l, S l) := isClosed_iUnion_of_finite fun l => (hSc l).isClosed
  have hclosed : ∀ {n : ℕ} {c : Fin n → Circle → GluedSurface L H}, IsCurveFamily c →
      IsClosed (circleSet c) ∧ interior (circleSet c) = ∅ := fun hc =>
    ⟨isClosed_iUnion_of_finite fun j => (isCompact_range (hc.continuous j)).isClosed,
      interior_eq_empty_iff_dense_compl.2 (dense_compl_iUnion_range hc)⟩
  have hCi : interior (X ∪ C) = ∅ := by
    obtain ⟨hA1, hA2⟩ := hclosed hA
    obtain ⟨hB1, hB2⟩ := hclosed hB
    obtain ⟨hC1, hC2⟩ := hclosed hC
    simp only [C, ← hupset]
    rw [union_comm, interior_union_isClosed_of_interior_empty ((hA1.union hB1).union hC1) hXi,
      interior_union_isClosed_of_interior_empty (hA1.union hB1) hC2,
      interior_union_isClosed_of_interior_empty hA1 hB2, hA2]
  have hα := hsnd hA
  have hβ := hsnd hB
  have hγ := hsnd hC
  have h3' : circleSet α ∩ circleSet β ∩ circleSet γ = ∅ := by rwa [hγset]
  obtain ⟨Q₁, hQ₁, hQ₁U, hmeet⟩ := exists_finite_thinMarks hα hβ hγ (hcross hAB) (hcross hBC)
    (hcross hAC) h3' hCi hScl U
  have hQ₁C : Disjoint Q₁ (X ∪ C) :=
    disjoint_left.2 fun q hq h => (hQ₁U hq).2 (Or.inl (Or.inl h))
  have hSQ₁ : ∀ l, Disjoint (S l) Q₁ := fun l => disjoint_left.2 fun p hp h =>
    (hQ₁U h).2 (Or.inl (Or.inr (mem_iUnion.2 ⟨l, hp⟩)))
  have hP : ∀ O : Set (GluedSurface L H), (∀ l, Disjoint (S l) O) →
      ∀ l, Disjoint (S l) (insert (gluedBasepoint L H) (Q₀ ∪ Q₁ ∪ O)) := fun O hO l => by
    refine disjoint_left.2 fun p hp h => ?_
    rcases h with rfl | (h | h) | h
    · exact hb (Or.inl (hSU l hp))
    · exact disjoint_left.1 hQ₀d h (Or.inl (Or.inl (hSU l hp)))
    · exact disjoint_left.1 (hSQ₁ l) hp h
    · exact disjoint_left.1 (hO l) hp h
  have hsets : circleSet α ∪ circleSet β ∪ circleSet γ ⊆ C :=
    union_subset_union (union_subset_union hsub hsub) ((hupset ▸ hsub : circleSet γ ⊆ _))
  set D := ((⋃ l, S l) ∪ (circleSet α ∪ circleSet β ∪ circleSet γ))ᶜ
  have hdense : (⋃ l, S l)ᶜ ⊆ closure D := by
    have h := dense_compl_iUnion_curves hα hβ hγ
    simp only [Function.comp_apply, iUnion_union_distrib] at h
    rw [show D = _ from compl_union _ _]
    exact h.open_subset_closure_inter hScl.isOpen_compl
  have hreg' : ∀ l, HS.IsTranslateRegion (circleSet γ) (γ l) (α l) (β l) (S l) (E l) (Φ l) (Ψ l)
      (φ l) := fun l => by rw [hγset]; exact hreg l
  have hγs : ∀ l, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => γ l (Circle.exp θ) := fun l =>
    ((upperCircle_spec L H).1 _).contMDiff.comp contMDiff_circleExp
  have hthinO := fun (O : Set (GluedSurface L H)) (hO : ∀ l, Disjoint (S l) O) =>
    isThinTriangles_of_rotatedRegions (U := U) (P := insert (gluedBasepoint L H) (Q₀ ∪ Q₁ ∪ O))
    hreg' hdisj hother hα hβ hγ (fun l e he => by
      rcases he with rfl | rfl | rfl
      exacts [(hsmooth l).1, (hsmooth l).2, hγs l])
    (hcross hAB) (hcross hBC) (hcross hAC) h3' hSU (hP O hO) hdense
    (fun p hp h => hp (Or.inr h)) fun p hp => by
      obtain ⟨q, hq, hqc⟩ := hmeet p hp
      exact ⟨q, hq.imp (fun h => Or.inr (Or.inl (Or.inr h))) id, hqc⟩
  set Ψ' : Fin L.genus → C(closedBall (0 : ℂ) 1, GluedSurface L H) := fun l =>
    rotateTriangle (rotateTriangle ⟨fun z => Ψ l z,
      (hreg' l).region.inv_continuousOn.comp_continuous continuous_subtype_val fun z => z.2⟩)
  have hΨS : ∀ l z, Ψ' l z ∈ S l := fun l z => (hreg l).region.inv_mapsTo
    (vertexShift (vertexShift z)).2
  have hΨi : ∀ l, Function.Injective (Ψ' l) := fun l z z' h =>
    vertexShiftHomeomorph.injective (vertexShiftHomeomorph.injective (Subtype.ext
      ((((hreg l).region.right_inv _ (vertexShift (vertexShift z)).2).symm.trans
        (congrArg (Φ l) h)).trans
          ((hreg l).region.right_inv _ (vertexShift (vertexShift z')).2))))
  -- the times outside the left core
  set Ω : Set ℂ := Subtype.val ''
    (⋃ l, (Ψ' l) ⁻¹' (interior (leftCore L H))ᶜ : Set (closedBall (0 : ℂ) 1))
  have hΩ : IsCompact Ω := by
    have : CompactSpace (closedBall (0 : ℂ) 1) :=
      isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
    exact ((isClosed_iUnion_of_finite fun l =>
      isOpen_interior.isClosed_compl.preimage (Ψ' l).continuous).isCompact).image
        continuous_subtype_val
  refine ⟨Ψ', Q₁, Ω, hQ₁, fun q hq => (hQ₁U hq).1, hQ₁C, hSQ₁, hΨS, hΩ,
    image_subset_iff.2 fun z _ => z.2, ?_, fun O hOf hOU hOS hOC M hM hQM hMoff => ?_⟩
  · rintro _ ⟨z, hz, rfl⟩ hn hre
    obtain ⟨l, hl⟩ := mem_iUnion.1 hz
    have h0 := hthinO ∅ fun _ => disjoint_empty _
    refine not_le.1 fun him => hl (hγlow l ((h0.triangle l).2.2.2.2.2 z hn hre him))
  have hthin := hthinO O hOS
  rw [← hγset] at hMoff
  obtain ⟨hZ, hZb⟩ := finite_passageTimes hthin hΨi hM hMoff
  refine ⟨_, hZ, hZb, fun T hT hZT => ?_⟩
  obtain ⟨N, hN, hsw, hthinN⟩ := exists_switch_nhds hthin.disjoint hM.isClosed hT
    (fun z hz l => not_not.1 fun h => hz (hZT (Or.inr ⟨z, mem_iUnion.2 ⟨l, h⟩, rfl⟩)))
    fun z hz l h => hz (hZT (Or.inl ⟨z.2, l, h⟩))
  refine ⟨N, hN, fun q hq => hsw ?_, ?_⟩
  · rcases hq with hq | hq
    · exact Or.inr hq
    · obtain ⟨r, rfl⟩ := mk_surjective q
      refine Or.inl ⟨r, fun hr => hq ?_, rfl⟩
      rw [points_mk, Multiset.coe_nodup, List.nodup_ofFn]
      exact hr
  intro g hg V₀ hVo hV₀ KR hKR hKRK hKRT χ hχ hχI V₁ hV₁o hV₁ hχ0 hV₁C hV₁M hχ1
  obtain ⟨k, w, -, hw⟩ := 
    (((hQ₀.union hQ₁).union hOf).insert (gluedBasepoint L H)).fin_param
  obtain ⟨k', wR, -, hwR⟩ := (hQ'f.insert (gluedBasepoint L H)).fin_param
  refine ⟨k, w, k', wR, hw, hwR, ?_⟩
  have hcore : leftCore L H ⊆ U ∧ rightCore L H ⊆ V := ⟨hCU, hCV⟩
  have hsetP : (⋃ j, range (a j) ∪ range (b j) ∪ range ((cappedBased L H i).upper j)) = C' := by
    simp only [C', circleSet, iUnion_union_distrib]
  have hsetG : (⋃ j, range (Fin.append a α j) ∪ range (Fin.append b β j) ∪
      range (Fin.append (cappedBased L H i).upper γ j)) = C := by
    simp only [C, iUnion_union_distrib, ← hupset]
    rfl
  have hwmem : ∀ x, w x = gluedBasepoint L H ∨ w x ∈ Q₀ ∪ Q₁ ∪ O := fun x =>
    hw.subset (mem_range_self x)
  have hwRmem : ∀ x, wR x = gluedBasepoint L H ∨ wR x ∈ Q' := fun x =>
    hwR.subset (mem_range_self x)
  have hwV : ∀ x, w x ∉ V ∧ w x ∉ C := fun x => by
    rcases hwmem x with h | (h | h) | h
    · rw [h]; exact ⟨fun hh => hb (Or.inr hh), hbC⟩
    · exact ⟨fun hh => disjoint_left.1 hQ₀d h (Or.inl (Or.inr hh)),
        fun hh => disjoint_left.1 hQ₀d h (Or.inr hh)⟩
    · exact ⟨disjoint_left.1 hUV (hQ₁U h).1,
        fun hh => disjoint_left.1 hQ₁C h (Or.inr hh)⟩
    · exact ⟨disjoint_left.1 hUV (hOU h), disjoint_left.1 hOC h⟩
  have hC'C : C' ⊆ C := by
    have hfst : ∀ {e : Fin H.genus → Circle → GluedSurface L H}
        {c : Fin L.genus → Circle → GluedSurface L H}, circleSet e ⊆ circleSet (Fin.append e c) :=
      fun {e c} => iUnion_subset fun l => subset_iUnion_of_subset (Fin.castAdd L.genus l)
        (by simp [Fin.append_left])
    exact union_subset_union (union_subset_union hfst hfst) (hupset ▸ hfst)
  have hwRV : ∀ x, wR x ∉ V ∧ wR x ∉ C' := fun x => by
    rcases hwRmem x with h | h
    · rw [h]; exact ⟨fun hh => hb (Or.inr hh), fun hh => hbC (hC'C hh)⟩
    · exact ⟨fun hh => disjoint_left.1 hQ'd h (Or.inl hh),
        fun hh => disjoint_left.1 hQ'd h (Or.inr hh)⟩
  refine IsTriangleBlock.congr (isTriangleBlock_blockMap hU hV hUV
    ⟨isCurveFamily_of_append hA, isCurveFamily_of_append hB, isCurveFamily_of_append hC,
      crosses_of_append hAB, crosses_of_append hBC, crosses_of_append hAC⟩
    ⟨hA, hB, hC, hAB, hBC, hAC⟩ (hw.symm ▸ hthin) (exists_isTorusBlock_append hA _ _)
    (exists_isTorusBlock_append hB _ _) (exists_isTorusBlock_append hC _ _)
    (fun x => ⟨(hwRV x).1, fun j =>
      ⟨fun h => (hwRV x).2 (hsetP ▸ mem_iUnion.2 ⟨j, Or.inl (Or.inl h)⟩),
       fun h => (hwRV x).2 (hsetP ▸ mem_iUnion.2 ⟨j, Or.inl (Or.inr h)⟩),
       fun h => (hwRV x).2 (hsetP ▸ mem_iUnion.2 ⟨j, Or.inr h⟩)⟩⟩)
    (fun p hp => Or.inr (Or.inr fun j h => hp (hcore.2 (interior_subset
      (hupr (mem_iUnion.2 ⟨j, h⟩))))))
    (fun p hp => ?_)
    (fun x => ⟨(hwV x).1, fun j =>
      ⟨fun h => (hwV x).2 (hsetG ▸ mem_iUnion.2 ⟨j, Or.inl (Or.inl h)⟩),
       fun h => (hwV x).2 (hsetG ▸ mem_iUnion.2 ⟨j, Or.inl (Or.inr h)⟩),
       fun h => (hwV x).2 (hsetG ▸ mem_iUnion.2 ⟨j, Or.inr h⟩)⟩⟩)
    (fun p hp => Or.inr (Or.inr fun j h => ?_)) (fun p hp => ?_)
    (isCompact_cores L H).1 hcore.1 (isCompact_cores L H).2 hcore.2 hg hVo hV₀ hKR hKRK hχ hχI
    hV₁o hV₁ hχ0 hV₁C (fun x q hq => ?_) hN (fun q hq => hχ1 q fun h => hq (interior_subset h))
    hT hKRT hthinN) fun z hz => congrArg (castStructure (Nat.add_comm L.genus H.genus))
      (blockMap_congr_sets hU hV hUV (isOpen_leftPart L H) (isOpen_rightPart L H)
        (disjoint_leftPart_rightPart L H) hcore.1 (cores_subset_parts L H).1 hcore.2
        (cores_subset_parts L H).2 (fun x hx => hχ0 x (hV₁C x hx)) (hKRK z hz))
  · rw [hsetP]
    refine (hregP p hp).mono fun q hq hqc => ?_
    obtain ⟨z, hz, hqz⟩ := hq hqc
    obtain ⟨x, rfl⟩ : z ∈ range wR := hwR.symm ▸ mem_insert_of_mem _ hz
    exact ⟨x, hqz⟩
  · refine hp ?_
    refine Fin.addCases (fun j h => ?_) (fun j h => ?_) j h
    · rw [Fin.append_left] at h
      exact Or.inl (hCV (interior_subset (hupr (mem_iUnion.2 ⟨j, h⟩))))
    · rw [Fin.append_right] at h
      exact Or.inr (hCU (interior_subset (hγlow j h)))
  · rw [hsetG]
    refine (hregG p hp).mono fun q hq hqc => ?_
    obtain ⟨z, hz, hqz⟩ := hq hqc
    obtain ⟨x, rfl⟩ : z ∈ range w := hw.symm ▸ mem_insert_of_mem _ (Or.inl (Or.inl hz))
    exact ⟨x, hqz⟩
  · rcases hwmem x with h | h
    · exact hV₁C q ⟨_, hq, h ▸ fun hh => hb (Or.inl (hcore.1 hh))⟩
    · exact hV₁M q ⟨_, hq, hQM h⟩

end Cap

end FloerTheory.BorderedUniqueness

end
