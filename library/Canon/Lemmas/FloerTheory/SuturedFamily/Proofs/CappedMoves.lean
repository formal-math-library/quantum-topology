/-
The moves of balanced diagrams keep the groups of capped systems.
-/
import Canon.Lemmas.FloerApplications.Based.Isotopy.Proofs.SlideInvariance
import Canon.Lemmas.FloerApplications.Based.Sutured.Proofs.CappedIsotopy
import Canon.Lemmas.FloerApplications.Based.Sutured.Proofs.CappedSlide
import Canon.Lemmas.FloerApplications.Based.Sutured.Proofs.SystemTransfer
import Canon.Lemmas.FloerTheory.SuturedCappings.Proofs.SameGroups
import Canon.Lemmas.FloerTheory.SuturedFamily.Proofs.GroupTransfer
import Canon.Sutured.Floer.Proofs.StabilisationInvariance

/-!
# The moves keep the groups of capped systems

Isotopies, handleslides, diffeomorphisms and split stabilisations of admissible diagrams give
cappings around any compact sets with the same hat groups, and all cappings of one diagram around
a core have the same hat groups.  So the group of the capped systems passes along.  When a diagram
without circles is stabilised, all regions are outer and the group is the integers.

## Main results

* `FarFloer.Sutured.hasCappedGroup_iff_of_capped`: diagrams with cappings of equal hat groups.
* `FarFloer.Sutured.isKeptByOuterMoves_hasCappedGroup`: the moves keep the group.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set HeegaardFloer Sutured SymmetricProductSpace
open Manifold3 (circleSet)

noncomputable section

namespace FarFloer.Sutured

open Based in
/-- Hat partners carry a group of the generic paths of one system back to a partner. -/
theorem exists_systems_of_hasHatPartners {P Q : BasedDiagram} (h : HasHatPartners P Q) {G : Type}
    [AddCommGroup G] {A' : AnalyticData Q} (o' : Systems A')
    (hG : A'.HoldsForGenericPath fun J => Nonempty (hatGroup o' J ≃+ G)) (A : AnalyticData P) :
    ∃ oP : Systems A, A.HoldsForGenericPath fun J => Nonempty (hatGroup oP J ≃+ G) := by
  obtain ⟨oP, hiso⟩ := h A A' o'
  obtain ⟨J', hJ', ⟨e⟩⟩ := A'.exists_of_holdsForGenericPath hiso hG
  exact ⟨oP, NearlySymmetricData.HoldsForGenericPath.mono hJ' fun J ⟨f⟩ => ⟨f.symm.trans e⟩⟩

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {G : Type} [AddCommGroup G]

open Based in
/-- The group passes to a diagram that has, around any compact sets, a capping with the hat
groups of one of the first diagram. -/
theorem HasCappedGroup.of_capped {D D' : BalancedDiagram γ} (hD' : D'.IsAdmissible)
    [Nonempty D.Surface] (hs : 0 < D.size) (hs' : 0 < D'.size)
    (hcap : ∀ [Nonempty D'.Surface] {K : Set D.Surface} (_ : IsCompact K) {K₁ : Set D'.Surface}
      (_ : IsCompact K₁), ∃ (C : D.Capping K) (C' : D'.Capping K₁),
        HasSameHatGroups (cappedDiagram C hs) (cappedDiagram C' hs'))
    (h : HasCappedGroup G D) : HasCappedGroup G D' := by
  refine ⟨fun h0 => absurd h0 hs'.ne', fun {hne'} _ => ?_⟩
  obtain ⟨K, hK, hgroup⟩ := h.2 hs
  obtain ⟨K₁, hK₁, hcore⟩ := exists_core_hasSameHatGroups D' hD' hs'
  refine ⟨K₁, hK₁, fun {L} C' _ hL A' => ?_⟩
  obtain ⟨C, C₁, hsame⟩ := hcap hK hK₁
  obtain ⟨A⟩ := nonempty_analyticData (cappedDiagram C hs)
  obtain ⟨oC, hoC⟩ := hgroup C hK Subset.rfl A
  exact exists_systems_of_hasHatPartners
    (HasHatPartners.trans (hcore C' C₁ (hL.trans C'.subset_source) C₁.subset_source).1 hsame.2)
    oC hoC A'

open Based in
/-- **Cappings with the same hat groups give the same group.** -/
theorem hasCappedGroup_iff_of_capped {D D' : BalancedDiagram γ} (hD : D.IsAdmissible)
    (hD' : D'.IsAdmissible) (hs : 0 < D.size) (hs' : 0 < D'.size)
    (hcap : ∀ [Nonempty D.Surface] [Nonempty D'.Surface] {K : Set D.Surface} (_ : IsCompact K)
      {K₁ : Set D'.Surface} (_ : IsCompact K₁), ∃ (C : D.Capping K) (C' : D'.Capping K₁),
        HasSameHatGroups (cappedDiagram C hs) (cappedDiagram C' hs')) :
    HasCappedGroup G D ↔ HasCappedGroup G D' := by
  have : Nonempty D.Surface := ⟨D.lower ⟨0, hs⟩ 1⟩
  have : Nonempty D'.Surface := ⟨D'.lower ⟨0, hs'⟩ 1⟩
  refine ⟨fun h => h.of_capped hD' hs hs' hcap, fun h => h.of_capped hD hs' hs ?_⟩
  intro _ K' hK' K hK
  obtain ⟨C, C', hsame⟩ := hcap hK hK'
  exact ⟨C', C, hsame.symm⟩

open Based in
/-- **One circle of each kind meeting once, all regions outer, give the integers.** -/
theorem hasCappedGroup_iff_int_of_forall_outer {E : BalancedDiagram γ} (hE : E.IsAdmissible)
    [Subsingleton (Fin E.size)] (hs : 0 < E.size) {a : E.Surface}
    (hmeet : ∀ k, range (E.lower k) ∩ range (E.upper k) = {a})
    (hout : ∀ p ∉ circleSet E.lower ∪ circleSet E.upper, p ∈ E.outerRegions) :
    HasCappedGroup G E ↔ Nonempty (G ≃+ ℤ) := by
  have : Nonempty E.Surface := ⟨a⟩
  obtain ⟨T⟩ := E.nonempty_surfaceFloerData
  obtain ⟨K₀, hK₀, hV₀, -⟩ := E.exists_compact_inner T
  obtain ⟨L, hL, hreal⟩ := exists_compact_realisesDomains T
  -- around a large compact set all systems of all data have the integers
  have hint : ∀ {K : Set E.Surface} (C : E.Capping K), IsCompact K → K₀ ∪ L ⊆ K →
      ∀ (A : AnalyticData (cappedDiagram C hs)) (oC : Systems A),
        A.HoldsForGenericPath fun J => Nonempty (hatGroup oC J ≃+ ℤ) := by
    intro K C hK hsub A oC
    have hV : ∀ x : E.SymProduct, (∃ b ∈ points x, b ∉ K) → x ∈ T.nearDiagonal :=
      fun x ⟨b, hb, hnb⟩ => hV₀ x ⟨b, hb, fun hm => hnb (hsub (Or.inl hm))⟩
    obtain ⟨A₀, hA₀, -, hgen⟩ := exists_cappedData C hK hV hs
    have hB := isAdmissible_cappedDiagram C hs hE
    obtain ⟨o₀, hiso⟩ := (hasSameHatGroups_self hB).1 A₀ A oC
    obtain ⟨or, hor⟩ := (hasSystemTransfer γ E C T hs hE hK hV (fun p _ hp => hout p hp)
      (hreal.mono (subset_union_right.trans hsub)) A₀ hA₀).2 o₀
    refine NearlySymmetricData.HoldsForGenericPath.mono hiso fun J hJ => ?_
    have hT := hgen _ (fun _ => Nonempty (hatGroup oC J ≃+ ℤ))
      (hJ.and (holdsForGenericPath_isPath_finite A₀ hB))
      fun Jt J₁ he ⟨⟨u⟩, hpath, hfin⟩ => by
        obtain ⟨v⟩ := hor Jt J₁ he hpath hfin
        obtain ⟨w⟩ := nonempty_homology_equiv_int_of_forall_outer hmeet hout Jt or
        exact ⟨(u.trans v.symm).trans w⟩
    exact (hT.exists_and hT).elim fun _ h => h.1
  refine ⟨fun h => ?_, fun hG => ⟨fun h0 => absurd h0 hs.ne', fun {_} _ => ?_⟩⟩
  · obtain ⟨K₁, hK₁, hgroup⟩ := h.2 hs
    obtain ⟨C⟩ := E.exists_capping ((hK₀.union hL).union hK₁)
    obtain ⟨A⟩ := nonempty_analyticData (cappedDiagram C hs)
    obtain ⟨oC, hoC⟩ := hgroup C ((hK₀.union hL).union hK₁) subset_union_right A
    obtain ⟨J, ⟨e⟩, ⟨f⟩⟩ := A.exists_of_holdsForGenericPath hoC
      (hint C ((hK₀.union hL).union hK₁) subset_union_left A oC)
    exact ⟨e.symm.trans f⟩
  · obtain ⟨g⟩ := hG
    refine ⟨K₀ ∪ L, hK₀.union hL, fun {K} C hK hsub A => ?_⟩
    obtain ⟨oC⟩ := nonempty_systems A
    exact ⟨oC, NearlySymmetricData.HoldsForGenericPath.mono (hint C hK hsub A oC)
      fun J ⟨f⟩ => ⟨f.trans g.symm⟩⟩

open Based in
/-- **The moves keep the group of the capped systems.** -/
theorem isKeptByOuterMoves_hasCappedGroup (G : Type) [AddCommGroup G] :
    IsKeptByOuterMoves (HasCappedGroup (γ := γ) G) := by
  have : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
  obtain ⟨hR, htr, hfi⟩ := isMoveRelation_hatGroups
  have hsq : ∀ P : BasedDiagram, P.IsAdmissible → HasHatSquareZero P := fun _ hP =>
    hasHatSquareZero hP
  have hbase : ∀ {N : MultiDiagram 3} (Δ : MultiAnalyticData N),
      N.IsAdmissible → HasTamedTriangleBase Δ 0 1 2 := fun Δ _ =>
    hasTamedTriangleBase_of_tamed Signs.hasTamedTriangleSystems Δ (by decide) (by decide)
      (by decide)
  have hsl := isSlideInvariant_of_isotopy hbase hasHatSignedEnds hR htr hfi
  have hdual : ∀ P Q : BasedDiagram, P.IsAdmissible → Q.IsAdmissible →
      Isotopy.OneBasepoint HasSameHatGroups P.dual Q.dual →
        Isotopy.OneBasepoint HasSameHatGroups P Q := fun P Q hP hQ hd =>
    ⟨hd.1, fun hk => hasSameHatGroups_of_dual hsq P Q hP hQ (hd.2 hk)⟩
  -- diagrams without circles have the integers
  have hzero : ∀ {D : BalancedDiagram γ}, D.size = 0 →
      (HasCappedGroup G D ↔ Nonempty (G ≃+ ℤ)) := fun h0 =>
    ⟨fun h => h.1 h0, fun hG => ⟨fun _ => hG, fun h => absurd h0 h.ne'⟩⟩
  have hsizes : ∀ {D D' : BalancedDiagram γ}, D.IsAdmissible → D'.IsAdmissible →
      D'.size = D.size → (∀ [Nonempty D.Surface] [Nonempty D'.Surface] {K : Set D.Surface}
        (_ : IsCompact K) {K₁ : Set D'.Surface} (_ : IsCompact K₁) (hs : 0 < D.size)
        (hs' : 0 < D'.size), ∃ (C : D.Capping K) (C' : D'.Capping K₁),
          HasSameHatGroups (cappedDiagram C hs) (cappedDiagram C' hs')) →
      (HasCappedGroup G D ↔ HasCappedGroup G D') := fun {D D'} hD hD' hsz hcap => by
    rcases Nat.eq_zero_or_pos D.size with hs | hs
    · rw [hzero hs, hzero (hsz.trans hs)]
    · exact hasCappedGroup_iff_of_capped hD hD' hs (hsz.symm ▸ hs)
        fun hK _ hK₁ => hcap hK hK₁ _ _
  have hdiffeo : ∀ {D D' : BalancedDiagram γ}, D.IsAdmissible → D'.IsAdmissible →
      D.AreDiffeomorphic D' → (HasCappedGroup G D ↔ HasCappedGroup G D') :=
    fun {D D'} hD hD' h => by
      obtain ⟨-, g, σ, τ, -, hiso⟩ := h.exists_surfaceIso
      refine hsizes hD hD' hiso.size_eq fun hK _ hK₁ hs hs' => ?_
      obtain ⟨C, C', f, hf⟩ := exists_capped_diffeomorphic hiso hK hK₁ hs hs'
      exact ⟨C, C', hR.diffeomorphism f (isAdmissible_cappedDiagram C hs hD)
        (isAdmissible_cappedDiagram C' hs' hD') hf⟩
  refine ⟨fun D D' hD hD' h => ?_, fun D D' hD hD' h => ?_, fun _ _ => hdiffeo⟩
  · rcases h with h | h
    · refine hsizes hD hD' h.1 fun hK _ hK₁ hs hs' => ?_
      obtain ⟨C, C', hsame⟩ :=
        exists_capped_isotopic hR.oneBasepoint htr hfi h hD hD' hK hK₁ hs hs'
      exact ⟨C, C', hsame.2 rfl⟩
    · refine hsizes hD hD' h.1 fun hK _ hK₁ hs hs' => ?_
      obtain ⟨C, C', hsame⟩ :=
        exists_capped_slide hR.oneBasepoint htr hfi hsl hdual h hD hD' hK hK₁ hs hs'
      exact ⟨C, C', hsame.2 rfl⟩
  · obtain ⟨x, -, -⟩ := h.exists_outer
    have : Nonempty D.Surface := ⟨x⟩
    obtain ⟨D₁, e, W, σ, τ, c, hdf, hD₁, hsplit, hW⟩ := h.exists_isSplitStabilisation hD
    have : Nonempty D₁.Surface := ⟨c⟩
    refine Iff.trans ?_ (hdiffeo hD' hD₁ hdf).symm
    have hs₁ : 0 < D₁.size := (σ none).pos
    rcases Nat.eq_zero_or_pos D.size with hs | hs
    · have : IsEmpty (Fin D.size) := by rw [hs]; infer_instance
      have : Subsingleton (Fin D₁.size) := ⟨fun a b => σ.symm.injective (Subsingleton.elim _ _)⟩
      rw [hzero hs, hasCappedGroup_iff_int_of_forall_outer hD₁ hs₁ (a := c)
        (fun k => by
          rw [Subsingleton.elim k (σ none)]
          nth_rw 2 [Subsingleton.elim (σ none) (τ none)]
          exact hsplit.inter_eq)
        fun _ hp => hsplit.mem_outerRegions_of_size_eq_zero hW hs hp]
    · refine hasCappedGroup_iff_of_capped hD hD₁ hs hs₁ fun hK _ hK₁ => ?_
      obtain ⟨C, C₁, f, W', c', K', hcap⟩ :=
        exists_capped_splitStabilisation hsplit hW hK hK₁ hs hs₁
      exact ⟨C, C₁, hcap.hasSameHatGroups (isAdmissible_cappedDiagram C hs hD)
        (isAdmissible_cappedDiagram C₁ hs₁ hD₁)⟩

end FarFloer.Sutured

end
