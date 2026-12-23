/-
Insertions on a half whose regions contain loops.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Count.Number
import Canon.Lemmas.FurtherProofs.PropertyP.Count.Places
import Canon.Lemmas.FurtherProofs.PropertyP.Count.Surfaces
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.LateFree
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.NeckRegions

/-!
# Insertions on a half

On a half of a twisted space with a perturbation on the end there are insertions at given places,
whose regions are connected and lie in a given open set.  They reach far into the end, so that they
contain enough loops for all solutions of bounded energy.  These insertions have no paths yet.

## Main definition

* `FurtherProofs.PropertyP.TwistedHalf.HasStrip`: sets which contain a strip of tori on the neck.

## Main results

* `FurtherProofs.PropertyP.TwistedHalf.exists_isRegionSystem`: the regions.
* `FurtherProofs.PropertyP.TwistedHalf.IsStartTerm.exists_insertions`: the insertions.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.PropertyP

section Column

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [MulAction (Fin 2 → ℤˣ) N]

/-- The quaternions of the two translations anticommute. -/
theorem TorusColumn.pairTwist_mul (Ψ : TorusColumn J N (Fin 2 → ℤˣ)) :
    pairTwist Ψ.first * pairTwist Ψ.second = -(pairTwist Ψ.second * pairTwist Ψ.first) := by
  have h1 : ∀ (a : Fin 2 → ℤˣ) (n : ℕ), ∃ m : Fin 2, a ^ n = a ^ (m : ℕ) := fun a n => by
    have h2 : a ^ 2 = 1 := funext fun i => Int.units_sq (a i)
    exact ⟨⟨n % 2, n.mod_lt two_pos⟩, by
      conv_lhs => rw [← Nat.div_add_mod n 2, pow_add, pow_mul, h2, one_pow, one_mul]⟩
  have key : ∀ a b : Fin 2 → ℤˣ, (∀ g, ∃ m n : Fin 2, g = a ^ (m : ℕ) * b ^ (n : ℕ)) →
      a ≠ 1 ∧ b ≠ 1 ∧ a ≠ b := by decide
  obtain ⟨ha, hb, hab⟩ := key Ψ.first Ψ.second fun g => by
    obtain ⟨m, n, h⟩ := Ψ.exists_eq_pow g
    obtain ⟨m', hm⟩ := h1 Ψ.first m
    obtain ⟨n', hn⟩ := h1 Ψ.second n
    exact ⟨m', n', by rw [h, hm, hn]⟩
  simp only [ne_eq, funext_iff, Fin.forall_fin_two, Pi.one_apply] at ha hb hab
  have h2 : ∀ x, unitI * (unitI * x) = -x := fun x => by
    rw [← mul_assoc, unitI_mul_self, neg_one_mul]
  have h3 : ∀ x, unitJ * (unitI * x) = -(unitI * (unitJ * x)) := fun x => by
    rw [← mul_assoc, unitJ_mul_unitI, neg_mul, mul_assoc]
  rcases Int.units_eq_one_or (Ψ.first 0) with h4 | h4 <;>
    rcases Int.units_eq_one_or (Ψ.first 1) with h5 | h5 <;>
    rcases Int.units_eq_one_or (Ψ.second 0) with h6 | h6 <;>
    rcases Int.units_eq_one_or (Ψ.second 1) with h7 | h7 <;>
    simp [pairTwist, h4, h5, h6, h7, mul_assoc, unitJ_mul_self, unitJ_mul_unitI, h2, h3]
      at ha hb hab ⊢

end Column

section Solutions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]}

/-- Solutions at more times are solutions at fewer times. -/
theorem solutionsAt_anti (he : IsLocalFrameOn I E ∞ e univ) (P : Perturbation (I := I) e q)
    (τ : M → ℝ) (E₀ : ℝ) {J J' : Set ℝ} (h : J ⊆ J') :
    solutionsAt he P τ J' E₀ ⊆ solutionsAt he P τ J E₀ := fun A ⟨hA, hi, hE, hs⟩ =>
  ⟨hA, hi.mono_set (preimage_mono h), (setIntegral_mono_set hi
    (ae_of_all _ fun x => energyDensity_nonneg he A x)
    (preimage_mono h).eventuallyLE).trans hE, fun x hx => hs x (h hx)⟩

end Solutions

namespace TwistedHalf

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [MulAction (Fin 2 → ℤˣ) N]
  {f : Fin 3 → (y : N) → TangentSpace J y} {A : N → Matrix (Fin 4) (Fin 4) ℝ} {c : N → ℍ[ℝ]}
  {L : TwistedHalf f A c} {V : Set N} {W : Set L.toPiece} {κ : Type*}
  {Ψ : κ → TorusColumn J N (Fin 2 → ℤˣ)}

/-- The set `U` contains a strip of tori on the neck. -/
def HasStrip (L : TwistedHalf f A c) (U : Set L.toPiece) : Prop :=
  ∃ Ψ : TorusColumn J N (Fin 2 → ℤˣ), ∀ t x, 0 < t → L.neck (t, Ψ.coord x) ∈ U

/-- The group preserves the components which contain strips. -/
theorem HasStrip.smul_mem {z : L.toPiece} (h : L.HasStrip (connectedComponentIn W z))
    (hW : ∀ (g : Fin 2 → ℤˣ), ∀ x ∈ W, g • x ∈ W) (g : Fin 2 → ℤˣ) {x : L.toPiece}
    (hx : x ∈ connectedComponentIn W z) : g • x ∈ connectedComponentIn W z := by
  obtain ⟨Ψ, h⟩ := h
  obtain ⟨y, hy⟩ := Ψ.exists_coord_eq_smul g 0
  have h1 := h 1 y one_pos
  rw [hy, L.isProductEnd.smul g 1 _ one_pos] at h1
  rw [connectedComponentIn_eq h1]
  refine (isPreconnected_connectedComponentIn.image _
    (L.toPiece.isTwist.contMDiff_smul g).continuous.continuousOn).subset_connectedComponentIn
      (mem_image_of_mem _ (h 1 0 one_pos)) ?_ (mem_image_of_mem _ hx)
  rintro _ ⟨w, hw, rfl⟩
  exact hW g w (connectedComponentIn_subset _ _ hw)

/-- The part of a half before the neck, with columns on the neck, has strips in every component. -/
theorem exists_hasStrip (hΨ : IsColumnSystem V Ψ) {z : L.toPiece}
    (hz : ∃ y, L.neck (1, y) ∈ connectedComponent z) :
    ∃ z', L.startPart V ∩ connectedComponent z ⊆ connectedComponentIn (L.startPart V) z' ∧
      L.HasStrip (connectedComponentIn (L.startPart V) z') := by
  obtain ⟨y, hy⟩ := hz
  obtain ⟨k, hk, -⟩ := hΨ.existsUnique y
  have h1 : ∀ t x, 0 < t → L.neck (t, (Ψ k).coord x) ∈ L.startPart V ∩ connectedComponent z :=
    fun t x ht => ⟨(neck_mem_startPart_iff ht).2 fun _ => hΨ.coord_mem k _, by
      rw [connectedComponent_eq hy]
      refine L.neck_mem_connectedComponent one_pos ht ?_
      rw [connectedComponent_eq hk]
      exact (Ψ k).coord_mem_connectedComponent _ _⟩
  have h2 := (isPreconnected_startPart (V := V) z).subset_connectedComponentIn (h1 1 0 one_pos)
    inter_subset_left
  exact ⟨_, h2, Ψ k, fun t x ht => h2 (h1 t x ht)⟩

variable [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] [IsManifold J ∞ N]
  [MeasurableSpace N] [BorelSpace N] [BoundarylessManifold J N] [CompactSpace N] [T2Space N]
  {hf : IsLocalFrameOn J E' ∞ f univ} {S : SliceTerm hf pairTwist} {μ ι : Type*}
  {x : μ → Fin 3 → N → ℍ[ℝ]} [MeasurableSpace L.toPiece] [BorelSpace L.toPiece]
  {P : Perturbation (I := 𝓡 4) L.toPiece.frame pairTwist} {ρ : ℝ → ℝ}

/-- **Thin regions with loops** round surfaces in the components of an open set which contain
strips. -/
theorem exists_isRegionSystem (hP : P.IsEndTerm S L.neckTime A L.neck ρ)
    (hρ : ∀ t, 1 ≤ t → ρ t = 1) (hx : S.IsQuietSystem x) (ht : IsTwist f pairTwist)
    (hW : IsOpen W) (hWG : ∀ (g : Fin 2 → ℤˣ), ∀ x ∈ W, g • x ∈ W) [Finite ι]
    {K D : ι → Set L.toPiece} (hK : ∀ i, IsCompact (K i)) (hKD : ∀ i, K i ⊆ D i)
    (hD : ∀ i, IsOpen (D i)) (hDG : ∀ i (g : Fin 2 → ℤˣ), ∀ x ∈ D i, g • x ∈ D i)
    (hDW : ∀ i, ∃ z, D i ⊆ connectedComponentIn W z ∧ L.HasStrip (connectedComponentIn W z))
    (T E₀ : ℝ) :
    ∃ (O : ι → Set L.toPiece) (T' : ℝ), T ≤ T' ∧ IsRegionSystem (Fin 2 → ℤˣ) W K D O ∧
      ∀ i, (∀ x ∈ O i, L.neckTime x < T') ∧ HasLoops L.toPiece.frame pairTwist
        (solutionsAt L.toPiece.isLocalFrameOn P L.neckTime (Icc T T') E₀) (O i) := by
  have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 4)) L.toPiece
  choose z hz hzΨ using hDW
  -- one component
  have h1 : ∀ U : Set L.toPiece, (∃ i, connectedComponentIn W (z i) = U) →
      ∃ (O : {i // connectedComponentIn W (z i) = U} → Set L.toPiece) (T' : ℝ),
        IsRegionSystem (Fin 2 → ℤˣ) U (fun i => K i.1) (fun i => D i.1) O ∧
        ∀ i, (∀ x ∈ O i, L.neckTime x < T') ∧ HasLoops L.toPiece.frame pairTwist
          (solutionsAt L.toPiece.isLocalFrameOn P L.neckTime (Icc T T') E₀) (O i) := by
    rintro _ ⟨i, rfl⟩
    obtain ⟨Ψ, hΨ⟩ := hzΨ i
    exact L.isProductEnd.exists_isRegionSystem L.toPiece.isLocalFrameOn L.toPiece.isTwist ht
      L.isNeckTimeFunction.contMDiff.continuous L.isNeckTimeFunction.smul hP hρ hx
      hW.connectedComponentIn ⟨⟨_, hΨ 1 0 one_pos⟩, isPreconnected_connectedComponentIn⟩
      (fun g x hx => (hzΨ i).smul_mem hWG g hx) (Φ := Ψ.strip hf L.isProductEnd) Ψ.pairTwist_mul
      (fun p hp => ⟨L.isProductEnd.height (Ψ.productCoord p) hp, hΨ _ _ hp⟩)
      (L := fun j : {j // connectedComponentIn W (z j) = connectedComponentIn W (z i)} => K j.1)
      (D := fun j => D j.1) (fun j => hK j.1) (fun j => hKD j.1) (fun j => hD j.1)
      (fun j => (hz j.1).trans_eq j.2) (fun j => hDG j.1) T E₀
  choose O T₁ hO hO' using h1
  -- all components
  let U : ι → Set L.toPiece := fun i => connectedComponentIn W (z i)
  have hU : ∀ i, ∃ j, connectedComponentIn W (z j) = U i := fun i => ⟨i, rfl⟩
  obtain ⟨B, hB⟩ := (finite_range fun i => T₁ (U i) (hU i)).bddAbove
  have hB' : ∀ i, T₁ (U i) (hU i) ≤ max T B := fun i => (hB ⟨i, rfl⟩).trans (le_max_right _ _)
  have hOU : ∀ i, O (U i) (hU i) ⟨i, rfl⟩ ⊆ U i := fun i =>
    subset_closure.trans ((hO _ _).closure_subset _)
  refine ⟨fun i => O (U i) (hU i) ⟨i, rfl⟩, max T B, le_max_left _ _, ⟨fun i => (hO _ _).isOpen _,
    fun i => (hO _ _).isConnected _, fun i => (hO _ _).smul_mem _,
    fun i => (hO _ _).isCompact_closure _,
    fun i => ((hO _ _).closure_subset _).trans (connectedComponentIn_subset _ _),
    fun i => (hO (U i) (hU i)).subset ⟨i, _⟩, fun {i j} hij => ?_⟩,
    fun i => ⟨fun x hx => ((hO' _ _ _).1 x hx).trans_le (hB' i), ?_⟩⟩
  · have h2 : ∀ (U' : Set L.toPiece) (h : ∃ j, connectedComponentIn W (z j) = U')
        (hj : connectedComponentIn W (z j) = U'), U i = U' →
          Disjoint (O (U i) (hU i) ⟨i, rfl⟩ \ D i) (O U' h ⟨j, hj⟩ \ D j) := by
      rintro _ h hj rfl
      exact (hO (U i) h).disjoint (i := ⟨i, rfl⟩) (j := ⟨j, hj⟩) fun h =>
        hij (congrArg Subtype.val h)
    by_cases h3 : U i = U j
    · exact h2 _ _ _ h3
    · refine Disjoint.mono (sdiff_subset.trans (hOU i)) (sdiff_subset.trans (hOU j))
        (disjoint_left.2 fun x hx hx' => h3 ?_)
      exact (connectedComponentIn_eq hx).trans (connectedComponentIn_eq hx').symm
  · obtain ⟨n, y, g, c, hc, h2⟩ := (hO' (U i) (hU i) ⟨i, rfl⟩).2
    exact ⟨n, y, g, c, hc, fun A hA => h2 A (solutionsAt_anti _ _ _ _
      (Icc_subset_Icc_right (hB' i)) hA)⟩

/-- **Insertions on a half** whose regions lie in the open set `W`, are connected and contain loops
for all solutions of bounded energy between two times. -/
theorem IsStartTerm.exists_insertions (hP : L.IsStartTerm S V P) (hx : S.IsQuietSystem x)
    (ht : IsTwist f pairTwist) (hW : IsOpen W) (hWG : ∀ (g : Fin 2 → ℤˣ), ∀ x ∈ W, g • x ∈ W)
    (hWV : W ⊆ L.startPart V) {l : List (Place L.toPiece)} (hl : IsSeparated l)
    (hlW : ∀ i, ∃ z, (l.get i).zeros ⊆ connectedComponentIn W z ∧
      L.HasStrip (connectedComponentIn W z)) (T E₀ : ℝ) :
    ∃ (T' : ℝ) (C : Insertions L.toPiece.frame (Fin 2 → ℤˣ) (Fin l.length) Empty ℂ), T ≤ T' ∧
      C.IsAdmissible P ∧ C.IsAt l ∧ ∀ i, IsConnected (C.region i) ∧ C.base i ∈ C.region i ∧
        C.region i ⊆ W ∧ (∀ x ∈ C.region i, L.neckTime x < T') ∧
        (∀ x ∈ C.domain i, C.place i x = 0 → x ∈ (l.get i).zeros) ∧
        HasLoops L.toPiece.frame pairTwist
          (solutionsAt L.toPiece.isLocalFrameOn P L.neckTime (Icc T T') E₀) (C.region i) := by
  have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 4)) L.toPiece
  choose z hz hzΨ using hlW
  obtain ⟨U, hU, hUd⟩ := hl.exists_nhds (N := fun i => (l.get i).region ∩
    connectedComponentIn W (z i)) (fun i => (l.get i).isOpen_region.inter hW.connectedComponentIn)
      (fun i g x hx => ⟨(l.get i).smul_mem g hx.1, (hzΨ i).smul_mem hWG g hx.2⟩)
      fun i x hx => ⟨hx.1, hz i hx⟩
  have hUN := fun i => subset_closure.trans (hU i).2.2.2.2
  obtain ⟨O, T', hTT', hO, hO'⟩ := exists_isRegionSystem hP.isEndTerm (fun t h => startCut_eq_one h)
    hx ht hW hWG (K := fun i => (l.get i).zeros) (fun i => (l.get i).isCompact)
    (fun i => (hU i).2.1) (fun i => (hU i).1) (fun i => (hU i).2.2.1)
    (fun i => ⟨z i, fun x hx => (hUN i hx).2, hzΨ i⟩) T E₀
  have hF := fun i => exists_contMDiff_eq_of_mem (I := 𝓡 4) (Z := ℝ) (l.get i).isOpen_region
    (hU i).2.2.2.1 (fun x hx => ((hU i).2.2.2.2 hx).1) (f := fun p => (l.get i).toFun p.2)
    ((l.get i).contMDiffOn.comp contMDiffOn_snd fun p hp => hp.2)
  choose F hF hFU using hF
  have hFU' : ∀ i, ∀ x ∈ U i, F i (0, x) = (l.get i).toFun x := fun i x hx =>
    hFU i 0 x (subset_closure hx)
  refine ⟨T', ⟨fun i => (hO.isConnected i).nonempty.some, fun i => isEmptyElim, O,
    fun i => O i ∩ U i, fun i => isEmptyElim, fun i x => F i (0, x)⟩, hTT', ?_, ?_, fun i =>
      ⟨hO.isConnected i, (hO.isConnected i).nonempty.some_mem,
        subset_closure.trans (hO.closure_subset i), (hO' i).1, fun x hx h => ?_, (hO' i).2⟩⟩
  · exact
    { isOpen_region := hO.isOpen
      isOpen_domain := fun i => (hO.isOpen i).inter (hU i).1
      domain_subset := fun i => inter_subset_left
      disjoint_support := fun i => by
        rw [hP.support_eq]
        exact disjoint_compl_right_iff_subset.2
          ((subset_closure.trans (hO.closure_subset i)).trans hWV)
      isTransportWeight := fun i => ⟨fun k => k.elim, fun k => k.elim⟩
      point_mem := fun i k => k.elim
      contMDiff_place := fun i => (hF i).comp (contMDiff_const.prodMk contMDiff_id) }
  · exact
    { smul_mem_region := fun i g x => hO.smul_mem i g
      smul_mem_domain := fun i g x hx => ⟨hO.smul_mem i g hx.1, (hU i).2.2.1 g x hx.2⟩
      domain_subset := fun i x hx => (hUN i hx.2).1
      zeros_subset := fun i x hx => ⟨hO.subset i hx, (hU i).2.1 hx⟩
      apply_smul := fun i g x hx => by
        show F i (0, g • x) = F i (0, x)
        rw [hFU' i _ ((hU i).2.2.1 g x hx.2), hFU' i x hx.2,
          (l.get i).apply_smul g (hUN i hx.2).1]
      isCompact := fun i => by
        have h1 : ∀ p : ℝ × L.toPiece, p.2 ∈ U i →
            (1 - p.1) • (l.get i).toFun p.2 + p.1 • F i (0, p.2) = (l.get i).toFun p.2 :=
          fun p hp => by rw [hFU' i _ hp, ← add_smul, sub_add_cancel, one_smul]
        convert (isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod (l.get i).isCompact using 1
        ext p
        exact ⟨fun hp => ⟨hp.1, (hUN i hp.2.1.2).1, (h1 p hp.2.1.2).symm.trans hp.2.2⟩, fun hp =>
          ⟨hp.1, ⟨hO.subset i hp.2, (hU i).2.1 hp.2⟩, (h1 p ((hU i).2.1 hp.2)).trans hp.2.2⟩⟩
      disjoint_domain := fun {i j} hij => (hUd hij).mono inter_subset_right inter_subset_right
      disjoint_region := fun {i j} hij => by
        show Disjoint (O i \ (O i ∩ U i)) (O j \ (O j ∩ U j))
        rw [sdiff_self_inter, sdiff_self_inter]
        exact hO.disjoint hij }
  · exact ⟨(hUN i hx.2).1, (hFU' i x hx.2).symm.trans h⟩

end TwistedHalf
end FurtherProofs.PropertyP
