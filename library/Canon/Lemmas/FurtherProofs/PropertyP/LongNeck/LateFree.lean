/-
The free part of a half with a perturbation on the end.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.FreeUnion
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.LateTerms

/-!
# The free part of a half

The part of a half which comes before the end or over a set of slices without loops is connected in
each component, and it stays so without the parts of strips of tori where further terms are added.

## Main results

* `FurtherProofs.PropertyP.TwistedHalf.isPreconnected_startPart`: the part is connected.
* `FurtherProofs.PropertyP.TwistedHalf.IsLateChange.exists_isFreeHalf`: the free part.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

section Strips

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M]
  [T2Space M] {e : Fin 4 → (x : M) → TangentSpace I x} {G : Type*} [Group G] [MulAction G M]
  [Finite G] {κ : Type*}

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [BoundarylessManifold I M] [T2Space M]
  [Finite G] in
/-- The points near the axis in coordinates. -/
theorem TorusStrip.exists_coord_eq_of_mem_beam {Φ : TorusStrip e G} {J : Set ℝ} {x : M}
    (hx : x ∈ Φ.beam J) : ∃ p : Fin 4 → ℝ, 0 < p 0 ∧ p 0 ∈ J ∧ Φ.coord p = x := by
  obtain ⟨g, p, h0, hJ, -, -, -, h⟩ := hx
  obtain ⟨m, n, hg⟩ := Φ.exists_smul_eq g⁻¹
  refine ⟨p + Pi.single 2 (m : ℝ) + Pi.single 3 (n : ℝ), by simpa using h0, by simpa using hJ, ?_⟩
  rw [← hg p h0, ← h, inv_smul_smul]

/-- **A connected open set stays connected** without parts of finitely many disjoint strips. -/
theorem isPreconnected_diff_biUnion_beam {Φ : κ → TorusStrip e G}
    (he : IsLocalFrameOn I E ∞ e univ) {W : Set M} (hW : IsOpen W) (hWc : IsPreconnected W)
    {T a b : ℝ} (hT : 0 ≤ T) (ha : T < a)
    (hΦ : ∀ k, (∀ p : Fin 4 → ℝ, T < p 0 → (Φ k).coord p ∈ W) ∨
      Disjoint W ((Φ k).beam (Icc a b)))
    (hd : ∀ (k l : κ) (p p' : Fin 4 → ℝ), 0 < p 0 → 0 < p' 0 →
      (Φ k).coord p = (Φ l).coord p' → k = l) (s : Finset κ) :
    IsPreconnected (W \ ⋃ k ∈ s, (Φ k).beam (Icc a b)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hWc
  | insert k s hk ih =>
    have h1 : IsOpen (W \ ⋃ k ∈ s, (Φ k).beam (Icc a b)) := hW.sdiff
      (s.finite_toSet.isClosed_biUnion fun l _ =>
        ((Φ l).isCompact_beam (hT.trans_lt ha)).isClosed)
    rw [Finset.set_biUnion_insert, union_comm, ← sdiff_sdiff]
    rcases hΦ k with h2 | h2
    · refine (Φ k).isPreconnected_diff_beam he h1 ih hT (fun p hp => ⟨h2 p hp, fun h => ?_⟩) ha
      obtain ⟨l, hl, h⟩ := mem_iUnion₂.1 h
      obtain ⟨p', hp', -, h⟩ := TorusStrip.exists_coord_eq_of_mem_beam h
      exact hk (hd l k p' p hp' (hT.trans_lt hp) h ▸ hl)
    · rwa [(h2.mono_left sdiff_subset).sdiff_eq_left]

end Strips

namespace TwistedHalf

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [MulAction (Fin 2 → ℤˣ) N]
  {f : Fin 3 → (y : N) → TangentSpace J y} {A : N → Matrix (Fin 4) (Fin 4) ℝ} {c : N → ℍ[ℝ]}
  {L : TwistedHalf f A c} {V : Set N}

theorem neck_mem_startPart_iff {t : ℝ} (ht : 0 < t) {y : N} :
    L.neck (t, y) ∈ L.startPart V ↔ (1 / 2 ≤ t → y ∈ V) := by
  have h1 := L.isProductEnd.height (t, y) ht
  show (1 / 2 ≤ L.neckTime (L.neck (t, y)) → (L.neck.symm (L.neck (t, y))).2 ∈ V) ↔ _
  rw [h1, L.neck.left_inv (L.isProductEnd.mem_source ht)]

theorem isOpen_startPart (hV : IsOpen V) : IsOpen (L.startPart V) := by
  have h1 : L.startPart V =
      {x | L.neckTime x < 1 / 2} ∪ L.neck.target ∩ L.neck.symm ⁻¹' (univ ×ˢ V) := by
    ext x
    refine ⟨fun hx => (lt_or_ge (L.neckTime x) (1 / 2)).imp_right fun h =>
      ⟨L.isProductEnd.target_eq.superset (one_half_pos.trans_le h), mem_univ _, hx h⟩, ?_⟩
    rintro (hx | hx) h
    exacts [absurd h (not_le.2 hx), hx.2.2]
  rw [h1]
  exact (isOpen_lt L.isNeckTimeFunction.contMDiff.continuous continuous_const).union
    (L.neck.isOpen_inter_preimage_symm (isOpen_univ.prod hV))

theorem smul_mem_startPart (hV : ∀ (g : Fin 2 → ℤˣ), ∀ y ∈ V, g • y ∈ V) (g : Fin 2 → ℤˣ)
    {x : L.toPiece} (hx : x ∈ L.startPart V) : g • x ∈ L.startPart V := by
  rcases lt_or_ge 0 (L.neckTime x) with h | h
  · obtain ⟨y, hy⟩ := L.isProductEnd.isNeckEnd.exists_eq x h
    rw [← hy, neck_mem_startPart_iff h] at hx
    rw [← hy, ← L.isProductEnd.smul g _ y h, neck_mem_startPart_iff h]
    exact fun h' => hV g y (hx h')
  · exact fun h' => absurd (h'.trans ((L.isNeckTimeFunction.smul g x).trans_le h)) (by norm_num)

/-- **The part before the end or over `V`** is connected in each component. -/
theorem isPreconnected_startPart (x : L.toPiece) :
    IsPreconnected (L.startPart V ∩ connectedComponent x) := by
  have h0 : (0 : ℝ) < 1 / 4 := by norm_num
  set Z := L.pushNeck (1 / 4) '' connectedComponent x
  have hZ : IsPreconnected Z :=
    isPreconnected_connectedComponent.image _ (L.continuous_pushNeck h0).continuousOn
  have h1 : ∀ {z}, z ∈ connectedComponent x → L.neckTime z ≤ 1 / 4 → z ∈
      L.startPart V ∩ connectedComponent x := fun hz h =>
    ⟨fun h' => absurd (h'.trans h) (by norm_num), hz⟩
  have h2 : Z ⊆ L.startPart V ∩ connectedComponent x := by
    rintro _ ⟨z, hz, rfl⟩
    rcases le_or_gt (L.neckTime z) (1 / 4) with h | h
    · rw [L.pushNeck_of_le h]
      exact h1 hz h
    · obtain ⟨y, hy⟩ := L.isProductEnd.isNeckEnd.exists_eq z (h0.trans h)
      rw [← hy] at hz ⊢
      rw [L.pushNeck_neck h0 h.le]
      refine h1 ?_ (L.isProductEnd.height (1 / 4, y) h0).le
      rw [connectedComponent_eq hz]
      exact L.neck_mem_connectedComponent (h0.trans h) h0 mem_connectedComponent
  refine isPreconnected_of_forall (L.pushNeck (1 / 4) x) fun z hz => ?_
  have hx : L.pushNeck (1 / 4) x ∈ Z := mem_image_of_mem _ mem_connectedComponent
  rcases le_or_gt (L.neckTime z) (1 / 4) with h | h
  · exact ⟨Z, h2, hx, ⟨z, hz.2, L.pushNeck_of_le h⟩, hZ⟩
  · obtain ⟨y, hy⟩ := L.isProductEnd.isNeckEnd.exists_eq z (h0.trans h)
    have h3 := hz.1
    have h4 := hz.2
    rw [← hy, neck_mem_startPart_iff (h0.trans h)] at h3
    rw [← hy] at h4
    have h5 : IsPreconnected ((fun t => L.neck (t, y)) '' Icc (1 / 4) (L.neckTime z)) :=
      isPreconnected_Icc.image _ (L.neck.continuousOn.comp (by fun_prop) fun t ht =>
        L.isProductEnd.mem_source (h0.trans_le ht.1))
    refine ⟨Z ∪ (fun t => L.neck (t, y)) '' Icc (1 / 4) (L.neckTime z), union_subset h2 ?_, .inl hx,
      .inr ⟨L.neckTime z, ⟨h.le, le_rfl⟩, hy⟩, hZ.union (L.neck (1 / 4, y)) ⟨z, hz.2, ?_⟩
        ⟨1 / 4, ⟨le_rfl, h.le⟩, rfl⟩ h5⟩
    · rintro _ ⟨t, ht, rfl⟩
      refine ⟨(neck_mem_startPart_iff (h0.trans_le ht.1)).2 fun h' => h3 (h'.trans ht.2), ?_⟩
      rw [connectedComponent_eq h4]
      exact L.neck_mem_connectedComponent (h0.trans h) (h0.trans_le ht.1) mem_connectedComponent
    · conv_lhs => rw [← hy, L.pushNeck_neck h0 h.le]

variable [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] [IsManifold J ∞ N]
  [MeasurableSpace N] [BorelSpace N] [BoundarylessManifold J N]
  [Nonempty N] {hf : IsLocalFrameOn J E' ∞ f univ} {S : SliceTerm hf pairTwist} {κ : Type*}
  [Finite κ] {Ψ : κ → TorusColumn J N (Fin 2 → ℤˣ)} [MeasurableSpace L.toPiece]
  [BorelSpace L.toPiece] {P Q : Perturbation (I := 𝓡 4) L.toPiece.frame pairTwist} {T : ℝ}

/-- **The free part** of a half with a perturbation on the end and further terms after the time
`T`, if the end starts late. -/
theorem IsLateChange.exists_isFreeHalf (h : L.IsLateChange hf Ψ T P Q) (hP : L.IsStartTerm S V P)
    (hΨ : IsColumnSystem V Ψ) (hV : IsOpen V) (hVG : ∀ (g : Fin 2 → ℤˣ), ∀ y ∈ V, g • y ∈ V)
    (hT : 0 < T) :
    ∃ W : Set L.toPiece, (∀ x ∈ L.startPart V, L.neckTime x < T → x ∈ W) ∧
      ∃ b₀ : ℝ≥0, ∀ b ≥ b₀, (L.later b).IsFreeHalf V Q W := by
  cases nonempty_fintype κ
  obtain ⟨b₁, hb₁⟩ := h.exists_support_subset
  set Φ := fun k => (Ψ k).strip hf L.isProductEnd
  set B := ⋃ k, (Φ k).beam (Icc T b₁)
  have hB : ∀ x ∈ B, L.neckTime x ∈ Icc T b₁ := fun x hx => by
    obtain ⟨k, hk⟩ := mem_iUnion.1 hx
    obtain ⟨p, hp, hpJ, rfl⟩ := TorusStrip.exists_coord_eq_of_mem_beam hk
    exact (congrArg (· ∈ Icc T b₁) (neckTime_strip k hp)).mpr hpJ
  refine ⟨L.startPart V \ B, fun x hx hxT => ⟨hx, fun h => (hB x h).1.not_gt hxT⟩,
    b₁.toNNReal, fun b hb => ⟨?_, fun g x hx => ⟨smul_mem_startPart hVG g hx.1, fun hgx => hx.2 ?_⟩,
      fun x => ?_, fun {t y} ht => ?_, ?_, ⟨0, fun x hx => ⟨fun h' => ?_, fun h' => ?_⟩⟩⟩⟩
  · exact (isOpen_startPart hV).sdiff (isClosed_iUnion_of_finite fun k =>
      ((Φ k).isCompact_beam hT).isClosed)
  · obtain ⟨k, g', p, hp⟩ := mem_iUnion.1 hgx
    exact mem_iUnion.2 ⟨k, g' * g, p, by rwa [mul_smul]⟩
  · have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 4)) L.toPiece
    have h1 : ∀ (k : κ) (p p' : Fin 4 → ℝ), 0 < p 0 → 0 < p' 0 →
        (Φ k).coord p' ∈ connectedComponent ((Φ k).coord p) := fun k p p' hp hp' =>
      L.neck_mem_connectedComponent hp hp' ((Ψ k).coord_mem_connectedComponent _ _)
    have h2 := isPreconnected_diff_biUnion_beam (Φ := Φ) (b := b₁) L.toPiece.isLocalFrameOn
      ((isOpen_startPart hV).inter (isOpen_connectedComponent (x := (x : L.toPiece))))
      (isPreconnected_startPart (L := L) x) le_rfl hT (fun k => ?_)
      (fun k l p p' hp hp' hpp => ?_) Finset.univ
    · rwa [show ⋃ k ∈ Finset.univ, (Φ k).beam (Icc T b₁) = B by simp [B], inter_comm,
        inter_sdiff_assoc, inter_comm] at h2
    · by_cases hk : (Φ k).coord ![1, 0, 0, 0] ∈ connectedComponent x
      · refine .inl fun p hp => ⟨(neck_mem_startPart_iff hp).2 fun _ => hΨ.coord_mem k _, ?_⟩
        rw [connectedComponent_eq hk]
        exact h1 k ![1, 0, 0, 0] p one_pos hp
      · refine .inr (disjoint_left.2 fun z hz hzk => hk ?_)
        obtain ⟨p, hp, -, rfl⟩ := TorusStrip.exists_coord_eq_of_mem_beam hzk
        rw [connectedComponent_eq hz.2]
        exact h1 k p ![1, 0, 0, 0] hp one_pos
    · have h3 := L.neck.injOn (L.isProductEnd.mem_source hp) (L.isProductEnd.mem_source hp') hpp
      have h4 : (Ψ k).coord _ = (Ψ l).coord _ := congrArg Prod.snd h3
      have h5 := (Ψ k).coord_mem_connectedComponent (fun i => p i.succ) 0
      rw [h4] at h5
      exact (hΨ.existsUnique _).unique h5 ((Ψ l).coord_mem_connectedComponent _ 0)
  · have h1 : (0 : ℝ) < t + 2 + b := by positivity
    have h2 : b₁ ≤ b := Real.toNNReal_le_iff_le_coe.1 hb
    rw [later_neck, mem_sdiff, neck_mem_startPart_iff h1]
    refine ⟨fun h => h.1 (by linarith [b.2]), fun h => ⟨fun _ => h, fun h' => ?_⟩⟩
    have h3 := (hB _ h').2
    rw [L.isProductEnd.height (t + 2 + b, y) h1] at h3
    linarith
  · refine disjoint_left.2 fun x hx hxQ => (hb₁ hxQ).elim (fun h' => ?_) hx.2
    rw [hP.support_eq] at h'
    exact h' hx.1
  · exact absurd (h'.trans_eq (L.neckTime_eq_of_time x hx)) (by norm_num)
  · exact absurd ((hT.trans_le (hB x h').1).trans_eq (L.neckTime_eq_of_time x hx)) (by norm_num)

end TwistedHalf

end FurtherProofs.PropertyP
