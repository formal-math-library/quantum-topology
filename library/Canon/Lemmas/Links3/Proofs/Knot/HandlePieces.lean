/-
Births, deaths and saddles in the movie of a link cobordism.
-/
import Canon.Lemmas.Links3.Proofs.Knot.CobordismSlice
import Canon.Lemmas.Links3.Proofs.Knot.TimeIndex
import Canon.Published3.LinkCobordism.HandlePieces

/-!
# Births, deaths and saddles in the movie of a link cobordism

Two descriptions of the pieces of a movie in which one handle is added agree.  The proofs take the
cobordism to be a surface in the slab `ℝ³ × [0, 1]` (`Knot.LinkCobordism.toSlab`), and tell a birth,
a death and a saddle apart by the two slices and by the local extrema of the time.  The official
pieces are told apart by the index of the critical point of the time.

## Main results

* `Published3.Links.HandlePieces.isHandlePiece_toSlab_iff`: one handle is added over a disc.
* `Published3.Links.HandlePieces.isCirclePiece_toSlab_iff`: births and deaths.
* `Published3.Links.HandlePieces.isSaddlePiece_toSlab_iff`: saddles.
-/

noncomputable section

open Filter Knot Set
open Canon (cylinderOver openRoundDisc roundDisc)
open scoped Manifold ContDiff Topology

namespace Published3.Links.HandlePieces

section Discs

variable {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ} {x : EuclideanSpace ℝ (Fin 3)}

/-- The cylinder over a closed round disc, in the two notations. -/
theorem mem_cylinderOver_roundDisc (hr : 0 < r) :
    x ∈ cylinderOver (roundDisc (c 0, c 1) r) ↔ x ∈ vertCylinder (Metric.closedBall c r) := by
  rw [vertCylinder, mem_preimage, Metric.mem_closedBall, EuclideanSpace.dist_eq,
    Real.sqrt_le_left hr.le]
  simp [Real.dist_eq, Diagram.vertProj, cylinderOver, roundDisc]

/-- The cylinder over an open round disc, in the two notations. -/
theorem mem_cylinderOver_openRoundDisc (hr : 0 < r) :
    x ∈ cylinderOver (openRoundDisc (c 0, c 1) r) ↔ x ∈ vertCylinder (Metric.ball c r) := by
  rw [vertCylinder, mem_preimage, Metric.mem_ball, EuclideanSpace.dist_eq, Real.sqrt_lt' hr]
  simp [Real.dist_eq, Diagram.vertProj, cylinderOver, openRoundDisc]

end Discs

variable {n₀ n₁ : ℕ} {L₀ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n₀}
  {L₁ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n₁} {S : Knot.LinkCobordism L₀ L₁}
  {a b r : ℝ} {c : EuclideanSpace ℝ (Fin 2)} {k : ℕ} {M M' : Canon.Link}

/-- Where a slice is a link the time has no critical point. -/
theorem not_isCriticalPoint (hM : S.toSlab.IsSliceAt a M)
    {p : EuclideanSpace ℝ (Fin 3) × ℝ} (hp : p.2 = a) : ¬ LinkCobordism.IsCriticalPoint S p := by
  intro h
  have h' := TimeIndex.isCriticalPoint_toSlab_iff.2 h
  obtain ⟨x, t⟩ := p
  obtain rfl : t = a := hp
  obtain ⟨i, s, rfl⟩ := M.exists_eq_curve (hM.1.subset h'.1)
  obtain ⟨w, hw, hwf⟩ := hM.2 i s
  exact hw.ne' (h'.2 w (Canon.LinkCobordism.mem_tangentSpan_of_isPositiveFrame _ hwf).1)

/-- **Handle pieces agree**: between two times of the slab at which the slices are links, one handle
is added over a round disc in the sense of the proofs exactly when one handle of some index is added
there. -/
theorem isHandlePiece_toSlab_iff (ha : 0 ≤ a) (hb : b ≤ 1) (hM : S.toSlab.IsSliceAt a M)
    (hM' : S.toSlab.IsSliceAt b M') :
    S.toSlab.IsHandlePiece a b M (c 0, c 1) r ↔ ∃ k, LinkCobordism.IsHandlePiece S a b c r k := by
  have hI : Icc a b ⊆ Icc 0 1 := Icc_subset_Icc ha hb
  have hpiece : 0 < r → {q ∈ S.toSlab.carrier | q.1 ∈ cylinderOver (roundDisc (c 0, c 1) r) ∧
      q.2 ∈ Icc a b} = LinkCobordism.partOver S a b c r := fun hr => by
    ext q
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1.1, h3, (mem_cylinderOver_roundDisc hr).1 h2⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨⟨h1, hI h2⟩, (mem_cylinderOver_roundDisc hr).2 h3, h2⟩
  have hrest : 0 < r → a ≤ b → ((∀ τ ∈ Icc a b,
      S.toSlab.slice τ \ cylinderOver (openRoundDisc (c 0, c 1) r) =
        M.image \ cylinderOver (openRoundDisc (c 0, c 1) r)) ↔
      ∀ t ∈ Icc a b, ∀ x ∉ vertCylinder (Metric.ball c r), (x, t) ∈ S.carrier ↔
        (x, a) ∈ S.carrier) := fun hr hab => by
    refine forall₂_congr fun t ht => ?_
    rw [← hM.1, Set.ext_iff]
    refine forall_congr' fun x => and_congr_left_iff.trans ?_
    rw [mem_cylinderOver_openRoundDisc hr]
    exact imp_congr_right fun _ => iff_congr (and_iff_left (hI ht))
      (and_iff_left (hI (left_mem_Icc.2 hab)))
  constructor
  · rintro ⟨hr, h1, ⟨f, hf, hfp⟩, h3, p, hp, hpU, hpt, hu⟩
    have hab : a ≤ b := hpt.1.trans hpt.2
    obtain ⟨hp01, k, hk⟩ := TimeIndex.isNondegenerateCriticalPoint_toSlab_iff.1 hp
    have hpc := TimeIndex.isCriticalPoint_toSlab_iff.1 hp.1
    have hpp : p ∈ LinkCobordism.partOver S a b c r := hpiece hr ▸ ⟨hp.1.1, hpU, hpt⟩
    refine ⟨k, hr, (hrest hr hab).1 h1, hpiece hr ▸ h3, ⟨fun q => f ((q.1 0, q.1 1), q.2), ?_,
      fun q hq => ?_⟩, p, hpp, ?_, ?_, hk, fun q hq hqc => ?_⟩
    · fun_prop
    · rw [← hpiece hr] at hq
      simpa [Diagram.vertProj] using hfp q hq
    · exact hpt.1.lt_of_ne fun h => not_isCriticalPoint hM h.symm hpc
    · exact hpt.2.lt_of_ne fun h => not_isCriticalPoint hM' h hpc
    · exact hu q (TimeIndex.isCriticalPoint_toSlab_iff.2 hqc)
        ((mem_cylinderOver_roundDisc hr).2 hq.2.2) hq.2.1
  · rintro ⟨k, hr, h1, h2, ⟨f, hf, hfp⟩, p, hp, hpa, hpb, hk, hu⟩
    have hab : a ≤ b := hp.2.1.1.trans hp.2.1.2
    refine ⟨hr, (hrest hr hab).2 h1, ⟨fun q => f (!₂[q.1.1, q.1.2], q.2), ?_, fun q hq => ?_⟩,
      (hpiece hr).symm ▸ h2, p, TimeIndex.isNondegenerateCriticalPoint_toSlab_iff.2
        ⟨⟨ha.trans_lt hpa, hpb.trans_le hb⟩, k, hk⟩, (mem_cylinderOver_roundDisc hr).2 hp.2.2,
      hp.2.1, fun q hq hqU hqt => hu q ?_ ?_⟩
    · exact hf.comp ((contDiff_euclidean.2 (Fin.forall_fin_two.2
        ⟨contDiff_fst.fst, contDiff_fst.snd⟩)).prodMk contDiff_snd)
    · exact hfp q (hpiece hr ▸ hq)
    · exact hpiece hr ▸ ⟨hq.1, hqU, hqt⟩
    · exact TimeIndex.isCriticalPoint_toSlab_iff.1 hq

/-- Where the time has a local extremum on the surface it is critical. -/
theorem isCriticalPoint_of_isLocalExtrOn {p : EuclideanSpace ℝ (Fin 3) × ℝ} (hp : p ∈ S.carrier)
    (h : IsLocalExtrOn Prod.snd S.carrier p) : LinkCobordism.IsCriticalPoint S p := by
  obtain ⟨V, φ, hφ, q, hq, rfl⟩ := S.exists_chart' p hp
  refine ⟨V, φ, hφ, q, hq, rfl, Manifold.isCriticalPoint_iff_fderiv.2
    ⟨(hφ.differentiableAt hq).snd, IsLocalExtr.fderiv_eq_zero ?_⟩⟩
  rw [IsLocalExtrOn, ← TimeIndex.map_nhds_eq hφ hq] at h
  exact h

/-- If the slice at one of the times misses the closed disc, then near a point strictly between the
two times the surface stays over that disc. -/
theorem partOver_mem_nhdsWithin {t : ℝ} {m : EuclideanSpace ℝ (Fin 3) × ℝ}
    (h : ∀ t ∈ Icc a b, ∀ x ∉ vertCylinder (Metric.ball c r),
      (x, t) ∈ S.carrier ↔ (x, a) ∈ S.carrier) (ht : t ∈ Icc a b)
    (hS : ∀ x ∈ vertCylinder (Metric.closedBall c r), (x, t) ∉ S.carrier)
    (hm : m ∈ LinkCobordism.partOver S a b c r) (hma : a < m.2) (hmb : m.2 < b) :
    LinkCobordism.partOver S a b c r ∈ 𝓝[S.carrier] m := by
  have hball : m.1 ∈ vertCylinder (Metric.ball c r) := by
    by_contra hn
    exact hS m.1 hm.2.2 ((h t ht m.1 hn).2 ((h m.2 hm.2.1 m.1 hn).1 hm.1))
  have hO : IsOpen (vertCylinder (Metric.ball c r)) :=
    Metric.isOpen_ball.preimage (by unfold Diagram.vertProj; fun_prop)
  have h1 : ∀ᶠ q : EuclideanSpace ℝ (Fin 3) × ℝ in 𝓝[S.carrier] m,
      q.1 ∈ vertCylinder (Metric.ball c r) :=
    nhdsWithin_le_nhds (continuousAt_fst.eventually (hO.mem_nhds hball))
  have h2 : ∀ᶠ q : EuclideanSpace ℝ (Fin 3) × ℝ in 𝓝[S.carrier] m, q.2 ∈ Icc a b :=
    nhdsWithin_le_nhds (continuousAt_snd.eventually (Icc_mem_nhds hma hmb))
  filter_upwards [self_mem_nhdsWithin, h1, h2] with q hq h1 h2
  exact ⟨hq, h2, preimage_mono Metric.ball_subset_closedBall h1⟩

/-- If a handle is added over a disc that misses the first slice, then a circle is born. -/
theorem eq_zero_of_forall_notMem (h : LinkCobordism.IsHandlePiece S a b c r k)
    (ha : ∀ x ∈ vertCylinder (Metric.closedBall c r), (x, a) ∉ S.carrier) : k = 0 := by
  obtain ⟨-, h1, ⟨e⟩, -, p, hp, hpa, hpb, hk, hu⟩ := h
  obtain ⟨m, hm, hmin⟩ := (isCompact_iff_compactSpace.2 e.symm.compactSpace).exists_isMinOn ⟨p, hp⟩
    continuous_snd.continuousOn
  have hma : a < m.2 := hm.2.1.1.lt_of_ne fun h => ha m.1 hm.2.2 (h ▸ hm.1)
  have hloc : IsLocalMinOn Prod.snd S.carrier m := hmin.filter_mono (le_principal_iff.2
    (partOver_mem_nhdsWithin h1 (left_mem_Icc.2 (hpa.trans hpb).le) ha hm hma
      ((hmin hp).trans_lt hpb)))
  rw [hu m hm (isCriticalPoint_of_isLocalExtrOn hm.1 (.inl hloc))] at hloc
  exact (TimeIndex.hasMorseIndex_spec hk).2.1.2 hloc

/-- If a handle is added over a disc that misses the last slice, then a circle dies. -/
theorem eq_two_of_forall_notMem (h : LinkCobordism.IsHandlePiece S a b c r k)
    (hb : ∀ x ∈ vertCylinder (Metric.closedBall c r), (x, b) ∉ S.carrier) : k = 2 := by
  obtain ⟨-, h1, ⟨e⟩, -, p, hp, hpa, hpb, hk, hu⟩ := h
  obtain ⟨m, hm, hmax⟩ := (isCompact_iff_compactSpace.2 e.symm.compactSpace).exists_isMaxOn ⟨p, hp⟩
    continuous_snd.continuousOn
  have hmb : m.2 < b := hm.2.1.2.lt_of_ne fun h => hb m.1 hm.2.2 (h ▸ hm.1)
  have hloc : IsLocalMaxOn Prod.snd S.carrier m := hmax.filter_mono (le_principal_iff.2
    (partOver_mem_nhdsWithin h1 (right_mem_Icc.2 (hpa.trans hpb).le) hb hm
      (hpa.trans_le (hmax hp)) hmb))
  rw [hu m hm (isCriticalPoint_of_isLocalExtrOn hm.1 (.inr hloc))] at hloc
  exact (TimeIndex.hasMorseIndex_spec hk).2.2.2 hloc

/-- A link that is the slice at a time misses a closed disc when the surface does so at that
time. -/
theorem forall_shadow_notMem_iff {t : ℝ} (hr : 0 < r) (ht : t ∈ Icc (0 : ℝ) 1)
    (hM : S.toSlab.IsSliceAt t M) : (∀ i s, M.shadow i s ∉ roundDisc (c 0, c 1) r) ↔
      ∀ x ∈ vertCylinder (Metric.closedBall c r), (x, t) ∉ S.carrier := by
  constructor
  · intro h x hx hxS
    obtain ⟨i, s, rfl⟩ := M.exists_eq_curve (hM.1.subset ⟨hxS, ht⟩)
    exact h i s ((mem_cylinderOver_roundDisc hr).2 hx)
  · exact fun h i s hs => h (M.curve i s) ((mem_cylinderOver_roundDisc hr).1 hs)
      (hM.1.superset (M.mem_image_curve i s)).1

/-- Let `M` and `M'` be the slices at the two times, in one order or the other, with the same points
outside the disc, and let `M'` have a point over it.  Then `M` misses the closed disc and one handle
is added there exactly when a circle is born or dies there. -/
theorem isHandlePiece_and_iff_isCirclePiece (ha : 0 ≤ a) (hb : b ≤ 1)
    (hM : S.toSlab.IsSliceAt a M ∧ S.toSlab.IsSliceAt b M' ∨
      S.toSlab.IsSliceAt a M' ∧ S.toSlab.IsSliceAt b M)
    (h : M.image \ cylinderOver (openRoundDisc (c 0, c 1) r) =
      M'.image \ cylinderOver (openRoundDisc (c 0, c 1) r)) {i : Fin M'.numComponents} {s : ℝ}
    (hs : M'.shadow i s ∈ openRoundDisc (c 0, c 1) r) :
    S.toSlab.IsHandlePiece a b M (c 0, c 1) r ∧ (∀ i s, M.shadow i s ∉ roundDisc (c 0, c 1) r) ↔
      LinkCobordism.IsCirclePiece S a b c r := by
  have hlt : ∀ {k}, LinkCobordism.IsHandlePiece S a b c r k →
      a ∈ Icc (0 : ℝ) 1 ∧ b ∈ Icc (0 : ℝ) 1 :=
    fun ⟨_, _, _, _, p, _, h1, h2, _⟩ => ⟨⟨ha, by linarith⟩, by linarith, hb⟩
  have hs' : M'.shadow i s ∈ roundDisc (c 0, c 1) r := LT.lt.le (α := ℝ) hs
  rcases hM with ⟨hM, hM'⟩ | ⟨hM', hM⟩
  · rw [isHandlePiece_toSlab_iff ha hb hM hM']
    constructor
    · rintro ⟨⟨k, hk⟩, h2⟩
      rw [forall_shadow_notMem_iff hk.1 (hlt hk).1 hM] at h2
      obtain rfl := eq_zero_of_forall_notMem hk h2
      exact .inl ⟨hk, h2⟩
    · rintro (⟨hk, h2⟩ | ⟨hk, h2⟩)
      · exact ⟨⟨_, hk⟩, (forall_shadow_notMem_iff hk.1 (hlt hk).1 hM).2 h2⟩
      · exact ((forall_shadow_notMem_iff hk.1 (hlt hk).2 hM').2 h2 i s hs').elim
  · have : S.toSlab.IsHandlePiece a b M (c 0, c 1) r ↔
        S.toSlab.IsHandlePiece a b M' (c 0, c 1) r := by
      rw [Canon.LinkCobordism.IsHandlePiece, h]
      rfl
    rw [this, isHandlePiece_toSlab_iff ha hb hM' hM]
    constructor
    · rintro ⟨⟨k, hk⟩, h2⟩
      rw [forall_shadow_notMem_iff hk.1 (hlt hk).2 hM] at h2
      obtain rfl := eq_two_of_forall_notMem hk h2
      exact .inr ⟨hk, h2⟩
    · rintro (⟨hk, h2⟩ | ⟨hk, h2⟩)
      · exact ((forall_shadow_notMem_iff hk.1 (hlt hk).1 hM').2 h2 i s hs').elim
      · exact ⟨⟨_, hk⟩, (forall_shadow_notMem_iff hk.1 (hlt hk).2 hM).2 h2⟩

/-- At a critical point of the time over the disc of a handle piece the index is `1` exactly when
the time has no local extremum there. -/
theorem eq_one_iff {p : EuclideanSpace ℝ (Fin 3) × ℝ} (hp : p.2 ∈ Ioo (0 : ℝ) 1)
    (hk : LinkCobordism.HasMorseIndex S p k) :
    k = 1 ↔ ¬ IsLocalExtrOn (fun q => q.2) S.toSlab.carrier p := by
  have hn : 𝓝[S.toSlab.carrier] p = 𝓝[S.carrier] p :=
    nhdsWithin_inter_of_mem' (nhdsWithin_le_nhds
      (continuousAt_snd.eventually (Icc_mem_nhds hp.1 hp.2)))
  obtain ⟨h2, hmin, hmax⟩ := TimeIndex.hasMorseIndex_spec hk
  rw [IsLocalExtrOn, hn]
  change _ ↔ ¬ (IsLocalMinOn Prod.snd S.carrier p ∨ IsLocalMaxOn Prod.snd S.carrier p)
  rw [← hmin, ← hmax]
  omega

/-- **Births and deaths agree**: two drawings show a circle piece of the surface in the slab exactly
when they draw its slices at the two times, in one order or the other, a circle is born or dies over
a round disc, and the drawings agree outside it while the last circle of the second lies over it. -/
theorem isCirclePiece_toSlab_iff {D : Canon.LinkDiagram} (ha : 0 ≤ a) (hb : b ≤ 1)
    (V : D.Drawing M) (V' : D.addCircle.Drawing M') : S.toSlab.IsCirclePiece a b V V' ↔
      (S.toSlab.IsSliceAt a M ∧ S.toSlab.IsSliceAt b M' ∨
        S.toSlab.IsSliceAt a M' ∧ S.toSlab.IsSliceAt b M) ∧
      ∃ c r, LinkCobordism.IsCirclePiece S a b c r ∧
        V.AgreesOutside V' (openRoundDisc (c 0, c 1) r) ∅ ∅ (fun i => i)
          (fun k => .inr (k.castSucc : Fin (D.numFreeCircles + 1))) ∧
        ∀ s, M'.shadow (V'.freeCircle (Fin.last D.numFreeCircles)).1 s ∈
          openRoundDisc (c 0, c 1) r := by
  constructor
  · rintro ⟨hs, d, r, h1, h2, h3, h4⟩
    obtain ⟨c, rfl⟩ : ∃ c : EuclideanSpace ℝ (Fin 2), (c 0, c 1) = d := ⟨!₂[d.1, d.2], rfl⟩
    exact ⟨hs, c, r, (isHandlePiece_and_iff_isCirclePiece ha hb hs h3.2.2.2.2 (h4 0)).1 ⟨h1, h2⟩,
      h3, h4⟩
  · rintro ⟨hs, c, r, h1, h3, h4⟩
    obtain ⟨h1, h2⟩ := (isHandlePiece_and_iff_isCirclePiece ha hb hs h3.2.2.2.2 (h4 0)).2 h1
    exact ⟨hs, (c 0, c 1), r, h1, h2, h3, h4⟩

/-- **Saddles agree**: two drawings show a saddle piece of the surface in the slab exactly when they
draw its slices at the two times, two arcs are joined the other way over a round disc, and there the
drawings differ by a saddle along the given band. -/
theorem isSaddlePiece_toSlab_iff {D : Canon.LinkDiagram} (ha : 0 ≤ a) (hb : b ≤ 1)
    (band : D.SaddleBand) (V : D.Drawing M) (V' : (D.saddle band).Drawing M') :
    S.toSlab.IsSaddlePiece a b band V V' ↔
      (S.toSlab.IsSliceAt a M ∧ S.toSlab.IsSliceAt b M') ∧
      ∃ c r, LinkCobordism.IsSaddlePiece S a b c r ∧
        (∀ i, V.crossingPoint i ∉ roundDisc (c 0, c 1) r ∧
          V'.crossingPoint i ∉ roundDisc (c 0, c 1) r) ∧
        V.AgreesOutside V' (openRoundDisc (c 0, c 1) r) ∅ ∅ (fun i => i)
          (fun k => band.point (.inr k)) ∧
        V.HasTwoArcsOver (c 0, c 1) r band.ends.1 band.ends.2 ∧
        V'.HasTwoArcsOver (c 0, c 1) r band.newEnds.1 band.newEnds.2 := by
  constructor
  · rintro ⟨hs, d, r, h1, h2, h3, h4, h5, h6⟩
    obtain ⟨c, rfl⟩ : ∃ c : EuclideanSpace ℝ (Fin 2), (c 0, c 1) = d := ⟨!₂[d.1, d.2], rfl⟩
    obtain ⟨k, hk⟩ := (isHandlePiece_toSlab_iff ha hb hs.1 hs.2).1 h1
    obtain ⟨hr, -, -, -, p, hp, hpa, hpb, hkp, -⟩ := id hk
    have hp01 : p.2 ∈ Ioo (0 : ℝ) 1 := ⟨ha.trans_lt hpa, hpb.trans_le hb⟩
    obtain rfl : k = 1 := (eq_one_iff hp01 hkp).2 (h6 p
      (TimeIndex.isNondegenerateCriticalPoint_toSlab_iff.2 ⟨hp01, k, hkp⟩).1
      ((mem_cylinderOver_roundDisc hr).2 hp.2.2) hp.2.1)
    exact ⟨hs, c, r, hk, h2, h3, h4, h5⟩
  · rintro ⟨hs, c, r, h1, h2, h3, h4, h5⟩
    refine ⟨hs, (c 0, c 1), r, (isHandlePiece_toSlab_iff ha hb hs.1 hs.2).2 ⟨1, h1⟩, h2, h3, h4, h5,
      fun q hq hqU hqt => ?_⟩
    obtain ⟨hr, -, -, -, p, hp, hpa, hpb, hkp, hu⟩ := h1
    obtain rfl := hu q ⟨hq.1.1, hqt, (mem_cylinderOver_roundDisc hr).1 hqU⟩
      (TimeIndex.isCriticalPoint_toSlab_iff.1 hq)
    exact (eq_one_iff ⟨ha.trans_lt hpa, hpb.trans_le hb⟩ hkp).1 rfl

end Published3.Links.HandlePieces
