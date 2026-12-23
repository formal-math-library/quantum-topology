import Canon.Lemmas.SharedLemmasB.CrossinglessDiagram
import Canon.Lemmas.SharedLemmasB.Proofs.MarkedCurveDiagram
import Canon.Lemmas.CurveDiagram.HomotopicTrans
import Canon.Lemmas.Manifold.InteriorPush
import Canon.Lemmas.FurtherNotions.Bracelet.ClosedCurve
import Canon.Lemmas.FurtherNotions.Bracelet.Shortcut
import Canon.Other.Proofs.Lemmas.Skein.MarkedDisc.Arcs
import Canon.Other.Proofs.Lemmas.Skein.Positivity.NullChains
import Canon.Skein.Diagram.Taut

/-!
# Taut curve diagrams

A curve diagram on a marked surface is taut when it has the fewest crossings in its homotopy class
and no contractible component.  `CurveDiagram.IsTaut` allows every homotopy that keeps the ends of
the arcs at their marked points; `Canon.MarkedSurface.CurveDiagram.IsTaut` keeps the arcs fixed near
their ends, and asks only the loops not to be contractible.  The two agree for diagrams without
arcs.  With arcs the first condition implies the second one, and is stronger.

## Main definitions

* `Published.Links.TautDiagram.SameCurves`: the translation between the two kinds of diagrams.

## Main results

* `Published.Links.TautDiagram.isTaut_iff`: the two notions agree for diagrams without arcs.
* `Published.Links.TautDiagram.isTaut_of_isTaut`: the implication for all diagrams.
* `Published.Links.TautDiagram.isTaut_teardropDiagram_and_not`: a diagram with an arc for which the
  two differ.
-/

open Set Function
open Canon.MarkedSurface (paramDomain innerDomain curveVelocityWithin)
open Manifold (velocity)
open scoped Manifold ContDiff

namespace Published.Links.TautDiagram

/-- A bijection of disjoint unions that keeps the two sides is a pair of bijections. -/
theorem exists_sumCongr {α β γ δ : Type*} (Φ : α ⊕ β ≃ γ ⊕ δ)
    (h : ∀ c, (Φ c).isLeft = c.isLeft) :
    ∃ (σ : α ≃ γ) (τ : β ≃ δ), Φ = Equiv.sumCongr σ τ := by
  have hr : ∀ c, (Φ c).isRight = c.isRight := fun c => by
    rw [← Sum.bnot_isLeft, ← Sum.bnot_isLeft, h]
  refine ⟨Equiv.sumIsLeft.symm.trans ((Φ.subtypeEquiv fun c => by rw [h]).trans Equiv.sumIsLeft),
    Equiv.sumIsRight.symm.trans ((Φ.subtypeEquiv fun c => by rw [hr]).trans Equiv.sumIsRight),
    Equiv.ext ?_⟩
  rintro (a | b)
  · simp
  · simp

open Path.Homotopic.Quotient in
/-- The track of a constant map is trivial. -/
theorem track_of_forall_eq {Y X : Type*} [TopologicalSpace Y] [SimplyConnectedSpace Y]
    [TopologicalSpace X] {F : C(Y, X)} {x : X} (h : ∀ y, F y = x) (a b : Y) :
    track F a b (h a) (h b) = Path.Homotopic.Quotient.refl x :=
  track_eq_mk F (h a) (h b) (PathConnectedSpace.somePath a b) (Path.refl x) fun _ => (h _).symm

open Path.Homotopic.Quotient FurtherNotions.Bracelet in
/-- A closed curve that is freely homotopic to a constant one is null-homotopic. -/
theorem track_eq_refl_of_homotopy {X : Type*} [TopologicalSpace X] {G : C(ℝ × ℝ, X)}
    (hG : ∀ r ∈ Icc (0 : ℝ) 1, G (r, 0) = G (r, 1)) {f : C(ℝ, X)}
    (h0 : ∀ s ∈ Icc (0 : ℝ) 1, G (0, s) = f s) {y : X} (h1 : ∀ s ∈ Icc (0 : ℝ) 1, G (1, s) = y)
    (hf : f 1 = f 0) : track f 0 1 rfl hf = Path.Homotopic.Quotient.refl (f 0) := by
  obtain ⟨q, hq⟩ := exists_trans_track_eq (g := ContinuousMap.const ℝ y) (y := y) hG h0 h1 rfl hf
    rfl rfl
  rw [track_of_forall_eq (F := ContinuousMap.const ℝ y) (fun _ => rfl) 0 1, trans_refl] at hq
  rw [← trans_refl (track f 0 1 rfl hf), ← trans_symm q, ← trans_assoc, hq]

open Path.Homotopic.Quotient in
/-- A closed curve in `U` is a null segment exactly when the class of one turn is trivial. -/
theorem isNullSegment_iff_track {Y : Type*} [TopologicalSpace Y] {U : Set Y} (f : C(ℝ, U))
    (h : f 1 = f 0) :
    Canon.IsNullSegment U (fun t => (f t : Y)) 0 1 ↔
      track f 0 1 rfl h = Path.Homotopic.Quotient.refl (f 0) := by
  have hj : ∀ t, Joined (f 0) (f t) := fun t =>
    ⟨(PathConnectedSpace.somePath (0 : ℝ) t).map f.continuous⟩
  have hr : Canon.RunsIn (f 0) (fun t => (f t : Y)) (uIcc 0 1) :=
    ⟨(continuous_subtype_val.comp f.continuous).continuousOn, fun t _ => ⟨(f t).2, hj t⟩⟩
  have hq : Canon.throughLoop (hj 1) (hj 0) ((Path.segment 1 0).map f.continuous) =
      Canon.throughLoop (hj 0) (hj 0) ((Path.segment (1 : ℝ) 0).push f h rfl) :=
    Canon.throughLoop_congr fun _ => rfl
  have ht : (track f 0 1 rfl h).trans (track f 1 0 h rfl) = Path.Homotopic.Quotient.refl (f 0) := by
    rw [track_trans, track_self]
  rw [Canon.isNullSegment_iff hr (congrArg Subtype.val h).symm,
    Canon.segmentValue_eq hr f hj fun _ _ => rfl, Canon.continuousSegmentValue, hq,
    Canon.throughLoop_eq_one_iff, ← Path.Homotopic.Quotient.eq, mk_push, mk_refl]
  constructor
  · intro h'
    rwa [h', trans_refl] at ht
  · intro h'
    rwa [h', refl_trans] at ht

variable {S : Canon.MarkedSurface}

/-- A homotopy of closed curves in the complement of the marked points, between curves in the
interior, can be pushed into the interior. -/
theorem exists_push {k : ℕ} {F : Fin k → ℝ × ℝ → S.carrier}
    (hF : ∀ j, ContinuousOn (F j) (Icc 0 1 ×ˢ univ))
    (hper : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, Periodic (fun s => F j (t, s)) 1)
    (hM : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, ∀ s, F j (t, s) ∉ S.marked) {A : Set S.carrier}
    (hA : IsClosed A) (hAi : A ⊆ (𝓡∂ 2).interior S.carrier) :
    ∃ p : S.carrier → S.carrier, Continuous p ∧ (∀ x ∈ A, p x = x) ∧
      ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, ∀ s, p (F j (t, s)) ∈ S.freePoints := by
  set L := A ∪ ((𝓡∂ 2).interior S.carrier ∩ S.marked)
  set K := ⋃ j, F j '' (Icc 0 1 ×ˢ Icc 0 1)
  have hK : IsCompact K := isCompact_iUnion fun j =>
    (isCompact_Icc.prod isCompact_Icc).image_of_continuousOn
      ((hF j).mono (prod_mono_right (subset_univ _)))
  obtain ⟨h, hc, -, hfix, hoff, -, hi⟩ := Manifold.exists_interiorPush_fixing (I := 𝓡∂ 2) (L := L)
    (hA.union (S.marked.finite_toSet.subset inter_subset_right).isClosed)
    (union_subset hAi inter_subset_left) hK
  refine ⟨fun x => h (1, x), hc.comp (by fun_prop), fun x hx => hfix 1 x (Or.inl hx),
    fun j t ht s => ?_⟩
  have hin : (𝓡∂ 2).IsInteriorPoint (h (1, F j (t, s))) := by
    refine hi _ (mem_iUnion.2 ⟨j, (t, Int.fract s), ⟨ht, Int.fract_nonneg s,
      (Int.fract_lt_one s).le⟩, ?_⟩)
    simpa using (hper j t ht).sub_int_mul_eq (x := s) ⌊s⌋
  refine ⟨hin, fun hm => ?_⟩
  by_cases hx : F j (t, s) ∈ L
  · exact hM j t ht s (hfix 1 _ hx ▸ hm : F j (t, s) ∈ (S.marked : Set S.carrier))
  · exact hoff 1 _ hx (Or.inr ⟨hin, hm⟩)

variable [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)]

/-- The smooth curve diagram `D'` has the curves of the marked diagram `D`: arcs and loops are
numbered apart in `D'` and together in `D`. -/
structure SameCurves (D : Canon.MarkedSurface.CurveDiagram S)
    (D' : CurveDiagram (𝓡∂ 2) S.carrier S.marked) where
  /-- The correspondence of the numberings. -/
  equiv : Fin D'.nA ⊕ Fin D'.nL ≃ Fin D.numCurves
  isArc_equiv : ∀ c, D.isArc (equiv c) = c.isLeft
  path_eq : ∀ c, D'.path c = D.curve (equiv c)

/-- Every marked diagram has the curves of a smooth curve diagram. -/
theorem nonempty_sameCurves (D : Canon.MarkedSurface.CurveDiagram S) :
    ∃ D' : CurveDiagram (𝓡∂ 2) S.carrier S.marked, Nonempty (SameCurves D D') :=
  let ⟨D', e, h₁, h₂⟩ := SharedLemmasB.exists_curveDiagram D
  ⟨D', ⟨⟨e, h₁, h₂⟩⟩⟩

namespace SameCurves

variable {D D₂ : Canon.MarkedSurface.CurveDiagram S}
  {D' D₂' : CurveDiagram (𝓡∂ 2) S.carrier S.marked}

theorem paramDomain_eq (h : SameCurves D D') (c : Fin D'.nA ⊕ Fin D'.nL) :
    paramDomain (D.isArc (h.equiv c)) = CurveDiagram.dom c := by
  rw [h.isArc_equiv]
  rcases c with i | j <;> rfl

theorem innerDomain_eq (h : SameCurves D D') (c : Fin D'.nA ⊕ Fin D'.nL) :
    innerDomain (D.isArc (h.equiv c)) = interior (CurveDiagram.dom c) := by
  rw [h.isArc_equiv]
  rcases c with i | j
  · exact interior_Icc.symm
  · exact interior_univ.symm

theorem openDom_subset (h : SameCurves D D') (c : Fin D'.nA ⊕ Fin D'.nL) :
    CurveDiagram.openDom c ⊆ innerDomain (D.isArc (h.equiv c)) := by
  rw [h.isArc_equiv]
  rcases c with i | j
  · exact Subset.rfl
  · exact subset_univ _

/-- Diagrams with the same curves have the same crossings. -/
theorem cross_eq (h : SameCurves D D') : D'.cross = D.crossingPoints := by
  ext x
  constructor
  · rintro ⟨a, b, hab, ha, hb, hax, hbx⟩
    refine ⟨_, _, _, h.openDom_subset _ ha, _, h.openDom_subset _ hb, h.path_eq a.1 ▸ hax,
      h.path_eq b.1 ▸ hbx, fun hs => hab (Prod.ext (h.equiv.injective hs.1) ?_)⟩
    exact SharedLemmasB.eq_of_eq_add_int (SharedLemmasB.openDom_subset_Ico _ ha)
      (SharedLemmasB.openDom_subset_Ico _ hb) hs.2
  · rintro ⟨i, j, s, hs, t, ht, hix, hjx, hne⟩
    obtain ⟨c, rfl⟩ := h.equiv.surjective i
    obtain ⟨d, rfl⟩ := h.equiv.surjective j
    rw [h.innerDomain_eq] at hs ht
    obtain ⟨u, hu, hus, n, hn⟩ := SharedLemmasB.exists_mem_openDom_add hs
    obtain ⟨v, hv, hvt, m, hm⟩ := SharedLemmasB.exists_mem_openDom_add ht
    refine ⟨(c, u), (d, v), fun he => hne ?_, hu, hv, by rw [hus, h.path_eq, hix],
      by rw [hvt, h.path_eq, hjx]⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    exact ⟨rfl, m - n, by push_cast; linarith⟩

/-- A deformation of a marked diagram with fixed germs at the ends of the arcs is a homotopy of the
smooth curve diagrams. -/
theorem homotopic (h : SameCurves D D') (h₂ : SameCurves D₂ D₂') (hd : D.Deforms D₂) :
    D'.Homotopic D₂' := by
  obtain ⟨e, he, H, hc, hfree, hper, hend, h0, h1⟩ := hd
  let Φ : Fin D'.nA ⊕ Fin D'.nL ≃ Fin D₂'.nA ⊕ Fin D₂'.nL :=
    h.equiv.trans (e.trans h₂.equiv.symm)
  have hΦ : ∀ c, h₂.equiv (Φ c) = e (h.equiv c) := fun c => h₂.equiv.apply_symm_apply _
  have hΦl : ∀ c, (Φ c).isLeft = c.isLeft := fun c => by
    rw [← h₂.isArc_equiv, hΦ, he, h.isArc_equiv]
  obtain ⟨σA, σL, hσ⟩ := exists_sumCongr Φ hΦl
  have hdom : ∀ c, paramDomain (D.isArc (h.equiv c)) = CurveDiagram.dom c := h.paramDomain_eq
  let pr : ℝ → ℝ := fun t => projIcc 0 1 zero_le_one t
  have hpr : ∀ t ∈ Icc (0 : ℝ) 1, pr t = t := fun t ht => by simp only [pr, projIcc_of_mem _ ht]
  have hprI : ∀ t, pr t ∈ Icc (0 : ℝ) 1 := fun t => (projIcc 0 1 zero_le_one t).2
  refine ⟨{ F := fun c p => H (h.equiv c) (pr p.1) p.2
            continuousOn := fun c => ?_
            zero := fun c s hs => ?_
            one := ⟨σA, σL, fun c => ⟨Homeomorph.refl ℝ, ?_, fun _ => Or.inl fun _ => rfl, ?_⟩⟩
            periodic := fun j t => hper _ (h.isArc_equiv (.inr j)) _ (hprI t)
            end_mem := fun i t ht => ?_
            notMem := fun c t ht s hs => ?_ }⟩
  · rw [← hdom]
    refine (hc (h.equiv c)).congr fun p hp => ?_
    dsimp only
    rw [hpr _ hp.1]
  · dsimp only
    rw [hpr 0 ⟨le_rfl, zero_le_one⟩, h0 _ (hdom c ▸ hs), h.path_eq]
  · rw [← hσ, (Homeomorph.refl ℝ).image_eq_preimage_symm]
    have := hΦl c
    generalize Φ c = d at this
    rcases c with i | j <;> rcases d with i' | j' <;> first | rfl | simp at this
  · intro s hs
    dsimp only
    rw [hpr 1 ⟨zero_le_one, le_rfl⟩, h1 _ (hdom c ▸ hs), ← hσ, h₂.path_eq, hΦ]
    rfl
  · obtain ⟨δ, hδ, hH⟩ := hend _ (h.isArc_equiv (.inl i))
    dsimp only
    rw [hH _ (hprI t) 0 ⟨le_rfl, zero_le_one⟩ (Or.inl hδ.le),
      hH _ (hprI t) 1 ⟨zero_le_one, le_rfl⟩ (Or.inr (by linarith)), ← h.path_eq]
    exact D'.end_mem i
  · exact (hfree _ _ (hprI t) s (h.openDom_subset c hs)).2

open Path.Homotopic.Quotient FurtherNotions.Bracelet in
/-- A loop is a trivial component, contractible off the marked points, exactly when it is
null-homotopic among the unmarked points of the interior. -/
theorem isTrivialComponent_iff (h : SameCurves D D') (j : Fin D'.nL) :
    D'.IsTrivialComponent (.inr j) ↔
      Canon.IsNullSegment S.freePoints (D.curve (h.equiv (.inr j))) 0 1 := by
  have hi : D.isArc (h.equiv (.inr j)) = false := h.isArc_equiv (.inr j)
  have hmem : ∀ t, D.curve (h.equiv (.inr j)) t ∈ S.freePoints := fun t =>
    D.isTransverse.mem_freePoints (by rw [hi]; trivial)
  have hc : Continuous (D.curve (h.equiv (.inr j))) := by
    have := (D.isTransverse.2.1 (h.equiv (.inr j))).continuousOn
    rw [hi] at this
    exact continuousOn_univ.1 this
  have hper : Periodic (D.curve (h.equiv (.inr j))) 1 := D.isTransverse.1 _ hi
  let f : C(ℝ, S.freePoints) := ⟨fun t => ⟨_, hmem t⟩, hc.subtype_mk _⟩
  have hfper : Periodic f 1 := fun t => Subtype.ext (hper t)
  have hf : f 1 = f 0 := by simpa using hfper 0
  refine Iff.trans ?_ (isNullSegment_iff_track f hf).symm
  constructor
  · rintro ⟨F, x, hF, h01, ⟨hP, hx⟩, hFper⟩
    -- the contraction avoids the marked points, and is pushed into the interior
    have hFM : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s, F (t, s) ∉ S.marked := fun t ht s => by
      rcases ht.2.eq_or_lt with rfl | h1
      · exact (h01 s trivial).2 ▸ hx rfl
      · have h2 : F (t, Int.fract s) = F (t, s) := by
          simpa using (hFper t).sub_int_mul_eq (x := s) ⌊s⌋
        exact h2 ▸ hP t ⟨ht.1, h1⟩ _ ⟨Int.fract_nonneg s, Int.fract_lt_one s⟩
    have hcl : IsClosed (range (D.curve (h.equiv (.inr j)))) := by
      rw [← hper.image_Icc one_pos 0]
      exact (isCompact_Icc.image hc).isClosed
    obtain ⟨p, hpc, hp, hpF⟩ := exists_push (k := 1) (F := fun _ => F) (fun _ => hF)
      (fun _ t _ => hFper t) (fun _ => hFM) hcl (range_subset_iff.2 fun t => (hmem t).1)
    have h0 : ∀ s, F (0, s) = D.curve (h.equiv (.inr j)) s := fun s => by
      rw [(h01 s trivial).1, h.path_eq]
    let pr : ℝ → unitInterval := projIcc 0 1 zero_le_one
    have hprc : Continuous pr := continuous_projIcc
    let G : C(ℝ × ℝ, S.freePoints) :=
      ⟨fun q => ⟨p (F (pr q.1, q.2)), hpF 0 _ (pr q.1).2 _⟩, (hpc.comp (hF.comp_continuous
        (by fun_prop) fun q => ⟨(pr q.1).2, trivial⟩)).subtype_mk _⟩
    have hG1 : ∀ s, G (1, s) = G (1, 0) := fun s => Subtype.ext <| congrArg p <| by
      change F (pr 1, s) = F (pr 1, 0)
      rw [show pr 1 = 1 from projIcc_right zero_le_one]
      exact (h01 s trivial).2.trans (h01 0 trivial).2.symm
    refine track_eq_refl_of_homotopy (G := G)
      (fun r _ => Subtype.ext (congrArg p (by simpa using (hFper (pr r) 0).symm)))
      (fun s _ => Subtype.ext ?_) (fun s _ => hG1 s) hf
    change p (F (pr 0, s)) = _
    rw [show pr 0 = 0 from projIcc_left zero_le_one]
    exact (hp _ ⟨s, (h0 s).symm⟩).trans (h0 s)
  · intro ht
    obtain ⟨F, hF, h0, h1, hFper⟩ := exists_periodic_homotopy (c := f)
      (d := ContinuousMap.const ℝ (f 0)) hfper (fun _ => rfl) (a := 0) (b := 0) (x := f 0) rfl
      (by rw [zero_add, hf]) rfl rfl (by
        refine Eq.trans ?_ (track_of_forall_eq (fun _ => rfl) _ _).symm
        have : ∀ r (_ : r = 1) (h : f r = f 0), track f 0 r rfl h =
            Path.Homotopic.Quotient.refl (f 0) := by
          rintro _ rfl -
          exact ht
        exact this _ (zero_add 1) _)
    refine ⟨fun p => F p, f 0, (continuous_subtype_val.comp hF).continuousOn,
      fun s _ => ⟨(congrArg Subtype.val (h0 s)).trans (congrFun (h.path_eq _) s).symm,
        congrArg Subtype.val (h1 s)⟩,
      ⟨fun t _ s _ => (F (t, s)).2.2, fun _ => (f 0).2.2⟩,
      fun t s => congrArg Subtype.val (hFper t s)⟩

end SameCurves

/-- A loop of a smooth curve diagram, run through forwards or backwards, has the velocity of the
loop up to the sign. -/
theorem curveVelocityWithin_loop (E : CurveDiagram (𝓡∂ 2) S.carrier S.marked) (j : Fin E.nL)
    (a : ℤˣ) {t v : ℝ} {n : ℤ} (h : (a : ℤ) * t = v + n) :
    curveVelocityWithin S false (fun s => E.path (.inr j) ((a : ℤ) * s)) t =
      ((a : ℤ) : ℝ) • velocity (𝓡∂ 2) (E.path (.inr j)) v := by
  have hc : MDifferentiable 𝓘(ℝ, ℝ) (𝓡∂ 2) (E.path (.inr j)) :=
    (contMDiffOn_univ.1 (E.contMDiffOn (.inr j))).mdifferentiable (by simp)
  have h1 := FurtherNotions.Bracelet.velocity_comp_mul_add (I := 𝓡∂ 2) (a := ((a : ℤ) : ℝ)) (b := -n)
    (x := t) (hc _)
  have h2 : (fun y => E.path (.inr j) ((a : ℤ) * y + -n)) =
      fun s => E.path (.inr j) ((a : ℤ) * s) := funext fun y => by
    have := (E.periodic j).sub_int_mul_eq (x := (a : ℤ) * y) n
    rwa [mul_one, sub_eq_add_neg] at this
  rw [h2, h, add_neg_cancel_right] at h1
  rw [← h1, curveVelocityWithin]
  exact congrArg (fun L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) => L 1)
    (congrFun mfderivWithin_univ t)

section Loops

variable (E : CurveDiagram (𝓡∂ 2) S.carrier S.marked) {n : ℕ} (σ : Fin n ≃ Fin E.nL)
  (a : Fin n → ℤˣ)

/-- Every time on a loop is a time of its first turn up to whole turns. -/
theorem exists_mem_Ico (i : Fin n) (t : ℝ) :
    ∃ v ∈ Ico (0 : ℝ) 1, E.path (.inr (σ i)) v = E.path (.inr (σ i)) ((a i : ℤ) * t) ∧
      ∃ m : ℤ, ((a i : ℤ) : ℝ) * t = v + m :=
  SharedLemmasB.exists_mem_openDom_add (c := .inr (σ i))
    (show ((a i : ℤ) : ℝ) * t ∈ interior (univ : Set ℝ) by rw [interior_univ]; trivial)

variable {E σ a} in
omit [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)] in
/-- Times of one place of the diagram differ by whole turns. -/
theorem exists_eq_add_of_eq {α : Type*} {β : Type*} {σ : Fin n ≃ β} {i j : Fin n} {s t v w : ℝ}
    {k m : ℤ} (hv : ((a i : ℤ) : ℝ) * s = v + k) (hw : ((a j : ℤ) : ℝ) * t = w + m)
    (h : ((.inr (σ i), v) : (α ⊕ β) × ℝ) = (.inr (σ j), w)) :
    i = j ∧ ∃ l : ℤ, t = s + l := by
  obtain ⟨h1, rfl⟩ := Prod.mk.inj h
  obtain rfl := σ.injective (Sum.inr_injective h1)
  refine ⟨rfl, a i * (m - k), ?_⟩
  have h2 : ((a i : ℤ) : ℝ) * (a i : ℤ) = 1 := by
    rw [← Int.cast_mul, Int.units_coe_mul_self, Int.cast_one]
  push_cast
  linear_combination (a i : ℤ) * (hw - hv) - (t - s) * h2

/-- Loops of a smooth curve diagram, each run through forwards or backwards, form a marked
diagram. -/
noncomputable def loops : Canon.MarkedSurface.CurveDiagram S where
  numCurves := n
  isArc _ := false
  curve i s := E.path (.inr (σ i)) ((a i : ℤ) * s)
  isTransverse := by
    refine ⟨fun i _ t => ?_, fun i => ?_, fun i t _ => ?_, fun _ h => by simp at h,
      fun i t _ => ?_, fun i j s _ t _ hst hne => ?_, fun i j k r _ s _ t _ hrs hst => ?_,
      fun _ _ h => by simp at h⟩
    · dsimp only
      rw [mul_add, mul_one]
      simpa using (E.periodic (σ i)).int_mul (a i) ((a i : ℤ) * t)
    · exact (contMDiffOn_univ.1 (E.contMDiffOn (.inr (σ i)))).comp_contMDiffOn
        (contMDiff_iff_contDiff.2 (contDiff_const.mul contDiff_id)).contMDiffOn
    · obtain ⟨v, hv, -, m, hm⟩ := exists_mem_Ico E σ a i t
      rw [curveVelocityWithin_loop E (σ i) (a i) hm]
      refine smul_ne_zero (by exact_mod_cast (a i).ne_zero) fun h0 => ?_
      have h1 := E.mfderivWithin_ne_zero (.inr (σ i)) v trivial
      rw [show CurveDiagram.dom (.inr (σ i) : Fin E.nA ⊕ Fin E.nL) = univ from rfl,
        mfderivWithin_univ] at h1
      exact h1 (ContinuousLinearMap.ext_ring h0)
    · obtain ⟨v, hv, hvt, -⟩ := exists_mem_Ico E σ a i t
      have h1 := E.notMem (.inr (σ i)) v hv
      rw [hvt, mem_union, not_or] at h1
      exact ⟨((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).2 h1.1, h1.2⟩
    · obtain ⟨v, hv, hvs, k, hk⟩ := exists_mem_Ico E σ a i s
      obtain ⟨w, hw, hwt, m, hm⟩ := exists_mem_Ico E σ a j t
      rw [curveVelocityWithin_loop E (σ i) (a i) hk, curveVelocityWithin_loop E (σ j) (a j) hm]
      have h1 : LinearIndependent ℝ ![velocity (𝓡∂ 2) (E.path (.inr (σ i))) v,
          velocity (𝓡∂ 2) (E.path (.inr (σ j))) w] :=
        E.transverse (.inr (σ i), v) (.inr (σ j), w) hv hw
          (fun h => hne (exists_eq_add_of_eq hk hm h)) (hvs.trans (hst.trans hwt.symm))
      rw [LinearIndependent.pair_iff] at h1 ⊢
      intro p q h
      rw [smul_smul, smul_smul] at h
      obtain ⟨h2, h3⟩ := h1 _ _ h
      exact ⟨(mul_eq_zero.1 h2).resolve_right (by exact_mod_cast (a i).ne_zero),
        (mul_eq_zero.1 h3).resolve_right (by exact_mod_cast (a j).ne_zero)⟩
    · obtain ⟨u, hu, hur, l, hl⟩ := exists_mem_Ico E σ a i r
      obtain ⟨v, hv, hvs, m, hm⟩ := exists_mem_Ico E σ a j s
      obtain ⟨w, hw, hwt, o, ho⟩ := exists_mem_Ico E σ a k t
      rcases E.simple (.inr (σ i), u) (.inr (σ j), v) (.inr (σ k), w) hu hv hw
        (hur.trans (hrs.trans hvs.symm)) (hur.trans (hrs.trans (hst.trans hwt.symm)))
        with h | h | h
      · exact Or.inl (exists_eq_add_of_eq hl hm h)
      · exact Or.inr (Or.inr (exists_eq_add_of_eq hl ho h))
      · exact Or.inr (Or.inl (exists_eq_add_of_eq hm ho h))

/-- The crossings of the loops are crossings of the smooth diagram. -/
theorem crossingPoints_loops_subset : (loops E σ a).crossingPoints ⊆ E.cross := by
  rintro x ⟨i, j, s, -, t, -, hs, ht, hne⟩
  obtain ⟨v, hv, hvs, k, hk⟩ := exists_mem_Ico E σ a i s
  obtain ⟨w, hw, hwt, m, hm⟩ := exists_mem_Ico E σ a j t
  exact ⟨(.inr (σ i), v), (.inr (σ j), w), fun h => hne (exists_eq_add_of_eq hk hm h), hv, hw,
    hvs.trans hs, hwt.trans ht⟩

end Loops

namespace SameCurves

variable {D : Canon.MarkedSurface.CurveDiagram S} {D' E : CurveDiagram (𝓡∂ 2) S.carrier S.marked}

/-- A homotopy of smooth curve diagrams without arcs gives a deformation of the marked diagram to a
diagram with no more crossings. -/
theorem exists_deforms (h : SameCurves D D') (hD : ∀ i, D.isArc i = false) (hE : D'.Homotopic E) :
    ∃ D₂ : Canon.MarkedSurface.CurveDiagram S,
      D.Deforms D₂ ∧ D₂.crossingPoints ⊆ E.cross := by
  obtain ⟨d⟩ := hE
  obtain ⟨σA, σL, hσ⟩ := d.one
  have : IsEmpty (Fin D'.nA) := ⟨fun i => by
    have := (h.isArc_equiv (.inl i)).symm.trans (hD _)
    simp at this⟩
  let κ : Fin D.numCurves ≃ Fin D'.nL := h.equiv.symm.trans (Equiv.emptySum _ _)
  have hκ : ∀ i, h.equiv (.inr (κ i)) = i := fun i => by
    rw [← Equiv.emptySum_symm_apply (α := Fin D'.nA)]
    simp [κ]
  choose ρ hρ hshift hpath using fun j => hσ (.inr j)
  have hsign : ∀ j, ∃ a : ℤˣ, ∀ s, ρ j (s + 1) = ρ j s + (a : ℤ) := fun j => by
    rcases hshift j rfl with h | h
    · exact ⟨1, fun s => by rw [h]; simp⟩
    · exact ⟨-1, fun s => by rw [h]; simp [sub_eq_add_neg]⟩
  choose a ha using hsign
  -- the curves at both ends of the homotopy run among the unmarked points of the interior
  have hfree : ∀ (B : CurveDiagram (𝓡∂ 2) S.carrier S.marked) (j : Fin B.nL) (t : ℝ),
      B.path (.inr j) t ∈ S.freePoints := fun B j t => by
    have h1 := B.notMem (.inr j) (Int.fract t) ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩
    rw [SharedLemmasB.path_fract, mem_union, not_or] at h1
    exact ⟨((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).2 h1.1, h1.2⟩
  have hcont : ∀ (B : CurveDiagram (𝓡∂ 2) S.carrier S.marked) (j : Fin B.nL),
      Continuous (B.path (.inr j)) := fun B j =>
    continuousOn_univ.1 (B.contMDiffOn (.inr j)).continuousOn
  have hcl : ∀ (B : CurveDiagram (𝓡∂ 2) S.carrier S.marked),
      IsClosed (⋃ j, range (B.path (.inr j))) := fun B => isClosed_iUnion_of_finite fun j => by
    rw [← (B.periodic j).image_Icc one_pos 0]
    exact (isCompact_Icc.image (hcont B j)).isClosed
  have hsub : ∀ (B : CurveDiagram (𝓡∂ 2) S.carrier S.marked),
      (⋃ j, range (B.path (.inr j))) ⊆ (𝓡∂ 2).interior S.carrier := fun B =>
    iUnion_subset fun j => range_subset_iff.2 fun t => (hfree B j t).1
  obtain ⟨p, hpc, hp, hpF⟩ := exists_push (F := fun j => d.F (.inr j))
    (fun j => d.continuousOn (.inr j)) (fun j t _ => d.periodic j t)
    (fun j t ht s => d.notMem_loop j ht s) ((hcl D').union (hcl E))
    (union_subset (hsub D') (hsub E))
  let c : ∀ i : Fin D.numCurves, ℝ → S.carrier := fun i => E.path (.inr (σL (κ i)))
  let G : Fin D.numCurves → ℝ × ℝ → S.carrier := fun i q => p (d.F (.inr (κ i)) q)
  let K : Fin D.numCurves → ℝ × ℝ → S.carrier := fun i q =>
    c i ((1 - q.1) * ρ (κ i) q.2 + q.1 * ((a (κ i) : ℤ) * q.2))
  have hG1 : ∀ i s, G i (1, s) = K i (0, s) := fun i s => by
    have h1 : d.F (.inr (κ i)) (1, s) = c i (ρ (κ i) s) := hpath (κ i) s trivial
    simp only [G, K, h1, sub_zero, one_mul, zero_mul, add_zero]
    exact hp _ (Or.inr (mem_iUnion.2 ⟨_, mem_range_self _⟩))
  refine ⟨loops E (κ.trans σL) fun i => a (κ i), ⟨Equiv.refl _, fun i => (hD i).symm,
    fun i u s => if u ≤ 1 / 2 then G i (2 * u, s) else K i (2 * u - 1, s), fun i => ?_,
    fun i u hu s _ => ?_, fun i _ u hu s => ?_, fun i hi => absurd hi (by rw [hD]; simp),
    fun i s _ => ?_, fun i s _ => ?_⟩, crossingPoints_loops_subset _ _ _⟩
  · rw [hD]
    refine CurveDiagram.continuousOn_glue (F := G i) (G := K i) (ρ := id) (A' := univ)
      (hpc.comp_continuousOn (d.continuousOn (.inr (κ i)))) ?_ continuous_id (mapsTo_univ _ _)
      fun s _ => hG1 i s
    exact ((hcont E _).comp (by fun_prop)).continuousOn
  · dsimp only
    split_ifs with h2
    · exact hpF (κ i) (2 * u) ⟨by linarith [hu.1], by linarith⟩ s
    · exact hfree E _ _
  · dsimp only
    split_ifs with h2
    · exact congrArg p (d.periodic (κ i) (2 * u) s)
    · simp only [K, ha]
      rw [show (1 - (2 * u - 1)) * (ρ (κ i) s + (a (κ i) : ℤ)) +
          (2 * u - 1) * ((a (κ i) : ℤ) * (s + 1)) = (1 - (2 * u - 1)) * ρ (κ i) s +
          (2 * u - 1) * ((a (κ i) : ℤ) * s) + (a (κ i) : ℤ) * 1 by ring]
      exact (E.periodic _).int_mul _ _
  · dsimp only
    rw [if_pos (by norm_num), mul_zero]
    simp only [G]
    rw [d.zero (.inr (κ i)) s trivial, hp _ (Or.inl (mem_iUnion.2 ⟨_, mem_range_self _⟩)),
      h.path_eq, hκ]
  · dsimp only
    rw [if_neg (by norm_num)]
    change c i ((1 - (2 * 1 - 1)) * ρ (κ i) s + (2 * 1 - 1) * ((a (κ i) : ℤ) * s)) =
      c i ((a (κ i) : ℤ) * s)
    congr 1
    ring

end SameCurves

variable {D : Canon.MarkedSurface.CurveDiagram S} {D' : CurveDiagram (𝓡∂ 2) S.carrier S.marked}

/-- A diagram that satisfies `CurveDiagram.IsTaut` also satisfies
`Canon.MarkedSurface.CurveDiagram.IsTaut`, whether it has arcs or not. -/
theorem isTaut_of_isTaut (h : SameCurves D D') (hT : D'.IsTaut) : D.IsTaut := by
  refine ⟨fun i hi hn => ?_, fun D₂ hD₂ => ?_⟩
  · obtain ⟨c, rfl⟩ := h.equiv.surjective i
    rcases c with k | j
    · have := (h.isArc_equiv (.inl k)).symm.trans hi
      simp at this
    · exact hT.2 (.inr j) ((h.isTrivialComponent_iff j).2 hn)
  · obtain ⟨D₂', ⟨h₂⟩⟩ := nonempty_sameCurves D₂
    rw [← h.cross_eq, ← h₂.cross_eq]
    exact hT.1 D₂' (h.homotopic h₂ hD₂)

/-- **Taut diagrams without arcs agree.** Let a marked diagram `D` without arcs and a smooth curve
diagram `D'` have the same curves. Then `D` satisfies `Canon.MarkedSurface.CurveDiagram.IsTaut`
exactly when `D'` satisfies `CurveDiagram.IsTaut`. -/
theorem isTaut_iff (h : SameCurves D D') (hD : ∀ i, D.isArc i = false) :
    D.IsTaut ↔ D'.IsTaut := by
  refine ⟨fun hT => ⟨fun E hE => ?_, fun c hc => ?_⟩, isTaut_of_isTaut h⟩
  · obtain ⟨D₂, hD₂, hsub⟩ := h.exists_deforms hD hE
    rw [h.cross_eq]
    exact (hT.2 D₂ hD₂).trans (ncard_le_ncard hsub E.doublePoints_finite)
  · rcases c with k | j
    · have := (h.isArc_equiv (.inl k)).symm.trans (hD _)
      simp at this
    · exact hT.1 _ (hD _) ((h.isTrivialComponent_iff j).1 hc)

omit [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)] in
open Canon.discSurface Canon.SmoothDisc Canon in
/-- **Null-homotopic arcs make the difference.** On the disc with four marked points on its boundary
circle, a simple arc that leaves one of them and returns without going round another is taut as a
marked diagram, but not as a smooth curve diagram, since it can be contracted. -/
theorem isTaut_teardropDiagram_and_not :
    teardropDiagram.IsTaut ∧
      ∀ [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)]
        (D' : CurveDiagram (𝓡∂ 2) _ (Canon.discSurface cardinalPoints).marked),
        Nonempty (SameCurves teardropDiagram D') → ¬ D'.IsTaut := by
  constructor
  · refine ⟨fun i hi => absurd hi (by simp [teardropDiagram, diagram]), fun D' _ => ?_⟩
    have h : teardropDiagram.crossingPoints = ∅ := by
      rw [Canon.MarkedSurface.CurveDiagram.crossingPoints_eq_empty_iff]
      intro i j s hs t ht hst
      refine ⟨Subsingleton.elim (α := Fin 1) i j, 0, ?_⟩
      have h1 := teardropDiagram_isPlane.eq_of_clamp_eq (i := 0) (j := 0)
        (Canon.MarkedSurface.innerDomain_subset _ hs)
        (Canon.MarkedSurface.innerDomain_subset _ ht) hst
      have := isPlaneArc_teardrop.injOn hs ht h1
      rw [this, Int.cast_zero, add_zero]
    rw [h, ncard_empty]
    exact Nat.zero_le _
  · rintro _ D' ⟨h⟩ hT
    obtain ⟨c, hc⟩ : ∃ c, h.equiv c = (0 : Fin 1) := ⟨_, h.equiv.apply_symm_apply _⟩
    have hpath : ∀ s, D'.path c s = clamp (teardrop s) := fun s => by rw [h.path_eq, hc]; rfl
    have hl : c.isLeft = true := (h.isArc_equiv c).symm.trans rfl
    obtain ⟨i, rfl⟩ : ∃ i, c = .inl i := Sum.isLeft_iff.1 hl
    have h0 : teardrop 0 = planePoint 1 0 := by simp [teardrop]
    have h1 : teardrop 1 = planePoint 1 0 := by simp [teardrop]
    have hp : ‖planePoint 1 0‖ = 1 := norm_planePoint_eq_one (by norm_num)
    have he : ∀ (t : ℝ) {v}, v = planePoint 1 0 →
        clamp ((1 - t) • v + t • planePoint 1 0) = clamp v := fun t v hv => by
      rw [hv, ← add_smul, sub_add_cancel, one_smul]
    refine hT.2 (.inl i) ⟨fun q => clamp ((1 - q.1) • teardrop q.2 + q.1 • planePoint 1 0),
      clamp (planePoint 1 0), ?_, fun s _ => ⟨?_, ?_⟩, ⟨fun t ht s hs => ?_, fun h => by simp at h⟩,
      fun t _ => ⟨?_, ?_⟩⟩
    · have := isPlaneArc_teardrop.smooth.continuous
      exact (continuous_clamp.comp (by fun_prop)).continuousOn
    · refine Eq.trans (congrArg clamp ?_) (hpath s).symm
      rw [sub_zero, one_smul, zero_smul, add_zero]
    · exact congrArg clamp (by rw [sub_self, zero_smul, one_smul, zero_add])
    · have hv : ‖(1 - t) • teardrop s + t • planePoint 1 0‖ < 1 := by
        have h2 := isPlaneArc_teardrop.inner_norm s hs
        have h3 : 0 < 1 - t := by linarith [ht.2]
        calc _ ≤ (1 - t) * ‖teardrop s‖ + t * 1 := by
              refine (norm_add_le _ _).trans_eq ?_
              rw [norm_smul, norm_smul, Real.norm_of_nonneg h3.le, Real.norm_of_nonneg ht.1, hp]
          _ < (1 - t) * 1 + t * 1 := by gcongr
          _ = 1 := by ring
      intro hm
      have h4 := norm_val_cardinal hm
      rw [val_clamp hv.le] at h4
      exact hv.ne h4
    · exact (he t h0).trans (hpath 0).symm
    · exact (he t h1).trans (hpath 1).symm

end Published.Links.TautDiagram
