/-
The two sides of a pushed family and the splitting of its discs that vanish at the neck.
-/
import Canon.Lemmas.FloerApplications.Based.Isotopy.Families
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Cap.LeftEdge
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Cap.Witness
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.PairSplit
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Upper.Proofs.PushedBlock
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Upper.Pushed

/-!
# The sides of a pushed family

The pushed left circles lie in the interior of the left core and the circles of a node in the
right core.  So with the lower circles outside a capped piece the pushed left circles form an
admissible diagram when the whole family does, and a closed part of the interior of the left core
has outside it, off these circles, the region of the basepoint alone.  Discs of the lower circles
and the pushed family that vanish at the neck marks are pairs of discs of the two sides.

## Main results

* `FloerTheory.BorderedUniqueness.isAdmissible_leftPushed`: the left diagram is admissible.
* `FloerTheory.BorderedUniqueness.Cap.exists_closed_core`: the closed part.
* `FloerTheory.BorderedUniqueness.exists_discPair_pushed`: the two discs.
-/

open scoped Manifold ContDiff Topology Real
open Set Metric HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis BorderedFloer
open BorderedFloer.Gluing Manifold3
open FarFloer.Based hiding MultiDiagram
open FarFloer.Based.Isotopy (IsDiagramFamily withCircles isDiagramFamily_lower)
open FloerAnalysis.Isotopy (bandCurve)
open FloerTheory.BorderedUniqueness.Cap FloerTheory.BorderedUniqueness.Glue
open SymmetricProductSpace (points)

noncomputable section

namespace FloerTheory.BorderedUniqueness

variable {W : PointedMatchedCircle 1} {L : AnalyticBorderedDiagram W.reverse}
  {H : AnalyticBorderedDiagram W}

local instance : Nonempty (GluedSurface L H) := ⟨gluedBasepoint L H⟩

/-- A closed part of the interior of the left core around a compact set of it, outside which, off
the circles of a capped left piece and the set, there is only the region of the basepoint. -/
theorem Cap.exists_closed_core {X : Set (GluedSurface L H)} (hX : IsCompact X)
    (hXC : X ⊆ interior (leftCore L H)) :
    ∃ C' : Set (GluedSurface L H), IsClosed C' ∧ C' ⊆ interior (leftCore L H) ∧ X ⊆ C' ∧
      ∀ (i : Fin 2), ∀ p ∈ (circleSet (leftLower L H i) ∪ X)ᶜ, p ∉ C' →
        gluedBasepoint L H ∈ connectedComponentIn (circleSet (leftLower L H i) ∪ X)ᶜ p := by
  set K : ℝ → Set (GluedSurface L H) := fun ρ => right L H '' (H.endChart.symm '' ball 0 ρ)ᶜ
  have hK : ∀ ρ ∈ Ioo (1 / 16 : ℝ) 1, IsClosed (K ρ) := fun ρ hρ => by
    refine ((H.endChart.symm.isOpen_image_of_subset_source isOpen_ball fun z hz =>
      mem_endChart_target H ((mem_ball_zero_iff.1 hz).trans hρ.2)).isClosed_compl.isCompact
      |>.image_of_continuousOn ((right L H).continuousOn.mono fun y hy => ?_)).isClosed
    exact mem_right_of_notMem L H le_rfl (notMem_disc_of_ball hρ.1 hy)
  -- outside the left core
  have hout : (leftCore L H)ᶜ ⊆ right L H '' (H.endChart.symm '' closedBall 0 (3 / 16))ᶜ := by
    intro p hp
    rcases exists_outer_or_neck L H p with ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩ | ⟨r, hr, θ, -, rfl⟩
    · exact absurd ⟨x, fun h => hx (image_mono (ball_subset_ball (by norm_num)) h), rfl⟩ hp
    · exact ⟨y, notMem_disc_of_ball (by norm_num) hy, rfl⟩
    have hr3 : r < 1 / 3 := not_le.1 fun h => hp ⟨_, fun h' => by
      obtain ⟨z, hz, he⟩ := h'
      have hn := norm_neckAt (θ := θ) (show 0 ≤ r by linarith [hr.1])
      rw [L.endChart.symm.injOn (mem_endChart_target L ((mem_ball_zero_iff.1 hz).trans
        (by norm_num))) (mem_endChart_target L (hn.trans_lt (by linarith [hr.2]))) he,
        mem_ball_zero_iff, hn] at hz
      linarith, rfl⟩
    rw [neckAt_eq_right_symm L H ⟨by linarith [hr.1], by linarith [hr.2]⟩]
    refine ⟨_, fun h => ?_, rfl⟩
    have hn := norm_neckAt (θ := -θ) (show (0 : ℝ) ≤ 1 / (16 * r) by
      exact div_nonneg zero_le_one (by linarith [hr.1]))
    rw [symm_mem_disc_iff H (hn.trans_lt (by
      rw [div_lt_one (by linarith [hr.1])]; linarith [hr.1])) (by norm_num), hn,
      div_le_iff₀ (by linarith [hr.1])] at h
    linarith
  have hcl : (interior (leftCore L H))ᶜ ⊆ K (3 / 16) := by
    rw [← closure_compl]
    exact closure_minimal (hout.trans (image_mono (compl_subset_compl.2
      (image_mono ball_subset_closedBall)))) (hK _ ⟨by norm_num, by norm_num⟩)
  -- the compact set is off that part
  have hKX : Disjoint X (K (3 / 16)) := by
    have hopen : right L H '' (H.endChart.symm '' closedBall 0 (3 / 16))ᶜ ⊆ (leftCore L H)ᶜ := by
      rintro _ ⟨y, hy, rfl⟩ ⟨x, hx, he⟩
      obtain ⟨z, hz, hz1, rfl, rfl⟩ := (left_eq_right_iff L H
        (mem_left_of_notMem L H le_rfl (notMem_disc_of_ball (by norm_num) hx))
        (mem_right_of_notMem L H (by norm_num) hy)).1 he
      have h3 : 1 / 3 ≤ ‖z‖ := not_lt.1 fun h => hx ⟨z, mem_ball_zero_iff.2 h, rfl⟩
      refine hy ⟨_, mem_closedBall_zero_iff.2 ?_, rfl⟩
      rw [norm_div, norm_one, norm_mul, Complex.norm_ofNat, div_le_iff₀ (by linarith)]
      linarith
    refine disjoint_left.2 ?_
    rintro _ hx ⟨y, hy, rfl⟩
    refine absurd (hXC hx) ?_
    rw [← mem_compl_iff, ← closure_compl]
    by_cases hd : y ∈ H.endChart.symm '' closedBall 0 (3 / 16)
    · obtain ⟨w, hw, rfl⟩ := hd
      have hwn : ‖w‖ = 3 / 16 := le_antisymm (mem_closedBall_zero_iff.1 hw)
        (not_lt.1 fun h => hy ⟨w, mem_ball_zero_iff.2 h, rfl⟩)
      set g : ℝ → GluedSurface L H := fun t => right L H (H.endChart.symm ((t : ℂ) * w)) with hg
      have hg1 : g 1 = right L H (H.endChart.symm w) := by simp [hg]
      have hgc : ContinuousAt g 1 := by
        refine ((right L H).continuousAt ?_).comp
          ((H.endChart.continuousAt_symm ?_).comp (by fun_prop))
        · rw [Complex.ofReal_one, one_mul]
          exact mem_right_of_notMem L H le_rfl (notMem_disc_of_ball (by norm_num) hy)
        · rw [Complex.ofReal_one, one_mul]
          exact mem_endChart_target H (hwn.trans_lt (by norm_num))
      rw [← hg1]
      refine mem_closure_of_tendsto
        (hgc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 1))) ?_
      filter_upwards [Ioo_mem_nhdsGT (one_lt_two (α := ℝ))] with t ht
      refine hopen ⟨_, fun h => ?_, rfl⟩
      have hn : ‖(t : ℂ) * w‖ = t * (3 / 16) := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [ht.1]), hwn]
      rw [symm_mem_disc_iff H (hn.trans_lt (by linarith [ht.2])) (by norm_num), hn] at h
      linarith [ht.1]
    · exact subset_closure (hopen ⟨y, hd, rfl⟩)
  -- so it is off a little more
  obtain ⟨ρ, hρ, hρX⟩ : ∃ ρ ∈ Ioo (1 / 8 : ℝ) (3 / 16), Disjoint X (K ρ) := by
    set ρ : ℕ → ℝ := fun n => 3 / 16 - 1 / (32 * (n + 1))
    have hρ : ∀ n, ρ n ∈ Ioo (1 / 8 : ℝ) (3 / 16) := fun n => by
      have h0 : (0 : ℝ) < 32 * (n + 1) := by positivity
      have h1 : 1 / (32 * ((n : ℝ) + 1)) ≤ 1 / 32 := one_div_le_one_div_of_le (by norm_num)
        (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
      exact ⟨by simp only [ρ]; linarith, sub_lt_self _ (one_div_pos.2 h0)⟩
    have hmono : Monotone ρ := fun m n hmn => by
      simp only [ρ]
      gcongr
    have hne : X ∩ ⋂ n, K (ρ n) = ∅ := by
      refine eq_empty_of_forall_notMem fun p ⟨hp, hpK⟩ => ?_
      rw [mem_iInter] at hpK
      obtain ⟨y, hy, rfl⟩ := hpK 0
      refine disjoint_left.1 hKX hp ⟨y, ?_, rfl⟩
      rintro ⟨w, hw, rfl⟩
      rw [mem_ball_zero_iff] at hw
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show (0 : ℝ) < 32 * (3 / 16 - ‖w‖) by linarith)
      obtain ⟨y', hy', he⟩ := hpK n
      have hsrc : ∀ {σ : ℝ}, σ ∈ Ioo (1 / 8 : ℝ) (3 / 16) → ∀ {q : H.Surface},
          q ∉ H.endChart.symm '' ball 0 σ → q ∈ (right L H).source := fun hσ _ hq =>
        mem_right_of_notMem L H le_rfl (notMem_disc_of_ball (by linarith [hσ.1]) hq)
      obtain rfl := (right L H).injOn (hsrc (hρ n) hy') (hsrc (hρ 0) hy) he
      refine hy' ⟨w, mem_ball_zero_iff.2 ?_, rfl⟩
      have : 1 / (32 * ((n : ℝ) + 1)) < 3 / 16 - ‖w‖ := by
        rw [mul_comm, ← div_div, div_lt_iff₀ (by norm_num)]
        linarith
      simp only [ρ]
      linarith
    obtain ⟨n, hn⟩ := hX.elim_directed_family_closed (fun n => K (ρ n))
      (fun n => hK _ ⟨by linarith [(hρ n).1], by linarith [(hρ n).2]⟩) hne
      (Antitone.directed_ge fun m n hmn =>
        image_mono (compl_subset_compl.2 (image_mono (ball_subset_ball (hmono hmn)))))
    exact ⟨ρ n, hρ n, disjoint_iff_inter_eq_empty.2 hn⟩
  set O := right L H '' (H.endChart.symm '' closedBall 0 ρ)ᶜ
  have hOK : O ⊆ K ρ := image_mono (compl_subset_compl.2 (image_mono ball_subset_closedBall))
  refine ⟨Oᶜ, ((right L H).isOpen_image_of_subset_source
    (isCompact_disc H (by linarith [hρ.2])).isClosed.isOpen_compl
    fun y hy => mem_right_of_notMem L H (by linarith [hρ.1]) hy).isClosed_compl,
    compl_subset_comm.1 fun p hp => ?_, fun p hp hpO => disjoint_left.1 hρX hp (hOK hpO),
    fun i p hp hpO => basepoint_mem_connectedComponentIn_left L H i
      ⟨hρ.1.le, by linarith [hρ.2]⟩ (hρX.mono_right hOK) (not_not.1 hpO) hp⟩
  obtain ⟨y, hy, rfl⟩ := hcl hp
  exact ⟨y, notMem_disc_of_ball hρ.2 hy, rfl⟩

variable {GB : Fin L.genus → ℝ × ℝ → GluedSurface L H} {Qw : Set (GluedSurface L H)}
  {c : Fin H.genus → Circle → GluedSurface L H} {v : ℝ}

/-- The pushed left circles are in the interior of the left core. -/
theorem range_bandCurve_subset_interior (hGL : IsLeftBands L H GB) (hv : |v| < 1 / 2)
    (l : Fin L.genus) : range (bandCurve GB (v, 0) l) ⊆ interior (leftCore L H) := by
  rw [hGL.bands.range_bandCurve]
  rintro _ ⟨s, rfl⟩
  exact not_not.1 (hGL.bands.notMem l _ ((Isotopy.abs_wave_le _ s).trans_lt
    (by simpa using hv.trans one_half_lt_one)))

private theorem pushedWith_inl (l : Fin L.genus) :
    pushedWith L H GB v c ((upperIndex L H).symm (.inl l)) = bandCurve GB (v, 0) l :=
  congrArg (Sum.elim (bandCurve GB (v, 0)) c) (Equiv.apply_symm_apply (upperIndex L H) (.inl l))

private theorem pushedWith_inr (j : Fin H.genus) :
    pushedWith L H GB v c ((upperIndex L H).symm (.inr j)) = c j :=
  congrArg (Sum.elim (bandCurve GB (v, 0)) c) (Equiv.apply_symm_apply (upperIndex L H) (.inr j))

/-- A pushed family lists the pushed left circles and the right ones. -/
theorem pushedWith_append (k : Fin (L.genus + H.genus)) :
    pushedWith L H GB v c ((finSumFinEquiv.symm.trans (upperIndex L H).symm) k) =
      Fin.append (bandCurve GB (v, 0)) c k := by
  refine Fin.addCases (fun a => ?_) (fun a => ?_) k <;>
    simp only [Equiv.trans_apply, finSumFinEquiv_symm_apply_castAdd,
      finSumFinEquiv_symm_apply_natAdd, Fin.append_left, Fin.append_right]
  · exact pushedWith_inl a
  · exact pushedWith_inr a

/-- A pushed family on its torus, read by the two sides. -/
theorem torus_pushedWith :
    torus (range ∘ pushedWith L H GB v c) =
      torus (range ∘ Fin.append (bandCurve GB (v, 0)) c) :=
  (torus_comp_perm _ ((finSumFinEquiv (m := L.genus) (n := H.genus)).symm.trans
    (upperIndex L H).symm)).symm.trans
      (congrArg torus (funext fun k => congrArg range (pushedWith_append k)))

variable (hd : IsDiagramFamily (gluedBased L H) (pushedWith L H GB v c))
  (hx : CurveFamily.Crosses (gluedBased L H).lower (pushedWith L H GB v c))

include hd hx in
/-- Read by the two sides a pushed family is a family. -/
theorem isCurveFamily_append_pushed : IsCurveFamily (Fin.append (bandCurve GB (v, 0)) c) := by
  have h := (withCircles (isDiagramFamily_lower (gluedBased L H)) hd hx).isCurveFamily_upper
  rw [show Fin.append (bandCurve GB (v, 0)) c = pushedWith L H GB v c ∘
    ((finSumFinEquiv (m := L.genus) (n := H.genus)).symm.trans (upperIndex L H).symm) from
    funext fun k => (pushedWith_append k).symm]
  exact ⟨fun k => h.injective _, h.disjoint.comp_of_injective (Equiv.injective _),
    fun k => h.contMDiff _, fun k s => h.velocity_ne_zero _ s⟩

include hd in
/-- The pushed left circles are a family of the capped left piece. -/
theorem isDiagramFamily_leftPushed (i : Fin 2) :
    IsDiagramFamily (leftBased L H i) (bandCurve GB (v, 0)) := by
  have he : ∀ l, pushedWith L H GB v c ((upperIndex L H).symm (.inl l)) =
      bandCurve GB (v, 0) l := pushedWith_inl
  have hsub : circleSet (bandCurve GB (v, 0)) ⊆ circleSet (pushedWith L H GB v c) :=
    subset_union_left.trans circleSet_pushedWith.ge
  have hw : gluedBasepoint L H ∉ circleSet (pushedWith L H GB v c) :=
    hd.w_notMem (⟨0, Nat.one_pos⟩ : Fin (gluedBased L H).k)
  have hemb : ∀ l, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (bandCurve GB (v, 0) l) :=
    fun l => he l ▸ hd.isSmoothEmbedding _
  refine ⟨hemb, fun a b hab => ?_, fun _ h => hw (hsub h), fun p hp => ?_⟩
  · have := hd.disjoint (show (upperIndex L H).symm (Sum.inl a) ≠ (upperIndex L H).symm (Sum.inl b)
      from fun h => hab (Sum.inl_injective ((upperIndex L H).symm.injective h)))
    beta_reduce at this
    rw [he, he] at this
    exact this
  have hcomp : IsPreconnected (circleSet (pushedWith L H GB v c))ᶜ :=
    isPreconnected_of_forall (gluedBasepoint L H) fun q hq =>
      ⟨_, connectedComponentIn_subset _ _, (hd.component q hq).exists.choose_spec,
        mem_connectedComponentIn hq, isPreconnected_connectedComponentIn⟩
  have hdense : Dense (circleSet (pushedWith L H GB v c))ᶜ :=
    dense_compl_iUnion_range (S := (gluedBased L H).Surface)
      ((gluedBased L H).isCurveFamily_of_isSmoothEmbedding hd.isSmoothEmbedding hd.disjoint)
  exact existsUnique_basepoint (hcomp.subset_closure (compl_subset_compl.2 hsub)
    (by rw [hdense.closure_eq]; exact subset_univ _)) (fun h => hw (hsub h)) p hp

include hx in
/-- They cross the lower circles of the capped left piece. -/
theorem crosses_leftPushed (i : Fin 2) :
    CurveFamily.Crosses (leftBased L H i).lower (bandCurve GB (v, 0)) := fun a l s t e => by
  have hl : (gluedBased L H).lower (pieceLower L H i (.inl a)) = leftLower L H i a :=
    congrArg (lowerCircle L H) (Equiv.apply_symm_apply (lowerIndex L H) _)
  have he := pushedWith_inl (L := L) (H := H) (GB := GB) (v := v) (c := c) l
  have := hx (pieceLower L H i (.inl a)) ((upperIndex L H).symm (.inl l)) s t
  rw [hl, he] at this
  exact this e

/-- **The left diagram is admissible** when that of the whole pushed family is. -/
theorem isAdmissible_leftPushed
    (hadm : (withCircles (isDiagramFamily_lower (gluedBased L H)) hd hx).IsAdmissible) (i : Fin 2) :
    (withCircles (isDiagramFamily_lower (leftBased L H i)) (isDiagramFamily_leftPushed hd i)
      (crosses_leftPushed hx i)).IsAdmissible := by
  obtain ⟨Q, -, hQ⟩ := exists_isCircleWitness hadm
  refine FarFloer.Based.Isotopy.isAdmissible_withCircles (D := leftBased L H i)
    (isDiagramFamily_lower (leftBased L H i)) (isDiagramFamily_leftPushed hd i)
    (crosses_leftPushed hx i) (Q := Q) ?_
  refine isCircleWitness_of_subfamilies hQ ?_ ?_ ?_ ?_
  · exact fun a b hab => (leftBased L H i).lower_disjoint hab
  · exact (isDiagramFamily_leftPushed hd i).disjoint
  · rintro _ ⟨a, rfl⟩
    exact ⟨pieceLower L H i (.inl a),
      congrArg (fun f => range (lowerCircle L H f)) (Equiv.apply_symm_apply (lowerIndex L H) _)⟩
  · rintro _ ⟨l, rfl⟩
    exact ⟨(upperIndex L H).symm (.inl l), congrArg range (pushedWith_inl l)⟩

/-- **The upper torus of a pushed family** consists of pairs in the two cores. -/
theorem exists_eq_appendTuple_of_mem_pushed (hGL : IsLeftBands L H GB) (h : IsRightNode L H Qw c)
    (hv : |v| < 1 / 2)
    {z : SymmetricProductSpace (GluedSurface L H) (L.genus + H.genus)}
    (hz : z ∈ torus (range ∘ pushedWith L H GB v c)) :
    ∃ p ∈ torus (range ∘ bandCurve GB (v, 0)), ∃ q ∈ torus (range ∘ c),
      z = Stab.appendTuple (p, q) ∧ (∀ r ∈ points p, r ∈ leftCore L H) ∧
        ∀ r ∈ points q, r ∈ rightCore L H := by
  rw [torus_pushedWith] at hz
  obtain ⟨r, hr, rfl⟩ := hz
  refine ⟨_, ⟨fun a => r (Fin.castAdd _ a), fun a => by simpa using hr (Fin.castAdd _ a), rfl⟩,
    _, ⟨fun a => r (Fin.natAdd _ a), fun a => by simpa using hr (Fin.natAdd _ a), rfl⟩,
    by rw [Stab.appendTuple_mk, Fin.append_castAdd_natAdd], fun a ha => ?_, fun a ha => ?_⟩
  · obtain ⟨k, rfl⟩ := SymmetricProductSpace.mem_points_mk.1 ha
    exact interior_subset (range_bandCurve_subset_interior hGL hv k
      (by simpa using hr (Fin.castAdd _ k)))
  · obtain ⟨k, rfl⟩ := SymmetricProductSpace.mem_points_mk.1 ha
    exact range_subset_rightCore h k (by simpa using hr (Fin.natAdd _ k))

/-- **The two discs.**  At structures that are the complex one at the tuples with a point outside
the cores, a disc of the lower circles and a pushed family that vanishes at the neck marks and
starts at a pair is the pair of a disc of the left side and one of the right side of the same
arc. -/
theorem exists_discPair_pushed (hd : IsDiagramFamily (gluedBased L H) (pushedWith L H GB v c))
    (hx : CurveFamily.Crosses (gluedBased L H).lower (pushedWith L H GB v c))
    (hGL : IsLeftBands L H GB) (h : IsRightNode L H Qw c) (hv : |v| < 1 / 2)
    {P : EndomorphismPath 𝓘(ℝ, Fin (gluedBased L H).d → ℂ)
      (SymmetricProductSpace (gluedBased L H).Surface (gluedBased L H).d)}
    (hP : ∀ s ∈ Icc (0 : ℝ) 1,
      ∀ t : SymmetricProductSpace (gluedBased L H).Surface (gluedBased L H).d,
      (∃ r ∈ points t, r ∉ leftCore L H ∪ rightCore L H) →
        ∀ a : Fin (gluedBased L H).d → ℂ, P s t a = Complex.I • a)
    {x y : SymmetricProductSpace (gluedBased L H).Surface (gluedBased L H).d}
    (hy : y ∈ torus (range ∘ pushedWith L H GB v c))
    {φ : WhitneyClass (torus (range ∘ (gluedBased L H).lower))
      (torus (range ∘ pushedWith L H GB v c)) x y}
    (h0 : ∀ m ∈ neckMarks L H, HasClassMultiplicity SymmetricProductSpace.mk
      (range ∘ (gluedBased L H).lower) (range ∘ pushedWith L H GB v c) m φ 0)
    {u : C(closedBall (0 : ℂ) 1,
      SymmetricProductSpace (gluedBased L H).Surface (gluedBased L H).d)}
    (hu : u ∈ moduliSpace 𝓘(ℝ, Fin (gluedBased L H).d → ℂ) P
      (torus (range ∘ (gluedBased L H).lower)) (torus (range ∘ pushedWith L H GB v c)) x y φ)
    {i : Fin 2} {gL : SymmetricProductSpace (GluedSurface L H) L.genus}
    {gR : SymmetricProductSpace (GluedSurface L H) H.genus}
    (hgL : gL ∈ torus (range ∘ leftLower L H i) ∩ torus (range ∘ bandCurve GB (v, 0)))
    (hgR : gR ∈ torus (range ∘ (cappedBased L H i).lower) ∩ torus (range ∘ c))
    (hxg : x = Stab.appendTuple (gL, gR)) :
    ∃ (g'L : SymmetricProductSpace (GluedSurface L H) L.genus)
      (g'R : SymmetricProductSpace (GluedSurface L H) H.genus)
      (a : C(closedBall (0 : ℂ) 1, SymmetricProductSpace (GluedSurface L H) L.genus))
      (b : C(closedBall (0 : ℂ) 1, SymmetricProductSpace (GluedSurface L H) H.genus)),
      g'L ∈ torus (range ∘ leftLower L H i) ∩ torus (range ∘ bandCurve GB (v, 0)) ∧
      g'R ∈ torus (range ∘ (cappedBased L H i).lower) ∩ torus (range ∘ c) ∧
      y = Stab.appendTuple (g'L, g'R) ∧
      IsWhitneyDisk (torus (range ∘ leftLower L H i)) (torus (range ∘ bandCurve GB (v, 0)))
        gL g'L a ∧
      IsWhitneyDisk (torus (range ∘ (cappedBased L H i).lower)) (torus (range ∘ c)) gR g'R b ∧
      (∀ z, u z = Stab.appendTuple (a z, b z)) ∧ (∀ z, ∀ r ∈ points (a z), r ∈ leftPart L H) ∧
      ∀ z, ∀ r ∈ points (b z), r ∈ rightPart L H := by
  obtain ⟨hCU, hKW⟩ := cores_subset_parts L H
  have hupper : circleSet (pushedWith L H GB v c) ⊆ leftCore L H ∪ rightCore L H := by
    rw [circleSet_pushedWith]
    exact union_subset_union
      (iUnion_subset fun l => (range_bandCurve_subset_interior hGL hv l).trans interior_subset)
      (iUnion_subset fun j => range_subset_rightCore h j)
  have hset : (⋃ k, range ((gluedBased L H).lower k) ∪ range (pushedWith L H GB v c k)) =
      circleSet (lowerCircle L H) ∪ circleSet (pushedWith L H GB v c) := by
    rw [iUnion_union_distrib, ← circleSet_comp (lowerCircle L H) (lowerIndex L H)]
    rfl
  -- the points stay in the parts
  have hpts : ∀ z, ∀ r ∈ points (u z), r ∈ leftPart L H ∪ rightPart L H := by
    intro z r hr
    by_contra hout
    have hrV : r ∈ (leftCore L H ∪ rightCore L H)ᶜ := fun h' =>
      hout (h'.imp (fun h' => hCU h') fun h' => hKW h')
    set D' := withCircles (isDiagramFamily_lower (gluedBased L H)) hd hx
    refine notMem_points_of_standard (V := (leftCore L H ∪ rightCore L H)ᶜ) ?_ hu
      ((isCompact_cores L H).1.union (isCompact_cores L H).2).isClosed.isOpen_compl hP ?_ hrV
      (fun hyr => ?_) z hr
    · simp only [Function.comp_apply, iUnion_union_distrib, compl_union]
      exact (dense_compl_iUnion_range D'.isCurveFamily_lower).inter_of_isOpen_right
        (dense_compl_iUnion_range D'.isCurveFamily_upper)
        (isClosed_iUnion_of_finite fun k => (D'.isClosed_circles k).2).isOpen_compl
    · intro q hq hqa hqb
      have hqo : q ∈ (circleSet (lowerCircle L H) ∪ circleSet (pushedWith L H GB v c))ᶜ := fun h =>
        by
          obtain ⟨k, hk⟩ := mem_iUnion.1 (hset.ge h)
          exact hk.elim (hqa k) (hqb k)
      obtain ⟨m, hm, hmc⟩ := exists_mark_of_notMem_cores L H hupper (fun h => hq (.inl h))
        (fun h => hq (.inr h)) fun h => hqo (.inl h)
      refine CLS.hasClassMultiplicity_of_mem_connectedComponentIn
        (fun k => (D'.isClosed_circles k).1) (fun k => (D'.isClosed_circles k).2) ?_ ?_ (h0 m hm)
      · show m ∉ ⋃ k, range ((gluedBased L H).lower k) ∪ range (pushedWith L H GB v c k)
        rw [hset]
        exact connectedComponentIn_subset _ _ hmc
      · show q ∈ connectedComponentIn
          (⋃ k, range ((gluedBased L H).lower k) ∪ range (pushedWith L H GB v c k))ᶜ m
        rw [hset]
        exact connectedComponentIn_eq hmc ▸ mem_connectedComponentIn hqo
    · obtain ⟨p, -, q, -, hpq, hpC, hqK⟩ := exists_eq_appendTuple_of_mem_pushed hGL h hv hy
      exact hout ((Multiset.mem_add.1 ((Stab.points_appendTuple (p, q)).subst (motive := (r ∈ ·))
        ((congrArg points hpq).subst (motive := (r ∈ ·)) hyr))).imp
          (fun h => hCU (hpC _ h)) fun h => hKW (hqK _ h))
  -- the split
  have hdisj : Disjoint (OpenPartialHomeomorph.ofSet (leftPart L H) (isOpen_leftPart L H)).target
      (rightPart L H) := disjoint_leftPart_rightPart L H
  have hua : ∀ r ∈ points gL, r ∈ leftPart L H := fun r hr => by
    obtain ⟨p, hp, rfl⟩ := hgL.2
    obtain ⟨k, rfl⟩ := SymmetricProductSpace.mem_points_mk.1 hr
    exact hCU (interior_subset (range_bandCurve_subset_interior hGL hv k (hp k)))
  have hub : ∀ r ∈ points gR, r ∈ rightPart L H := fun r hr => by
    obtain ⟨p, hp, rfl⟩ := hgR.2
    obtain ⟨k, rfl⟩ := SymmetricProductSpace.mem_points_mk.1 hr
    exact hKW (range_subset_rightCore h k (hp k))
  have hW := hu.2.choose
  have : PreconnectedSpace (closedBall (0 : ℂ) 1) :=
    Subtype.preconnectedSpace (convex_closedBall (0 : ℂ) 1).isPreconnected
  set zb : closedBall (0 : ℂ) 1 := ⟨-Complex.I, by simp⟩
  set zt : closedBall (0 : ℂ) 1 := ⟨Complex.I, by simp⟩
  obtain ⟨a, b, hab⟩ := exists_pairSplit (isOpen_rightPart L H) hdisj u hpts (z₀ := zb)
    (q := (gL, gR)) ⟨hua, hub⟩ ((hW.1 zb rfl).trans (hxg.trans (gluePair_parts L H _).symm))
  have heq : ∀ z, u z = Stab.appendTuple (a z, b z) := fun z =>
    ((hab z).2.symm).trans (gluePair_parts L H _)
  have hinj : ∀ {z}, ∀ {p : SymmetricProductSpace (gluedBased L H).Surface L.genus}
      {q : SymmetricProductSpace (gluedBased L H).Surface H.genus},
      (∀ r ∈ points p, r ∈ leftPart L H) → (∀ r ∈ points q, r ∈ rightPart L H) →
      u z = Stab.appendTuple (p, q) → a z = p ∧ b z = q := fun {z p q} hp hq h =>
    Prod.ext_iff.1 (Stab.injOn_appendTuple (disjoint_leftPart_rightPart L H)
      (x₁ := (a z, b z)) ⟨(hab z).1.1, (hab z).1.2⟩ (x₂ := (p, q)) ⟨hp, hq⟩
      ((heq z).symm.trans h))
  obtain ⟨hab₀, hbb₀⟩ := hinj hua hub ((hW.1 zb rfl).trans hxg)
  obtain ⟨p, hp, q, hq, hpq, hpC, hqK⟩ := exists_eq_appendTuple_of_mem_pushed hGL h hv hy
  obtain ⟨hvt, hwt⟩ := hinj (fun r hr => hCU (hpC r hr)) (fun r hr => hKW (hqK r hr))
    ((hW.2.1 zt rfl).trans hpq)
  -- the boundary
  have hA := (torus_gluedBased L H i).1
  have hT : ∀ {e : Fin L.genus → Set (GluedSurface L H)} {γ : Fin H.genus → Set (GluedSurface L H)}
      {A : Fin (L.genus + H.genus) → Set (GluedSurface L H)}
      {Z : Set (SymmetricProductSpace (GluedSurface L H) H.genus)},
      IsTorusBlock (OpenPartialHomeomorph.ofSet (leftPart L H) (isOpen_leftPart L H))
        (rightPart L H) e γ A Z →
      IsClosed (torus γ) → ∀ {S : Set (closedBall (0 : ℂ) 1)}, IsPreconnected S →
      (∀ z ∈ S, u z ∈ torus A) → zb ∈ S → gR ∈ torus γ →
      ∀ z ∈ S, a z ∈ torus e ∧ b z ∈ torus γ := fun hblock hγ S hS hSA hzb hb z hz =>
    hblock.mem_of_isPreconnected hγ hS (f := a) b.continuous (fun z => (hab z).1)
      (fun z hz => (hab z).2.symm ▸ hSA z hz) hzb (hbb₀.symm ▸ hb) hz
  obtain ⟨Zl, hZl⟩ := exists_isTorusBlock_lower L H i
  obtain ⟨Zu, hZu⟩ := exists_isTorusBlock_append (isCurveFamily_append_pushed hd hx)
    (isOpen_leftPart L H) (rightPart L H)
  have hcl : ∀ {n : ℕ} {e : Fin n → Circle → GluedSurface L H}, (∀ k, Continuous (e k)) →
      IsClosed (torus (range ∘ e)) := fun he =>
    isClosed_torus_of_isCompact fun k => isCompact_range (he k)
  have hlo : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → 0 ≤ (z : ℂ).re →
      a z ∈ torus (range ∘ leftLower L H i) ∧
        b z ∈ torus (range ∘ (cappedBased L H i).lower) := fun z h₁ h₂ =>
    hT hZl (hcl fun k => (cappedBased L H i).isCurveFamily_lower.continuous k)
      (S := {z : closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1 ∧ 0 ≤ (z : ℂ).re})
      (by simpa using isPreconnected_halfCircle (σ := 1) (.inl rfl))
      (fun z hz => hA ▸ hW.2.2.1 z hz.1 hz.2)
      ⟨by simp [zb], by simp [zb]⟩ hgR.1 z ⟨h₁, h₂⟩
  have hup : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → (z : ℂ).re ≤ 0 →
      a z ∈ torus (range ∘ bandCurve GB (v, 0)) ∧ b z ∈ torus (range ∘ c) := fun z h₁ h₂ =>
    hT hZu (hcl fun k => (h.system.isSmoothEmbedding k).contMDiff.continuous)
      (S := {z : closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1 ∧ (z : ℂ).re ≤ 0})
      (by simpa using isPreconnected_halfCircle (σ := -1) (.inr rfl))
      (fun z hz => torus_pushedWith ▸ hW.2.2.2 z hz.1 hz.2)
      ⟨by simp [zb], by simp [zb]⟩ hgR.2 z ⟨h₁, h₂⟩
  have hzt : ‖((zt : closedBall (0 : ℂ) 1) : ℂ)‖ = 1 := by simp [zt]
  obtain ⟨hvl, hwl⟩ := hlo zt hzt (by simp [zt])
  refine ⟨p, q, a, b, ⟨hvt ▸ hvl, hp⟩, ⟨hwt ▸ hwl, hq⟩, hpq,
    ⟨fun z hz => ?_, fun z hz => ?_, fun z h₁ h₂ => (hlo z h₁ h₂).1,
      fun z h₁ h₂ => (hup z h₁ h₂).1⟩,
    ⟨fun z hz => ?_, fun z hz => ?_, fun z h₁ h₂ => (hlo z h₁ h₂).2,
      fun z h₁ h₂ => (hup z h₁ h₂).2⟩, heq, fun z => (hab z).1.1, fun z => (hab z).1.2⟩
  · rwa [show z = zb from Subtype.ext hz]
  · rwa [show z = zt from Subtype.ext hz]
  · rwa [show z = zb from Subtype.ext hz]
  · rwa [show z = zt from Subtype.ext hz]

end FloerTheory.BorderedUniqueness

end
