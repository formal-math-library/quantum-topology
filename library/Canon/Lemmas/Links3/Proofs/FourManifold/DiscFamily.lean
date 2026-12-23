import Canon.Lemmas.DiscEmbedding.Good.TraceSign
import Canon.Lemmas.DiscEmbedding.Plumbing.Normal
import Canon.Lemmas.Links3.FourManifold.DiscCrossing
import Canon.Lemmas.Links3.FourManifold.GraphTube
import Canon.Published3.FourManifold.DiscFamily

/-!
# Families of thickened discs in general position

The proofs about plumbed discs thicken a family of discs over the disc of radius `2`, by fibres of
one radius, and call the family transverse when it can be plumbed.  Its double points are the
official ones.  To be transverse is to be in general position, and besides to have thickenings that
induce one orientation at each double point.  In an oriented manifold, with thickenings that
preserve the orientation, there is no difference.  For an infinite family the official version also
asks that the discs are locally finite, so there the comparison is made on the finite parts.

## Main results

* `Published3.Links.DiscFamily.coincidences_eq`: the double points agree.
* `Published3.Links.DiscFamily.isTransverseFamily_iff`: a family is transverse exactly when its
  finite parts are in general position and its thickenings induce one orientation.
* `Published3.Links.DiscFamily.isTransverseFamily_iff_of_finite`: the same for a finite family,
  which is one part.
* `Published3.Links.DiscFamily.isTransverseFamily_iff_of_preservesAt`: for thickenings that preserve
  the orientation of an oriented manifold the two conditions agree.
* `Published3.Links.DiscFamily.exists_not_isTransverseFamily`: without a condition on the
  orientations they do not.
-/

open Set Function Metric
open scoped Manifold ContDiff

namespace Published3.Links.DiscFamily

/-- **Double points.**  The double points of a family of thickened discs are those of the discs. -/
theorem coincidences_eq {ι M : Type*} (h : ι → ℂ × ℂ → M) :
    DiscEmbedding.Plumbing.coincidences h =
      FourManifold.discDoublePoints fun i x => h i (x, 0) := by
  simp only [DiscEmbedding.Plumbing.coincidences, FourManifold.discDoublePoints,
    mem_closedBall_zero_iff]

/-- No double point has two partners exactly when no point has three preimages. -/
theorem forall_snd_eq_iff {ι M : Type*} {h : ι → ℂ → M} :
    (∀ z ∈ FourManifold.discDoublePoints h, ∀ z' ∈ FourManifold.discDoublePoints h,
      z.1 = z'.1 → z.2 = z'.2) ↔
      ∀ y, {p : ι × ℂ | p.2 ∈ closedBall 0 1 ∧ h p.1 p.2 = y}.encard ≤ 2 := by
  constructor
  · intro H y
    by_contra hlt
    obtain ⟨t, ht, hcard⟩ := exists_subset_encard_eq (k := 3)
      (Order.add_one_le_of_lt (not_le.1 hlt) : (2 + 1 : ℕ∞) ≤ _)
    obtain ⟨u, v, w, huv, huw, hvw, rfl⟩ := encard_eq_three.1 hcard
    have hu := ht (mem_insert u _)
    have hv := ht (mem_insert_of_mem u (mem_insert v _))
    have hw := ht (mem_insert_of_mem u (mem_insert_of_mem v (mem_singleton w)))
    exact hvw (H (u, v) ⟨huv, hu.1, hv.1, hu.2.trans hv.2.symm⟩ (u, w)
      ⟨huw, hu.1, hw.1, hu.2.trans hw.2.symm⟩ rfl)
  · rintro H ⟨u, v⟩ hz ⟨u', w⟩ hz' (rfl : u = u')
    by_contra hvw
    have hsub : ({u, v, w} : Set (ι × ℂ)) ⊆
        {p : ι × ℂ | p.2 ∈ closedBall 0 1 ∧ h p.1 p.2 = h u.1 u.2} := by
      rintro x (rfl | rfl | rfl)
      exacts [⟨hz.2.1, rfl⟩, ⟨hz.2.2.1, hz.2.2.2.symm⟩, ⟨hz'.2.2.1, hz'.2.2.2.symm⟩]
    have h3 := (encard_le_encard hsub).trans (H _)
    rw [encard_eq_three.2 ⟨u, v, w, hz.1, hz'.1, hvw, rfl⟩] at h3
    exact absurd h3 (by decide)

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]

/-- A linear map factors through a linear isomorphism in one way only, so the factor has positive
determinant for every factorisation as soon as it has for one. -/
theorem forall_pos_det_iff {D D' : ℂ × ℂ →L[ℝ] EM} (hD : Bijective D) :
    (∀ A : ℂ × ℂ →ₗ[ℝ] ℂ × ℂ, (∀ v, D' v = D (A v)) → 0 < LinearMap.det A) ↔
      ∃ L : ℂ × ℂ →ₗ[ℝ] ℂ × ℂ, 0 < LinearMap.det L ∧ ∀ v, D' v = D (L v) := by
  let e : (ℂ × ℂ) ≃ₗ[ℝ] EM := LinearEquiv.ofBijective D.toLinearMap hD
  constructor
  · intro h
    have h0 : ∀ v, D' v = D ((e.symm.toLinearMap ∘ₗ D'.toLinearMap) v) := fun v =>
      (e.apply_symm_apply (D' v)).symm
    exact ⟨_, h _ h0, h0⟩
  · rintro ⟨L, hL, hDL⟩ A hA
    have : A = L := LinearMap.ext fun v => hD.1 ((hA v).symm.trans (hDL v))
    rwa [this]

variable {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] {ι : Type*}

variable (J) in
/-- At each double point of the discs the two thickenings induce **one orientation** of the
manifold: their differentials differ by a linear map of positive determinant. -/
def InduceOneOrientation (h : ι → ℂ × ℂ → M) : Prop :=
  ∀ z ∈ FourManifold.discDoublePoints fun i x => h i (x, 0), ∃ L : ℂ × ℂ →ₗ[ℝ] ℂ × ℂ,
    0 < LinearMap.det L ∧ ∀ v, (show EM from mfderiv 𝓘(ℝ, ℂ × ℂ) J (h z.2.1) (z.2.2, 0) v) =
      (show EM from mfderiv 𝓘(ℝ, ℂ × ℂ) J (h z.1.1) (z.1.2, 0) (L v))

/-- A family of thickened discs is transverse and locally finite exactly when it is in general
position and the thickenings induce one orientation at each double point.  The thickened discs then
lie in the interior of the manifold, since their differentials are onto. -/
theorem isTransverseFamily_and_locallyFinite_iff {h : ι → ℂ × ℂ → M} {r₀ : ℝ} :
    DiscEmbedding.Plumbing.IsTransverseFamily J h r₀ ∧
        (LocallyFinite fun i => (fun x : ℂ => h i (x, 0)) '' closedBall 0 1) ↔
      FourManifold.IsGenericDiscFamily J h (ball 0 2 ×ˢ ball 0 r₀) ∧ InduceOneOrientation J h := by
  have hmem : 0 < r₀ → ∀ x ∈ closedBall (0 : ℂ) 1,
      (x, (0 : ℂ)) ∈ ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) r₀ := fun hr x hx =>
    ⟨closedBall_subset_ball one_lt_two hx, mem_ball_self hr⟩
  constructor
  · rintro ⟨H, hfin⟩
    have hz : ∀ z ∈ FourManifold.discDoublePoints fun i x => h i (x, 0),
        z ∈ DiscEmbedding.Plumbing.coincidences h := fun z hz => by rwa [coincidences_eq]
    refine ⟨⟨isOpen_ball.prod isOpen_ball, ?_, H.contMDiffOn, H.bijective_mfderiv, hfin,
      forall_snd_eq_iff.1 fun z h1 z' h2 => H.unique z (hz z h1) z' (hz z' h2),
      fun z h1 => mem_ball_zero_iff.2 (H.norm_lt z (hz z h1)), fun z h1 => ?_⟩, fun z h1 => ?_⟩
    · rintro ⟨x, v⟩ ⟨hx, rfl : v = 0⟩
      exact hmem H.radius_pos x hx
    · exact (FourManifold.forall_exists_add_iff (EM := EM)
        (H.bijective_mfderiv _ _ (hmem H.radius_pos _ h1.2.1))).2 (H.transverse z (hz z h1))
    · exact (forall_pos_det_iff (EM := EM)
        (H.bijective_mfderiv _ _ (hmem H.radius_pos _ h1.2.1))).1 (H.oriented z (hz z h1))
  · rintro ⟨H, ho⟩
    have hr : 0 < r₀ := by
      have h0 := (H.disc_subset (mk_mem_prod (mem_closedBall_self zero_le_one) rfl)).2
      exact pos_of_mem_ball h0
    have hz : ∀ z ∈ DiscEmbedding.Plumbing.coincidences h,
        z ∈ FourManifold.discDoublePoints fun i x => h i (x, 0) := fun z hz => by
      rwa [← coincidences_eq]
    refine ⟨⟨hr, H.contMDiffOn, H.bijective_mfderiv, fun i p hp => ?_,
      fun z h1 => mem_ball_zero_iff.1 (H.mem_ball z (hz z h1)), fun z h1 => ?_, fun z h1 => ?_,
      fun z h1 z' h2 => forall_snd_eq_iff.2 H.encard_le_two z (hz z h1) z' (hz z' h2)⟩,
      H.locallyFinite⟩
    · exact (((H.contMDiffOn i).contMDiffAt (H.isOpen.mem_nhds hp)).mdifferentiableAt
        (by simp)).isInteriorPoint_of_surjective_mfderiv (H.bijective_mfderiv i p hp).2
          BoundarylessManifold.isInteriorPoint
    · exact (FourManifold.forall_exists_add_iff (EM := EM)
        (H.bijective_mfderiv _ _ (hmem hr _ (hz z h1).2.1))).1 (H.transverse z (hz z h1))
    · exact (forall_pos_det_iff (EM := EM) (H.bijective_mfderiv _ _ (hmem hr _ (hz z h1).2.1))).2
        (ho z (hz z h1))

/-- **Finite families.**  Finitely many thickened discs are transverse exactly when they are in
general position and the thickenings induce one orientation at each double point. -/
theorem isTransverseFamily_iff_of_finite [Finite ι] {h : ι → ℂ × ℂ → M} {r₀ : ℝ} :
    DiscEmbedding.Plumbing.IsTransverseFamily J h r₀ ↔
      FourManifold.IsGenericDiscFamily J h (ball 0 2 ×ˢ ball 0 r₀) ∧ InduceOneOrientation J h :=
  (and_iff_left (locallyFinite_of_finite _)).symm.trans isTransverseFamily_and_locallyFinite_iff

/-- A family of thickened discs is transverse exactly when its finite parts are. -/
theorem isTransverseFamily_iff_forall_finite {h : ι → ℂ × ℂ → M} {r₀ : ℝ} :
    DiscEmbedding.Plumbing.IsTransverseFamily J h r₀ ↔
      ∀ s : Set ι, s.Finite →
        DiscEmbedding.Plumbing.IsTransverseFamily J (fun i : s => h i) r₀ := by
  constructor
  · intro H s _
    have hz : ∀ z ∈ DiscEmbedding.Plumbing.coincidences fun i : s => h i,
        (((z.1.1 : ι), z.1.2), (z.2.1 : ι), z.2.2) ∈ DiscEmbedding.Plumbing.coincidences h :=
      fun z hz => ⟨fun h' => hz.1 (Prod.ext (Subtype.ext (congrArg Prod.fst h'))
        (congrArg (fun p : ι × ℂ => p.2) h')), hz.2⟩
    exact ⟨H.radius_pos, fun i => H.contMDiffOn i, fun i => H.bijective_mfderiv i,
      fun i => H.mem_interior i, fun z h1 => H.norm_lt _ (hz z h1),
      fun z h1 => H.transverse _ (hz z h1), fun z h1 => H.oriented _ (hz z h1),
      fun z h1 z' h2 h12 => by
        have h3 := H.unique _ (hz z h1) _ (hz z' h2) (by rw [h12])
        exact Prod.ext (Subtype.ext (congrArg Prod.fst h3)) (congrArg (fun p : ι × ℂ => p.2) h3)⟩
  · intro H
    have hmem : ∀ {s : Set ι}, ∀ z ∈ DiscEmbedding.Plumbing.coincidences h, ∀ (h1 : z.1.1 ∈ s)
        (h2 : z.2.1 ∈ s), (((⟨z.1.1, h1⟩ : s), z.1.2), (⟨z.2.1, h2⟩ : s), z.2.2) ∈
          DiscEmbedding.Plumbing.coincidences fun i : s => h i := fun z hz h1 h2 =>
      ⟨fun h' => hz.1 (Prod.ext (congrArg (fun p => (p.1 : ι)) h')
        (congrArg (fun p => p.2) h')), hz.2⟩
    have key : ∀ a b c : ι, DiscEmbedding.Plumbing.IsTransverseFamily J
        (fun i : ({a, b, c} : Set ι) => h i) r₀ := fun a b c => H _ (toFinite _)
    refine ⟨(H ∅ finite_empty).radius_pos, fun i => (key i i i).contMDiffOn ⟨i, by simp⟩,
      fun i => (key i i i).bijective_mfderiv ⟨i, by simp⟩,
      fun i => (key i i i).mem_interior ⟨i, by simp⟩,
      fun z hz => (key z.1.1 z.2.1 z.2.1).norm_lt _ (hmem z hz (by simp) (by simp)),
      fun z hz => (key z.1.1 z.2.1 z.2.1).transverse _ (hmem z hz (by simp) (by simp)),
      fun z hz => (key z.1.1 z.2.1 z.2.1).oriented _ (hmem z hz (by simp) (by simp)),
      fun z hz z' hz' h12 => ?_⟩
    have h1 := (key z.1.1 z.2.1 z'.2.1).unique _ (hmem z hz (by simp) (by simp)) _
      (hmem z' hz' (by simp [h12]) (by simp)) (by simp [h12])
    exact Prod.ext (congrArg (fun p => (p.1 : ι)) h1) (congrArg (fun p => p.2) h1)

/-- **General position.**  A family of thickened discs is transverse in the sense of the proofs
exactly when its finite parts are in general position and the thickenings induce one orientation at
each double point. -/
theorem isTransverseFamily_iff {h : ι → ℂ × ℂ → M} {r₀ : ℝ} :
    DiscEmbedding.Plumbing.IsTransverseFamily J h r₀ ↔
      (∀ s : Set ι, s.Finite →
        FourManifold.IsGenericDiscFamily J (fun i : s => h i) (ball 0 2 ×ˢ ball 0 r₀)) ∧
      InduceOneOrientation J h := by
  constructor
  · intro H
    refine ⟨fun s hs => ?_, fun z hz => ?_⟩
    · have : Finite s := hs
      exact (isTransverseFamily_iff_of_finite.1 (isTransverseFamily_iff_forall_finite.1 H s hs)).1
    · rw [← coincidences_eq] at hz
      exact (forall_pos_det_iff (EM := EM) (H.bijective_mfderiv _ _ (H.mem_domain hz.2.1))).1
        (H.oriented z hz)
  · rintro ⟨H, ho⟩
    refine isTransverseFamily_iff_forall_finite.2 fun s hs => ?_
    have : Finite s := hs
    refine isTransverseFamily_iff_of_finite.2 ⟨H s hs, fun z hz => ?_⟩
    exact ho (((z.1.1 : ι), z.1.2), (z.2.1 : ι), z.2.2) ⟨fun h' => hz.1 (Prod.ext (Subtype.ext
      (congrArg Prod.fst h')) (congrArg (fun p : ι × ℂ => p.2) h')), hz.2⟩

/-- **Oriented manifolds.**  For finitely many discs in an oriented manifold, with thickenings that
preserve the orientation along the discs, the two conditions agree. -/
theorem isTransverseFamily_iff_of_preservesAt [Finite ι] [IsManifold J 1 M]
    {o : Manifold.Orientation J M}
    {ν : _root_.Orientation ℝ (ℂ × ℂ) (Fin (Module.finrank ℝ (ℂ × ℂ)))} {h : ι → ℂ × ℂ → M} {r₀ : ℝ}
    (ho : ∀ i, ∀ x ∈ closedBall (0 : ℂ) 1,
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ × ℂ) ν).PreservesAt o (h i) (x, 0)) :
    DiscEmbedding.Plumbing.IsTransverseFamily J h r₀ ↔
      FourManifold.IsGenericDiscFamily J h (ball 0 2 ×ˢ ball 0 r₀) := by
  refine isTransverseFamily_iff_of_finite.trans (and_iff_left_of_imp fun H z hz => ?_)
  exact (forall_pos_det_iff (EM := EM) (H.bijective_mfderiv _ _
    (H.disc_subset (mk_mem_prod hz.2.1 rfl)))).1 fun A hA =>
      DiscEmbedding.det_pos_of_preservesAt (ho _ _ hz.2.1) (ho _ _ hz.2.2.1) hz.2.2.2 hA

/-- **The orientations matter.**  Two lines of `ℂ × ℂ` whose thickenings induce opposite
orientations are in general position, but they are not transverse in the sense of the proofs. -/
theorem exists_not_isTransverseFamily : ∃ h : Bool → ℂ × ℂ → ℂ × ℂ,
    FourManifold.IsGenericDiscFamily 𝓘(ℝ, ℂ × ℂ) h (ball 0 2 ×ˢ ball 0 1) ∧
      ¬ DiscEmbedding.Plumbing.IsTransverseFamily 𝓘(ℝ, ℂ × ℂ) h 1 := by
  have hz : ∀ z ∈ FourManifold.discDoublePoints fun b x => FourManifold.reversedLines b (x, 0),
      z.1.1 ≠ z.2.1 ∧ z.1.2 = 0 ∧ z.2.2 = 0 := fun z hz =>
    FourManifold.eq_zero_of_reversedLines_eq hz.1 hz.2.2.2
  refine ⟨fun b => FourManifold.reversedLines b, ⟨isOpen_ball.prod isOpen_ball, ?_,
    fun b => (FourManifold.reversedLines b).contDiff.contMDiff.contMDiffOn, fun b p _ => ?_,
    locallyFinite_of_finite _, fun y => ?_, fun z h1 => ?_,
    fun z h1 => FourManifold.exists_mfderiv_reversedLines_add (hz z h1).1 _ _⟩, fun H => ?_⟩
  · rintro ⟨x, v⟩ ⟨hx, rfl : v = 0⟩
    exact ⟨closedBall_subset_ball one_lt_two hx, mem_ball_self one_pos⟩
  · rw [FourManifold.mfderiv_reversedLines]
    exact (FourManifold.reversedLines b).bijective
  · simp only [FourManifold.reversedLines_zero]
    refine (FourManifold.encard_graphTube_le _ _ y).trans ?_
    rw [ENat.card_eq_coe_fintype_card, Fintype.card_bool]
    rfl
  · rw [(hz z h1).2.1]
    exact mem_ball_self one_pos
  · refine absurd (H.oriented ((false, 0), true, 0) ⟨by simp, by simp, by simp, by
        simp [FourManifold.reversedLines_zero, FourManifold.graphTube]⟩
      (FourManifold.reversedLines true : ℂ × ℂ →ₗ[ℝ] ℂ × ℂ) fun v => ?_)
      FourManifold.det_reversedLines_true.not_gt
    rw [FourManifold.mfderiv_reversedLines, FourManifold.mfderiv_reversedLines]
    rfl

end Published3.Links.DiscFamily
