/-
Cylinders over slices as parts of four-orbifolds.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.TimeSpread
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Marks

/-!
# Cylinders over orbifolds

The cylinder over a slice is a bordism.  If a four-orbifold is the cylinder over a slice, then the
bordism of the four-orbifold is the cylinder, for all times from which on its ends are given.

## Main results

* `FurtherProofs.Orbifold.SliceType.exists_isCylinder`,
  `FurtherProofs.Orbifold.FloerSlice.exists_isCylinder`
* `FurtherProofs.Orbifold.IsMark.exists_isPart`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Function

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace SliceType

variable {𝒮 : Type*} [SliceType 𝒮]

/-- The cylinder agrees with the part of itself over an open interval of times. -/
private theorem agreesAlong_time (N : 𝒮) {s : Set ℝ} (hs : IsOpen s) :
    (datum N).bundle.cylinder.AgreesAlong (datum N).bundle.cylinder.toMetricBundle
      ((OpenPartialHomeomorph.ofSet s hs).prod (.refl (datum N).Slice)) := by
  refine (MetricBundle.AgreesAlong.refl (datum N).bundle.toMetricBundle).prod contDiffOn_id
    contDiffOn_id fun t _ => ?_
  rw [show (OpenPartialHomeomorph.ofSet s hs : ℝ → ℝ) = id from rfl, deriv_id]
  exact one_pos

/-- **The cylinder** over a slice is a bordism, if the local groups are small enough. -/
theorem SliceType.exists_isCylinder (N : 𝒮) [ConnectedSpace (datum N).Slice]
    (hN : HasIndexStep (indexStep 𝒮) (𝓡 3) (datum N).Slice) :
    ∃ X : Bordism (fun _ : Unit => N) fun _ : Unit => N, X.IsCylinder := by
  let e (s : Set ℝ) (hs : IsOpen s) :
      OpenPartialHomeomorph (ℝ × (datum N).Slice) (ℝ × (datum N).Slice) :=
    (OpenPartialHomeomorph.ofSet s hs).prod (.refl (datum N).Slice)
  have he (s : Set ℝ) (hs : IsOpen s) (u : Set (ℝ × (datum N).Slice)) : e s hs '' u = u :=
    image_id u
  have h : IsFragment (N := fun _ : Unit => N) (N' := fun _ : Unit => N) (datum N).bundle.cylinder
      univ (fun _ => e (Iio 0) isOpen_Iio) fun _ => e (Ioi 0) isOpen_Ioi := {
    isOpen := isOpen_univ
    source_incoming := fun _ => by
      ext p
      exact ⟨fun h => h.1, fun h => ⟨h, mem_univ _⟩⟩
    source_outgoing := fun _ => by
      ext p
      exact ⟨fun h => h.1, fun h => ⟨h, mem_univ _⟩⟩
    target_incoming := fun _ => subset_univ _
    target_outgoing := fun _ => subset_univ _
    isClosed_incoming := fun _ => by
      rw [he]
      exact (isClosed_le continuous_fst continuous_const).preimage continuous_subtype_val
    isClosed_outgoing := fun _ => by
      rw [he]
      exact (isClosed_le continuous_const continuous_fst).preimage continuous_subtype_val
    disjoint := by
      rintro (i | i) (k | k) hik
      · exact absurd rfl hik
      · exact disjoint_left.2 fun p hp hp' => lt_asymm (show p.1 < 0 from hp.1) hp'.1
      · exact disjoint_left.2 fun p hp hp' => lt_asymm (show p.1 < 0 from hp'.1) hp.1
      · exact absurd rfl hik
    isCompact := fun r _ => by
      convert (isCompact_Icc (a := -r) (b := r)).prod
        (isCompact_univ (X := (datum N).Slice)) using 1
      ext p
      simp [he]
    exists_mem_target := fun V hV ⟨p, hp⟩ =>
      have hV : IsClopenOnStrata (𝓘(ℝ, ℝ).prod (𝓡 3)) V := fun x => hV x trivial
      ⟨(-1, p.2), (hV.mem_iff p.2 _ _).1 hp.1,
        .inl ⟨(), (neg_lt_zero.2 one_pos : (-1 : ℝ) < 0), mem_univ _⟩⟩
    agreesAlong_incoming := fun _ => agreesAlong_time N isOpen_Iio
    agreesAlong_outgoing := fun _ => agreesAlong_time N isOpen_Ioi }
  obtain ⟨X, a, hX⟩ := h.exists_isEmbedded hN.prod univ_nonempty
  have hX' (x : X.Space) : x ∈ a.source := hX.source_eq.ge trivial
  exact ⟨X, a.symm, hX.target_eq, hX.source_eq, hX.agreesAlong.symm,
    fun p hp => (a.left_inv (hX' _)).symm.trans (congrArg a.symm (hX.incoming () p hp)),
    fun p hp => (a.left_inv (hX' _)).symm.trans (congrArg a.symm (hX.outgoing () p hp))⟩

/-- **The cylinder** over a slice is a bordism. -/
theorem FloerSlice.exists_isCylinder (N : FloerSlice) :
    ∃ X : Bordism (fun _ : Unit => N) fun _ : Unit => N, X.IsCylinder :=
  have : ConnectedSpace (datum N).Slice := N.connectedSpace
  SliceType.exists_isCylinder N N.isLocallyDouble.hasIndexStep

variable {M : Type} [TopologicalSpace M] [OrbifoldSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) M]
  {T : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) M 4} {F : QuaternionBundle T} {N : 𝒮}
  {c : OpenPartialHomeomorph (ℝ × (datum N).Slice) M} {m : ℝ × (datum N).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}

/-- **Cylinders** as parts of four-orbifolds, with ends which are shifted outwards. -/
theorem IsMark.exists_isPart (h : IsMark F N c m) (hc : c.source = univ) {b : ℝ} (hb : 0 ≤ b)
    {X : Bordism (fun _ : Unit => N) fun _ : Unit => N} (hX : X.IsCylinder) :
    ∃ a S, X.IsPart F c.target (fun _ p => c (p.1 - b, p.2)) (fun _ p => c (p.1 + b, p.2))
      (fun _ p => m (p.1 - b, p.2)) (fun _ p => m (p.1 + b, p.2)) a S := by
  obtain ⟨j, hjs, hjt, hj, hin, hout⟩ := hX
  obtain ⟨τ, hτs, hτt, hτ, hτ', hτd, h1, h2⟩ := InstantonKnot.exists_timeSpread hb
  have h3 := (MetricBundle.AgreesAlong.refl (datum N).bundle.toMetricBundle).prod
    (hτ.contDiffOn (s := τ.source)) (hτ'.contDiffOn (s := τ.target)) fun t _ => hτd t
  have h4 := hj.symm.isCovered.trans (h3.isCovered.trans h.isCovered)
  set a := j.symm.trans ((τ.prod (.refl (datum N).Slice)).trans c)
  have hj' (p : ℝ × (datum N).Slice) : j.symm (j p) = p := j.left_inv (hjs.ge trivial)
  have ha (p : ℝ × (datum N).Slice) : a (j p) = c (τ p.1, p.2) :=
    congrArg (fun p : ℝ × (datum N).Slice => c (τ p.1, p.2)) (hj' p)
  have has : a.source = univ := eq_univ_of_forall fun x =>
    ⟨hjt.ge trivial, ⟨hτs.ge trivial, trivial⟩, hc.ge trivial⟩
  refine ⟨a, fun x => m (τ (j.symm x).1, (j.symm x).2), has, ?_,
    hj.symm.isPositive.trans (h3.isPositive.trans h.isPositive), fun x => h.map_mul _, h4,
    fun _ p hp => ?_, fun _ p hp => ?_, fun _ z _ hp => ?_, fun _ z _ hp => ?_⟩
  · rw [← a.image_source_eq_target, has, ← c.image_source_eq_target, hc, image_univ, image_univ]
    refine subset_antisymm (range_subset_iff.2 fun x => ⟨_, rfl⟩) (range_subset_iff.2 fun p => ?_)
    refine ⟨j (τ.symm p.1, p.2), (ha _).trans ?_⟩
    rw [τ.right_inv (hτt.ge trivial)]
  · rw [hin p (hp.trans (neg_lt_zero.2 one_pos)), ha, h1 _ hp]
  · rw [hout p (one_pos.trans hp), ha, h2 _ hp]
  · have hp : (OrbifoldSpace.proj z).1 < -1 := hp
    simp only [hin _ (hp.trans (neg_lt_zero.2 one_pos)), hj', h1 _ hp]
  · have hp : 1 < (OrbifoldSpace.proj z).1 := hp
    simp only [hout _ (one_pos.trans hp), hj', h2 _ hp]

end FurtherProofs.Orbifold
