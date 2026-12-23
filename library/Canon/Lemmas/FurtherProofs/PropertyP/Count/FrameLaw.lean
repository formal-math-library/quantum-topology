/-
The number of solutions does not depend on the metric in a compact part.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Count.BallPartition
import Canon.Lemmas.FurtherProofs.PropertyP.Count.DisjointSurfaces
import Canon.Lemmas.FurtherProofs.PropertyP.Count.Move
import Canon.Lemmas.FurtherProofs.PropertyP.Count.NearFrame
import Canon.Lemmas.FurtherProofs.PropertyP.Count.Order
import Canon.Lemmas.FurtherProofs.PropertyP.FrameChange.Steps

/-!
# The number of solutions and the metric

The metric is changed in small steps, each near one point.  Before each step the surfaces are moved
away from this point, and then the number of solutions does not change during the step.

## Main results

* `FurtherProofs.PropertyP.IsFramePath.number_reframe_eq`: one step.
* `FurtherProofs.PropertyP.exists_forall_number_reframe_eq`: the metric may be changed in a
  compact part.
-/

open scoped Manifold ContDiff Quaternion Topology
open MeasureTheory Set Manifold Filter

noncomputable section

namespace FurtherProofs.PropertyP

variable {X : TwistedSpace} {r : ℝ}

/-- The index for another frame. -/
theorem TwistedSpace.HasIndex.reframe {n : ℤ} (hX : X.HasIndex n)
    {f : Fin 4 → (x : X) → TangentSpace (𝓡 4) x}
    {hf : IsLocalFrameOn (𝓡 4) (EuclideanSpace ℝ (Fin 4)) ∞ f univ} {ht : IsTwist f pairTwist}
    {hr : 0 ≤ r} {h : ∀ x, r < X.time x → ∀ i, X.frame i x = f i x}
    (hdet : ∀ x, 0 < (frameMatrix X.isLocalFrameOn f x).det) : (X.reframe hf ht hr h).HasIndex n :=
  (isFrameDiffeo_refl f (Fin 2 → ℤˣ)).hasIndex (X := X) (Y := X.reframe hf ht hr h) hf ht
    (X.isEndSystem.isCompact_le r) (fun x hx => by
      rw [frameMatrix_eq (R := 1) _ fun i => by simp [Matrix.one_apply, h x (not_le.1 hx)]]
      exact one_mem _) hdet hX

variable {e : Fin 4 → (x : X) → TangentSpace (𝓡 4) x}
  {he : IsLocalFrameOn (𝓡 4) (EuclideanSpace ℝ (Fin 4)) ∞ e univ}
  {p : ℝ → Fin 4 → (x : X) → TangentSpace (𝓡 4) x} {K L : Set X}

/-- **The number of solutions for the frames of a path** which only changes the frame away from the
surfaces. -/
theorem IsFramePath.number_reframe_eq (hp : IsFramePath he p K) (hpt : ∀ t, IsTwist (p t) pairTwist)
    (hX : X.IsConnected) (hr : 0 ≤ r) (h : ∀ t x, r < X.time x → ∀ i, X.frame i x = p t i x)
    (hdet : ∀ t x, 0 < (frameMatrix X.isLocalFrameOn (p t) x).det) (hK : IsCompact K)
    (hKL : K ⊆ interior L) (hL : IsCompact L) (hGL : ∀ (g : Fin 2 → ℤˣ), ∀ x ∈ L, g • x ∈ L)
    (hLc : IsPreconnected Lᶜ) {l : List (Place X.toPiece)} (hl : IsSeparated l)
    (hlL : ∀ q ∈ l, Disjoint q.zeros L) (hind : X.HasIndex (2 * l.length)) (t t' : ℝ) :
    number (X.reframe (hp.isLocalFrameOn t) (hpt t) hr (h t)) (l.map Place.reframe) =
      number (X.reframe (hp.isLocalFrameOn t') (hpt t') hr (h t')) (l.map Place.reframe) := by
  refine IsLocallyConstant.apply_eq_of_isPreconnected (f := fun t =>
    number (X.reframe (hp.isLocalFrameOn t) (hpt t) hr (h t)) (l.map Place.reframe))
      ((IsLocallyConstant.iff_eventually_eq _).2 fun t₀ => ?_) isPreconnected_univ (mem_univ _)
        (mem_univ _)
  let Y := X.reframe (hp.isLocalFrameOn t₀) (hpt t₀) hr (h t₀)
  have hp' : IsFramePath (M := Y) Y.isLocalFrameOn p K := ⟨hp.isLocalFrameOn,
    fun i j => hp.contMDiff_frameMatrix t₀ i j, fun t i x hx =>
      (hp.eq_of_notMem t i hx).trans (hp.eq_of_notMem t₀ i hx).symm⟩
  have h0 : ∀ t x, 0 < Y.time x → ∀ i, Y.frame i x = p t i x := fun t x hx i => by
    have h1 : 2 < X.time x - r := lateTime_pos_iff.1 hx
    have h2 : r < X.time x := by linarith
    exact (h t₀ x h2 i).symm.trans (h t x h2 i)
  have hY : Y.HasIndex (2 * (l.map (Place.reframe (X := X) (hf := hp.isLocalFrameOn t₀)
      (ht := hpt t₀) (hr := hr) (h := h t₀))).length) := by
    rw [List.length_map]
    exact hind.reframe (hdet t₀)
  filter_upwards [hp'.eventually_number_reframe_eq (X := Y) hpt hX le_rfl h0 hK hKL hL hGL hLc
    (l := l.map Place.reframe) (List.pairwise_map.2 hl) (List.forall_mem_map.2 hlL) hY rfl]
    with t ht
  refine Eq.trans ?_ ht
  refine (isFrameDiffeo_refl (p t) (Fin 2 → ℤˣ)).number_eq
    (X := Y.reframe (hp.isLocalFrameOn t) (hpt t) le_rfl (h0 t))
    (Y := X.reframe (hp.isLocalFrameOn t) (hpt t) hr (h t)) hX hX (fun _ => rfl)
    (List.pairwise_map.2 (List.pairwise_map.2 hl)) (List.pairwise_map.2 hl) ?_ ?_
  · exact List.forall₂_map_left_iff.2 (List.forall₂_map_left_iff.2 (List.forall₂_map_right_iff.2
      (List.forall₂_same.2 fun _ _ => ⟨(image_id _).symm, fun _ _ => rfl⟩)))
  · rw [List.length_map]
    exact hY.reframe (hp.det_frameMatrix_pos t₀ t)

/-- **The number of solutions for the frames of a path** which only changes the frame on a set from
which the surfaces can be moved away. -/
theorem IsFramePath.number_reframe_eq_of_isMove (hp : IsFramePath he p K)
    (hpt : ∀ t, IsTwist (p t) pairTwist) (hX : X.IsConnected) (hr : 0 ≤ r)
    (h : ∀ t x, r < X.time x → ∀ i, X.frame i x = p t i x)
    (hdet : ∀ t x, 0 < (frameMatrix X.isLocalFrameOn (p t) x).det) (hK : IsCompact K)
    (hKL : K ⊆ interior L) (hL : IsCompact L) (hGL : ∀ (g : Fin 2 → ℤˣ), ∀ x ∈ L, g • x ∈ L)
    (hLc : IsPreconnected Lᶜ) {l : List (Place X.toPiece)} (hl : IsSeparated l)
    (hlL : (∀ q ∈ l, Disjoint q.zeros L) ∨ ∃ (q q' : Place X.toPiece) (m : List (Place X.toPiece)),
      l.Perm (q :: m) ∧ q.IsMove q' ∧ IsSeparated (q' :: m) ∧ ∀ r ∈ q' :: m, Disjoint r.zeros L)
    (hind : X.HasIndex (2 * l.length)) (t t' : ℝ) :
    number (X.reframe (hp.isLocalFrameOn t) (hpt t) hr (h t)) (l.map Place.reframe) =
      number (X.reframe (hp.isLocalFrameOn t') (hpt t') hr (h t')) (l.map Place.reframe) := by
  obtain hlL | ⟨q, q', m, h1, h2, h3, h4⟩ := hlL
  · exact hp.number_reframe_eq hpt hX hr h hdet hK hKL hL hGL hLc hl hlL hind t t'
  · have h0 : IsSeparated (q :: m) := (h1.pairwise_iff fun h => h.symm).1 hl
    have key : ∀ t, number (X.reframe (hp.isLocalFrameOn t) (hpt t) hr (h t))
        (l.map Place.reframe) = number (X.reframe (hp.isLocalFrameOn t) (hpt t) hr (h t))
          ((q' :: m).map Place.reframe) := fun t =>
      (number_perm (h1.map _)).trans (number_move
        (X := X.reframe (hp.isLocalFrameOn t) (hpt t) hr (h t)) hX
          ((List.pairwise_map (f := Place.reframe) (l := q :: m)).2 h0)
            ((List.pairwise_map (f := Place.reframe) (l := q' :: m)).2 h3) h2)
    rw [key, key]
    exact hp.number_reframe_eq hpt hX hr h hdet hK hKL hL hGL hLc h3 h4 (by
      rwa [h1.length_eq] at hind) t t'

/-- **The metric may be changed in a compact part.** -/
theorem exists_forall_number_reframe_eq (hX : X.IsConnected)
    {f : Fin 4 → (x : X) → TangentSpace (𝓡 4) x}
    (hf : IsLocalFrameOn (𝓡 4) (EuclideanSpace ℝ (Fin 4)) ∞ f univ) (ht : IsTwist f pairTwist)
    (hK : IsCompact K)
    (hO : ∀ x ∉ K, frameMatrix X.isLocalFrameOn f x ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ)
    (hdet : ∀ x, 0 < (frameMatrix X.isLocalFrameOn f x).det) :
    ∃ (e' : Fin 4 → (x : X) → TangentSpace (𝓡 4) x)
      (he' : IsLocalFrameOn (𝓡 4) (EuclideanSpace ℝ (Fin 4)) ∞ e' univ)
      (ht' : IsTwist e' pairTwist) (r : ℝ) (hr : 0 ≤ r)
      (h : ∀ x, r < X.time x → ∀ i, X.frame i x = e' i x),
      (∀ x, (frameMatrix X.isLocalFrameOn e' x).PosDef) ∧
      (∀ x, frameMatrix he' f x ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ) ∧
      ∀ {l : List (Place X.toPiece)}, IsSeparated l → X.HasIndex (2 * l.length) →
        (X.reframe he' ht' hr h).HasIndex (2 * l.length) ∧
          number (X.reframe he' ht' hr h) (l.map Place.reframe) = number X l := by
  obtain ⟨e', he', ht', hee', hpos, hrot, hsteps⟩ :=
    exists_isFramePath_of_partition X.isLocalFrameOn hf hO hdet X.isTwist ht
  have hdet' : ∀ x, 0 < (frameMatrix X.isLocalFrameOn e' x).det := fun x => (hpos x).det_pos
  have hτ : Continuous X.time := X.isEndSystem.contMDiff.continuous
  obtain ⟨r, hr⟩ := (hK.image hτ).bddAbove
  have hr0 : 0 ≤ max r 0 := le_max_right _ _
  have h0 : ∀ x, max r 0 < X.time x → ∀ i, X.frame i x = e' i x := fun x hx =>
    hee' x fun h => ((le_max_left r 0).trans_lt hx).not_ge (hr ⟨x, h, rfl⟩)
  refine ⟨e', he', ht', _, hr0, h0, hpos, hrot, fun {l} hl hind => ⟨hind.reframe hdet', ?_⟩⟩
  obtain ⟨U, hU, hUL⟩ := exists_isMove_of_isSeparated hl
  obtain ⟨n, χ, L, c, hχ, h1, hK1, hL⟩ := hX.exists_partition hK (U := U) fun x _ => hU x
  obtain ⟨g, hg0, hgn, hg⟩ :=
    hsteps (fun j => ⟨(hχ j).1, (hχ j).2.1, (hχ j).2.2.1⟩) h1 hK1
  -- a time after which the frames are the same
  obtain ⟨R, hR⟩ := ((isCompact_iUnion fun j => (hL j).1).image hτ).bddAbove
  have hR0 : 0 ≤ max R 0 := le_max_right _ _
  let Q : (Fin 4 → (x : X) → TangentSpace (𝓡 4) x) → Prop := fun f =>
    ∃ (hf : IsLocalFrameOn (𝓡 4) (EuclideanSpace ℝ (Fin 4)) ∞ f univ) (ht : IsTwist f pairTwist)
      (h : ∀ x, max R 0 < X.time x → ∀ i, X.frame i x = f i x),
      (∀ x, 0 < (frameMatrix X.isLocalFrameOn f x).det) ∧
        number (X.reframe hf ht hR0 h) (l.map Place.reframe) = number X l
  have hQ : ∀ j ≤ n, Q (g j) := fun j => by
    induction j with
    | zero =>
      refine fun _ => hg0 ▸ ⟨X.isLocalFrameOn, X.isTwist, fun _ _ _ => rfl, fun x => ?_,
        (isFrameDiffeo_refl X.frame (Fin 2 → ℤˣ)).number_eq (X := X)
          (Y := X.reframe X.isLocalFrameOn X.isTwist hR0 fun _ _ _ => rfl) hX hX (fun _ => rfl) hl
            (List.pairwise_map.2 hl) (List.forall₂_map_right_iff.2 (List.forall₂_same.2 fun _ _ =>
              ⟨(image_id _).symm, fun _ _ => rfl⟩)) hind⟩
      rw [frameMatrix_eq (R := 1) X.isLocalFrameOn fun i => by simp [Matrix.one_apply],
        Matrix.det_one]
      exact one_pos
    | succ j ih =>
      intro hj
      obtain ⟨p, hj', hp, hp0, hp1, hpt⟩ := hg ⟨j, hj⟩
      obtain ⟨h7, h8, h2, h3, h4⟩ := hp0 ▸ ih (Nat.le_of_succ_le hj)
      have h5 : ∀ t x, max R 0 < X.time x → ∀ i, X.frame i x = p t i x := fun t x hx i => by
        have h6 : x ∉ tsupport (χ ⟨j, hj⟩) := fun h6 => ((le_max_left R 0).trans_lt hx).not_ge
          (hR ⟨x, mem_iUnion.2 ⟨_, interior_subset ((hχ _).2.2.2 h6)⟩, rfl⟩)
        exact (h2 x hx i).trans ((hp.eq_of_notMem 0 i h6).trans (hp.eq_of_notMem t i h6).symm)
      have h6 : ∀ t x, 0 < (frameMatrix X.isLocalFrameOn (p t) x).det := fun t x => by
        rw [← frameMatrix_mul X.isLocalFrameOn (hp.isLocalFrameOn 0), Matrix.det_mul]
        exact mul_pos (hp.det_frameMatrix_pos 0 t x) (h3 x)
      refine hp1 ▸ ⟨hp.isLocalFrameOn 1, hpt 1, h5 1, h6 1, ?_⟩
      exact (hp.number_reframe_eq_of_isMove hpt hX hR0 h5 h6 ((hL _).1.of_isClosed_subset
        (isClosed_tsupport _) ((hχ _).2.2.2.trans interior_subset)) (hχ _).2.2.2 (hL _).1 (hL _).2.1
          (hL _).2.2.1 hl (hUL (c _) _ (hL _).1 (hL _).2.1 (hL _).2.2.2.2) hind 1 0).trans h4
  obtain ⟨h2, h3, h4, -, h5⟩ := hgn ▸ hQ n le_rfl
  refine Eq.trans ?_ h5
  refine (isFrameDiffeo_refl e' (Fin 2 → ℤˣ)).number_eq (X := X.reframe he' ht' hR0 h4)
    (Y := X.reframe he' ht' hr0 h0) (l := l.map Place.reframe) (l' := l.map Place.reframe) hX hX
      (fun _ => rfl) (List.pairwise_map.2 hl) (List.pairwise_map.2 hl) ?_ ?_
  · exact List.forall₂_map_left_iff.2 (List.forall₂_map_right_iff.2 (List.forall₂_same.2 fun _ _ =>
      ⟨(image_id _).symm, fun _ _ => rfl⟩))
  · rw [List.length_map]
    exact hind.reframe hdet'

end FurtherProofs.PropertyP
