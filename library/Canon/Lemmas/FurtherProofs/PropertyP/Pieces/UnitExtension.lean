/-
Invariant functions with values in the unit quaternions extend over a framed four-manifold with
torus ends.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Charge.GeneralPosition
import Canon.Lemmas.FurtherProofs.PropertyP.Charge.MoveOrbits
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.EndCut

/-!
# Extending functions with values in the unit quaternions

Let `C` be a closed set in a four-manifold such that one gets to the torus ends from everywhere
outside.  A smooth function near `C` with values in the unit quaternions extends to the manifold so
that it does not depend on the time far out.

An extension with quaternionic values has finitely many zeros, if it is generic.  They are moved far
out on the ends by a diffeomorphism, and then the time is stopped before them.

## Main results

* `FurtherProofs.PropertyP.IsTorusTime.exists_unit_extension`
-/

open scoped Manifold ContDiff Topology Quaternion
open Set Module Filter Gauge.CurvatureEstimates

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SigmaCompactSpace M] {e : Fin 4 → (x : M) → TangentSpace I x} {G : Type*} [Group G] [Finite G]
  [MulAction G M] {q : G → ℍ[ℝ]}

omit [I.Boundaryless] in
/-- An invariant cut-off function. -/
theorem IsTwist.exists_cutoff (h : IsTwist e q) {K O : Set M} (hK : IsCompact K)
    (hKG : ∀ (g : G), ∀ x ∈ K, g • x ∈ K) (hO : IsOpen O) (hKO : K ⊆ O)
    (hOG : ∀ (g : G), ∀ x ∈ O, g • x ∈ O) :
    ∃ (χ : M → ℝ) (L : Set M), ContMDiff I 𝓘(ℝ) ∞ χ ∧ (∀ (g : G) x, χ (g • x) = χ x) ∧
      IsCompact L ∧ (∀ (g : G), ∀ x ∈ L, g • x ∈ L) ∧ L ⊆ O ∧ (∀ x ∉ L, χ x = 0) ∧
      ∀ᶠ x in 𝓝ˢ K, χ x = 1 := by
  have := Manifold.locallyCompact_of_finiteDimensional (M := M) I
  cases nonempty_fintype G
  obtain ⟨K', hK', hKK', hKO'⟩ := exists_compact_between hK hO hKO
  obtain ⟨ρ, hρ1, hρ0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior I (n := ⊤)
    hK.isClosed hKK'
  have hg (g : G) : Continuous fun x : M => g • x := (h.contMDiff_smul g).continuous
  refine ⟨fun x => (Fintype.card G : ℝ)⁻¹ * ∑ g : G, ρ (g • x), ⋃ g : G, (fun x => g • x) '' K',
    contMDiff_const.mul (ContMDiff.sum fun g _ => ρ.contMDiff.comp (h.contMDiff_smul g)),
    fun g x => ?_, isCompact_iUnion fun g => hK'.image (hg g), fun g x hx => ?_,
    iUnion_subset fun g => ?_, fun x hx => ?_, ?_⟩
  · simp only [← mul_smul]
    rw [Fintype.sum_equiv (Equiv.mulRight g) (fun k => ρ ((k * g) • x)) (fun k => ρ (k • x))
      fun k => rfl]
  · obtain ⟨k, y, hy, rfl⟩ := mem_iUnion.1 hx
    exact mem_iUnion.2 ⟨g * k, y, hy, mul_smul g k y⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact hOG g x (hKO' hx)
  · dsimp only
    rw [Finset.sum_eq_zero fun g _ => hρ0 _ fun h1 => hx (mem_iUnion.2 ⟨g⁻¹, _, h1,
      inv_smul_smul g x⟩), mul_zero]
  · have h1 : ∀ᶠ x in 𝓝ˢ K, ∀ g : G, ρ (g • x) = 1 := eventually_all.2 fun g =>
      eventually_nhdsSet_iff_forall.2 fun x hx => (hg g).continuousAt.eventually
        (hρ1.filter_mono (nhds_le_nhdsSet (hKG g x hx)))
    filter_upwards [h1] with x hx
    simp [hx]

/-- **Extensions with quaternionic values** and non-degenerate zeros. -/
theorem IsTwist.exists_quaternion_extension (h : IsTwist e q) (hE : finrank ℝ E = 4) {K O : Set M}
    (hK : IsCompact K) (hKG : ∀ (g : G), ∀ x ∈ K, g • x ∈ K) (hO : IsOpen O) (hKO : K ⊆ O)
    (hOG : ∀ (g : G), ∀ x ∈ O, g • x ∈ O) {u : M → ℍ[ℝ]} (hu : ContMDiffOn I 𝓘(ℝ, ℍ[ℝ]) ∞ u O)
    (hu1 : ∀ x ∈ O, ‖u x‖ = 1) (huG : ∀ (g : G), ∀ x ∈ O, u (g • x) = u x) :
    ∃ (w : M → ℍ[ℝ]) (L : Set M), ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ w ∧ (∀ (g : G) x, w (g • x) = w x) ∧
      IsCompact L ∧ (∀ x ∉ L, w x = 1) ∧ (∀ᶠ x in 𝓝ˢ K, w x = u x) ∧ {x | w x = 0}.Finite := by
  obtain ⟨χ, L, hχ, hχG, hL, -, hLO, hχ0, hχ1⟩ := h.exists_cutoff hK hKG hO hKO hOG
  let v : M → ℍ[ℝ] := fun x => 1 + χ x • (u x - 1)
  have hvL : ∀ x ∉ L, v x = 1 := fun x hx => by simp [v, hχ0 x hx]
  have hv : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ v := fun x => by
    by_cases hx : x ∈ O
    · exact contMDiffAt_const.add ((hχ x).smul ((hu.contMDiffAt (hO.mem_nhds hx)).sub
        contMDiffAt_const))
    · refine (contMDiffAt_const (c := (1 : ℍ[ℝ]))).congr_of_eventuallyEq ?_
      filter_upwards [hL.isClosed.isOpen_compl.mem_nhds fun h1 => hx (hLO h1)] using hvL
  have hvG : ∀ (g : G) x, v (g • x) = v x := fun g x => by
    by_cases hx : x ∈ O
    · simp only [v, hχG, huG g x hx]
    · have h1 : χ x = 0 := hχ0 x fun h1 => hx (hLO h1)
      simp [v, hχG, h1]
  have hvK : ∀ᶠ x in 𝓝ˢ K, v x = u x ∧ ‖v x‖ = 1 := by
    filter_upwards [hχ1, hO.mem_nhdsSet.2 hKO] with x hx hxO
    have h1 : v x = u x := by simp [v, hx]
    exact ⟨h1, h1 ▸ hu1 x hxO⟩
  have ht : IsTwist e fun _ : G => (1 : ℍ[ℝ]) := ⟨h.contMDiff_smul, h.eq_one_of_smul_eq,
    h.mfderiv_smul, fun _ => norm_one, fun _ _ => Or.inl (one_mul 1).symm⟩
  have hvL' : {x | v x = 0} ⊆ L := fun x hx => by
    by_contra h1
    exact one_ne_zero ((hvL x h1).symm.trans hx)
  obtain ⟨w, hw, hwG, hwO, hwr⟩ := ht.exists_isRegularAt hE (K := {x | v x = 0})
    (O := {x | ‖v x‖ < 1}) (hL.of_isClosed_subset (isClosed_singleton.preimage hv.continuous) hvL')
    (isOpen_lt hv.continuous.norm continuous_const) (fun x (hx : v x = 0) => by simp [hx])
    (fun g x hx => by simpa [hvG] using hx) hv (fun g x => by simp [hvG]) fun x hx h0 =>
      (hx h0).elim
  have hwL : ∀ x ∉ L, w x = 1 := fun x hx => by
    rw [hwO x (by simp [hvL x hx]), hvL x hx]
  refine ⟨w, L, hw, fun g x => by simpa using hwG g x, hL, hwL, ?_,
    finite_setOf_eq_zero hw hwr hL fun x hx => by simp [hwL x hx]⟩
  filter_upwards [hvK] with x hx
  rw [hwO x (by simp [hx.2]), hx.1]

omit [SigmaCompactSpace M] in
/-- **Finitely many orbits are moved along paths** which do not meet the compact set `K`. -/
theorem IsTwist.exists_isOrbitMotion_of_joinedIn (h : IsTwist e q) (hE : 1 < finrank ℝ E)
    {K O S : Set M} (hK : IsCompact K) (hKG : ∀ (g : G), ∀ x ∈ K, g • x ∈ K) (hO : IsOpen O)
    (hS : S.Finite) (hSG : ∀ (g : G), ∀ x ∈ S, g • x ∈ S)
    (hSK : ∀ x ∈ S, ∃ y ∈ O, JoinedIn Kᶜ x y) :
    ∃ Ψ : M ≃ₘ⟮I, I⟯ M, IsOrbitMotion G Ψ ∧ (∀ᶠ x in 𝓝ˢ K, Ψ x = x) ∧
      ∀ x ∈ S, ∃ g : G, g • Ψ x ∈ O := by
  have := Manifold.locallyCompact_of_finiteDimensional (M := M) I
  have : LocallyConnectedSpace H := I.toHomeomorph.isOpenEmbedding.locallyConnectedSpace
  have := ChartedSpace.locallyConnectedSpace H M
  have hg (g : G) : Continuous fun x : M => g • x := (h.contMDiff_smul g).continuous
  have h0 : ∀ x ∈ S, ∃ C ⊆ Kᶜ, IsCompact C ∧ IsPreconnected C ∧ x ∈ C ∧ (C ∩ O).Nonempty :=
    fun x hx => by
      obtain ⟨y, hy, γ, hγ⟩ := hSK x hx
      exact ⟨range γ, range_subset_iff.2 hγ, isCompact_range γ.continuous,
        isPreconnected_range γ.continuous, ⟨0, γ.source⟩, y, ⟨1, γ.target⟩, hy⟩
  choose! C hCK hC hCc hxC hCO using h0
  -- the translates of the paths
  let P : Set M := ⋃ x ∈ S, ⋃ g : G, (fun z => g • z) '' C x
  have hP : IsCompact P := hS.isCompact_biUnion fun x hx => isCompact_iUnion fun g =>
    (hC x hx).image (hg g)
  have hKP : K ⊆ Pᶜ := fun x hx hxP => by
    obtain ⟨s, hs, h1⟩ := mem_iUnion₂.1 hxP
    obtain ⟨g, z, hz, rfl⟩ := mem_iUnion.1 h1
    exact hCK s hs hz (by simpa using hKG g⁻¹ _ hx)
  obtain ⟨L, hL, hKL, hLP⟩ := exists_compact_between hK hP.isClosed.isOpen_compl hKP
  let W : Set M := {x | ∀ g : G, g • x ∉ L}
  have hW : IsOpen W := by
    have h1 : W = ⋂ g : G, (fun x => g • x) ⁻¹' Lᶜ := by
      ext x
      simp [W]
    rw [h1]
    exact isOpen_iInter_of_finite fun g => hL.isClosed.isOpen_compl.preimage (hg g)
  have hCW : ∀ s ∈ S, C s ⊆ W := fun s hs x hx g hg =>
    hLP hg (mem_biUnion hs (mem_iUnion.2 ⟨g, x, hx, rfl⟩))
  obtain ⟨Ψ, h1, h2, h3⟩ := h.exists_isOrbitMotion_forall_mem_of_subset hE hO (W := W)
    (fun g x hx k hk => hx (k * g⁻¹) (by rwa [mul_smul, inv_smul_smul])) hS hSG fun s hs => by
      have h1 := (hCc s hs).subset_connectedComponentIn (hxC s hs) (hCW s hs)
      obtain ⟨y, hy, hyO⟩ := hCO s hs
      exact ⟨_, connectedComponentIn_subset W s, hW.connectedComponentIn,
        isPreconnected_connectedComponentIn, h1 (hxC s hs), y, h1 hy, 1, by simpa using hyO⟩
  refine ⟨Ψ, h1, ?_, h3⟩
  filter_upwards [isOpen_interior.mem_nhdsSet.2 hKL] with x hx
  exact h2 x fun h4 => h4 1 (by simpa using interior_subset hx)

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [Finite G] in
/-- **The time stopped on the ends**: a twisted function which is smooth before the time `c + 2` is
changed so that it does not depend on the time behind. -/
theorem IsTorusTime.exists_isTwisted_stopped {κ : Type*} [Finite κ] {τ : M → ℝ}
    {Φ : κ → TorusEnd e G} (h : IsTorusTime τ Φ) (he : IsLocalFrameOn I E ∞ e univ) {c : ℝ}
    (hc : 1 ≤ c) {v : M → ℍ[ℝ]} (hv : ∀ x, τ x < c + 2 → ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ v x)
    (hvG : IsTwisted q v) :
    ∃ w : M → ℍ[ℝ], ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ w ∧ IsTwisted q w ∧
      (∀ x, τ x < c + 1 → w x = v x) ∧
      (∀ x, ∃ y, τ y < c + 2 ∧ (τ y ≤ c - 1 → y = x) ∧ w x = v y) ∧
      ∀ k t t' y, c + 2 < t → c + 2 < t' → w ((Φ k).toFun (t, y)) = w ((Φ k).toFun (t', y)) := by
  let s : Space 4 → Space 4 := fun y => y + (stopTime c (y 0) - y 0) • basisVec 0
  have hs : ContDiff ℝ ∞ s := by
    have h0 : ContDiff ℝ ∞ fun y : Space 4 => y 0 :=
      (EuclideanSpace.proj 0 : Space 4 →L[ℝ] ℝ).contDiff
    exact contDiff_id.add ((((contDiff_stopTime c).comp h0).sub h0).smul contDiff_const)
  have hs0 : ∀ y, s y 0 = stopTime c (y 0) := fun y => by simp [s]
  have hadd : ∀ ℓ y z, s (y + torusPoint ℓ (0, z)) = s y + torusPoint ℓ (0, z) := fun ℓ y z => by
    simp only [s, PiLp.add_apply, torusPoint_apply_zero, add_zero, add_right_comm]
  have hJ : IsOpen (Ioi (c - 1)) ∧ Ioi (c - 1) ⊆ Ioi (0 : ℝ) :=
    ⟨isOpen_Ioi, Ioi_subset_Ioi (by linarith)⟩
  have hmem : ∀ y ∈ slab (Ioi (c - 1)), s y 0 ∈ Ioo (c - 1) (c + 2) := fun y hy => by
    rw [hs0]
    exact mapsTo_stopTime c hy
  have hpos : ∀ y ∈ slab (Ioi (c - 1)), 0 < s y 0 := fun y hy => hJ.2 (hmem y hy).1
  have hlt : ∀ k, ∀ y ∈ slab (Ioi (c - 1)), τ ((Φ k).coord (s y)) ∈ Ioo (c - 1) (c + 2) :=
    fun k y hy => by
      rw [h.apply_coord k (hpos y hy)]
      exact hmem y hy
  obtain ⟨w, hwG, hwc, hw0⟩ := h.exists_function he (J := fun _ => Ioi (c - 1))
    (fun _ => hJ) (f := fun k y => v ((Φ k).coord (s y))) (fun k y hy =>
      ((hv _ (hlt k y hy).2).comp y (((Φ k).contMDiffOn_coord.contMDiffAt
        ((isOpen_slab isOpen_Ioi).mem_nhds (hpos y hy))).comp y
          hs.contMDiff.contMDiffAt)).contMDiffWithinAt.contDiffWithinAt)
    (fun k => ⟨fun y hy n => by
      simp only [hadd, (Φ k).coord_add_int (hpos y hy)],
      fun g y hy => by
        simp only [TorusEnd.step, hadd, (Φ k).coord_add g (hpos y hy), hvG g]⟩) hvG
  have hcase : ∀ x, c - 1 < τ x → ∃ k, ∃ y ∈ slab (Ioi (c - 1)), y 0 = τ x ∧ (Φ k).coord y = x :=
    fun x hx => by
      obtain ⟨k, y, hy, hyx⟩ := h.exists_coord_eq (x := x) (by linarith)
      exact ⟨k, y, by show c - 1 < y 0; rwa [hy], hy, hyx⟩
  have hnot : ∀ x, τ x ≤ c - 1 → w x = v x := fun x hx => hw0 x fun k ⟨y, hy, hyx⟩ => by
    rw [← hyx, h.apply_coord k (hJ.2 hy)] at hx
    exact not_lt.2 hx hy
  have hbefore : ∀ x, τ x < c + 1 → w x = v x := fun x hx => by
    rcases le_or_gt (τ x) (c - 1) with h1 | h1
    · exact hnot x h1
    obtain ⟨k, y, hy, hyx, rfl⟩ := hcase x h1
    have h2 : s y = y := by simp [s, stopTime_of_le (hyx.trans_lt hx).le]
    rw [(hwc k y hy).1, h2]
  refine ⟨w, fun x => ?_, hwG, hbefore, fun x => ?_,
    fun k t t' y ht ht' => ?_⟩
  · rcases le_or_gt (τ x) (c - 1) with h1 | h1
    · refine (hv x (by linarith)).congr_of_eventuallyEq ?_
      filter_upwards [h.contMDiff.continuous.continuousAt.eventually_lt_const
        (show τ x < c + 1 by linarith)] using hbefore
    · obtain ⟨k, y, hy, -, rfl⟩ := hcase x h1
      exact (hwc k y hy).2
  · rcases le_or_gt (τ x) (c - 1) with h1 | h1
    · exact ⟨x, by linarith, fun _ => rfl, hnot x h1⟩
    · obtain ⟨k, y, hy, -, rfl⟩ := hcase x h1
      exact ⟨_, (hlt k y hy).2, fun h1 => (h1.not_gt (hlt k y hy).1).elim, (hwc k y hy).1⟩
  · have h1 : ∀ t, c + 2 < t → w ((Φ k).toFun (t, y)) =
        v ((Φ k).coord (torusPoint (Φ k).length (c + 1, y))) := fun t ht => by
      have h2 : torusPoint (Φ k).length (t, y) ∈ slab (Ioi (c - 1)) :=
        torusPoint_mem_slab.2 (by show c - 1 < t; linarith)
      have h3 := (hwc k _ h2).1
      rw [TorusEnd.coord, torusCoord_torusPoint (Φ k).length_pos] at h3
      rw [h3]
      have h4 : stopTime c t = c + 1 := by
        rw [stopTime, Real.smoothTransition.one_of_one_le (by linarith)]
        ring
      have h5 : ∀ r : ℝ, torusPoint (Φ k).length (r, 0) = r • basisVec 0 := fun r => by
        simp [torusPoint]
      simp only [s, torusPoint_apply_zero, h4]
      rw [← h5, ← map_add, Prod.mk_add_mk, add_sub_cancel, add_zero]
    rw [h1 t ht, h1 t' ht']

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [Finite G] in
/-- An invariant function which is smooth before the time `c + 2` is changed so that it does not
depend on the time behind. -/
theorem IsTorusTime.exists_stopped {κ : Type*} [Finite κ] {τ : M → ℝ} {Φ : κ → TorusEnd e G}
    (h : IsTorusTime τ Φ) (he : IsLocalFrameOn I E ∞ e univ) {c : ℝ} (hc : 1 ≤ c) {v : M → ℍ[ℝ]}
    (hv : ∀ x, τ x < c + 2 → ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ v x)
    (hvG : ∀ (g : G) x, v (g • x) = v x) :
    ∃ w : M → ℍ[ℝ], ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ w ∧ (∀ (g : G) x, w (g • x) = w x) ∧
      (∀ x, τ x < c + 1 → w x = v x) ∧ (∀ x, ∃ y, τ y < c + 2 ∧ w x = v y) ∧
      ∀ k t t' y, c + 2 < t → c + 2 < t' → w ((Φ k).toFun (t, y)) = w ((Φ k).toFun (t', y)) := by
  obtain ⟨w, hw, hwG, hwb, hwv, hwt⟩ :=
    h.exists_isTwisted_stopped (q := fun _ => 1) he hc hv fun g x => by simp [hvG]
  exact ⟨w, hw, fun g x => by simpa using hwG g x, hwb,
    fun x => (hwv x).imp fun y hy => ⟨hy.1, hy.2.2⟩, hwt⟩

/-- **Unit functions extend** from a closed set `C` over a four-manifold with torus ends so that
they do not depend on the time far out.  All of `C` but a compact part `K` is open, and outside one
gets to the torus ends. -/
theorem IsTorusTime.exists_unit_extension {κ : Type*} [Finite κ] {τ : M → ℝ} {Φ : κ → TorusEnd e G}
    (h : IsTorusTime τ Φ) (he : IsLocalFrameOn I E ∞ e univ) (ht : IsTwist e q)
    (hE : finrank ℝ E = 4) {K C O : Set M} (hK : IsCompact K) (hKG : ∀ (g : G), ∀ x ∈ K, g • x ∈ K)
    (hC : IsClosed C) (hKC : K ⊆ C) (hCK : IsOpen (C \ K)) (hCG : ∀ (g : G), ∀ x ∈ C, g • x ∈ C)
    (hCτ : BddAbove (τ '' C)) (hCj : ∀ x ∉ C, ∀ t, ∃ y, t < τ y ∧ JoinedIn Kᶜ x y) (hO : IsOpen O)
    (hCO : C ⊆ O) (hOG : ∀ (g : G), ∀ x ∈ O, g • x ∈ O) {u : M → ℍ[ℝ]}
    (hu : ContMDiffOn I 𝓘(ℝ, ℍ[ℝ]) ∞ u O) (hu1 : ∀ x ∈ O, ‖u x‖ = 1)
    (huG : ∀ (g : G), ∀ x ∈ O, u (g • x) = u x) :
    ∃ (w : M → ℍ[ℝ]) (r : ℝ), ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ w ∧ (∀ x, ‖w x‖ = 1) ∧
      (∀ (g : G) x, w (g • x) = w x) ∧ (∀ᶠ x in 𝓝ˢ C, w x = u x) ∧ ∀ k t t' y, r < t → r < t' →
        w ((Φ k).toFun (t, y)) = w ((Φ k).toFun (t', y)) := by
  classical
  have hτc : Continuous τ := h.contMDiff.continuous
  obtain ⟨v, -, hv, hvG, -, -, hvK, hv0⟩ := ht.exists_quaternion_extension hE hK hKG hO
    (hKC.trans hCO) hOG hu hu1 huG
  obtain ⟨c, hc⟩ := hCτ
  set b : ℝ := max c 1
  have hb : 1 ≤ b := le_max_right _ _
  have hCb : ∀ x ∈ C, τ x < b + 1 := fun x hx => by
    linarith [le_max_left c 1, show τ x ≤ c from hc (mem_image_of_mem _ hx)]
  have hCG' : ∀ (g : G) x, g • x ∈ C ↔ x ∈ C := fun g x =>
    ⟨fun hx => by simpa using hCG g⁻¹ _ hx, hCG g x⟩
  -- on `C` nothing is changed
  have key : ∀ {f : M → ℍ[ℝ]} {x : M}, (∀ᶠ x in 𝓝ˢ K, f x = u x) →
      (x ∉ C → ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ f x) →
      ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ (fun x => if x ∈ C then u x else f x) x := fun {f x} hf hfx => by
    by_cases hx : x ∈ C
    · refine (hu.contMDiffAt (hO.mem_nhds (hCO hx))).congr_of_eventuallyEq ?_
      by_cases hxK : x ∈ K
      · filter_upwards [hf.filter_mono (nhds_le_nhdsSet hxK)] with y hy
        split_ifs
        exacts [rfl, hy]
      · filter_upwards [hCK.mem_nhds ⟨hx, hxK⟩] with y hy using if_pos hy.1
    · refine (hfx hx).congr_of_eventuallyEq ?_
      filter_upwards [hC.isOpen_compl.mem_nhds hx] with y hy using if_neg hy
  -- the zeros are moved far out on the ends
  obtain ⟨Ψ, hΨ, hΨK, hΨ0⟩ := ht.exists_isOrbitMotion_of_joinedIn (by omega) hK hKG
    (O := {x | b + 2 < τ x}) (isOpen_lt continuous_const hτc) (S := {x | v x = 0} \ C)
    (hv0.subset sdiff_subset) (fun g x hx => ⟨(hvG g x).trans hx.1, (hCG' g x).not.2 hx.2⟩)
    fun x hx => hCj x hx.2 _
  let v' : M → ℍ[ℝ] := fun x => if x ∈ C then u x else v x
  have hv' : ∀ x, ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ v' x := fun x => key hvK fun _ => hv x
  have hne : ∀ x, τ x < b + 2 → v' (Ψ.symm x) ≠ 0 := fun x hx h0 => by
    by_cases h1 : Ψ.symm x ∈ C
    · have h2 := hu1 _ (hCO h1)
      rw [← show v' (Ψ.symm x) = u (Ψ.symm x) from if_pos h1, h0, norm_zero] at h2
      exact zero_ne_one h2
    · obtain ⟨g, hg⟩ := hΨ0 _ ⟨(if_neg h1).symm.trans h0, h1⟩
      have hg : b + 2 < τ (g • Ψ (Ψ.symm x)) := hg
      rw [h.smul, Ψ.apply_symm_apply] at hg
      exact lt_asymm hx hg
  let f : M → ℍ[ℝ] := fun x => ‖v' (Ψ.symm x)‖⁻¹ • v' (Ψ.symm x)
  have hfK : ∀ᶠ x in 𝓝ˢ K, f x = u x := by
    filter_upwards [hΨK, hvK, hO.mem_nhdsSet.2 (hKC.trans hCO)] with x h2 h3 h4
    have h5 : Ψ.symm x = x := by
      conv_lhs => rw [← h2]
      exact Ψ.symm_apply_apply x
    have h6 : v' x = u x := by
      simp only [v', h3, ite_self]
    simp only [f, h5, h6, hu1 x h4, inv_one, one_smul]
  -- the time is stopped before them
  obtain ⟨w, hw, hwG, hwb, hwv, hwt⟩ := h.exists_stopped he hb
    (v := fun x => if x ∈ C then u x else f x) (fun x hx => key hfK fun _ => by
      have h1 : ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ (fun x => v' (Ψ.symm x)) x :=
        (hv' _).comp x (Ψ.symm.contMDiff x)
      exact ContMDiffAt.smul (((contDiffAt_norm ℝ (hne x hx)).contMDiffAt.comp x h1).inv₀
        (norm_ne_zero_iff.2 (hne x hx))) h1) fun g x => by
    by_cases hx : x ∈ C
    · rw [if_pos hx, if_pos (hCG g x hx), huG g x (hCO hx)]
    · have h1 : ∀ y, v' (g • y) = v' y := fun y => by
        by_cases hy : y ∈ C
        · simp only [v', if_pos hy, if_pos (hCG g y hy), huG g y (hCO hy)]
        · simp only [v', if_neg hy, if_neg ((hCG' g y).not.2 hy), hvG]
      rw [if_neg hx, if_neg ((hCG' g x).not.2 hx)]
      simp only [f, hΨ.symm.apply_smul, h1]
  refine ⟨w, b + 2, hw, fun x => ?_, hwG, ?_, hwt⟩
  · obtain ⟨y, hy, hxy⟩ := hwv x
    rw [hxy]
    split_ifs with h1
    · exact hu1 y (hCO h1)
    · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 (hne y hy))]
  · have h1 : ∀ᶠ x in 𝓝ˢ C, τ x < b + 1 := (isOpen_lt hτc continuous_const).mem_nhdsSet.2 hCb
    have h2 : ∀ᶠ x in 𝓝ˢ C, x ∈ C ∨ f x = u x := eventually_nhdsSet_iff_forall.2 fun x hx => by
      by_cases hxK : x ∈ K
      · exact (hfK.filter_mono (nhds_le_nhdsSet hxK)).mono fun y hy => Or.inr hy
      · exact eventually_of_mem (hCK.mem_nhds ⟨hx, hxK⟩) fun y hy => Or.inl hy.1
    filter_upwards [h1, h2] with x h1 h2
    rw [hwb x h1]
    split_ifs with h3
    exacts [rfl, h2.resolve_left h3]

end FurtherProofs.PropertyP
