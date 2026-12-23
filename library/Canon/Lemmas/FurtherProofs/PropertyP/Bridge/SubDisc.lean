/-
Parallel surfaces in a smaller disc with holes.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.PlaneMap
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.PointLists
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.TurnedNeck

/-!
# Discs with holes in discs with holes

The product of a surface and a disc with holes contains smaller products of this kind, also with
another stable frame of the surface.  Parallel copies of the surface may be put into them.

## Main results

* `FurtherProofs.PropertyP.Place.IsPoint.change`: a surface which is a fibre of one map to the
  plane is a fibre of another one.
* `FurtherProofs.PropertyP.SurfaceNeck.number_subDisc`: surfaces in a disc with holes and in a
  smaller one have the same numbers.
-/

open scoped Manifold ContDiff Quaternion ComplexConjugate Topology
open Set Function Manifold

noncomputable section

namespace FurtherProofs.PropertyP

/-- **Another map to the plane**: near the surface it is a function of the first one, which
preserves the orientation. -/
theorem Place.IsPoint.change {G : Type} [Group G] {q : G → ℍ[ℝ]} {X : Piece G q} {p : Place X}
    {c c' : X → ℂ} {V V' : Set X} {z : ℂ} (hp : p.IsPoint c V z) {κ : ℂ → ℂ} {L : ℂ →L[ℝ] ℂ}
    (hκ : HasStrictFDerivAt κ L z) (hL : 0 < (conj (L 1) * L Complex.I).im)
    (hc : ∀ x ∈ V, c x = z → ContinuousAt c x ∧ x ∈ V' ∧ ∀ᶠ y in 𝓝 x, c' y = κ (c y))
    (hc' : ∀ x ∈ V', c' x = κ z → x ∈ V ∧ c x = z) : p.IsPoint c' V' (κ z) := by
  obtain ⟨Q, R, h0, hQ, hR, hpQ⟩ := hp.exists_eq
  rw [im_conj_apply_mul_apply] at hL hR
  let L' : ℂ ≃L[ℝ] ℂ := L.toContinuousLinearEquivOfDetNeZero hL.ne'
  have hκ' : HasStrictFDerivAt κ (L' : ℂ →L[ℝ] ℂ) z := hκ
  have hg : hκ'.localInverse κ L' _ (κ z) = z := hκ'.localInverse_apply_image
  have hz : ∀ x, x ∈ p.zeros ↔ x ∈ V ∧ c x = z := fun x => by rw [hp.zeros_eq]; rfl
  refine ⟨?_, Q ∘ hκ'.localInverse κ L' _, R.comp (L'.symm : ℂ →L[ℝ] ℂ), ?_, ?_, ?_,
    fun x hx => ?_⟩
  · ext x
    rw [hz]
    refine ⟨fun ⟨h1, h2⟩ => ?_, fun hx => hc' x hx.1 hx.2⟩
    obtain ⟨-, h3, h4⟩ := hc x h1 h2
    exact ⟨h3, h4.self_of_nhds.trans (congrArg κ h2)⟩
  · rw [Function.comp_apply, hg, h0]
  · exact HasFDerivAt.comp _ (by rwa [hg]) hκ'.to_localInverse.hasFDerivAt
  · rw [im_conj_apply_mul_apply]
    refine (pos_iff_pos_of_mul_pos ?_).2 hL
    rw [← LinearMap.det_comp]
    refine hR.trans_eq (congrArg LinearMap.det (LinearMap.ext fun v => ?_))
    exact (congrArg R (L'.symm_apply_apply v)).symm
  · obtain ⟨h1, h2⟩ := (hz x).1 hx
    obtain ⟨h3, -, h4⟩ := hc x h1 h2
    rw [ContinuousAt, h2] at h3
    filter_upwards [h4, hpQ x hx, h3 hκ'.eventually_left_inverse] with y h5 h6 h7
    rw [Function.comp_apply, h5, h7, h6]

namespace SurfaceNeck

variable {K : SurfaceNeck} {m : ℕ} {c : Fin m → ℝ}

/-- The places of the parallel copies are fibres. -/
theorem exists_isPoint_of_mem_discPlaces {X : TwistedSpace} {j : K.disc c → X.toPiece}
    (hj : Piece.IsPart j) {k : ℕ} {p : Place X.toPiece} (hp : p ∈ discPlaces hj k) :
    ∃ i, p.IsPoint (extend j (K.discPlane c) 0) (j '' univ) (-(slotTime i * Complex.I)) := by
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hp
  exact ⟨i, ((K.isPlaneMap_discPlane c).isPoint_place _).map hj⟩

/-- The parallel copies are disjoint. -/
theorem isSeparated_discPlaces {X : TwistedSpace} {j : K.disc c → X.toPiece} (hj : Piece.IsPart j)
    (k : ℕ) : IsSeparated (discPlaces hj k) := by
  refine List.pairwise_map.2 (List.nodup_range.imp fun {a b} hab => ?_)
  refine (((K.isPlaneMap_discPlane c).isPoint_place _).map hj).disjoint
    (((K.isPlaneMap_discPlane c).isPoint_place _).map hj) fun h => hab ?_
  have h1 : slotTime a = slotTime b := by simpa using h
  exact (strictMono_nat_of_lt_succ fun i => slotTime_lt i.lt_succ_self).injective h1

/-- The projection to the product with the disc with holes is onto. -/
theorem exists_discBase_eq {w : ℂ} (hw : ‖w‖ < 1) (hw' : ∀ i, w ≠ c i) (s : K) :
    ∃ x, K.discBase c x = (w, s) :=
  (IsLabelling.range_base (hA := K.isLabelling_disc c) (hE := finrank_neck)
    (he := K.isLocalFrameOn)).ge ⟨hw, hw'⟩

/-- **Parallel copies of the surface** may be put into a smaller disc with holes. -/
theorem number_subDisc {n : Counting} (hn : IsInvariant n) {X : TwistedSpace} (hX : X.IsConnected)
    {j : K.disc c → X.toPiece} (hj : Piece.IsPart j) {ν : Fin 3 → K → ℝ}
    {u : Fin 3 → (s : K) → TangentSpace (𝓡 2) s} (h : IsStableFrame (𝓡 2) ν u)
    {σ : (K.reframe h).disc c → K.disc c} (hσ : Piece.IsPart σ) {γ : ℂ → ℂ}
    (hγ : ∀ z : ℂ, ‖z‖ < 1 → 0 < z.im →
      ContDiffAt ℝ ∞ γ z ∧ 0 < (planeDeriv γ z).det ∧ 0 < (γ z).im)
    (hσb : ∀ x, K.discBase c (σ x) =
      (γ ((K.reframe h).discBase c x).1, ((K.reframe h).discBase c x).2))
    {l : List (Place X.toPiece)} (hl : IsSeparated l) (hlj : ∀ p ∈ l, Disjoint p.zeros (range j))
    (k : ℕ) : n X (discPlaces hj k ++ l) = n X (discPlaces (hj.comp hσ) k ++ l) := by
  have hc := (K.isPlaneMap_discPlane c).map hj
  let S : Set ℂ := {z | ‖z‖ < 1 ∧ z.im < 0}
  have hS0 : S = Metric.ball 0 1 ∩ {z | z.im < 0} := by
    ext z
    simp [S]
  have hS : Convex ℝ S := hS0 ▸ (convex_ball _ _).inter (convex_halfSpace_im_lt 0)
  have hslot : ∀ i, -(slotTime i * Complex.I) ∈ S := fun i =>
    ⟨(slotTime_mem_disc c i).1, by simpa using (slotTime_mem i).1⟩
  have hS' : S.Infinite := infinite_of_mem_nhds _ ((hS0 ▸ Metric.isOpen_ball.inter
    (isOpen_lt Complex.continuous_im continuous_const) : IsOpen S).mem_nhds (hslot 0))
  have hSD : S ⊆ {z | ‖z‖ < 1 ∧ ∀ i, z ≠ c i} := fun z hz => ⟨hz.1, fun i h => by
    have h1 := hz.2
    simp [h] at h1⟩
  have h1 : ∀ p ∈ discPlaces hj k, ∃ z ∈ S,
      p.IsPoint (extend j (K.discPlane c) 0) (j '' univ) z := fun p hp => by
    obtain ⟨i, hi⟩ := exists_isPoint_of_mem_discPlaces hj hp
    exact ⟨_, hslot i, hi⟩
  have h2 : ∀ p ∈ discPlaces (hj.comp hσ) k, ∃ z ∈ S,
      p.IsPoint (extend j (K.discPlane c) 0) (j '' univ) z := fun p hp => by
    obtain ⟨i, hi⟩ := exists_isPoint_of_mem_discPlaces (hj.comp hσ) hp
    have ht := slotTime_mem i
    obtain ⟨w, hw⟩ : ∃ w, w = slotTime i * Complex.I := ⟨_, rfl⟩
    have hw1 : ‖w‖ < 1 := by
      rw [hw, norm_mul, Complex.norm_I, mul_one, Complex.norm_of_nonneg ht.1.le]
      exact ht.2
    have hw0 : 0 < w.im := by simpa [hw] using ht.1
    have hwc : conj (-w) = w := by simp [hw]
    obtain ⟨a1, a2, a3⟩ := hγ w hw1 hw0
    -- the points over `w`
    have hx := exists_discBase_eq (K := K.reframe h) hw1 fun i (h5 : w = c i) => hw0.ne' (by
      rw [h5, Complex.ofReal_im])
    have a4 : ‖γ w‖ < 1 := by
      obtain ⟨s⟩ : Nonempty K := inferInstance
      obtain ⟨x, hx⟩ := hx s
      have h4 : K.discBase c (σ x) ∈ K.discRegion c := IsLabelling.base_mem _
      rw [hσb, hx] at h4
      exact h4.1
    rw [← hw] at hi
    rw [← hwc] at a1
    have a5 : ContDiffAt ℝ ∞ (fun v => conj (γ (conj v))) (-w) :=
      Complex.conjCLE.contDiff.contDiffAt.comp _ (a1.comp _ Complex.conjCLE.contDiff.contDiffAt)
    refine ⟨conj (γ (conj (-w))), by rw [hwc]; exact ⟨by rwa [Complex.norm_conj], by simpa⟩,
      hi.change (κ := fun v => conj (γ (conj v))) (a5.hasStrictFDerivAt (by simp)) ?_ ?_ ?_⟩
    · have h4 := planeDeriv_conj (γ := γ) (w := -w) (a1.differentiableAt (by simp))
      have h5 : 0 < (planeDeriv (fun v => conj (γ (conj v))) (-w)).det := by
        rw [h4, hwc, Matrix.det_fin_two_of]
        rw [Matrix.det_fin_two] at a2
        linarith
      simpa [planeDeriv, Matrix.det_fin_two_of] using h5
    · rintro _ ⟨v, -, rfl⟩ -
      have h4 := ((K.reframe h).isPlaneMap_discPlane c).map (hj.comp hσ)
      refine ⟨h4.contMDiffOn.continuousOn.continuousAt (h4.isOpen.mem_nhds ⟨v, trivial, rfl⟩),
        ⟨σ v, trivial, rfl⟩, ?_⟩
      rw [← (hj.comp hσ).isOpenEmbedding.map_nhds_eq v, Filter.eventually_map]
      refine .of_forall fun y => ?_
      rw [(hj.comp hσ).injective.extend_apply, Function.comp_apply, hj.injective.extend_apply,
        discPlane, hσb, discPlane, Complex.conj_conj]
    · rintro _ ⟨v, -, rfl⟩ hv
      rw [hj.injective.extend_apply, hwc] at hv
      obtain ⟨x, hx⟩ := hx (K.discBase c v).2
      obtain ⟨g, hg⟩ := IsLabelling.base_eq_iff.1 (show K.discBase c (σ x) = K.discBase c v by
        rw [hσb, hx]
        exact Prod.ext ((starRingEnd ℂ).injective hv).symm rfl)
      have h4 : (j ∘ σ) (g • x) = j v := congrArg j ((hσ.map_smul g x).trans hg)
      refine ⟨⟨g • x, trivial, h4⟩, ?_⟩
      rw [← h4, (hj.comp hσ).injective.extend_apply]
      have h5 : (K.reframe h).discBase c (g • x) = (K.reframe h).discBase c x :=
        IsLabelling.base_smul g x
      rw [discPlane, h5, hx]
      simp [hw]
  have h3 : ∀ q : List (Place X.toPiece), (∀ p ∈ q, ∃ z ∈ S,
      p.IsPoint (extend j (K.discPlane c) 0) (j '' univ) z) → IsSeparated q →
        IsSeparated (q ++ l) := fun q hq hq' => by
    refine List.pairwise_append.2 ⟨hq', hl, fun p hp p' hp' => ?_⟩
    obtain ⟨z, -, hz⟩ := hq p hp
    rw [hz.zeros_eq]
    exact (hlj p' hp').symm.mono_left fun x hx => image_subset_range _ _ hx.1
  exact hn.eq_of_isPoint_of_convex hX hc hS hS' hSD (by simp [discPlaces]) h1 h2
    (h3 _ h1 (isSeparated_discPlaces hj k)) (h3 _ h2 (isSeparated_discPlaces (hj.comp hσ) k))
    fun p hp x hx hxk => (disjoint_left.1 (hlj p hp) hx (image_subset_range _ _ hxk)).elim

end SurfaceNeck

end FurtherProofs.PropertyP
