/-
Capping a manifold bounded by a surface which is cut along smooth spheres.
-/
import Canon.Lemmas.Manifold.CapEnd
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.Manifold.Orientation.UniformSign
import Canon.Lemmas.Manifold.SphereCone
import Canon.Lemmas.Manifold.SurjectiveMFDerivOpen
import Canon.Lemmas.FurtherProofs.UniversalPairing.Reduction.BoundaryImage
import Canon.Lemmas.FurtherProofs.UniversalPairing.Reduction.Proofs.Capping

/-!
# Capping along spheres

A manifold bounded by a surface is cut along a smooth sphere with a collar, and the two ends are
completed by balls: the collar in polar coordinates is glued to two copies of space at the points
other than the origin.  The surface is not changed.  Several disjoint spheres are capped one after
the other.

## Main results

* `UniversalPairing.exists_isCapping_sphere`: one sphere.
* `UniversalPairing.exists_isCapping_spheres`: several spheres.
-/

open Set Filter Function Topology Metric BordismB KneserMilnor Module TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace UniversalPairing

/-- Three-space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The unit sphere of space. -/
private abbrev S2 := ↥(sphere (0 : E3) 1)

private instance finrank_E3 : Fact (finrank ℝ E3 = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩

/-- Polar coordinates, with the radius multiplied by a sign. -/
private def polar (v : S2) (s : ℝ) (x : E3) : S2 × ℝ := (Manifold.SphereCone.radial v x, s * ‖x‖)

private theorem isLocalDiffeomorphAt_polar (v : S2) {s : ℝ} (hs : s = 1 ∨ s = -1) {x : E3}
    (hx : x ≠ 0) : IsLocalDiffeomorphAt (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ (polar v s) x := by
  have hss : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  refine ⟨{ toFun := polar v s
            invFun := fun q => (s * q.2) • (q.1 : E3)
            source := {0}ᶜ
            target := {q | 0 < s * q.2}
            map_source' := fun y hy => ?_
            map_target' := fun q hq => ?_
            left_inv' := fun y hy => ?_
            right_inv' := fun q hq => ?_
            open_source := isOpen_compl_singleton
            open_target := isOpen_lt continuous_const (continuous_const.mul continuous_snd)
            contMDiffOn_toFun := ?_
            contMDiffOn_invFun := ?_ }, hx, fun _ _ => rfl⟩
  · show 0 < s * (s * ‖y‖)
    rw [← mul_assoc, hss, one_mul]
    exact norm_pos_iff.2 hy
  · exact smul_ne_zero (ne_of_gt hq) (ne_zero_of_mem_unit_sphere q.1)
  · show (s * (s * ‖y‖)) • (Manifold.SphereCone.radial v y : E3) = y
    rw [← mul_assoc, hss, one_mul]
    exact Manifold.SphereCone.norm_smul_radial v hy
  · refine Prod.ext (Manifold.SphereCone.radial_smul v hq q.1) ?_
    show s * ‖(s * q.2) • (q.1 : E3)‖ = q.2
    rw [norm_smul, norm_eq_of_mem_sphere q.1, mul_one, Real.norm_of_nonneg (le_of_lt hq),
      ← mul_assoc, hss, one_mul]
  · refine (Manifold.SphereCone.contMDiffOn_radial v).prodMk fun y hy => ?_
    exact (contDiffAt_const.mul (contDiffAt_norm ℝ hy)).contMDiffAt.contMDiffWithinAt
  · refine ContMDiff.contMDiffOn ?_
    exact ((contMDiff_const.mul contMDiff_snd)).smul
      ((contMDiff_coe_sphere (n := 2)).comp contMDiff_fst)

variable {S : ClosedOrientedManifold 2}

/-- A ball without boundary, over the half-space. -/
private abbrev Q3 := Manifold.OverHalfSpace 3 E3

/-- **Capping one sphere.**  A manifold bounded by a surface, cut along a smooth sphere with a
collar, is capped by two points. -/
theorem exists_isCapping_sphere (A : SigmaManifold S) {c : S2 × ℝ → A.carrier}
    (hc : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) ∞ c) (hci : Injective c) :
    ∃ (A' : SigmaManifold S) (f : A.carrier → A'.carrier),
      IsCapping ∅ id (range fun u => c (u, 0)) f := by
  classical
  obtain ⟨v⟩ : Nonempty S2 := (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
  have hcc : Continuous c := hc.contMDiff.continuous
  set K : Set A.carrier := range fun u => c (u, 0) with hKdef
  have hK : IsClosed K := (isCompact_range (hcc.comp (Continuous.prodMk_left 0))).isClosed
  have hKmem : ∀ u t, c (u, t) ∈ K ↔ t = 0 := fun u t =>
    ⟨fun ⟨w, hw⟩ => (congrArg Prod.snd (hci hw)).symm, fun h => ⟨u, by rw [h]⟩⟩
  let W : Opens A.carrier := ⟨Kᶜ, hK.isOpen_compl⟩
  let e : E3 ≃ₘ^∞⟮𝓡 3, 𝓡∂ 3⟯ Q3 := Manifold.OverHalfSpace.diffeomorph 3 E3 ∞
  -- the two caps without their centres
  let κ : Q3 ⊕ Q3 → A.carrier :=
    Sum.elim (fun x => c (polar v 1 (e.symm x))) fun x => c (polar v (-1) (e.symm x))
  let nrm : Q3 ⊕ Q3 → ℝ := Sum.elim (fun x => ‖e.symm x‖) fun x => ‖e.symm x‖
  have hnrm : Continuous nrm := (e.symm.continuous.norm).sumElim e.symm.continuous.norm
  let U₀ : Opens (Q3 ⊕ Q3) := ⟨{x | nrm x ≠ 0}, isOpen_ne_fun hnrm continuous_const⟩
  have hκ : ∀ x, ∃ u t, κ x = c (u, t) ∧ |t| = nrm x := by
    rintro (x | x)
    · exact ⟨_, _, rfl, by simp [nrm]⟩
    · exact ⟨_, _, rfl, by simp [nrm]⟩
  have hκs : ∀ u t, t ≠ 0 → ∃ x ∈ U₀, κ x = c (u, t) ∧ nrm x = |t| := by
    intro u t ht
    have hp : polar v 1 (|t| • (u : E3)) = (u, |t|) ∧ polar v (-1) (|t| • (u : E3)) = (u, -|t|) ∧
        ‖|t| • (u : E3)‖ = |t| := by
      have h1 : ‖|t| • (u : E3)‖ = |t| := by
        rw [norm_smul, norm_eq_of_mem_sphere u, mul_one, norm_abs_eq_norm, Real.norm_eq_abs]
      refine ⟨Prod.ext (Manifold.SphereCone.radial_smul v (abs_pos.2 ht) u) ?_,
        Prod.ext (Manifold.SphereCone.radial_smul v (abs_pos.2 ht) u) ?_, h1⟩
      · show 1 * ‖|t| • (u : E3)‖ = |t|
        rw [h1, one_mul]
      · show -1 * ‖|t| • (u : E3)‖ = -|t|
        rw [h1, neg_one_mul]
    have hn : ∀ x : Q3 ⊕ Q3, nrm x = |t| → x ∈ U₀ := fun x hx => by
      show nrm x ≠ 0
      rw [hx]
      exact abs_ne_zero.2 ht
    rcases lt_or_gt_of_ne ht with h | h
    · have hx : nrm (Sum.inr (e (|t| • (u : E3)))) = |t| := by
        simp only [nrm, Sum.elim_inr, e.symm_apply_apply, hp.2.2]
      refine ⟨Sum.inr (e (|t| • (u : E3))), hn _ hx, ?_, hx⟩
      show c (polar v (-1) (e.symm (e (|t| • (u : E3))))) = c (u, t)
      rw [e.symm_apply_apply, hp.2.1, abs_of_neg h, neg_neg]
    · have hx : nrm (Sum.inl (e (|t| • (u : E3)))) = |t| := by
        simp only [nrm, Sum.elim_inl, e.symm_apply_apply, hp.2.2]
      refine ⟨Sum.inl (e (|t| • (u : E3))), hn _ hx, ?_, hx⟩
      show c (polar v 1 (e.symm (e (|t| • (u : E3))))) = c (u, t)
      rw [e.symm_apply_apply, hp.1, abs_of_pos h]
  have hpi : ∀ {s : ℝ} {x y : E3}, s ≠ 0 → x ≠ 0 → y ≠ 0 → polar v s x = polar v s y → x = y := by
    intro s x y hs hx hy h
    have h1 : ‖x‖ = ‖y‖ := mul_left_cancel₀ hs (congrArg Prod.snd h)
    rw [← Manifold.SphereCone.norm_smul_radial v hx, ← Manifold.SphereCone.norm_smul_radial v hy,
      h1, show Manifold.SphereCone.radial v x = Manifold.SphereCone.radial v y from
        congrArg Prod.fst h]
  have hκi : InjOn κ U₀ := by
    have hne : ∀ {x y : E3}, x ≠ 0 → y ≠ 0 → polar v 1 x ≠ polar v (-1) y := by
      intro x y hx hy h
      have h1 : 1 * ‖x‖ = -1 * ‖y‖ := congrArg Prod.snd h
      linarith [norm_pos_iff.2 hx, norm_pos_iff.2 hy]
    rintro (x | x) hx (y | y) hy h
    · exact congrArg Sum.inl (e.symm.injective (hpi one_ne_zero (norm_ne_zero_iff.1 hx)
        (norm_ne_zero_iff.1 hy) (hci h)))
    · exact absurd (hci h) (hne (norm_ne_zero_iff.1 hx) (norm_ne_zero_iff.1 hy))
    · exact absurd (hci h).symm (hne (norm_ne_zero_iff.1 hy) (norm_ne_zero_iff.1 hx))
    · exact congrArg Sum.inr (e.symm.injective (hpi (neg_ne_zero.2 one_ne_zero)
        (norm_ne_zero_iff.1 hx) (norm_ne_zero_iff.1 hy) (hci h)))
  have hκl : ∀ s : ℝ, s = 1 ∨ s = -1 → ∀ x : Q3, ‖e.symm x‖ ≠ 0 →
      IsLocalDiffeomorphAt (𝓡∂ 3) (𝓡∂ 3) ∞ (fun x => c (polar v s (e.symm x))) x := by
    intro s hs x hx
    exact ((e.symm.isLocalDiffeomorph x).comp (K := (𝓡 2).prod 𝓘(ℝ, ℝ)) (P := S2 × ℝ)
      (isLocalDiffeomorphAt_polar v hs (norm_ne_zero_iff.1 hx))).comp (K := 𝓡∂ 3) (P := A.carrier)
        (hc _)
  have hκl' : ∀ x ∈ U₀, IsLocalDiffeomorphAt (𝓡∂ 3) (𝓡∂ 3) ∞ κ x := by
    rintro (x | x) hx
    · exact isLocalDiffeomorphAt_comp_inl_iff.1 (hκl 1 (.inl rfl) x hx)
    · exact isLocalDiffeomorphAt_comp_inr_iff.1 (hκl (-1) (.inr rfl) x hx)
  -- the caps are glued to the complement of the sphere
  have hκW : ∀ x ∈ U₀, κ x ∈ W := by
    intro x hx
    obtain ⟨u, t, h, ht⟩ := hκ x
    rw [h]
    exact fun hk => hx (by rw [← ht, (hKmem u t).1 hk, abs_zero])
  let w₀ : W := ⟨c (v, 1), fun h => one_ne_zero ((hKmem v 1).1 h)⟩
  let σ : Q3 ⊕ Q3 → W := fun x => if h : κ x ∈ W then ⟨κ x, h⟩ else w₀
  have hσ : ∀ x ∈ U₀, (σ x : A.carrier) = κ x := fun x hx => by simp [σ, hκW x hx]
  have hval := Manifold.isLocalDiffeomorph_subtype_val (I := 𝓡∂ 3) (n := (∞ : WithTop ℕ∞)) W
  have hσi : InjOn σ U₀ := fun x hx y hy h =>
    hκi hx hy ((hσ x hx).symm.trans ((congrArg Subtype.val h).trans (hσ y hy)))
  have hσl : ∀ x ∈ U₀, IsLocalDiffeomorphAt (𝓡∂ 3) (𝓡∂ 3) ∞ σ x := fun x hx =>
    Manifold.isLocalDiffeomorphAt_of_comp_left Subtype.val_injective (hval _)
      (Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq (hκl' x hx) (by
        filter_upwards [U₀.isOpen.mem_nhds hx] with z hz
        exact (hσ z hz).symm))
  have : Nonempty (Q3 ⊕ Q3) := ⟨Sum.inl (e 0)⟩
  obtain ⟨D, hU, hV, hDσ, hD⟩ := Manifold.OpenGluing.exists_of_isLocalDiffeomorphAt U₀ σ hσi hσl
  have : IsManifold (𝓡∂ 3) ∞ D.Space := Manifold.OpenGluing.isManifold hD
  have hmemU : ∀ {x}, x ∈ D.U ↔ nrm x ≠ 0 := fun {x} => by
    rw [hU]
    exact Iff.rfl
  have hmemV : ∀ (w : W) u t, (w : A.carrier) = c (u, t) → ∃ x ∈ U₀, σ x = w ∧ nrm x = |t| := by
    intro w u t h
    obtain ⟨x, hx, hxc, hxt⟩ := hκs u t fun ht => w.2 (by rw [h]; exact (hKmem u t).2 ht)
    exact ⟨x, hx, Subtype.ext ((hσ x hx).trans (hxc.trans h.symm)), hxt⟩
  have hT2 : T2Space D.Space := by
    refine D.t2Space fun x w hx hw => ?_
    have hC : IsClosed (c '' univ ×ˢ Icc (-1 : ℝ) 1) :=
      ((isCompact_univ.prod isCompact_Icc).image hcc).isClosed
    refine ⟨{x | nrm x < 1}, Subtype.val ⁻¹' (c '' univ ×ˢ Icc (-1 : ℝ) 1)ᶜ,
      isOpen_lt hnrm continuous_const, hC.isOpen_compl.preimage continuous_subtype_val, ?_, ?_, ?_⟩
    · show nrm x < 1
      rw [not_not.1 fun h => hx (hmemU.2 h)]
      exact one_pos
    · rintro ⟨⟨u, t⟩, -, h⟩
      obtain ⟨y, hy, hyw, -⟩ := hmemV w u t h.symm
      rw [← SetLike.mem_coe, hV] at hw
      exact hw ⟨y, hy, hyw⟩
    · intro y hy hyU hyC
      rw [hU] at hyU
      obtain ⟨u, t, h, ht⟩ := hκ y
      refine hyC ⟨(u, t), ⟨trivial, abs_le.1 (ht.trans_le (le_of_lt hy))⟩, ?_⟩
      rw [hDσ, hσ y hyU, h]
  have hcpt : CompactSpace D.Space := by
    have hO : IsOpen (c '' univ ×ˢ Ioo (-1 : ℝ) 1) :=
      hc.isOpenMap _ (isOpen_univ.prod isOpen_Ioo)
    have hK₂ : IsCompact (Subtype.val ⁻¹' (c '' univ ×ˢ Ioo (-1 : ℝ) 1)ᶜ : Set W) := by
      refine IsInducing.subtypeVal.isCompact_preimage' hO.isClosed_compl.isCompact fun p hp => ?_
      refine ⟨⟨p, fun ⟨u, hu⟩ => hp ⟨(u, 0), ⟨trivial, by norm_num, by norm_num⟩, hu⟩⟩, rfl⟩
    have hK₁ : IsCompact {x | nrm x ≤ 1} := by
      have h1 := (isCompact_closedBall (0 : E3) 1).image e.continuous
      have h2 := (h1.image continuous_inl).union (h1.image continuous_inr)
      refine h2.of_isClosed_subset (isClosed_le hnrm continuous_const) ?_
      rintro (x | x) hx
      · exact .inl ⟨x, ⟨e.symm x, mem_closedBall_zero_iff.2 hx, e.apply_symm_apply x⟩, rfl⟩
      · exact .inr ⟨x, ⟨e.symm x, mem_closedBall_zero_iff.2 hx, e.apply_symm_apply x⟩, rfl⟩
    refine D.compactSpace hK₁ hK₂ (fun x => ?_) fun w => ?_
    · by_cases hx : nrm x ≤ 1
      · exact .inl hx
      · have hx0 : x ∈ U₀ := fun h => hx (by rw [h]; exact zero_le_one)
        refine .inr ⟨by rw [hU]; exact hx0, ?_⟩
        rw [hDσ]
        rintro ⟨⟨u, t⟩, ⟨-, ht⟩, h⟩
        obtain ⟨u', t', h', ht'⟩ := hκ x
        rw [hσ x hx0, h'] at h
        obtain rfl : t = t' := congrArg Prod.snd (hci h)
        exact hx (ht'.symm.trans_le (abs_lt.2 ht).le)
    · by_cases hw : (w : A.carrier) ∈ c '' univ ×ˢ Ioo (-1 : ℝ) 1
      · obtain ⟨⟨u, t⟩, ⟨-, ht⟩, h⟩ := hw
        obtain ⟨x, hx, rfl, hxt⟩ := hmemV w u t h.symm
        refine .inr ⟨?_, ?_⟩
        · rw [← SetLike.mem_coe, hV]
          exact ⟨x, hx, rfl⟩
        · rw [← hDσ, D.τ_σ x (by rw [hU]; exact hx)]
          exact (hxt.trans_lt (abs_lt.2 ht)).le
      · exact .inl hw
  -- the orientations of the caps
  have hor : ∀ s : ℝ, s = 1 ∨ s = -1 → ∃ o : Manifold.Orientation (𝓡∂ 3) Q3, ∀ x : Q3,
      ‖e.symm x‖ ≠ 0 → o.PreservesAt A.orientation (fun x => c (polar v s (e.symm x))) x := by
    intro s hs
    let o : Manifold.Orientation (𝓡∂ 3) Q3 := Manifold.OverHalfSpace.orientation 3
      (Manifold.Orientation.ofModel 𝓘(ℝ, E3) (Module.finBasis ℝ E3).orientation)
    have hpre : IsPreconnected {x : Q3 | ‖e.symm x‖ ≠ 0} := by
      have h1 : IsPreconnected ({0}ᶜ : Set E3) :=
        (isPathConnected_compl_singleton_of_one_lt_rank
          (Module.one_lt_rank_of_one_lt_finrank (by simp)) 0).isConnected.isPreconnected
      have h2 := h1.image e e.continuous.continuousOn
      rwa [show e '' ({0}ᶜ : Set E3) = {x : Q3 | ‖e.symm x‖ ≠ 0} from by
        ext x
        constructor
        · rintro ⟨y, hy, rfl⟩
          show ‖e.symm (e y)‖ ≠ 0
          rw [e.symm_apply_apply]
          exact norm_ne_zero_iff.2 hy
        · exact fun hx => ⟨e.symm x, norm_ne_zero_iff.1 hx, e.apply_symm_apply x⟩] at h2
    rcases o.forall_preservesAt_or_forall_neg A.orientation (n := ∞) (by simp) hpre
      (fun x hx => hκl s hs x hx) with h | h
    · exact ⟨o, h⟩
    · refine ⟨-o, fun x hx => ?_⟩
      have := Manifold.Orientation.preservesAt_neg_neg_iff.2 (h x hx)
      rwa [Manifold.Orientation.neg_neg] at this
  obtain ⟨o₁, ho₁⟩ := hor 1 (.inl rfl)
  obtain ⟨o₂, ho₂⟩ := hor (-1) (.inr rfl)
  have hσo : ∀ x ∈ D.U, (o₁.sum o₂).PreservesAt (A.orientation.restrictOpens W) D.σ x := by
    intro x hx
    rw [hU] at hx
    rw [hDσ]
    have hκo : (o₁.sum o₂).PreservesAt A.orientation κ x := by
      rcases x with x | x
      · exact (Manifold.Orientation.preservesAt_comp_inl_iff o₁ o₂ A.orientation κ x).1 (ho₁ x hx)
      · exact (Manifold.Orientation.preservesAt_comp_inr_iff o₁ o₂ A.orientation κ x).1 (ho₂ x hx)
    refine Manifold.Orientation.PreservesAt.of_comp_left (g := Subtype.val)
      (A.orientation.restrictOpens_preserves W (σ x)) (hκo.congr_of_eventuallyEq ?_)
      ((hval _).mdifferentiableAt (by simp)) ((hσl x hx).mdifferentiableAt (by simp))
    filter_upwards [U₀.isOpen.mem_nhds hx] with z hz
    exact (hσ z hz).symm
  obtain ⟨oD, -, hoD⟩ := Manifold.OpenGluing.exists_orientation
    ⟨fun x hx => (hD.1 x hx).of_le (by simp), fun y hy => (hD.2 y hy).of_le (by simp)⟩ _ _ hσo
  -- the map to the capped manifold
  let f : A.carrier → D.Space := fun x => if h : x ∈ W then D.inr ⟨x, h⟩ else D.inl (Sum.inl (e 0))
  have hf : ∀ w : W, f w = D.inr w := fun w => by simp [f, w.2]
  have hfl : ∀ x ∉ K, IsLocalDiffeomorphAt (𝓡∂ 3) (𝓡∂ 3) ∞ f x := fun x hx =>
    Manifold.isLocalDiffeomorphAt_of_comp_right (hval ⟨x, hx⟩)
      (Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
        (Manifold.OpenGluing.isLocalDiffeomorphAt_inr hD ⟨x, hx⟩)
        (Eventually.of_forall fun w => (hf w).symm))
  have hfo : ∀ x ∉ K, A.orientation.PreservesAt oD f x := fun x hx =>
    (A.orientation.restrictOpens_preserves W ⟨x, hx⟩).of_comp_right
      ((hoD ⟨x, hx⟩).congr_of_eventuallyEq (Eventually.of_forall fun w => (hf w).symm))
      ((hfl x hx).mdifferentiableAt (by simp)) ((hval _).mdifferentiableAt (by simp))
  have hbK : ∀ p, A.boundaryMap p ∉ K := by
    rintro p ⟨u, hu⟩
    replace hu : c (u, 0) = A.boundaryMap p := hu
    have h1 : (𝓡∂ 3).IsInteriorPoint (c (u, 0)) :=
      ((hc (u, 0)).mdifferentiableAt (by simp)).isInteriorPoint_of_surjective_mfderiv
        ((hc (u, 0)).mfderivToContinuousLinearEquiv (by simp)).surjective
        BoundarylessManifold.isInteriorPoint
    rw [hu, ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint] at h1
    have h2 : A.boundaryMap p ∈ (𝓡∂ 3).boundary A.carrier :=
      A.isBoundary_boundaryMap.2.2.1 ▸ mem_range_self p
    exact h1 h2
  have hfi : InjOn f Kᶜ := fun x hx y hy h => by
    have h' := (hf ⟨x, hx⟩).symm.trans (h.trans (hf ⟨y, hy⟩))
    exact congrArg Subtype.val (D.inr_injective h')
  have hfb : ContMDiff (𝓡 2) (𝓡∂ 3) ∞ (f ∘ A.boundaryMap) := fun p =>
    (hfl _ (hbK p)).contMDiffAt.comp p (A.contMDiff_boundaryMap p)
  have hbd : range (f ∘ A.boundaryMap) = (𝓡∂ 3).boundary D.Space := by
    have h0 : (𝓡∂ 3).boundary (Q3 ⊕ Q3) = ∅ := by
      rw [ModelWithCorners.boundary_disjointUnion]
      simp [ModelWithCorners.Boundaryless.boundary_eq_empty]
    rw [Manifold.OpenGluing.boundary_eq hD (by simp), h0, image_empty, empty_union, range_comp,
      A.isBoundary_boundaryMap.2.2.1]
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨p, rfl⟩ := A.isBoundary_boundaryMap.2.2.1.superset hx
      exact ⟨⟨_, hbK p⟩, ModelWithCorners.isBoundaryPoint_iff_isBoundaryPoint_val.2 hx,
        (hf ⟨_, hbK p⟩).symm⟩
    · rintro ⟨w, hw, rfl⟩
      exact ⟨w, ModelWithCorners.isBoundaryPoint_iff_isBoundaryPoint_val.1 hw, hf w⟩
  refine ⟨{ carrier := D.Space
            orientation := oD
            boundaryMap := f ∘ A.boundaryMap
            contMDiff_boundaryMap := hfb
            isBoundary_boundaryMap := isBoundary_comp_of_isLocalDiffeomorphAt
              A.isBoundary_boundaryMap (fun p => hfl _ (hbK p)) (fun p => hfo _ (hbK p))
              (hfb.continuous.isClosedEmbedding fun p q h =>
                A.isBoundary_boundaryMap.2.1.injective (hfi (hbK p) (hbK q) h)).isEmbedding hbd },
    f, { isClosed := hK
         isPuncturing := ⟨?_, ?_⟩
         boundaryMap_mem_iff := fun p => iff_of_false (hbK p) (notMem_empty p)
         apply_boundaryMap := fun p _ => rfl
         isLocalDiffeomorphAt := hfl
         preservesAt := hfo }⟩
  · have : Kᶜ.domRestrict f = D.inr := funext hf
    rw [this]
    exact D.isOpenEmbedding_inr
  · refine (toFinite ({D.inl (Sum.inl (e 0)), D.inl (Sum.inr (e 0))} : Set D.Space)).subset ?_
    intro z hz
    obtain ⟨x | w, rfl⟩ := D.surjective_proj z
    · have hx : x ∉ U₀ := fun hx => hz ⟨σ x, (σ x).2, by
        rw [hf, ← hDσ]
        exact D.inr_σ (by rw [hU]; exact hx)⟩
      have hx0 : nrm x = 0 := not_not.1 hx
      rcases x with x | x
      · exact .inl (congrArg (D.inl ∘ Sum.inl) (by
          rw [← norm_eq_zero.1 hx0, e.apply_symm_apply]))
      · exact .inr (congrArg (D.inl ∘ Sum.inr) (by
          rw [← norm_eq_zero.1 hx0, e.apply_symm_apply]))
    · exact absurd ⟨w, w.2, hf w⟩ hz

/-- A manifold is a capping of itself, cut along nothing. -/
theorem isCapping_id (A : SigmaManifold S) : IsCapping ∅ id (∅ : Set A.carrier) id where
  isClosed := isClosed_empty
  isPuncturing := by
    rw [compl_empty]
    refine ⟨?_, by simp⟩
    exact isOpen_univ.isOpenEmbedding_subtypeVal
  boundaryMap_mem_iff _ := Iff.rfl
  apply_boundaryMap _ _ := rfl
  isLocalDiffeomorphAt x _ := (Diffeomorph.refl (𝓡∂ 3) A.carrier ∞).isLocalDiffeomorph x
  preservesAt x _ := A.orientation.preservesAt_id x

/-- **Capping several spheres.**  A manifold bounded by a surface, cut along finitely many smooth
spheres with disjoint collars, is capped by finitely many points. -/
theorem exists_isCapping_spheres : ∀ (m : ℕ) (A : SigmaManifold S) (c : Fin m → S2 × ℝ → A.carrier),
    (∀ k, IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) ∞ (c k)) → (∀ k, Injective (c k)) →
    (Pairwise fun k l => Disjoint (range (c k)) (range (c l))) →
    ∃ (A' : SigmaManifold S) (f : A.carrier → A'.carrier),
      IsCapping ∅ id (⋃ k, range fun u => c k (u, 0)) f
  | 0, A, c, _, _, _ => ⟨A, id, by
      rw [iUnion_of_empty]
      exact isCapping_id A⟩
  | m + 1, A, c, hc, hi, hd => by
    obtain ⟨A₁, f₁, h₁⟩ := exists_isCapping_sphere A (hc 0) (hi 0)
    set K := range fun u => c 0 (u, (0 : ℝ))
    have hK : ∀ (k : Fin m) q, c k.succ q ∉ K := by
      rintro k q ⟨u, hu⟩
      exact disjoint_left.1 (hd (Fin.succ_ne_zero k).symm) ⟨_, hu⟩ ⟨q, rfl⟩
    have hinj : ∀ (k l : Fin m) q q', f₁ (c k.succ q) = f₁ (c l.succ q') →
        c k.succ q = c l.succ q' := fun k l q q' h => h₁.isPuncturing.injOn (hK k q) (hK l q') h
    obtain ⟨A₂, f₂, h₂⟩ := exists_isCapping_spheres m A₁ (fun k => f₁ ∘ c k.succ)
      (fun k q => (hc k.succ q).comp (𝓡∂ 3) A₁.carrier (h₁.isLocalDiffeomorphAt _ (hK k q)))
      (fun k q q' h => hi k.succ (hinj k k q q' h)) fun k l hkl => by
        refine disjoint_left.2 ?_
        rintro _ ⟨q, rfl⟩ ⟨q', h⟩
        exact disjoint_left.1 (hd ((Fin.succ_injective m).ne hkl)) ⟨q, rfl⟩
          ⟨q', hinj l k q' q h⟩
    refine ⟨A₂, f₂ ∘ f₁, ?_⟩
    have h := h₁.comp h₂
    rw [preimage_empty, union_empty, comp_id] at h
    convert h using 1
    ext x
    rw [mem_iUnion, mem_union, mem_preimage, mem_iUnion]
    constructor
    · rintro ⟨k, u, rfl⟩
      cases k using Fin.cases with
      | zero => exact .inl ⟨u, rfl⟩
      | succ k => exact .inr ⟨k, u, rfl⟩
    · rintro (⟨u, rfl⟩ | ⟨k, u, h⟩)
      · exact ⟨0, u, rfl⟩
      · by_cases hx : x ∈ K
        · obtain ⟨u, rfl⟩ := hx
          exact ⟨0, u, rfl⟩
        · exact ⟨k.succ, u, h₁.isPuncturing.injOn (hK k _) hx h⟩

end UniversalPairing
