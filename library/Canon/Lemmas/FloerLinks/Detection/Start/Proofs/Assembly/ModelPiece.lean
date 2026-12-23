/-
Lemmas only: the piece carried to the outside of a signed interface is modelled in its region.
-/
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.CarriedSheet
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.RoundedSide
import Canon.Lemmas.FloerLinks.Detection.Start.Proofs.Coarse.SideSlope
import Canon.Lemmas.FloerLinks.Detection.Start.Proofs.Families.Carry
import Canon.Other.Proofs.Lemmas.Knot.SphereChart
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Pullback.Transverse

/-!
# The model of the start

A piece carried to the part of the sphere outside a rounded two-sided set of cubes, with the signs
of a function that is negative next to negative faces only, positive next to positive ones only and
grows along the edge elsewhere, has a twin with this function as sign, scaled so that its band is
transversal.  The twin is modelled in the region of the outside.

## Main results

* `FloerLinks.Lattice.IsTwoSided.exists_model_piece`
-/

noncomputable section

open Set Function Filter Topology Canon.Sutured Grid.Cubical
open Canon (SphereThree toSphereThree ofSphereThree)
open FloerLinks.Detection (outerFaces IsCarried)
open scoped Manifold ContDiff

namespace FloerLinks.Lattice

variable {N : ℕ} {κ : ℝ} {Q : Finset Vertex} {σ : Square → Bool} {c₀ : Vertex}
  {P : Piece SphereThree} {e : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree} {T : Space → ℝ} {y : Space}

/-- The composite of the inverse chart and a diffeomorphism of the sphere has onto differential. -/
theorem surjective_mfderiv_diffeomorph_toSphereThree
    (e : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree) (y : Space) :
    Surjective (mfderiv (𝓡 3) (𝓡 3) (e ∘ toSphereThree) y) := by
  rw [mfderiv_comp y (e.contMDiff.mdifferentiableAt (by simp))
    (Canon.contMDiff_toSphereThree.mdifferentiableAt (by simp))]
  let D : Space →L[ℝ] Space := mfderiv (𝓡 3) (𝓡 3) toSphereThree y
  exact (e.mfderivToContinuousLinearEquiv (by simp) _).surjective.comp
    ((LinearMap.injective_iff_surjective (f := D.toLinearMap)).1
      (Canon.mfderiv_toSphereThree_injective y))

/-- A smooth function on the sphere that is the given one near each point of a bounded set. -/
theorem exists_extend_of_bounded (hT : ContDiff ℝ ∞ T) (r : ℝ) :
    ∃ g : SphereThree → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g ∧
      ∀ y : Space, ‖y‖ ≤ r → (fun z => g (toSphereThree z)) =ᶠ[𝓝 y] T := by
  set b : ContDiffBump (0 : Space) := ⟨|r| + 1, |r| + 2, by positivity, by linarith⟩
  set F : ℝ → Space → ℝ := fun _ z => b z * (T z - 1) + 1
  have hs := Detection.contMDiff_extend_toSphereThree (F := F)
    (((b.contDiff.comp contDiff_snd).mul ((hT.comp contDiff_snd).sub contDiff_const)).add
      contDiff_const)
    b.hasCompactSupport.isCompact fun t z hz => by
      simp [F, image_eq_zero_of_notMem_tsupport hz]
  refine ⟨fun z => extend toSphereThree (F 0) 1 z, hs.comp
    ((contMDiff_const (c := (0 : ℝ))).prodMk contMDiff_id),
    fun y hy => ?_⟩
  filter_upwards [b.eventuallyEq_one_of_mem_ball (Metric.mem_ball.2 (by
    rw [dist_zero_right]
    exact hy.trans_lt ((le_abs_self r).trans_lt (lt_add_one _))))] with z hz
  simp [Canon.toSphereThree_injective.extend_apply, F, show b z = 1 from hz]

/-- A function with the sutures transversal has a multiple whose band on the edge is. -/
theorem exists_band_scale (P : Piece SphereThree) {s : SphereThree → ℝ}
    (hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ s)
    (hz : ∀ x ∈ P.edge, s x = 0 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun z => (P.height z, s z)) x)) :
    ∃ C > (0 : ℝ), ∀ x ∈ P.edge, |C * s x| ≤ 1 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun z => (P.height z, C * s z)) x) := by
  have hG := P.isCompactSide.contMDiff.prodMk_space hs
  set W := interior {x | Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun z => (P.height z, s z)) x)}
  have hzW : ∀ x ∈ P.edge, s x = 0 → x ∈ W := fun x hx h0 => mem_interior_iff_mem_nhds.2 <| by
    have hlim : Tendsto (fun z : SphereThree => ((0 : ℝ), z)) (𝓝 x) (𝓝 (0, x)) :=
      (continuous_const.prodMk continuous_id).tendsto x
    filter_upwards [hlim.eventually
      (eventually_surjective_mfderiv_sub_smul hG hG (hz x hx h0))] with z hz'
    have e₀ : (fun y => (P.height y, s y) - ((0 : ℝ), z).1 • (P.height y, s y)) =
        fun y => (P.height y, s y) := funext fun y => by simp
    rw [e₀] at hz'
    exact hz'
  obtain ⟨C, hC, hCW⟩ : ∃ C > (0 : ℝ), ∀ x ∈ P.edge, |C * s x| ≤ 1 → x ∈ W := by
    rcases (P.edge \ W).eq_empty_or_nonempty with h0 | hne
    · exact ⟨1, one_pos, fun x hx _ => by_contra fun hW => (h0.le ⟨hx, hW⟩).elim⟩
    · obtain ⟨p, hp, hmin⟩ := (P.isCompact_edge.diff isOpen_interior).exists_isMinOn hne
        hs.continuous.abs.continuousOn
      have hm : 0 < |s p| := abs_pos.2 fun h => hp.2 (hzW p hp.1 h)
      refine ⟨2 / |s p|, div_pos two_pos hm, fun x hx hle => by_contra fun hW => ?_⟩
      have h1 : |s p| ≤ |s x| := hmin ⟨hx, hW⟩
      rw [abs_mul, abs_of_pos (div_pos two_pos hm), div_mul_eq_mul_div, div_le_one hm] at hle
      linarith
  refine ⟨C, hC, fun x hx hle => ?_⟩
  set L : ℝ × ℝ →L[ℝ] ℝ × ℝ := (ContinuousLinearMap.fst ℝ ℝ ℝ).prod
    (C • ContinuousLinearMap.snd ℝ ℝ ℝ)
  rw [show (fun z => (P.height z, C * s z)) = L ∘ fun z => (P.height z, s z) from
      funext fun z => by simp [L],
    mfderiv_comp x L.differentiableAt.mdifferentiableAt ((hG x).mdifferentiableAt (by simp)),
    ContinuousLinearMap.mfderiv_eq]
  exact (show Surjective L from fun p => ⟨(p.1, p.2 / C), by
    simp [L, mul_div_cancel₀ _ hC.ne']⟩).comp (interior_subset (hCW x hx hle) :)

/-- The points of the edge come from the level one sixteenth. -/
theorem exists_sideValue_eq_of_mem_edge
    (hc : IsCarried P e (fun y => 1 / 16 - sideValue N κ Q y) T) {x : SphereThree}
    (hx : x ∈ P.edge) : ∃ y, e (toSphereThree y) = x ∧ sideValue N κ Q y = 1 / 16 := by
  have hn : e.symm x ≠ SphereThree.northPole := fun h => hc.pole.ne' (by
    rw [← h, e.apply_symm_apply]
    exact hx)
  refine ⟨ofSphereThree (e.symm x), by rw [Canon.toSphereThree_ofSphereThree hn,
    e.apply_symm_apply], ?_⟩
  have h := (hc.height (ofSphereThree (e.symm x))).2.1 (by
    rw [Canon.toSphereThree_ofSphereThree hn, e.apply_symm_apply]
    exact hx)
  linarith

namespace IsTwoSided

variable (hQ : IsTwoSided Q)
include hQ

/-- The sutures of the new sign are cut out transversely. -/
theorem surjective_mfderiv_newSign (hN : 0 < N) (hκ : 0 < κ) (hκ₁ : κ ≤ 1)
    (hc : IsCarried P e (fun y => 1 / 16 - sideValue N κ Q y) T) (hT : ContDiff ℝ ∞ T)
    {g : SphereThree → ℝ} (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g)
    (hgT : (fun z => g (toSphereThree z)) =ᶠ[𝓝 y] T) (hy : sideValue N κ Q y = 1 / 16)
    {w : Space} (hw : fderiv ℝ (sideValue N κ Q) y w = 0) (hw' : fderiv ℝ T y w ≠ 0) :
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun z => (P.height z, g (e.symm z)))
      (e (toSphereThree y))) := by
  set φ : Space → SphereThree := e ∘ toSphereThree
  set h : Space → ℝ := fun z => P.height (φ z)
  have hφ : ContMDiff (𝓡 3) (𝓡 3) ∞ φ := e.contMDiff.comp Canon.contMDiff_toSphereThree
  have hh : DifferentiableAt ℝ h y :=
    ((P.isCompactSide.contMDiff.comp hφ).contDiff.differentiable (by simp)) y
  have hU := ((contDiff_sideValue (N := N) (P := Q) hκ hκ₁).differentiable (by simp)) y
  have hf0 : (1 : ℝ) / 16 - sideValue N κ Q y = 0 := by rw [hy, sub_self]
  have hh0 : h y = 0 := (hc.height y).2.2 hf0
  have hwh : fderiv ℝ h y w = 0 := by
    obtain ⟨c, hc'⟩ : ∃ c : ℝ,
        fderiv ℝ h y = c • fderiv ℝ (fun z => 1 / 16 - sideValue N κ Q z) y := by
      refine exists_eq_smul_of_eventually_nonneg (a := 0) (hU.const_sub (1 / 16)).hasFDerivAt
        hh.hasFDerivAt hf0 hh0 ?_ (Eventually.of_forall fun z hz => ?_)
      · rw [fderiv_const_sub, ne_eq, neg_eq_zero]
        exact hQ.fderiv_sideValue_ne_zero hN hκ hκ₁ (by rw [hy]; norm_num) (by rw [hy]; norm_num)
      · rcases hz.eq_or_lt with h' | h'
        · exact ((hc.height z).2.2 h'.symm).ge
        · exact ((hc.height z).1.2 h').le
    simp [hc', fderiv_const_sub, hw]
  obtain ⟨u, hu⟩ : ∃ u, fderiv ℝ h y u ≠ 0 := by
    obtain ⟨v, hv⟩ := DFunLike.ne_iff.1 (P.isCompactSide.regular (φ y) hh0)
    obtain ⟨u, rfl⟩ := surjective_mfderiv_diffeomorph_toSphereThree e y v
    refine ⟨u, ?_⟩
    have := mfderiv_comp y (P.isCompactSide.contMDiff.mdifferentiableAt (by simp))
      (hφ.mdifferentiableAt (by simp))
    rw [← mfderiv_eq_fderiv, show h = P.height ∘ φ from rfl, this]
    exact hv
  have hTd : DifferentiableAt ℝ T y := hT.differentiable (by simp) y
  have hpair : Surjective (fderiv ℝ (fun z => (h z, T z)) y) := fun p => by
    set a := p.1 / fderiv ℝ h y u
    refine ⟨a • u + ((p.2 - a * fderiv ℝ T y u) / fderiv ℝ T y w) • w, ?_⟩
    rw [hh.fderiv_prodMk hTd]
    refine Prod.ext ?_ ?_
    · simp [hwh, a, div_mul_cancel₀ _ hu]
    · simp [div_mul_cancel₀ _ hw']
  have hG : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ × ℝ) ∞ fun z => (P.height z, g (e.symm z)) :=
    P.isCompactSide.contMDiff.prodMk_space (hg.comp e.symm.contMDiff)
  have heq : ((fun z => (P.height z, g (e.symm z))) ∘ φ) =ᶠ[𝓝 y] fun z => (h z, T z) :=
    hgT.mono fun z hz => by simp [φ, h, ← hz]
  rw [← heq.fderiv_eq, ← mfderiv_eq_fderiv, mfderiv_comp y (hG.mdifferentiableAt (by simp))
    (hφ.mdifferentiableAt (by simp))] at hpair
  exact Surjective.of_comp (f := mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ)
    (fun z => (P.height z, g (e.symm z))) (φ y)) hpair

/-- **The model of the start.**  The piece has a twin modelled in the region outside. -/
theorem exists_model_piece (hN : 0 < N) (hκ : 0 < κ) (hκ₁ : κ ≤ 1) (hc₀ : c₀ ∉ Q)
    (hout : ∀ c ∉ Q, SameRegion (↑(outerFaces Q) : Set Square) c₀ c)
    (ht : P.IsTaut) (hf : P.filled = ∅) (hT : ContDiff ℝ ∞ T)
    (hc : IsCarried P e (fun y => 1 / 16 - sideValue N κ Q y) T)
    (hneg : ∀ y, sideValue N κ Q y = 1 / 16 → IsPureAt N κ (signedLayout Q σ) y true → T y < 0)
    (hpos : ∀ y, sideValue N κ Q y = 1 / 16 → IsPureAt N κ (signedLayout Q σ) y false → 0 < T y)
    (hmix : ∀ y, sideValue N κ Q y = 1 / 16 → ¬IsPureAt N κ (signedLayout Q σ) y true →
      ¬IsPureAt N κ (signedLayout Q σ) y false →
      ∃ w : Space, (∀ p, ¬IsInOverlap N κ y p → w (axisIndex p) = 0) ∧
        fderiv ℝ (sideValue N κ Q) y w = 0 ∧ 0 < fderiv ℝ T y w ∧
          0 ≤ balanceSlope N κ (signedLayout Q σ) y w) :
    ∃ P', IsTwin P P' ∧ P'.IsTaut ∧ P'.filled = ∅ ∧
      IsModel N κ (signedLayout Q σ) c₀ P' e.symm := by
  classical
  obtain ⟨r, hr⟩ := exists_radius_sideValue_eq_zero (P := Q) hN hκ hκ₁
  obtain ⟨g, hg, hgT⟩ := exists_extend_of_bounded hT r
  have hnear : ∀ y, sideValue N κ Q y = 1 / 16 → (fun z => g (toSphereThree z)) =ᶠ[𝓝 y] T :=
    fun y hy => hgT y (not_lt.1 fun h => by have := hr y h; linarith)
  have hedge : ∀ x ∈ P.edge, ∃ y, e (toSphereThree y) = x ∧ sideValue N κ Q y = 1 / 16 ∧
      g (e.symm x) = T y := fun x hx => by
    obtain ⟨y, rfl, hy⟩ := exists_sideValue_eq_of_mem_edge hc hx
    exact ⟨y, rfl, hy, by rw [e.symm_apply_apply]; exact (hnear y hy).eq_of_nhds⟩
  obtain ⟨C, hC, hband⟩ := exists_band_scale P (hg.comp e.symm.contMDiff) fun x hx h0 => by
    obtain ⟨y, rfl, hy, hgy⟩ := hedge x hx
    have hT0 : T y = 0 := hgy ▸ h0
    obtain ⟨w, -, hw, hw', -⟩ := hmix y hy (fun h => (hneg y hy h).ne hT0)
      (fun h => (hpos y hy h).ne' hT0)
    exact hQ.surjective_mfderiv_newSign hN hκ hκ₁ hc hT hg (hnear y hy) hy hw hw'.ne'
  let P' : Piece SphereThree :=
    { height := P.height
      sign := fun x => C * g (e.symm x)
      filled := ∅
      isCompactSide := P.isCompactSide
      contMDiff_sign := contMDiff_const.mul (hg.comp e.symm.contMDiff)
      transverse := fun x hx hle => hband x hx hle
      isConnected := P.isConnected
      filled_subset := empty_subset _
      filled_components := fun x hx => hx.elim }
  have htwin : IsTwin P P' := ⟨rfl, hf.symm, fun x hx => by
    obtain ⟨y, rfl, hy, hgy⟩ := hedge x hx
    obtain ⟨hs, hs0⟩ := hc.sign y (show 1 / 16 - sideValue N κ Q y = 0 by rw [hy, sub_self])
    show (0 < C * g _ ↔ _) ∧ (C * g _ = 0 ↔ _)
    rw [hgy, mul_pos_iff_of_pos_left hC, mul_eq_zero_iff_left hC.ne']
    exact ⟨hs.symm, hs0.symm⟩⟩
  -- the rounding is the outside of the level
  set R : Set SphereThree := roundedSide N κ (↑(outerFaces Q) : Set Square) c₀
  have hfin : (↑(outerFaces Q) : Set Square).Finite := (outerFaces Q).finite_toSet
  have hpart : ∀ y, y ∈ roundedPart N κ (↑(outerFaces Q) : Set Square) c₀ ↔
      sideValue N κ Q y ≤ 1 / 16 := fun y => hQ.mem_roundedPart_iff_sideValue hκ hκ₁ hc₀ hout
  have hout' : ∀ y, sideValue N κ Q y ≤ 1 / 16 →
      sectorValue N κ (↑(outerFaces Q) : Set Square) (vertexNear N y) (octantOf N y) =ᶠ[𝓝 y]
        fun z => 1 - sideValue N κ Q z := fun y hy => by
    have hm : octantCube (vertexNear N y) (octantOf N y) ∉ Q := fun hm =>
      hc₀ ((mem_iff_of_sameRegion ((hpart y).2 hy).1).2 hm)
    filter_upwards [eventually_isNear_latticeCoords (isNear_nearestVertex (latticeCoords N y))]
      with z hz
    rw [hQ.sectorValue_eq hκ hκ₁ (v := vertexNear N y) hz, if_neg hm]
  have hside : e.symm '' P.side = R := by
    ext z
    rw [show e.symm '' P.side = e ⁻¹' P.side from e.toEquiv.symm.image_eq_preimage_symm _]
    by_cases hz : z = SphereThree.northPole
    · subst hz
      refine iff_of_true hc.pole.le (mem_closure_of_tendsto Canon.tendsto_toSphereThree_cocompact
        ((tendsto_norm_cocompact_atTop.eventually (eventually_gt_atTop r)).mono fun y hy =>
          ⟨y, (hpart y).2 (by rw [hr y hy]; norm_num), rfl⟩))
    · rw [← Canon.toSphereThree_ofSphereThree hz,
        toSphereThree_mem_roundedSide_iff hQ.acute hκ hκ₁, hpart]
      obtain ⟨h₁, h₂⟩ := hc.height (ofSphereThree z)
      show 0 ≤ P.height _ ↔ _
      rw [le_iff_lt_or_eq, eq_comm, h₁, h₂, sub_pos, sub_eq_zero, eq_comm (a := (1 : ℝ) / 16),
        ← le_iff_lt_or_eq]
  have hfront : e.symm '' P.edge = frontier R := by
    ext z
    rw [show e.symm '' P.edge = e ⁻¹' P.edge from e.toEquiv.symm.image_eq_preimage_symm _]
    by_cases hz : z = SphereThree.northPole
    · subst hz
      exact iff_of_false hc.pole.ne'
        (northPole_notMem_frontier_roundedSide hN hQ.acute hκ hκ₁ hfin)
    · rw [← Canon.toSphereThree_ofSphereThree hz]
      set y := ofSphereThree z
      rw [toSphereThree_mem_frontier_roundedSide_iff hQ.acute hκ hκ₁,
        mem_frontier_roundedPart_iff hN hQ.acute hκ hκ₁, hpart]
      show P.height _ = 0 ↔ _
      rw [(hc.height y).2]
      constructor
      · intro h
        have hy : sideValue N κ Q y ≤ 1 / 16 := by linarith
        exact ⟨hy, by rw [(hout' y hy).eq_of_nhds]; linarith⟩
      · rintro ⟨hy, h⟩
        rw [(hout' y hy).eq_of_nhds] at h
        linarith
  have hon : ∀ x ∈ P'.edge, ∀ y, toSphereThree y = e.symm x →
      x = e (toSphereThree y) ∧ sideValue N κ Q y = 1 / 16 ∧ g (e.symm x) = T y :=
          fun x hx y hy => by
    obtain ⟨z, rfl, hz, hgz⟩ := hedge x hx
    rw [e.symm_apply_apply] at hy
    obtain rfl := Canon.toSphereThree_injective hy
    exact ⟨rfl, hz, hgz⟩
  refine ⟨P', htwin, htwin.isTaut ht, rfl,
    ⟨hκ, hκ₁, hside, hfront, fun x hx y hy hp => ?_, fun x hx y hy hp => ?_,
      fun x hx y hy hn hn' => ?_⟩⟩
  · obtain ⟨-, hy', hgy⟩ := hon x hx y hy
    exact mul_neg_of_pos_of_neg hC (hgy.trans_lt (hneg y hy' hp))
  · obtain ⟨-, hy', hgy⟩ := hon x hx y hy
    exact mul_pos hC ((hpos y hy' hp).trans_eq hgy.symm)
  · obtain ⟨-, hy', -⟩ := hon x hx y hy
    obtain ⟨w, hsupp, hw, hw', hbal⟩ := hmix y hy' hn hn'
    refine ⟨w, hsupp, ?_, ?_, hbal⟩
    · show fderiv ℝ (sectorValue N κ (↑(outerFaces Q) : Set Square) _ _) y w = 0
      rw [(hout' y hy'.le).fderiv_eq, fderiv_const_sub]
      simp [hw]
    · have heq : (fun z => C * g (e.symm (e.symm.symm (toSphereThree z)))) =ᶠ[𝓝 y]
          fun z => C * T z := (hnear y hy').mono fun z hz => by simp [← hz]
      show 0 < fderiv ℝ (fun z => C * g (e.symm (e.symm.symm (toSphereThree z)))) y w
      rw [heq.fderiv_eq, fderiv_const_mul (hT.differentiable (by simp) y)]
      exact mul_pos hC hw'

end IsTwoSided

end FloerLinks.Lattice

end
