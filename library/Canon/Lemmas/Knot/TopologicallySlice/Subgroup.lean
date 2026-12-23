/-
The classes of the topologically slice knots form a subgroup of the concordance group.
-/
import Canon.Knot.ConcordanceGroup
import Canon.Lemmas.GridConcordance.Slice.ConcordanceSum
import Canon.Lemmas.Knot.IsotopyExtensionSphere
import Canon.Lemmas.Knot.SphereConnectedSum.Basic
import Canon.Lemmas.Knot.Stereographic
import Canon.Lemmas.TopManifold.SliceDiscSum
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Topologically slice classes form a subgroup

Being topologically slice depends only on a knot up to isotopy and reflection of the sphere, the
great circle is topologically slice, and two topologically slice knots have a connected sum that
is: in sum position the two discs are folded onto half-balls and joined along a segment.

## Main results

* `TopManifold.IsTopologicallySliceKnot.image_homeomorph`: invariance under homeomorphisms.
* `Knot.exists_circle_param`: a knot as an injective map of the unit circle.
* `Knot.isTopologicallySliceKnot_of_isSumPosition`: the sum of two topologically slice knots.
* `Knot.IsConcordanceGroup.exists_addSubgroup_topologicallySlice`: the subgroup.
-/

open scoped Manifold
open Set Metric TopManifold

noncomputable section

namespace TopManifold

/-- A topologically slice knot is the boundary of a slice disc in the ball. -/
theorem isTopologicallySliceKnot_iff_exists_isSliceDisc
    (K : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    IsTopologicallySliceKnot K ↔ ∃ D, IsSliceDisc D (ballInclusion '' K) := by
  have h : ({p | ∃ q ∈ K, (q : EuclideanSpace ℝ (Fin 4)) = p} :
      Set (closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1)) = ballInclusion '' K := by
    ext p
    exact exists_congr fun q => and_congr_right fun _ => ⟨fun e => Subtype.ext e,
      fun e => congrArg Subtype.val e⟩
  rw [← h]
  exact Iff.rfl

/-- Being topologically slice is invariant under homeomorphisms of the sphere. -/
theorem IsTopologicallySliceKnot.image_homeomorph
    {K : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (h : IsTopologicallySliceKnot K)
    (φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    IsTopologicallySliceKnot (φ '' K) := by
  rw [isTopologicallySliceKnot_iff_exists_isSliceDisc] at h ⊢
  obtain ⟨D, hD⟩ := h
  refine ⟨Homeomorph.SphereCone.coneHomeomorph φ '' D, ?_⟩
  have he : ∀ q, Homeomorph.SphereCone.coneHomeomorph φ (ballInclusion q) = ballInclusion (φ q) :=
    fun q => Subtype.ext
      (Homeomorph.SphereCone.cone_of_norm_eq_one φ (mem_sphere_zero_iff_norm.1 q.2))
  have := hD.image_homeomorph (Homeomorph.SphereCone.coneHomeomorph φ)
  rwa [image_image, show (fun q => Homeomorph.SphereCone.coneHomeomorph φ (ballInclusion q)) =
    fun q => ballInclusion (φ q) from funext he, ← image_image ballInclusion φ] at this

end TopManifold

namespace Knot

/-- **A knot as an injective map of the unit circle.** -/
theorem exists_circle_param (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    ∃ f : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      Continuous f ∧ Function.Injective f ∧ range f = K.carrier ∧
        ∀ p : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, ∃ t : ℝ,
          (p : EuclideanSpace ℝ (Fin 2)) = !₂[Real.cos t, Real.sin t] ∧ f p = K 0 t := by
  classical
  let π : ℝ → sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := fun t =>
    ⟨!₂[Real.cos t, Real.sin t], by
      rw [mem_sphere_zero_iff_norm, ← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero,
        EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      exact Real.cos_sq_add_sin_sq t⟩
  have hπc : Continuous π := by
    refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)) _
    fin_cases i
    · exact Real.continuous_cos
    · exact Real.continuous_sin
  have hπ : ∀ p : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, ∃ t ∈ Icc (0 : ℝ) (2 * Real.pi),
      π t = p := fun p => by
    have hn := EuclideanSpace.real_norm_sq_eq (p : EuclideanSpace ℝ (Fin 2))
    rw [mem_sphere_zero_iff_norm.1 p.2, Fin.sum_univ_two] at hn
    set z : ℂ := ⟨p.1 0, p.1 1⟩
    have hz : ‖z‖ = 1 := by
      rw [Complex.norm_def, Complex.normSq_mk, ← sq, ← sq, ← hn, one_pow, Real.sqrt_one]
    have hz0 : z ≠ 0 := fun h => by simp [h] at hz
    have hπz : π z.arg = p := Subtype.ext (PiLp.ext fun i => by
      fin_cases i
      · show Real.cos z.arg = p.1 0
        rw [Complex.cos_arg hz0, hz, div_one]
      · show Real.sin z.arg = p.1 1
        rw [Complex.sin_arg, hz, div_one])
    rcases le_or_gt 0 z.arg with h | h
    · exact ⟨z.arg, ⟨h, by linarith [z.arg_le_pi, Real.pi_pos]⟩, hπz⟩
    · refine ⟨z.arg + 2 * Real.pi, ⟨by linarith [z.neg_pi_lt_arg, Real.pi_pos], by linarith⟩, ?_⟩
      rw [← hπz]
      exact Subtype.ext (show !₂[_, _] = !₂[_, _] by rw [Real.cos_add_two_pi, Real.sin_add_two_pi])
  choose τ hτI hτ using hπ
  have hK : ∀ s t, π s = π t → K 0 s = K 0 t := fun s t h => by
    have hv := congrArg Subtype.val h
    obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1
      (Real.Angle.cos_sin_inj (congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) hv)
        (congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) hv))
    rw [show s = t + k * (2 * Real.pi) by linarith]
    exact (K.periodic 0).int_mul k t
  have hfπ : (fun t : Icc (0 : ℝ) (2 * Real.pi) => K 0 (τ (π t))) =
      fun t : Icc (0 : ℝ) (2 * Real.pi) => K 0 (t : ℝ) :=
    funext fun t => hK _ _ (hτ _)
  refine ⟨fun p => K 0 (τ p), ?_, fun p q h => ?_, ?_, fun p => ⟨τ p, ?_, rfl⟩⟩
  · have hq : Topology.IsQuotientMap fun t : Icc (0 : ℝ) (2 * Real.pi) => π t :=
      IsClosedMap.isQuotientMap (Continuous.isClosedMap (hπc.comp continuous_subtype_val))
        (hπc.comp continuous_subtype_val) fun p => ⟨⟨τ p, hτI p⟩, hτ p⟩
    rw [hq.continuous_iff]
    show Continuous fun t : Icc (0 : ℝ) (2 * Real.pi) => K 0 (τ (π t))
    rw [hfπ]
    exact (K.contMDiff 0).continuous.comp continuous_subtype_val
  · obtain ⟨k, hk⟩ := (K.injective h).2
    rw [← hτ p, ← hτ q, show τ p = τ q + k * (2 * Real.pi) by linarith]
    exact Subtype.ext (show !₂[_, _] = !₂[_, _] by
      rw [Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi])
  · ext x
    rw [Link.mem_carrier]
    constructor
    · rintro ⟨p, rfl⟩
      exact ⟨0, τ p, rfl⟩
    · rintro ⟨i, t, rfl⟩
      obtain rfl := Subsingleton.elim i 0
      exact ⟨π t, hK _ _ (hτ _)⟩
  · exact (congrArg Subtype.val (hτ p)).symm

/-- A topologically slice knot capped on the side `σ x₀ ≥ 0` is a capped slice disc, its circle
parametrised as the knot. -/
theorem exists_isCappedSliceDisc {σ c : ℝ} (hσ : σ * σ = 1) (hc : c < 0)
    (k : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1)
    (hcap : ∀ t, c < σ * Real.cos t → k 0 t = !₂[Real.cos t, Real.sin t, 0])
    (hside : ∀ t, σ * Real.cos t < 0 → σ * k 0 t 0 < 0)
    (hk : IsTopologicallySliceKnot k.toSphere.carrier) :
    ∃ D f W, IsCappedSliceDisc σ D f W ∧ range f = k.toSphere.carrier ∧
      ∀ p : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, ∃ t : ℝ,
        (p : EuclideanSpace ℝ (Fin 2)) = !₂[Real.cos t, Real.sin t] ∧ f p = k.toSphere 0 t := by
  obtain ⟨f, hfc, hfi, hfr, hft⟩ := exists_circle_param k.toSphere
  obtain ⟨D, hD⟩ := (isTopologicallySliceKnot_iff_exists_isSliceDisc _).1 hk
  have hcircle : ∀ p : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      c < σ * (p : EuclideanSpace ℝ (Fin 2)) 0 → (f p : EuclideanSpace ℝ (Fin 4)) =
        !₂[(p : EuclideanSpace ℝ (Fin 2)) 0, (p : EuclideanSpace ℝ (Fin 2)) 1, 0, 0] := by
    intro p hp
    obtain ⟨t, hpt, hf⟩ := hft p
    rw [hpt] at hp
    have hk0 := hcap t (by simpa using hp)
    rw [hf, hpt, Link.toSphere_apply, hk0, stereoInv_of_norm_eq_one]
    · simp
    · rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, norm_sq_eq_sum_three]
      simp [Real.cos_sq_add_sin_sq]
  have hCc : IsClosed (f '' {p | σ * (p : EuclideanSpace ℝ (Fin 2)) 0 ≤ c}) := by
    have : CompactSpace (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
      isCompact_iff_compactSpace.1 (isCompact_sphere _ _)
    exact ((isClosed_le (by fun_prop) continuous_const).isCompact.image hfc).isClosed
  refine ⟨D, f, {s | c < σ * (s : EuclideanSpace ℝ (Fin 4)) 0} \
    f '' {p | σ * (p : EuclideanSpace ℝ (Fin 2)) 0 ≤ c}, ⟨hσ, hfc, hfi, hfr.symm ▸ hD,
      (isOpen_lt continuous_const (by fun_prop)).sdiff hCc, fun s hs => ⟨hc.trans_le hs, ?_⟩,
      fun s hs => ?_, fun p hp => hcircle p (hc.trans_le hp)⟩, hfr, hft⟩
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨t, hpt, hf⟩ := hft p
    have hp' : σ * Real.cos t ≤ c := by simpa [hpt] using hp
    rw [hf, Link.toSphere_apply, stereoInv_apply] at hs
    have h0 := hside t (hp'.trans_lt hc)
    have hs' : 0 ≤ σ * (2 * k 0 t 0 / (‖k 0 t‖ ^ 2 + 1)) := by simpa using hs
    rw [← mul_div_assoc, le_div_iff₀ (by positivity), zero_mul] at hs'
    linarith
  · constructor
    · rintro ⟨p, rfl⟩
      have hp : c < σ * (p : EuclideanSpace ℝ (Fin 2)) 0 := lt_of_not_ge fun h => hs.2 ⟨p, h, rfl⟩
      rw [OnGreatCircle, hcircle p hp]
      simp
    · rintro ⟨h2, h3⟩
      let p : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
        ⟨!₂[(s : EuclideanSpace ℝ (Fin 4)) 0, (s : EuclideanSpace ℝ (Fin 4)) 1], by
          rw [mem_sphere_zero_iff_norm, ← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero,
            EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
          have := EuclideanSpace.real_norm_sq_eq (s : EuclideanSpace ℝ (Fin 4))
          rw [mem_sphere_zero_iff_norm.1 s.2, Fin.sum_univ_four, h2, h3] at this
          show (s : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (s : EuclideanSpace ℝ (Fin 4)) 1 ^ 2 = 1
          linarith⟩
      refine ⟨p, Subtype.ext ?_⟩
      rw [hcircle p (by simpa [p] using hs.1)]
      ext i
      fin_cases i <;> simp [p, h2, h3]

/-- **In sum position the sum of two topologically slice knots is topologically slice.** -/
theorem isTopologicallySliceKnot_of_isSumPosition
    {k₁ k₂ k : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : IsSumPosition (k₁ 0) (k₂ 0) (k 0)) (h₁ : IsTopologicallySliceKnot k₁.toSphere.carrier)
    (h₂ : IsTopologicallySliceKnot k₂.toSphere.carrier) :
    IsTopologicallySliceKnot k.toSphere.carrier := by
  obtain ⟨⟨c₁, hc₁, hk₁, hx₁⟩, ⟨c₂, hc₂, hk₂, hx₂⟩, hR, hL⟩ := h
  obtain ⟨D₁, f₁, W₁, hD₁, -, hf₁⟩ := exists_isCappedSliceDisc (σ := 1) (by norm_num) hc₁ k₁
    (fun t ht => hk₁ t (by simpa using ht)) (fun t ht => by simpa using hx₁ t (by simpa using ht))
    h₁
  obtain ⟨D₂, f₂, W₂, hD₂, -, hf₂⟩ := exists_isCappedSliceDisc (σ := -1) (c := -c₂) (by norm_num)
    (by linarith) k₂ (fun t ht => hk₂ t (by linarith))
    (fun t ht => by linarith [hx₂ t (by linarith)]) h₂
  convert hD₁.isTopologicallySliceKnot_halves hD₂ using 1
  ext x
  rw [Link.mem_carrier]
  have key : ∀ (k' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1)
      {f : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1},
      (∀ p : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, ∃ s : ℝ,
        (p : EuclideanSpace ℝ (Fin 2)) = !₂[Real.cos s, Real.sin s] ∧ f p = k'.toSphere 0 s) →
      ∀ t, ∃ p : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        (p : EuclideanSpace ℝ (Fin 2)) 0 = Real.cos t ∧ f p = k'.toSphere 0 t := by
    intro k' f hf t
    let p : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
      ⟨!₂[Real.cos t, Real.sin t], by
        rw [mem_sphere_zero_iff_norm, ← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero,
          EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
        exact Real.cos_sq_add_sin_sq t⟩
    obtain ⟨s, hs, hfs⟩ := hf p
    refine ⟨p, rfl, hfs.trans ?_⟩
    obtain ⟨j, hj⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1
      (Real.Angle.cos_sin_inj (congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) hs)
        (congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) hs))
    rw [show s = t + (-j : ℤ) * (2 * Real.pi) by push_cast; linarith]
    exact (k'.toSphere.periodic 0).int_mul (-j) t
  constructor
  · rintro ⟨i, t, rfl⟩
    obtain rfl := Subsingleton.elim i 0
    rcases le_total (Real.cos t) 0 with ht | ht
    · obtain ⟨p, hp, hfp⟩ := key k₁ hf₁ t
      exact Or.inl ⟨p, show p.1 0 ≤ 0 by rw [hp]; exact ht, by
        rw [hfp, Link.toSphere_apply, Link.toSphere_apply, hL t ht]⟩
    · obtain ⟨p, hp, hfp⟩ := key k₂ hf₂ t
      exact Or.inr ⟨p, show 0 ≤ p.1 0 by rw [hp]; exact ht, by
        rw [hfp, Link.toSphere_apply, Link.toSphere_apply, hR t ht]⟩
  · rintro (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
    · obtain ⟨t, hpt, hfp⟩ := hf₁ p
      have hp' : (p : EuclideanSpace ℝ (Fin 2)) 0 ≤ 0 := hp
      refine ⟨0, t, ?_⟩
      rw [hfp, Link.toSphere_apply, Link.toSphere_apply, hL t (by simpa [hpt] using hp')]
    · obtain ⟨t, hpt, hfp⟩ := hf₂ p
      have hp' : 0 ≤ (p : EuclideanSpace ℝ (Fin 2)) 0 := hp
      refine ⟨0, t, ?_⟩
      rw [hfp, Link.toSphere_apply, Link.toSphere_apply, hR t (by simpa [hpt] using hp')]

/-- Isotopic knots are topologically slice together. -/
theorem isTopologicallySliceKnot_of_isotopic
    {K K' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (h : K.IsotopicB K')
    (hK : IsTopologicallySliceKnot K.carrier) : IsTopologicallySliceKnot K'.carrier := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨φ, hφ⟩ := h.coarseEquivalent_carrier_sphere
  exact hφ ▸ hK.image_homeomorph φ

/-- The unknot is topologically slice. -/
theorem isTopologicallySliceKnot_unknot : IsTopologicallySliceKnot unknot.toSphere.carrier := by
  rw [show unknot.toSphere.carrier = {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
    (x : EuclideanSpace ℝ (Fin 4)) 2 = 0 ∧ (x : EuclideanSpace ℝ (Fin 4)) 3 = 0} from ?_]
  · exact isTopologicallySlice_sphere_greatCircle
  have hu : ∀ t, (unknot.toSphere 0 t : EuclideanSpace ℝ (Fin 4)) =
      !₂[Real.cos t, Real.sin t, 0, 0] := fun t => by
    rw [Link.toSphere_apply, stereoInv_of_norm_eq_one (by
      rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, norm_sq_eq_sum_three]
      show Real.cos t ^ 2 + Real.sin t ^ 2 + (0 : ℝ) ^ 2 = 1
      rw [Real.cos_sq_add_sin_sq]
      norm_num)]
    rfl
  ext x
  rw [Link.mem_carrier]
  constructor
  · rintro ⟨i, t, rfl⟩
    obtain rfl := Subsingleton.elim i 0
    rw [mem_ofPred_eq, hu t]
    simp
  · rintro ⟨h2, h3⟩
    obtain ⟨f, -, -, -, hft⟩ := exists_circle_param unknot.toSphere
    let p : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
      ⟨!₂[(x : EuclideanSpace ℝ (Fin 4)) 0, (x : EuclideanSpace ℝ (Fin 4)) 1], by
        rw [mem_sphere_zero_iff_norm, ← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero,
          EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
        have := EuclideanSpace.real_norm_sq_eq (x : EuclideanSpace ℝ (Fin 4))
        rw [mem_sphere_zero_iff_norm.1 x.2, Fin.sum_univ_four, h2, h3] at this
        show (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2 = 1
        linarith⟩
    obtain ⟨t, hpt, -⟩ := hft p
    refine ⟨0, t, Subtype.ext ?_⟩
    have e0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) hpt
    have e1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) hpt
    rw [hu t]
    ext i
    fin_cases i <;> simp [p] at e0 e1 ⊢ <;> linarith

namespace IsConcordanceGroup

variable {G : Type*} [AddCommGroup G]
  {c : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1 → G}

/-- **The classes of the topologically slice knots form a subgroup.** -/
theorem exists_addSubgroup_topologicallySlice (h : IsConcordanceGroup G c) :
    ∃ T : AddSubgroup G, (T : Set G) = c '' {K | IsTopologicallySliceKnot K.carrier} := by
  refine ⟨{ carrier := c '' {K | IsTopologicallySliceKnot K.carrier}
            zero_mem' := ⟨_, isTopologicallySliceKnot_unknot, h.map_unknot⟩
            add_mem' := ?_
            neg_mem' := ?_ }, rfl⟩
  · rintro _ _ ⟨K₁, h₁, rfl⟩ ⟨K₂, h₂, rfl⟩
    obtain ⟨K, hK⟩ := exists_isSphereConnectedSum K₁ K₂
    refine ⟨K, ?_, h.map_connectedSum _ _ _ hK⟩
    obtain ⟨L₁, L₂, L, i₁, i₂, i, k₁, k₂, k, j₁, j₂, j, hs⟩ := hK
    exact isTopologicallySliceKnot_of_isotopic (j.toSphere.trans i.symm)
      (isTopologicallySliceKnot_of_isSumPosition hs
        (isTopologicallySliceKnot_of_isotopic (i₁.trans j₁.toSphere.symm) h₁)
        (isTopologicallySliceKnot_of_isotopic (i₂.trans j₂.toSphere.symm) h₂))
  · rintro _ ⟨K, hK, rfl⟩
    refine ⟨K.sphereMirror.reverse, ?_, GridConcordance.map_sphereMirror_reverse h K⟩
    show IsTopologicallySliceKnot _
    rw [Link.carrier_reverse, Link.sphereMirror_eq_reflected, Link.carrier_mapDiffeo]
    exact IsTopologicallySliceKnot.image_homeomorph hK Braid.reflectDiffeomorph.toHomeomorph

end IsConcordanceGroup

end Knot
