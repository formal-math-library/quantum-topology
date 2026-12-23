/-
The bundle of a model connection is marked by the arc.
-/
import Canon.Lemmas.InstantonFloer.ArcLinkLocus
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Marked
import Canon.Lemmas.FurtherProofs.Orbifold.Official.FlatMarking
import Canon.Lemmas.FurtherProofs.SingularDetection.LinkLocus
import Canon.Lemmas.FurtherProofs.SingularForms.FormIsomorphism

/-!
# The marking of a link with an arc

The bundle of a model connection is twisted along the link, and off the link and the arc the
constants are a lift to the unit quaternions.  The holonomy of the connection round the arc is `-1`,
so this lift does not extend over the arc.

## Main results

* `FurtherProofs.Orbifold.isMarking_arc`: the arc.
* `FurtherProofs.Orbifold.IsSphere.isMarked`: the bundle.
-/

open scoped Manifold Quaternion Real RealInnerProductSpace Topology
open Filter Set Metric SingularInstanton
open GaugeAnalysis.HopfFlat (radialForm)
open FurtherProofs.InstantonKnot (automorphisms IsAdjointFrame IsAdjointFrameNear
  exists_arcCircles exists_isAdjointFrameNear_arc)
open FurtherProofs.Orbifold.Official (IsFlatAt isFlatAt_of_isLinkLocus)

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {n : ℕ} {Γ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {G R : Gram} {A : Form}
  {ζ : SimpleFunction} {T : MetricFrame (𝓡 3) (ConeSphere ζ) 3} {F : QuaternionBundle T}

/-- The singular points are the zeros of the function. -/
theorem mem_singularSet_coneSphere {x : ConeSphere ζ} :
    x ∈ singularSet (𝓡 3) (ConeSphere ζ) ↔ ζ.toFun x.1 = 0 := by
  have h : singularSet (𝓡 3) (ConeSphere ζ) =
      DoubleCover.proj '' {y | ∃ g : ℤˣ, g ≠ 1 ∧ g • y = y} :=
    DoubleCover.isFiniteQuotient.singularSet_eq
  obtain ⟨y, rfl⟩ := DoubleCover.surjective_proj x
  have h1 : ζ.toFun (DoubleCover.proj y).1 = 0 ↔ (-1 : ℤˣ) • y = y :=
    ((Eq.congr_left y.root_sq).symm.trans sq_eq_zero_iff).trans
      DoubleCover.neg_one_smul_eq_iff.symm
  rw [h, h1]
  refine ⟨?_, fun h2 => ⟨y, ⟨-1, by decide, h2⟩, rfl⟩⟩
  rintro ⟨z, ⟨g, hg, hgz⟩, hz⟩
  obtain rfl : g = -1 := (Int.units_eq_one_or g).resolve_left hg
  obtain ⟨u, rfl⟩ := DoubleCover.proj_eq_iff.1 hz
  rw [smul_smul, mul_comm, ← smul_smul, hgz]

/-- Homeomorphisms respect flat sets. -/
private theorem isFlatAt_preimage {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) {w : Set Y} {x : X} (h : IsFlatAt w (e x)) : IsFlatAt (e ⁻¹' w) x := by
  obtain ⟨k, φ, hx, hφ⟩ := h
  exact ⟨k, e.toOpenPartialHomeomorph.trans φ, ⟨trivial, hx⟩, fun y hy => hφ _ hy.2⟩

/-- The points off the singular set and the arc. -/
theorem compl_singularSet_union_arc (hζ : IsDefiningFunction Γ ζ.toFun) :
    (singularSet (𝓡 3) (ConeSphere ζ) ∪ (toConeSphere ζ).symm ⁻¹' (Γ.arc '' Icc 0 1))ᶜ =
      {x : ConeSphere ζ | x.1 ∈ Γ.complement} := by
  ext x
  rw [mem_compl_iff, mem_union, not_or, mem_singularSet_coneSphere]
  exact (mem_complement_iff hζ).symm

/-- The arc of a link is a marking of the orbifold. -/
theorem isMarking_arc (hζ : IsDefiningFunction Γ ζ.toFun) :
    IsMarking (𝓡 3) ((toConeSphere ζ).symm ⁻¹' (Γ.arc '' Icc 0 1)) := by
  have hS : singularSet (𝓡 3) (ConeSphere ζ) = (toConeSphere ζ).symm ⁻¹' Γ.link.carrier := by
    ext x
    refine mem_singularSet_coneSphere.trans ((hζ.2.1 _ (mem_sphere_zero_iff_norm.1 x.2)).trans ?_)
    rw [mem_preimage, Knot.Link.mem_carrier]
    exact exists_congr fun i => exists_congr fun t =>
      ⟨fun h => ((toConeSphere ζ).symm_apply_eq.2 (Subtype.ext h)).symm,
        fun h => congrArg Subtype.val ((toConeSphere ζ).symm_apply_eq.1 h.symm)⟩
  refine ⟨fun {x} hx => ?_, fun {x} hx hxS => ?_, ?_⟩
  · rw [hS] at hx ⊢
    exact isFlatAt_preimage _ (isFlatAt_of_isLinkLocus
      (FarTopology.Excision.isLinkLocus_of_isSmoothLink (Manifold.sphereOrientation 3)
        Γ.isSmoothLink_carrier) ⟨hx, notMem_empty _⟩)
  · exact isFlatAt_preimage _ (isFlatAt_of_isLinkLocus Γ.isLinkLocus_arc ⟨hx, by rwa [hS] at hxS⟩)
  · obtain ⟨g, -⟩ := (DoubleCover.frames ζ).exists_metric (A := ∅) (by simp) (K := ∅)
      isClosed_empty (by simp)
    have h := (DoubleCover.isThin hζ ((DoubleCover.frames _).toFrameCover g).toMetricFrame
      ).isNonseparating
    rw [← compl_compl (_ ∪ _), compl_singularSet_union_arc hζ]
    exact h

/-- Conjugations by unit quaternions determine their angle. -/
private theorem exists_inner_conj_add : ∃ i j k : ℍ[ℝ], i ≠ 0 ∧ ∀ a b : ℍ[ℝ],
    ⟪a * i * star a, b * i * star b⟫ + ⟪a * j * star a, b * j * star b⟫ +
      ⟪a * k * star a, b * k * star b⟫ = 4 * ⟪a, b⟫ ^ 2 - ‖a‖ ^ 2 * ‖b‖ ^ 2 := by
  obtain ⟨i, hi⟩ : ∃ i : ℍ[ℝ], i.re = 0 ∧ i.imI = 1 ∧ i.imJ = 0 ∧ i.imK = 0 :=
    ⟨⟨0, 1, 0, 0⟩, rfl, rfl, rfl, rfl⟩
  obtain ⟨j, hj⟩ : ∃ j : ℍ[ℝ], j.re = 0 ∧ j.imI = 0 ∧ j.imJ = 1 ∧ j.imK = 0 :=
    ⟨⟨0, 0, 1, 0⟩, rfl, rfl, rfl, rfl⟩
  refine ⟨i, j, i * j, fun h => by simp [h] at hi, fun a b => ?_⟩
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
  simp only [Quaternion.inner_def]
  simp [hi, hj]
  ring

/-- The ratio of the conjugations by unit quaternions and of a frame. -/
private noncomputable def ratio (r : ℍ[ℝ] → automorphisms) (g : ConeSphere ζ → ℍ[ℝ])
    (x : ConeSphere ζ) (q : ℍ[ℝ]) : ℍ[ℝ] :=
  (r x.1).1.symm (g x * q * (g x)⁻¹)

/-- Near the arc the ratio of a unit frame and of a parallel frame varies little. -/
private theorem exists_mem_nhds_inner_pos (hF : IsSphere Γ.complement G A R F fun x => x.1)
    {x : ConeSphere ζ} {r : ℍ[ℝ] → automorphisms}
    (hr : IsAdjointFrameNear (radialForm A) id {x | ‖x‖⁻¹ • x ∈ Γ.complement} r x.1)
    {O : Set (ConeSphere ζ)} (hxO : x ∈ O) {g : ConeSphere ζ → ℍ[ℝ]} (hg : F.IsUnitFrame O g)
    (i j k : ℍ[ℝ]) (hi : i ≠ 0) : ∃ U ∈ 𝓝 x, ∀ y ∈ U, ∀ z ∈ U, y.1 ∈ Γ.complement →
      z.1 ∈ Γ.complement → 0 < ⟪ratio r g y i, ratio r g z i⟫ + ⟪ratio r g y j, ratio r g z j⟫ +
        ⟪ratio r g y k, ratio r g z k⟫ := by
  set y : Cover (𝓡 3) (ConeSphere ζ) := lift x
  have hyx : (proj y : ConeSphere ζ) = x := proj_lift x
  obtain ⟨m, hm, hm1, hmp⟩ : ∃ m : Cover (𝓡 3) (ConeSphere ζ) → ℍ[ℝ], Continuous m ∧
      (∀ z, ‖m z‖ = 1) ∧ (fun x : ConeSphere ζ => x.1) ∘ proj = m :=
    ⟨DoubleCover.point, DoubleCover.contMDiff_point.continuous, DoubleCover.norm_point, rfl⟩
  have : CompactSpace (Cover (𝓡 3) (ConeSphere ζ)) := inferInstanceAs (CompactSpace (DoubleCover ζ))
  obtain ⟨P, hP⟩ := hF.isThin.exists_parallelFrame (F := F.cover) (x := y)
    (P := fun z => (r (m z)).1) (by
      rw [← hyx, show (proj y : ConeSphere ζ).1 = m y from congrFun hmp y] at hr
      filter_upwards [hm.continuousAt.eventually hr] with z hz hzΓ q
      have hzΓ := not_not.1 hzΓ
      have h := hF.isReading.isParallelAt (r := r ∘ m) hzΓ (fun a => hF.re_eq_zero a hzΓ)
      rw [hmp] at h
      refine h ((hz ?_).comp hm.continuousAt) q
      rw [hmp] at hzΓ
      rwa [hm1, inv_one, one_smul])
  -- the ratios
  let K (q : ℍ[ℝ]) (z : Cover (𝓡 3) (ConeSphere ζ)) : ℍ[ℝ] :=
    (P z).symm (g (proj z) * q * (g (proj z))⁻¹)
  have hK (q : ℍ[ℝ]) : ContinuousAt (K q) y := by
    have h1 : F.cover.IsSmoothAt
        (fun z => g (proj z) * q * (g (proj z))⁻¹ + P z (-K q y)) y :=
      ((MetricBundle.isSmoothAt_proj (f := fun y => g y * q * (g y)⁻¹)).1
        (by rw [hyx]; exact hg.2 x hxO q)).add (hP.self_of_nhds.1 (-K q y)).1
    have h2 := h1.continuousAt_norm.tendsto
    have h3 (z) : ‖g (proj z) * q * (g (proj z))⁻¹ + P z (-K q y)‖ = ‖K q z - K q y‖ := by
      rw [← (P z).norm_map (K q z - K q y), map_sub, map_neg, sub_eq_add_neg,
        LinearIsometryEquiv.apply_symm_apply]
    simp only [h3, sub_self, norm_zero] at h2
    exact tendsto_iff_norm_sub_tendsto_zero.2 h2
  have h1 : ContinuousAt (fun z : _ × _ => ⟪K i z.1, K i z.2⟫ + ⟪K j z.1, K j z.2⟫ +
      ⟪K k z.1, K k z.2⟫) (y, y) := by
    have h1 (q) : ContinuousAt (fun z : _ × _ => ⟪K q z.1, K q z.2⟫) (y, y) :=
      (ContinuousAt.comp (x := (y, y)) (hK q) continuousAt_fst).inner
        (ContinuousAt.comp (x := (y, y)) (hK q) continuousAt_snd)
    exact ((h1 i).add (h1 j)).add (h1 k)
  have h2 : 0 < ⟪K i y, K i y⟫ + ⟪K j y, K j y⟫ + ⟪K k y, K k y⟫ := by
    have h2 : K i y ≠ 0 := by
      have h2 := hg.1 (proj y)
      have h3 : g (proj y) ≠ 0 := norm_ne_zero_iff.1 (by simp [h2])
      simp [K, hi, h3]
    have h3 := real_inner_self_pos.2 h2
    have h4 := real_inner_self_nonneg (x := K j y)
    have h5 := real_inner_self_nonneg (x := K k y)
    linarith
  obtain ⟨N, hN, hNK⟩ := Filter.eventually_prod_self_iff'.1
    (nhds_prod_eq (x := y) (y := y) ▸ h1.eventually (lt_mem_nhds h2))
  refine ⟨_, hyx ▸ isOpenMap_proj.image_mem_nhds (inter_mem hN hP), ?_⟩
  have h3 {z : Cover (𝓡 3) (ConeSphere ζ)} (hz : (r (m z)).1 = P z) (q) :
      ratio r g (proj z) q = K q z := by
    simp only [K, ← hz, ← hmp]
    rfl
  rintro _ ⟨z, hz, rfl⟩ _ ⟨z', hz', rfl⟩ hzΓ hzΓ'
  simp only [h3 (hz.2.2 (not_not.2 hzΓ)), h3 (hz'.2.2 (not_not.2 hzΓ'))]
  exact hNK z hz.1 z' hz'.1

/-- **The lift by constants** does not extend over the inner points of the arc. -/
private theorem isOddAt_arc (hA : IsSingularModel Γ A)
    (hF : IsSphere Γ.complement G A R F fun x => x.1) {x : ConeSphere ζ} {s : ℝ}
    (hs : s ∈ Ioo (0 : ℝ) 1) (hx : x.1 = toQuaternion (Γ.arcCoe s)) :
    F.IsOddAt (fun _ : Unit => {x | x.1 ∈ Γ.complement}) (fun _ _ => 1) x := by
  intro O hO hxO g hg
  by_contra! hc
  have hgc : ContinuousOn g ({x | x.1 ∈ Γ.complement} ∩ O) := by simpa using hc ()
  obtain ⟨r, hr⟩ := exists_isAdjointFrameNear_arc hA hs
  rw [← hx] at hr
  obtain ⟨i, j, k, hi, hijk⟩ := exists_inner_conj_add
  obtain ⟨U, hU, hUr⟩ := exists_mem_nhds_inner_pos hF hr hxO hg i j k hi
  obtain ⟨U', hU', hUU'⟩ := (mem_nhds_subtype _ x _).1 (inter_mem hU (hO.mem_nhds hxO))
  obtain ⟨e, he, -, -, hes, δ, hδ, hc⟩ :=
    exists_arcCircles hA hs (hx ▸ inter_mem hU' hr)
  obtain ⟨c, hc, hol, hce⟩ := hc (δ / 2) (by positivity) (by linarith)
  -- the frames on the circle
  have hcΓ (τ) : c τ ∈ Γ.complement := ⟨(hce τ).1, fun h => by
    have h1 := (hes _ (hce τ).2.1).2
    rw [(hce τ).1, inv_one, one_smul, (hce τ).2.2] at h1
    simpa [hδ.ne'] using h1.1 h⟩
  have hcr (τ) : IsAdjointFrame (radialForm A) c (fun τ => r (c τ)) τ :=
    ((he (hce τ).2.1).2 (by
      change ‖c τ‖⁻¹ • c τ ∈ Γ.complement
      rw [(hce τ).1, inv_one, one_smul]
      exact hcΓ τ)).comp hc.continuous.continuousAt
  have hu := IsAdjointFrame.apply_eq hc hcr
  have hu1 := IsAdjointFrame.isImaginaryPath hc hcr
  have hu2 := IsAdjointFrame.holonomyAround_eq hc (fun τ => (hce τ).1) hcr
  set u := PropertyP.transport fun τ => radialForm A (c τ) (deriv c τ)
  let z (τ : ℝ) : ConeSphere ζ := ⟨c τ, mem_sphere_zero_iff_norm.2 (hce τ).1⟩
  have hz : Continuous z := hc.continuous.subtype_mk _
  have hzU (τ) : z τ ∈ U ∩ O := hUU' (he (hce τ).2.1).1
  let f (τ : ℝ) : ℍ[ℝ] := star (u τ) * g (z τ)
  have hf : Continuous f := (PropertyP.continuous_transport hu1.continuous).star.mul
    (hgc.comp_continuous hz fun τ => ⟨hcΓ τ, (hzU τ).2⟩)
  have hf1 (τ) : ‖f τ‖ = 1 := by
    rw [norm_mul, norm_star, hu1.norm_transport, hg.1, one_mul]
  have hrf (τ q) : (r (c 0)).1 (ratio r g (z τ) q) = f τ * q * star (f τ) := by
    have h1 : (r (c τ)).1 (ratio r g (z τ) q) = g (z τ) * q * (g (z τ))⁻¹ :=
      LinearIsometryEquiv.apply_symm_apply _ _
    have h2 : star (u τ) * u τ = 1 := hu1.star_mul_transport τ
    rw [hu, inv_eq_of_mul_eq_one_right (mul_star_of_norm_eq_one (hg.1 _))] at h1
    calc
      _ = star (u τ) * u τ * (r (c 0)).1 (ratio r g (z τ) q) * (star (u τ) * u τ) := by
        rw [h2, one_mul, mul_one]
      _ = star (u τ) * (u τ * (r (c 0)).1 (ratio r g (z τ) q) * star (u τ)) * u τ := by
        simp only [mul_assoc]
      _ = _ := by
        rw [h1]
        simp only [f, star_mul, star_star, mul_assoc]
  have h0 (τ) : ⟪f 0, f τ⟫ ≠ 0 := by
    intro h0
    have h1 := hUr _ (hzU 0).1 _ (hzU τ).1 (hcΓ 0) (hcΓ τ)
    have h2 (q) : ⟪ratio r g (z 0) q, ratio r g (z τ) q⟫ =
        ⟪f 0 * q * star (f 0), f τ * q * star (f τ)⟫ := by
      rw [← hrf, ← hrf, LinearIsometryEquiv.inner_map_map]
    rw [h2, h2, h2, hijk, hf1, hf1, h0] at h1
    norm_num at h1
  have h1 : f (2 * π) = -f 0 := by
    have h2 : c (2 * π) = c 0 := e.injOn (hce _).2.1 (hce 0).2.1 (by
      rw [(hce _).2.2, (hce 0).2.2]
      simp)
    have h3 : z (2 * π) = z 0 := Subtype.ext h2
    simp only [f, h3, ← hu2, hol, u]
    rw [PropertyP.transport_zero hu1.continuous]
    simp
  obtain ⟨τ, hτ⟩ := mem_range_of_exists_le_of_exists_ge (c := 0)
    (continuous_const.inner hf : Continuous fun τ => ⟪f 0, f τ⟫) ⟨2 * π, by simp [h1]⟩ ⟨0, by simp⟩
  exact h0 τ hτ

/-- **The bundle of a model connection** is marked by the arc. -/
theorem IsSphere.isMarked (hζ : IsDefiningFunction Γ ζ.toFun) (hA : IsSingularModel Γ A)
    (hF : IsSphere Γ.complement G A R F fun x => x.1) :
    F.IsMarked ((toConeSphere ζ).symm ⁻¹' (Γ.arc '' Icc 0 1))
      (fun _ : Unit => (singularSet (𝓡 3) (ConeSphere ζ) ∪
        (toConeSphere ζ).symm ⁻¹' (Γ.arc '' Icc 0 1))ᶜ) fun _ _ => 1 := by
  have h1 := compl_singularSet_union_arc hζ
  refine ⟨⟨fun _ => h1 ▸ isOpen_coneSphere_complement, iUnion_const _,
    fun _ => ⟨fun _ => norm_one, fun x hx q => ?_⟩, fun _ _ => continuousOn_const⟩,
    fun hx => hF.isTwistedAt hζ hA (mem_singularSet_coneSphere.1 hx), fun {x} hx hxS => ?_⟩
  · rw [h1] at hx
    simpa using hF.isSmoothAt_const hx q
  · rw [h1]
    obtain ⟨s, hs, hsx⟩ := hx
    have hx : x.1 = toQuaternion (Γ.arcCoe s) :=
      congrArg Subtype.val ((toConeSphere ζ).symm_apply_eq.1 hsx.symm)
    have h0 (i t) (h : Γ.arc s = Γ.link i t) : False := hxS (mem_singularSet_coneSphere.2
      ((hζ.2.1 _ (mem_sphere_zero_iff_norm.1 x.2)).2 ⟨i, t, hx.trans (by rw [← h]; rfl)⟩))
    obtain ⟨i, j, t, t', -, hi, hj, -⟩ := Γ.exists_ends
    exact isOddAt_arc hA hF ⟨hs.1.lt_of_ne' fun h => h0 i t (h ▸ hi),
      hs.2.lt_of_ne fun h => h0 j t' (h ▸ hj)⟩ hx

end FurtherProofs.Orbifold
