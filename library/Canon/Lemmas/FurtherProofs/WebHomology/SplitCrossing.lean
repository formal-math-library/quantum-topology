/-
Split webs with Hopf links, put together from the halves of two webs.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Hopf.Positive
import Canon.Lemmas.FurtherProofs.Orbifold.Hopf.SameZeros
import Canon.Lemmas.FurtherProofs.WebHomology.GluedBundle
import Canon.Lemmas.FurtherProofs.WebHomology.GluedMarks
import Canon.Lemmas.FurtherProofs.WebHomology.MiddleTorus
import Canon.Lemmas.FurtherProofs.WebHomology.SphereHalves

/-!
# Halves of split webs

The torus in the middle between two great circles divides the three-sphere.  Let a web be divided by
this torus into two parts.  The bundle of the web and the great circles is put together from two
bundles, each with one part of the web and the great circles.  The other two halves of these make up
the bundle of the great circles alone.

## Main result

* `FurtherProofs.WebHomology.exists_halves_of_isMarked`: the bundles agree on the halves.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Function

noncomputable section

namespace FurtherProofs.WebHomology

open Orbifold Orbifold.OrbifoldSpace TightWeb
open InstantonWeb (ThreeSphere)

/-- The great circles are connected. -/
private theorem isPreconnected_sphereMap : IsPreconnected {x | (sphereMap x).1 = 0} ∧
    IsPreconnected {x | (sphereMap x).2 = 0} := by
  have key (f : ℂ × ℂ →ₗ[ℝ] ℂ) : IsPreconnected {x : ThreeSphere | f (sphereMap x) = 0} := by
    let g := f ∘ₗ Lasagna.SphereSquare.complexCoords.toLinearMap
    have h1 : 1 < Module.rank ℝ (LinearMap.ker g) := by
      have h2 := g.finrank_range_add_finrank_ker
      have h3 := (LinearMap.range g).finrank_le
      rw [Complex.finrank_real_complex] at h3
      rw [finrank_euclideanSpace_fin] at h2
      rw [← Module.finrank_eq_rank]
      exact_mod_cast (by linarith : 1 < Module.finrank ℝ (LinearMap.ker g))
    refine Topology.IsInducing.subtypeVal.isPreconnected_image.1 ?_
    convert (isPreconnected_sphere h1 0 1).image Subtype.val continuous_subtype_val.continuousOn
      using 1
    ext x
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hx⟩, by simp, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, by simpa using hx⟩, x.2, rfl⟩
  exact ⟨key (.fst ℝ ℂ ℂ), key (.snd ℝ ℂ ℂ)⟩

/-- **Bundles over the orbifold of the Hopf link** are isomorphic. -/
private theorem exists_isCoveredAt [OrbifoldSpace (𝓡 3) ThreeSphere]
    {T₀ : MetricFrame (𝓡 3) ThreeSphere 3} {F₀ : QuaternionBundle T₀}
    {U₀ : ThreeSphere → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (h₀ : IsHopfSphere F₀ U₀)
    {T : MetricFrame (𝓡 3) ThreeSphere 3} (hT : T.IsOver (Manifold.sphereOrientation 3))
    {F : QuaternionBundle T} {ψ : ThreeSphere → ℂ × ℂ} {U : ThreeSphere → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    (hψ : IsHopfMap (𝓡 3) ψ) (hF : F.IsHopfBy ψ U) (h : ∀ x, ((ψ x).1 = 0 ↔ (sphereMap x).1 = 0) ∧
      ((ψ x).2 = 0 ↔ (sphereMap x).2 = 0)) : ∃ n : ThreeSphere → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ],
    (∀ x p q, n x (p * q) = n x p * n x q) ∧ ∀ x, F₀.IsCoveredAt F.toMetricBundle id n x := by
  have : SimplyConnectedSpace ThreeSphere :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  have h1 := h₀.isHopfOver
  obtain ⟨U', hU⟩ := hF.exists_of_isHopfSpace hψ h1.isHopfMap h1.isHopfSpace (fun x => (h x).1)
    (fun x => (h x).2) (by simpa only [(h _).1] using isPreconnected_sphereMap.1)
    (by simpa only [(h _).2] using isPreconnected_sphereMap.2)
  have h3 (x : ThreeSphere) (p q : ℍ[ℝ]) : (U₀ x).symm (p * q) = (U₀ x).symm p * (U₀ x).symm q :=
    (U₀ x).injective (by simp [h1.map_mul])
  refine ⟨fun x => (U₀ x).symm.trans (U' x), fun x p q => ?_, fun x =>
    ⟨.refl ThreeSphere, trivial, .rfl, ?_, ?_⟩⟩
  · simp [h3, hU.map_mul]
  · exact MetricFrame.IsOver.isPositive h1.isHopfMap h1.isHopfSpace h1.isHopfSpace h1.isOver hT
      contMDiff_id.contMDiffOn contMDiff_id.contMDiffOn (fun _ _ => rfl) fun x _ =>
        Manifold.Orientation.preservesAt_id _ x
  · exact QuaternionBundle.IsHopfBy.isCovered h1.isHopfMap h1.isHopfSpace h1.isHopfSpace
      h1.toIsHopfBy hU contMDiff_id.contMDiffOn contMDiff_id.contMDiffOn fun _ _ => rfl

/-- Hopf maps near each point. -/
private theorem isHopfMap_of_eventuallyEq {M : Type*} [TopologicalSpace M] [ChartedSpace Space M]
    {ψ : M → ℂ × ℂ} (h : ∀ x, ∃ ψ', IsHopfMap (𝓡 3) ψ' ∧ ψ =ᶠ[𝓝 x] ψ') : IsHopfMap (𝓡 3) ψ where
  contMDiff x := by
    obtain ⟨ψ', h1, h2⟩ := h x
    exact (h1.contMDiff x).congr_of_eventuallyEq h2
  ne_zero x := by
    obtain ⟨ψ', h1, h2⟩ := h x
    exact h2.eq_of_nhds ▸ h1.ne_zero x
  surjective_fst {x} hx := by
    obtain ⟨ψ', h1, h2⟩ := h x
    have h3 : (fun y => (ψ y).1) =ᶠ[𝓝 x] fun y => (ψ' y).1 := h2.mono fun _ => congrArg Prod.fst
    rw [h3.mfderiv_eq]
    exact h1.surjective_fst (h2.eq_of_nhds ▸ hx)
  surjective_snd {x} hx := by
    obtain ⟨ψ', h1, h2⟩ := h x
    have h3 : (fun y => (ψ y).2) =ᶠ[𝓝 x] fun y => (ψ' y).2 := h2.mono fun _ => congrArg Prod.snd
    rw [h3.mfderiv_eq]
    exact h1.surjective_snd (h2.eq_of_nhds ▸ hx)

/-- The bundle `F` over the copy `A` of the three-sphere is that of the functions `ψ` over the set
`S`, and these functions are those of the great circles near the middle torus. -/
private structure IsNearTorus {A : Type} [TopologicalSpace A] [ChartedSpace Space A]
    [OrbifoldSpace (𝓡 3) A] (a : A ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ ThreeSphere)
    (U₀ : ThreeSphere → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) (δ : ℝ) (S : Set ThreeSphere)
    {T : MetricFrame (𝓡 3) A 3} (F : QuaternionBundle T) (ψ : A → ℂ × ℂ)
    (U : A → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) : Prop where
  isHopfMap : IsHopfMap (𝓡 3) ψ
  map_mul x p q : U x (p * q) = U x p * U x q
  isHopfAt x : a x ∈ S → F.IsHopfAt ψ U x
  eq x : |torusHeight (a x)| < δ → ψ x = sphereMap (a x) ∧ U x = U₀ (a x)
  eq_zero_iff x : ((ψ x).1 = 0 ↔ (sphereMap (a x)).1 = 0) ∧ ((ψ x).2 = 0 ↔ (sphereMap (a x)).2 = 0)

section

variable {A B M : Type} [TopologicalSpace A] [ChartedSpace Space A] [OrbifoldSpace (𝓡 3) A]
  [TopologicalSpace B] [ChartedSpace Space B] [OrbifoldSpace (𝓡 3) B] [TopologicalSpace M]
  [ChartedSpace Space M] [OrbifoldSpace (𝓡 3) M] {a : A ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ ThreeSphere}
  {b : B ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ ThreeSphere} {U₀ : ThreeSphere → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {δ : ℝ}
  {S S' : Set ThreeSphere} {TA : MetricFrame (𝓡 3) A 3} {FA : QuaternionBundle TA} {ψA : A → ℂ × ℂ}
  {UA : A → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {TB : MetricFrame (𝓡 3) B 3} {FB : QuaternionBundle TB}
  {ψB : B → ℂ × ℂ} {UB : B → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {T : MetricFrame (𝓡 3) M 3} {F : QuaternionBundle T}

/-- The functions of a bundle are carried to another bundle. -/
private theorem IsNearTorus.isHopfAt_of_agreesAt (h : IsNearTorus a U₀ δ S FA ψA UA)
    (c : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ ThreeSphere) {x : M} (hx : c x ∈ S)
    (hF : FA.AgreesAt F.toMetricBundle (fun x => c.symm (a x)) (a.symm (c x)))
    {ψ : M → ℂ × ℂ} {U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    (hψ : ∀ᶠ y in 𝓝 x, ψ y = ψA (a.symm (c y)) ∧ U y = UA (a.symm (c y))) : F.IsHopfAt ψ U x := by
  have h1 : F.AgreesAt FA.toMetricBundle (fun x => a.symm (c x)) (c.symm (a (a.symm (c x)))) :=
    MetricBundle.AgreesAt.of_comp_eq (a := fun x => c.symm (a x)) hF
      ((MetricBundle.AgreesAlong.refl FA.toMetricBundle).agreesAt (x := a.symm (c x)) trivial)
      (.of_forall fun y => by simp)
  rw [a.apply_symm_apply, c.symm_apply_apply] at h1
  exact .of_isCoveredAt (f := fun x => a.symm (c x))
    (h.isHopfAt (a.symm (c x)) (by rwa [a.apply_symm_apply])) h1.isCoveredAt
    (hψ.mono fun y hy => hy.1) (hψ.mono fun y hy => hy.2)

/-- **The functions of two bundles are glued** along the middle torus. -/
private theorem IsNearTorus.exists_of_agreesAt (hA : IsNearTorus a U₀ δ S FA ψA UA)
    (hB : IsNearTorus b U₀ δ S' FB ψB UB) (hδ : 0 < δ) (c : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ ThreeSphere)
    (hFA : ∀ x, torusHeight (a x) < δ →
      FA.AgreesAt F.toMetricBundle (fun x => c.symm (a x)) x)
    (hFB : ∀ x, -δ < torusHeight (b x) →
      FB.AgreesAt F.toMetricBundle (fun x => c.symm (b x)) x) :
    ∃ (ψ : M → ℂ × ℂ) (U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]), IsHopfMap (𝓡 3) ψ ∧
      (∀ x p q, U x (p * q) = U x p * U x q) ∧
      (∀ x, (torusHeight (c x) < δ → c x ∈ S) → (-δ < torusHeight (c x) → c x ∈ S') →
        F.IsHopfAt ψ U x) ∧
      ∀ x, ((ψ x).1 = 0 ↔ (sphereMap (c x)).1 = 0) ∧ ((ψ x).2 = 0 ↔ (sphereMap (c x)).2 = 0) := by
  classical
  have hc : Continuous fun x => torusHeight (c x) := continuous_torusHeight.comp c.continuous
  let ψ (x : M) : ℂ × ℂ := if torusHeight (c x) ≤ 0 then ψA (a.symm (c x)) else ψB (b.symm (c x))
  let U (x : M) : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ] :=
    if torusHeight (c x) ≤ 0 then UA (a.symm (c x)) else UB (b.symm (c x))
  have h1 {x : M} (hx : |torusHeight (c x)| < δ) : ψA (a.symm (c x)) = ψB (b.symm (c x)) ∧
      UA (a.symm (c x)) = UB (b.symm (c x)) := by
    have h2 := hA.eq (a.symm (c x)) (by rwa [a.apply_symm_apply])
    have h3 := hB.eq (b.symm (c x)) (by rwa [b.apply_symm_apply])
    rw [a.apply_symm_apply] at h2
    rw [b.apply_symm_apply] at h3
    exact ⟨h2.1.trans h3.1.symm, h2.2.trans h3.2.symm⟩
  have hbelow {x : M} (hx : torusHeight (c x) < δ) :
      ψ x = ψA (a.symm (c x)) ∧ U x = UA (a.symm (c x)) := by
    by_cases h2 : torusHeight (c x) ≤ 0
    · exact ⟨if_pos h2, if_pos h2⟩
    · have h3 := h1 (x := x) (abs_lt.2 ⟨by linarith, hx⟩)
      exact ⟨(if_neg h2).trans h3.1.symm, (if_neg h2).trans h3.2.symm⟩
  have habove {x : M} (hx : -δ < torusHeight (c x)) :
      ψ x = ψB (b.symm (c x)) ∧ U x = UB (b.symm (c x)) := by
    by_cases h2 : torusHeight (c x) ≤ 0
    · have h3 := h1 (x := x) (abs_lt.2 ⟨hx, by linarith⟩)
      exact ⟨(if_pos h2).trans h3.1, (if_pos h2).trans h3.2⟩
    · exact ⟨if_neg h2, if_neg h2⟩
  have hor (x : M) : torusHeight (c x) < δ ∨ -δ < torusHeight (c x) := by
    by_cases h2 : torusHeight (c x) ≤ 0
    exacts [.inl (by linarith), .inr (by linarith)]
  have hnear {x : M} (hx : torusHeight (c x) < δ) : ∀ᶠ y in 𝓝 x, torusHeight (c y) < δ :=
    hc.continuousAt.eventually_lt continuousAt_const hx
  have hnear' {x : M} (hx : -δ < torusHeight (c x)) : ∀ᶠ y in 𝓝 x, -δ < torusHeight (c y) :=
    continuousAt_const.eventually_lt hc.continuousAt hx
  refine ⟨ψ, U, isHopfMap_of_eventuallyEq fun x => ?_, fun x p q => ?_, fun x hx hx' => ?_,
    fun x => ?_⟩
  · rcases hor x with h | h
    · exact ⟨_, hA.isHopfMap.comp (c.trans a.symm).isLocalDiffeomorph,
        (hnear h).mono fun y hy => (hbelow hy).1⟩
    · exact ⟨_, hB.isHopfMap.comp (c.trans b.symm).isLocalDiffeomorph,
        (hnear' h).mono fun y hy => (habove hy).1⟩
  · rcases hor x with h | h
    · rw [(hbelow h).2, hA.map_mul]
    · rw [(habove h).2, hB.map_mul]
  · rcases hor x with h | h
    · exact hA.isHopfAt_of_agreesAt c (hx h) (hFA _ (by rwa [a.apply_symm_apply]))
        ((hnear h).mono fun y hy => hbelow hy)
    · exact hB.isHopfAt_of_agreesAt c (hx' h) (hFB _ (by rwa [b.apply_symm_apply]))
        ((hnear' h).mono fun y hy => habove hy)
  · rcases hor x with h | h
    · have h2 := hA.eq_zero_iff (a.symm (c x))
      rwa [a.apply_symm_apply, ← (hbelow h).1] at h2
    · have h2 := hB.eq_zero_iff (b.symm (c x))
      rwa [b.apply_symm_apply, ← (habove h).1] at h2

/-- **A part of the bundle is replaced** by the same part of the bundle `F₀`, which is isomorphic
to it. -/
private theorem IsNearTorus.exists_isCovered [OrbifoldSpace (𝓡 3) ThreeSphere]
    (h : IsNearTorus a U₀ δ S FA ψA UA) {T₀ T' : MetricFrame (𝓡 3) ThreeSphere 3}
    {F₀ : QuaternionBundle T₀} {F' : QuaternionBundle T'} {n : ThreeSphere → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    (hn : ∀ x p q, n x (p * q) = n x p * n x q)
    (hF₀ : ∀ x, F₀.IsCoveredAt F'.toMetricBundle id n x) {O : Set ThreeSphere} (hO : IsOpen O)
    (hδ : ∀ x, |torusHeight x| < δ → x ∈ O ∧ lift x ∈ (regular : Set (Cover (𝓡 3) ThreeSphere)))
    (hFA : ∀ x, a x ∈ O → FA.AgreesAt F'.toMetricBundle a x) :
    ∃ (F₁ : QuaternionBundle TA) (R : A → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]),
      (∀ x p q, R x (p * q) = R x p * R x q) ∧ F₁.IsCovered FA.toMetricBundle (.refl A) R ∧
      (∀ x ∈ O, F₀.AgreesAt F₁.toMetricBundle a.symm x) ∧
      (∀ x, a x ∈ O → F₁.AgreesAt F₀.toMetricBundle a x) ∧
      IsNearTorus a (fun x => (U₀ x).trans (n x).symm) δ S F₁ ψA
        fun x => (UA x).trans (R x).symm := by
  have : Nonempty ThreeSphere := ⟨hopfCollar ((1, 1), 0)⟩
  obtain ⟨c, hc, hca, hc₁, hc₂⟩ := MetricBundle.exists_isCovered_of_isCoveredAt (f := a.symm)
    (F' := F₀.toMetricBundle) (F := FA.toMetricBundle) (U := n) hO a.symm.injective.injOn
    fun x hx => by
      have h1 : F'.AgreesAt FA.toMetricBundle a.symm (a (a.symm x)) :=
        .of_comp_eq (hFA (a.symm x) (by rwa [a.apply_symm_apply]))
          ((MetricBundle.AgreesAlong.refl FA.toMetricBundle).agreesAt trivial)
          (.of_forall a.symm_apply_apply)
      rw [a.apply_symm_apply] at h1
      exact h1.comp_isCoveredAt (hF₀ x)
  obtain ⟨F₁, R, hR, hR', h1⟩ := FA.exists_withFibres (η := Unit) (fun _ => F₀) (fun _ => hc₁)
    (fun _ => hn) (fun _ => hc₂) Subsingleton.pairwise
  obtain ⟨h2, h3⟩ := h1 ()
  refine ⟨F₁, R, hR, hR',
    fun x hx => (h2.agreesAt (hc ▸ hx)).congr (.of_forall fun z => (hca z).symm), fun x hx => ?_,
    h.isHopfMap, fun x p q => (R x).injective (by simp [hR, h.map_mul]), fun x hx => ?_,
    fun x hx => ⟨(h.eq x hx).1, ?_⟩, h.eq_zero_iff⟩
  · have h4 := MetricBundle.AgreesAt.of_comp_eq (f := a) (h2.agreesAt (x := a x) (hc ▸ hx))
      ((MetricBundle.AgreesAlong.refl F₀.toMetricBundle).agreesAt trivial)
      (.of_forall fun z => by rw [hca, a.apply_symm_apply]; rfl)
    rwa [hca, a.symm_apply_apply] at h4
  · exact (h.isHopfAt x hx).of_isCoveredAt (f := id) ⟨.refl A, trivial, .rfl,
      (MetricBundle.AgreesAlong.refl FA.toMetricBundle).isPositive, hR'⟩ (.of_forall fun _ => rfl)
      (.of_forall fun _ => rfl)
  · obtain ⟨h4, h5⟩ := hδ _ hx
    have h6 := h3 _ h5 (by rwa [proj_lift, hc])
    simp only [proj_lift, hca, a.symm_apply_apply] at h6
    rw [(h.eq x hx).2, h6]

variable [IsManifold (𝓡 3) ∞ M]

/-- **Bundles of functions are marked** if these have the zeros on the great circles. -/
private theorem isMarked_of_isHopfAt {d : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ ThreeSphere}
    {o : Manifold.Orientation (𝓡 3) M} (hd : o.Preserves (Manifold.sphereOrientation 3) d)
    {K V : Set ThreeSphere} (hV : V ⊆ K) (h : IsBifold (d ⁻¹' (K ∪ hopfLink)) (d ⁻¹' V))
    {φ : OpenPartialHomeomorph ThreeSphere Space} (hφ : IsGreatBall K φ) {ψ : M → ℂ × ℂ}
    {U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (hψ : IsHopfMap (𝓡 3) ψ)
    (hU : ∀ x p q, U x (p * q) = U x p * U x q) (hF : ∀ x, d x ∈ unitPart φ → F.IsHopfAt ψ U x)
    (h0 : ∀ x, ((ψ x).1 = 0 ↔ (sphereMap (d x)).1 = 0) ∧
      ((ψ x).2 = 0 ↔ (sphereMap (d x)).2 = 0)) :
    IsMarked F (d.toHomeomorph.toOpenPartialHomeomorph.trans φ) := by
  have : CompactSpace M := d.toHomeomorph.symm.compactSpace
  have : T2Space M := d.toHomeomorph.isEmbedding.t2Space
  let Φ := d.toHomeomorph.toOpenPartialHomeomorph.trans φ
  have hP (x : M) : x ∈ unitPart Φ ↔ d x ∈ unitPart φ := by simp [Φ, unitPart]
  have hi (S : Set Space) : Φ.symm '' S = d ⁻¹' (φ.symm '' S) := by
    rw [← d.symm_image_eq_preimage, image_image]
    rfl
  have hΦ : IsHopfBall o (d ⁻¹' K) Φ :=
  { contMDiffOn := hφ.contMDiffOn.comp d.contMDiff.contMDiffOn fun x hx => hx.2
    contMDiffOn_symm :=
      d.symm.contMDiff.comp_contMDiffOn (hφ.contMDiffOn_symm.mono fun v hv => hv.1)
    preservesAt := fun hv => (hd.diffeomorph_symm _).comp (hφ.preservesAt hv.1)
      (d.symm.contMDiff.mdifferentiable (by simp) _) ((hφ.contMDiffOn_symm.contMDiffAt
        (φ.open_target.mem_nhds hv.1)).mdifferentiableAt (by simp))
    closedBall_subset := fun v hv => ⟨hφ.closedBall_subset hv, trivial⟩
    disjoint := by
      rw [hi]
      exact hφ.disjoint.preimage d }
  rw [preimage_union, ← hφ.image_hopfLink, ← hi] at h
  obtain ⟨ψ', hψ', hs, hn, -⟩ := h.exists_hopfMap hΦ (preimage_mono hV)
  refine ⟨ψ', hψ', hn, exists_isHopfBy_unitPart hΦ.closedBall_subset (ψ₀ := fun x => ψ x)
    (U := fun x => U x) ⟨fun x => hU x, fun x => ?_⟩
    (hψ.comp (Manifold.isLocalDiffeomorph_subtype_val _)) hψ' hs (fun x => ?_)
    fun x => ⟨eq_zero_iff (hn.1 x), eq_zero_iff (hn.2 x)⟩⟩
  · have h1 := ((F.isIdentification_onPart
      (j := (unitPart Φ).openPartialHomeomorphSubtypeCoe ⟨x⟩) fun _ _ => rfl).agreesAlong.agreesAt
        (x := x) trivial).congr (g := Subtype.val) (.of_forall fun _ => rfl)
    exact QuaternionBundle.IsHopfAt.of_isCoveredAt (F' := F.onPart (unitPart Φ))
      (hF x ((hP x).1 x.2)) h1.isCoveredAt (.of_forall fun _ => rfl) (.of_forall fun _ => rfl)
  · have hx := (hP x).1 x.2
    exact ⟨(h0 x).1.trans (hφ.fst_eq_zero_iff hx).symm, (h0 x).2.trans (hφ.snd_eq_zero_iff hx).symm⟩

end

variable {A B N : Type} [TopologicalSpace A] [ChartedSpace Space A] [IsManifold (𝓡 3) ∞ A]
  [OrbifoldSpace (𝓡 3) A] [TopologicalSpace B] [ChartedSpace Space B] [IsManifold (𝓡 3) ∞ B]
  [OrbifoldSpace (𝓡 3) B] [TopologicalSpace N] [ChartedSpace Space N] [IsManifold (𝓡 3) ∞ N]
  [OrbifoldSpace (𝓡 3) N] [OrbifoldSpace (𝓡 3) ThreeSphere]

/-- **Halves of split webs.**  The web `K₁` lies below the torus, the web `K₂` above.  The given
bundles are isomorphic to others, halves of which make up the bundle over the union of the webs.
The other halves are those of the bundle of the Hopf link. -/
theorem exists_halves_of_isMarked {T₀ : MetricFrame (𝓡 3) ThreeSphere 3}
    {F₀ : QuaternionBundle T₀} {U₀ : ThreeSphere → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (h₀ : IsHopfSphere F₀ U₀)
    {oA : Manifold.Orientation (𝓡 3) A} {oB : Manifold.Orientation (𝓡 3) B}
    {o : Manifold.Orientation (𝓡 3) N} (a : A ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ ThreeSphere)
    (b : B ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ ThreeSphere) (d : N ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ ThreeSphere)
    (hao : oA.Preserves (Manifold.sphereOrientation 3) a)
    (hbo : oB.Preserves (Manifold.sphereOrientation 3) b)
    (hdo : o.Preserves (Manifold.sphereOrientation 3) d) {K₁ V₁ K₂ V₂ : Set ThreeSphere}
    (hA : IsBifold (a ⁻¹' (K₁ ∪ hopfLink)) (a ⁻¹' V₁))
    (hB : IsBifold (b ⁻¹' (K₂ ∪ hopfLink)) (b ⁻¹' V₂))
    (hN : IsBifold (d ⁻¹' (K₁ ∪ K₂ ∪ hopfLink)) (d ⁻¹' (V₁ ∪ V₂)))
    (hV₁ : V₁ ⊆ K₁) (hV₂ : V₂ ⊆ K₂) {δ : ℝ} (hδ : 0 < δ)
    -- the orbifolds agree below and above
    (ha : ∀ x, torusHeight (a x) < δ →
      IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) (fun x => d.symm (a x)) x)
    (ha' : ∀ x, -δ < torusHeight (a x) → IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) a x)
    (hb : ∀ x, torusHeight (b x) < δ → IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) b x)
    (hb' : ∀ x, -δ < torusHeight (b x) →
      IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) (fun x => d.symm (b x)) x)
    -- the bundles and the balls of the great circles
    {φ φ₁ φ₂ : OpenPartialHomeomorph ThreeSphere Space} (hφ : IsGreatBall (K₁ ∪ K₂) φ)
    (hφ₁ : IsGreatBall K₁ φ₁) (hφ₂ : IsGreatBall K₂ φ₂)
    (hφφ₁ : ∀ x, x ∈ unitPart φ ∨ -δ < torusHeight x → x ∈ unitPart φ₁)
    (hφφ₂ : ∀ x, x ∈ unitPart φ ∨ torusHeight x < δ → x ∈ unitPart φ₂)
    {TA : MetricFrame (𝓡 3) A 3} {FA : QuaternionBundle TA} (hTA : TA.IsOver oA)
    (hFA : IsMarked FA (a.toHomeomorph.toOpenPartialHomeomorph.trans φ₁))
    {TB : MetricFrame (𝓡 3) B 3} {FB : QuaternionBundle TB} (hTB : TB.IsOver oB)
    (hFB : IsMarked FB (b.toHomeomorph.toOpenPartialHomeomorph.trans φ₂)) :
    ∃ (FA₁ : QuaternionBundle TA) (RA : A → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) (FB₁ : QuaternionBundle TB)
      (RB : B → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) (T : MetricFrame (𝓡 3) N 3) (F : QuaternionBundle T) (ε : ℝ),
      0 < ε ∧ ε < 1 ∧
      -- isomorphic bundles
      (∀ x p q, RA x (p * q) = RA x p * RA x q) ∧ FA₁.IsCovered FA.toMetricBundle (.refl A) RA ∧
      (∀ x p q, RB x (p * q) = RB x p * RB x q) ∧ FB₁.IsCovered FB.toMetricBundle (.refl B) RB ∧
      -- halves of the Hopf link
      (∀ x, -ε < torusHeight (a x) → FA₁.AgreesAt F₀.toMetricBundle a x) ∧
      (∀ x, torusHeight (b x) < ε → FB₁.AgreesAt F₀.toMetricBundle b x) ∧
      -- halves of the new bundle
      (∀ x, torusHeight (a x) < ε → FA₁.AgreesAt F.toMetricBundle (fun x => d.symm (a x)) x) ∧
      (∀ x, -ε < torusHeight (b x) → FB₁.AgreesAt F.toMetricBundle (fun x => d.symm (b x)) x) ∧
      T.IsOver o ∧ (∀ x, torusHeight (a x) < 0 → FA.toMetricBundle.IsTwistedAt x →
        F.toMetricBundle.IsTwistedAt (d.symm (a x))) ∧
      (∀ x, 0 < torusHeight (b x) → FB.toMetricBundle.IsTwistedAt x →
        F.toMetricBundle.IsTwistedAt (d.symm (b x))) ∧
      IsMarked F (d.toHomeomorph.toOpenPartialHomeomorph.trans φ) := by
  obtain ⟨ε, hε, hεδ, hε1⟩ : ∃ ε, 0 < ε ∧ ε < δ ∧ ε < 1 := by
    obtain ⟨ε, h1, h2⟩ := exists_between (lt_min hδ one_pos)
    exact ⟨ε, h1, lt_min_iff.1 h2⟩
  have halves {FA : QuaternionBundle TA} {FB : QuaternionBundle TB}
      (hFA : ∀ x, |torusHeight x| < ε → F₀.AgreesAt FA.toMetricBundle a.symm x)
      (hFB : ∀ x, |torusHeight x| < ε → F₀.AgreesAt FB.toMetricBundle b.symm x) :=
    exists_halves_of_agreesAt h₀ a b d hao hbo hdo hA hB hN hε
      (fun x hx => ha x (by linarith)) (fun x hx => ha' x (by linarith))
      (fun x hx => hb x (by linarith)) (fun x hx => hb' x (by linarith)) hTA hFA hTB hFB
  -- the bundles of the Hopf link near the torus
  obtain ⟨FA₁, RA, ψA, UA, hRA, hRA', hFA₁, hψA, hUA, hA₁, hA₂, hA₃⟩ := hFA.exists_agreesAt h₀ hao
    hV₁ hA hφ₁ (fun x hx => hφφ₁ x (.inr (by linarith [(abs_le.1 hx).1]))) hε1 hTA
  obtain ⟨FB₁, RB, ψB, UB, hRB, hRB', hFB₁, hψB, hUB, hB₁, hB₂, hB₃⟩ := hFB.exists_agreesAt h₀ hbo
    hV₂ hB hφ₂ (fun x hx => hφφ₂ x (.inr (by linarith [(abs_le.1 hx).2]))) hε1 hTB
  obtain ⟨-, -, T', F', -, hT', -, -, h1, h2⟩ := halves hFA₁ hFB₁
  have hA' : IsNearTorus a U₀ ε (unitPart φ₁) FA₁ ψA UA := ⟨hψA, hUA, hA₁, hA₂, hA₃⟩
  have hB' : IsNearTorus b U₀ ε (unitPart φ₂) FB₁ ψB UB := ⟨hψB, hUB, hB₁, hB₂, hB₃⟩
  obtain ⟨ψ', U', hψ', hU', hψU', hψ0'⟩ :=
    hB'.exists_of_agreesAt hA' hε (Diffeomorph.refl (𝓡 3) ThreeSphere ∞) h2 h1
  obtain ⟨n, hn, hn'⟩ := exists_isCoveredAt h₀ hT' hψ' ⟨hU', fun x => hψU' x
    (fun hx => hφφ₂ x (.inr (hx.trans hεδ))) fun hx => hφφ₁ x (.inr ((neg_lt_neg hεδ).trans hx))⟩
    hψ0'
  -- the bundles of the Hopf link on the other halves
  have hr (x : ThreeSphere) (hx : |torusHeight x| < ε) :
      lift x ∈ (regular : Set (Cover (𝓡 3) ThreeSphere)) := by
    rw [h₀.isHopfOver.isHopfSpace.mem_regular_iff, proj_lift]
    exact sphereMap_ne_zero (hx.trans hε1)
  obtain ⟨FA₂, RA₂, hRA₂, hRA₂', h3, h4, hA₄⟩ := hA'.exists_isCovered hn hn'
    (isOpen_lt continuous_const continuous_torusHeight)
    (fun x hx => ⟨(abs_lt.1 hx).1, hr x hx⟩) h1
  obtain ⟨FB₂, RB₂, hRB₂, hRB₂', h5, h6, hB₄⟩ := hB'.exists_isCovered hn hn'
    (isOpen_lt continuous_torusHeight continuous_const)
    (fun x hx => ⟨(abs_lt.1 hx).2, hr x hx⟩) h2
  obtain ⟨T, F, -, -, hT, -, h7, h8, -⟩ :=
    halves (fun x hx => h3 x (abs_lt.1 hx).1) fun x hx => h5 x (abs_lt.1 hx).2
  obtain ⟨ψ, U, hψ, hU, hψU, hψ0⟩ := hA₄.exists_of_agreesAt hB₄ hε d h7 h8
  have hRA₃ : FA₂.IsCovered FA.toMetricBundle (.refl A) fun x => (RA₂ x).trans (RA x) := by
    simpa using hRA₂'.trans hRA'
  have hRB₃ : FB₂.IsCovered FB.toMetricBundle (.refl B) fun x => (RB₂ x).trans (RB x) := by
    simpa using hRB₂'.trans hRB'
  exact ⟨FA₂, _, FB₂, _, T, F, ε, hε, hε1, fun x p q => by simp [hRA₂, hRA], hRA₃,
    fun x p q => by simp [hRB₂, hRB], hRB₃, h4, h6, h7, h8, hT,
    fun x hx hx' => (h7 x (hx.trans hε)).isTwistedAt (hRA₃.isTwistedAt (x := x) trivial hx'),
    fun x hx hx' => (h8 x ((neg_lt_zero.2 hε).trans hx)).isTwistedAt
      (hRB₃.isTwistedAt (x := x) trivial hx'),
    isMarked_of_isHopfAt hdo (union_subset_union hV₁ hV₂) hN hφ hψ hU
      (fun x hx => hψU x (fun _ => hφφ₁ _ (.inl hx)) fun _ => hφφ₂ _ (.inl hx)) hψ0⟩

end FurtherProofs.WebHomology
