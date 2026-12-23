/-
Almost complex structures from fields that turn the tangent planes of a surface in `ℝ × S³`.
-/
import Canon.Lemmas.Analysis.LevelMove
import Canon.Lemmas.InstantonFloer.StructureFields
import Canon.Lemmas.InstantonFloer.SurfaceManifold
import Canon.Lemmas.InstantonFloer.TurnField
import Canon.Lemmas.FurtherProofs.SingularCobordism.Shear
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Almost complex structures from fields that turn the tangent planes

Let `S` be a surface in `ℝ × S³` that is a cylinder over a link for `t ≤ 0` and for `t ≥ 1`.  A
field of unit vectors that turns the tangent planes of `S` does not depend on the time there.
Suppose that between the two ends it has a continuous extension without zeros.  A partition of unity
gives a smooth field with the given values on `S`, which does not depend on the time on the two ends
and lies on the side of the continuous one, so that it has no zeros.  It gives an almost complex
structure.

## Main results

* `SingularInstanton.TurnsTangentPlanes.exists_smooth`: the smooth field.
* `SingularInstanton.TurnsTangentPlanes.exists_almostComplexStructure`: **the almost complex
  structure.**
-/

open scoped Quaternion ContDiff Topology Manifold
open Set Filter Matrix
open FurtherProofs.SingularCube

noncomputable section

namespace SingularInstanton

variable {S : Set (ℝ × ℍ[ℝ])} {n : ℝ × ℍ[ℝ] → Fin 3 → ℝ}

/-- Where the surface is a cylinder the time is tangent to it. -/
private theorem time_mem_tangentVectors (hS : IsSurface S) {x : ℍ[ℝ]} {T : Set ℝ}
    (hT : UniqueDiffOn ℝ T) (h : ∀ t ∈ T, (t, x) ∈ S) {t : ℝ} (ht : t ∈ T) :
    Pi.single 0 1 ∈ tangentVectors S (t, x) := by
  have hx : ‖x‖ = 1 := hS.1 _ (h t ht)
  have hx0 : x ≠ 0 := fun e => by simp [e] at hx
  obtain ⟨U, ζ, hU, hζ⟩ := hS.2 t x hx
  rw [hζ.mem_tangentVectors_iff hS (h t ht) hU]
  have h1 : surfaceDeriv ζ (t, x) (Pi.single 0 1) = deriv (fun s => ζ s x) t := by
    simp [surfaceDeriv]
  have h2 : DifferentiableAt ℝ (fun s => ζ s x) t := by
    have h3 := (hζ.2.1.contDiffAt ((isOpen_overCylinder hζ.1).mem_nhds
      (⟨hx0, by rwa [toCylinder_of_norm_eq_one hx]⟩ : (t, x) ∈ overCylinder U))).comp t
        (contDiffAt_id.prodMk contDiffAt_const)
    refine (h3.differentiableAt (by simp)).congr_of_eventuallyEq (.of_forall fun s => ?_)
    simp [hx]
  rw [h1, ← (h2.hasDerivAt.hasDerivWithinAt (s := T)).derivWithin (hT t ht)]
  have h3 : ∀ᶠ s in 𝓝[T] t, ζ s x = 0 := by
    have h4 : ∀ᶠ s in 𝓝 t, (s, x) ∈ U :=
      (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds (hζ.1.mem_nhds hU)
    filter_upwards [mem_nhdsWithin_of_mem_nhds h4, self_mem_nhdsWithin] with s hs hsT
    exact (hζ.2.2.1 s x hx hs).2 (h s hsT)
  rw [EventuallyEq.derivWithin_eq (f := fun _ => (0 : ℂ)) h3 (h3.self_of_nhdsWithin ht)]
  simp

/-- On a cylinder over a link the field does not depend on the time. -/
private theorem TurnsTangentPlanes.eq_of_cylinder {m : ℕ}
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    (hn : TurnsTangentPlanes S n) (hS : IsSurface S) {T : Set ℝ} (hT : UniqueDiffOn ℝ T)
    (hTc : IsPreconnected T) (h : ∀ t ∈ T, Prod.mk t ⁻¹' S = {x | ∃ i θ, x = toQuaternion (K i θ)})
    {t t₀ : ℝ} (ht : t ∈ T) (ht₀ : t₀ ∈ T) {x : ℍ[ℝ]} (hx : (t₀, x) ∈ S) :
    n (t, x) = n (t₀, x) := by
  obtain ⟨i, θ, rfl⟩ := (h t₀ ht₀).subset hx
  set x := toQuaternion (K i θ)
  obtain ⟨w, hw0, hw, -⟩ := exists_components_link (K := K) i θ
  have hmem : ∀ s ∈ T, (s, x) ∈ S := fun s hs => (h s hs).superset ⟨i, θ, rfl⟩
  -- the velocity of the link is a multiple of the field
  have hb : ∀ s ∈ T, w = (w ⬝ᵥ n (s, x)) • n (s, x) := fun s hs => by
    have h1 := (hn.2 _ (hmem s hs)).1
    have hu := time_mem_tangentVectors hS hT hmem hs
    have hv : vecCons 0 (n (s, x)) ∈ tangentVectors S (s, x) := by
      have h2 := (hn.2 _ (hmem s hs)).2 hu
      rwa [show (Pi.single 0 1 : Fin 4 → ℝ) = vecCons 1 0 by ext μ; fin_cases μ <;> rfl,
        turnMatrix_mulVec, dotProduct_zero, neg_zero, one_smul, map_zero,
        add_zero] at h2
    have hc : vecCons 0 w ∈ tangentVectors S (s, x) := by
      refine ⟨fun r => (s, toQuaternion (K i (θ + r))), by simp [x], ?_, .of_forall fun r =>
        (h s hs).superset ⟨i, _, rfl⟩⟩
      have h1 := HasDerivAt.comp_const_add θ 0 (f := fun s => toQuaternion (K i s))
        (by simpa using hw)
      simpa [ofComponents] using (hasDerivAt_const (0 : ℝ) s).prodMk h1
    have hi : LinearIndependent ℝ ![Pi.single 0 1, vecCons 0 (n (s, x))] := by
      refine LinearIndependent.pair_iff.2 fun a b h => ?_
      have h0 := congrFun h 0
      have h2 : b • n (s, x) = 0 := funext fun k => by simpa using congrFun h k.succ
      have h3 := congrArg (· ⬝ᵥ n (s, x)) h2
      simp at h0
      simp [h1] at h3
      exact ⟨h0, h3⟩
    obtain ⟨a, b, hab⟩ := exists_eq_add_of_mem_tangentVectors hS (hmem s hs) hu hv hi hc
    have h2 : w = b • n (s, x) := funext fun k => by simpa using congrFun hab k.succ
    rw [h2, smul_dotProduct, h1, smul_eq_mul, mul_one]
  have hsq : ∀ s ∈ T, (w ⬝ᵥ n (s, x)) ^ 2 = w ⬝ᵥ w := fun s hs => by
    have h1 := congrArg (· ⬝ᵥ w) (hb s hs)
    simp only [smul_dotProduct, smul_eq_mul] at h1
    rw [h1, dotProduct_comm (n (s, x)), sq]
  have hw1 : w ⬝ᵥ w ≠ 0 := fun h1 => hw0 (dotProduct_self_eq_zero.1 h1)
  have hc : ContinuousOn (fun s => w ⬝ᵥ n (s, x)) T := by
    have h1 : ContinuousOn (fun s => n (s, x)) T :=
      hn.1.comp (continuous_id.prodMk continuous_const).continuousOn hmem
    exact continuousOn_finsetSum _ fun k _ =>
      continuousOn_const.mul (continuousOn_pi.1 h1 k)
  have h1 := hTc.eq_of_sq_eq hc (continuousOn_const (c := w ⬝ᵥ n (t₀, x)))
    (fun s hs => (hsq s hs).trans (hsq t₀ ht₀).symm)
    (fun _ h1 => hw1 (by rw [← hsq t₀ ht₀, h1, zero_pow two_ne_zero])) ht₀ rfl
  have h2 := (hb t ht).symm.trans (hb t₀ ht₀)
  rw [show w ⬝ᵥ n (t, x) = w ⬝ᵥ n (t₀, x) from h1 ht] at h2
  exact smul_right_injective _
    (fun h3 => hw1 (by rw [← hsq t₀ ht₀, h3, zero_pow two_ne_zero])) h2

/-- Near a point where the time is tangent to the surface there is a smooth retraction to the
surface that keeps the time. -/
private theorem exists_retraction (hS : IsSurface S) {p : ℝ × ℍ[ℝ]} (hp : p ∈ S)
    (ht : Pi.single 0 1 ∈ tangentVectors S p) :
    ∃ (ρ : ℝ × ℍ[ℝ] → ℝ × ℍ[ℝ]) (O : Set (ℝ × ℍ[ℝ])), IsOpen O ∧ p ∈ O ∧ ContDiffOn ℝ ∞ ρ O ∧
      (∀ q ∈ O, ρ q ∈ S ∧ (ρ q).1 = q.1) ∧ ∀ q ∈ S ∩ O, ρ q = q := by
  obtain ⟨g, U, hU, hpU, hg, hgS, hs⟩ := hS.exists_equation hp
  have hg1 := (hg.contDiffAt (hU.mem_nhds hpU)).differentiableAt (by simp)
  let f : ℝ × ℍ[ℝ] → ℝ × ℂ × ℝ := fun q => (q.1, g q)
  have hf : ContDiffOn ℝ ∞ f U := contDiffOn_fst.prodMk hg
  have hs' : Function.Surjective (fderiv ℝ f p) := by
    obtain ⟨γ, h0, hγ, hγS⟩ := ht
    have h1 : fderiv ℝ g p (ofComponents p (Pi.single 0 1)) = 0 := by
      refine (hg1.hasFDerivAt.comp_hasDerivAt_of_eq 0 hγ h0.symm).unique
        ((hasDerivAt_const (0 : ℝ) (0 : ℂ × ℝ)).congr_of_eventuallyEq ?_)
      filter_upwards [hγS, hγ.continuousAt.tendsto.eventually (h0.symm ▸ hU.mem_nhds hpU)]
        with s hs hs'
      exact (hgS _ hs').1 hs
    rw [show fderiv ℝ f p = _ from (hasFDerivAt_fst.prodMk hg1.hasFDerivAt).fderiv]
    rintro ⟨a, z⟩
    obtain ⟨v, rfl⟩ := hs z
    refine ⟨v + (a - v.1) • ofComponents p (Pi.single 0 1), Prod.ext ?_ ?_⟩
    · simp [ofComponents]
    · exact ((fderiv ℝ g p).map_add _ _).trans (by rw [map_smul, h1, smul_zero, add_zero])
  obtain ⟨ψ, V, hV, hpV, hψ, hψf, hψp⟩ := exists_moveToLevel (n := ∞)
    (eventually_of_mem (hU.mem_nhds hpU) fun q hq => hf.contDiffAt (hU.mem_nhds hq)) (by simp) hs'
  let j : ℝ × ℍ[ℝ] → (ℝ × ℍ[ℝ]) × ℝ × ℂ × ℝ := fun q => (q, q.1, 0)
  have hj : ContDiff ℝ ∞ j := contDiff_id.prodMk (contDiff_fst.prodMk contDiff_const)
  have hjf {q : ℝ × ℍ[ℝ]} (hq : q ∈ U) (hqS : q ∈ S) : j q = (q, f q) :=
    Prod.ext rfl (Prod.ext rfl ((hgS q hq).1 hqS).symm)
  have hρ : ContDiffOn ℝ ∞ (fun q => ψ (j q)) (j ⁻¹' V) :=
    hψ.comp hj.contDiffOn (mapsTo_preimage _ _)
  obtain ⟨W, hW, hWo, hpW⟩ := eventually_nhds_iff.1 hψp
  refine ⟨fun q => ψ (j q), (j ⁻¹' V ∩ (fun q => ψ (j q)) ⁻¹' U) ∩ (U ∩ W), ?_, ?_,
    hρ.mono fun q hq => hq.1.1, fun q hq => ?_, fun q hq => ?_⟩
  · exact (hρ.continuousOn.isOpen_inter_preimage (hV.preimage hj.continuous) hU).inter
      (hU.inter hWo)
  · refine ⟨⟨?_, ?_⟩, hpU, hpW⟩
    · rwa [mem_preimage, hjf hpU hp]
    · rwa [mem_preimage, hjf hpU hp, hW p hpW]
  · have h1 : f (ψ (j q)) = (q.1, 0) := hψf _ hq.1.1
    exact ⟨(hgS _ hq.1.2).2 (congrArg Prod.snd h1), congrArg (fun y => y.1) h1⟩
  · exact (congrArg ψ (hjf hq.2.2.1 hq.1)).trans (hW q hq.2.2.2)

/-- On an end, where the surface is a cylinder, the field and a function on the sphere have a common
smooth extension. -/
private theorem TurnsTangentPlanes.exists_extension_end (hn : TurnsTangentPlanes S n)
    (hS : IsSurface S) {T : Set ℝ} (hT : UniqueDiffOn ℝ T)
    (hTS : ∀ q ∈ S, q.1 ∈ T → ∀ t ∈ T, (t, q.2) ∈ S)
    {g : ℍ[ℝ] → Fin 3 → ℝ} (hg : ContDiff ℝ ∞ g) (hgn : ∀ q ∈ S, q.1 ∈ T → n q = g q.2)
    {p : ℝ × ℍ[ℝ]} (hp : p.1 ∈ T) : ∃ (G : ℝ × ℍ[ℝ] → Fin 3 → ℝ) (O : Set (ℝ × ℍ[ℝ])),
      IsOpen O ∧ p ∈ O ∧ ContDiffOn ℝ ∞ G O ∧ (∀ q ∈ O, q ∈ S → G q = n q) ∧
        ∀ q ∈ O, q.1 ∈ T → G q = g q.2 := by
  by_cases hpS : p ∈ S
  · obtain ⟨ρ, O, hO, hpO, hρ, hρS, hρO⟩ := exists_retraction hS hpS
      (time_mem_tangentVectors hS hT (hTS p hpS hp) hp)
    obtain ⟨N, V, hV, hpV, hN, hNn⟩ := hn.exists_contDiffOn hS hpS
    refine ⟨fun q => g q.2 + (N (ρ q) - g (ρ q).2), O ∩ ρ ⁻¹' V,
      hρ.continuousOn.isOpen_inter_preimage hO hV, ⟨hpO, by rwa [mem_preimage, hρO p ⟨hpS, hpO⟩]⟩,
      ?_, fun q hq hqS => ?_, fun q hq hqT => ?_⟩
    · have h1 := hρ.mono (inter_subset_left (t := ρ ⁻¹' V))
      exact (hg.comp contDiff_snd).contDiffOn.add ((hN.comp h1 fun q hq => hq.2).sub
        (hg.comp_contDiffOn h1.snd))
    · simp only [hρO q ⟨hqS, hq.1⟩, add_sub_cancel]
      exact hNn q ⟨hqS, by simpa [hρO q ⟨hqS, hq.1⟩] using hq.2⟩
    · obtain ⟨h1, h2⟩ := hρS q hq.1
      simp only [hNn _ ⟨h1, hq.2⟩, hgn _ h1 (h2 ▸ hqT), sub_self, add_zero]
  · exact ⟨fun q => g q.2, Sᶜ, hS.isClosed.isOpen_compl, hpS, (hg.comp contDiff_snd).contDiffOn,
      fun q hq hqS => (hq hqS).elim, fun q _ _ => rfl⟩

/-- A prescribed value is a convex condition. -/
private theorem convex_imp_eq (P : Prop) (v : Fin 3 → ℝ) : Convex ℝ {y : Fin 3 → ℝ | P → y = v} :=
  fun y hy z hz a b _ _ hab h => by rw [hy h, hz h, Convex.combo_self hab]

/-- The vectors on the side of a given one are a convex set. -/
private theorem convex_dotProduct_pos (v : Fin 3 → ℝ) :
    Convex ℝ {y : Fin 3 → ℝ | 0 < y ⬝ᵥ v} :=
  convex_halfSpace_gt ⟨fun y z => add_dotProduct y z v, fun r y => smul_dotProduct r y v⟩ 0

/-- The side of a continuous field is an open condition. -/
private theorem isOpen_dotProduct_pos {X : Type*} [TopologicalSpace X] {O : Set X} (hO : IsOpen O)
    {f g : X → Fin 3 → ℝ} (hf : ContinuousOn f O) (hg : ContinuousOn g O) :
    IsOpen (O ∩ {x | 0 < f x ⬝ᵥ g x}) :=
  (continuousOn_finsetSum _ fun k _ => (continuousOn_pi.1 hf k).mul
    (continuousOn_pi.1 hg k)).isOpen_inter_preimage hO isOpen_Ioi

/-- The field of the surface at a time extends smoothly to the quaternions, on the side of a given
continuous extension. -/
private theorem TurnsTangentPlanes.exists_slice (hn : TurnsTangentPlanes S n) (hS : IsSurface S)
    (e : ℝ) {R : ℍ[ℝ] → Fin 3 → ℝ} (hR : Continuous R) (hR0 : ∀ x, R x ≠ 0)
    (hRn : ∀ x, (e, x) ∈ S → R x = n (e, x)) : ∃ g : ℍ[ℝ] → Fin 3 → ℝ, ContDiff ℝ ∞ g ∧
      (∀ x, (e, x) ∈ S → g x = n (e, x)) ∧ ∀ x, 0 < g x ⬝ᵥ R x := by
  suffices h : ∃ g : C^(⊤ : ℕ∞)⟮𝓘(ℝ, ℍ[ℝ]), ℍ[ℝ]; 𝓘(ℝ, Fin 3 → ℝ), Fin 3 → ℝ⟯,
      ∀ x, g x ∈ {y : Fin 3 → ℝ | ((e, x) ∈ S → y = n (e, x)) ∧ 0 < y ⬝ᵥ R x} by
    obtain ⟨g, hg⟩ := h
    exact ⟨g, g.contMDiff.contDiff, fun x => (hg x).1, fun x => (hg x).2⟩
  refine exists_contMDiffMap_forall_mem_convex_of_local 𝓘(ℝ, ℍ[ℝ])
    (fun x => (convex_imp_eq _ _).inter (convex_dotProduct_pos _)) fun x => ?_
  have hj : ContDiff ℝ ∞ fun y : ℍ[ℝ] => (e, y) := contDiff_const.prodMk contDiff_id
  by_cases hx : (e, x) ∈ S
  · obtain ⟨N, V, hV, hxV, hN, hNn⟩ := hn.exists_contDiffOn hS hx
    have h1 : ContDiffOn ℝ ∞ (fun y => N (e, y)) ((fun y => (e, y)) ⁻¹' V) :=
      hN.comp hj.contDiffOn (mapsTo_preimage _ _)
    have h2 := isOpen_dotProduct_pos (hV.preimage hj.continuous) h1.continuousOn hR.continuousOn
    refine ⟨_, h2.mem_nhds ⟨hxV, ?_⟩, _, (h1.mono inter_subset_left).contMDiffOn, fun y hy =>
      ⟨fun h => hNn _ ⟨h, hy.1⟩, hy.2⟩⟩
    show 0 < N (e, x) ⬝ᵥ R x
    rw [hNn _ ⟨hx, hxV⟩, hRn x hx, (hn.2 _ hx).1]
    exact one_pos
  · have h2 := isOpen_dotProduct_pos (hS.isClosed.isOpen_compl.preimage hj.continuous)
      (continuousOn_const (c := R x)) hR.continuousOn
    exact ⟨_, h2.mem_nhds ⟨hx, dotProduct_self_star_pos_iff.2 (hR0 x)⟩, fun _ => R x,
      contMDiffOn_const, fun y hy => ⟨fun h => (hy.1 h).elim, hy.2⟩⟩

variable {m₁ m₀ : ℕ} {K₁ : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m₁}
  {K₀ : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m₀}

/-- **Smooth extension to the cobordism.**  A field that turns the tangent planes of the surface of
a cobordism, and which has a continuous extension without zeros between the two ends, is the
restriction of a smooth field without zeros which does not depend on the time on the two ends. -/
theorem TurnsTangentPlanes.exists_smooth (hn : TurnsTangentPlanes S n) (hS : IsSurface S)
    (hends : HoldsAtEnds (fun t => Prod.mk t ⁻¹' S) (· = {x | ∃ i θ, x = toQuaternion (K₁ i θ)})
      (· = {x | ∃ i θ, x = toQuaternion (K₀ i θ)})) {R : ℝ × ℍ[ℝ] → Fin 3 → ℝ} (hR : Continuous R)
    (hR0 : ∀ p, R p ≠ 0) (hRn : ∀ p ∈ S, p.1 ∈ Icc (0 : ℝ) 1 → R p = n p) :
    ∃ G : ℝ × ℍ[ℝ] → Fin 3 → ℝ, ContDiff ℝ ∞ G ∧ (∀ p, G p ≠ 0) ∧ (∀ p ∈ S, G p = n p) ∧
      (∀ t ≤ 0, ∀ x, G (t, x) = G (0, x)) ∧ ∀ t, 1 ≤ t → ∀ x, G (t, x) = G (1, x) := by
  -- the functions on the two ends
  have hj (e : ℝ) : Continuous fun x : ℍ[ℝ] => (e, x) := continuous_const.prodMk continuous_id
  obtain ⟨g₁, hg₁, hgn₁, hgR₁⟩ := hn.exists_slice hS 0 (hR.comp (hj 0)) (fun x => hR0 _)
    fun x hx => hRn _ hx (by simp)
  obtain ⟨g₀, hg₀, hgn₀, hgR₀⟩ := hn.exists_slice hS 1 (hR.comp (hj 1)) (fun x => hR0 _)
    fun x hx => hRn _ hx (by simp)
  have hs₁ : ∀ q ∈ S, q.1 ∈ Iic (0 : ℝ) → ∀ t ∈ Iic (0 : ℝ), (t, q.2) ∈ S := fun q hq hqT t ht =>
    ((hends.1 t ht).trans (hends.1 q.1 hqT).symm).superset hq
  have hs₀ : ∀ q ∈ S, q.1 ∈ Ici (1 : ℝ) → ∀ t ∈ Ici (1 : ℝ), (t, q.2) ∈ S := fun q hq hqT t ht =>
    ((hends.2 t ht).trans (hends.2 q.1 hqT).symm).superset hq
  have hn₁ : ∀ q ∈ S, q.1 ∈ Iic (0 : ℝ) → n q = g₁ q.2 := fun q hq hqT => by
    have h0 := hs₁ q hq hqT 0 self_mem_Iic
    rw [hgn₁ _ h0]
    exact hn.eq_of_cylinder hS (uniqueDiffOn_Iic 0) isPreconnected_Iic hends.1 hqT self_mem_Iic h0
  have hn₀ : ∀ q ∈ S, q.1 ∈ Ici (1 : ℝ) → n q = g₀ q.2 := fun q hq hqT => by
    have h0 := hs₀ q hq hqT 1 self_mem_Ici
    rw [hgn₀ _ h0]
    exact hn.eq_of_cylinder hS (uniqueDiffOn_Ici 1) isPreconnected_Ici hends.2 hqT self_mem_Ici h0
  let P : ℝ × ℍ[ℝ] → Fin 3 → ℝ := fun q => R (max 0 (min 1 q.1), q.2)
  have hP : Continuous P := hR.comp (by fun_prop)
  suffices h : ∃ G : C^(⊤ : ℕ∞)⟮𝓘(ℝ, ℝ × ℍ[ℝ]), ℝ × ℍ[ℝ]; 𝓘(ℝ, Fin 3 → ℝ), Fin 3 → ℝ⟯,
      ∀ q, G q ∈ ({y : Fin 3 → ℝ | q ∈ S → y = n q} ∩ {y | q.1 ≤ 0 → y = g₁ q.2}) ∩
        ({y | 1 ≤ q.1 → y = g₀ q.2} ∩ {y | 0 < y ⬝ᵥ P q}) by
    obtain ⟨G, hG⟩ := h
    refine ⟨G, G.contMDiff.contDiff, fun p h0 => ?_, fun p => (hG p).1.1, fun t ht x => ?_,
      fun t ht x => ?_⟩
    · have h1 := (hG p).2.2
      rw [h0] at h1
      simp at h1
    · rw [(hG (t, x)).1.2 ht, (hG (0, x)).1.2 le_rfl]
    · rw [(hG (t, x)).2.1 ht, (hG (1, x)).2.1 le_rfl]
  refine exists_contMDiffMap_forall_mem_convex_of_local 𝓘(ℝ, ℝ × ℍ[ℝ])
    (fun q => ((convex_imp_eq _ _).inter (convex_imp_eq _ _)).inter
      ((convex_imp_eq _ _).inter (convex_dotProduct_pos _))) fun p => ?_
  rcases le_or_gt p.1 0 with h0 | h0
  · obtain ⟨G, O, hO, hpO, hG, hGn, hGT⟩ := hn.exists_extension_end hS (uniqueDiffOn_Iic 0) hs₁ hg₁
      hn₁ h0
    have hO' : IsOpen (O ∩ {q | q.1 < 1}) := hO.inter (isOpen_lt continuous_fst continuous_const)
    have h2 := isOpen_dotProduct_pos hO' (hG.continuousOn.mono inter_subset_left) hP.continuousOn
    refine ⟨_, h2.mem_nhds ⟨⟨hpO, h0.trans_lt one_pos⟩, ?_⟩, G,
      (hG.mono fun q hq => hq.1.1).contMDiffOn, fun q hq => ⟨⟨hGn q hq.1.1, hGT q hq.1.1⟩,
        fun h => (not_le.2 hq.1.2 h).elim, hq.2⟩⟩
    show 0 < G p ⬝ᵥ P p
    rw [hGT p hpO h0]
    simpa [P, min_eq_right (h0.trans zero_le_one), max_eq_left h0] using hgR₁ p.2
  rcases le_or_gt 1 p.1 with h1 | h1
  · obtain ⟨G, O, hO, hpO, hG, hGn, hGT⟩ := hn.exists_extension_end hS (uniqueDiffOn_Ici 1) hs₀ hg₀
      hn₀ h1
    have hO' : IsOpen (O ∩ {q | 0 < q.1}) := hO.inter (isOpen_lt continuous_const continuous_fst)
    have h2 := isOpen_dotProduct_pos hO' (hG.continuousOn.mono inter_subset_left) hP.continuousOn
    refine ⟨_, h2.mem_nhds ⟨⟨hpO, h0⟩, ?_⟩, G,
      (hG.mono fun q hq => hq.1.1).contMDiffOn, fun q hq => ⟨⟨hGn q hq.1.1,
        fun h => (not_le.2 hq.1.2 h).elim⟩, hGT q hq.1.1, hq.2⟩⟩
    show 0 < G p ⬝ᵥ P p
    rw [hGT p hpO h1]
    simpa [P, min_eq_left h1] using hgR₀ p.2
  have hI : IsOpen {q : ℝ × ℍ[ℝ] | 0 < q.1 ∧ q.1 < 1} :=
    (isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_fst continuous_const)
  have hPp : P p = R p := by
    simp only [P, min_eq_right h1.le, max_eq_right h0.le]
  by_cases hp : p ∈ S
  · obtain ⟨N, V, hV, hpV, hN, hNn⟩ := hn.exists_contDiffOn hS hp
    have h2 := isOpen_dotProduct_pos (hV.inter hI) (hN.continuousOn.mono inter_subset_left)
      hP.continuousOn
    refine ⟨_, h2.mem_nhds ⟨⟨hpV, h0, h1⟩, ?_⟩, N, (hN.mono fun q hq => hq.1.1).contMDiffOn,
      fun q hq => ⟨⟨fun h => hNn q ⟨h, hq.1.1⟩, fun h => (not_le.2 hq.1.2.1 h).elim⟩,
        fun h => (not_le.2 hq.1.2.2 h).elim, hq.2⟩⟩
    show 0 < N p ⬝ᵥ P p
    rw [hNn p ⟨hp, hpV⟩, hPp, hRn p hp ⟨h0.le, h1.le⟩, (hn.2 p hp).1]
    exact one_pos
  · have h2 := isOpen_dotProduct_pos (hS.isClosed.isOpen_compl.inter hI)
      (continuousOn_const (c := R p)) hP.continuousOn
    refine ⟨_, h2.mem_nhds ⟨⟨hp, h0, h1⟩, ?_⟩, fun _ => R p, contMDiffOn_const,
      fun q hq => ⟨⟨fun h => (hq.1.1 h).elim, fun h => (not_le.2 hq.1.2.1 h).elim⟩,
        fun h => (not_le.2 hq.1.2.2 h).elim, hq.2⟩⟩
    show 0 < R p ⬝ᵥ P p
    rw [hPp]
    exact dotProduct_self_star_pos_iff.2 (hR0 p)

/-- **Almost complex structures from fields:** a field that turns the tangent planes of the surface
of a cobordism, and which has a continuous extension without zeros between the two ends, comes from
an almost complex structure. -/
theorem TurnsTangentPlanes.exists_almostComplexStructure (hn : TurnsTangentPlanes S n)
    (hS : IsSurface S) (hends : HoldsAtEnds (fun t => Prod.mk t ⁻¹' S)
      (· = {x | ∃ i θ, x = toQuaternion (K₁ i θ)}) (· = {x | ∃ i θ, x = toQuaternion (K₀ i θ)}))
    {R : ℝ × ℍ[ℝ] → Fin 3 → ℝ} (hR : Continuous R)
    (hR0 : ∀ p, R p ≠ 0) (hRn : ∀ p ∈ S, p.1 ∈ Icc (0 : ℝ) 1 → R p = n p) :
    ∃ (J₁ : TangentField K₁) (J₀ : TangentField K₀), Nonempty (AlmostComplexStructure S J₁ J₀) := by
  obtain ⟨G, hG, hG0, hGn, hG₁, hG₀⟩ := hn.exists_smooth hS hends hR hR0 hRn
  have hpos (p : ℝ × ℍ[ℝ]) : 0 < G p ⬝ᵥ G p := dotProduct_self_star_pos_iff.2 (hG0 p)
  let u : ℝ × ℍ[ℝ] → Fin 3 → ℝ := fun p => (Real.sqrt (G p ⬝ᵥ G p))⁻¹ • G p
  have hu (p : ℝ × ℍ[ℝ]) : u p ⬝ᵥ u p = 1 := by
    simp only [u, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt (hpos p).le, inv_mul_cancel₀ (hpos p).ne']
  have huS : ∀ p ∈ S, u p = n p := fun p hp => by
    simp only [u, hGn p hp, (hn.2 p hp).1, Real.sqrt_one, inv_one, one_smul]
  have hus (k : Fin 3) : ContDiff ℝ ∞ fun p => u p k := by
    have h1 : ContDiff ℝ ∞ fun p => G p ⬝ᵥ G p :=
      ContDiff.sum fun k _ => (contDiff_pi.1 hG k).mul (contDiff_pi.1 hG k)
    exact ((h1.sqrt fun p => (hpos p).ne').inv fun p => (Real.sqrt_pos.2 (hpos p)).ne').mul
      (contDiff_pi.1 hG k)
  have hJ : IsAlmostComplex S fun t x => turnMatrix (u (t, x)) := by
    refine isAlmostComplex_iff.2 ⟨hS, fun μ ν => ?_, fun t x _ =>
      ⟨turnMatrix_mul_self (hu _), isPositive_turnMatrix (hu _)⟩, fun p hp => ?_⟩
    · have h (k : Fin 3) : ContDiffOn ℝ ∞ (fun p : ℝ × ℍ[ℝ] => u (p.1, ‖p.2‖⁻¹ • p.2) k)
          {p | p.2 ≠ 0} := (hus k).comp_contDiffOn contDiffOn_toCylinder
      fin_cases μ <;> fin_cases ν <;> simp only [turnMatrix] <;>
        first
          | exact contDiffOn_const
          | exact h _
          | exact (h _).neg
    · simpa only [Prod.mk.eta, huS p hp] using (hn.2 p hp).2
  obtain ⟨J₁, J₀, j, -⟩ := exists_almostComplexStructure_iff.2 ⟨hJ, hends,
    fun t ht x _ => by simp only [u, hG₁ t ht x], fun t ht x _ => by simp only [u, hG₀ t ht x]⟩
  exact ⟨J₁, J₀, ⟨j⟩⟩

end SingularInstanton
