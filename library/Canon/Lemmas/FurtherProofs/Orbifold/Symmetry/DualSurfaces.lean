/-
Automorphisms of bundles which are dual to surfaces.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Timed
import Canon.Lemmas.FurtherProofs.Orbifold.Join.CollarSection
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.InnerLines
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.RotationLift

/-!
# Automorphisms which are dual to surfaces

An automorphism of a bundle of quaternion algebras is dual to a surface if it is conjugation with a
section of length one whose sign changes at the surface.  All automorphisms which are gauge
transformations off some surfaces are products of these automorphisms and of gauge transformations.

## Main definition

* `FurtherProofs.Orbifold.QuaternionBundle.IsDualTo`: automorphisms which are dual to the middle
  of a collar.

## Main results

* `FurtherProofs.Orbifold.Join.isDualTo_of_eq_collarRotor`: full turns.
* `FurtherProofs.Orbifold.IsDivision.innerOver_le`: these automorphisms are generators.
-/

open scoped Manifold Quaternion Topology
open Set Function

noncomputable section

namespace FurtherProofs.Orbifold

/-- Automorphisms of the quaternions commute with conjugation. -/
private theorem apply_conj {M : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (hM : ∀ p q, M (p * q) = M p * M q) {v : ℍ[ℝ]}
    (hv : v ≠ 0) (q : ℍ[ℝ]) : M (v * q * v⁻¹) = M v * M q * (M v)⁻¹ := by
  rw [eq_mul_inv_iff_mul_eq₀ (by simpa using hv), ← hM, inv_mul_cancel_right₀ hv, hM]

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {Y : Type*} [TopologicalSpace Y]
  [OrbifoldSpace I Y] {S : Type*} [TopologicalSpace S] {n : ℕ} {T : MetricFrame I Y n}

open scoped Classical in
/-- The automorphism `U` is **dual to the middle of the collar** `w`: it is conjugation with a
section of length one, whose sign changes at the middle. -/
def QuaternionBundle.IsDualTo (F : QuaternionBundle T) (w : OpenPartialHomeomorph (ℝ × S) Y)
    (U : Y → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) : Prop :=
  ∃ v : Y → ℍ[ℝ], (∀ y, ‖v y‖ = 1 ∧ ∀ q, U y q = v y * q * (v y)⁻¹) ∧
    (∀ y, (∀ s, w (0, s) ≠ y) → F.IsSmoothAt v y) ∧
    ∀ s, F.IsSmoothAt (fun y => if 0 < (w.symm y).1 then -v y else v y) (w (0, s))

variable {F : QuaternionBundle T}

private theorem isSmoothAt_neg {v : Y → ℍ[ℝ]} {y : Y} (hv : F.IsSmoothAt v y) :
    F.IsSmoothAt (fun x => -v x) y := by
  have h1 : IsSmoothFunctionAt I (fun _ : Y => (-1 : ℝ)) y := contMDiffAt_const
  exact (MetricBundle.IsSmoothAt.smul h1 hv).congr_of_eventuallyEq (.of_forall fun x => by simp)

variable [I.Boundaryless] {κ : Type*} {C : κ → Set Y} {σ : κ → Y → ℝ}
  {D : κ → Y → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {w : κ → Y → ℍ[ℝ]}

open scoped Classical in
/-- An automorphism is conjugation with a section whose sign changes at some of the surfaces `C k`.
Then it is a product of a gauge transformation and of automorphisms `D k`. -/
private theorem mem_of_isSmoothAt {G : Subgroup (Y → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])}
    (hG : F.innerAutomorphisms ≤ G) (hC : Pairwise (onFun Disjoint C)) (hD : ∀ k, D k ∈ G)
    (hw : ∀ k y q, D k y q = w k y * q * (w k y)⁻¹) (hw0 : ∀ k y, ‖w k y‖ = 1)
    (hw1 : ∀ k, ∀ y ∉ C k, F.IsSmoothAt (w k) y)
    (hw2 : ∀ k, ∀ y ∈ C k, F.IsSmoothAt (fun x => if 0 < σ k x then -w k x else w k x) y)
    (s : Finset κ) {U : Y → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {v : Y → ℍ[ℝ]}
    (hv : ∀ y q, U y q = v y * q * (v y)⁻¹) (hv0 : ∀ y, ‖v y‖ = 1)
    (hv1 : ∀ y, (∀ k ∈ s, y ∉ C k) → F.IsSmoothAt v y)
    (hv2 : ∀ k ∈ s, ∀ y ∈ C k, F.IsSmoothAt (fun x => if 0 < σ k x then -v x else v x) y) :
    U ∈ G := by
  induction s using Finset.induction_on generalizing U v with
  | empty => exact hG ⟨v, ⟨MetricBundle.isSmooth_iff.2 fun y => hv1 y (by simp), hv0⟩, hv⟩
  | insert k s hk ih =>
    refine (mul_mem_cancel_right (hD k)).1 (ih (v := v * w k) (fun y q => ?_) (fun y => ?_)
      (fun y hy => ?_) fun l hl y hy => ?_)
    · show U y (D k y q) = _
      simp [hw, hv, mul_assoc]
    · simp [hv0, hw0]
    · by_cases hy' : y ∈ C k
      · refine (QuaternionBundle.isSmoothAt_mul (hv2 k (by simp) y hy')
          (hw2 k y hy')).congr_of_eventuallyEq (.of_forall fun x => ?_)
        by_cases hx : 0 < σ k x <;> simp [hx]
      · exact QuaternionBundle.isSmoothAt_mul (hv1 y (by simpa [hy'] using hy)) (hw1 k y hy')
    · have h1 : y ∉ C k := disjoint_left.1 (hC (ne_of_mem_of_not_mem hl hk)) hy
      refine (QuaternionBundle.isSmoothAt_mul (hv2 l (by simp [hl]) y hy)
        (hw1 k y h1)).congr_of_eventuallyEq (.of_forall fun x => ?_)
      by_cases hx : 0 < σ l x <;> simp [hx]

omit [I.Boundaryless] in
/-- Two sections which give the same automorphism over one side of a collar agree up to one sign. -/
private theorem eq_or_eq_neg [PreconnectedSpace S] {c : OpenPartialHomeomorph (ℝ × S) Y}
    (hc : c.source = univ) {A : Set ℝ} (hA : IsPreconnected A) {U : Y → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    {v v' : Y → ℍ[ℝ]} (hv : ∀ t ∈ A, ∀ s, F.IsSmoothAt v (c (t, s)) ∧ ‖v (c (t, s))‖ = 1 ∧
      ∀ q, U (c (t, s)) q = v (c (t, s)) * q * (v (c (t, s)))⁻¹)
    (hv' : ∀ t ∈ A, ∀ s, F.IsSmoothAt v' (c (t, s)) ∧ ‖v' (c (t, s))‖ = 1 ∧
      ∀ q, U (c (t, s)) q = v' (c (t, s)) * q * (v' (c (t, s)))⁻¹) :
    (∀ t ∈ A, ∀ s, v (c (t, s)) = v' (c (t, s))) ∨ ∀ t ∈ A, ∀ s, v (c (t, s)) = -v' (c (t, s)) := by
  have h1 (t) (ht : t ∈ A) (s) : v (c (t, s)) = v' (c (t, s)) ∨ v (c (t, s)) = -v' (c (t, s)) :=
    PropertyP.eq_or_eq_neg_of_forall_conj (hv t ht s).2.1 (hv' t ht s).2.1 fun q => by
      rw [← (hv t ht s).2.2, (hv' t ht s).2.2]
  have h2 {a : ℍ[ℝ]} (ha : ‖a‖ = 1) : ‖a + a‖ = 2 := by
    rw [← two_smul ℝ, norm_smul, ha, Real.norm_two, mul_one]
  have h3 : ContinuousOn (fun p => ‖v (c p) + v' (c p)‖) (A ×ˢ univ) := fun p hp =>
    (((hv p.1 hp.1 p.2).1.add (hv' p.1 hp.1 p.2).1).continuousAt_norm.comp
      (c.continuousAt (hc ▸ mem_univ p))).continuousWithinAt
  have h4 : MapsTo (fun p => ‖v (c p) + v' (c p)‖) (A ×ˢ univ) {0, 2} := fun p hp => by
    rcases h1 p.1 hp.1 p.2 with h4 | h4
    exacts [.inr ((congrArg (‖· + v' (c p)‖) h4).trans (h2 (hv' p.1 hp.1 p.2).2.1)),
      .inl ((congrArg (‖· + v' (c p)‖) h4).trans (by simp))]
  by_cases h : ∃ t ∈ A, ∃ s, v (c (t, s)) = v' (c (t, s))
  · obtain ⟨t₀, ht₀, s₀, h5⟩ := h
    refine .inl fun t ht s => (h1 t ht s).resolve_right fun h6 => ?_
    have h7 := (hA.prod isPreconnected_univ).constant_of_mapsTo (toFinite _).isDiscrete h3 h4
      (mk_mem_prod ht₀ (mem_univ s₀)) (mk_mem_prod ht (mem_univ s))
    simp only [h5, h6, h2 (hv' t₀ ht₀ s₀).2.1, neg_add_cancel, norm_zero] at h7
    norm_num at h7
  · exact .inr fun t ht s => (h1 t ht s).resolve_left fun h5 => h ⟨t, ht, s, h5⟩

end

open SliceType

variable {𝒮 : Type*} [SliceType 𝒮] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  [J.Boundaryless] {S Y : Type} [TopologicalSpace S] [OrbifoldSpace J S] [TopologicalSpace Y]
  [OrbifoldSpace (𝓡 3) Y] {T : MetricFrame (𝓡 3) Y 3} {TS : MetricFrame J S 2}
  {F : QuaternionBundle T} {G : QuaternionBundle TS} {w : OpenPartialHomeomorph (ℝ × S) Y}

/-- **Full turns across a collar** are dual to its middle. -/
theorem Join.isDualTo_of_eq_collarRotor [T2Space Y] [CompactSpace S] (hs : w.source = univ)
    (hw : G.cylinder.AgreesAlong F.toMetricBundle w) {ξ : S → ℍ[ℝ]} (hξ : G.IsSmooth ξ)
    (h1 : ∀ s, ‖ξ s‖ = 1 ∧ (ξ s).re = 0) {U : Y → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    (hU : ∀ y q, U y q = collarRotor w ξ y * q * (collarRotor w ξ y)⁻¹) : F.IsDualTo w U := by
  classical
  let v (y : Y) : ℍ[ℝ] := if y ∈ w.target ∧ 0 < (w.symm y).1 then -collarRotor w ξ y else
    collarRotor w ξ y
  have hc {y : Y} (hy : y ∈ w.target) := isSmoothAt_collarRotor hw hξ hy
  refine ⟨v, fun y => ?_, fun y hy => ?_, fun s => ?_⟩
  · by_cases hy : y ∈ w.target ∧ 0 < (w.symm y).1
    · rw [show v y = _ from if_pos hy]
      exact ⟨by simp [norm_collarRotor h1], fun q => by simp [hU]⟩
    · rw [show v y = _ from if_neg hy]
      exact ⟨norm_collarRotor h1 y, hU y⟩
  · have hK : IsClosed (w '' Icc (-1) 1 ×ˢ univ) :=
      ((isCompact_Icc.prod isCompact_univ).image_of_continuousOn
        (w.continuousOn.mono (hs ▸ subset_univ _))).isClosed
    by_cases hy' : y ∈ w.target
    · have h2 : (w.symm y).1 ≠ 0 := fun h2 => hy (w.symm y).2 (h2 ▸ w.right_inv hy')
      rcases h2.lt_or_gt with h2 | h2
      · refine (hc hy').congr_of_eventuallyEq ?_
        filter_upwards [(w.symm.isOpen_inter_preimage (isOpen_Iio.preimage continuous_fst)).mem_nhds
          ⟨hy', h2⟩] with z hz using if_neg fun h3 => h3.2.not_gt hz.2
      · refine (isSmoothAt_neg (hc hy')).congr_of_eventuallyEq ?_
        filter_upwards [(w.symm.isOpen_inter_preimage (isOpen_Ioi.preimage continuous_fst)).mem_nhds
          ⟨hy', h2⟩] with z hz using if_pos hz
    · refine (QuaternionBundle.isSmooth_one.isSmoothAt y).congr_of_eventuallyEq ?_
      filter_upwards [hK.isOpen_compl.mem_nhds fun h2 => hy' (by
        obtain ⟨p, -, rfl⟩ := h2
        exact w.map_source (hs ▸ mem_univ p))] with z hz
      by_cases hz' : z ∈ w.target
      · obtain ⟨p, hp, rfl⟩ := w.image_source_eq_target ▸ hz'
        rcases lt_abs.1 (lt_of_not_ge fun h2 => hz ⟨p, ⟨abs_le.1 h2, mem_univ _⟩, rfl⟩) with h2 | h2
        · simp [v, hz', hp, collarRotor_eq_neg_one hp h2.le, one_pos.trans h2]
        · simp [v, hz', hp, collarRotor_eq_one hp (by linarith), (by linarith : ¬0 < p.1)]
      · exact (if_neg fun h2 => hz' h2.1).trans (if_neg hz')
  · have h2 := hs ▸ mem_univ ((0 : ℝ), s)
    refine (hc (w.map_source h2)).congr_of_eventuallyEq ?_
    filter_upwards [w.open_target.mem_nhds (w.map_source h2)] with y hy
    by_cases h3 : 0 < (w.symm y).1 <;> simp [v, hy, h3]

variable {ι κ : Type} {N : ι → 𝒮} {y : ∀ i, (datum (N i)).Slice → Y}
  {m : ∀ i, (datum (N i)).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {u : κ → OpenPartialHomeomorph (ℝ × S) Y}
  {D : κ → Y → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}

/-- The section near the middle of a collar which is the given one on its first side. -/
private theorem exists_section {K : Type*} [TopologicalSpace K] [OrbifoldSpace (𝓡 3) K]
    {TK : MetricFrame (𝓡 3) K 3} {FK : QuaternionBundle TK} [CompactSpace K] [T2Space Y]
    [PreconnectedSpace S] (hs : w.source = univ) (hw : G.cylinder.AgreesAlong F.toMetricBundle w)
    {j : OpenPartialHomeomorph K Y} (hj : j.source = univ) {M : K → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    (hjM : FK.IsCovered F.toMetricBundle j M) (hM : ∀ x p q, M x (p * q) = M x p * M x q)
    {A : K → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (hA : A ∈ FK.automorphisms) {v : K → ℍ[ℝ]}
    (hv : ∀ x, j x ∈ w.target → (w.symm (j x)).1 ≠ 0 →
      FK.IsSmoothAt v x ∧ ‖v x‖ = 1 ∧ ∀ q, A x q = v x * q * (v x)⁻¹) :
    ∃ v' : K → ℍ[ℝ], (∀ x, j x ∈ w.target →
      FK.IsSmoothAt v' x ∧ ‖v' x‖ = 1 ∧ ∀ q, A x q = v' x * q * (v' x)⁻¹) ∧
      (∀ x, j x ∈ w.target → (w.symm (j x)).1 < 0 → v x = v' x) ∧
        ((∀ x, j x ∈ w.target → 0 < (w.symm (j x)).1 → v x = v' x) ∨
          ∀ x, j x ∈ w.target → 0 < (w.symm (j x)).1 → v x = -v' x) := by
  have hwc : Continuous w := continuousOn_univ.1 (hs ▸ w.continuousOn)
  have hjc : IsClopen j.target := ⟨by
    rw [← j.image_source_eq_target, hj]
    exact (isCompact_univ.image_of_continuousOn (hj ▸ j.continuousOn)).isClosed, j.open_target⟩
  rcases isClopen_iff.1 (hjc.preimage hwc) with h1 | h1
  · have h2 (x : K) : j x ∉ w.target := fun h2 => by
      refine h1.le (show w (w.symm (j x)) ∈ j.target from ?_)
      rw [w.right_inv h2]
      exact j.map_source (hj ▸ mem_univ x)
    exact ⟨v, fun x hx => (h2 x hx).elim, fun x hx => (h2 x hx).elim,
      .inl fun x hx => (h2 x hx).elim⟩
  set c := w.trans j.symm
  have hc : c.source = univ := eq_univ_of_forall fun p =>
    ⟨hs.ge (mem_univ p), h1.ge (mem_univ p)⟩
  have hcj (p : ℝ × S) : j (c p) = w p := j.right_inv (h1.ge (mem_univ p))
  have hcx {x : K} (hx : j x ∈ w.target) : c (w.symm (j x)) = x := by
    show j.symm (w (w.symm (j x))) = x
    rw [w.right_inv hx, j.left_inv (hj ▸ mem_univ x)]
  have hcM := hw.isCovered.trans hjM.symm
  have hw' (p : ℝ × S) : w.symm (w p) = p := w.left_inv (hs ▸ mem_univ p)
  have hwt (p : ℝ × S) : w p ∈ w.target := w.map_source (hs ▸ mem_univ p)
  have hvc {p : ℝ × S} (hp : p.1 ≠ 0) :=
    hv (c p) (hcj p ▸ hwt p) (by rwa [hcj, hw'])
  have hMs (x : K) (p q : ℍ[ℝ]) : (M x).symm (p * q) = (M x).symm p * (M x).symm q :=
    (M x).injective (by simp [hM])
  have h2 : A ∈ FK.innerOver (c '' univ ×ˢ univ) := by
    have h2 (s : S) := hvc (p := (-1, s)) (by norm_num)
    refine QuaternionBundle.mem_innerOver_image (F' := G) (t := -1) hcM
      (fun p q q' => hMs _ q q') hA isOpen_univ ordConnected_univ isOpen_univ
        (fun p _ => hc.ge (mem_univ p)) (mem_univ _) (v := fun s => M (c (-1, s)) (v (c (-1, s))))
          fun s _ => ⟨?_, ?_, fun q => ?_⟩
    · exact (MetricBundle.isSmooth_slice_of_isSmoothAt (F := G.toMetricBundle)
        (f := fun p => M (c p) (v (c p))) fun s =>
          hcM.isFibreMap.isSmoothAt (hc.ge (mem_univ _)) (h2 s).1).isSmoothAt s
    · rw [LinearIsometryEquiv.norm_map, (h2 s).2.1]
    · show M (c (-1, s)) (A (c (-1, s)) ((M (c (-1, s))).symm q)) = _
      rw [(h2 s).2.2, apply_conj (hM _) (norm_ne_zero_iff.1 (by simp [h2 s])),
        LinearIsometryEquiv.apply_symm_apply]
  obtain ⟨-, v₀, hv₀⟩ := h2
  have h2 (p : ℝ × S) := hv₀ (c p) ⟨p, ⟨mem_univ _, mem_univ _⟩, rfl⟩
  have h3 {B : Set ℝ} (hB : IsPreconnected B) (hB0 : ∀ t ∈ B, t ≠ 0) :=
    eq_or_eq_neg (F := FK) hc hB (fun t ht s => hvc (p := (t, s)) (hB0 t ht))
      fun t _ s => h2 (t, s)
  have h4 {x : K} (hx : j x ∈ w.target) := hcx hx ▸ h2 (w.symm (j x))
  have h5 {B : Set ℝ} {f g : K → ℍ[ℝ]} (h : ∀ t ∈ B, ∀ s, f (c (t, s)) = g (c (t, s))) (x : K)
      (hx : j x ∈ w.target) (hB : (w.symm (j x)).1 ∈ B) : f x = g x := by
    have h6 := h _ hB (w.symm (j x)).2
    rwa [Prod.mk.eta, hcx hx] at h6
  have h6 := h3 isPreconnected_Ioi fun t (ht : 0 < t) => ht.ne'
  rcases h3 isPreconnected_Iio fun t (ht : t < 0) => ht.ne with h7 | h7
  · exact ⟨v₀, fun x hx => h4 hx, h5 h7, h6.imp h5 (h5 (g := fun x => -v₀ x))⟩
  · refine ⟨fun x => -v₀ x, fun x hx => ⟨?_, ?_, fun q => ?_⟩, h5 (g := fun x => -v₀ x) h7,
      h6.symm.imp (h5 (g := fun x => -v₀ x)) fun h8 x hx hx' =>
        (h5 h8 x hx hx').trans (neg_neg _).symm⟩
    · exact isSmoothAt_neg (h4 hx).1
    · simp [h4 hx]
    · simp [h4 hx]

/-- The automorphisms over an orbifold which is an open part of `Y`. -/
private theorem innerOver_le_of_isCovered {K : Type*} [TopologicalSpace K] [OrbifoldSpace (𝓡 3) K]
    {TK : MetricFrame (𝓡 3) K 3} {FK : QuaternionBundle TK} [CompactSpace K] [T2Space Y]
    [Finite κ] [CompactSpace S] [PreconnectedSpace S] (hs : ∀ k, (u k).source = univ)
    (hd : Pairwise (onFun Disjoint fun k => (u k).target))
    (hu : ∀ k, G.cylinder.AgreesAlong F.toMetricBundle (u k)) (hD : ∀ k, F.IsDualTo (u k) (D k))
    {j : OpenPartialHomeomorph K Y} (hj : j.source = univ) {M : K → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    (hjM : FK.IsCovered F.toMetricBundle j M) (hM : ∀ x p q, M x (p * q) = M x p * M x q) :
    FK.innerOver {x | ∀ k s, u k (0, s) ≠ j x} ≤ FK.innerAutomorphisms ⊔
      Subgroup.closure {a | ∃ k, ∀ x q, M x (a x q) = D k (j x) (M x q)} := by
  classical
  rintro A ⟨hA, v, hv⟩
  have hMs (x : K) (p q : ℍ[ℝ]) : (M x).symm (p * q) = (M x).symm p * (M x).symm q :=
    (M x).injective (by simp [hM])
  have hu0 {k : κ} {s : S} : u k (0, s) ∈ (u k).target := (u k).map_source (hs k ▸ mem_univ _)
  have h0 {k l : κ} {x : K} {s : S} (hx : j x ∈ (u k).target) (h : u l (0, s) = j x) :
      l = k ∧ (u k).symm (j x) = (0, s) := by
    obtain rfl := hd.eq (not_disjoint_iff.2 ⟨_, h ▸ hu0, hx⟩)
    exact ⟨rfl, h ▸ (u l).left_inv (hs l ▸ mem_univ _)⟩
  choose d hd0 hd1 hd2 using hD
  choose w hw hw0 hw1 using fun k => exists_section (hs k) (hu k) hj hjM hM hA (v := v)
    fun x hx hx0 => hv x fun l s h => hx0 (congrArg Prod.fst (h0 hx h).2)
  let C (k : κ) : Set K := {x | ∃ s, u k (0, s) = j x}
  let σ (k : κ) (x : K) : ℝ := ((u k).symm (j x)).1
  let v₁ (x : K) : ℍ[ℝ] := if h : ∃ k, x ∈ C k then w h.choose x else v x
  have hv1 {k : κ} {x : K} (hx : x ∈ C k) : v₁ x = w k x := by
    have h : ∃ k, x ∈ C k := ⟨k, hx⟩
    obtain ⟨s, h1⟩ := hx
    obtain ⟨s', h2⟩ := h.choose_spec
    exact (dif_pos h).trans (congrArg (w · x) (h0 (h1 ▸ hu0) h2).1)
  have hv2 {x : K} (hx : ∀ k, x ∉ C k) : v₁ x = v x := dif_neg (not_exists.2 hx)
  have hv3 {k : κ} {x : K} (hx : j x ∈ (u k).target) (hx0 : σ k x ≠ 0) : v₁ x = v x :=
    hv2 fun l ⟨s, h⟩ => hx0 (congrArg Prod.fst (h0 hx h).2)
  have hv4 {k : κ} {x : K} (hx : j x ∈ (u k).target) (hx0 : σ k x ≤ 0) : v₁ x = w k x := by
    rcases hx0.lt_or_eq with h | h
    · exact (hv3 hx h.ne).trans (hw0 k x hx h)
    · exact hv1 ⟨((u k).symm (j x)).2, h ▸ (u k).right_inv hx⟩
  have hjc {x : K} := j.continuousAt (hj ▸ mem_univ x)
  have hC {k : κ} {x : K} (hx : x ∈ C k) : ∀ᶠ z in 𝓝 x, j z ∈ (u k).target :=
    hjc ((u k).open_target.mem_nhds (hx.choose_spec ▸ hu0))
  have hv5 (x : K) : ‖v₁ x‖ = 1 ∧ ∀ q, A x q = v₁ x * q * (v₁ x)⁻¹ := by
    by_cases h : ∃ k, x ∈ C k
    · obtain ⟨k, hk⟩ := h
      rw [hv1 hk]
      exact (hw k x (hk.choose_spec ▸ hu0)).2
    · rw [hv2 (not_exists.1 h)]
      exact (hv x fun k s h1 => h ⟨k, s, h1⟩).2
  have hCc (k : κ) : IsClosed (C k) := by
    have h1 : C k = j ⁻¹' (u k '' {0} ×ˢ univ) := by
      ext x
      simp [C]
    exact h1 ▸ ((isCompact_singleton.prod isCompact_univ).image_of_continuousOn
      ((u k).continuousOn.mono (hs k ▸ subset_univ _))).isClosed.preimage
        (continuous_iff_continuousAt.2 fun x => hjc)
  have := Fintype.ofFinite κ
  refine mem_of_isSmoothAt (F := FK) (C := C) (σ := σ) (w := fun k x => (M x).symm (d k (j x)))
    (D := fun k x => (M x).trans ((D k (j x)).trans (M x).symm)) le_sup_left (fun k l h => ?_)
      (fun k => ?_) (fun k x q => ?_) (fun k x => ?_) (fun k x hx => ?_) (fun k x hx => ?_)
        (Finset.univ.filter fun k => ¬∀ x, j x ∈ (u k).target → 0 < σ k x → v x = w k x)
          (U := A) (v := v₁) (fun x => (hv5 x).2) (fun x => (hv5 x).1) (fun x hx => ?_)
            fun k hk x hx => ?_
  · exact disjoint_left.2 fun x ⟨s, h1⟩ ⟨s', h2⟩ => h (h0 (h1 ▸ hu0) h2).1.symm
  · exact Subgroup.mem_sup_right (Subgroup.subset_closure ⟨k, fun x q => (M x).apply_symm_apply _⟩)
  · show (M x).symm (D k (j x) (M x q)) = _
    rw [(hd0 k (j x)).2, apply_conj (hMs x) (norm_ne_zero_iff.1 (by simp [hd0])),
      LinearIsometryEquiv.symm_apply_apply]
  · exact ((M x).symm.norm_map _).trans (hd0 k (j x)).1
  · exact hjM.isFibreMap.isSmoothAt (hj ▸ mem_univ x) (hd1 k (j x) fun s h => hx ⟨s, h⟩)
  · obtain ⟨s, h1⟩ := hx
    refine (hjM.isFibreMap.isSmoothAt (hj ▸ mem_univ x) (h1 ▸ hd2 k s)).congr_of_eventuallyEq
      (.of_forall fun z => ?_)
    show (if 0 < σ k z then _ else _) = (M z).symm (if 0 < σ k z then _ else _)
    split_ifs
    exacts [(map_neg _ _).symm, rfl]
  · by_cases h : ∃ k, x ∈ C k
    · obtain ⟨k, hk⟩ := h
      have h1 : ∀ x, j x ∈ (u k).target → 0 < σ k x → v x = w k x := by
        by_contra h1
        exact hx k (by simpa using h1) hk
      refine (hw k x (hk.choose_spec ▸ hu0)).1.congr_of_eventuallyEq ?_
      filter_upwards [hC hk] with z hz
      rcases le_or_gt (σ k z) 0 with h2 | h2
      exacts [hv4 hz h2, (hv3 hz h2.ne').trans (h1 z hz h2)]
    · have h1 := not_exists.1 h
      refine (hv x fun k s h2 => h ⟨k, s, h2⟩).1.congr_of_eventuallyEq ?_
      filter_upwards [(isClosed_iUnion_of_finite hCc).isOpen_compl.mem_nhds (by simpa using h1)]
        with z hz using hv2 (by simpa using hz)
  · refine (hw k x (hx.choose_spec ▸ hu0)).1.congr_of_eventuallyEq ?_
    filter_upwards [hC hx] with z hz
    by_cases h2 : 0 < σ k z
    · have h3 := (hw1 k).resolve_left (by simpa using hk) z hz h2
      rw [if_pos h2, hv3 hz h2.ne', h3, neg_neg]
    · rw [if_neg h2, hv4 hz (not_lt.1 h2)]

/-- **Automorphisms which are gauge transformations off some surfaces** are products of gauge
transformations and the automorphisms dual to these surfaces. -/
theorem IsDivision.innerOver_le [Finite κ] [CompactSpace S] [PreconnectedSpace S] [T2Space Y]
    (hy : IsDivision N F y m) (hs : ∀ k, (u k).source = univ)
    (hd : Pairwise (onFun Disjoint fun k => (u k).target))
    (hu : ∀ k, G.cylinder.AgreesAlong F.toMetricBundle (u k)) (hD : ∀ k, F.IsDualTo (u k) (D k))
    (i : ι) :
    (datum (N i)).bundle.innerOver {x | ∀ k s, u k (0, s) ≠ y i x} ≤
      (datum (N i)).bundle.innerAutomorphisms ⊔
        Subgroup.closure {a | ∃ k, ∀ x q, m i x (a x q) = D k (y i x) (m i x q)} := by
  cases isEmpty_or_nonempty (datum (N i)).Slice
  · exact fun A _ => Subsingleton.elim 1 A ▸ one_mem _
  obtain ⟨j, hj, hjy, -, hjm⟩ := MetricBundle.exists_isCovered_of_isCoveredAt (f := y i) isOpen_univ
    (fun x _ x' _ h => eq_of_heq (Sigma.mk.inj (@hy.bijective.1 ⟨i, x⟩ ⟨i, x'⟩ h)).2)
      fun x _ => hy.isCoveredAt i x
  simpa only [hjy] using innerOver_le_of_isCovered hs hd hu hD hj hjm (hy.map_mul i)

end FurtherProofs.Orbifold
