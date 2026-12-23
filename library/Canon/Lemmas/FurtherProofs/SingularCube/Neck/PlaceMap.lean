/-
Two slices which contain the same place are the same there.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Atlas.ConeZeros
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Inner
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.JoinIsomorphisms
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.NaturalForms
import Canon.Lemmas.FurtherProofs.Orbifold.Hopf.Between
import Canon.Lemmas.FurtherProofs.Orbifold.Regular.Rays
import Canon.Lemmas.FurtherProofs.SingularCube.Neck.HostMap
import Canon.Lemmas.FurtherProofs.SingularCube.Neck.InnerPlace
import Canon.Lemmas.FurtherProofs.SingularCube.Neck.TongueShape

/-!
# Two hosts are the same over the place

Over the solid torus the bundles of two hosts are those of the same Hopf map, and over the ball they
are those of the functions and one-forms.  The isomorphism over the solid torus is carried along the
tongue, and joined with that over the ball.

## Main result

* `FurtherProofs.SingularCube.IsHost.exists_isPlaceMap`
-/

open scoped ContDiff Quaternion Topology
open Manifold Metric Set

noncomputable section

namespace FurtherProofs.SingularCube

open Orbifold OrbifoldSpace

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [SigmaCompactSpace Y]
  {X : Type*} [TopologicalSpace X] [OrbifoldSpace (𝓡 3) X] {T : MetricFrame (𝓡 3) X 3}
  {Y' : Type} [TopologicalSpace Y'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y']
  [IsManifold (𝓡 3) ∞ Y'] [T2Space Y'] [SigmaCompactSpace Y']
  {X' : Type*} [TopologicalSpace X'] [OrbifoldSpace (𝓡 3) X'] {T' : MetricFrame (𝓡 3) X' 3}
  {F : QuaternionBundle T} {F' : QuaternionBundle T'}
  {S : InstantonKnot.MetricFrame (𝓡 3) Y 3} {S' : InstantonKnot.MetricFrame (𝓡 3) Y' 3}
  {C : ConeStructure (𝓡 3) Y} {C' : ConeStructure (𝓡 3) Y'} {q : X ≃ₜ Y} {q' : X' ≃ₜ Y'}
  {ε m ρ : ℝ} {Ψ : Circle × ℂ → Y} {Ψ' : Circle × ℂ → Y'} {e : OpenPartialHomeomorph X X'}

/-- **The solid torus.** -/
private theorem exists_ring (h : IsHost F S C q ε m Ψ) (h' : IsHost F' S' C' q' ε m Ψ')
    (he : ∀ x, e (q.symm (Ψ x)) = q'.symm (Ψ' x))
    (he' : ∀ x, OrbifoldSpace.IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) e (q.symm (Ψ x)) →
      q.symm (Ψ x) ∈ e.source) :
    ∃ r > 1, ∃ (O : Set X) (hO : IsOpen O) (V : X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]),
      (∀ x, ‖x.2‖ < r → q.symm (Ψ x) ∈ e.source ∩ O) ∧ (∀ x p q, V x (p * q) = V x p * V x q) ∧
        F.IsCovered F'.toMetricBundle (e.restrOpen O hO) V := by
  obtain ⟨o, ho⟩ := h.exists_preserves_tonguePoint
  obtain ⟨j, hj, hjΨ, hF⟩ := h.exists_isHopfAlong
  obtain ⟨j', hj', hjΨ', hF'⟩ := h'.exists_isHopfAlong
  obtain ⟨V, hV, hP, hc⟩ := (hF o ho).exists_isCovered (hF' o ho) (g := .refl (Circle × ℂ))
    contMDiffOn_id contMDiffOn_id (fun _ _ => rfl) fun _ _ => Orientation.preservesAt_id _ _
  set i := j.symm.trans ((OpenPartialHomeomorph.refl (Circle × ℂ)).trans j')
  have h1 {x : Circle × ℂ} (hx : x ∈ j.source) (hx' : x ∈ j'.source) :
      q.symm (Ψ x) ∈ i.source ∧ e (q.symm (Ψ x)) = i (q.symm (Ψ x)) := by
    rw [he, q.symm_apply_eq.2 (hjΨ x hx).symm, q'.symm_apply_eq.2 (hjΨ' x hx').symm]
    have h2 := j.left_inv hx
    exact ⟨⟨j.map_source hx, mem_univ _, (congrArg (· ∈ j'.source) h2).mpr hx'⟩,
      (congrArg j' h2).symm⟩
  have h2 {y : X} (hy : y ∈ i.source) : e y = i y := by
    obtain ⟨hy, -, hy'⟩ := hy
    have h3 := h1 (j.map_target hy) hy'
    rw [q.symm_apply_eq.2 (hjΨ _ (j.map_target hy)).symm, j.right_inv hy] at h3
    exact h3.2
  obtain ⟨r, hr, hrW⟩ := ((isCompact_univ.prod (isCompact_closedBall (0 : ℂ) 2)).diff
    (j.open_source.inter j'.open_source)).exists_forall_le' (f := fun x : Circle × ℂ => ‖x.2‖)
    (a := 1) (by fun_prop) fun x hx => not_le.1 fun h3 => hx.2 ⟨hj x h3, hj' x h3⟩
  refine ⟨min r 2, lt_min hr one_lt_two, i.source, i.open_source, V, fun x hx => ?_, hV, ?_⟩
  · obtain ⟨hx1, hx2⟩ := lt_min_iff.1 hx
    have h3 : x ∈ j.source ∩ j'.source := by
      by_contra h3
      exact (hrW x ⟨⟨mem_univ _, mem_closedBall_zero_iff.2 hx2.le⟩, h3⟩).not_gt hx1
    have h4 := (h1 h3.1 h3.2).1
    obtain ⟨d, hd, -⟩ := hP _ h4
    exact ⟨he' x (hd.isLocalDiffeomorphAt.congr_of_eventuallyEq
      (i.open_source.eventually_mem h4 |>.mono fun y => h2)), h4⟩
  · exact .of_forall fun y hy => ⟨V, .rfl, i, hy.2, i.open_source.eventually_mem hy.2 |>.mono
      fun y hy => (h2 hy).symm, hc⟩

/-- The part of the coordinates of the tongue where they are injective. -/
private def strip (ε : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | |ε * p 0| < Real.pi ∧ |ε * p 2| < Real.pi}

private theorem isOpen_strip (ε : ℝ) : IsOpen (strip ε) :=
  have h (i : Fin 3) : IsOpen {p : EuclideanSpace ℝ (Fin 3) | |ε * p i| < Real.pi} :=
    isOpen_lt (by fun_prop) continuous_const
  (h 0).inter (h 2)

private theorem injOn_strip (hε : 0 < ε) : InjOn (tonguePoint ε) (strip ε) := fun p hp p' hp' h =>
  smul_right_injective _ hε.ne' (injOn_tonguePoint_of_abs_lt hp hp' (by
    rwa [tonguePoint_smul, tonguePoint_smul]))

private theorem mem_strip {p : EuclideanSpace ℝ (Fin 3)}
    (hp : ε ^ 2 * (p 0 ^ 2 + p 2 ^ 2) ≤ 1) : p ∈ strip ε := by
  have h1 (i : Fin 3) (hi : (ε * p i) ^ 2 ≤ 1) : |ε * p i| < Real.pi :=
    (abs_le_one_iff_mul_self_le_one.2 (by rwa [← sq])).trans_lt (by linarith [Real.two_le_pi])
  exact ⟨h1 0 (by nlinarith [sq_nonneg (ε * p 2)]), h1 2 (by nlinarith [sq_nonneg (ε * p 0)])⟩

private theorem norm_tonguePoint_snd (p : EuclideanSpace ℝ (Fin 3)) :
    ‖(tonguePoint ε p).2‖ = Real.exp (1 / 2 + ε * p 1) := by
  rw [← tonguePoint_smul, norm_tonguePoint, PiLp.smul_apply, smul_eq_mul]

private theorem mem_strip_of_norm_le (hε : 0 < ε) {p : EuclideanSpace ℝ (Fin 3)}
    (hp : 2 * ε * ‖p‖ ≤ 1) : p ∈ strip ε := by
  refine mem_strip ?_
  have h1 : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 := by
    simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  have h2 : (2 * ε * ‖p‖) ^ 2 ≤ 1 := pow_le_one₀ (by positivity) hp
  nlinarith [sq_nonneg (ε * p 1), sq_nonneg (ε * ‖p‖)]

/-- **The tongue outside the ball** lies in the place, and the link does not meet it. -/
private theorem tongue_notMem_zeros (hε : 0 < ε) (hm : 1 < m) (hεm : 2 * ε * m < 1)
    (h : IsHost F S C q ε m Ψ) {p : EuclideanSpace ℝ (Fin 3)} (hp : m < ‖p‖) (h0 : p 1 ≤ 0)
    (h1 : p 0 ^ 2 + p 2 ^ 2 ≤ m + 1 / (2 * ε)) (h2 : p 0 ^ 2 + p 2 ^ 2 + p 1 ≤ m) :
    p ∈ strip ε ∧ Ψ (tonguePoint ε p) ∉ C.zeros := by
  have h3 : p ∈ strip ε := mem_strip (by
    have h4 : ε ^ 2 * (1 / (2 * ε)) = ε / 2 := by field_simp
    nlinarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg ε)])
  refine ⟨h3, fun h4 => ?_⟩
  have h5 : tonguePoint ε p ∈ place ε m := by
    obtain h5 | h5 := le_total (-1) (2 * ε * p 1)
    · exact .inr ⟨p, .inr ⟨h0, h5, by rw [abs_of_nonpos h0]; linarith⟩, rfl⟩
    · refine .inl ?_
      rw [mem_ofPred_eq, norm_tonguePoint_snd, Real.exp_le_one_iff]
      linarith
  obtain h6 | ⟨p', hp', h6⟩ := h.eq_zero_or h5 h4
  · exact (Real.exp_pos _).ne' ((norm_tonguePoint_snd p).symm.trans (norm_eq_zero.2 h6))
  · rw [mem_closedBall_zero_iff] at hp'
    obtain rfl := injOn_strip hε (mem_strip_of_norm_le hε (by nlinarith)) h3 h6
    exact hp.not_ge hp'

/-- **The solid torus and the tongue** outside the ball. -/
private theorem exists_outer (hε : 0 < ε) (hm : 1 < m) (hεm : 2 * ε * m < 1) (hρ : m < ρ)
    (h : IsHost F S C q ε m Ψ) (h' : IsHost F' S' C' q' ε m Ψ') (hP : T.IsPositive T' e)
    (he : ∀ x, e (q.symm (Ψ x)) = q'.symm (Ψ' x))
    (he' : ∀ x, OrbifoldSpace.IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) e (q.symm (Ψ x)) →
      q.symm (Ψ x) ∈ e.source)
    (hec : ∀ x, Ψ x ∉ C.zeros → Ψ' x ∉ C'.zeros → q.symm (Ψ x) ∈ e.source) :
    ∃ (O : Set X) (hO : IsOpen O) (V : X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) (Z : Set (EuclideanSpace ℝ (Fin 3))),
      (∀ x p q, V x (p * q) = V x p * V x q) ∧
        F.IsCovered F'.toMetricBundle (e.restrOpen O hO) V ∧
        (∀ x, ‖x.2‖ ≤ 1 → q.symm (Ψ x) ∈ e.source ∩ O) ∧ IsOpen Z ∧
        (∀ p ∈ Z, p ∈ strip ε ∧ Ψ (tonguePoint ε p) ∉ C.zeros ∧
          q.symm (Ψ (tonguePoint ε p)) ∈ e.source ∩ O) ∧
        ∀ p : EuclideanSpace ℝ (Fin 3), ρ ≤ ‖p‖ → p 1 ≤ 0 → -(1 / (2 * ε)) ≤ p 1 →
          p 0 ^ 2 + p 2 ^ 2 + p 1 ≤ m → p ∈ Z := by
  classical
  have : T2Space X := q.isEmbedding.t2Space
  have : T2Space X' := q'.isEmbedding.t2Space
  obtain ⟨r, hr, O₀, hO₀, V, hrO, hV, hVc⟩ := exists_ring h h' he he'
  have hβ := h.isLocalDiffeomorph_tongue hε.ne'
  have hβ' := h'.isLocalDiffeomorph_tongue hε.ne'
  let A : Set (EuclideanSpace ℝ (Fin 3)) :=
    {p | p ∈ strip ε ∧ Ψ (tonguePoint ε p) ∉ C.zeros ∧ Ψ' (tonguePoint ε p) ∉ C'.zeros}
  have hA : IsOpen A := (isOpen_strip ε).inter
    ((C.isClosed_zeros.isOpen_compl.preimage hβ.contMDiff.continuous).inter
      (C'.isClosed_zeros.isOpen_compl.preimage hβ'.contMDiff.continuous))
  obtain ⟨Z, K, x₀, hZ, hx₀, hZs, hK, hZK, hKA, hx₀L, hZt⟩ := exists_starConvex_tongue hm hρ
    (L := 1 / (2 * ε)) (by positivity) hA fun p h1 h2 h3 h4 =>
      have h5 := tongue_notMem_zeros hε hm hεm h (hρ.trans_le h1) h2 h3 h4
      ⟨h5.1, h5.2, (tongue_notMem_zeros hε hm hεm h' (hρ.trans_le h1) h2 h3 h4).2⟩
  have hZA := hZK.trans hKA
  -- the coordinates of the tongue on the regular parts
  obtain ⟨b, hb, hbs, hbs', hbΨ⟩ := ConeStructure.exists_regularChart h.isLocalDiffeomorphAt hA
    ⟨x₀, hZA hx₀⟩ (fun p _ => hβ p)
    (h.injective.comp_injOn ((injOn_strip hε).mono fun p hp => hp.1)) fun p hp => hp.2.1
  obtain ⟨c, hc, hcs, hcs', hcΨ⟩ := ConeStructure.exists_regularChart h'.isLocalDiffeomorphAt hA
    ⟨x₀, hZA hx₀⟩ (fun p _ => hβ' p)
    (h'.injective.comp_injOn ((injOn_strip hε).mono fun p hp => hp.1)) fun p hp => hp.2.2
  have hbZ : (b.restrOpen Z hZ).source = Z := inter_eq_right.2 (hb ▸ hZA)
  have hcZ : (c.restrOpen Z hZ).source = Z := inter_eq_right.2 (hc ▸ hZA)
  have hbK : IsCompact (b '' K) := hK.image_of_continuousOn (b.continuousOn.mono (hb ▸ hKA))
  have hcK : IsCompact (c '' K) := hK.image_of_continuousOn (c.continuousOn.mono (hc ▸ hKA))
  -- the isomorphism is carried along the tongue
  have hr' (p : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
      ‖(tonguePoint ε p).2‖ < Real.exp (1 / 2 + ε * t) ↔ p 1 < t := by
    rw [norm_tonguePoint_snd, Real.exp_lt_exp, add_lt_add_iff_left, mul_lt_mul_iff_right₀ hε]
  obtain ⟨t, ht⟩ : ∃ t, Real.exp (1 / 2 + ε * t) = r :=
    ⟨(Real.log r - 1 / 2) / ε, by
      rw [mul_div_cancel₀ _ hε.ne', add_sub_cancel, Real.exp_log (one_pos.trans hr)]⟩
  have hL (t : ℝ) : 1 < Real.exp (1 / 2 + ε * t) ↔ -(1 / (2 * ε)) < t := by
    have h1 : 1 / 2 + ε * t = ε * (t + 1 / (2 * ε)) := by
      field_simp
      ring
    rw [Real.one_lt_exp_iff, h1, mul_pos_iff_of_pos_left hε, neg_lt_iff_pos_add]
  obtain ⟨t', ht', htt⟩ := exists_between ((hL t).1 (hr.trans_eq ht.symm))
  have hbe (p) (hp : p ∈ Z) : (b p).1 ∈ e.source ∧ e (b p).1 = (c p).1 := by
    obtain ⟨-, h1, h2⟩ := hZA hp
    rw [hbΨ p (hZA hp), hcΨ p (hZA hp)]
    exact ⟨hec _ h1 h2, he _⟩
  obtain ⟨W, hW, hWc, hWV⟩ := QuaternionBundle.exists_isCovered_of_starConvex
    (fun x hx => (hP x hx).imp fun d hd => hd.1) (b := b.restrOpen Z hZ)
    (hbs.mono inter_subset_left) (hbs'.mono inter_subset_left) (c := c.restrOpen Z hZ)
    (hcs.mono inter_subset_left) (hcs'.mono inter_subset_left) (hcZ.trans hbZ.symm)
    (fun p hp => hbe p hp.2) (hbZ.symm ▸ hx₀) (hbZ.symm ▸ hZs) hbK
    (fun y hy => ⟨_, hZK ((b.restrOpen Z hZ).map_target hy).2, (b.restrOpen Z hZ).right_inv hy⟩) hcK
    (fun y hy => ⟨_, hZK ((c.restrOpen Z hZ).map_target hy).2, (c.restrOpen Z hZ).right_inv hy⟩) hV
    hO₀ hVc (l := EuclideanSpace.proj 1) (hx₀L.trans ht') htt fun p hp hpt =>
      hbΨ p (hZA hp.2) ▸ (hrO _ (ht ▸ (hr' p t).2 hpt)).2
  -- the two isomorphisms are pasted
  let O₁ : Set X := q.symm '' (Ψ '' {x | ‖x.2‖ < Real.exp (1 / 2 + ε * t')})
  have hO₁ : IsOpen O₁ := q.symm.isOpenMap _ (h.isLocalDiffeomorph.isLocalHomeomorph.isOpenMap _
    (isOpen_lt (by fun_prop) continuous_const))
  have hO₁₀ : O₁ ⊆ O₀ := by
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact (hrO x (ht ▸ hx.trans (by gcongr))).2
  let O₂ : Set X := RegularPart.val '' (b.restrOpen Z hZ).target
  have hO₂ : IsOpen O₂ :=
    RegularPart.isOpenEmbedding_val.isOpenMap _ (b.restrOpen Z hZ).open_target
  refine ⟨O₁ ∪ O₂, hO₁.union hO₂, fun x => if x ∈ O₁ then V x else W x, Z, fun x p q => ?_,
    .of_forall fun x hx => hx.2.elim (fun hx' => ⟨V, ?_, e.restrOpen O₀ hO₀, ⟨hx.1, hO₁₀ hx'⟩, .rfl,
      hVc⟩) fun hx' => ⟨W, ?_, e.restrOpen O₂ hO₂, ⟨hx.1, hx'⟩, .rfl, hWc⟩, fun x hx => ?_, hZ,
        fun p hp => ⟨(hZA hp).1, (hZA hp).2.1, ?_⟩, hZt⟩
  · beta_reduce
    split_ifs
    exacts [hV x p q, hW x p q]
  · filter_upwards [hO₁.mem_nhds hx'] with y hy using (if_pos hy).symm
  · filter_upwards [hO₂.mem_nhds hx'] with y hy
    split_ifs with hy'
    · obtain ⟨z, hz, rfl⟩ := hy
      have hp := (b.restrOpen Z hZ).map_target hz
      obtain ⟨_, ⟨x, hx, rfl⟩, hxz⟩ := hy'
      have h1 : b ((b.restrOpen Z hZ).symm z) = z := (b.restrOpen Z hZ).right_inv hz
      have h2 := h.injective (q.symm.injective (hxz.trans
        ((congrArg Subtype.val h1).symm.trans (hbΨ _ (hZA hp.2)))))
      exact (congrArg (fun z : RegularPart (𝓡 3) X => W z.1 = V z.1) h1).mp
        (hWV _ hp ((hr' _ _).1 (h2 ▸ hx)))
    · rfl
  · exact ⟨(hrO x (hx.trans_lt hr)).1, .inl ⟨_, ⟨x, hx.trans_lt ((hL t').2 ht'), rfl⟩, rfl⟩⟩
  · have h1 := (b.restrOpen Z hZ).map_source (hbZ.symm ▸ hp)
    exact hbΨ p (hZA hp) ▸ ⟨(hbe p hp).1, .inr ⟨_, h1, rfl⟩⟩

/-- **Where the tongue leaves the ball** two isomorphisms differ by a section. -/
private theorem exists_section (hε : 0 < ε) (h : IsHost F S C q ε m Ψ) {O₁ O₂ : Set X}
    {hO₁ : IsOpen O₁} {hO₂ : IsOpen O₂} {V₁ V₂ : X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    (h₁ : F.IsCovered F'.toMetricBundle (e.restrOpen O₁ hO₁) V₁)
    (h₂ : F.IsCovered F'.toMetricBundle (e.restrOpen O₂ hO₂) V₂)
    (hm₁ : ∀ x p q, V₁ x (p * q) = V₁ x p * V₁ x q) (hm₂ : ∀ x p q, V₂ x (p * q) = V₂ x p * V₂ x q)
    {a b κ : ℝ} (hκ : 0 < κ) (hκb : κ < b) (hab : a < b)
    (hD : ∀ p : EuclideanSpace ℝ (Fin 3), a < ‖p‖ → ‖p‖ < b → p 1 < -κ → p ∈ strip ε ∧
      Ψ (tonguePoint ε p) ∉ C.zeros ∧ q.symm (Ψ (tonguePoint ε p)) ∈ e.source ∩ (O₁ ∩ O₂)) :
    ∃ s : X → ℍ[ℝ], (∀ x, ‖s x‖ = 1) ∧ ∀ p : EuclideanSpace ℝ (Fin 3), a < ‖p‖ → ‖p‖ < b →
      p 1 < -κ → F.IsSmoothAt s (q.symm (Ψ (tonguePoint ε p))) ∧
        ∀ v, V₂ (q.symm (Ψ (tonguePoint ε p))) v = V₁ (q.symm (Ψ (tonguePoint ε p)))
          (s (q.symm (Ψ (tonguePoint ε p))) * v * (s (q.symm (Ψ (tonguePoint ε p))))⁻¹) := by
  let D : Set (EuclideanSpace ℝ (Fin 3)) := {p | a < ‖p‖ ∧ ‖p‖ < b ∧ p 1 < -κ}
  have hDo : IsOpen D := (isOpen_lt continuous_const continuous_norm).inter
    ((isOpen_lt continuous_norm continuous_const).inter
      (isOpen_lt (f := fun p : EuclideanSpace ℝ (Fin 3) => p 1) (by fun_prop) continuous_const))
  let f (p : D) : X := q.symm (Ψ (tonguePoint ε p))
  have hβ := h.isLocalDiffeomorph_tongue hε.ne'
  have hf : Topology.IsOpenEmbedding f := by
    refine .of_continuous_injective_isOpenMap ?_ ?_ ?_
    · exact q.symm.continuous.comp (hβ.contMDiff.continuous.comp continuous_subtype_val)
    · exact fun p p' hp => Subtype.ext (injOn_strip hε (hD p p.2.1 p.2.2.1 p.2.2.2).1
        (hD p' p'.2.1 p'.2.2.1 p'.2.2.2).1 (h.injective (q.symm.injective hp)))
    · exact q.symm.isOpenMap.comp (hβ.isLocalHomeomorph.isOpenMap.comp hDo.isOpenMap_subtype_val)
  have : ContractibleSpace D := contractibleSpace_lens hκ hκb hab
  have : ContractibleSpace (range f) := hf.isEmbedding.toHomeomorph.symm.contractibleSpace
  have hfx {x : X} (hx : x ∈ range f) : q x ∉ C.zeros ∧ x ∈ e.source ∩ (O₁ ∩ O₂) := by
    obtain ⟨p, rfl⟩ := hx
    obtain ⟨-, h3⟩ := hD p p.2.1 p.2.2.1 p.2.2.2
    rwa [q.apply_symm_apply]
  have hfs : Disjoint (range f) (singularSet (𝓡 3) X) := disjoint_left.2 fun x hx hxs => by
    obtain ⟨W, hW, hxW, -, hi⟩ := OrbifoldSpace.exists_injOn_proj
      ((ConeStructure.mem_regular_iff h.isLocalDiffeomorphAt (y := lift x)).2
        (by rw [proj_lift]; exact (hfx hx).1))
    exact hxs W (hW.mem_nhds hxW) hi
  have hsymm {A : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (hA : ∀ p q, A (p * q) = A p * A q) (p q : ℍ[ℝ]) :
      A.symm (p * q) = A.symm p * A.symm q := A.injective (by simp [hA])
  have hU : F.IsCovered F.toMetricBundle (.ofSet (range f) hf.isOpen_range)
      fun x => (V₂ x).trans (V₁ x).symm := .of_forall fun x hx => by
    obtain ⟨-, hx, hx₁, hx₂⟩ := hfx hx
    have h3 := e.open_source.eventually_mem hx
    refine ⟨_, ?_, (e.restrOpen O₂ hO₂).trans (e.restrOpen O₁ hO₁).symm,
      ⟨⟨hx, hx₂⟩, e.map_source hx, ?_⟩, ?_, h₂.trans h₁.symm⟩
    · filter_upwards [h3] with y hy
      exact congrArg (fun z => (V₂ y).trans (V₁ z).symm) (e.left_inv hy)
    · exact (congrArg (· ∈ O₁) (e.left_inv hx)).mpr hx₁
    · filter_upwards [h3] with y hy using e.left_inv hy
  obtain ⟨s, hs1, hs, hsV⟩ := F.exists_isSmoothAt_conj_of_eventually hf.isOpen_range
    (U := fun x => (V₂ x).trans (V₁ x).symm) fun x hx => by
      obtain ⟨A, s, hA, hxA, hs1, h3⟩ := QuaternionBundle.exists_conj_near
        (fun x p q => by simp [hm₂, hsymm (hm₁ x)]) hU hx (disjoint_left.1 hfs hx)
      exact ⟨s, (hA.eventually_mem hxA).mono fun y hy => ⟨(h3 y hy).1, hs1 y, (h3 y hy).2⟩⟩
  refine ⟨s, hs1, fun p h1 h2 h3 => ?_⟩
  have hx : f ⟨p, h1, h2, h3⟩ ∈ range f := mem_range_self _
  exact ⟨hs _ hx, fun v => (V₁ _).symm_apply_eq.1 (hsV _ hx v)⟩

/-- **The ball**, where the bundles are those of the functions and one-forms. -/
private theorem exists_inner (h : IsHost F S C q ε m Ψ) (h' : IsHost F' S' C' q' ε m Ψ')
    (hP : T.IsPositive T' e) (he : ∀ x, e (q.symm (Ψ x)) = q'.symm (Ψ' x)) :
    ∃ (O : Set X) (hO : IsOpen O) (V : X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]),
      (∀ x p q, V x (p * q) = V x p * V x q) ∧
        F.IsCovered F'.toMetricBundle (e.restrOpen O hO) V ∧
        (∀ p, ‖p‖ ≤ m → q.symm (Ψ (tonguePoint ε p)) ∈ e.source →
          q.symm (Ψ (tonguePoint ε p)) ∈ O) ∧ O ⊆ e.source ∧
        ∀ x ∈ e.source, ∀ t : ℝ, T.cylinder.IsFormMapAt T'.cylinder
          ((OpenPartialHomeomorph.refl ℝ).prod e) (t, x) (V x) := by
  obtain ⟨U, hU, hUc, hUf⟩ := hP.exists_isCovered_formAlgebra
  obtain ⟨O₁, hO₁, hO₁m, hA₁⟩ := h.exists_agreesAlong
  obtain ⟨O₂, hO₂, hO₂m, hA₂⟩ := h'.exists_agreesAlong
  refine ⟨O₁ ∩ (e.source ∩ e ⁻¹' O₂), hO₁.inter (e.isOpen_inter_preimage hO₂), U, hU,
    .of_forall fun x hx => ?_, fun p hp hpe => ⟨hO₁m p hp, hpe, ?_⟩, fun x hx => hx.2.1, hUf⟩
  · refine ⟨_, ?_, (OpenPartialHomeomorph.ofSet O₁ hO₁).symm.trans (e.trans (.ofSet O₂ hO₂)), hx.2,
      .rfl, hA₁.isCovered.symm.trans (hUc.trans hA₂.isCovered)⟩
    rfl
  · rw [mem_preimage, he]
    exact hO₂m p hp

/-- The equations of the link are smooth in the coordinates of the place. -/
private theorem eventually_contMDiffAt (h : IsHost F S C q ε m Ψ) {x : Circle × ℂ} {k : C.Index}
    (hk : Ψ x ∈ C.source k) :
    ∀ᶠ y in 𝓝 x, ContMDiffAt ((𝓡 1).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞ (C.equation k ∘ Ψ) y := by
  filter_upwards [h.isLocalDiffeomorph.contMDiff.continuous.continuousAt.eventually
    (C.eventually_contMDiffAt hk)] with y hy using hy.comp y (h.isLocalDiffeomorph.contMDiff y)

/-- **Two hosts are the same over the place off a ball** if the links are the same there.  In the
larger ball the isomorphism is that of the functions and one-forms. -/
theorem IsHost.exists_isCovered (hε : 0 < ε) (hm : 1 < m) (hεm : 2 * ε * m < 1)
    (h : IsHost F S C q ε m Ψ) (h' : IsHost F' S' C' q' ε m Ψ') {r : ℝ} (hr : r ≤ m)
    (hC : ∀ p : EuclideanSpace ℝ (Fin 3), r ≤ ‖p‖ → ‖p‖ ≤ m → ∀ k l,
      Ψ (tonguePoint ε p) ∈ C.source k → Ψ' (tonguePoint ε p) ∈ C'.source l →
        IsConformalAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (fun p => C.equation k (Ψ (tonguePoint ε p)))
          (fun p => C'.equation l (Ψ' (tonguePoint ε p))) p) :
    ∃ (e : OpenPartialHomeomorph X X') (V : X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]), T.IsPositive T' e ∧
      (∀ x p q, V x (p * q) = V x p * V x q) ∧ F.IsCovered F'.toMetricBundle e V ∧
      (∀ x ∈ e.source, ∃ y, Ψ y = q x ∧ Ψ' y = q' (e x)) ∧
      (∀ x ∈ place ε m, x ∉ tonguePoint ε '' ball 0 r → q.symm (Ψ x) ∈ e.source) ∧
      ∀ (t : ℝ) (p), ‖p‖ ≤ m → q.symm (Ψ (tonguePoint ε p)) ∈ e.source →
        T.cylinder.IsFormMapAt T'.cylinder ((OpenPartialHomeomorph.refl ℝ).prod e)
          (t, q.symm (Ψ (tonguePoint ε p))) (V (q.symm (Ψ (tonguePoint ε p)))) := by
  have : T2Space X := q.isEmbedding.t2Space
  obtain ⟨e, hP, hΨ, he, he', heC⟩ := h.exists_orbifoldMap h'
  have hec (x) (hx : Ψ x ∉ C.zeros) (hx' : Ψ' x ∉ C'.zeros) : q.symm (Ψ x) ∈ e.source := by
    obtain ⟨k, hk⟩ := C.exists_mem_source (Ψ x)
    obtain ⟨l, hl⟩ := C'.exists_mem_source (Ψ' x)
    exact heC x k l hk hl (.of_ne_zero (eventually_contMDiffAt h hk) (eventually_contMDiffAt h' hl)
      (mt (C.isEquationSystem.eq_zero_iff hk).1 hx) (mt (C'.isEquationSystem.eq_zero_iff hl).1 hx'))
  -- the ball
  have hβ := h.isLocalDiffeomorph_tongue hε.ne'
  let f (p : EuclideanSpace ℝ (Fin 3)) : X := q.symm (Ψ (tonguePoint ε p))
  have hf : Continuous f := q.symm.continuous.comp hβ.contMDiff.continuous
  have hfo : IsOpenMap f := q.symm.isOpenMap.comp hβ.isLocalHomeomorph.isOpenMap
  have hfi : InjOn f (strip ε) := fun p hp p' hp' hpp =>
    injOn_strip hε hp hp' (h.injective (q.symm.injective hpp))
  obtain ⟨P, hPo, U, hU, hUc, hPm, hPe, hUf⟩ := exists_inner h h' hP he
  have hK : IsCompact (closedBall (0 : EuclideanSpace ℝ (Fin 3)) m \ ball 0 r) :=
    (isCompact_closedBall 0 m).diff isOpen_ball
  obtain ⟨δ, hδ, hδP⟩ := hK.exists_cthickening_subset_open (hPo.preimage hf) fun p hp => by
    obtain ⟨k, hk⟩ := C.exists_mem_source (Ψ (tonguePoint ε p))
    obtain ⟨l, hl⟩ := C'.exists_mem_source (Ψ' (tonguePoint ε p))
    have h1 := mem_closedBall_zero_iff.1 hp.1
    have h2 : r ≤ ‖p‖ := not_lt.1 fun h2 => hp.2 (mem_ball_zero_iff.2 h2)
    exact hPm p h1 (heC _ k l hk hl (.of_comp (hC p h2 h1 k l hk hl)
      (h.isLocalDiffeomorph_tonguePoint hε.ne' p)))
  replace hδP {p : EuclideanSpace ℝ (Fin 3)} (hp : r ≤ ‖p‖) (hp' : ‖p‖ < m + δ) : f p ∈ P := by
    obtain h1 | h1 := le_total ‖p‖ m
    · exact hδP (self_subset_cthickening _ ⟨mem_closedBall_zero_iff.2 h1,
        fun h2 => (mem_ball_zero_iff.1 h2).not_ge hp⟩)
    · have h2 : 0 < ‖p‖ := by linarith
      have h3 : ‖(m / ‖p‖) • p‖ = m := by
        rw [norm_smul, norm_div, norm_norm, div_mul_cancel₀ _ h2.ne', Real.norm_of_nonneg]
        linarith
      refine hδP (mem_cthickening_of_dist_le p ((m / ‖p‖) • p) _ _ ⟨mem_closedBall_zero_iff.2 h3.le,
        fun h4 => (mem_ball_zero_iff.1 h4).not_ge (by rwa [h3])⟩ ?_)
      have h4 : p - (m / ‖p‖) • p = ((‖p‖ - m) / ‖p‖) • p := by
        rw [sub_div, div_self h2.ne', sub_smul, one_smul]
      rw [dist_eq_norm, h4, norm_smul, norm_div, norm_norm, div_mul_cancel₀ _ h2.ne',
        Real.norm_of_nonneg (by linarith)]
      linarith
  obtain ⟨ρ₂, hρ₂, hρ₂'⟩ := exists_between (lt_min (lt_add_of_pos_left m hδ)
    ((lt_div_iff₀ (by positivity : 0 < 2 * ε)).2 (by linarith) : m < 1 / (2 * ε)))
  obtain ⟨hρ₂δ, hρ₂ε⟩ := lt_min_iff.1 hρ₂'
  obtain ⟨ρ, hρ, hρρ⟩ := exists_between hρ₂
  -- the solid torus and the tongue
  obtain ⟨O, hO, V, Z, hV, hVc, hO1, hZ, hZO, hZt⟩ := exists_outer hε hm hεm hρ h h' hP he he' hec
  obtain ⟨κ, hκ, δ', hδ', hκZ, hκt⟩ := exists_lens hm hρ hZ fun p hp h1 h2 => hZt p hp.ge h1
    (by linarith [(abs_le.1 (PiLp.norm_apply_le p 1)).1]) h2
  obtain ⟨ρ₁, hρ₁, hρ₁'⟩ := exists_between (lt_min (lt_add_of_pos_right ρ hδ') hρρ)
  obtain ⟨hρ₁δ, hρ₁ρ⟩ := lt_min_iff.1 hρ₁'
  have hρε {p : EuclideanSpace ℝ (Fin 3)} (hp : ‖p‖ ≤ ρ₁) : 2 * ε * ‖p‖ < 1 :=
    (lt_div_iff₀' (by positivity)).1 (hp.trans_lt (hρ₁ρ.trans hρ₂ε))
  have hstrip {p : EuclideanSpace ℝ (Fin 3)} (hp : ‖p‖ ≤ ρ₁) : p ∈ strip ε :=
    mem_strip_of_norm_le hε (hρε hp).le
  -- the function which is zero in the ball
  have hfc {r : ℝ} : IsClosed (f '' closedBall 0 r) :=
    ((isCompact_closedBall 0 r).image hf).isClosed
  obtain ⟨η, hη, -, hη0, hη1⟩ := exists_contMDiff_zero_iff_one_iff_of_isClosed (𝓡 3) (n := ⊤)
    (hfc.preimage q.symm.continuous) ((hfo _ isOpen_ball).isClosed_compl.preimage q.symm.continuous)
    ((disjoint_compl_right_iff_subset.2 (image_mono (closedBall_subset_ball hρ₁))).preimage q.symm)
  have hχ : IsSmoothFunction (𝓡 3) (η ∘ q) :=
    hη.comp (ConeStructure.contMDiff_comp_proj h.isLocalDiffeomorphAt)
  have hχ0 {x : X} : η (q x) = 0 ↔ x ∈ f '' closedBall 0 ρ := by
    rw [← hη0, mem_preimage, q.symm_apply_apply]
  have hχ1 {x : X} (hx : η (q x) < 1) : x ∈ f '' ball 0 ρ₁ := by
    by_contra h1
    refine hx.ne ((hη1 _).1 ?_)
    rwa [mem_preimage, q.symm_apply_apply]
  have hP' {p : EuclideanSpace ℝ (Fin 3)} (hp : r ≤ ‖p‖) (hp' : ‖p‖ < ρ₁) : f p ∈ P :=
    hδP hp (by linarith)
  -- the isomorphisms are joined
  have hc1 : Continuous fun p : EuclideanSpace ℝ (Fin 3) => p 1 := by fun_prop
  let N : Set X := f '' (ball 0 ρ ∩ f ⁻¹' P ∪
    (ball 0 (ρ + δ') \ closedBall 0 m) ∩ {p | p 1 < -κ}) ∪ O \ f '' closedBall 0 ρ₁
  have hN : IsOpen N := (hfo _ ((isOpen_ball.inter (hPo.preimage hf)).union
    ((isOpen_ball.sdiff isClosed_closedBall).inter (isOpen_lt hc1 continuous_const)))).union
      (hO.sdiff hfc)
  have hNx {x : X} (hx : x ∈ N) (h0 : 0 < η (q x)) : x ∈ O ∧ (η (q x) < 1 →
      ∃ p, ρ < ‖p‖ ∧ ‖p‖ < ρ₁ ∧ p 1 < -κ ∧ f p = x) := by
    have h0 := mt hχ0.2 h0.ne'
    obtain ⟨p, hp | ⟨hp, hpκ⟩, rfl⟩ | ⟨hx, hx'⟩ := hx
    · exact (h0 ⟨p, ball_subset_closedBall hp.1, rfl⟩).elim
    · have h1 : ρ < ‖p‖ := not_le.1 fun h1 => h0 ⟨p, mem_closedBall_zero_iff.2 h1, rfl⟩
      obtain ⟨h2, -, -, h3⟩ := hZO p (hκZ p (by linarith) (mem_ball_zero_iff.1 hp.1) hpκ)
      refine ⟨h3, fun h4 => ⟨p, h1, ?_, hpκ, rfl⟩⟩
      obtain ⟨p', hp', h5⟩ := hχ1 h4
      rw [mem_ball_zero_iff] at hp'
      rwa [← hfi (hstrip hp'.le) h2 h5]
    · exact ⟨hx, fun h1 => (hx' (image_mono ball_subset_closedBall (hχ1 h1))).elim⟩
  have hNP {x : X} (hx : x ∈ N) (h1 : η (q x) < 1) : x ∈ P := by
    obtain ⟨p, hp, rfl⟩ := hχ1 h1
    rw [mem_ball_zero_iff] at hp
    obtain ⟨p', hp' | ⟨hp', hpκ⟩, h2⟩ | hx := hx
    · exact h2 ▸ hp'.2
    · have h3 : p' ∈ strip ε := by
        obtain h3 | h3 := le_or_gt ‖p'‖ ρ₁
        · exact hstrip h3
        · exact (hZO p' (hκZ p' (by linarith) (mem_ball_zero_iff.1 hp'.1) hpκ)).1
      obtain rfl := hfi h3 (hstrip hp.le) h2
      exact hP' (hr.trans (not_le.1 fun h4 => hp'.2 (mem_closedBall_zero_iff.2 h4)).le) hp
    · exact (hx.2 ⟨p, mem_closedBall_zero_iff.2 hp.le, rfl⟩).elim
  have hκρ : κ < ρ₁ := by
    have h1 := hκt (EuclideanSpace.single 1 (-ρ)) (by simp [le_abs_self]) (by simp; linarith)
      (by simp; linarith)
    simp at h1
    linarith
  obtain ⟨s, hs1, hs⟩ := exists_section hε h hUc hVc hU hV hκ hκρ hρ₁ fun p h1 h2 h3 => by
    obtain ⟨h4, h5, h6, h7⟩ := hZO p (hκZ p (by linarith) (h2.trans hρ₁δ) h3)
    exact ⟨h4, h5, h6, hP' (by linarith) h2, h7⟩
  have hKe : (fun x => q.symm (Ψ x)) '' (place ε m \ tonguePoint ε '' ball 0 r) ⊆
      (e.restrOpen N hN).source := by
    rintro _ ⟨x, ⟨hx | ⟨p, hp, rfl⟩, hxr⟩, rfl⟩
    · obtain ⟨h1, h2⟩ := hO1 x hx
      refine ⟨h1, .inr ⟨h2, fun ⟨p, hp, hpx⟩ => ?_⟩⟩
      obtain rfl := h.injective (q.symm.injective hpx)
      rw [mem_ofPred_eq, norm_tonguePoint_snd, Real.exp_le_one_iff] at hx
      have h3 := (abs_le.1 (PiLp.norm_apply_le p 1)).1
      have h4 := hρε (mem_closedBall_zero_iff.1 hp)
      nlinarith
    · have h0 : r ≤ ‖p‖ := not_lt.1 fun h0 => hxr ⟨p, mem_ball_zero_iff.2 h0, rfl⟩
      obtain h1 | h1 := lt_or_ge ‖p‖ ρ
      · have h2 := hP' h0 (h1.trans hρ₁)
        exact ⟨hPe h2, .inl ⟨p, .inl ⟨mem_ball_zero_iff.2 h1, h2⟩, rfl⟩⟩
      · obtain ⟨h2, h3, h4⟩ := hp.resolve_left (hρ.trans_le h1).not_ge
        rw [abs_of_nonpos h2] at h4
        have h5 : p 0 ^ 2 + p 2 ^ 2 + p 1 ≤ m := by linarith
        obtain ⟨h6, -, h7, h8⟩ := hZO p (hZt p h1 h2 (by
          rw [← neg_div, div_le_iff₀ (by positivity)]
          linarith) h5)
        refine ⟨h7, ?_⟩
        obtain h9 | h9 := lt_or_ge ‖p‖ (ρ + δ')
        · exact .inl ⟨p, .inr ⟨⟨mem_ball_zero_iff.2 h9, fun h10 =>
            (mem_closedBall_zero_iff.1 h10).not_gt (hρ.trans_le h1)⟩, hκt p h1 h2 h5⟩, rfl⟩
        · refine .inr ⟨h8, fun ⟨p', hp', h10⟩ => ?_⟩
          rw [mem_closedBall_zero_iff] at hp'
          obtain rfl := hfi (hstrip hp') h6 h10
          linarith
  obtain ⟨O', hO', W, hKO, hOe, hW, hWc, hWU⟩ := QuaternionBundle.exists_isCovered_union
    (ConeStructure.isLocallyDouble h.isLocalDiffeomorphAt) (e := e.restrOpen N hN) hχ
    (isOpen_lt hχ.continuous continuous_const) (isOpen_lt continuous_const hχ.continuous)
    (F' := F') (U := U) (V := V) (.of_forall fun x hx =>
      ⟨U, .rfl, e.restrOpen P hPo, ⟨hx.1.1, hNP hx.1.2 hx.2⟩, .rfl, hUc⟩)
    (.of_forall fun x hx => ⟨V, .rfl, e.restrOpen O hO, ⟨hx.1.1, (hNx hx.1.2 hx.2).1⟩, .rfl, hVc⟩)
    hU hV hs1 (fun x hx h0 h1 => by
      obtain ⟨p, h2, h3, h4, rfl⟩ := (hNx hx.2 h0).2 h1
      exact hs p h2 h3 h4) (((isCompact_place hε m).diff
        ((h.isLocalDiffeomorph_tonguePoint hε.ne').isLocalHomeomorph.isOpenMap _ isOpen_ball)).image
          (q.symm.continuous.comp h.isLocalDiffeomorph.contMDiff.continuous)) hKe
  refine ⟨(e.restrOpen N hN).restrOpen O' hO', W, (hP.restrOpen hN).restrOpen hO', hW, hWc,
    fun x hx => ?_, fun x hx hxr => ⟨hKe ⟨_, ⟨hx, hxr⟩, rfl⟩, hKO ⟨_, ⟨hx, hxr⟩, rfl⟩⟩,
      fun t p hp hpe => ?_⟩
  · obtain ⟨y, hy⟩ := hΨ x hx.1.1
    obtain rfl := q.symm_apply_eq.2 hy
    exact ⟨y, hy, q'.symm_apply_eq.1 (he y).symm⟩
  · obtain ⟨d, hd, h1⟩ := hUf _ hpe.1.1 t
    have h2 : f p ∈ O' := hpe.2
    have h3 := (hWU _ h2).1 (hχ0.2 ⟨p, mem_closedBall_zero_iff.2 (hp.trans hρ.le), rfl⟩).le
    refine ⟨_, (hd.restr (s := proj ⁻¹' (univ ×ˢ (N ∩ O')))
      ((isOpen_univ.prod (hN.inter hO')).preimage continuous_proj) ?_).congr fun y hy => ?_,
        h3.trans h1⟩
    · rw [mem_preimage, proj_lift]
      exact ⟨trivial, (hOe h2).2, h2⟩
    · exact ⟨⟨trivial, ⟨(hd.proj_mem_source hy.1).2, hy.2.2.1⟩, hy.2.2.2⟩, rfl⟩

/-- **Two hosts are the same over the place** if the links are the same in the ball. -/
theorem IsHost.exists_isPlaceMap (hε : 0 < ε) (hm : 1 < m) (hεm : 2 * ε * m < 1)
    (h : IsHost F S C q ε m Ψ) (h' : IsHost F' S' C' q' ε m Ψ')
    (hC : ∀ p : EuclideanSpace ℝ (Fin 3), ‖p‖ ≤ m → ∀ k l, Ψ (tonguePoint ε p) ∈ C.source k →
      Ψ' (tonguePoint ε p) ∈ C'.source l → IsConformalAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        (fun p => C.equation k (Ψ (tonguePoint ε p)))
        (fun p => C'.equation l (Ψ' (tonguePoint ε p))) p) :
    ∃ e V, IsPlaceMap F F' q q' ε m Ψ Ψ' e V := by
  obtain ⟨e, V, he, hV, hVc, heq, hs, hf⟩ := h.exists_isCovered hε hm hεm h' (r := 0) (by linarith)
    fun p _ => hC p
  replace hs {x} (hx : x ∈ place ε m) : q.symm (Ψ x) ∈ e.source := hs x hx (by simp)
  exact ⟨e, V, hs, heq _, he, hV, hVc, fun t p hp => hf t p hp (hs (.inr ⟨p, .inl hp, rfl⟩))⟩

end FurtherProofs.SingularCube
