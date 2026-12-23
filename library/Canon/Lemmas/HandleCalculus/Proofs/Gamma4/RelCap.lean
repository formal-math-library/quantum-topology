import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Criterion.CompactIsotopy
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Criterion.Coordinates
import Canon.Other.Proofs.Lemmas.Knot.Alexander.SphereGerm

/-!
# Markings with a given germ at the upper cap

A positive diffeomorphism which, near a closed cap of the round sphere, tells the inside of a
marked ball from its outside is the germ there of an equivalent marking. Two equivalent markings
with one germ at the cap are joined by a path of markings with that germ.

## Main results

* `HandleCalculus.Gamma4.exists_markingEquiv_compact_support`: a positive diffeomorphism keeping
  the unit ball is equivalent to one supported inside it;
* `HandleCalculus.Gamma4.exists_markingEquiv_eq_near_cap`,
  `HandleCalculus.Gamma4.exists_path_eq_near_cap`.
-/

noncomputable section

open Set Filter Function Metric Topology
open scoped Manifold ContDiff

namespace HandleCalculus.Gamma4

open Canon.Alexander (sqNorm roundSphere roundBall roundExterior)

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- A diffeomorphism keeping the round sphere keeps the unit ball. -/
theorem image_unitBall_of_image_roundSphere {θ : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)}
    (h : θ '' roundSphere = roundSphere) : θ '' unitBall = unitBall := by
  have he : θ '' roundExterior = roundExterior := by
    simpa using Canon.Alexander.image_exterior_eq (Φ' := θ) (Φ := Diffeomorph.refl _ _ _)
      (by simpa using h)
  rw [show unitBall = roundExteriorᶜ by ext p; simp [unitBall, roundExterior],
    image_compl_eq (f := ⇑θ) θ.bijective, he]

/-- A diffeomorphism keeping the ball which is the identity near the sphere, cut off outside. -/
theorem exists_ball_part (K : E3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ E3) (hD : K '' closedBall 0 1 = closedBall 0 1)
    (hS : ∀ᶠ x in 𝓝ˢ (sphere (0 : E3) 1), K x = x) :
    ∃ r : E3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ E3, EqOn r K (closedBall 0 1) ∧
      ∃ C, IsCompact C ∧ C ⊆ ball (0 : E3) 1 ∧ ∀ x ∉ C, r x = x := by
  classical
  obtain ⟨U, hU, hSU, hUK⟩ := eventually_nhdsSet_iff_exists.1 hS
  let part : (E3 → E3) → E3 → E3 := fun W x => if x ∈ closedBall (0 : E3) 1 then W x else x
  have hsm : ∀ W : E3 → E3, ContDiff ℝ ∞ W → (∀ x ∈ U, W x = x) → ContDiff ℝ ∞ (part W) :=
    fun W hW hWU => contDiff_iff_contDiffAt.2 fun x => by
      rcases lt_trichotomy ‖x‖ 1 with hx | hx | hx
      · refine hW.contDiffAt.congr_of_eventuallyEq ?_
        filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hx)] with y hy
        exact if_pos (ball_subset_closedBall hy)
      · refine contDiffAt_id.congr_of_eventuallyEq ?_
        filter_upwards [hU.mem_nhds (hSU (mem_sphere_zero_iff_norm.2 hx))] with y hy
        simp only [part, hWU y hy, ite_self, id_eq]
      · refine contDiffAt_id.congr_of_eventuallyEq ?_
        filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds
          (show x ∈ (closedBall (0 : E3) 1)ᶜ from
            fun h => hx.not_ge (mem_closedBall_zero_iff.1 h))] with y hy
        exact if_neg hy
  have hmem : ∀ x ∈ closedBall (0 : E3) 1,
      K x ∈ closedBall (0 : E3) 1 ∧ K.symm x ∈ closedBall (0 : E3) 1 := fun x hx => by
    refine ⟨hD.le (mem_image_of_mem _ hx), ?_⟩
    obtain ⟨y, hy, rfl⟩ := hD.ge hx
    rwa [K.symm_apply_apply]
  have hUK' : ∀ x ∈ U, K.symm x = x := fun x hx => by
    conv_lhs => rw [← hUK x hx]
    exact K.symm_apply_apply x
  have hinv : ∀ W W' : E3 → E3, (∀ x ∈ closedBall (0 : E3) 1, W x ∈ closedBall (0 : E3) 1) →
      (∀ x, W' (W x) = x) → ∀ x, part W' (part W x) = x := fun W W' hW hWW x => by
    by_cases hx : x ∈ closedBall (0 : E3) 1
    · simp only [part, if_pos hx, if_pos (hW x hx), hWW]
    · simp only [part, if_neg hx]
  refine ⟨⟨⟨part K, part K.symm, hinv _ _ (fun x hx => (hmem x hx).1) K.symm_apply_apply,
      hinv _ _ (fun x hx => (hmem x hx).2) K.apply_symm_apply⟩,
      (hsm K K.contMDiff.contDiff hUK).contMDiff,
      (hsm K.symm K.symm.contMDiff.contDiff hUK').contMDiff⟩, fun x hx => if_pos hx,
    closedBall 0 1 \ U, (isCompact_closedBall _ _).diff hU, fun x hx => ?_, fun x hx => ?_⟩
  · rcases (mem_closedBall_zero_iff.1 hx.1).lt_or_eq with h | h
    · exact mem_ball_zero_iff.2 h
    · exact absurd (hSU (mem_sphere_zero_iff_norm.2 h)) hx.2
  · show part K x = x
    by_cases hxD : x ∈ closedBall (0 : E3) 1
    · simp only [part, if_pos hxD]
      exact hUK x (not_not.1 fun h => hx ⟨hxD, h⟩)
    · exact if_neg hxD

/-- **A positive diffeomorphism which keeps the unit ball is equivalent to one supported inside
it.** -/
theorem exists_markingEquiv_compact_support {k : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)} (hk : IsPositive k)
    (hkD : k '' unitBall = unitBall) :
    ∃ q : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ), MarkingEquiv k q ∧
      ∃ C, IsCompact C ∧ C ⊆ roundBall ∧ ∀ p ∉ C, q p = p := by
  have hK := image_pullCoord hkD
  obtain ⟨h, hh, hev⟩ := exists_ballMotion_eventuallyEq_id (pullCoord k) hk.det_pullCoord hK
  obtain ⟨φ, hφ⟩ := hh.exists_diffeomorph
  let K : E3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ E3 := (pullCoord k).trans φ
  have hKD : K '' closedBall 0 1 = closedBall 0 1 := by
    show (fun x => φ (pullCoord k x)) '' closedBall 0 1 = _
    rw [← image_image (g := φ) (f := pullCoord k), hK, hφ, hh.image_closedBall]
  obtain ⟨r, hr, C, hC, hCb, hrC⟩ := exists_ball_part K hKD (hev.mono fun x hx => by
    show φ (pullCoord k x) = x
    rw [hφ]
    exact hx)
  have h1 : MarkingEquiv k (k.trans (pushCoord φ)) :=
    (MarkingEquiv.of_eqOn fun p _ => rfl).trans ((hh.markingEquiv hφ).comp_right hkD)
  refine ⟨pushCoord r, h1.trans (.of_eqOn fun p hp => ?_), spaceCoord '' C,
    hC.image spaceCoord.continuous, image_subset_iff.2 fun x hx => ?_, fun p hp => ?_⟩
  · rw [← image_spaceCoord_closedBall] at hp
    obtain ⟨x, hx, rfl⟩ := hp
    rw [pushCoord_apply r, spaceCoord.symm_apply_apply, hr hx]
    rfl
  · show sqNorm (spaceCoord x) < 1
    rw [sqNorm_spaceCoord, sq_lt_one_iff₀ (norm_nonneg x)]
    exact mem_ball_zero_iff.1 (hCb hx)
  · rw [pushCoord_apply, hrC _ fun h => hp ⟨_, h, spaceCoord.apply_symm_apply p⟩,
      spaceCoord.apply_symm_apply]

/-- A map which keeps the two sides of the unit sphere on an open set keeps the strict inside. -/
theorem sqNorm_lt_one_iff_of_mem_unitBall_iff {k : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)} {U : Set (ℂ × ℝ)}
    (hU : IsOpen U) (h : ∀ u ∈ U, k u ∈ unitBall ↔ u ∈ unitBall) {u : ℂ × ℝ} (hu : u ∈ U) :
    sqNorm (k u) < 1 ↔ sqNorm u < 1 := by
  constructor
  · intro hlt
    have hopen : IsOpen (U ∩ k ⁻¹' roundBall) :=
      hU.inter (Canon.Alexander.isOpen_roundBall.preimage k.continuous)
    have hsub : U ∩ k ⁻¹' roundBall ⊆ interior unitBall := interior_maximal (fun v hv =>
      (h v hv.1).1 (le_of_lt (show sqNorm (k v) < 1 from hv.2) : k v ∈ unitBall)) hopen
    rw [interior_unitBall] at hsub
    exact hsub ⟨hu, hlt⟩
  · intro hlt
    have hopen : IsOpen (k '' (U ∩ roundBall)) :=
      k.toHomeomorph.isOpenMap _ (hU.inter Canon.Alexander.isOpen_roundBall)
    have hsub : k '' (U ∩ roundBall) ⊆ interior unitBall := interior_maximal
      (image_subset_iff.2 fun v hv =>
        (h v hv.1).2 (le_of_lt (show sqNorm v < 1 from hv.2) : v ∈ unitBall)) hopen
    rw [interior_unitBall] at hsub
    exact hsub ⟨u, ⟨hu, hlt⟩, rfl⟩

/-- **Germs at the cap.** A positive diffeomorphism which near a closed cap of the round sphere
takes the unit ball, and only it, into a marked ball is the germ there of an equivalent marking. -/
theorem exists_markingEquiv_eq_near_cap {a : ℝ} (ha : -1 < a) (ha' : a ≤ 1)
    {φ H : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)} (hφ : IsPositive φ) (hH : IsPositive H)
    (hside : ∀ᶠ u in 𝓝ˢ (roundSphere ∩ {u | a ≤ u.2}), H u ∈ φ '' unitBall ↔ u ∈ unitBall) :
    ∃ φ₂, MarkingEquiv φ φ₂ ∧ φ₂ '' unitBall = φ '' unitBall ∧
      ∀ᶠ u in 𝓝ˢ (roundSphere ∩ {u | a ≤ u.2}), φ₂ u = H u := by
  set A : Set (ℂ × ℝ) := roundSphere ∩ {u | a ≤ u.2}
  set k := H.trans φ.symm
  obtain ⟨U, hU, hAU, hUk⟩ := eventually_nhdsSet_iff_exists.1 hside
  have hk : ∀ u ∈ U, k u ∈ unitBall ↔ u ∈ unitBall := fun u hu => by
    rw [← hUk u hu]
    exact ⟨fun h => ⟨k u, h, φ.apply_symm_apply (H u)⟩, fun ⟨v, hv, hve⟩ => by
      show φ.symm (H u) ∈ unitBall
      rwa [← hve, φ.symm_apply_apply]⟩
  have hlt := fun u (hu : u ∈ U) => sqNorm_lt_one_iff_of_mem_unitBall_iff hU hk hu
  obtain ⟨θ, hθS, hθA⟩ := Canon.Alexander.exists_sphere_germ (h := k) (t := a) ha hU
    hAU (fun u hu => by
      have h1 := hlt u hu
      have h2 : sqNorm (k u) ≤ 1 ↔ sqNorm u ≤ 1 := hk u hu
      constructor <;> intro he
      · exact (h2.1 he.le).antisymm (not_lt.1 fun hc => (h1.2 hc).ne he)
      · exact (h2.2 he.le).antisymm (not_lt.1 fun hc => (h1.1 hc).ne he))
    fun u hu => (hlt u hu).2
  have hp : ((0 : ℂ), (1 : ℝ)) ∈ A :=
    ⟨by simp [roundSphere, sqNorm], ha'⟩
  have hθpos : IsPositive θ :=
    (hH.trans hφ.symm).of_eventuallyEq (hθA.filter_mono (nhds_le_nhdsSet hp))
  have hθD := image_unitBall_of_image_roundSphere hθS
  have hθD' : θ.symm '' unitBall = unitBall := by
    conv_lhs => rw [← hθD]
    exact symm_image_image θ _
  obtain ⟨q, hq, C, hC, hCb, hqC⟩ := exists_markingEquiv_compact_support hθpos.symm hθD'
  have h1 : MarkingEquiv (Diffeomorph.refl 𝓘(ℝ, ℂ × ℝ) (ℂ × ℝ) ∞) (q.trans θ) :=
    (MarkingEquiv.of_eqOn fun p _ => (θ.apply_symm_apply p).symm).trans (hq.comp_left θ)
  have h2 : MarkingEquiv φ ((q.trans θ).trans φ) :=
    (MarkingEquiv.of_eqOn fun p _ => rfl).trans (h1.comp_left φ)
  refine ⟨_, h2, h2.image_eq.symm, ?_⟩
  filter_upwards [hθA, hC.isClosed.isOpen_compl.mem_nhdsSet.2 fun u (hu : u ∈ A) hc =>
    (show sqNorm u < 1 from hCb hc).ne hu.1] with u hu hc
  show φ (θ (q u)) = H u
  rw [hqC u hc, hu]
  exact φ.apply_symm_apply (H u)

/-- A compact thickening of the closed cap above the height `a`. -/
private def thickCap (a δ : ℝ) : Set E3 :=
  {x | 1 - δ ≤ ‖x‖ ∧ ‖x‖ ≤ 1 + δ ∧ (a - δ) * ‖x‖ ≤ x 2}

private theorem isCompact_thickCap (a δ : ℝ) : IsCompact (thickCap a δ) := by
  have h2 : Continuous fun x : E3 => x 2 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous
  refine (isCompact_closedBall (0 : E3) (1 + δ)).of_isClosed_subset ?_
    fun x hx => mem_closedBall_zero_iff.2 hx.2.1
  exact (isClosed_le continuous_const continuous_norm).inter
    ((isClosed_le continuous_norm continuous_const).inter
      (isClosed_le (continuous_const.mul continuous_norm) h2))

/-- A thin compact thickening of the cap lies in a given neighbourhood. -/
private theorem exists_thickCap_subset {a : ℝ} (ha : -1 < a) (ha' : a ≤ 1) {V : Set (ℂ × ℝ)}
    (hV : IsOpen V) (hAV : roundSphere ∩ {u | a ≤ u.2} ⊆ V) :
    ∃ δ > 0, δ < 1 + a ∧ δ < 2 ∧ thickCap a δ ⊆ spaceCoord ⁻¹' V := by
  have hdir : Directed (· ⊇ ·) fun n : ℕ => thickCap a ((1 + a) / ((n : ℝ) + 2)) := by
    refine (Antitone.directed_ge fun m n hmn => ?_)
    intro x hx
    have hmn' : (1 + a) / ((n : ℝ) + 2) ≤ (1 + a) / ((m : ℝ) + 2) :=
      div_le_div_of_nonneg_left (by linarith) (by positivity) (by gcongr)
    obtain ⟨h1, h2, h3⟩ := hx
    exact ⟨by linarith, by linarith, le_trans (by nlinarith [norm_nonneg x]) h3⟩
  obtain ⟨n, hn⟩ := exists_subset_nhds_of_isCompact hdir
    (fun n => isCompact_thickCap a _) (U := spaceCoord ⁻¹' V) fun x hx => by
      have hx' := mem_iInter.1 hx
      have hlim : Tendsto (fun n : ℕ => (1 + a) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
      have h1 : 1 ≤ ‖x‖ := le_of_tendsto (by simpa using (tendsto_const_nhds.sub hlim))
        (Eventually.of_forall fun n => (hx' n).1)
      have h2 : ‖x‖ ≤ 1 := ge_of_tendsto (by simpa using (tendsto_const_nhds.add hlim))
        (Eventually.of_forall fun n => (hx' n).2.1)
      have h3 : a * ‖x‖ ≤ x 2 := le_of_tendsto
        (by simpa using (tendsto_const_nhds.sub hlim).mul_const ‖x‖)
        (Eventually.of_forall fun n => (hx' n).2.2)
      rw [le_antisymm h2 h1, mul_one] at h3
      refine (hV.preimage spaceCoord.continuous).mem_nhds (hAV ⟨?_, h3⟩)
      show sqNorm (spaceCoord x) = 1
      rw [sqNorm_spaceCoord, le_antisymm h2 h1, one_pow]
  have hn2 : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have h1a : 0 < 1 + a := by linarith
  refine ⟨_, div_pos h1a (by positivity), ?_, ?_, hn⟩ <;> rw [div_lt_iff₀ (by positivity)] <;>
    nlinarith

/-- **Paths with a given germ.** Equivalent markings with one germ at a closed cap of the round
sphere are joined by a path of markings with that germ. -/
theorem exists_path_eq_near_cap {a : ℝ} (ha : -1 < a) (ha' : a ≤ 1)
    {φ φ₂ H : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)} (he : MarkingEquiv φ φ₂)
    (hev : ∀ᶠ u in 𝓝ˢ (roundSphere ∩ {u | a ≤ u.2}), φ u = H u ∧ φ₂ u = H u) :
    ∃ Φ : ℝ → (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ), IsDiffeoPath Φ ∧
      (∀ t, Φ t '' unitBall = φ '' unitBall) ∧
      (∃ N, IsOpen N ∧ roundSphere ∩ {u | a ≤ u.2} ⊆ N ∧ ∀ t, ∀ u ∈ N, Φ t u = H u) ∧
      EqOn (Φ 0) φ unitBall ∧ EqOn (Φ 1) φ₂ unitBall := by
  obtain ⟨V, hV, hAV, hVH⟩ := eventually_nhdsSet_iff_exists.1 hev
  set k := φ₂.trans φ.symm
  have hk : MarkingEquiv (Diffeomorph.refl 𝓘(ℝ, ℂ × ℝ) (ℂ × ℝ) ∞) k :=
    (MarkingEquiv.of_eqOn fun p _ => (φ.symm_apply_apply p).symm).trans (he.comp_left φ.symm)
  obtain ⟨Γ, hΓ, hΓD, hΓ0, hΓ1⟩ := hk
  simp only [Diffeomorph.coe_refl, image_id] at hΓD
  have hkD : k '' unitBall = unitBall := hΓ1.image_eq.symm.trans (hΓD 1)
  obtain ⟨δ, hδ, hδ1, hδ2, hsub⟩ := exists_thickCap_subset ha ha' hV hAV
  have hW : IsOpen (spaceCoord ⁻¹' V) := hV.preimage spaceCoord.continuous
  have hKid : ∀ x ∈ spaceCoord ⁻¹' V, pullCoord k x = x := fun x hx => by
    obtain ⟨h1, h2⟩ := hVH _ hx
    show spaceCoord.symm (φ.symm (φ₂ (spaceCoord x))) = x
    rw [h2, ← h1, φ.symm_apply_apply, spaceCoord.symm_apply_apply]
  set A' : Set E3 := thickCap a (δ / 2)
  have hA'sub : A' ⊆ thickCap a δ := fun x ⟨h1, h2, h3⟩ =>
    ⟨by linarith, by linarith, le_trans (by nlinarith [norm_nonneg x]) h3⟩
  obtain ⟨h, hh, hev'⟩ := exists_ballMotionFixing_eventuallyEq_id (pullCoord k)
    (image_pullCoord hkD) (a := a - δ) (b := a - 3 * δ / 4) (by linarith) (by linarith)
    (by linarith)
    (fun x hx hxa => hKid x (hsub (by
      have hn := mem_sphere_zero_iff_norm.1 hx
      exact ⟨by linarith, by linarith, by rw [hn, mul_one]; exact hxa.le⟩)))
    (isCompact_thickCap a (δ / 2)) (fun x ⟨h1, _, h3⟩ => by
      have : 0 < ‖x‖ := by linarith
      nlinarith)
    (eventually_nhdsSet_iff_exists.2 ⟨_, hW, hA'sub.trans hsub, hKid⟩)
  obtain ⟨Φm, hΦm, hΦm', hΦm0, rfl, -, hΦmD, hΦmA⟩ := hh
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at hΦm hΦm'
  let P : ℝ → E3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ E3 := fun t => (pullCoord (Γ t)).trans (Φm t)
  have hPD : ∀ t, P t '' closedBall 0 1 = closedBall 0 1 := fun t => by
    show (fun x => Φm t (pullCoord (Γ t) x)) '' closedBall 0 1 = _
    rw [← image_image (g := Φm t) (f := pullCoord (Γ t)), image_pullCoord (hΓD t), hΦmD]
  let K : E3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ E3 := (pullCoord k).trans (Φm 1)
  have hPK : ∀ x ∈ closedBall (0 : E3) 1, P 1 x = K x ∧ P 0 x = x := fun x hx => by
    have hp : spaceCoord x ∈ unitBall :=
      image_spaceCoord_closedBall.le (mem_image_of_mem _ hx)
    refine ⟨congrArg (fun p => Φm 1 (spaceCoord.symm p)) (hΓ1 hp), ?_⟩
    show Φm 0 (spaceCoord.symm (Γ 0 (spaceCoord x))) = x
    rw [hΓ0 hp, hΦm0]
    exact spaceCoord.symm_apply_apply x
  obtain ⟨r, hr, Kg, hKg, hKgb, hrK⟩ := exists_ball_part K
    (by rw [← EqOn.image_eq fun x hx => (hPK x hx).1, hPD])
    ((hev'.filter_mono (nhdsSet_mono subset_union_left)))
  obtain ⟨hPs, hPs'⟩ := hΓ.contDiff_pullCoord
  have hone : ContDiff ℝ ∞ fun q : ℝ × E3 => (1 - q.1, q.2) :=
    (contDiff_const.sub contDiff_fst).prodMk contDiff_snd
  let R : ℝ → E3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ E3 := fun t => P (1 - t)
  have hPc : ContDiff ℝ ∞ fun q : ℝ × E3 => P q.1 q.2 :=
    hΦm.contDiff.comp (contDiff_fst.prodMk hPs)
  have hPc' : ContDiff ℝ ∞ fun q : ℝ × E3 => (P q.1).symm q.2 :=
    hPs'.comp (contDiff_fst.prodMk hΦm'.contDiff)
  have hR : ContDiff ℝ ∞ fun q : ℝ × E3 => R q.1 q.2 := by
    simpa only [Function.comp_def, R] using hPc.comp hone
  have hR' : ContDiff ℝ ∞ fun q : ℝ × E3 => (R q.1).symm q.2 := by
    simpa only [Function.comp_def, R] using hPc'.comp hone
  have hR0 : EqOn (R 0) r (closedBall 0 1) := fun x hx => by
    show P (1 - 0) x = r x
    rw [sub_zero, (hPK x hx).1, hr hx]
  have hR1 : EqOn (R 1) id (closedBall 0 1) := fun x hx => by
    show P (1 - 1) x = x
    rw [sub_self]
    exact (hPK x hx).2
  obtain ⟨J, hJ, hJ', hJ0, hJ1, C, hC, hCb, hJC⟩ :=
    exists_isotopy_of_ballPath hKg hKgb hrK (Φ := R) hR hR' (fun t => hPD _) hR0 hR1
  let Z : ℝ → E3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ E3 := fun t => (J (1 - t)).trans (Φm t).symm
  have hZD : ∀ t, Z t '' closedBall 0 1 = closedBall 0 1 := fun t => by
    have hJD := image_closedBall_of_eq_off (J (1 - t)) (hCb.trans ball_subset_closedBall)
      (hJC (1 - t))
    show (fun x => (Φm t).symm (J (1 - t) x)) '' closedBall 0 1 = _
    rw [← image_image (g := (Φm t).symm) (f := J (1 - t)), hJD]
    conv_lhs => rw [← hΦmD t, image_image]
    simp
  have hZpath : IsDiffeoPath fun t => pushCoord (Z t) :=
    isDiffeoPath_pushCoord (hΦm'.contDiff.comp (contDiff_fst.prodMk (hJ.comp hone)))
      (hJ'.comp (((contDiff_const.sub contDiff_fst).prodMk hΦm.contDiff)))
  refine ⟨fun t => (pushCoord (Z t)).trans φ, hZpath.trans_const φ, fun t => ?_,
    ⟨V ∩ spaceCoord.symm ⁻¹' (interior A' ∩ Cᶜ),
      hV.inter ((isOpen_interior.inter hC.isClosed.isOpen_compl).preimage
        spaceCoord.symm.continuous), fun u hu => ⟨hAV hu, ?_, ?_⟩, fun t u hu => ?_⟩,
    fun p hp => ?_, fun p hp => ?_⟩
  · rw [image_trans, image_pushCoord (hZD t)]
  · have hx : ‖spaceCoord.symm u‖ = 1 := by
      rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, ← sqNorm_spaceCoord,
        spaceCoord.apply_symm_apply]
      exact hu.1
    have hx2 : a ≤ spaceCoord.symm u 2 := by
      have h2 : a ≤ (spaceCoord (spaceCoord.symm u)).2 := by
        rw [spaceCoord.apply_symm_apply]; exact hu.2
      exact h2
    refine mem_interior.2 ⟨{x | 1 - δ / 2 < ‖x‖ ∧ ‖x‖ < 1 + δ / 2 ∧ (a - δ / 2) * ‖x‖ < x 2},
      fun x ⟨h1, h2, h3⟩ => ⟨h1.le, h2.le, h3.le⟩, ?_, ⟨?_, ?_, ?_⟩⟩
    · exact (isOpen_lt continuous_const continuous_norm).inter
        ((isOpen_lt continuous_norm continuous_const).inter
          (isOpen_lt (continuous_const.mul continuous_norm)
            (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous))
    · linarith
    · linarith
    · rw [hx]; linarith
  · intro hc
    have := mem_ball_zero_iff.1 (hCb hc)
    rw [← sq_lt_one_iff₀ (norm_nonneg _), ← sqNorm_spaceCoord, spaceCoord.apply_symm_apply] at this
    exact this.ne hu.1
  · obtain ⟨huV, huA, huC⟩ := hu
    show φ (spaceCoord ((Φm t).symm (J (1 - t) (spaceCoord.symm u)))) = H u
    rw [hJC _ _ huC, show (Φm t).symm (spaceCoord.symm u) = spaceCoord.symm u from
      ((Φm t).symm_apply_eq).2 (hΦmA t _ (interior_subset huA)).symm,
      spaceCoord.apply_symm_apply]
    exact (hVH u huV).1
  · show φ (spaceCoord ((Φm 0).symm (J (1 - 0) (spaceCoord.symm p)))) = φ p
    rw [sub_zero, hJ1, show (Φm 0).symm (spaceCoord.symm p) = spaceCoord.symm p from
      ((Φm 0).symm_apply_eq).2 (hΦm0 _).symm, spaceCoord.apply_symm_apply]
  · rw [← image_spaceCoord_closedBall] at hp
    obtain ⟨x, hx, rfl⟩ := hp
    show φ (spaceCoord ((Φm 1).symm (J (1 - 1) (spaceCoord.symm (spaceCoord x))))) = _
    rw [sub_self, spaceCoord.symm_apply_apply, hJ0, hr hx,
      show (Φm 1).symm (K x) = pullCoord k x from (Φm 1).symm_apply_apply _, pullCoord_apply,
      spaceCoord.apply_symm_apply]
    exact φ.apply_symm_apply _

end HandleCalculus.Gamma4

end
