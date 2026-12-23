/-
Lemmas only: a map to the plane that is the disc coordinate near every component of a link.
-/
import Canon.Bridge.Proofs.Knot.CircleTube
import Canon.Bridge.Proofs.Manifold.SurgeryCircleMaps
import Canon.Lemmas.Kirby.TubeTrace
import Canon.Lemmas.Knot.SatelliteFramedTube
import Canon.Lemmas.Topology.Bruschlinsky
import Canon.Other.Proofs.Lemmas.Knot.Linking.MeridianCircleMap

/-!
# The meridian map of a link with adapted tubes

The product over the components of the maps of degree one on their meridians has degree one on
the meridian of every component.  After retwisting the tubes it has degree zero on every parallel,
so it is homotopic to the angle of the discs near the components, and a smooth map of the sphere to
the plane is the disc coordinate of every tube near the component and has norm at least one off the
unit tubes.

## Main results

* `FloerLinks.Detection.exists_discCoordinate`
-/

noncomputable section

open Set Metric Function Filter Topology Canon
open scoped Manifold ContDiff Real

namespace FloerLinks.Detection

/-- Degrees add over finite products of maps of the circle. -/
theorem degree_prod {ι : Type*} (s : Finset ι) (f : ι → C(Circle, Circle)) :
    Circle.degree (∏ i ∈ s, f i) = ∑ i ∈ s, Circle.degree (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Circle.degree_const 1
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, Circle.degree_mul, ih]

/-- A map of the torus to the circle that winds once along the meridian is the meridian angle
turned by a power of the longitude angle and by the exponential of a function. -/
theorem exists_log_torus_of_degree_one (q : C(Circle × Circle, Circle))
    (hd : ∀ f : C(Circle, Circle), (∀ u, f u = q (1, u)) → Circle.degree f = 1) :
    ∃ (m : ℤ) (L : C(Circle × Circle, ℝ)), ∀ p, q p = p.1 ^ m * p.2 * Circle.exp (L p) := by
  let c : C(Circle, Circle) := q.comp ⟨fun z => (z, 1), by fun_prop⟩
  obtain ⟨l, hl⟩ := Circle.exists_eq_exp_comp_of_degree_eq_zero
    (f := ⟨fun z => c z ^ (1 : ℤ) * (ContinuousMap.id Circle) z ^ (-Circle.degree c),
      ((continuous_zpow 1).comp c.continuous).mul (continuous_zpow _)⟩)
    ((Circle.degree_zpow_mul_zpow c (ContinuousMap.id Circle) 1 (-Circle.degree c)).trans
      (by rw [Circle.degree_id]; ring))
  let q' : C(Circle × Circle, Circle) :=
    ⟨fun p => q p * (c p.1 * p.2)⁻¹, by fun_prop⟩
  obtain ⟨L, hL, -⟩ := Circle.exists_log_torus q' (fun z => by simp [q', c]) fun f hf => by
    let f₀ : C(Circle, Circle) := q.comp ⟨fun u => (1, u), by fun_prop⟩
    have e : f = f₀ * (ContinuousMap.const Circle (c 1) * ContinuousMap.id Circle)⁻¹ := by
      ext u
      simp [hf u, f₀, q']
    have h2 := Circle.degree_mul f (ContinuousMap.const Circle (c 1) * ContinuousMap.id Circle)
    rw [show f * (ContinuousMap.const Circle (c 1) * ContinuousMap.id Circle) = f₀ by
      rw [e]; group] at h2
    rw [Circle.degree_mul, Circle.degree_const, Circle.degree_id, hd f₀ fun u => rfl] at h2
    omega
  refine ⟨Circle.degree c, ⟨fun p => l p.1 + L p, by fun_prop⟩, fun p => ?_⟩
  show q p = p.1 ^ Circle.degree c * p.2 * Circle.exp (l p.1 + L p)
  rw [Circle.exp_add, ← hl, hL]
  simp only [ContinuousMap.coe_mk, q', ContinuousMap.id_apply, zpow_one, zpow_neg]
  generalize c p.1 = a, p.1 ^ Circle.degree c = b, q p = x, p.2 = u
  rw [mul_inv]
  calc x = x * (a * a⁻¹) * (b * b⁻¹) * (u * u⁻¹) := by simp
    _ = _ := by ac_rfl

variable {n : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}

/-- Off a component some map to the circle winds once along the meridian of its tube. -/
theorem exists_meridianAngle (T : Knot.Tube L) (i : Fin n) :
    ∃ θ : SphereThree → Circle, ContinuousOn θ (range (L i))ᶜ ∧
      ∀ f : C(Circle, Circle), (∀ u : Circle, f u = θ (T.circleTube i (1, (u : ℂ)))) →
        Circle.degree f = 1 := by
  classical
  let σ : SolidTorus → SphereThree := fun p => T.circleTube i (p.1, p.2)
  have hσ : IsTube σ := ⟨T.circleTube i, T.isOpenEmbedding_circleTube i, fun _ => rfl⟩
  obtain ⟨θ, F, hF, hturn⟩ := hσ.exists_circleMap_meridian
  have hcore : tubeCore σ = range (L i) := by
    rw [← T.range_circleTube_core i]
    rfl
  refine ⟨fun x => if h : x ∈ (tubeCore σ)ᶜ then θ ⟨x, h⟩ else 1, ?_, fun f hf =>
    Circle.degree_eq_of_lift F.continuous (fun t => ?_) (t := 0) ?_⟩
  · rw [← hcore, continuousOn_iff_continuous_domRestrict]
    convert θ.continuous using 1
    funext x
    exact dif_pos x.2
  · rw [hF, hf]
    exact ((dif_pos (t := fun h => θ ⟨_, h⟩) (e := fun _ => (1 : Circle))
      (hσ.torusToCompl (1, Circle.exp t)).2)).symm
  · rw [zero_add, Int.cast_one, one_mul]
    linarith

/-- The product of the meridian angles winds once along the circles of radius three about every
component. -/
theorem exists_productAngle (T : Knot.Tube L) :
    ∃ χ : SphereThree → Circle, ContinuousOn χ (L.complement : Set SphereThree) ∧
      ∀ (j : Fin n) (f : C(Circle, Circle)),
        (∀ u : Circle, f u = χ (T.circleTube j (1, 3 * (u : ℂ)))) → Circle.degree f = 1 := by
  classical
  choose θ hθ hdeg using exists_meridianAngle T
  have hsub : ∀ i, (L.complement : Set SphereThree) ⊆ (range (L i))ᶜ := fun i x hx ⟨t, ht⟩ =>
    (L.mem_complement _).1 hx i t ht
  refine ⟨fun x => ∏ i, θ i x, continuousOn_finsetProd _ fun i _ => (hθ i).mono (hsub i),
    fun j f hf => ?_⟩
  -- a point of the tube of `j` at a nonzero place is on no component
  have hmem : ∀ i (w : ℂ), i ≠ j ∨ w ≠ 0 → T.circleTube j (1, w) ∈ (range (L i))ᶜ := by
    intro i w hiw hcore
    rw [← T.range_circleTube_core i] at hcore
    obtain ⟨z, hz⟩ := hcore
    rcases eq_or_ne i j with rfl | hij
    · have := T.injective_circleTube i hz
      simp only [Prod.mk.injEq] at this
      exact hiw.resolve_left (by simp) this.2.symm
    · exact disjoint_left.1 (T.disjoint_range_circleTube hij) ⟨_, rfl⟩ ⟨_, hz.symm⟩
  have hne : ∀ (r : ℝ) (u : Circle), 1 ≤ r → (r : ℂ) * u ≠ 0 := fun r u hr =>
    mul_ne_zero (by exact_mod_cast (zero_lt_one.trans_le hr).ne') (Circle.coe_ne_zero u)
  have hct := (T.isOpenEmbedding_circleTube j).continuous
  let g : Fin n → C(Circle, Circle) := fun i => ⟨fun u => θ i (T.circleTube j (1, 3 * (u : ℂ))),
    (hθ i).comp_continuous (by fun_prop) fun u =>
      hmem i _ (.inr (by exact_mod_cast hne 3 u (by norm_num)))⟩
  have hfg : f = ∏ i, g i := ContinuousMap.ext fun u => by simp [hf u, g]
  rw [hfg, degree_prod, Finset.sum_eq_single_of_mem j (Finset.mem_univ _) fun i _ hij => ?_]
  · let g₁ : C(Circle, Circle) := ⟨fun u => θ j (T.circleTube j (1, (u : ℂ))),
      (hθ j).comp_continuous (by fun_prop) fun u => hmem j _ (.inr (Circle.coe_ne_zero u))⟩
    rw [← hdeg j g₁ fun u => rfl]
    refine (Circle.degree_eq_of_homotopic ⟨{
      toFun := fun p => θ j (T.circleTube j (1, (((1 : ℝ) + 2 * p.1 : ℝ) : ℂ) * (p.2 : ℂ)))
      continuous_toFun := (hθ j).comp_continuous (by fun_prop) fun p =>
        hmem j _ (.inr (hne _ _ (by linarith [p.1.2.1])))
      map_zero_left := fun u => by simp [g₁]
      map_one_left := fun u => by norm_num [g] }⟩).symm
  · refine (Circle.degree_eq_of_homotopic (g := ContinuousMap.const Circle
      (θ i (T.circleTube j (1, 0)))) ⟨{
      toFun := fun p => θ i (T.circleTube j (1, (((1 : ℝ) - p.1 : ℝ) : ℂ) * (3 * (p.2 : ℂ))))
      continuous_toFun := (hθ i).comp_continuous (by fun_prop) fun p => hmem i _ (.inl hij)
      map_zero_left := fun u => by simp [g]
      map_one_left := fun u => by simp }⟩).trans (Circle.degree_const _)

/-- The circle form of a twisted tube turns the discs by a power of the angle of the core. -/
theorem circleTube_twist (T : Knot.Tube L) (k : Fin n → ℤ) (i : Fin n) (z : Circle) (w : ℂ) :
    (T.twist k).circleTube i (z, w) = T.circleTube i (z, ((z ^ k i : Circle) : ℂ) * w) := by
  have h : Complex.exp (k i * (Complex.arg (z : ℂ) : ℂ) * Complex.I) = ((z ^ k i : Circle) : ℂ) := by
    conv_rhs => rw [← Circle.exp_arg z, Circle.coe_zpow, Circle.coe_exp, ← Complex.exp_int_mul]
    rw [mul_assoc]
  rw [← h]
  rfl

/-- A function of the angles, cut off within radius two, is continuous on the solid torus. -/
theorem continuous_cutoff_mul_torus (L : C(Circle × Circle, ℝ)) {s : ℝ → ℝ} (hs : Continuous s)
    (h0 : ∀ r ≤ 2, s r = 0) :
    Continuous fun p : Circle × ℂ => s ‖p.2‖ * L (p.1, Circle.exp p.2.arg) :=
  continuous_iff_continuousAt.2 fun p => by
    by_cases hp : p.2 = 0
    · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      filter_upwards [(isOpen_lt (continuous_norm.comp continuous_snd)
        (continuous_const (y := (2 : ℝ)))).mem_nhds (show ‖p.2‖ < 2 by simp [hp])] with r hr
      rw [h0 ‖r.2‖ (le_of_lt hr), zero_mul]
    · have hu : ContinuousAt (fun r : Circle × ℂ => Circle.exp r.2.arg) p :=
        (continuousOn_exchangeCircles.continuousAt
          (offCore.isOpen.mem_nhds (show p ∈ offCore from hp))).fst
      exact ((hs.comp (continuous_norm.comp continuous_snd)).continuousAt).mul
        (L.continuous.continuousAt.comp
          (f := fun r : Circle × ℂ => (r.1, Circle.exp r.2.arg)) (continuousAt_fst.prodMk hu))

/-- A link has oriented tubes and a smooth map of the sphere to the plane that is the disc
coordinate in the closed tubes of radius `9/4` and has norm at least one off the open unit tubes. -/
theorem exists_discCoordinate (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) :
    ∃ (T : Knot.Tube L) (Φ : SphereThree → ℂ),
      T.PreservesOrientation (Manifold.sphereOrientation 3) ∧ ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ Φ ∧
      (∀ i z, ∀ w : ℂ, ‖w‖ ≤ 9 / 4 → Φ (T.circleTube i (z, w)) = w) ∧
      ∀ x, x ∉ ⋃ i, T.circleTube i '' (univ ×ˢ ball 0 1) → 1 ≤ ‖Φ x‖ := by
  classical
  obtain ⟨T₀, hT₀, -⟩ :=
    Knot.Tube.exists_preservesOrientation_sphereLinkingNumber_eq L (fun _ => (0 : ℤ))
  obtain ⟨χ, hχ, hdeg⟩ := exists_productAngle T₀
  have hcompl : ∀ (T : Knot.Tube L) i (z : Circle) (w : ℂ), w ≠ 0 →
      T.circleTube i (z, w) ∈ (L.complement : Set SphereThree) := fun T i z w hw => by
    rw [SetLike.mem_coe, L.mem_complement]
    intro k t h
    obtain ⟨y, hy⟩ := (T.range_circleTube_core k).ge (mem_range_self t)
    rcases eq_or_ne k i with rfl | hki
    · exact hw (congrArg Prod.snd (T.injective_circleTube k (h.symm.trans hy.symm)).symm).symm
    · exact disjoint_left.1 (T.disjoint_range_circleTube hki) ⟨_, hy.trans h⟩ (mem_range_self _)
  have h3 : ∀ u : Circle, (3 : ℂ) * u ≠ 0 := fun u =>
    mul_ne_zero (by norm_num) (Circle.coe_ne_zero u)
  let q : Fin n → C(Circle × Circle, Circle) := fun j =>
    ⟨fun p => χ (T₀.circleTube j (p.1, 3 * (p.2 : ℂ))),
      hχ.comp_continuous ((T₀.isOpenEmbedding_circleTube j).continuous.comp (by fun_prop))
        fun p => hcompl T₀ j p.1 _ (h3 p.2)⟩
  choose m Λ₀ hΛ₀ using fun j => exists_log_torus_of_degree_one (q j) fun f hf => hdeg j f hf
  set T := T₀.twist fun j => -m j
  let Λ : Fin n → C(Circle × Circle, ℝ) := fun j =>
    (Λ₀ j).comp ⟨fun p => (p.1, p.1 ^ (-m j) * p.2), by fun_prop⟩
  have hχT : ∀ j z (u : Circle), χ (T.circleTube j (z, 3 * (u : ℂ))) =
      u * Circle.exp (Λ j (z, u)) := fun j z u => by
    rw [circleTube_twist, mul_left_comm, ← Circle.coe_mul]
    refine (hΛ₀ j (z, z ^ (-m j) * u)).trans ?_
    show z ^ m j * (z ^ (-m j) * u) * Circle.exp _ = _
    rw [← mul_assoc (z ^ m j), ← zpow_add, add_neg_cancel, zpow_zero, one_mul]
    rfl
  let s : ℝ → ℝ := fun r => max 0 (min 1 (2 * r - 5))
  let P : Fin n → C(Circle × ℂ, ℂ) := fun j =>
    ⟨fun p => p.2 * ((Circle.exp (s ‖p.2‖ * Λ j (p.1, Circle.exp p.2.arg)) : Circle) : ℂ),
      continuous_snd.mul (continuous_subtype_val.comp (Circle.exp.continuous.comp
        (continuous_cutoff_mul_torus (Λ j) (by fun_prop) fun r hr =>
          max_eq_left ((min_le_right _ _).trans (by linarith)))))⟩
  have hT : ∀ j p, ‖P j p‖ = ‖p.2‖ := fun j p => by
    show ‖p.2 * _‖ = _
    rw [norm_mul, Circle.norm_coe, mul_one]
  let F : SphereThree → ℂ := fun x =>
    if h : ∃ j p, T.circleTube j p = x ∧ ‖p.2‖ ≤ 3 then P h.choose h.choose_spec.choose
    else 3 * (χ x : ℂ)
  have hin : ∀ j p, ‖p.2‖ ≤ 3 → F (T.circleTube j p) = P j p := fun j p hp => by
    have h : ∃ k q, T.circleTube k q = T.circleTube j p ∧ ‖q.2‖ ≤ 3 := ⟨j, p, rfl, hp⟩
    have hj : h.choose = j := by_contra fun hne => disjoint_left.1
      (T.disjoint_range_circleTube hne) ⟨_, h.choose_spec.choose_spec.1⟩ (mem_range_self _)
    show dite _ _ _ = _
    rw [dif_pos h]
    generalize h.choose_spec.choose = q', h.choose_spec.choose_spec.1 = e at *
    revert q'
    rw [hj]
    exact fun q' e => congrArg (P j) (T.injective_circleTube j e)
  let W : Option (Fin n) → Set SphereThree := fun o =>
    o.elim (⋃ j, T.circleTube j '' (univ ×ˢ ball 0 3))ᶜ
      fun j => T.circleTube j '' (univ ×ˢ closedBall 0 3)
  have hout : ∀ x ∈ W none, F x = 3 * (χ x : ℂ) := fun x hx => by
    by_cases h : ∃ j p, T.circleTube j p = x ∧ ‖p.2‖ ≤ 3
    · obtain ⟨j, ⟨z, w⟩, rfl, hp⟩ := h
      have h3' : ‖w‖ = 3 := hp.antisymm (not_lt.1 fun hlt =>
        hx (mem_iUnion.2 ⟨j, (z, w), ⟨trivial, mem_ball_zero_iff.2 hlt⟩, rfl⟩))
      have hw : (3 : ℂ) * ((Circle.exp w.arg : Circle) : ℂ) = w := by
        rw [Circle.coe_exp]
        simpa [h3'] using Complex.norm_mul_exp_arg_mul_I w
      rw [hin j _ hp]
      show w * _ = _
      conv_rhs => rw [← hw, hχT, Circle.coe_mul, ← mul_assoc, hw]
      norm_num [s, h3']
    · exact dif_neg h
  have hnotmem : W none ⊆ (L.complement : Set SphereThree) := fun x hx => by
    rw [SetLike.mem_coe, L.mem_complement]
    intro k t h
    obtain ⟨y, hy⟩ := (T.range_circleTube_core k).ge (mem_range_self t)
    exact hx (mem_iUnion.2 ⟨k, (y, 0), ⟨trivial, mem_ball_self (by norm_num)⟩, hy.trans h⟩)
  have hFc : Continuous F := by
    refine (locallyFinite_of_finite W).continuous (eq_univ_of_forall fun a => ?_) (fun o => ?_)
      fun o => ?_
    · by_cases ha : a ∈ ⋃ j, T.circleTube j '' (univ ×ˢ ball 0 3)
      · obtain ⟨j, hj⟩ := mem_iUnion.1 ha
        exact mem_iUnion.2 ⟨some j, image_mono (prod_mono subset_rfl ball_subset_closedBall) hj⟩
      · exact mem_iUnion.2 ⟨none, ha⟩
    · cases o with
      | none => exact (isOpen_iUnion fun j => (T.isOpenEmbedding_circleTube j).isOpenMap _
          (isOpen_univ.prod isOpen_ball)).isClosed_compl
      | some j => exact ((isCompact_univ.prod (isCompact_closedBall _ _)).image
          (T.isOpenEmbedding_circleTube j).continuous).isClosed
    · cases o with
      | none => exact (continuousOn_const.mul
          (continuous_subtype_val.comp_continuousOn (hχ.mono hnotmem))).congr hout
      | some j =>
        have hinv : ContinuousOn (invFun (T.circleTube j)) (range (T.circleTube j)) :=
          (T.isOpenEmbedding_circleTube j).isInducing.continuousOn_iff.2
            (continuousOn_id.congr fun x hx => invFun_eq hx)
        refine ((P j).continuous.comp_continuousOn
          (hinv.mono (image_subset_range _ _))).congr ?_
        rintro _ ⟨p, ⟨-, hp⟩, rfl⟩
        rw [hin j p (mem_closedBall_zero_iff.1 hp), comp_apply,
          leftInverse_invFun (T.injective_circleTube j) p]
  set S := ⋃ j, T.circleTube j '' (univ ×ˢ closedBall 0 (9 / 4))
  set U := ⋃ j, T.circleTube j '' (univ ×ˢ ball 0 (5 / 2))
  have hFU : ∀ j (p : Circle × ℂ), ‖p.2‖ ≤ 5 / 2 → F (T.circleTube j p) = p.2 := fun j p hp => by
    rw [hin j p (by linarith)]
    have : s ‖p.2‖ = 0 := max_eq_left ((min_le_right _ _).trans (by linarith))
    simp [P, this]
  obtain ⟨G, hG, hGS, -⟩ := hFc.exists_contMDiff_approx_and_eqOn (𝓡 3) (⊤ : ℕ∞)
    (ε := fun _ => (1 : ℝ)) continuous_const (fun _ => one_pos)
    (isClosed_iUnion_of_finite fun j => ((isCompact_univ.prod (isCompact_closedBall _ _)).image
      (T.isOpenEmbedding_circleTube j).continuous).isClosed : IsClosed S)
    ((isOpen_iUnion fun j => (T.isOpenEmbedding_circleTube j).isOpenMap _
      (isOpen_univ.prod isOpen_ball) : IsOpen U).mem_nhdsSet.2 (iUnion_mono fun j =>
        image_mono (prod_mono subset_rfl (closedBall_subset_ball (by norm_num)))))
    (fun x hx => by
      obtain ⟨j, p, ⟨-, hp⟩, rfl⟩ := mem_iUnion.1 hx
      refine ContMDiffAt.contMDiffWithinAt ?_
      have hl := T.isLocalDiffeomorph_circleTube j p
      refine (contMDiff_snd.contMDiffAt.comp _ hl.localInverse_contMDiffAt).congr_of_eventuallyEq ?_
      have hp' : hl.localInverse (T.circleTube j p) = p :=
        hl.localInverse_left_inv hl.localInverse_mem_target
      filter_upwards [hl.localInverse.open_source.mem_nhds hl.localInverse_mem_source,
        hl.localInverse_contMDiffAt.continuousAt.preimage_mem_nhds (hp'.symm ▸
          (isOpen_univ.prod isOpen_ball).mem_nhds
            (show p ∈ (univ : Set Circle) ×ˢ ball (0 : ℂ) (5 / 2) from ⟨trivial, hp⟩))] with y h1 h2
      conv_lhs => rw [← hl.localInverse_right_inv h1]
      exact hFU j _ (le_of_lt (mem_ball_zero_iff.1 h2.2)))
  refine ⟨T, G, T₀.preservesOrientation_twist_sphere hT₀ _, G.contMDiff, fun i z w hw => ?_,
    fun x hx => ?_⟩
  · rw [hGS (mem_iUnion.2 ⟨i, (z, w), ⟨trivial, mem_closedBall_zero_iff.2 hw⟩, rfl⟩),
      hFU i (z, w) (le_trans hw (by norm_num))]
  · by_cases hxS : x ∈ S
    · obtain ⟨j, ⟨z, w⟩, ⟨-, hw⟩, rfl⟩ := mem_iUnion.1 hxS
      rw [mem_closedBall_zero_iff] at hw
      rw [hGS (mem_iUnion.2 ⟨j, (z, w), ⟨trivial, mem_closedBall_zero_iff.2 hw⟩, rfl⟩),
        hFU j (z, w) (le_trans hw (by norm_num))]
      exact not_lt.1 fun h => hx (mem_iUnion.2 ⟨j, (z, w), ⟨trivial, mem_ball_zero_iff.2 h⟩, rfl⟩)
    · have hF9 : 9 / 4 ≤ ‖F x‖ := by
        by_cases h : ∃ j p, T.circleTube j p = x ∧ ‖p.2‖ ≤ 3
        · obtain ⟨j, p, rfl, hp⟩ := h
          rw [hin j p hp, hT]
          exact le_of_not_ge fun h => hxS (mem_iUnion.2
            ⟨j, p, ⟨trivial, mem_closedBall_zero_iff.2 h⟩, rfl⟩)
        · rw [show F x = _ from dif_neg h, norm_mul, Circle.norm_coe]
          norm_num
      have h1 : dist (G x) (F x) < 1 := hG x
      rw [dist_eq_norm] at h1
      linarith [norm_le_norm_add_norm_sub' (F x) (G x), norm_sub_rev (G x) (F x)]

end FloerLinks.Detection

end
