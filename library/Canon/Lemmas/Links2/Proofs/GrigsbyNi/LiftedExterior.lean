/-
The lifted exterior of a closed tangle is the exterior of a link in the solid torus.
-/
import Canon.Lemmas.FloerLinks.GrigsbyNi.Levels.Proofs.Slices
import Canon.Lemmas.TopManifold.Basic
import Canon.Manifold3.Exterior

/-!
# The exterior of a closed tangle in a solid torus

In the proofs the exterior of a closed tangle in a solid torus is the compact side of a function on
a manifold which is covered by a solid cylinder without the cores of tubes about the lifted strands
(`FloerLinks.GrigsbyNi.LiftedExterior`).  The strands close up to circles in the solid torus, one
for each cycle of the permutation that continues the strands, and this compact side is an exterior
of the link of these circles in the official sense.

## Main results

* `Published2.Links.GrigsbyNi.isExterior_side`: the compact side is an official exterior.
-/

open Set Metric Function Topology Filter Real

noncomputable section

namespace Published2.Links.GrigsbyNi

open FloerLinks.GrigsbyNi

/-- The plane is homeomorphic to an open disc of radius two in such a way that the unit disc goes to
the unit disc. -/
theorem exists_squeeze : ∃ ρ : ℂ → ℂ, Injective ρ ∧ (∀ w, map ρ (𝓝 w) = 𝓝 (ρ w)) ∧ ρ 0 = 0 ∧
    (∀ w, ‖ρ w‖ < 2) ∧ (∀ w, ‖ρ w‖ < 1 ↔ ‖w‖ < 1) ∧ ball 0 1 ⊆ range ρ := by
  have h3 : (0 : ℝ) < √3 := by positivity
  set a : ℂ ≃ₜ ℂ := Homeomorph.smulOfNeZero (√3)⁻¹ (inv_pos.2 h3).ne' with ha
  set u : OpenPartialHomeomorph ℂ ℂ := OpenPartialHomeomorph.univUnitBall with hu
  set b : ℂ ≃ₜ ℂ := Homeomorph.smulOfNeZero (2 : ℝ) two_ne_zero with hb
  have hnorm : ∀ w, ‖b (u (a w))‖ = 2 * ‖w‖ / √(3 + ‖w‖ ^ 2) := fun w => by
    have h1 : √3 * √(1 + ‖(√3)⁻¹ • w‖ ^ 2) = √(3 + ‖w‖ ^ 2) := by
      rw [← Real.sqrt_mul (by norm_num), norm_smul, mul_pow, norm_inv, Real.norm_eq_abs, inv_pow,
        sq_abs, Real.sq_sqrt (by norm_num)]
      congr 1
      ring
    show ‖(2 : ℝ) • (√(1 + ‖(√3)⁻¹ • w‖ ^ 2))⁻¹ • (√3)⁻¹ • w‖ = _
    rw [← h1, smul_smul, smul_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    field_simp
  have hs : ∀ w : ℂ, 0 < √(3 + ‖w‖ ^ 2) := fun w => by positivity
  have hlt : ∀ w : ℂ, ‖b (u (a w))‖ < 1 ↔ ‖w‖ < 1 := fun w => by
    rw [hnorm, div_lt_one (hs w), Real.lt_sqrt (by positivity)]
    constructor <;> intro h <;> nlinarith [norm_nonneg w]
  have hsource : ∀ w, a w ∈ u.source := fun w => mem_univ (a w)
  refine ⟨fun w => b (u (a w)), fun v w h => ?_, fun w => ?_, ?_, fun w => ?_, hlt, fun v hv => ?_⟩
  · exact a.injective (u.injOn (hsource v) (hsource w) (b.injective h))
  · rw [← b.map_nhds_eq, ← u.map_nhds_eq (hsource w), ← a.map_nhds_eq, Filter.map_map,
      Filter.map_map]
    rfl
  · rw [← norm_eq_zero, hnorm, norm_zero, mul_zero, zero_div]
  · rw [hnorm, div_lt_iff₀ (hs w), mul_lt_mul_iff_right₀ two_pos, Real.lt_sqrt (norm_nonneg w)]
    linarith
  · have h1 : b.symm v ∈ u.target := by
      have h2 : ‖b.symm v‖ = ‖v‖ / 2 := by
        rw [show b.symm v = (2 : ℝ)⁻¹ • v from rfl, norm_smul]
        norm_num
        ring
      refine mem_ball_zero_iff.2 ?_
      rw [h2]
      linarith [mem_ball_zero_iff.1 hv]
    exact ⟨a.symm (u.symm (b.symm v)), by
      simp only [a.apply_symm_apply, u.right_inv h1, b.apply_symm_apply]⟩

/-- The covering of the solid torus by the solid cylinder of radius `r`, the raise by one being the
deck transformation. -/
def wrap (r : ℝ) (p : ℂ × ℝ) : ℂ × Circle := (r⁻¹ • p.1, Circle.exp (2 * π * p.2))

/-- Points of the cylinder with the same image differ by a whole raise. -/
theorem wrap_eq_iff {r : ℝ} (hr : 0 < r) {p q : ℂ × ℝ} :
    wrap r p = wrap r q ↔ ∃ j : ℤ, q = (p.1, p.2 + j) := by
  rw [wrap, wrap, Prod.mk.injEq, (smul_right_injective ℂ (inv_pos.2 hr).ne').eq_iff,
    Circle.exp_eq_exp]
  constructor
  · rintro ⟨h1, j, hj⟩
    refine ⟨-j, Prod.ext h1.symm ?_⟩
    have h2 : 2 * π * (p.2 - q.2 - j) = 0 := by linarith
    have h3 := (mul_eq_zero.1 h2).resolve_left two_pi_pos.ne'
    push_cast
    linarith
  · rintro ⟨j, rfl⟩
    exact ⟨rfl, -j, by push_cast; ring⟩

/-- The line covers the circle. -/
theorem map_turn_nhds (t : ℝ) : map (fun t => Circle.exp (2 * π * t)) (𝓝 t) =
    𝓝 (Circle.exp (2 * π * t)) := by
  rw [← isLocalHomeomorph_circleExp.map_nhds_eq,
    ← show map (fun t => 2 * π * t) (𝓝 t) = 𝓝 (2 * π * t) from
      (Homeomorph.mulLeft₀ (2 * π) two_pi_pos.ne').map_nhds_eq t, Filter.map_map]
  rfl

/-- The covering map is a local homeomorphism. -/
theorem map_wrap_nhds {r : ℝ} (hr : 0 < r) (p : ℂ × ℝ) :
    map (wrap r) (𝓝 p) = 𝓝 (wrap r p) := by
  rw [← Prod.eta (wrap r p), nhds_prod_eq, ← Prod.eta p, nhds_prod_eq]
  exact (Filter.prod_map_map_eq' _ _ _ _).symm.trans (congrArg₂ _
    ((Homeomorph.smulOfNeZero (α := ℂ) r⁻¹ (inv_pos.2 hr).ne').map_nhds_eq p.1) (map_turn_nhds p.2))

/-- Representatives of the cycles of a permutation. -/
theorem exists_cycles {n : ℕ} (σ : Equiv.Perm (Fin n)) : ∃ (m : ℕ) (c : Fin m → Fin n),
    (∀ i, ∃ l, ∃ j : ℤ, (σ ^ j) (c l) = i) ∧ ∀ l l' (j : ℤ), (σ ^ j) (c l) = c l' → l = l' := by
  let e := Finite.equivFin (Quotient (Equiv.Perm.SameCycle.setoid σ))
  refine ⟨_, fun l => (e.symm l).out, fun i => ⟨e ⟦i⟧, ?_⟩, fun l l' j h => ?_⟩
  · show ∃ j : ℤ, (σ ^ j) (e.symm (e ⟦i⟧)).out = i
    rw [e.symm_apply_apply]
    exact @Quotient.mk_out _ (Equiv.Perm.SameCycle.setoid σ) i
  · refine e.symm.injective ?_
    rw [← Quotient.out_eq (e.symm l), ← Quotient.out_eq (e.symm l')]
    exact Quotient.sound ⟨j, h⟩

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] {n : ℕ}
  (X : LiftedExterior N n)

/-- A strand raised by a whole number is a strand. -/
theorem raise_tube (j : ℤ) (i : Fin n) (s : ℝ) (w : ℂ) :
    ((X.tube i (s, w)).1, (X.tube i (s, w)).2 + j) = X.tube ((X.next ^ (-j)) i) (s + j, w) := by
  rw [X.tube_add_int, ← Equiv.Perm.mul_apply, ← zpow_add, add_neg_cancel, zpow_zero]
  rfl

/-- **The exterior of a closed tangle.** For a lifted exterior `X` of the proofs on a Hausdorff
manifold the compact side of `X` is an official exterior, in the solid torus, of the link formed by
the cores of the tubes of `X`. -/
theorem isExterior_side [T2Space N] :
    Manifold3.IsExterior
      {v : closedBall (0 : ℂ) 1 × Circle | ∃ i s, (X.tube i (s, 0)).1 = X.radius • (v.1 : ℂ) ∧
        Circle.exp (2 * π * (X.tube i (s, 0)).2) = v.2} {x : N | 0 ≤ X.side x} := by
  refine ⟨TopManifold.isTopologicalManifold_solidTorus, ?_⟩
  obtain ⟨ρ, hρi, hρ, hρ0, hρ2, hρ1, hρs⟩ := exists_squeeze
  obtain ⟨m, c, hc, hc'⟩ := exists_cycles X.next
  have hr := X.radius_pos
  set P : Fin m → ℕ := fun l => minimalPeriod X.next (c l) with hP
  have hdvd : ∀ l (j : ℤ), (X.next ^ j) (c l) = c l ↔ (P l : ℤ) ∣ j := fun l j =>
    MulAction.zpow_smul_eq_iff_minimalPeriod_dvd (a := X.next) (b := c l)
  have hP0 : ∀ l, (P l : ℝ) ≠ 0 := fun l h => by
    have h1 := (hdvd l (orderOf X.next)).1 (by rw [zpow_natCast, pow_orderOf_eq_one]; rfl)
    rw [Nat.cast_eq_zero.1 h, Nat.cast_zero, zero_dvd_iff, Nat.cast_eq_zero] at h1
    exact (orderOf_pos X.next).ne' h1
  -- the strands of a cycle form one circle
  have hcov : ∀ i s w, ∃ l s', wrap X.radius (X.tube i (s, w)) =
      wrap X.radius (X.tube (c l) (P l * s', w)) := fun i s w => by
    obtain ⟨l, j, rfl⟩ := hc i
    refine ⟨l, (s + j) / P l, (wrap_eq_iff hr).2 ⟨j, ?_⟩⟩
    rw [mul_div_cancel₀ _ (hP0 l), X.tube_add_int]
  have hinj : ∀ l l' s s' v v', ‖v‖ < 2 → ‖v'‖ < 2 → (wrap X.radius (X.tube (c l) (P l * s, v)) =
      wrap X.radius (X.tube (c l') (P l' * s', v')) ↔ l = l' ∧ v = v' ∧ ∃ k : ℤ, s' = s + k) := by
    intro l l' s s' v v' hv hv'
    rw [wrap_eq_iff hr]
    constructor
    · rintro ⟨j, hj⟩
      rw [raise_tube] at hj
      obtain ⟨h1, h2⟩ := X.tube_injective _ _ _ _ hv' hv hj
      obtain rfl := hc' l l' (-j) h1.symm
      obtain ⟨k, hk⟩ := (hdvd l (-j)).1 h1.symm
      refine ⟨rfl, (congrArg Prod.snd h2).symm, -k, ?_⟩
      have h3 : (P l : ℝ) * s' = P l * s + j := congrArg Prod.fst h2
      have h4 : (j : ℝ) = P l * (-k : ℤ) := by
        exact_mod_cast (by linarith : j = P l * (-k))
      rw [h4, ← mul_add] at h3
      exact mul_left_cancel₀ (hP0 l) h3
    · rintro ⟨rfl, rfl, k, rfl⟩
      refine ⟨P l * k, ?_⟩
      rw [raise_tube, (hdvd l _).2 (by simp)]
      congr 2
      push_cast
      ring
  -- the tubes about these circles
  let j : closedBall (0 : ℂ) 1 × Circle → ℂ × Circle := Prod.map Subtype.val id
  have hj : IsEmbedding j := IsEmbedding.subtypeVal.prodMap IsEmbedding.id
  let ν : Fin m × (Circle × ℂ) → closedBall (0 : ℂ) 1 × Circle := fun x =>
    let p := X.tube (c x.1) (P x.1 * (Complex.arg x.2.1 / (2 * π)), ρ x.2.2)
    (⟨X.radius⁻¹ • p.1, by
      rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hr.le,
        inv_mul_le_one₀ hr]
      exact (X.norm_tube_lt _ _ (hρ2 _)).le⟩, Circle.exp (2 * π * p.2))
  have hjν : ∀ l s w, j (ν (l, Circle.exp (2 * π * s), w)) =
      wrap X.radius (X.tube (c l) (P l * s, ρ w)) := fun l s w => by
    refine (hinj _ _ _ _ _ _ (hρ2 _) (hρ2 _)).2 ⟨rfl, rfl, ?_⟩
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp (2 * π * s)))
    refine ⟨-k, ?_⟩
    simp only [hk]
    field_simp
    push_cast
    ring
  have hexp : ∀ θ : Circle, ∃ s : ℝ, Circle.exp (2 * π * s) = θ := fun θ =>
    ⟨Complex.arg θ / (2 * π), by rw [mul_div_cancel₀ _ two_pi_pos.ne', Circle.exp_arg]⟩
  have hν : ∀ x, map (j ∘ ν) (𝓝 x) = 𝓝 (j (ν x)) := by
    rintro ⟨l, θ, w⟩
    obtain ⟨s, rfl⟩ := hexp θ
    have h1 : 𝓝 (l, Circle.exp (2 * π * s), w) =
        map (fun y : ℝ × ℂ => (l, Circle.exp (2 * π * y.1), y.2)) (𝓝 (s, w)) := by
      rw [nhds_prod_eq, nhds_discrete, pure_prod, nhds_prod_eq, nhds_prod_eq, ← map_turn_nhds,
        ← Filter.map_id (f := 𝓝 w), Filter.prod_map_map_eq', Filter.map_map, Filter.map_id]
      rfl
    have h2 : map (fun y : ℝ × ℂ => ((P l : ℝ) * y.1, ρ y.2)) (𝓝 (s, w)) = 𝓝 (P l * s, ρ w) := by
      rw [nhds_prod_eq, nhds_prod_eq]
      exact (Filter.prod_map_map_eq' _ _ _ _).symm.trans
        (congrArg₂ _ ((Homeomorph.mulLeft₀ _ (hP0 l)).map_nhds_eq s) (hρ w))
    obtain ⟨L, hL⟩ := X.exists_hasStrictFDerivAt_tube (c l) (q := (P l * s, ρ w)) (hρ2 w)
    rw [h1, Filter.map_map, hjν, ← map_wrap_nhds hr, ← hL.map_nhds_eq_of_equiv, ← h2,
      Filter.map_map, Filter.map_map]
    exact congrArg (map · _) (funext fun y => hjν l y.1 y.2)
  have hνo : IsOpenEmbedding (j ∘ ν) := by
    refine .of_continuous_injective_isOpenMap
      (continuous_iff_continuousAt.2 fun x => (hν x).le) ?_
      (isOpenMap_iff_nhds_le.2 fun x => (hν x).ge)
    rintro ⟨l, θ, w⟩ ⟨l', θ', w'⟩ h
    obtain ⟨s, rfl⟩ := hexp θ
    obtain ⟨s', rfl⟩ := hexp θ'
    obtain ⟨rfl, h2, k, rfl⟩ := (hinj _ _ _ _ _ _ (hρ2 _) (hρ2 _)).1
      ((hjν l s w).symm.trans (Eq.trans h (hjν l' s' w')))
    refine Prod.ext rfl (Prod.ext (Circle.exp_eq_exp.2 ⟨-k, ?_⟩) (hρi h2))
    push_cast
    ring
  have hνe : IsOpenEmbedding ν := by
    refine ⟨.of_comp (hj.continuous_iff.2 hνo.continuous) hj.continuous hνo.isEmbedding, ?_⟩
    rw [← preimage_image_eq (range ν) hj.injective, ← range_comp]
    exact hνo.isOpen_range.preimage hj.continuous
  have hL : ∀ v p, wrap X.radius p = j v ↔
      p.1 = X.radius • (v.1 : ℂ) ∧ Circle.exp (2 * π * p.2) = v.2 := fun v p => by
    rw [← inv_smul_eq_iff₀ hr.ne']
    exact Prod.mk.injEq _ _ _ _ ▸ Iff.rfl
  have hν0 : ∀ i s w v, ‖w‖ < 1 → wrap X.radius (X.tube i (s, w)) = j v →
      ∃ x : Fin m × (Circle × ℂ), ρ x.2.2 = w ∧ ν x = v := fun i s w v hw h => by
    obtain ⟨l, s', h1⟩ := hcov i s w
    obtain ⟨w', rfl⟩ := hρs (mem_ball_zero_iff.2 hw)
    exact ⟨(l, Circle.exp (2 * π * s'), w'), rfl,
      hj.injective ((hjν l s' w').trans (h1.symm.trans h))⟩
  refine ⟨m, ν, hνe, Set.ext fun v => ⟨?_, ?_⟩, ?_⟩
  · rintro ⟨⟨l, θ, w⟩, rfl, rfl⟩
    obtain ⟨s, rfl⟩ := hexp θ
    refine ⟨c l, P l * s, (hL _ _).1 ?_⟩
    rw [hjν, hρ0]
  · rintro ⟨i, s, h⟩
    obtain ⟨x, hx, rfl⟩ := hν0 i s 0 v (by simp) ((hL _ _).2 h)
    exact ⟨x, hρi (hx.trans hρ0.symm), rfl⟩
  -- the compact side is what remains
  set K := (ν '' {p | ‖p.2.2‖ < 1})ᶜ
  have hK : ∀ v p, wrap X.radius p = j v → (v ∈ K ↔ p ∈ X.liftedSide) := fun v p h => by
    constructor
    · refine fun hv => ⟨?_, fun i q hq hqp => hv ?_⟩
      · rw [((hL v p).1 h).1, norm_smul, Real.norm_of_nonneg hr.le]
        exact mul_le_of_le_one_right hr.le (mem_closedBall_zero_iff.1 v.1.2)
      · obtain ⟨x, hx, rfl⟩ := hν0 i q.1 q.2 v hq (hqp ▸ h)
        exact ⟨x, (hρ1 _).1 (hx ▸ hq), rfl⟩
    · rintro hp ⟨⟨l, θ, w⟩, hw, rfl⟩
      obtain ⟨s, rfl⟩ := hexp θ
      obtain ⟨k, rfl⟩ := (wrap_eq_iff hr).1 ((hjν l s w).symm.trans h.symm)
      exact hp.2 _ (_, ρ w) ((hρ1 w).2 hw) (raise_tube X k _ _ _).symm
  let lift : closedBall (0 : ℂ) 1 × Circle → ℂ × ℝ := fun v =>
    (X.radius • (v.1 : ℂ), Complex.arg v.2 / (2 * π))
  have hlift : ∀ v, wrap X.radius (lift v) = j v := fun v =>
    (hL _ _).2 ⟨rfl, by rw [mul_div_cancel₀ _ two_pi_pos.ne', Circle.exp_arg]⟩
  have hproj : ∀ v p, wrap X.radius p = j v → X.proj (lift v) = X.proj p := fun v p h => by
    obtain ⟨k, hk⟩ := (wrap_eq_iff hr).1 (h.trans (hlift v).symm)
    rw [hk, X.proj_add_int]
  have hside : ∀ p, ‖p.1‖ ≤ X.radius → (∀ i s, X.tube i (s, 0) ≠ p) →
      (0 ≤ X.side (X.proj p) ↔ p ∈ X.liftedSide) := fun p hp h =>
    (X.side_iff p hp h).trans (and_iff_right hp).symm
  have hlift' : ∀ v ∈ K, lift v ∈ X.liftedSide := fun v hv => (hK v _ (hlift v)).1 hv
  let g : K → {x : N | 0 ≤ X.side x} := fun v => ⟨X.proj (lift v),
    (hside _ (hlift' v v.2).1 (X.liftedSide_subset_domain (hlift' v v.2)).2).2 (hlift' v v.2)⟩
  have hg : Continuous g := by
    refine (continuous_iff_continuousAt.2 fun v U hU => ?_).subtype_mk _
    have hc : ContinuousAt X.proj (lift v) := X.contMDiffOn_proj.continuousOn.continuousAt
      (X.isOpen_domain.mem_nhds (X.liftedSide_subset_domain (hlift' v v.2)))
    have h1 : wrap X.radius '' (X.proj ⁻¹' U) ∈ 𝓝 (j v) := by
      rw [← hlift v, ← map_wrap_nhds hr]
      exact image_mem_map (hc hU)
    refine mem_map.2 (mem_of_superset
      ((hj.continuous.comp continuous_subtype_val).continuousAt h1) ?_)
    rintro w ⟨p, hp, h⟩
    rw [mem_preimage, hproj w p h]
    exact hp
  have hgb : Bijective g := by
    refine ⟨fun v w h => Subtype.ext (hj.injective ?_), ?_⟩
    · have hd := fun v : K => (X.liftedSide_subset_domain (hlift' v v.2)).2
      rw [← hlift v, ← hlift w, wrap_eq_iff hr]
      exact X.exists_raise _ _ (hlift' v v.2).1 (hd v) (hlift' w w.2).1 (hd w)
        (congrArg Subtype.val h)
    · rintro ⟨x, hx⟩
      obtain ⟨p, hp, hd, rfl⟩ := X.exists_lift x hx
      let v : closedBall (0 : ℂ) 1 × Circle := (⟨X.radius⁻¹ • p.1, by
        rwa [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hr.le,
          inv_mul_le_one₀ hr]⟩, Circle.exp (2 * π * p.2))
      exact ⟨⟨v, (hK v p rfl).2 ((hside p hp hd).1 hx)⟩, Subtype.ext (hproj v p rfl)⟩
  have : CompactSpace K := isCompact_iff_compactSpace.1 (hνe.isOpenMap _
    (isOpen_lt continuous_snd.snd.norm continuous_const)).isClosed_compl.isCompact
  exact ⟨(hg.homeoOfEquivCompactToT2 (f := Equiv.ofBijective g hgb)).symm⟩

end Published2.Links.GrigsbyNi
