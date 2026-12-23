/-
Dehn filling of the truncated model of a cusp with a hyperbolic solid torus.
-/
import Canon.Lemmas.Hyperbolic.TruncatedTorus
import Canon.Lemmas.Links2.CuspSurgery.Holonomy
import Canon.Lemmas.Manifold3.FillingInterior
import Canon.Manifold3.CoefficientFilling

/-!
# Dehn filling of a cusp

Let `N` be the model of a rank two cusp, the quotient of hyperbolic 3-space by the translations by
`a` and `b`, truncated at height one. In the deformation with the parameter `w`, where `w (p a + q
b) = 2 π i` for coprime integers `p` and `q`, the developing map sends `N` to the complement of a
tube about the closed geodesic of the quotient of hyperbolic 3-space by a loxodromic transformation.
So this quotient is obtained from `N` by gluing in a solid torus whose meridian has the slope `(p,
q)`.

## Main definitions and results

* `Hyperbolic.TruncatedCusp.boundaryTori`, `Hyperbolic.TruncatedCusp.homeomorphInterior`: the
  boundary torus of `N`, with its parametrisation, and the interior of `N`.
* `Hyperbolic.CuspFilling.isDehnFillingVia_map`: the gluing.
* `Hyperbolic.CuspFilling.isFilling_orbit`: the quotient is the manifold with the coefficient `(p,
  q)`.
-/

open Matrix Topology
open scoped Manifold

noncomputable section

namespace Hyperbolic

namespace CuspFilling

section Map

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X}
  (hΓ : ∀ γ ∈ S.Γ, ∃ c : ℂ, ∀ p : UpperHalfSpace, γ p = UpperHalfSpace.mk (p.z + c) p.t p.t_pos)
  {a b w : ℂ} (hS : ∀ γ : UpperHalfSpace ≃ᵢ UpperHalfSpace,
    γ ∈ S.Γ ↔ ∃ m n : ℤ, γ = translation (m * a + n * b)) (hwa : w * a = 2 * Real.pi * Complex.I)
  (hL : (w * b).re ≠ 0)

include hΓ hS hwa in
/-- If `w a = 2 π i`, the deformed cusp is embedded as an open subset in the quotient of hyperbolic
3-space by the holonomy group. -/
theorem isOpenEmbedding_map : IsOpenEmbedding (map S w b hL) := by
  have hw : w ≠ 0 := left_ne_zero_of_mul (hwa ▸ Complex.two_pi_I_ne_zero)
  have ha : Complex.exp (w * a) = 1 := by rw [hwa, Complex.exp_two_pi_mul_I]
  have hmap : map S w b hL ∘ S.proj = (model w b hL).proj ∘ cuspDev w :=
    funext fun p => map_proj hΓ hS hw ha hL p
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap ?_ ?_ fun U hU => ?_
  · refine (S.proj_isOpenMap.isQuotientMap S.proj_continuous S.proj_surj).continuous_iff.2 ?_
    rw [hmap]
    exact (model w b hL).proj_continuous.comp (continuous_cuspDev w)
  · intro x y hxy
    obtain ⟨x, rfl⟩ := S.proj_surj x
    obtain ⟨y, rfl⟩ := S.proj_surj y
    rw [map_proj hΓ hS hw ha hL, map_proj hΓ hS hw ha hL] at hxy
    obtain ⟨g, hg, hgx⟩ := (model w b hL).proj_eq_iff_exists_mem.1 hxy
    obtain ⟨γ, rfl⟩ := (exists_hol_eq_iff hΓ hS hw ha g).2 hg
    obtain ⟨n, hn⟩ := (cuspDev_eq_cuspDev_iff hw).1 ((cuspDev_apply hΓ w γ x).trans hgx)
    have h2π : 2 * Real.pi * Complex.I / w = a := by rw [← hwa, mul_div_cancel_left₀ _ hw]
    have h1 : translation (n * a) ∈ S.Γ := (hS _).2 ⟨n, 0, by simp⟩
    rw [h2π] at hn
    rw [← S.proj_apply_of_mem γ.2 x, hn, S.proj_apply_of_mem h1]
  · rw [← Set.image_preimage_eq U S.proj_surj, ← Set.image_comp, hmap, Set.image_comp]
    exact (model w b hL).proj_isOpenMap _ ((isLocalHomeomorph_cuspDev w).isOpenMap _
      (hU.preimage S.proj_continuous))

include hΓ hS hwa in
/-- The images of the points with heights in a given set. -/
theorem exists_proj_cuspDev_eq_iff (P : ℝ → Prop) (y : UpperHalfSpace) :
    (∃ x : UpperHalfSpace, P x.t ∧ (model w b hL).proj (cuspDev w x) = (model w b hL).proj y) ↔
      w * y.z + 1 ≠ 0 ∧ P (y.t / ‖w * y.z + 1‖) := by
  have hw : w ≠ 0 := left_ne_zero_of_mul (hwa ▸ Complex.two_pi_I_ne_zero)
  have ha : Complex.exp (w * a) = 1 := by rw [hwa, Complex.exp_two_pi_mul_I]
  constructor
  · rintro ⟨x, hx, hxy⟩
    obtain ⟨g, hg, rfl⟩ := (model w b hL).proj_eq_iff_exists_mem.1 hxy
    obtain ⟨γ, rfl⟩ := (exists_hol_eq_iff hΓ hS hw ha g).2 hg
    obtain ⟨u, hu⟩ := hΓ γ γ.2
    have h1 : (DevelopingPair.cuspDeformation hΓ w).hol γ (cuspDev w x) =
        cuspDev w ((γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) x) := (cuspDev_apply hΓ w γ x).symm
    have h2 := mul_cuspDev_z_add_one_ne w ((γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) x)
    rw [h1]
    refine ⟨h2, ?_⟩
    rw [cuspDev_t_eq, mul_div_cancel_left₀ _ (norm_ne_zero_iff.2 h2), hu, UpperHalfSpace.mk_t]
    exact hx
  · rintro ⟨h1, h2⟩
    obtain ⟨x, -, rfl⟩ := (image_cuspDev_setOf_lt_t hw 0).ge ⟨h1, by rw [mul_zero]; exact y.t_pos⟩
    rw [cuspDev_t_eq, mul_div_cancel_left₀ _ (norm_ne_zero_iff.2 h1)] at h2
    exact ⟨x, h2, rfl⟩

end Map

section SolidTorus

/-- The point `ζ` of the disc at the place `s` of the tube about the vertical geodesic over `-1 /
w`: the discs are those at the height `1 / √(1 + |w|²)`, moved by the transformations with the
complex lengths `s L`. -/
def tubePoint (w L ζ : ℂ) (s : ℝ) : UpperHalfSpace :=
  UpperHalfSpace.mk ((ζ * Complex.exp (s * L) / (√(1 + ‖w‖ ^ 2) : ℝ) - 1) / w)
    (Real.exp (s * L.re) / √(1 + ‖w‖ ^ 2)) (by positivity)

/-- The complex coordinate of a point of the tube. -/
theorem mul_tubePoint_z_add_one {w : ℂ} (hw : w ≠ 0) (L ζ : ℂ) (s : ℝ) :
    w * (tubePoint w L ζ s).z + 1 = ζ * Complex.exp (s * L) / (√(1 + ‖w‖ ^ 2) : ℝ) := by
  rw [tubePoint, UpperHalfSpace.mk_z, mul_div_cancel₀ _ hw, sub_add_cancel]

variable {w b : ℂ} (hw : w ≠ 0)

include hw in
/-- The holonomy of the translation by `b` moves the tube forward by one period. -/
theorem moebius_tubePoint (ζ : ℂ) (s : ℝ) : moebius (cuspHolMatrix w b) (tubePoint w (w * b) ζ s) =
    tubePoint w (w * b) ζ (s + 1) := by
  refine UpperHalfSpace.ext ?_ ?_
  · have h1 := cuspHolMatrix_smul_z_add hw b (tubePoint w (w * b) ζ s)
    have h2 := mul_tubePoint_z_add_one hw (w * b) ζ s
    have h3 := mul_tubePoint_z_add_one hw (w * b) ζ (s + 1)
    have h4 : Complex.exp ((s + 1 : ℝ) * (w * b)) =
        Complex.exp (w * b) * Complex.exp (s * (w * b)) := by
      rw [← Complex.exp_add]
      push_cast
      ring_nf
    refine mul_left_cancel₀ hw (add_right_cancel (b := 1) ?_)
    rw [h3, h4]
    change w * (cuspHolMatrix w b • tubePoint w (w * b) ζ s).z + 1 = _
    have h5 : w * (cuspHolMatrix w b • tubePoint w (w * b) ζ s).z + 1 =
        Complex.exp (w * b) * (w * (tubePoint w (w * b) ζ s).z + 1) := by
      field_simp at h1
      linear_combination h1
    rw [h5, h2]
    ring
  · refine (cuspHolMatrix_smul_t w b _).trans ?_
    rw [Complex.norm_exp, tubePoint, tubePoint, UpperHalfSpace.mk_t, UpperHalfSpace.mk_t, add_mul,
      Real.exp_add, one_mul]
    ring

include hw in
/-- The powers of the holonomy of the translation by `b` move the tube by integers. -/
theorem zpow_moebius_tubePoint (ζ : ℂ) (s : ℝ) (n : ℤ) :
    (moebius (cuspHolMatrix w b) ^ n) (tubePoint w (w * b) ζ s) =
      tubePoint w (w * b) ζ (s + n) := by
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [add_comm, _root_.zpow_one_add, IsometryEquiv.mul_apply, ih, moebius_tubePoint hw]
    push_cast
    ring_nf
  | pred n ih =>
    apply (moebius (cuspHolMatrix w b)).injective
    rw [← IsometryEquiv.mul_apply, ← _root_.zpow_one_add, show 1 + (-(n : ℤ) - 1) = -n by ring, ih,
      moebius_tubePoint hw]
    push_cast
    ring_nf

/-- The solid torus in the quotient of hyperbolic 3-space by the holonomy group: a tube about the
closed geodesic. -/
def tube (w b : ℂ) (hL : (w * b).re ≠ 0) (x : Metric.closedBall (0 : ℂ) 1 × Circle) :
    MulAction.orbitRel.Quotient (Subgroup.zpowers (moebius (cuspHolMatrix w b))) UpperHalfSpace :=
  (model w b hL).proj (tubePoint w (w * b) x.1 (Complex.arg x.2 / (2 * Real.pi)))

variable (hL : (w * b).re ≠ 0)

include hw in
/-- The fibres of the projection on the tube. -/
theorem proj_tubePoint_eq_iff {ζ ζ' : ℂ} {s s' : ℝ} :
    (model w b hL).proj (tubePoint w (w * b) ζ s) =
        (model w b hL).proj (tubePoint w (w * b) ζ' s') ↔ ζ = ζ' ∧ ∃ n : ℤ, s' = s + n := by
  have hr : 0 < √(1 + ‖w‖ ^ 2) := by positivity
  constructor
  · intro h
    obtain ⟨_, ⟨n, rfl⟩, hn⟩ := (model w b hL).proj_eq_iff_exists_mem.1 h
    have h1 : tubePoint w (w * b) ζ (s + n) = tubePoint w (w * b) ζ' s' :=
      (zpow_moebius_tubePoint hw ζ s n).symm.trans hn
    have h2 : s + n = s' := by
      have h3 := congrArg UpperHalfSpace.t h1
      rw [tubePoint, tubePoint, UpperHalfSpace.mk_t, UpperHalfSpace.mk_t, div_left_inj' hr.ne',
        Real.exp_eq_exp] at h3
      exact mul_right_cancel₀ hL h3
    refine ⟨?_, n, h2.symm⟩
    have h4 := mul_tubePoint_z_add_one hw (w * b) ζ (s + n)
    rw [h1, h2, mul_tubePoint_z_add_one hw, div_left_inj' (Complex.ofReal_ne_zero.2 hr.ne')] at h4
    exact (mul_right_cancel₀ (Complex.exp_ne_zero _) h4).symm
  · rintro ⟨rfl, n, rfl⟩
    rw [← zpow_moebius_tubePoint hw]
    exact ((model w b hL).proj_apply_of_mem ⟨n, rfl⟩ _).symm

include hw in
/-- The value of the tube map at `(ζ, e ^ (2πis))`. -/
theorem tube_exp (ζ : Metric.closedBall (0 : ℂ) 1) (s : ℝ) :
    tube w b hL (ζ, Circle.exp (2 * Real.pi * s)) =
      (model w b hL).proj (tubePoint w (w * b) ζ s) := by
  have hpi := Real.pi_pos
  obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp (2 * Real.pi * s))).symm
  refine (proj_tubePoint_eq_iff hw hL).2 ⟨rfl, n, ?_⟩
  dsimp only
  revert hn
  generalize Complex.arg ((Circle.exp (2 * Real.pi * s) : Circle) : ℂ) = θ
  intro hn
  field_simp
  linarith

include hw in
/-- The tube is a closed subset that is homeomorphic to the solid torus. -/
theorem isClosedEmbedding_tube : IsClosedEmbedding (tube w b hL) := by
  have := (model w b hL).t2Space_and_secondCountableTopology.1
  have hexp : ∀ v : Circle, ∃ s : ℝ, Circle.exp (2 * Real.pi * s) = v := fun v =>
    ⟨Complex.arg v / (2 * Real.pi), by rw [mul_div_cancel₀ _ (by positivity), Circle.exp_arg]⟩
  refine Continuous.isClosedEmbedding ?_ ?_
  · have hq : IsOpenQuotientMap fun s : ℝ => Circle.exp (2 * Real.pi * s) :=
      IsOpenQuotientMap.comp ⟨fun u => ⟨_, Circle.exp_arg u⟩, Circle.exp.continuous,
        Circle.isCoveringMap_exp.isLocalHomeomorph.isOpenMap⟩
        (Homeomorph.mulLeft₀ (2 * Real.pi) (by positivity)).isOpenQuotientMap
    rw [(IsOpenQuotientMap.id.prodMap hq).isQuotientMap.continuous_iff]
    have e : tube w b hL ∘ Prod.map id (fun s : ℝ => Circle.exp (2 * Real.pi * s)) =
        fun x : Metric.closedBall (0 : ℂ) 1 × ℝ =>
          (model w b hL).proj (tubePoint w (w * b) x.1 x.2) :=
      funext fun x => tube_exp hw hL x.1 x.2
    rw [e]
    exact (model w b hL).proj_continuous.comp (Continuous.subtype_mk (by fun_prop) _)
  · rintro ⟨ζ, v⟩ ⟨ζ', v'⟩ h
    obtain ⟨s, rfl⟩ := hexp v
    obtain ⟨s', rfl⟩ := hexp v'
    rw [tube_exp hw, tube_exp hw] at h
    obtain ⟨h1, n, rfl⟩ := (proj_tubePoint_eq_iff hw hL).1 h
    refine Prod.ext (Subtype.ext h1) (Circle.exp_eq_exp.2 ⟨-n, ?_⟩)
    push_cast
    ring

end SolidTorus

section Gluing

variable {a b w : ℂ} (h : LinearIndependent ℝ ![a, b])
  (hΓ : ∀ γ ∈ (cuspModel a b h).Γ, ∃ c : ℂ, ∀ p : UpperHalfSpace,
    γ p = UpperHalfSpace.mk (p.z + c) p.t p.t_pos)
  {c : ℂ} {p q : ℤ} (hS : ∀ γ : UpperHalfSpace ≃ᵢ UpperHalfSpace, γ ∈ (cuspModel a b h).Γ ↔
    ∃ m n : ℤ, γ = translation (m * (p * a + q * b) + n * c))
  (hw : w * (p * a + q * b) = 2 * Real.pi * Complex.I) (hL : (w * c).re ≠ 0)

include hΓ hS hw in
/-- Let `N` be the model of a cusp, truncated at height one. The quotient of hyperbolic 3-space by
the holonomy group of the deformed cusp is obtained from `N` by gluing in a solid torus with the
slope `(p, q)`. -/
theorem isDehnFillingVia_map : Manifold3.IsDehnFillingVia
    (fun x : TruncatedCusp a b h => map (cuspModel a b h) w c hL x.val)
    (fun _ : Fin 1 => Set.range (TruncatedCusp.torus : _ → TruncatedCusp a b h))
    (fun _ u => TruncatedCusp.torus (u ^ p, u ^ q)) := by
  have hw0 : w ≠ 0 := left_ne_zero_of_mul (hw ▸ Complex.two_pi_I_ne_zero)
  have ha : Complex.exp (w * (p * a + q * b)) = 1 := by rw [hw, Complex.exp_two_pi_mul_I]
  have hmap (x : UpperHalfSpace) : map (cuspModel a b h) w c hL ((cuspModel a b h).proj x) =
      (model w c hL).proj (cuspDev w x) := map_proj hΓ hS hw0 ha hL x
  set j := fun x : TruncatedCusp a b h => map (cuspModel a b h) w c hL x.val with hj
  have hjmk (x : UpperHalfSpace) (hx : x.t ≤ 1) :
      j (TruncatedCusp.mk x hx) = (model w c hL).proj (cuspDev w x) := hmap x
  -- the image of the truncated cusp
  have hN (y : UpperHalfSpace) :
      (model w c hL).proj y ∈ Set.range j ↔ y.t ≤ ‖w * y.z + 1‖ := by
    have h1 : (model w c hL).proj y ∈ Set.range j ↔ ∃ x : UpperHalfSpace, x.t ≤ 1 ∧
        (model w c hL).proj (cuspDev w x) = (model w c hL).proj y := by
      constructor
      · rintro ⟨⟨_, x, hx, rfl⟩, hxy⟩
        exact ⟨x, hx, (hmap x).symm.trans hxy⟩
      · rintro ⟨x, hx, hxy⟩
        exact ⟨TruncatedCusp.mk x hx, (hmap x).trans hxy⟩
    rw [h1, exists_proj_cuspDev_eq_iff hΓ hS hw hL fun t => t ≤ 1]
    by_cases h0 : w * y.z + 1 = 0
    · simp [h0, y.t_pos]
    · simp [h0, div_le_one (norm_pos_iff.2 h0)]
  -- the image of its boundary
  have hT (y : UpperHalfSpace) :
      (model w c hL).proj y ∈ j '' Set.range TruncatedCusp.torus ↔ y.t = ‖w * y.z + 1‖ := by
    have h1 : (model w c hL).proj y ∈ j '' Set.range TruncatedCusp.torus ↔
        ∃ x : UpperHalfSpace, x.t = 1 ∧
          (model w c hL).proj (cuspDev w x) = (model w c hL).proj y := by
      rw [TruncatedCusp.range_torus, ← ModelWithCorners.compl_interior]
      constructor
      · rintro ⟨⟨_, x, hx, rfl⟩, hx', hxy⟩
        rw [TruncatedCusp.interior_eq] at hx'
        exact ⟨x, le_antisymm hx (not_lt.1 fun hlt => hx' ⟨x, hlt, rfl⟩), (hmap x).symm.trans hxy⟩
      · rintro ⟨x, hx, hxy⟩
        exact ⟨TruncatedCusp.mk x hx.le, TruncatedCusp.mk_notMem_interior hx, (hmap x).trans hxy⟩
    rw [h1, exists_proj_cuspDev_eq_iff hΓ hS hw hL fun t => t = 1]
    by_cases h0 : w * y.z + 1 = 0
    · simp [h0, y.t_pos.ne']
    · simp [h0, div_eq_one_iff_eq (norm_ne_zero_iff.2 h0)]
  -- the points of the solid torus
  have hr : 0 < √(1 + ‖w‖ ^ 2) := by positivity
  have hV (y : UpperHalfSpace) : ∃ (ζ : ℂ) (s : ℝ), y = tubePoint w (w * c) ζ s := by
    refine ⟨(w * y.z + 1) * (√(1 + ‖w‖ ^ 2) : ℝ) *
      Complex.exp (-((Real.log (y.t * √(1 + ‖w‖ ^ 2)) / (w * c).re : ℝ) * (w * c))),
      Real.log (y.t * √(1 + ‖w‖ ^ 2)) / (w * c).re, UpperHalfSpace.ext ?_ ?_⟩
    · refine mul_left_cancel₀ hw0 (add_right_cancel (b := 1) ?_)
      rw [mul_tubePoint_z_add_one hw0, mul_assoc _ (Complex.exp _), ← Complex.exp_add,
        neg_add_cancel, Complex.exp_zero, mul_one,
        mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.2 hr.ne')]
    · rw [tubePoint, UpperHalfSpace.mk_t, div_mul_cancel₀ _ hL, Real.exp_log (mul_pos y.t_pos hr),
        mul_div_cancel_right₀ _ hr.ne']
  have hVnorm (ζ : ℂ) (s : ℝ) : ‖w * (tubePoint w (w * c) ζ s).z + 1‖ =
      ‖ζ‖ * (tubePoint w (w * c) ζ s).t := by
    rw [mul_tubePoint_z_add_one hw0, tubePoint, UpperHalfSpace.mk_t, norm_div, norm_mul,
      Complex.norm_exp, Complex.norm_real, Real.norm_of_nonneg hr.le, Complex.re_ofReal_mul,
      mul_div]
  have hexp (v : Circle) : ∃ s : ℝ, Circle.exp (2 * Real.pi * s) = v :=
    ⟨Complex.arg v / (2 * Real.pi), by rw [mul_div_cancel₀ _ (by positivity), Circle.exp_arg]⟩
  refine ⟨fun _ => tube w c hL, ?_, fun _ => isClosedEmbedding_tube hw0 hL,
    fun i k hik => absurd (Subsingleton.elim i k) hik, ?_, fun _ => ?_, fun _ => ?_, fun _ u => ?_⟩
  · refine ⟨(isOpenEmbedding_map hΓ hS hw hL).isEmbedding.comp TruncatedCusp.isEmbedding_val, ?_⟩
    rw [← ((model w c hL).proj_isOpenMap.isQuotientMap (model w c hL).proj_continuous
      (model w c hL).proj_surj).isClosed_preimage]
    have h1 : (model w c hL).proj ⁻¹' Set.range j = {y | y.t ≤ ‖w * y.z + 1‖} := Set.ext hN
    have hz : Continuous fun y : UpperHalfSpace => y.z :=
      continuous_fst.comp UpperHalfSpace.continuous_coords
    have ht : Continuous fun y : UpperHalfSpace => y.t :=
      continuous_snd.comp UpperHalfSpace.continuous_coords
    exact h1 ▸ isClosed_le ht (by fun_prop)
  · refine Set.eq_univ_of_forall fun x => ?_
    obtain ⟨y, rfl⟩ := (model w c hL).proj_surj x
    by_cases hy : y.t ≤ ‖w * y.z + 1‖
    · exact Or.inl ((hN y).2 hy)
    · obtain ⟨ζ, s, rfl⟩ := hV y
      rw [hVnorm, not_le, mul_lt_iff_lt_one_left (UpperHalfSpace.t_pos _)] at hy
      exact Or.inr (Set.mem_iUnion.2 ⟨0, _,
        tube_exp hw0 hL ⟨ζ, mem_closedBall_zero_iff.2 hy.le⟩ s⟩)
  · ext x
    constructor
    · rintro ⟨hx, ⟨ζ, v⟩, rfl⟩
      obtain ⟨s, rfl⟩ := hexp v
      beta_reduce at hx ⊢
      rw [tube_exp hw0] at hx ⊢
      rw [hN, hVnorm, le_mul_iff_one_le_left (UpperHalfSpace.t_pos _)] at hx
      rw [hT, hVnorm, le_antisymm (mem_closedBall_zero_iff.1 ζ.2) hx, one_mul]
    · intro hx
      refine ⟨Set.image_subset_range _ _ hx, ?_⟩
      obtain ⟨y, rfl⟩ := (model w c hL).proj_surj x
      obtain ⟨ζ, s, rfl⟩ := hV y
      rw [hT, hVnorm, right_eq_mul₀ (UpperHalfSpace.t_pos _).ne'] at hx
      exact ⟨_, tube_exp hw0 hL ⟨ζ, mem_closedBall_zero_iff.2 hx.le⟩ s⟩
  · ext x
    constructor
    · rintro ⟨⟨ζ, v⟩, hζ, rfl⟩
      obtain ⟨s, rfl⟩ := hexp v
      have hζ' : ‖(ζ : ℂ)‖ = 1 := hζ
      beta_reduce
      rw [tube_exp hw0, hT, hVnorm, hζ', one_mul]
    · intro hx
      obtain ⟨y, rfl⟩ := (model w c hL).proj_surj x
      obtain ⟨ζ, s, rfl⟩ := hV y
      rw [hT, hVnorm, right_eq_mul₀ (UpperHalfSpace.t_pos _).ne'] at hx
      exact ⟨_, hx, tube_exp hw0 hL ⟨ζ, mem_closedBall_zero_iff.2 hx.le⟩ s⟩
  · obtain ⟨s, rfl⟩ := hexp u
    have ht : (UpperHalfSpace.mk (s * (p * a + q * b)) 1 one_pos).t = 1 := UpperHalfSpace.mk_t ..
    have h1 : (TruncatedCusp.torus (Circle.exp (2 * Real.pi * s) ^ p,
        Circle.exp (2 * Real.pi * s) ^ q) : TruncatedCusp a b h) = TruncatedCusp.mk _ ht.le := by
      rw [← Circle.exp_intCast_mul, ← Circle.exp_intCast_mul,
        show (p : ℝ) * (2 * Real.pi * s) = 2 * Real.pi * (s * p) by ring,
        show (q : ℝ) * (2 * Real.pi * s) = 2 * Real.pi * (s * q) by ring, TruncatedCusp.torus_exp]
      refine TruncatedCusp.ext (congrArg (cuspModel a b h).proj (UpperHalfSpace.ext ?_ rfl))
      change ((s * p : ℝ) : ℂ) * a + ((s * q : ℝ) : ℂ) * b = s * (p * a + q * b)
      push_cast
      ring
    have h2 : cuspDev w (UpperHalfSpace.mk (s * (p * a + q * b)) 1 one_pos) =
        tubePoint w (w * c) (Circle.exp (2 * Real.pi * s)) 0 := by
      have h3 : Complex.exp (w * (s * (p * a + q * b))) = Circle.exp (2 * Real.pi * s) := by
        rw [Circle.coe_exp, ← mul_left_comm, hw]
        push_cast
        ring_nf
      refine UpperHalfSpace.ext ?_ ?_
      · refine mul_left_cancel₀ hw0 (add_right_cancel (b := 1) ?_)
        rw [mul_tubePoint_z_add_one hw0, mul_cuspDev_z_add_one, UpperHalfSpace.mk_z, ht, h3]
        simp
      · rw [cuspDev_t, UpperHalfSpace.mk_z, ht, h3, Circle.norm_coe, tubePoint, UpperHalfSpace.mk_t]
        simp
    have h4 := tube_exp hw0 hL (Manifold3.solidTorusMeridian (Circle.exp (2 * Real.pi * s))).1 0
    rw [mul_zero, Circle.exp_zero] at h4
    beta_reduce
    rw [h1, hjmk, h2]
    exact h4

end Gluing

end CuspFilling

variable {a b : ℂ} (h : LinearIndependent ℝ ![a, b])

/-- The boundary torus of the truncated model of a cusp, with its parametrisation. -/
def TruncatedCusp.boundaryTori : Manifold3.BoundaryTori (TruncatedCusp a b h) 1 where
  torus _ := TruncatedCusp.torus
  isEmbedding _ := TruncatedCusp.isEmbedding_torus
  disjoint i j hij := absurd (Subsingleton.elim i j) hij
  iUnion_range := by rw [Set.iUnion_const, TruncatedCusp.range_torus]

/-- The homeomorphism of the model of a cusp onto the interior of the truncated model. -/
def TruncatedCusp.homeomorphInterior :
    MulAction.orbitRel.Quotient (Subgroup.closure {translation a, translation b}) UpperHalfSpace ≃ₜ
      (𝓡∂ 3).interior (TruncatedCusp a b h) :=
  TruncatedCusp.isEmbedding_incl.toHomeomorph.trans (Homeomorph.setCongr TruncatedCusp.range_incl)

/-- Let `p` and `q` be coprime integers, with `u p + v q = 1`, and let `w (p a + q b) = 2 π i`. The
Dehn filling of the truncated model of a cusp with the coefficient `(p, q)` is the quotient of
hyperbolic 3-space by the holonomy of the translation by `u b - v a` in the deformation with the
parameter `w`. -/
theorem CuspFilling.isFilling_orbit {p q u v : ℤ} (huv : u * p + v * q = 1) {w : ℂ}
    (hw : w * (p * a + q * b) = 2 * Real.pi * Complex.I) :
    (TruncatedCusp.boundaryTori h).IsFilling (fun _ => ((p, q) : ℤ × ℤ))
      (MulAction.orbitRel.Quotient
        (Subgroup.zpowers (moebius (cuspHolMatrix w (u * b - v * a)))) UpperHalfSpace) := by
  have hΓ : ∀ γ ∈ (cuspModel a b h).Γ, ∃ c : ℂ, ∀ p : UpperHalfSpace,
      γ p = UpperHalfSpace.mk (p.z + c) p.t p.t_pos := fun γ hγ => by
    obtain ⟨m, n, hp⟩ := mem_closure_pair_translation_iff.1 hγ
    exact ⟨_, hp⟩
  have hbd : Set.range (TruncatedCusp.torus : _ → TruncatedCusp a b h) =
      TopManifold.boundary 3 (TruncatedCusp a b h) := by
    rw [TopManifold.boundary_eq_modelBoundary, TruncatedCusp.range_torus]
  have hfill := (isDehnFillingVia_map h hΓ (mem_cuspModel_iff h huv) hw
    (re_mul_ne_zero h huv hw)).isDehnFilling_of_subset_boundary TruncatedCusp.isTopologicalManifold
      fun _ => hbd.le
  exact ⟨fun _ => (p, q), fun _ => ⟨rfl, u, v, huv⟩, _, inferInstance,
    (Manifold3.isDehnFilling_subtype_iff fun _ => OnePoint.coe_ne_infty _).2 hfill,
    hfill.nonempty_homeomorph_compl_boundary (by rw [Set.iUnion_const, hbd])⟩

end Hyperbolic
