/-
A solid torus less parallels of its core, as a manifold with torus ends.
-/
import Canon.Lemmas.Knot.SphereTube
import Canon.Lemmas.Links3.Manifold3.SolidToriLink
import Canon.Lemmas.Links3.Manifold3.ThickTorus
import Canon.Lemmas.Manifold.GluedManifold
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Manifold.Orientation.Sphere
import Canon.Published3.Manifold3.TorusEnds

/-!
# A solid torus with holes

The open solid torus around a great circle of the 3-sphere is the product of the circle and the
plane.  Without the circles over the numbers `0, …, n - 1` of the plane it is a manifold with one
torus end around each of them and an outer one.

## Main definitions

* `Published3.HoledSolidTorus.ring`: the thickened torus over concentric circles of the plane.
* `Published3.holedSolidTorus n`: the solid torus with `n` holes.
-/

open Set
open Filter (Tendsto atTop tendsto_atTop_add_const_left)
open scoped Manifold ContDiff Topology

noncomputable section

namespace Published3

namespace HoledSolidTorus

/-- The thickened torus over the circles about `c` whose radii are given by the function `σ`. -/
def ring (c : ℂ) (σ : ℝ → ℝ) (p : (Circle × Circle) × ℝ) : Circle × ℂ :=
  (p.1.1, c + Real.exp (σ p.2) • (p.1.2 : ℂ))

theorem norm_snd_ring_sub (c : ℂ) (σ : ℝ → ℝ) (p : (Circle × Circle) × ℝ) :
    ‖(ring c σ p).2 - c‖ = Real.exp (σ p.2) := by
  rw [ring, add_sub_cancel_left, norm_smul, Circle.norm_coe, mul_one,
    Real.norm_of_nonneg (Real.exp_pos _).le]

/-- The points over the circles whose parameter has a property. -/
theorem image_ring (c : ℂ) (σ : ℝ → ℝ) (S : ℝ → Prop) :
    ring c σ '' {p | S p.2} = {x | ∃ t, S t ∧ ‖x.2 - c‖ = Real.exp (σ t)} := by
  ext x
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨p.2, hp, norm_snd_ring_sub c σ p⟩
  · rintro ⟨t, ht, hx⟩
    refine ⟨((x.1, Circle.exp (Complex.arg (x.2 - c))), t), ht, Prod.ext rfl ?_⟩
    rw [ring, ← hx, Complex.real_smul, Circle.coe_exp, Complex.norm_mul_exp_arg_mul_I,
      add_sub_cancel]

theorem ring_injective (c : ℂ) {σ : ℝ → ℝ} (hσ : Function.Injective σ) :
    Function.Injective (ring c σ) := by
  rintro ⟨⟨x, y⟩, t⟩ ⟨⟨x', y'⟩, t'⟩ h
  have ht := norm_snd_ring_sub c σ ((x, y), t)
  rw [h, norm_snd_ring_sub, Real.exp_eq_exp] at ht
  obtain rfl := hσ ht
  refine Prod.ext (Prod.ext (congrArg Prod.fst h :) ?_) rfl
  exact Subtype.ext (smul_right_injective ℂ (Real.exp_ne_zero _)
    (add_left_cancel (congrArg Prod.snd h :)))

/-- The thickened torus is smoothly embedded if the derivative of `σ` has no zero. -/
theorem isLocalDiffeomorph_ring (c : ℂ) {σ σ' : ℝ → ℝ} (hσ : ContDiff ℝ ∞ σ)
    (hd : ∀ t, HasDerivAt σ (σ' t) t) (h0 : ∀ t, σ' t ≠ 0) :
    IsLocalDiffeomorph (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ (ring c σ) := by
  let τ : ℂ ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ :=
    { toEquiv := Equiv.addLeft c
      contMDiff_toFun := (contDiff_const.add contDiff_id).contMDiff
      contMDiff_invFun := (contDiff_const.add contDiff_id).contMDiff }
  have h := (Diffeomorph.refl (𝓡 1) Circle ∞).isLocalDiffeomorph.prodMap τ.isLocalDiffeomorph
  intro p
  have h1 := ((ThickTorus.isLocalDiffeomorph_level hσ hd h0 p).comp ((𝓡 1).prod 𝓘(ℝ, ℂ))
    (Circle × ℂ) (ThickTorus.isLocalDiffeomorph_shell _)).comp ((𝓡 1).prod 𝓘(ℝ, ℂ)) (Circle × ℂ)
      (h _)
  convert h1 using 1
  funext q
  refine Prod.ext rfl ?_
  show _ = c + (Real.exp (σ q.2) : ℂ) * (q.1.2 : ℂ)
  rw [← Complex.real_smul]
  rfl

variable {n : ℕ}

/-- The product of the circle and the plane without the numbers `0, …, n - 1`. -/
def region (n : ℕ) : Set (Circle × ℂ) := {x | ∀ j : Fin n, x.2 ≠ (j : ℕ)}

theorem isOpen_region : IsOpen (region n) := by
  simp only [region, ofPred_forall]
  exact isOpen_iInter_of_finite fun j => isOpen_ne_fun continuous_snd continuous_const

/-- The centres of the circles of the ends. -/
def centre (e : Option (Fin n)) : ℂ := e.elim 0 fun j => (j : ℕ)

/-- The radii of the circles of the ends: they grow at the outer end and shrink at the others. -/
def radius : Option (Fin n) → ℝ → ℝ
  | none, t => n + Real.exp t
  | some _, t => (2 * (1 + Real.exp t))⁻¹

theorem radius_pos (e : Option (Fin n)) (t : ℝ) : 0 < radius e t := by
  cases e <;> simp only [radius] <;> positivity

theorem radius_some_lt (j : Fin n) (t : ℝ) : radius (some j) t < 1 / 2 := by
  have h := Real.exp_pos t
  simp only [radius]
  rw [one_div]
  exact inv_strictAnti₀ two_pos (by linarith)

theorem tendsto_radius_none : Tendsto (radius (n := n) none) atTop atTop :=
  tendsto_atTop_add_const_left _ _ Real.tendsto_exp_atTop

theorem tendsto_radius_some (j : Fin n) : Tendsto (radius (some j)) atTop (𝓝[>] 0) :=
  tendsto_inv_atTop_nhdsGT_zero.comp ((tendsto_atTop_add_const_left _ _
    Real.tendsto_exp_atTop).const_mul_atTop two_pos)

/-- The ends of the product of the circle and the plane without the numbers. -/
def modelEnd (e : Option (Fin n)) : (Circle × Circle) × ℝ → Circle × ℂ :=
  ring (centre e) fun t => Real.log (radius e t)

theorem norm_snd_modelEnd_sub (e : Option (Fin n)) (p : (Circle × Circle) × ℝ) :
    ‖(modelEnd e p).2 - centre e‖ = radius e p.2 := by
  rw [modelEnd, norm_snd_ring_sub, Real.exp_log (radius_pos e p.2)]

theorem isLocalDiffeomorph_modelEnd (e : Option (Fin n)) :
    IsLocalDiffeomorph (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ (modelEnd e) := by
  have h : ContDiff ℝ ∞ (radius e) ∧ ∃ r : ℝ → ℝ, ∀ t, HasDerivAt (radius e) (r t) t ∧ r t ≠ 0 := by
    have hp : ∀ t : ℝ, 2 * (1 + Real.exp t) ≠ 0 := fun t => by positivity
    cases e with
    | none => exact ⟨contDiff_const.add Real.contDiff_exp, Real.exp, fun t =>
        ⟨(Real.hasDerivAt_exp t).const_add _, Real.exp_ne_zero t⟩⟩
    | some j =>
      exact ⟨(contDiff_const.mul (contDiff_const.add Real.contDiff_exp)).inv hp, _, fun t =>
        ⟨(((Real.hasDerivAt_exp t).const_add 1).const_mul 2).inv (hp t), by
          have := Real.exp_pos t
          exact div_ne_zero (neg_ne_zero.2 (by positivity)) (pow_ne_zero 2 (hp t))⟩⟩
  obtain ⟨hr, r, hd⟩ := h
  exact isLocalDiffeomorph_ring _ (hr.log fun t => (radius_pos e t).ne')
    (fun t => (hd t).1.log (radius_pos e t).ne') fun t => div_ne_zero (hd t).2 (radius_pos e t).ne'

/-- Different numbers are not less than one apart. -/
theorem eq_of_norm_sub_lt {i j : Fin n} (h : ‖((i : ℕ) : ℂ) - ((j : ℕ) : ℂ)‖ < 1) : i = j := by
  have h1 : |((i : ℕ) : ℤ) - (j : ℕ)| < 1 := by
    rw [← Int.cast_natCast, ← Int.cast_natCast (j : ℕ), ← Int.cast_sub, Complex.norm_intCast] at h
    exact_mod_cast h
  exact Fin.ext (by exact_mod_cast sub_eq_zero.1 (Int.abs_lt_one_iff.1 h1))

/-- The circles of the outer end run around all holes. -/
theorem lt_norm_snd_modelEnd_none (j : Fin n) (p : (Circle × Circle) × ℝ) :
    (j : ℕ) + 1 < ‖(modelEnd (n := n) none p).2‖ := by
  have h := norm_snd_modelEnd_sub (n := n) none p
  rw [centre, Option.elim, sub_zero] at h
  rw [h]
  have h1 : ((j : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast j.2
  exact h1.trans_lt (lt_add_of_pos_right _ (Real.exp_pos _))

theorem norm_snd_modelEnd_some_sub_lt (j : Fin n) (p : (Circle × Circle) × ℝ) :
    ‖(modelEnd (some j) p).2 - (j : ℕ)‖ < 1 / 2 :=
  (norm_snd_modelEnd_sub (some j) p).trans_lt (radius_some_lt j p.2)

theorem modelEnd_none_ne_some (j : Fin n) (p q : (Circle × Circle) × ℝ) :
    modelEnd (n := n) none p ≠ modelEnd (some j) q := fun h => by
  have h1 := lt_norm_snd_modelEnd_none j p
  have h2 := norm_snd_modelEnd_some_sub_lt j q
  rw [← h] at h2
  have h3 := norm_le_norm_sub_add (modelEnd (n := n) none p).2 ((j : ℕ) : ℂ)
  rw [Complex.norm_natCast] at h3
  linarith

theorem radius_injective : ∀ e : Option (Fin n), Function.Injective (radius e)
  | none => fun _ _ h => Real.exp_injective (add_left_cancel h)
  | some _ => fun _ _ h => Real.exp_injective
      (add_left_cancel (mul_left_cancel₀ two_ne_zero (inv_injective h)))

/-- The ends are disjoint and without self-intersections. -/
theorem modelEnd_injective {e e' : Option (Fin n)} {p q : (Circle × Circle) × ℝ}
    (h : modelEnd e p = modelEnd e' q) : e = e' ∧ p = q := by
  have he : e = e' := by
    rcases e with _ | i <;> rcases e' with _ | j
    · rfl
    · exact absurd h (modelEnd_none_ne_some j p q)
    · exact absurd h.symm (modelEnd_none_ne_some i q p)
    · have h1 := norm_snd_modelEnd_some_sub_lt i p
      have h2 := norm_snd_modelEnd_some_sub_lt j q
      rw [h, norm_sub_rev] at h1
      exact congrArg some (eq_of_norm_sub_lt
        ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans_lt (by linarith)))
  subst he
  exact ⟨rfl, ring_injective _ (Real.log_injOn_pos.injective_iff _ (range_subset_iff.2
    (radius_pos e)) |>.2 (radius_injective e)) h⟩

/-- The ends avoid the holes. -/
theorem modelEnd_mem (e : Option (Fin n)) (p : (Circle × Circle) × ℝ) :
    modelEnd e p ∈ region n := fun j h => by
  rcases e with _ | i
  · have h1 := lt_norm_snd_modelEnd_none j p
    rw [h, Complex.norm_natCast] at h1
    linarith
  · have h1 := norm_snd_modelEnd_some_sub_lt i p
    rw [h] at h1
    obtain rfl := eq_of_norm_sub_lt (h1.trans (by norm_num))
    have h2 := norm_snd_modelEnd_sub (some j) p
    rw [h, centre, Option.elim, sub_self, norm_zero] at h2
    exact (radius_pos _ _).ne h2

theorem mem_image_modelEnd (e : Option (Fin n)) (S : ℝ → Prop) (x : Circle × ℂ) :
    x ∈ modelEnd e '' {p | S p.2} ↔ ∃ t, S t ∧ ‖x.2 - centre e‖ = radius e t := by
  rw [modelEnd, image_ring]
  simp only [Real.exp_log (radius_pos e _)]
  rfl

theorem exists_nonneg_eq_add_exp {c ρ : ℝ} : (∃ t, 0 ≤ t ∧ ρ = c + Real.exp t) ↔ c + 1 ≤ ρ := by
  refine ⟨fun ⟨t, ht, h⟩ => h ▸ add_le_add_right (Real.one_le_exp ht) c, fun h => ?_⟩
  exact ⟨Real.log (ρ - c), Real.log_nonneg (by linarith), by rw [Real.exp_log (by linarith)]; ring⟩

theorem exists_pos_eq_add_exp {c ρ : ℝ} : (∃ t, 0 < t ∧ ρ = c + Real.exp t) ↔ c + 1 < ρ := by
  refine ⟨fun ⟨t, ht, h⟩ => h ▸ add_lt_add_right (Real.one_lt_exp_iff.2 ht) c, fun h => ?_⟩
  exact ⟨Real.log (ρ - c), Real.log_pos (by linarith), by rw [Real.exp_log (by linarith)]; ring⟩

theorem eq_radius_some_iff (j : Fin n) {ρ t : ℝ} :
    ρ = radius (some j) t ↔ (2 * ρ)⁻¹ = 1 + Real.exp t := by
  rw [radius, ← inv_inj, inv_inv, mul_inv, inv_mul_eq_iff_eq_mul₀ two_ne_zero]

/-- The closed half of the outer end. -/
theorem mem_image_none_nonneg (x : Circle × ℂ) :
    x ∈ modelEnd (n := n) none '' {p | 0 ≤ p.2} ↔ n + 1 ≤ ‖x.2‖ := by
  rw [mem_image_modelEnd]
  simp only [centre, Option.elim, sub_zero, radius, exists_nonneg_eq_add_exp]

/-- The open half of the outer end. -/
theorem mem_image_none_pos (x : Circle × ℂ) :
    x ∈ modelEnd (n := n) none '' {p | 0 < p.2} ↔ n + 1 < ‖x.2‖ := by
  rw [mem_image_modelEnd]
  simp only [centre, Option.elim, sub_zero, radius, exists_pos_eq_add_exp]

/-- The closed half of the end at a hole. -/
theorem mem_image_some_nonneg (j : Fin n) {x : Circle × ℂ} (hx : x ∈ region n) :
    x ∈ modelEnd (some j) '' {p | 0 ≤ p.2} ↔ ‖x.2 - (j : ℕ)‖ ≤ 1 / 4 := by
  have h : 0 < ‖x.2 - (j : ℕ)‖ := norm_pos_iff.2 (sub_ne_zero.2 (hx j))
  rw [mem_image_modelEnd]
  simp only [eq_radius_some_iff, exists_nonneg_eq_add_exp]
  rw [one_add_one_eq_two, le_inv_comm₀ two_pos (by positivity)]
  constructor <;> intro h1 <;> simp only [centre, Option.elim] at * <;> linarith

/-- The open half of the end at a hole. -/
theorem mem_image_some_pos (j : Fin n) {x : Circle × ℂ} (hx : x ∈ region n) :
    x ∈ modelEnd (some j) '' {p | 0 < p.2} ↔ ‖x.2 - (j : ℕ)‖ < 1 / 4 := by
  have h : 0 < ‖x.2 - (j : ℕ)‖ := norm_pos_iff.2 (sub_ne_zero.2 (hx j))
  rw [mem_image_modelEnd]
  simp only [eq_radius_some_iff, exists_pos_eq_add_exp]
  rw [one_add_one_eq_two, lt_inv_comm₀ two_pos (by positivity)]
  constructor <;> intro h1 <;> simp only [centre, Option.elim] at * <;> linarith

/-- The closed half of an end is closed off the holes. -/
theorem isOpen_region_diff (e : Option (Fin n)) :
    IsOpen (region n \ modelEnd e '' {p | 0 ≤ p.2}) := by
  rcases e with _ | j
  · convert (isOpen_region (n := n)).inter
      (isOpen_lt continuous_snd.norm (continuous_const (y := (n : ℝ) + 1))) using 1
    ext x
    exact and_congr_right fun _ => (mem_image_none_nonneg x).not.trans not_le
  · convert (isOpen_region (n := n)).inter (isOpen_lt (continuous_const (y := (1 / 4 : ℝ)))
      (continuous_snd.sub (continuous_const (y := ((j : ℕ) : ℂ)))).norm) using 1
    ext x
    exact and_congr_right fun hx => (mem_image_some_nonneg j hx).not.trans not_le

/-- Outside the open halves of the ends there is a compact set. -/
theorem isCompact_region_diff :
    IsCompact (region n \ ⋃ e : Option (Fin n), modelEnd e '' {p | 0 < p.2}) := by
  have h : region n \ ⋃ e : Option (Fin n), modelEnd e '' {p | 0 < p.2} =
      univ ×ˢ (Metric.closedBall 0 (n + 1) ∩ ⋂ j : Fin n, {z : ℂ | 1 / 4 ≤ ‖z - (j : ℕ)‖}) := by
    ext x
    simp only [mem_sdiff, mem_iUnion, not_exists, mem_prod, mem_univ, true_and, mem_inter_iff,
      mem_closedBall_zero_iff, mem_iInter, mem_ofPred_eq, Option.forall, mem_image_none_pos, not_lt]
    constructor
    · exact fun ⟨hx, h1, h2⟩ => ⟨h1, fun j => not_lt.1 fun h =>
        h2 j ((mem_image_some_pos j hx).2 h)⟩
    · rintro ⟨h1, h2⟩
      have hx : x ∈ region n := fun j h => by
        have := h2 j
        rw [h, sub_self, norm_zero] at this
        linarith
      exact ⟨hx, h1, fun j h => (h2 j).not_gt ((mem_image_some_pos j hx).1 h)⟩
  rw [h]
  exact isCompact_univ.prod ((isCompact_closedBall _ _).inter_right
    (isClosed_iInter fun j => isClosed_le continuous_const (by fun_prop)))

/-- The solid torus around the great circle. -/
def solidTorus (x : Circle × ℂ) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  Knot.SphereTube.tube 0 0 (Complex.arg (x.1 : ℂ), x.2)

theorem isLocalDiffeomorph_solidTorus :
    IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ solidTorus :=
  (Knot.SphereTube.tube 0).isLocalDiffeomorph_of_apply_exp fun a w =>
    (Knot.SphereTube.tube 0).apply_arg_exp 0 a w

theorem solidTorus_injective : Function.Injective solidTorus := by
  rintro ⟨x, w⟩ ⟨y, w'⟩ h
  obtain ⟨-, rfl, k, hk⟩ := (Knot.SphereTube.tube 0).injective h
  refine Prod.ext ?_ rfl
  rw [← Circle.exp_arg x, ← Circle.exp_arg y]
  exact Circle.exp_eq_exp.2 ⟨k, by linarith⟩

theorem isOpenMap_solidTorus : IsOpenMap solidTorus :=
  isLocalDiffeomorph_solidTorus.isLocalHomeomorph.isOpenMap

/-- The solid torus without the circles over the holes. -/
def opens (n : ℕ) : TopologicalSpace.Opens (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  ⟨solidTorus '' region n, isOpenMap_solidTorus _ isOpen_region⟩

/-- The coordinates of a point of the solid torus with holes. -/
def coord (y : opens n) : Circle × ℂ := y.2.choose

theorem solidTorus_coord (y : opens n) : solidTorus (coord y) = y := y.2.choose_spec.2

theorem coord_injective : Function.Injective (coord (n := n)) := fun y z h =>
  Subtype.ext (by rw [← solidTorus_coord y, h, solidTorus_coord])

theorem coord_mk (x : Circle × ℂ) (h : solidTorus x ∈ opens n) : coord ⟨solidTorus x, h⟩ = x :=
  solidTorus_injective (solidTorus_coord _)

theorem range_coord : range (coord (n := n)) = region n := by
  refine Subset.antisymm (range_subset_iff.2 fun y => y.2.choose_spec.1) fun x hx => ?_
  exact ⟨⟨solidTorus x, mem_image_of_mem _ hx⟩, coord_mk x _⟩

theorem isLocalDiffeomorph_coord :
    IsLocalDiffeomorph (𝓡 3) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ (coord (n := n)) := fun y => by
  refine Manifold.isLocalDiffeomorphAt_of_comp_left solidTorus_injective
    (isLocalDiffeomorph_solidTorus _) ?_
  rw [show solidTorus ∘ coord = Subtype.val from funext (solidTorus_coord (n := n))]
  exact Manifold.isLocalDiffeomorph_subtype_val _ y

/-- Complements in the solid torus with holes correspond to complements in the region. -/
theorem compl_preimage_image (C : Set (Circle × ℂ)) :
    (Subtype.val ⁻¹' (solidTorus '' C) : Set (opens n))ᶜ =
      Subtype.val ⁻¹' (solidTorus '' (region n \ C)) := by
  ext ⟨_, x, hx, rfl⟩
  simp [solidTorus_injective.mem_set_image, hx]

theorem isCompact_compl_preimage_image : IsCompact (Subtype.val ⁻¹' (solidTorus ''
    ⋃ e : Option (Fin n), modelEnd e '' {p | 0 < p.2}) : Set (opens n))ᶜ := by
  rw [compl_preimage_image]
  refine (Topology.IsInducing.subtypeVal (t := (opens n).carrier)).isCompact_preimage'
    (isCompact_region_diff.image isLocalDiffeomorph_solidTorus.contMDiff.continuous) ?_
  rw [Subtype.range_val]
  exact image_mono sdiff_subset

end HoledSolidTorus

/-- The solid torus around a great circle of the 3-sphere, less `n` parallels of its core, as a
manifold with an outer end and one end at each of the parallels. -/
def holedSolidTorus (n : ℕ) : TorusEndedManifold.{0} (Option (Fin n)) where
  carrier := HoledSolidTorus.opens n
  secondCountableTopology :=
    inferInstanceAs (SecondCountableTopology ↥(HoledSolidTorus.opens n).carrier)
  orientation := (Manifold.sphereOrientation 3).restrictOpens (HoledSolidTorus.opens n)
  finite_ends := inferInstance
  torusEnd e p := ⟨HoledSolidTorus.solidTorus (HoledSolidTorus.modelEnd e p),
    mem_image_of_mem _ (HoledSolidTorus.modelEnd_mem e p)⟩
  injective_torusEnd _ _ _ _ h := HoledSolidTorus.modelEnd_injective
    (HoledSolidTorus.solidTorus_injective (congrArg Subtype.val h))
  isLocalDiffeomorph_torusEnd e p := Manifold.isLocalDiffeomorphAt_of_comp_left
    Subtype.val_injective (Manifold.isLocalDiffeomorph_subtype_val _ _)
    ((HoledSolidTorus.isLocalDiffeomorph_modelEnd e p).comp (𝓡 3) _
      (HoledSolidTorus.isLocalDiffeomorph_solidTorus _))
  isClosed_image_torusEnd e := by
    rw [← preimage_image_eq (_ '' _) Subtype.val_injective, ← image_comp]
    show IsClosed (Subtype.val ⁻¹' ((HoledSolidTorus.solidTorus ∘ HoledSolidTorus.modelEnd e) '' _))
    rw [image_comp, ← isOpen_compl_iff, HoledSolidTorus.compl_preimage_image]
    exact (HoledSolidTorus.isOpenMap_solidTorus _
      (HoledSolidTorus.isOpen_region_diff e)).preimage continuous_subtype_val
  isCompact_compl := by
    convert HoledSolidTorus.isCompact_compl_preimage_image (n := n) using 2
    ext y
    simp only [image_iUnion, image_image, mem_iUnion, mem_preimage, mem_image]
    exact exists_congr fun e => exists_congr fun p => and_congr_right fun _ => Subtype.ext_iff

namespace HoledSolidTorus

variable {n : ℕ}

/-- The coordinates of the ends. -/
theorem coord_torusEnd (e : Option (Fin n)) (u v : Circle) (t : ℝ) :
    coord ((holedSolidTorus n).torusEnd e ((u, v), t)) = (u, centre e + radius e t • (v : ℂ)) := by
  refine (coord_mk _ _).trans ?_
  rw [modelEnd, ring, Real.exp_log (radius_pos e t)]

end HoledSolidTorus

end Published3
