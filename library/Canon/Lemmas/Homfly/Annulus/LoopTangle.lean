/-
Loops of configurations as framed tangles in the thickened annulus.
-/
import Canon.Homfly.SurfaceSkein
import Canon.Lemmas.Braid.ClosedBraid.Link
import Canon.Lemmas.Braid.ConfLoop

/-!
# Loops of configurations as framed tangles in the thickened annulus

A loop of configurations of points of the open half-plane (`Braid.IsConfLoop`), with the radius
`r` moved to `1 + r / (1 + r)`, winds inside the open annulus `1 < ‖w‖ < 2` times the line.  With
the vertical field it is a framed tangle without ends in the thickened surface of every `F` whose
interior contains that annulus.  Its isotopy class (`Homfly.AnnulusLoop.loopClass`) depends only
on the framed points, so neither on the numbering of the strands nor on the parametrisations, and
homotopic loops have the same class.

## Main definitions

* `Homfly.AnnulusLoop.squash`: the increasing map `r ↦ 1 + r / (1 + r)` onto `(1, 2)`.
* `Homfly.AnnulusLoop.loopPoints r z`: the framed points of the strands.
* `Homfly.AnnulusLoop.loopClass`: the isotopy class of a loop.

## Main results

* `Homfly.AnnulusLoop.mk_eq_loopClass`: a tangle with the framed points of the loop has its class.
* `Homfly.AnnulusLoop.loopClass_relabel`, `Homfly.AnnulusLoop.loopClass_eq_of_confHomotopic`.
-/

noncomputable section

namespace Homfly

namespace AnnulusLoop

open Set Braid Braid.ClosedBraid
open scoped ContDiff

variable {n : ℕ}

/-- The increasing bijection `r ↦ 1 + r / (1 + r)` of the positive reals onto the interval
`(1, 2)`. -/
def squash (r : ℝ) : ℝ := 1 + r / (1 + r)

/-- The squashed radius of a positive radius is greater than `1`. -/
theorem one_lt_squash {r : ℝ} (h : 0 < r) : 1 < squash r := by
  unfold squash
  have : 0 < r / (1 + r) := by positivity
  linarith

/-- The squashed radius of a positive radius is less than `2`. -/
theorem squash_lt_two {r : ℝ} (h : 0 < r) : squash r < 2 := by
  unfold squash
  have : r / (1 + r) < 1 := (div_lt_one (by linarith)).2 (by linarith)
  linarith

/-- Squashing is strictly increasing on positive radii. -/
theorem squash_lt_squash {r r' : ℝ} (hr : 0 < r) (h : r < r') : squash r < squash r' := by
  have h' : 0 < r' := hr.trans h
  unfold squash
  rw [add_lt_add_iff_left, div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-- Squashing is injective on positive radii. -/
theorem squash_injective {r r' : ℝ} (hr : 0 < r) (hr' : 0 < r') (h : squash r = squash r') :
    r = r' := by
  rcases lt_trichotomy r r' with hlt | he | hgt
  · exact absurd h (squash_lt_squash hr hlt).ne
  · exact he
  · exact absurd h (squash_lt_squash hr' hgt).ne'

/-- A smooth positive function stays smooth when it is squashed. -/
theorem contDiff_squash {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ}
    (hf : ContDiff ℝ ∞ f) (hpos : ∀ x, 0 < f x) : ContDiff ℝ ∞ fun x => squash (f x) :=
  contDiff_const.add (hf.div (contDiff_const.add hf) fun x => (by linarith [hpos x]))

/-- The radius and the height at the angle `θ` of the squashed strand `a`. -/
def squashPos (r z : Fin n → ℝ → ℝ) (a : Fin n) (θ : ℝ) : ℝ × ℝ :=
  (squash (r a θ), z a θ)

/-- The framed points of the squashed strands of a loop, with the vertical field. -/
def loopPoints (r z : Fin n → ℝ → ℝ) :
    Set (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :=
  ⋃ a, framedPointsOn (fun θ => cyl (squashPos r z a θ) θ) (fun _ => vertical) univ

/-- The framed points of a curve run at a constant positive speed over the whole line are those
of the curve. -/
theorem framedPointsOn_comp_mul (γ f : ℝ → EuclideanSpace ℝ (Fin 3)) {c : ℝ} (hc : 0 < c) :
    framedPointsOn (fun t => γ (c * t)) (fun t => f (c * t)) univ = framedPointsOn γ f univ := by
  have hd : ∀ t, deriv (fun t => γ (c * t)) t = c • deriv γ (c * t) := fun t => by
    rw [deriv_comp_mul_left]
  ext q
  constructor
  · rintro ⟨t, -, a, e, b, ha, he, rfl⟩
    refine ⟨c * t, mem_univ _, a * c, e, b * c, mul_pos ha hc, he, ?_⟩
    simp only [hd, smul_smul]
  · rintro ⟨t, -, a, e, b, ha, he, rfl⟩
    refine ⟨t / c, mem_univ _, a / c, e, b / c, div_pos ha hc, he, ?_⟩
    have h1 : c * (t / c) = t := by field_simp
    simp only [hd, h1, smul_smul, div_mul_cancel₀ _ hc.ne']

/-- The framed points of a curve moved along the parameter line are those of the curve. -/
theorem framedPointsOn_comp_add (γ f : ℝ → EuclideanSpace ℝ (Fin 3)) (c : ℝ) :
    framedPointsOn (fun t => γ (t + c)) (fun t => f (t + c)) univ = framedPointsOn γ f univ := by
  ext q
  constructor
  · rintro ⟨t, -, a, e, b, ha, he, rfl⟩
    exact ⟨t + c, mem_univ _, a, e, b, ha, he, by simp [deriv_comp_add_const]⟩
  · rintro ⟨t, -, a, e, b, ha, he, rfl⟩
    exact ⟨t - c, mem_univ _, a, e, b, ha, he, by simp [deriv_comp_add_const]⟩

variable {π : Equiv.Perm (Fin n)} {r z : Fin n → ℝ → ℝ}

/-- A full turn carries the squashed strand `a` to the squashed strand `π a`. -/
theorem squashPos_add_two_pi (h : IsConfLoop π r z) (a : Fin n) (θ : ℝ) :
    squashPos r z a (θ + 2 * Real.pi) = squashPos r z (π a) θ := by
  simp only [squashPos, h.shift_r, h.shift_z]

/-- The squashed radius and the height of a strand depend smoothly on the angle. -/
theorem contDiff_squashPos (h : IsConfLoop π r z) (a : Fin n) :
    ContDiff ℝ ∞ (squashPos r z a) :=
  (contDiff_squash (h.contDiff_r a) (h.pos a)).prodMk (h.contDiff_z a)

/-- Distinct squashed strands never meet. -/
theorem squashPos_injective (h : IsConfLoop π r z) (θ : ℝ) :
    Function.Injective fun a => squashPos r z a θ := fun a b hab =>
  h.inj θ a b (squash_injective (h.pos a θ) (h.pos b θ) (congrArg Prod.fst hab))
    (congrArg Prod.snd hab)

/-- The squashed radii lie between `1` and `2`. -/
theorem squashPos_pos (h : IsConfLoop π r z) (a : Fin n) (θ : ℝ) :
    0 < (squashPos r z a θ).1 :=
  zero_lt_one.trans (one_lt_squash (h.pos a θ))

/-- Strands of one cycle have the same framed points. -/
theorem framedPointsOn_sameCycle (h : IsConfLoop π r z) {a b : Fin n} (hab : π.SameCycle a b) :
    framedPointsOn (fun θ => cyl (squashPos r z a θ) θ) (fun _ => vertical) univ =
      framedPointsOn (fun θ => cyl (squashPos r z b θ) θ) (fun _ => vertical) univ := by
  obtain ⟨j, rfl⟩ := hab
  have h1 : (fun θ => cyl (squashPos r z ((π ^ j) a) θ) θ) =
      fun t => (fun θ => cyl (squashPos r z a θ) θ) (t + j * (2 * Real.pi)) := by
    funext t
    simp only [cyl_add_int_mul_two_pi,
      apply_add_int_mul_two_pi π (squashPos r z) (squashPos_add_two_pi h)]
  rw [h1]
  exact (framedPointsOn_comp_add (fun θ => cyl (squashPos r z a θ) θ) (fun _ => vertical) _).symm

/-- The angular speed of the closed curve through a slot, for parameters of period `1`. -/
def turnSpeed (π : Equiv.Perm (Fin n)) (a : Fin n) : ℝ :=
  Function.minimalPeriod π a * (2 * Real.pi)

/-- The angular speed of a closed curve is positive. -/
theorem turnSpeed_pos (π : Equiv.Perm (Fin n)) (a : Fin n) : 0 < turnSpeed π a := by
  have : (0 : ℝ) < Function.minimalPeriod π a := by exact_mod_cast minimalPeriod_pos π a
  unfold turnSpeed
  positivity

/-- The framed curves of a loop through the base slots `f`, parametrised with period `1` and
carrying the vertical field. -/
def curves (π : Equiv.Perm (Fin n)) (r z : Fin n → ℝ → ℝ) {m : ℕ} (f : Fin m → Fin n) :
    FramedCurves :=
  ⟨0, m, fun i => (fun _ => i.elim0, fun _ => i.elim0), fun j =>
    (fun t => cyl (squashPos r z (f j) (turnSpeed π (f j) * t)) (turnSpeed π (f j) * t),
      fun _ => vertical)⟩

/-- The framed points of the curves of a loop are those of its strands. -/
theorem points_curves (h : IsConfLoop π r z) {m : ℕ} {f : Fin m → Fin n}
    (hf : ∀ k : Fin n, ∃! c : Fin m, π.SameCycle (f c) k) :
    (curves π r z f).points = loopPoints r z := by
  have key : ∀ j : Fin m, framedPointsOn ((curves π r z f).2.2.2 j).1
      ((curves π r z f).2.2.2 j).2 univ =
      framedPointsOn (fun θ => cyl (squashPos r z (f j) θ) θ) (fun _ => vertical) univ := fun j =>
    framedPointsOn_comp_mul (fun θ => cyl (squashPos r z (f j) θ) θ) (fun _ => vertical)
      (turnSpeed_pos π (f j))
  have h0 : (⋃ i : Fin 0, framedPointsOn ((curves π r z f).2.2.1 i).1
      ((curves π r z f).2.2.1 i).2 (Icc 0 1)) = ∅ := by
    simp
  show (⋃ i : Fin 0, _) ∪ (⋃ j : Fin m, _) = _
  rw [h0, empty_union, iUnion_congr key]
  refine subset_antisymm (iUnion_subset fun j => subset_iUnion
    (fun a => framedPointsOn (fun θ => cyl (squashPos r z a θ) θ) (fun _ => vertical) univ)
    (f j)) (iUnion_subset fun a => ?_)
  obtain ⟨c, hc, -⟩ := hf a
  rw [← framedPointsOn_sameCycle h hc]
  exact subset_iUnion (fun j => framedPointsOn (fun θ => cyl (squashPos r z (f j) θ) θ)
    (fun _ => vertical) univ) c

/-- The vertical vector is nowhere tangent to a strand that turns around the axis. -/
theorem vertical_ne_smul_deriv {P : ℝ → ℝ × ℝ} (hP : ContDiff ℝ ∞ P)
    (hpos : ∀ θ, 0 < (P θ).1) {d : ℝ} (hd : 0 < d) (t a : ℝ) :
    vertical ≠ a • deriv (fun t : ℝ => cyl (P (d * t)) (d * t)) t := by
  intro h
  have h0 : (0 : ℝ) = a * deriv (fun t : ℝ => cyl (P (d * t)) (d * t)) t 0 := by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
    simpa [vertical] using this
  have h1 : (0 : ℝ) = a * deriv (fun t : ℝ => cyl (P (d * t)) (d * t)) t 1 := by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h
    simpa [vertical] using this
  have ha : a ≠ 0 := by
    rintro rfl
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h
    simp [vertical] at this
  have h2 := cyl_mul_deriv_sub hP d t
  have e0 := (mul_eq_zero.1 h0.symm).resolve_left ha
  have e1 := (mul_eq_zero.1 h1.symm).resolve_left ha
  rw [e0, e1] at h2
  have := mul_pos (pow_pos (hpos (d * t)) 2) hd
  linarith

variable {F : Set ℂ}

/-- A point at a squashed radius lies over the interior of `F`. -/
theorem cyl_mem_thickening (hF : ∀ w : ℂ, 1 < ‖w‖ → ‖w‖ < 2 → w ∈ interior F) {p : ℝ × ℝ}
    (h1 : 1 < p.1) (h2 : p.1 < 2) (θ : ℝ) : cyl p θ ∈ thickening F := by
  have hn : ‖shadow (cyl p θ)‖ = p.1 := by
    have h : Complex.normSq (shadow (cyl p θ)) = p.1 ^ 2 := by
      simp only [shadow, Complex.normSq_mk, cyl_apply_zero, cyl_apply_one]
      linear_combination p.1 ^ 2 * Real.sin_sq_add_cos_sq θ
    rw [Complex.norm_def, h, Real.sqrt_sq (by linarith)]
  exact hF _ (by rw [hn]; exact h1) (by rw [hn]; exact h2)

/-- The curves of a loop form a framed tangle without ends in the thickened surface. -/
theorem isSurfaceTangle_curves (hF : ∀ w : ℂ, 1 < ‖w‖ → ‖w‖ < 2 → w ∈ interior F)
    (h : IsConfLoop π r z) {m : ℕ} {f : Fin m → Fin n}
    (hf : ∀ k : Fin n, ∃! c : Fin m, π.SameCycle (f c) k) :
    IsSurfaceTangle F ∅ ∅ (curves π r z f) := by
  have hlin : ∀ j, ContDiff ℝ ∞ fun t : ℝ => turnSpeed π (f j) * t := fun j =>
    contDiff_const.mul contDiff_id
  have hre : ∀ (j : Fin m) (t : ℝ), turnSpeed π (f j) * t =
      (Function.minimalPeriod π (f j) : ℝ) * (2 * Real.pi * t) := fun j t => by
    unfold turnSpeed; ring
  refine ⟨fun i => i.elim0, fun j => ⟨contDiff_cyl
      ((contDiff_squashPos h (f j)).comp (hlin j)) (hlin j), contDiff_const, fun t => ?_,
      fun _ => rfl, fun t => ⟨deriv_cyl_ne_zero (contDiff_squashPos h (f j))
        (squashPos_pos h (f j)) (turnSpeed_pos π (f j)) t,
      vertical_ne_smul_deriv (contDiff_squashPos h (f j)) (squashPos_pos h (f j))
        (turnSpeed_pos π (f j)) t⟩⟩, fun i => i.elim0, fun j j' t ht t' ht' hjj => ?_,
    fun i => i.elim0, fun i => i.elim0, fun j t => cyl_mem_thickening hF
      (one_lt_squash (h.pos _ _)) (squash_lt_two (h.pos _ _)) _,
    (range_eq_empty_iff.2 (inferInstanceAs (IsEmpty (Fin 0)))).trans (image_empty _).symm,
    (range_eq_empty_iff.2 (inferInstanceAs (IsEmpty (Fin 0)))).trans (image_empty _).symm, fun i => i.elim0⟩
  · have hp := periodic_strandCurve π (squashPos r z) (squashPos_add_two_pi h) (f j)
      (2 * Real.pi * t)
    simp only at hp
    simp only [curves, hre]
    rw [mul_add (2 * Real.pi) t 1, mul_one]
    exact hp
  · simp only [curves, hre] at hjj
    obtain ⟨rfl, k, hk⟩ := strandCurve_eq_imp π (squashPos r z) (squashPos_add_two_pi h)
      (squashPos_injective h) (squashPos_pos h) hf hjj
    refine ⟨rfl, ?_⟩
    have h1 : t - t' = k := by
      have := Real.two_pi_pos
      nlinarith
    have hlt : |t - t'| < 1 := by
      rw [abs_lt]; constructor <;> linarith [ht.1, ht.2, ht'.1, ht'.2]
    rw [h1] at hlt
    have : k = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast hlt)
    rw [this, Int.cast_zero] at h1
    linarith

/-- Tangles with the same framed points are isotopic. -/
theorem isotopic_of_points_eq {Qin Qout : Set ℂ} (L L' : {L // IsSurfaceTangle F Qin Qout L})
    (h : L.1.points = L'.1.points) :
    FramedCurves.Isotopic (IsSurfaceTangle F Qin Qout) L L' :=
  ⟨L.1.1, L.1.2.1, fun _ i => (L.1.2.2.1 i).1, fun _ i => (L.1.2.2.1 i).2,
    fun _ j => (L.1.2.2.2 j).1, fun _ j => (L.1.2.2.2 j).2,
    fun i => ⟨(L.2.1 i).1.comp contDiff_snd, (L.2.1 i).2.1.comp contDiff_snd⟩,
    fun j => ⟨(L.2.2.1 j).1.comp contDiff_snd, (L.2.2.1 j).2.1.comp contDiff_snd⟩,
    fun _ _ => L.2, rfl, h⟩

/-- Tangles with the same framed points have the same isotopy class. -/
theorem mk_eq_of_points_eq {Qin Qout : Set ℂ} {L L' : {L // IsSurfaceTangle F Qin Qout L}}
    (h : L.1.points = L'.1.points) :
    Quot.mk (FramedCurves.Isotopic (IsSurfaceTangle F Qin Qout)) L = Quot.mk _ L' :=
  Quot.sound (isotopic_of_points_eq L L' h)

/-- The isotopy class in the thickened surface of the framed curves of a loop. -/
def loopClass (hF : ∀ w : ℂ, 1 < ‖w‖ → ‖w‖ < 2 → w ∈ interior F) (h : IsConfLoop π r z) :
    Quot (FramedCurves.Isotopic (IsSurfaceTangle F ∅ ∅)) :=
  Quot.mk _ ⟨curves π r z (cycleMin π),
    isSurfaceTangle_curves hF h (existsUnique_sameCycle_cycleMin π)⟩

variable {hF : ∀ w : ℂ, 1 < ‖w‖ → ‖w‖ < 2 → w ∈ interior F}

/-- A tangle with the framed points of a loop has the class of the loop. -/
theorem mk_eq_loopClass (h : IsConfLoop π r z) {L : {L // IsSurfaceTangle F ∅ ∅ L}}
    (hL : L.1.points = loopPoints r z) : Quot.mk _ L = loopClass hF h :=
  mk_eq_of_points_eq (hL.trans (points_curves h (existsUnique_sameCycle_cycleMin π)).symm)

/-- Two loops with the same framed points have the same class. -/
theorem loopClass_congr {π' : Equiv.Perm (Fin n)} {r' z' : Fin n → ℝ → ℝ}
    (h : IsConfLoop π r z) (h' : IsConfLoop π' r' z') (he : loopPoints r z = loopPoints r' z') :
    loopClass hF h = loopClass hF h' :=
  mk_eq_loopClass h' ((points_curves h (existsUnique_sameCycle_cycleMin π)).trans he)

/-- Loops whose strands are the same curves up to a bijection have the same framed points. -/
theorem loopPoints_relabel {n' : ℕ} (r z : Fin n → ℝ → ℝ) (e : Fin n ≃ Fin n') :
    loopPoints (fun b => r (e.symm b)) (fun b => z (e.symm b)) = loopPoints r z :=
  Set.iUnion_congr_of_surjective e.symm e.symm.surjective fun _ => rfl

/-- Relabelling the strands does not change the class of a loop. -/
theorem loopClass_relabel {n' : ℕ} (h : IsConfLoop π r z) (e : Fin n ≃ Fin n')
    {π' : Equiv.Perm (Fin n')}
    (h' : IsConfLoop π' (fun b => r (e.symm b)) (fun b => z (e.symm b))) :
    loopClass hF h' = loopClass hF h :=
  mk_eq_loopClass h
    ((points_curves h' (existsUnique_sameCycle_cycleMin π')).trans (loopPoints_relabel r z e))

/-- Turning a loop about the axis by reparametrising it gives a homotopic loop, and homotopic
loops have the same class. -/
theorem loopClass_eq_of_confHomotopic {r' z' : Fin n → ℝ → ℝ} (hh : ConfHomotopic π r z r' z')
    (h : IsConfLoop π r z) (h' : IsConfLoop π r' z') : loopClass hF h = loopClass hF h' := by
  obtain ⟨R, Z, hR, hZ, hRZ, rfl, rfl, rfl, rfl⟩ := hh
  have hu : ∀ u : ℝ, IsConfLoop π (R (Real.smoothTransition u)) (Z (Real.smoothTransition u)) :=
    fun u => hRZ _ ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  have hs : ContDiff ℝ ∞ fun p : ℝ × ℝ => (Real.smoothTransition p.1, p.2) :=
    (Real.smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd
  refine Quot.sound ⟨0, numCycles π, fun _ i _ => i.elim0, fun _ i _ => i.elim0,
    fun u j t => cyl (squashPos (R (Real.smoothTransition u)) (Z (Real.smoothTransition u))
      (cycleMin π j) (turnSpeed π (cycleMin π j) * t)) (turnSpeed π (cycleMin π j) * t),
    fun _ _ _ => vertical, fun i => i.elim0, fun j => ⟨?_, contDiff_const⟩,
    fun u _ => isSurfaceTangle_curves hF (hu u) (existsUnique_sameCycle_cycleMin π), ?_, ?_⟩
  · have hsp : ContDiff ℝ ∞ fun p : ℝ × ℝ =>
        squashPos (R (Real.smoothTransition p.1)) (Z (Real.smoothTransition p.1))
          (cycleMin π j) p.2 :=
      (contDiff_squash ((hR _).comp hs) fun p => (hu p.1).pos _ _).prodMk ((hZ _).comp hs)
    exact contDiff_cyl (hsp.comp (contDiff_fst.prodMk (contDiff_const.mul contDiff_snd)))
      (contDiff_const.mul contDiff_snd)
  · simp only [Real.smoothTransition.zero_of_nonpos le_rfl]
    rfl
  · simp only [Real.smoothTransition.one_of_one_le le_rfl]
    rfl

end AnnulusLoop

end Homfly
