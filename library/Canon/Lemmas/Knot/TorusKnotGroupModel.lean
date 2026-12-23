/-
The fundamental group of the complement of a torus knot in the unit sphere of the complex plane
squared.
-/
import Canon.Lemmas.FundamentalGroup.VanKampenCyclic
import Canon.Lemmas.FundamentalGroup.GreatCircle
import Canon.Lemmas.FundamentalGroup.CircleIndex
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.Convex.PathConnected

/-!
# The group of a torus knot

The complement of the torus knot `T(m, n)` in the unit sphere of `ℂ²` is the set of the points
`(a, c)` of the sphere that are not on the curve `|a|² = |c|² = 1/2`, `dir a ^ m = dir c ^ n`,
where `dir z = z / |z|`.  It is the union of two open pieces, each of which deforms onto a circle
(the circles `a = 0` and `c = 0`), and the two pieces meet in a set that deforms onto the
complement of the knot in the Clifford torus, an open annulus.  The theorem of Seifert and van
Kampen then presents the fundamental group of the complement as `⟨x, y | x ^ m = y ^ n⟩`.

The file works in `ℂ × ℂ` and does not mention knots; `Canon.Lemmas.Knot.TorusKnotGroup` carries
the result to the complement of `Knot.torusKnot`.

## Main definitions

* `FundamentalGroup.windingHom`: the winding number along a map to the circle, as a homomorphism
  from the fundamental group to the integers.
* `Knot.TorusComplement.pieceU`, `Knot.TorusComplement.pieceV`: the two pieces.

## Main results

* `Knot.TorusComplement.mem_pieceU_union_pieceV_iff`: the two pieces cover the complement of the
  curve in the sphere.
* `Knot.TorusComplement.exists_mulEquiv_presentedGroup_of_eq_one`: the presentation, with its
  generators: `x` is the class of the loops of the first piece along which the direction of `c`
  winds once, and `y` the class of the loops of the second piece along which the direction of `a`
  winds once.
* `Knot.TorusComplement.nonempty_mulEquiv_presentedGroup`: the fundamental group of the union of
  the pieces, at any base point, is isomorphic to `⟨x, y | x ^ m = y ^ n⟩`, for coprime `m`, `n`.
-/

open Set Topology unitInterval

namespace FundamentalGroup

variable {X : Type*} [TopologicalSpace X]

/-- The winding number along a map `d` to the unit circle, as a homomorphism from the fundamental
group of `X` at `x₀` to the integers: the class of a loop goes to the number of times that its
image under `d` winds around the circle. -/
noncomputable def windingHom (d : C(X, Circle)) (x₀ : X) :
    FundamentalGroup X x₀ →* Multiplicative ℤ :=
  (Circle.fundamentalGroupEquiv (d x₀)).toMonoidHom.comp (FundamentalGroup.map d x₀)

/-- Every element of the fundamental group is the class of a loop. -/
theorem exists_eq_fromPath_mk {x₀ : X} (c : FundamentalGroup X x₀) :
    ∃ γ : Path x₀ x₀, c = FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) := by
  induction c using Quotient.inductionOn with
  | _ γ => exact ⟨γ, rfl⟩

/-- The winding number of a loop `γ` along `d`, from a continuous choice `Γ` of the angle of
`d ∘ γ`: it is `(Γ 1 - Γ 0) / 2π`. -/
theorem windingHom_mk (d : C(X, Circle)) {x₀ : X} (γ : Path x₀ x₀) (Γ : C(I, ℝ))
    (hΓ : ∀ t, Circle.exp (Γ t) = d (γ t)) :
    ((Multiplicative.toAdd (windingHom d x₀
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))) : ℤ) : ℝ) * (2 * Real.pi) =
      Γ 1 - Γ 0 :=
  Circle.isAddQuotientCoveringMap_exp.toAdd_windingEquiv_mul (by positivity)
    (γ.map d.continuous) Γ hΓ

/-- The winding number of a loop `γ` along `d` is `k` as soon as a continuous choice `Γ` of the
angle of `d ∘ γ` increases by `2πk`. -/
theorem windingHom_mk_eq (d : C(X, Circle)) {x₀ : X} (γ : Path x₀ x₀) (Γ : C(I, ℝ))
    (hΓ : ∀ t, Circle.exp (Γ t) = d (γ t)) (k : ℤ) (hk : Γ 1 = Γ 0 + k * (2 * Real.pi)) :
    windingHom d x₀ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) =
      Multiplicative.ofAdd k :=
  (Circle.fundamentalGroupEquiv_apply_eq_iff (γ.map d.continuous) Γ hΓ k).2 hk

/-- Winding numbers are additive under pointwise products of maps to the circle: along
`α ^ m * β ^ n` a loop winds `m` times its winding number along `α` plus `n` times its winding
number along `β`. -/
theorem windingHom_zpow_mul_zpow (α β ξ : C(X, Circle)) (m n : ℤ)
    (hξ : ∀ x, ξ x = α x ^ m * β x ^ n) (x₀ : X) (c : FundamentalGroup X x₀) :
    windingHom ξ x₀ c = windingHom α x₀ c ^ m * windingHom β x₀ c ^ n := by
  obtain ⟨γ, rfl⟩ := exists_eq_fromPath_mk c
  · obtain ⟨Γα, hΓα⟩ := Circle.isAddQuotientCoveringMap_exp.exists_lift (γ.map α.continuous)
    obtain ⟨Γβ, hΓβ⟩ := Circle.isAddQuotientCoveringMap_exp.exists_lift (γ.map β.continuous)
    have hα := windingHom_mk α γ Γα hΓα
    have hβ := windingHom_mk β γ Γβ hΓβ
    have hΓ : ∀ t, Circle.exp ((⟨fun t => m * Γα t + n * Γβ t, by fun_prop⟩ : C(I, ℝ)) t) =
        ξ (γ t) := by
      intro t
      change Circle.exp (m * Γα t + n * Γβ t) = ξ (γ t)
      rw [Circle.exp_add, ← zsmul_eq_mul, ← zsmul_eq_mul, Circle.exp_zsmul, Circle.exp_zsmul,
        hΓα, hΓβ, hξ]
      rfl
    have hξ' := windingHom_mk ξ γ ⟨fun t => m * Γα t + n * Γβ t, by fun_prop⟩ hΓ
    change ((Multiplicative.toAdd (windingHom ξ x₀ _) : ℤ) : ℝ) * (2 * Real.pi) =
      (m * Γα 1 + n * Γβ 1) - (m * Γα 0 + n * Γβ 0) at hξ'
    apply Multiplicative.toAdd.injective
    rw [toAdd_mul, toAdd_zpow, toAdd_zpow, smul_eq_mul, smul_eq_mul]
    have h2 : (2 * Real.pi) ≠ 0 := by positivity
    have h3 : ((Multiplicative.toAdd (windingHom ξ x₀
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))) : ℤ) : ℝ) * (2 * Real.pi) =
        ((m * Multiplicative.toAdd (windingHom α x₀
            (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))) +
          n * Multiplicative.toAdd (windingHom β x₀
            (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))) : ℤ) : ℝ) *
            (2 * Real.pi) := by
      rw [hξ']
      push_cast
      have hα' : ((Multiplicative.toAdd (windingHom α x₀
          (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))) : ℤ) : ℝ) *
          (2 * Real.pi) = Γα 1 - Γα 0 := hα
      have hβ' : ((Multiplicative.toAdd (windingHom β x₀
          (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))) : ℤ) : ℝ) *
          (2 * Real.pi) = Γβ 1 - Γβ 0 := hβ
      linear_combination (-(m : ℝ)) * hα' - (n : ℝ) * hβ'
    exact_mod_cast mul_right_cancel₀ h2 h3

/-- A map to the unit circle that misses the point `1` has winding number zero along every
loop. -/
theorem windingHom_eq_one_of_forall_ne_one (ξ : C(X, Circle)) (hξ : ∀ x, ξ x ≠ 1) (x₀ : X)
    (c : FundamentalGroup X x₀) : windingHom ξ x₀ c = 1 := by
  have hcont : Continuous fun x => Complex.arg ((ξ x * Circle.exp Real.pi : Circle) : ℂ) := by
    refine continuous_iff_continuousAt.2 fun x => ?_
    have hmem : ((ξ x * Circle.exp Real.pi : Circle) : ℂ) ∈ Complex.slitPlane := by
      rw [Complex.mem_slitPlane_iff]
      by_contra hcon
      rw [not_or, not_lt, not_not] at hcon
      have hn : ‖((ξ x * Circle.exp Real.pi : Circle) : ℂ)‖ = 1 := Circle.norm_coe _
      have h1 : ((ξ x * Circle.exp Real.pi : Circle) : ℂ) = -1 := by
        apply Complex.ext
        · have h3 := Complex.sq_norm ((ξ x * Circle.exp Real.pi : Circle) : ℂ)
          rw [hn, Complex.normSq_apply, hcon.2] at h3
          simp only [Complex.neg_re, Complex.one_re]
          nlinarith [hcon.1]
        · simp only [Complex.neg_im, Complex.one_im, neg_zero]
          exact hcon.2
      have h2 : (ξ x : ℂ) = 1 := by
        have h4 : ((ξ x * Circle.exp Real.pi : Circle) : ℂ) = -(ξ x : ℂ) := by
          rw [Circle.coe_mul, Circle.coe_exp, Complex.exp_pi_mul_I, mul_neg_one]
        rw [h4] at h1
        exact neg_injective h1
      exact hξ x (Circle.ext h2)
    have hc0 : Continuous fun x => ((ξ x * Circle.exp Real.pi : Circle) : ℂ) :=
      continuous_subtype_val.comp (ξ.continuous.mul continuous_const)
    exact ContinuousAt.comp (f := fun x => ((ξ x * Circle.exp Real.pi : Circle) : ℂ))
      (Complex.continuousAt_arg hmem) hc0.continuousAt
  have hF : ∀ x, Circle.exp ((⟨fun x => Complex.arg ((ξ x * Circle.exp Real.pi : Circle) : ℂ) -
      Real.pi, hcont.sub continuous_const⟩ : C(X, ℝ)) x) = ξ x := by
    intro x
    change Circle.exp (Complex.arg ((ξ x * Circle.exp Real.pi : Circle) : ℂ) - Real.pi) = ξ x
    rw [Circle.exp_sub, Circle.exp_arg, mul_div_assoc, div_self', mul_one]
  change Circle.fundamentalGroupEquiv (ξ x₀) (FundamentalGroup.map ξ x₀ c) = 1
  rw [Circle.map_eq_one_of_lift ξ _ hF x₀ c, map_one]

end FundamentalGroup

namespace Knot.TorusComplement

/-- The direction of a complex number: the number divided by its norm (and `0` at `0`). -/
noncomputable def dir (z : ℂ) : ℂ := z / (‖z‖ : ℂ)

/-- The direction of a nonzero complex number is its unit vector on the circle. -/
theorem dir_eq_unitVector {z : ℂ} (hz : z ≠ 0) : dir z = (Circle.unitVector z hz : ℂ) := rfl

/-- The direction of a nonzero complex number has norm `1`. -/
theorem norm_dir {z : ℂ} (hz : z ≠ 0) : ‖dir z‖ = 1 := by
  rw [dir_eq_unitVector hz, Circle.norm_coe]

/-- The direction of a nonzero complex number is not zero. -/
theorem dir_ne_zero {z : ℂ} (hz : z ≠ 0) : dir z ≠ 0 := by
  rw [dir_eq_unitVector hz]
  exact Circle.coe_ne_zero _

/-- A positive real multiple has the same direction. -/
theorem dir_smul {r : ℝ} (hr : 0 < r) (z : ℂ) : dir (r • z) = dir z := by
  unfold dir
  rw [norm_smul, Real.norm_of_nonneg hr.le, Complex.real_smul, Complex.ofReal_mul]
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  rw [mul_div_mul_left _ _ hr']

/-- The direction of a point of the unit circle is the point itself. -/
theorem dir_coe (ζ : Circle) : dir (ζ : ℂ) = ζ := by
  unfold dir
  rw [Circle.norm_coe, Complex.ofReal_one, div_one]

/-- The direction is continuous off the origin. -/
theorem continuousOn_dir : ContinuousOn dir {0}ᶜ := by
  unfold dir
  refine continuousOn_id.div (Complex.continuous_ofReal.comp continuous_norm).continuousOn ?_
  intro z hz
  simpa using hz

/-- The first piece of the complement of the torus knot `T(m, n)` in the unit sphere of `ℂ²`:
the points `(a, c)` of the sphere with `c ≠ 0` that are off the surface `|a|² ≥ 1/2`,
`dir a ^ m = dir c ^ n` swept out by the knot when it is pushed towards the circle `c = 0`. -/
def pieceU (m n : ℤ) : Set (ℂ × ℂ) :=
  {x | ‖x.1‖ ^ 2 + ‖x.2‖ ^ 2 = 1 ∧ x.2 ≠ 0 ∧ (1 / 2 ≤ ‖x.1‖ ^ 2 → dir x.1 ^ m ≠ dir x.2 ^ n)}

/-- The second piece of the complement of the torus knot `T(m, n)` in the unit sphere of `ℂ²`:
the first piece for `T(n, m)` with the two coordinates exchanged. -/
def pieceV (m n : ℤ) : Set (ℂ × ℂ) := Prod.swap ⁻¹' pieceU n m

/-- Membership in the first piece, spelled out. -/
theorem mem_pieceU_iff {m n : ℤ} {x : ℂ × ℂ} :
    x ∈ pieceU m n ↔ ‖x.1‖ ^ 2 + ‖x.2‖ ^ 2 = 1 ∧ x.2 ≠ 0 ∧
      (1 / 2 ≤ ‖x.1‖ ^ 2 → dir x.1 ^ m ≠ dir x.2 ^ n) := Iff.rfl

/-- Membership in the second piece: the point is on the sphere, its first coordinate is not
zero, and it is off the surface `|a|² ≤ 1/2`, `dir a ^ m = dir c ^ n`. -/
theorem mem_pieceV_iff {m n : ℤ} {x : ℂ × ℂ} :
    x ∈ pieceV m n ↔ ‖x.1‖ ^ 2 + ‖x.2‖ ^ 2 = 1 ∧ x.1 ≠ 0 ∧
      (‖x.1‖ ^ 2 ≤ 1 / 2 → dir x.1 ^ m ≠ dir x.2 ^ n) := by
  change (‖x.2‖ ^ 2 + ‖x.1‖ ^ 2 = 1 ∧ x.1 ≠ 0 ∧
      (1 / 2 ≤ ‖x.2‖ ^ 2 → dir x.2 ^ n ≠ dir x.1 ^ m)) ↔ _
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨eq_sub_iff_add_eq.1 (eq_sub_iff_add_eq'.2 h1), h2, fun h => (h3 (by linarith)).symm⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨eq_sub_iff_add_eq.1 (eq_sub_iff_add_eq'.2 h1), h2, fun h => (h3 (by linarith)).symm⟩

/-- The two pieces cover the complement of the knot: a point of the sphere is in one of them
unless it lies on the Clifford torus `|a|² = 1/2` and satisfies `dir a ^ m = dir c ^ n`. -/
theorem mem_pieceU_union_pieceV_iff {m n : ℤ} {x : ℂ × ℂ} :
    x ∈ pieceU m n ∪ pieceV m n ↔ ‖x.1‖ ^ 2 + ‖x.2‖ ^ 2 = 1 ∧
      ¬ (‖x.1‖ ^ 2 = 1 / 2 ∧ dir x.1 ^ m = dir x.2 ^ n) := by
  rw [mem_union, mem_pieceU_iff, mem_pieceV_iff]
  constructor
  · rintro (⟨h1, -, h3⟩ | ⟨h1, -, h3⟩)
    · exact ⟨h1, fun ⟨h4, h5⟩ => h3 h4.ge h5⟩
    · exact ⟨h1, fun ⟨h4, h5⟩ => h3 h4.le h5⟩
  · rintro ⟨h1, h2⟩
    by_cases h : ‖x.1‖ ^ 2 < 1 / 2
    · left
      refine ⟨h1, ?_, fun h' => absurd h' (not_le.2 h)⟩
      intro h0
      rw [h0, norm_zero] at h1
      nlinarith
    · by_cases h' : dir x.1 ^ m = dir x.2 ^ n
      · right
        have h3 : 1 / 2 < ‖x.1‖ ^ 2 := lt_of_le_of_ne (not_lt.1 h) fun h4 => h2 ⟨h4.symm, h'⟩
        refine ⟨h1, ?_, fun h4 => absurd h4 (not_le.2 h3)⟩
        intro h0
        rw [h0, norm_zero] at h3
        norm_num at h3
      · by_cases h0 : x.2 = 0
        · right
          refine ⟨h1, ?_, fun _ => h'⟩
          intro h00
          rw [h0, h00, norm_zero] at h1
          norm_num at h1
        · left
          exact ⟨h1, h0, fun _ => h'⟩

/-- The two pieces meet in the points of the sphere with nonzero coordinates and
`dir a ^ m ≠ dir c ^ n`. -/
theorem mem_pieceU_inter_pieceV_iff {m n : ℤ} {x : ℂ × ℂ} :
    x ∈ pieceU m n ∩ pieceV m n ↔ ‖x.1‖ ^ 2 + ‖x.2‖ ^ 2 = 1 ∧ x.1 ≠ 0 ∧ x.2 ≠ 0 ∧
      dir x.1 ^ m ≠ dir x.2 ^ n := by
  rw [Set.mem_inter_iff, mem_pieceU_iff, mem_pieceV_iff]
  constructor
  · rintro ⟨⟨h1, h2, h3⟩, -, h5, h6⟩
    refine ⟨h1, h5, h2, ?_⟩
    rcases le_total (1 / 2) (‖x.1‖ ^ 2) with h | h
    · exact h3 h
    · exact h6 h
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨⟨h1, h3, fun _ => h4⟩, h1, h2, fun _ => h4⟩

/-- The exchange of the coordinates exchanges the two pieces. -/
theorem swap_mem_pieceU_iff {m n : ℤ} {x : ℂ × ℂ} : x.swap ∈ pieceU n m ↔ x ∈ pieceV m n :=
  Iff.rfl

/-- The exchange of the coordinates exchanges the two pieces, the other way round. -/
theorem swap_mem_pieceV_iff {m n : ℤ} {x : ℂ × ℂ} : x.swap ∈ pieceV n m ↔ x ∈ pieceU m n :=
  Iff.rfl

/-- The set of the points with nonzero coordinates and `dir a ^ m ≠ dir c ^ n` is open. -/
theorem isOpen_setOf_dir_zpow_ne (m n : ℤ) :
    IsOpen {x : ℂ × ℂ | x.1 ≠ 0 ∧ x.2 ≠ 0 ∧ dir x.1 ^ m ≠ dir x.2 ^ n} := by
  have hs : IsOpen {x : ℂ × ℂ | x.1 ≠ 0 ∧ x.2 ≠ 0} :=
    (isOpen_ne_fun continuous_fst continuous_const).inter
      (isOpen_ne_fun continuous_snd continuous_const)
  have hf : ContinuousOn (fun x : ℂ × ℂ => dir x.1 ^ m - dir x.2 ^ n)
      {x : ℂ × ℂ | x.1 ≠ 0 ∧ x.2 ≠ 0} := by
    refine ContinuousOn.sub ?_ ?_
    · refine ContinuousOn.zpow₀ ?_ m fun x hx => Or.inl (dir_ne_zero hx.1)
      exact continuousOn_dir.comp continuous_fst.continuousOn fun x hx => hx.1
    · refine ContinuousOn.zpow₀ ?_ n fun x hx => Or.inl (dir_ne_zero hx.2)
      exact continuousOn_dir.comp continuous_snd.continuousOn fun x hx => hx.2
  have h := hf.isOpen_inter_preimage hs (isOpen_compl_singleton (x := (0 : ℂ)))
  convert h using 1
  ext x
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨h1, h2⟩, fun h' => h3 (sub_eq_zero.1 h')⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨h1, h2, fun h' => h3 (sub_eq_zero.2 h')⟩

/-- The first piece is open in the union of the two pieces. -/
theorem exists_isOpen_inter_eq_pieceU (m n : ℤ) :
    ∃ O : Set (ℂ × ℂ), IsOpen O ∧ (pieceU m n ∪ pieceV m n) ∩ O = pieceU m n := by
  refine ⟨{x | x.2 ≠ 0 ∧ ‖x.1‖ ^ 2 < 1 / 2} ∪
    {x | x.1 ≠ 0 ∧ x.2 ≠ 0 ∧ dir x.1 ^ m ≠ dir x.2 ^ n}, ?_, ?_⟩
  · refine IsOpen.union ?_ (isOpen_setOf_dir_zpow_ne m n)
    exact (isOpen_ne_fun continuous_snd continuous_const).inter
      (isOpen_lt (continuous_fst.norm.pow 2) continuous_const)
  · ext x
    constructor
    · rintro ⟨hx, h | h⟩
      · exact ⟨(mem_pieceU_union_pieceV_iff.1 hx).1, h.1, fun h' => absurd h' (not_le.2 h.2)⟩
      · exact ⟨(mem_pieceU_union_pieceV_iff.1 hx).1, h.2.1, fun _ => h.2.2⟩
    · intro hx
      refine ⟨Or.inl hx, ?_⟩
      by_cases h : ‖x.1‖ ^ 2 < 1 / 2
      · exact Or.inl ⟨hx.2.1, h⟩
      · refine Or.inr ⟨?_, hx.2.1, hx.2.2 (not_lt.1 h)⟩
        intro h0
        rw [h0, norm_zero] at h
        norm_num at h

/-- The second piece is open in the union of the two pieces. -/
theorem exists_isOpen_inter_eq_pieceV (m n : ℤ) :
    ∃ O : Set (ℂ × ℂ), IsOpen O ∧ (pieceU m n ∪ pieceV m n) ∩ O = pieceV m n := by
  obtain ⟨O, hO, hO'⟩ := exists_isOpen_inter_eq_pieceU n m
  refine ⟨Prod.swap ⁻¹' O, hO.preimage continuous_swap, ?_⟩
  ext x
  have h : x.swap ∈ (pieceU n m ∪ pieceV n m) ∩ O ↔ x.swap ∈ pieceU n m := by rw [hO']
  constructor
  · rintro ⟨hx, hxO⟩
    exact h.1 ⟨hx.symm, hxO⟩
  · intro hx
    have h' := h.2 hx
    exact ⟨h'.1.symm, h'.2⟩

/-! ### The deformation of the first piece onto a circle -/

/-- The point obtained from `(a, c)` by multiplying `a` by `τ` and rescaling to the unit sphere of
`ℂ²`. -/
noncomputable def shrink (τ : ℝ) (x : ℂ × ℂ) : ℂ × ℂ :=
  ((Real.sqrt (τ ^ 2 * ‖x.1‖ ^ 2 + ‖x.2‖ ^ 2))⁻¹ • (τ • x.1),
    (Real.sqrt (τ ^ 2 * ‖x.1‖ ^ 2 + ‖x.2‖ ^ 2))⁻¹ • x.2)

/-- The rescaling factor of `Knot.TorusComplement.shrink` is positive at the points with nonzero
second coordinate. -/
theorem sqrt_pos_of_snd_ne_zero (τ : ℝ) {x : ℂ × ℂ} (hx : x.2 ≠ 0) :
    0 < Real.sqrt (τ ^ 2 * ‖x.1‖ ^ 2 + ‖x.2‖ ^ 2) := by
  have h : 0 < ‖x.2‖ := norm_pos_iff.2 hx
  exact Real.sqrt_pos.2 (by positivity)

/-- For `0 ≤ τ ≤ 1` the map `Knot.TorusComplement.shrink τ` preserves the first piece. -/
theorem shrink_mem_pieceU {m n : ℤ} {τ : ℝ} (h0 : 0 ≤ τ) (h1 : τ ≤ 1) {x : ℂ × ℂ}
    (hx : x ∈ pieceU m n) : shrink τ x ∈ pieceU m n := by
  obtain ⟨hs, hx2, hx3⟩ := hx
  have hN := sqrt_pos_of_snd_ne_zero τ hx2
  have hN2 : Real.sqrt (τ ^ 2 * ‖x.1‖ ^ 2 + ‖x.2‖ ^ 2) ^ 2 = τ ^ 2 * ‖x.1‖ ^ 2 + ‖x.2‖ ^ 2 :=
    Real.sq_sqrt (by positivity)
  set N := Real.sqrt (τ ^ 2 * ‖x.1‖ ^ 2 + ‖x.2‖ ^ 2) with hNdef
  have hn1 : ‖(shrink τ x).1‖ = N⁻¹ * (τ * ‖x.1‖) := by
    change ‖N⁻¹ • (τ • x.1)‖ = _
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hN.le), Real.norm_of_nonneg h0]
  have hn2 : ‖(shrink τ x).2‖ = N⁻¹ * ‖x.2‖ := by
    change ‖N⁻¹ • x.2‖ = _
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hN.le)]
  refine ⟨?_, ?_, ?_⟩
  · have h3 : (N⁻¹ * (τ * ‖x.1‖)) ^ 2 + (N⁻¹ * ‖x.2‖) ^ 2 =
        N⁻¹ ^ 2 * (τ ^ 2 * ‖x.1‖ ^ 2 + ‖x.2‖ ^ 2) := by ring
    rw [hn1, hn2, h3, ← hN2, ← mul_pow, inv_mul_cancel₀ hN.ne', one_pow]
  · exact smul_ne_zero (inv_ne_zero hN.ne') hx2
  · intro h
    rw [hn1] at h
    have hτ : 0 < τ := by
      rcases h0.eq_or_lt with h' | h'
      · rw [← h'] at h
        norm_num at h
      · exact h'
    have hle : (N⁻¹ * (τ * ‖x.1‖)) ^ 2 ≤ ‖x.1‖ ^ 2 := by
      have h3 : τ ^ 2 ≤ N ^ 2 := by
        rw [hN2]
        have h4 : ‖x.2‖ ^ 2 = 1 - ‖x.1‖ ^ 2 := eq_sub_iff_add_eq'.2 hs
        have h5 : 0 ≤ ‖x.2‖ ^ 2 := by positivity
        have h6 : τ ^ 2 ≤ 1 := by nlinarith
        nlinarith
      have h7 : (N⁻¹ * (τ * ‖x.1‖)) ^ 2 = τ ^ 2 / N ^ 2 * ‖x.1‖ ^ 2 := by
        field_simp
      rw [h7]
      have h8 : τ ^ 2 / N ^ 2 ≤ 1 := (div_le_one (by positivity)).2 h3
      have h9 : 0 ≤ ‖x.1‖ ^ 2 := by positivity
      nlinarith
    have hd1 : dir (shrink τ x).1 = dir x.1 := by
      change dir (N⁻¹ • (τ • x.1)) = _
      rw [dir_smul (inv_pos.2 hN), dir_smul hτ]
    have hd2 : dir (shrink τ x).2 = dir x.2 := by
      change dir (N⁻¹ • x.2) = _
      rw [dir_smul (inv_pos.2 hN)]
    rw [hd1, hd2]
    exact hx3 (h.trans hle)

/-- At `τ = 1` the map `Knot.TorusComplement.shrink τ` is the identity of the sphere. -/
theorem shrink_one {x : ℂ × ℂ} (hx : ‖x.1‖ ^ 2 + ‖x.2‖ ^ 2 = 1) : shrink 1 x = x := by
  unfold shrink
  rw [one_pow, one_mul, hx, Real.sqrt_one, inv_one, one_smul, one_smul, one_smul]

/-- At `τ = 0` the map `Knot.TorusComplement.shrink τ` is the projection `(a, c) ↦ (0, dir c)`. -/
theorem shrink_zero (x : ℂ × ℂ) : shrink 0 x = (0, dir x.2) := by
  unfold shrink
  rw [zero_smul, smul_zero]
  have h : Real.sqrt (0 ^ 2 * ‖x.1‖ ^ 2 + ‖x.2‖ ^ 2) = ‖x.2‖ := by
    rw [zero_pow two_ne_zero, zero_mul, zero_add, Real.sqrt_sq (norm_nonneg _)]
  rw [h, Complex.real_smul, Complex.ofReal_inv, inv_mul_eq_div]
  rfl

/-- The map `(τ, x) ↦ Knot.TorusComplement.shrink τ x` is continuous at the points with nonzero
second coordinate. -/
theorem continuousOn_shrink :
    ContinuousOn (fun p : ℝ × (ℂ × ℂ) => shrink p.1 p.2) {p | p.2.2 ≠ 0} := by
  have hN : ContinuousOn
      (fun p : ℝ × (ℂ × ℂ) => (Real.sqrt (p.1 ^ 2 * ‖p.2.1‖ ^ 2 + ‖p.2.2‖ ^ 2))⁻¹)
      {p | p.2.2 ≠ 0} := by
    refine ContinuousOn.inv₀ (Continuous.continuousOn (by fun_prop)) fun p hp => ?_
    exact (sqrt_pos_of_snd_ne_zero p.1 hp).ne'
  unfold shrink
  refine ContinuousOn.prodMk ?_ ?_
  · exact hN.smul (Continuous.continuousOn (by fun_prop))
  · exact hN.smul (Continuous.continuousOn (by fun_prop))

/-- The direction of the second coordinate, on the first piece. -/
noncomputable def dirSnd (m n : ℤ) : C(↥(pieceU m n), Circle) :=
  Circle.unitVectorMap (fun x => x.1.2) (continuous_snd.comp continuous_subtype_val)
    fun x => x.2.2.1

/-- The circle `a = 0` of the sphere, inside the first piece. -/
noncomputable def coreU (m n : ℤ) : C(Circle, ↥(pieceU m n)) where
  toFun ζ := ⟨(0, (ζ : ℂ)), by
    refine ⟨?_, Circle.coe_ne_zero ζ, fun h => ?_⟩
    · change ‖(0 : ℂ)‖ ^ 2 + ‖(ζ : ℂ)‖ ^ 2 = 1
      rw [norm_zero, Circle.norm_coe]
      norm_num
    · change 1 / 2 ≤ ‖(0 : ℂ)‖ ^ 2 at h
      rw [norm_zero] at h
      norm_num at h⟩
  continuous_toFun :=
    (continuous_const.prodMk continuous_subtype_val).subtype_mk _

/-- The deformation of the first piece onto its core circle. -/
noncomputable def shrinkU (m n : ℤ) : C(I × ↥(pieceU m n), ↥(pieceU m n)) where
  toFun p := ⟨shrink p.1 p.2.1, shrink_mem_pieceU p.1.2.1 p.1.2.2 p.2.2⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    refine continuousOn_shrink.comp_continuous
      ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd)) fun p => ?_
    exact p.2.2.2.1

/-- The first piece is homotopy equivalent to the unit circle, through the direction of the
second coordinate. -/
noncomputable def pieceUHomotopyEquiv (m n : ℤ) :
    ContinuousMap.HomotopyEquiv ↥(pieceU m n) Circle where
  toFun := dirSnd m n
  invFun := coreU m n
  left_inv :=
    ⟨{ toContinuousMap := shrinkU m n
       map_zero_left := fun x => by
         apply Subtype.ext
         change shrink 0 x.1 = ((0 : ℂ), (Circle.unitVector x.1.2 x.2.2.1 : ℂ))
         rw [shrink_zero]
         rfl
       map_one_left := fun x => by
         apply Subtype.ext
         change shrink 1 x.1 = x.1
         exact shrink_one x.2.1 }⟩
  right_inv := by
    have h : (dirSnd m n).comp (coreU m n) = ContinuousMap.id Circle := by
      ext ζ
      change ((Circle.unitVector (ζ : ℂ) (Circle.coe_ne_zero ζ) : Circle) : ℂ) = ζ
      rw [← dir_eq_unitVector, dir_coe]
    rw [h]

/-- The first piece is path-connected. -/
theorem isPathConnected_pieceU (m n : ℤ) : IsPathConnected (pieceU m n) := by
  have hc : IsPathConnected (range fun ζ : Circle => ((coreU m n ζ : ↥(pieceU m n)) : ℂ × ℂ)) :=
    isPathConnected_range (continuous_subtype_val.comp (coreU m n).continuous)
  have hsub : (range fun ζ : Circle => ((coreU m n ζ : ↥(pieceU m n)) : ℂ × ℂ)) ⊆ pieceU m n := by
    rintro _ ⟨ζ, rfl⟩
    exact (coreU m n ζ).2
  refine ⟨((coreU m n 1 : ↥(pieceU m n)) : ℂ × ℂ), (coreU m n 1).2, fun {x} hx => ?_⟩
  have h1 : JoinedIn (pieceU m n) ((coreU m n 1 : ↥(pieceU m n)) : ℂ × ℂ)
      ((coreU m n (dirSnd m n ⟨x, hx⟩) : ↥(pieceU m n)) : ℂ × ℂ) :=
    (hc.joinedIn _ ⟨1, rfl⟩ _ ⟨dirSnd m n ⟨x, hx⟩, rfl⟩).mono hsub
  refine h1.trans ?_
  let γ : Path ((coreU m n (dirSnd m n ⟨x, hx⟩) : ↥(pieceU m n)) : ℂ × ℂ) x :=
    { toFun := fun t => ((shrinkU m n (t, ⟨x, hx⟩) : ↥(pieceU m n)) : ℂ × ℂ)
      continuous_toFun := continuous_subtype_val.comp
        ((shrinkU m n).continuous.comp (continuous_id.prodMk continuous_const))
      source' := by
        change shrink 0 x = ((0 : ℂ), (Circle.unitVector x.2 hx.2.1 : ℂ))
        rw [shrink_zero]
        rfl
      target' := by
        change shrink 1 x = x
        exact shrink_one hx.1 }
  exact ⟨γ, fun t => (shrinkU m n (t, ⟨x, hx⟩)).2⟩

/-- The second piece is path-connected. -/
theorem isPathConnected_pieceV (m n : ℤ) : IsPathConnected (pieceV m n) := by
  have h := (isPathConnected_pieceU n m).image continuous_swap
  rwa [image_swap_eq_preimage_swap] at h

/-- The exchange of the coordinates, from the second piece of `T(m, n)` to the first piece of
`T(n, m)`. -/
noncomputable def swapV (m n : ℤ) : ↥(pieceV m n) ≃ₜ ↥(pieceU n m) :=
  (Homeomorph.prodComm ℂ ℂ).subtype fun _ => Iff.rfl

/-- The second piece is homotopy equivalent to the unit circle, through the direction of the
first coordinate. -/
noncomputable def pieceVHomotopyEquiv (m n : ℤ) :
    ContinuousMap.HomotopyEquiv ↥(pieceV m n) Circle :=
  (swapV m n).toHomotopyEquiv.trans (pieceUHomotopyEquiv n m)

/-- The direction of the first coordinate, on the second piece. -/
noncomputable def dirFst (m n : ℤ) : C(↥(pieceV m n), Circle) :=
  Circle.unitVectorMap (fun x => x.1.1) (continuous_fst.comp continuous_subtype_val)
    fun x => (mem_pieceV_iff.1 x.2).2.1

/-- The homotopy equivalence of the first piece with the circle is the direction of the second
coordinate. -/
theorem pieceUHomotopyEquiv_apply (m n : ℤ) (x : ↥(pieceU m n)) :
    pieceUHomotopyEquiv m n x = dirSnd m n x := rfl

/-- The homotopy equivalence of the second piece with the circle is the direction of the first
coordinate. -/
theorem pieceVHomotopyEquiv_apply (m n : ℤ) (x : ↥(pieceV m n)) :
    pieceVHomotopyEquiv m n x = dirFst m n x := rfl

/-! ### Points in polar coordinates -/

/-- The point of `ℂ²` with polar coordinates `(ρ₁, θ₁)` and `(ρ₂, θ₂)`. -/
noncomputable def pt (ρ₁ ρ₂ θ₁ θ₂ : ℝ) : ℂ × ℂ :=
  (ρ₁ • (Circle.exp θ₁ : ℂ), ρ₂ • (Circle.exp θ₂ : ℂ))

/-- The norm of the first coordinate of the point with polar coordinates `(ρ₁, θ₁)`, `(ρ₂, θ₂)`. -/
theorem norm_pt_fst {ρ₁ : ℝ} (h : 0 ≤ ρ₁) (ρ₂ θ₁ θ₂ : ℝ) : ‖(pt ρ₁ ρ₂ θ₁ θ₂).1‖ = ρ₁ := by
  change ‖ρ₁ • (Circle.exp θ₁ : ℂ)‖ = ρ₁
  rw [norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg h]

/-- The norm of the second coordinate of the point with polar coordinates `(ρ₁, θ₁)`, `(ρ₂, θ₂)`. -/
theorem norm_pt_snd {ρ₂ : ℝ} (h : 0 ≤ ρ₂) (ρ₁ θ₁ θ₂ : ℝ) : ‖(pt ρ₁ ρ₂ θ₁ θ₂).2‖ = ρ₂ := by
  change ‖ρ₂ • (Circle.exp θ₂ : ℂ)‖ = ρ₂
  rw [norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg h]

/-- The direction of the first coordinate of the point with polar coordinates `(ρ₁, θ₁)`,
`(ρ₂, θ₂)`. -/
theorem dir_pt_fst {ρ₁ : ℝ} (h : 0 < ρ₁) (ρ₂ θ₁ θ₂ : ℝ) :
    dir (pt ρ₁ ρ₂ θ₁ θ₂).1 = Circle.exp θ₁ := by
  change dir (ρ₁ • (Circle.exp θ₁ : ℂ)) = _
  rw [dir_smul h, dir_coe]

/-- The direction of the second coordinate of the point with polar coordinates `(ρ₁, θ₁)`,
`(ρ₂, θ₂)`. -/
theorem dir_pt_snd {ρ₂ : ℝ} (h : 0 < ρ₂) (ρ₁ θ₁ θ₂ : ℝ) :
    dir (pt ρ₁ ρ₂ θ₁ θ₂).2 = Circle.exp θ₂ := by
  change dir (ρ₂ • (Circle.exp θ₂ : ℂ)) = _
  rw [dir_smul h, dir_coe]

/-- The point with given polar coordinates depends continuously on them. -/
theorem continuous_pt : Continuous fun p : ℝ × ℝ × ℝ × ℝ => pt p.1 p.2.1 p.2.2.1 p.2.2.2 := by
  unfold pt
  refine Continuous.prodMk ?_ ?_
  · exact continuous_fst.smul
      (continuous_subtype_val.comp (Circle.exp.continuous.comp (by fun_prop)))
  · exact (continuous_fst.comp continuous_snd).smul
      (continuous_subtype_val.comp (Circle.exp.continuous.comp (by fun_prop)))

/-- A point with positive radii on the unit sphere lies in both pieces as soon as its angles
satisfy `exp (m θ₁) ≠ exp (n θ₂)`. -/
theorem pt_mem_inter {m n : ℤ} {ρ₁ ρ₂ θ₁ θ₂ : ℝ} (h1 : 0 < ρ₁) (h2 : 0 < ρ₂)
    (h : ρ₁ ^ 2 + ρ₂ ^ 2 = 1) (hθ : Circle.exp (m * θ₁) ≠ Circle.exp (n * θ₂)) :
    pt ρ₁ ρ₂ θ₁ θ₂ ∈ pieceU m n ∩ pieceV m n := by
  rw [mem_pieceU_inter_pieceV_iff, norm_pt_fst h1.le, norm_pt_snd h2.le, dir_pt_fst h1,
    dir_pt_snd h2]
  refine ⟨h, ?_, ?_, ?_⟩
  · exact smul_ne_zero h1.ne' (Circle.coe_ne_zero _)
  · exact smul_ne_zero h2.ne' (Circle.coe_ne_zero _)
  · intro h3
    apply hθ
    apply Circle.ext
    rw [← zsmul_eq_mul, ← zsmul_eq_mul, Circle.exp_zsmul, Circle.exp_zsmul, Circle.coe_zpow,
      Circle.coe_zpow]
    exact h3

/-- Every point of the intersection of the two pieces has polar coordinates of a special form:
for `u m + w n = 1`, its angles are `u θ + n s` and `- w θ + m s` with `0 < θ < 2π`. -/
theorem exists_eq_pt_of_mem_inter {m n u w : ℤ} (huw : u * m + w * n = 1) {x : ℂ × ℂ}
    (hx : x ∈ pieceU m n ∩ pieceV m n) :
    ∃ ρ θ s : ℝ, ρ ∈ Ioo (0 : ℝ) 1 ∧ θ ∈ Ioo 0 (2 * Real.pi) ∧
      x = pt (Real.sqrt ρ) (Real.sqrt (1 - ρ)) (u * θ + n * s) (-(w * θ) + m * s) := by
  obtain ⟨hs, hx1, hx2, hd⟩ := mem_pieceU_inter_pieceV_iff.1 hx
  have hn1 : 0 < ‖x.1‖ := norm_pos_iff.2 hx1
  have hn2 : 0 < ‖x.2‖ := norm_pos_iff.2 hx2
  have hp : (0 : ℝ) < 2 * Real.pi := by positivity
  have huw' : (u : ℝ) * m + w * n = 1 := by exact_mod_cast huw
  set a := Complex.arg x.1 with ha
  set b := Complex.arg x.2 with hb
  have hxa : x.1 = ‖x.1‖ • (Circle.exp a : ℂ) := by
    rw [Complex.real_smul, Circle.coe_exp, Complex.norm_mul_exp_arg_mul_I]
  have hxb : x.2 = ‖x.2‖ • (Circle.exp b : ℂ) := by
    rw [Complex.real_smul, Circle.coe_exp, Complex.norm_mul_exp_arg_mul_I]
  have hda : dir x.1 = Circle.exp a := by
    rw [hxa, dir_smul hn1, dir_coe]
  have hdb : dir x.2 = Circle.exp b := by
    rw [hxb, dir_smul hn2, dir_coe]
  -- the angle of `dir a ^ m / dir c ^ n`, brought into `(0, 2π)`
  set j : ℤ := ⌊(m * a - n * b) / (2 * Real.pi)⌋ with hj
  have hj1 : (j : ℝ) * (2 * Real.pi) ≤ m * a - n * b := by
    have := Int.floor_le ((m * a - n * b) / (2 * Real.pi))
    rwa [le_div_iff₀ hp] at this
  have hj2 : m * a - n * b < (j + 1) * (2 * Real.pi) := by
    have := Int.lt_floor_add_one ((m * a - n * b) / (2 * Real.pi))
    rwa [div_lt_iff₀ hp] at this
  have hj3 : (j : ℝ) * (2 * Real.pi) ≠ m * a - n * b := by
    intro h
    apply hd
    have h5 : Circle.exp (m * a) = Circle.exp (n * b) :=
      Circle.exp_eq_exp.2 ⟨j, by linarith⟩
    rw [hda, hdb, ← Circle.coe_zpow, ← Circle.coe_zpow, ← Circle.exp_zsmul, ← Circle.exp_zsmul,
      zsmul_eq_mul, zsmul_eq_mul, h5]
  refine ⟨‖x.1‖ ^ 2, m * a - n * b - j * (2 * Real.pi), w * a + u * b, ⟨by positivity, ?_⟩,
    ⟨?_, ?_⟩, ?_⟩
  · have : 0 < ‖x.2‖ ^ 2 := by positivity
    exact (lt_add_of_pos_right _ this).trans_eq hs
  · exact sub_pos.2 (lt_of_le_of_ne hj1 hj3)
  · linarith
  · have e1 : Real.sqrt (‖x.1‖ ^ 2) = ‖x.1‖ := Real.sqrt_sq hn1.le
    have e2 : Real.sqrt (1 - ‖x.1‖ ^ 2) = ‖x.2‖ := by
      rw [show 1 - ‖x.1‖ ^ 2 = ‖x.2‖ ^ 2 from sub_eq_iff_eq_add'.2 hs.symm, Real.sqrt_sq hn2.le]
    have e3 : Circle.exp (u * (m * a - n * b - j * (2 * Real.pi)) + n * (w * a + u * b)) =
        Circle.exp a := by
      rw [Circle.exp_eq_exp]
      refine ⟨-(j * u), ?_⟩
      push_cast
      linear_combination a * huw'
    have e4 : Circle.exp (-(w * (m * a - n * b - j * (2 * Real.pi))) + m * (w * a + u * b)) =
        Circle.exp b := by
      rw [Circle.exp_eq_exp]
      refine ⟨j * w, ?_⟩
      push_cast
      linear_combination b * huw'
    unfold pt
    rw [e1, e2, e3, e4, ← hxa, ← hxb]

/-- The intersection of the two pieces is path-connected, for coprime `m` and `n`. -/
theorem isPathConnected_inter {m n u w : ℤ} (huw : u * m + w * n = 1) :
    IsPathConnected (pieceU m n ∩ pieceV m n) := by
  have hp : (0 : ℝ) < 2 * Real.pi := by positivity
  have huw' : (u : ℝ) * m + w * n = 1 := by exact_mod_cast huw
  have hD : IsPathConnected
      ((Ioo (0 : ℝ) 1) ×ˢ ((Ioo (0 : ℝ) (2 * Real.pi)) ×ˢ (univ : Set ℝ))) := by
    refine Convex.isPathConnected ((convex_Ioo 0 1).prod ((convex_Ioo 0 _).prod convex_univ)) ?_
    exact ⟨(1 / 2, Real.pi, 0), ⟨by norm_num, by norm_num⟩,
      ⟨Real.pi_pos, by linarith [Real.pi_pos]⟩, mem_univ _⟩
  have hF : Continuous fun p : ℝ × ℝ × ℝ =>
      pt (Real.sqrt p.1) (Real.sqrt (1 - p.1)) (u * p.2.1 + n * p.2.2)
        (-(w * p.2.1) + m * p.2.2) :=
    continuous_pt.comp ((Real.continuous_sqrt.comp continuous_fst).prodMk
      ((Real.continuous_sqrt.comp (continuous_const.sub continuous_fst)).prodMk
        ((by fun_prop : Continuous fun p : ℝ × ℝ × ℝ => (u : ℝ) * p.2.1 + n * p.2.2).prodMk
          (by fun_prop : Continuous fun p : ℝ × ℝ × ℝ => -((w : ℝ) * p.2.1) + m * p.2.2))))
  have himage : (fun p : ℝ × ℝ × ℝ =>
      pt (Real.sqrt p.1) (Real.sqrt (1 - p.1)) (u * p.2.1 + n * p.2.2)
        (-(w * p.2.1) + m * p.2.2)) ''
      ((Ioo (0 : ℝ) 1) ×ˢ ((Ioo (0 : ℝ) (2 * Real.pi)) ×ˢ (univ : Set ℝ))) =
      pieceU m n ∩ pieceV m n := by
    apply Subset.antisymm
    · rintro _ ⟨⟨ρ, θ, s⟩, ⟨hρ, hθ, -⟩, rfl⟩
      have hρ1 : 0 < ρ := hρ.1
      have hρ2 : 0 < 1 - ρ := sub_pos.2 hρ.2
      refine pt_mem_inter (Real.sqrt_pos.2 hρ1) (Real.sqrt_pos.2 hρ2) ?_ ?_
      · rw [Real.sq_sqrt hρ1.le, Real.sq_sqrt hρ2.le]
        exact add_sub_cancel _ _
      · rw [Ne, Circle.exp_eq_exp]
        rintro ⟨k, hk⟩
        have hθk : θ = k * (2 * Real.pi) := by
          change (m : ℝ) * (u * θ + n * s) = n * (-(w * θ) + m * s) + k * (2 * Real.pi) at hk
          linear_combination hk - θ * huw'
        have h1 : (0 : ℝ) < k := by
          have := hθ.1
          rw [hθk] at this
          exact pos_of_mul_pos_left this hp.le
        have h2 : (k : ℝ) < 1 := by
          have := hθ.2
          rw [hθk] at this
          nlinarith
        have h3 : (0 : ℤ) < k := by exact_mod_cast h1
        have h4 : k < 1 := by exact_mod_cast h2
        omega
    · intro x hx
      obtain ⟨ρ, θ, s, hρ, hθ, rfl⟩ := exists_eq_pt_of_mem_inter huw hx
      exact ⟨(ρ, θ, s), ⟨hρ, hθ, mem_univ _⟩, rfl⟩
  rw [← himage]
  exact hD.image hF


/-! ### Winding numbers on the pieces -/

open FundamentalGroup

/-- The identification of the fundamental group of the first piece with the integers. -/
noncomputable def equivU (m n : ℤ) (x : ↥(pieceU m n)) :
    FundamentalGroup ↥(pieceU m n) x ≃* Multiplicative ℤ :=
  (FundamentalGroup.mulEquivOfHomotopyEquiv (pieceUHomotopyEquiv m n) x).trans
    (Circle.fundamentalGroupEquiv _)

/-- The identification of the fundamental group of the second piece with the integers. -/
noncomputable def equivV (m n : ℤ) (x : ↥(pieceV m n)) :
    FundamentalGroup ↥(pieceV m n) x ≃* Multiplicative ℤ :=
  (FundamentalGroup.mulEquivOfHomotopyEquiv (pieceVHomotopyEquiv m n) x).trans
    (Circle.fundamentalGroupEquiv _)

/-- The integer of a loop of the first piece is the winding number of the direction of its
second coordinate. -/
theorem equivU_apply (m n : ℤ) (x : ↥(pieceU m n)) (c : FundamentalGroup ↥(pieceU m n) x) :
    equivU m n x c = windingHom (dirSnd m n) x c := by
  obtain ⟨γ, rfl⟩ := exists_eq_fromPath_mk c
  rfl

/-- The integer of a loop of the second piece is the winding number of the direction of its
first coordinate. -/
theorem equivV_apply (m n : ℤ) (x : ↥(pieceV m n)) (c : FundamentalGroup ↥(pieceV m n) x) :
    equivV m n x c = windingHom (dirFst m n) x c := by
  obtain ⟨γ, rfl⟩ := exists_eq_fromPath_mk c
  rfl

/-- The direction of the first coordinate, on the intersection of the two pieces. -/
noncomputable def interDirFst (m n : ℤ) : C(↥(pieceU m n ∩ pieceV m n), Circle) :=
  Circle.unitVectorMap (fun x => x.1.1) (continuous_fst.comp continuous_subtype_val)
    fun x => (mem_pieceU_inter_pieceV_iff.1 x.2).2.1

/-- The direction of the second coordinate, on the intersection of the two pieces. -/
noncomputable def interDirSnd (m n : ℤ) : C(↥(pieceU m n ∩ pieceV m n), Circle) :=
  Circle.unitVectorMap (fun x => x.1.2) (continuous_snd.comp continuous_subtype_val)
    fun x => (mem_pieceU_inter_pieceV_iff.1 x.2).2.2.1

/-- A loop of the intersection, viewed in the first piece, winds along the direction of the second
coordinate as it does in the intersection. -/
theorem windingHom_dirSnd_map_inclusion (m n : ℤ) (x : ↥(pieceU m n ∩ pieceV m n))
    (c : FundamentalGroup ↥(pieceU m n ∩ pieceV m n) x) :
    windingHom (dirSnd m n) _
        (FundamentalGroup.map (ContinuousMap.inclusion inter_subset_left) x c) =
      windingHom (interDirSnd m n) x c := by
  obtain ⟨γ, rfl⟩ := exists_eq_fromPath_mk c
  rfl

/-- A loop of the intersection, viewed in the second piece, winds along the direction of the first
coordinate as it does in the intersection. -/
theorem windingHom_dirFst_map_inclusion (m n : ℤ) (x : ↥(pieceU m n ∩ pieceV m n))
    (c : FundamentalGroup ↥(pieceU m n ∩ pieceV m n) x) :
    windingHom (dirFst m n) _
        (FundamentalGroup.map (ContinuousMap.inclusion inter_subset_right) x c) =
      windingHom (interDirFst m n) x c := by
  obtain ⟨γ, rfl⟩ := exists_eq_fromPath_mk c
  rfl

/-- Along a loop of the intersection of the two pieces, the directions of the two coordinates
wind `k n` and `k m` times, for one integer `k`. -/
theorem exists_windingHom_inter_eq {m n u w : ℤ} (huw : u * m + w * n = 1)
    (x : ↥(pieceU m n ∩ pieceV m n)) (c : FundamentalGroup ↥(pieceU m n ∩ pieceV m n) x) :
    ∃ k : ℤ, windingHom (interDirSnd m n) x c = Multiplicative.ofAdd (k * m) ∧
      windingHom (interDirFst m n) x c = Multiplicative.ofAdd (k * n) := by
  let ξ : C(↥(pieceU m n ∩ pieceV m n), Circle) :=
    ⟨fun y => interDirFst m n y ^ m * interDirSnd m n y ^ (-n),
      ((interDirFst m n).continuous.zpow m).mul ((interDirSnd m n).continuous.zpow (-n))⟩
  have hξ : ∀ y, ξ y ≠ 1 := by
    intro y hy
    have h1 : interDirFst m n y ^ m = interDirSnd m n y ^ n := by
      have h2 : interDirFst m n y ^ m * interDirSnd m n y ^ (-n) = 1 := hy
      rwa [zpow_neg, mul_inv_eq_one] at h2
    have h3 := congrArg (fun z : Circle => (z : ℂ)) h1
    exact (mem_pieceU_inter_pieceV_iff.1 y.2).2.2.2 h3
  have h0 := windingHom_eq_one_of_forall_ne_one ξ hξ x c
  have h1 := windingHom_zpow_mul_zpow (interDirFst m n) (interDirSnd m n) ξ m (-n)
    (fun _ => rfl) x c
  rw [h0] at h1
  have hAB : m * Multiplicative.toAdd (windingHom (interDirFst m n) x c) +
      -n * Multiplicative.toAdd (windingHom (interDirSnd m n) x c) = 0 := by
    have h2 := congrArg Multiplicative.toAdd h1
    rw [toAdd_one, toAdd_mul, toAdd_zpow, toAdd_zpow, smul_eq_mul, smul_eq_mul] at h2
    exact h2.symm
  refine ⟨u * Multiplicative.toAdd (windingHom (interDirSnd m n) x c) +
    w * Multiplicative.toAdd (windingHom (interDirFst m n) x c), ?_, ?_⟩
  · apply Multiplicative.toAdd.injective
    rw [toAdd_ofAdd]
    linear_combination (-w) * hAB -
      Multiplicative.toAdd (windingHom (interDirSnd m n) x c) * huw
  · apply Multiplicative.toAdd.injective
    rw [toAdd_ofAdd]
    linear_combination u * hAB - Multiplicative.toAdd (windingHom (interDirFst m n) x c) * huw

/-! ### A loop of the intersection parallel to the knot -/

/-- A closed curve on the Clifford torus, parallel to the torus knot `T(m, n)`: its angles are
`π u + 2π n t` and `- π w + 2π m t`. -/
noncomputable def loopFun (m n u w : ℤ) (t : ℝ) : ℂ × ℂ :=
  pt (Real.sqrt 2)⁻¹ (Real.sqrt 2)⁻¹ (Real.pi * u + n * (2 * Real.pi * t))
    (-(Real.pi * w) + m * (2 * Real.pi * t))

/-- The parallel curve lies in both pieces. -/
theorem loopFun_mem {m n u w : ℤ} (huw : u * m + w * n = 1) (t : ℝ) :
    loopFun m n u w t ∈ pieceU m n ∩ pieceV m n := by
  have h2 : (0 : ℝ) < (Real.sqrt 2)⁻¹ := inv_pos.2 (Real.sqrt_pos.2 two_pos)
  have huw' : (u : ℝ) * m + w * n = 1 := by exact_mod_cast huw
  refine pt_mem_inter h2 h2 ?_ ?_
  · rw [inv_pow, Real.sq_sqrt two_pos.le]
    norm_num
  · rw [Ne, Circle.exp_eq_exp]
    rintro ⟨k, hk⟩
    have h3 : (1 : ℝ) = 2 * k := by
      have h4 : Real.pi * (1 - 2 * k) = 0 := by linear_combination hk - Real.pi * huw'
      rcases mul_eq_zero.1 h4 with h5 | h5
      · exact absurd h5 Real.pi_ne_zero
      · exact sub_eq_zero.1 h5
    have h6 : (1 : ℤ) = 2 * k := by exact_mod_cast h3
    omega

/-- The parallel curve is closed. -/
theorem loopFun_one (m n u w : ℤ) : loopFun m n u w 1 = loopFun m n u w 0 := by
  unfold loopFun pt
  have e1 : Circle.exp (Real.pi * u + n * (2 * Real.pi * 1)) =
      Circle.exp (Real.pi * u + n * (2 * Real.pi * 0)) :=
    Circle.exp_eq_exp.2 ⟨n, by ring⟩
  have e2 : Circle.exp (-(Real.pi * w) + m * (2 * Real.pi * 1)) =
      Circle.exp (-(Real.pi * w) + m * (2 * Real.pi * 0)) :=
    Circle.exp_eq_exp.2 ⟨m, by ring⟩
  rw [e1, e2]

/-- The parallel curve is continuous. -/
theorem continuous_loopFun (m n u w : ℤ) : Continuous (loopFun m n u w) :=
  continuous_pt.comp (continuous_const.prodMk (continuous_const.prodMk
    ((by fun_prop : Continuous fun t : ℝ => Real.pi * u + n * (2 * Real.pi * t)).prodMk
      (by fun_prop : Continuous fun t : ℝ => -(Real.pi * w) + m * (2 * Real.pi * t)))))

/-- The base point of the intersection of the two pieces. -/
noncomputable def basePoint {m n u w : ℤ} (huw : u * m + w * n = 1) :
    ↥(pieceU m n ∩ pieceV m n) :=
  ⟨loopFun m n u w 0, loopFun_mem huw 0⟩

/-- The loop of the intersection of the two pieces parallel to the knot. -/
noncomputable def parallelLoop {m n u w : ℤ} (huw : u * m + w * n = 1) :
    Path (basePoint huw) (basePoint huw) where
  toFun t := ⟨loopFun m n u w t, loopFun_mem huw t⟩
  continuous_toFun :=
    ((continuous_loopFun m n u w).comp continuous_subtype_val).subtype_mk _
  source' := rfl
  target' := Subtype.ext (loopFun_one m n u w)

/-- The direction of the second coordinate winds `m` times along the parallel loop. -/
theorem windingHom_interDirSnd_parallelLoop {m n u w : ℤ} (huw : u * m + w * n = 1) :
    windingHom (interDirSnd m n) (basePoint huw)
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (parallelLoop huw))) =
      Multiplicative.ofAdd m := by
  have h2 : (0 : ℝ) < (Real.sqrt 2)⁻¹ := inv_pos.2 (Real.sqrt_pos.2 two_pos)
  refine windingHom_mk_eq (interDirSnd m n) (parallelLoop huw)
    ⟨fun t : I => -(Real.pi * w) + m * (2 * Real.pi * t), by fun_prop⟩ (fun t => ?_) m ?_
  · apply Circle.ext
    change ((Circle.exp (-(Real.pi * w) + m * (2 * Real.pi * t)) : Circle) : ℂ) =
      dir (loopFun m n u w t).2
    rw [loopFun, dir_pt_snd h2]
  · change -(Real.pi * w) + m * (2 * Real.pi * ((1 : I) : ℝ)) =
      -(Real.pi * w) + m * (2 * Real.pi * ((0 : I) : ℝ)) + m * (2 * Real.pi)
    rw [Icc.coe_one, Icc.coe_zero]
    ring

/-- The direction of the first coordinate winds `n` times along the parallel loop. -/
theorem windingHom_interDirFst_parallelLoop {m n u w : ℤ} (huw : u * m + w * n = 1) :
    windingHom (interDirFst m n) (basePoint huw)
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (parallelLoop huw))) =
      Multiplicative.ofAdd n := by
  have h2 : (0 : ℝ) < (Real.sqrt 2)⁻¹ := inv_pos.2 (Real.sqrt_pos.2 two_pos)
  refine windingHom_mk_eq (interDirFst m n) (parallelLoop huw)
    ⟨fun t : I => Real.pi * u + n * (2 * Real.pi * t), by fun_prop⟩ (fun t => ?_) n ?_
  · apply Circle.ext
    change ((Circle.exp (Real.pi * u + n * (2 * Real.pi * t)) : Circle) : ℂ) =
      dir (loopFun m n u w t).1
    rw [loopFun, dir_pt_fst h2]
  · change Real.pi * u + n * (2 * Real.pi * ((1 : I) : ℝ)) =
      Real.pi * u + n * (2 * Real.pi * ((0 : I) : ℝ)) + n * (2 * Real.pi)
    rw [Icc.coe_one, Icc.coe_zero]
    ring

/-! ### The fundamental group -/

/-- The union of the two pieces is path-connected, for coprime `m` and `n`. -/
theorem isPathConnected_union {m n : ℤ} (h : IsCoprime m n) :
    IsPathConnected (pieceU m n ∪ pieceV m n) := by
  obtain ⟨u, w, huw⟩ := h
  exact (isPathConnected_pieceU m n).union (isPathConnected_pieceV m n)
    ⟨loopFun m n u w 0, loopFun_mem huw 0⟩

/-- **The group of a torus knot, in the model.**  For `u m + w n = 1`, the fundamental group of
the union of the two pieces, the complement of the torus knot `T(m, n)` in the unit sphere of
`ℂ²`, is `⟨x, y | x ^ m = y ^ n⟩`.  The generator `x` is the class of the loops of the first piece
along which the direction of the second coordinate winds once, and `y` is the class of the loops
of the second piece along which the direction of the first coordinate winds once. -/
theorem exists_mulEquiv_presentedGroup_of_eq_one {m n u w : ℤ} (huw : u * m + w * n = 1) :
    ∃ Φ : FundamentalGroup ↥(pieceU m n ∪ pieceV m n)
        ⟨loopFun m n u w 0, Or.inl (loopFun_mem huw 0).1⟩ ≃*
        PresentedGroup {FreeGroup.zpowRelator m n},
      Φ (FundamentalGroup.map (ContinuousMap.inclusion subset_union_left)
          ⟨loopFun m n u w 0, (loopFun_mem huw 0).1⟩
          ((equivU m n ⟨loopFun m n u w 0, (loopFun_mem huw 0).1⟩).symm
            (Multiplicative.ofAdd 1))) = PresentedGroup.of 0 ∧
        Φ (FundamentalGroup.map (ContinuousMap.inclusion subset_union_right)
          ⟨loopFun m n u w 0, (loopFun_mem huw 0).2⟩
          ((equivV m n ⟨loopFun m n u w 0, (loopFun_mem huw 0).2⟩).symm
            (Multiplicative.ofAdd 1))) = PresentedGroup.of 1 := by
  refine exists_mulEquiv_presentedGroup_zpowRelator (exists_isOpen_inter_eq_pieceU m n)
    (exists_isOpen_inter_eq_pieceV m n) (isPathConnected_pieceU m n) (isPathConnected_pieceV m n)
    (isPathConnected_inter huw) (loopFun_mem huw 0).1 (loopFun_mem huw 0).2
    (equivU m n ⟨loopFun m n u w 0, (loopFun_mem huw 0).1⟩)
    (equivV m n ⟨loopFun m n u w 0, (loopFun_mem huw 0).2⟩) m n ?_ ?_
  · intro c
    obtain ⟨k, hk1, hk2⟩ := exists_windingHom_inter_eq huw (basePoint huw) c
    exact ⟨k, (equivU_apply m n _ _).trans
        ((windingHom_dirSnd_map_inclusion m n (basePoint huw) c).trans hk1),
      (equivV_apply m n _ _).trans
        ((windingHom_dirFst_map_inclusion m n (basePoint huw) c).trans hk2)⟩
  · exact ⟨FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (parallelLoop huw)),
      (equivU_apply m n _ _).trans
        ((windingHom_dirSnd_map_inclusion m n (basePoint huw) _).trans
          (windingHom_interDirSnd_parallelLoop huw)),
      (equivV_apply m n _ _).trans
        ((windingHom_dirFst_map_inclusion m n (basePoint huw) _).trans
          (windingHom_interDirFst_parallelLoop huw))⟩

/-- For coprime `m` and `n`, the fundamental group of the union of the two pieces, at any base
point, is isomorphic to `⟨x, y | x ^ m = y ^ n⟩`. -/
theorem nonempty_mulEquiv_presentedGroup {m n : ℤ} (h : IsCoprime m n)
    (x : ↥(pieceU m n ∪ pieceV m n)) :
    Nonempty (FundamentalGroup ↥(pieceU m n ∪ pieceV m n) x ≃*
      PresentedGroup {FreeGroup.zpowRelator m n}) := by
  have hpc : PathConnectedSpace ↥(pieceU m n ∪ pieceV m n) :=
    isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_union h)
  obtain ⟨u, w, huw⟩ := h
  obtain ⟨Φ, -, -⟩ := exists_mulEquiv_presentedGroup_of_eq_one huw
  exact ⟨(FundamentalGroup.fundamentalGroupMulEquivOfPath
    (PathConnectedSpace.somePath x _)).trans Φ⟩

end Knot.TorusComplement
