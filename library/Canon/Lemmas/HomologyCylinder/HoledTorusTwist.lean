/-
A Dehn twist of the holed torus.
-/
import Canon.Lemmas.HomologyCylinder.HoledTorusModel
import Canon.Lemmas.SingularHomology.Detection
import Canon.Lemmas.SingularHomology.Pair
import Canon.Lemmas.SingularHomology.RelativeFunctor
import Canon.Lemmas.Surface.TypeCompact
import Canon.Lemmas.TopManifold.CollarInterior
import Canon.Surface.MappingClassGroup

/-!
# A Dehn twist of the holed torus

When `H_{n+1}(X) = 0` a map fixing `B` pointwise fixes every class of `H_{n+1}(X, B)`, as the
connecting map is injective.  On the holed torus the map `(z, w) ↦ (z k(w), w)`, for a map `k`
of degree one which is `1` near `w = 1`, fixes the boundary circle; it adds the first direction
to a loop in the second.

## Main results

* `AlgebraicTopology.relativeHomology.map_apply_eq_self_of_eqOn`: maps fixing `B` fix classes.
* `HomologyCylinder.HoledTorus.map_twist`: the twist fixes the classes modulo the circle.
* `HomologyCylinder.HoledTorus.exists_twist_loop`: it moves a loop in abelianised `π₁`.
-/

open CategoryTheory Set Metric Topology AlgebraicTopology TopManifold
open scoped unitInterval

noncomputable section

namespace AlgebraicTopology

variable {R : Type} [CommRing R] {X : Type} [TopologicalSpace X] {B : Set X} {n : ℕ}

/-- When `H_{n+1}(X) = 0`, a map fixing `B` pointwise fixes every class of `H_{n+1}(X, B)`. -/
theorem relativeHomology.map_apply_eq_self_of_eqOn
    (h : Subsingleton ((singularChainComplexB R (univ : Set X)).homology (n + 1))) (f : C(X, X))
    (hf : MapsTo f B B) (hfix : EqOn f id B)
    (z : relativeHomology R (univ : Set X) B (subset_univ _) (n + 1)) :
    (relativeHomology.map R f (subset_univ B) (subset_univ B) (mapsTo_univ _ _) hf (n + 1)).hom z =
      z := by
  have hid : restrictPair f hf = ContinuousMap.id ↥B :=
    ContinuousMap.ext fun x => Subtype.ext (hfix x.2)
  have hnat := congrArg (fun F => F.hom z) (relativeHomology.boundary_naturality R f
    (subset_univ B) (subset_univ B) (mapsTo_univ _ _) hf n)
  rw [hid, singularChainMap_id, HomologicalComplex.homologyMap_id, Category.comp_id] at hnat
  set z' := (relativeHomology.map R f (subset_univ B) (subset_univ B) (mapsTo_univ _ _) hf
    (n + 1)).hom z
  have h0 : (relativeHomology.boundary R (univ : Set X) B (subset_univ _) n).hom (z' - z) = 0 := by
    rw [map_sub, sub_eq_zero]
    exact hnat.symm
  obtain ⟨x, hx⟩ := (relativeHomology.boundary_eq_zero_iff R _ _ (subset_univ _) n _).1 h0
  rw [Subsingleton.elim x 0, map_zero] at hx
  exact sub_eq_zero.1 hx.symm

end AlgebraicTopology

namespace HomologyCylinder.HoledTorus

/-- The segment from the direction map of the twist to the identity of the circle. -/
def bandVec (s : ℝ) (w : Circle) : ℂ :=
  (((1 - s) * min (w : ℂ).re (1 / 2) + s * (w : ℂ).re : ℝ) : ℂ) +
    (((w : ℂ).im * ((1 - s) * max 0 (1 / 2 - (w : ℂ).re) + s) : ℝ) : ℂ) * Complex.I

/-- The vector of the band homotopy never vanishes. -/
theorem bandVec_ne_zero (s : I) (w : Circle) : bandVec s w ≠ 0 := by
  intro h
  have hw : (w : ℂ).re * (w : ℂ).re + (w : ℂ).im * (w : ℂ).im = 1 := by
    rw [← Complex.normSq_apply]
    exact Circle.normSq_coe w
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp only [bandVec, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.zero_re, Complex.zero_im,
    mul_zero, mul_one, sub_zero, add_zero, zero_add] at hre him
  have hs0 : (0 : ℝ) ≤ s := s.2.1
  have hs1 : (s : ℝ) ≤ 1 := s.2.2
  rcases le_total (1 / 2) (w : ℂ).re with ha | ha
  · rw [min_eq_right ha] at hre
    nlinarith
  · rw [min_eq_left ha] at hre
    rw [max_eq_right (by linarith)] at him
    have ha0 : (w : ℂ).re = 0 := by linarith
    rw [ha0] at him hw
    rcases mul_eq_zero.1 him with hb | hb <;> nlinarith

/-- The homotopy from the direction map of the twist to the identity of the circle. -/
def bandHomotopy : C(I × Circle, Circle) :=
  ⟨fun p => ⟨bandVec p.1 p.2 / (‖bandVec p.1 p.2‖ : ℂ), by
      show _ ∈ sphere (0 : ℂ) 1
      rw [mem_sphere_zero_iff_norm, norm_div, Complex.norm_real, norm_norm,
        div_self (norm_ne_zero_iff.2 (bandVec_ne_zero p.1 p.2))]⟩,
    by
      refine Continuous.subtype_mk (Continuous.div ?_ ?_ fun p => ?_) _
      · unfold bandVec
        fun_prop
      · unfold bandVec
        fun_prop
      · exact Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (bandVec_ne_zero p.1 p.2))⟩

/-- The band homotopy is the normalised vector. -/
theorem coe_bandHomotopy (s : I) (w : Circle) :
    (bandHomotopy (s, w) : ℂ) = bandVec s w / (‖bandVec s w‖ : ℂ) := rfl

/-- The band homotopy ends at the identity. -/
theorem bandHomotopy_one (w : Circle) : bandHomotopy (1, w) = w := by
  have h : bandVec 1 w = (w : ℂ) := by
    apply Complex.ext <;> simp [bandVec]
  apply Subtype.ext
  rw [coe_bandHomotopy, Set.Icc.coe_one, h, Circle.norm_coe, Complex.ofReal_one, div_one]

/-- The band homotopy starts at one near one. -/
theorem bandHomotopy_zero_of_half_le {w : Circle} (hw : 1 / 2 ≤ (w : ℂ).re) :
    bandHomotopy (0, w) = 1 := by
  have h : bandVec 0 w = ((1 / 2 : ℝ) : ℂ) := by
    rw [bandVec, min_eq_right hw, max_eq_left (sub_nonpos.2 hw)]
    simp
  apply Subtype.ext
  rw [coe_bandHomotopy, Set.Icc.coe_zero, h, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
  simp

/-- The band homotopy fixes one. -/
theorem bandHomotopy_apply_one (s : I) : bandHomotopy (s, 1) = 1 := by
  have h : bandVec s 1 = (((1 - (s : ℝ)) / 2 + s : ℝ) : ℂ) := by
    rw [bandVec, Circle.coe_one, Complex.one_re, Complex.one_im,
      min_eq_right (by norm_num : (1 : ℝ) / 2 ≤ 1)]
    simp
    ring
  have hpos : 0 < (1 - (s : ℝ)) / 2 + s := by
    have := s.2.1
    have := s.2.2
    linarith
  apply Subtype.ext
  rw [coe_bandHomotopy, h, Complex.norm_real, Real.norm_of_nonneg hpos.le,
    div_self (Complex.ofReal_ne_zero.2 hpos.ne'), Circle.coe_one]

/-- A map of degree one of the circle which is `1` near `1`. -/
def band : C(Circle, Circle) := bandHomotopy.comp ⟨fun w => (0, w), by fun_prop⟩

/-- On the closed disc the second angle is at most `1 / 2`. -/
theorem half_le_re_of_mem_cap {p : Circle × Circle} (hp : p ∈ cap) : 1 / 2 ≤ (p.2 : ℂ).re := by
  obtain ⟨v, hv, rfl⟩ := hp
  have hv' : ‖v‖ ≤ 1 := mem_closedBall_zero_iff.1 hv
  simp only [chart, StandardSurface.TorusChain.Genus.disc, StandardSurface.TorusChain.Genus.point,
    one_mul, Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
  set u := StandardSurface.TorusChain.Genus.shrink v
  have hu : ‖u‖ ≤ 1 / 2 := by
    rw [StandardSurface.TorusChain.Genus.norm_shrink, div_le_div_iff₀ (by positivity) two_pos]
    linarith
  have h1 : |u 1| ≤ 1 / 2 := ((PiLp.norm_apply_le u 1).trans hu)
  have := Real.one_sub_sq_div_two_le_cos (x := u 1)
  nlinarith [abs_le.1 h1, sq_abs (u 1)]

/-- Multiplying the first coordinate by a function of the second which is `1` near `1` preserves
the holed torus. -/
theorem mul_band_mem {k : C(Circle, Circle)} (hk : ∀ w : Circle, 1 / 2 ≤ (w : ℂ).re → k w = 1)
    {p : Circle × Circle} (hp : p ∈ holed) : (p.1 * k p.2, p.2) ∈ holed := by
  rw [mem_holed_iff] at hp ⊢
  intro h
  have hcap := half_le_re_of_mem_cap (image_mono ball_subset_closedBall h)
  rw [hk _ hcap, mul_one] at h
  exact hp h

/-- The inverse of `band` is `1` near `1`. -/
theorem band_inv (w : Circle) (hw : 1 / 2 ≤ (w : ℂ).re) : band⁻¹ w = 1 := by
  show (bandHomotopy (0, w))⁻¹ = 1
  rw [bandHomotopy_zero_of_half_le hw, inv_one]

/-- The Dehn twist of the holed torus. -/
def twist : ↥holed ≃ₜ ↥holed where
  toFun p := ⟨_, mul_band_mem (k := band) (fun _ hw => bandHomotopy_zero_of_half_le hw) p.2⟩
  invFun p := ⟨_, mul_band_mem band_inv p.2⟩
  left_inv p := Subtype.ext (Prod.ext (by simp [band]) rfl)
  right_inv p := Subtype.ext (Prod.ext (by simp [band]) rfl)
  continuous_toFun := Continuous.subtype_mk (by fun_prop) _
  continuous_invFun := Continuous.subtype_mk (by fun_prop) _

/-- The twist fixes the boundary. -/
theorem twist_mem_fixing : twist ∈ Homeomorph.fixing (manifoldBoundary 2 ↥holed) := by
  rw [manifoldBoundary_holed]
  intro p hp
  have h := half_le_re_of_mem_cap (image_mono sphere_subset_closedBall hp)
  refine Subtype.ext ?_
  show (p.1.1 * bandHomotopy (0, p.1.2), p.1.2) = p.1
  rw [bandHomotopy_zero_of_half_le h, mul_one]

/-- A homeomorphism fixing the circle fixes every class of the holed torus modulo it. -/
theorem map_apply_eq_self_of_mem_fixing {f : ↥holed ≃ₜ ↥holed}
    (hf : f ∈ Homeomorph.fixing (manifoldBoundary 2 ↥holed))
    (z : relativeHomology ℤ (univ : Set ↥holed) (manifoldBoundary 2 ↥holed) (subset_univ _) 2)
    (h : MapsTo (f : C(↥holed, ↥holed)) (manifoldBoundary 2 ↥holed)
      (manifoldBoundary 2 ↥holed)) :
    (relativeHomology.map ℤ (f : C(↥holed, ↥holed)) (subset_univ _) (subset_univ _)
      (mapsTo_univ _ _) h 2).hom z = z := by
  have hT := isOfType_holed.isTopologicalManifold
  have := isOfType_holed.compactSpace
  have := isOfType_holed.connectedSpace
  refine relativeHomology.map_apply_eq_self_of_eqOn ?_ _ h (fun x hx => hf x hx) z
  obtain ⟨Φ, hΦ, h0⟩ : base ∈ manifoldBoundary 2 ↥holed :=
    (Set.ext_iff.1 manifoldBoundary_holed base).2 ⟨_, by simp, rfl⟩
  exact subsingleton_homology_univ_of_boundary_point ℤ (exists_halfSpace_embedding hT)
    ⟨Φ.source, fun x => Φ x, ⟨base, hΦ⟩, Φ.open_source, Φ.isOpenEmbedding_restrict, h0⟩

/-- The twist fixes every class of the holed torus modulo its circle. -/
theorem map_twist
    (z : relativeHomology ℤ (univ : Set ↥holed) (manifoldBoundary 2 ↥holed) (subset_univ _) 2)
    (h : MapsTo (twist : C(↥holed, ↥holed)) (manifoldBoundary 2 ↥holed)
      (manifoldBoundary 2 ↥holed)) :
    (relativeHomology.map ℤ (twist : C(↥holed, ↥holed)) (subset_univ _) (subset_univ _)
      (mapsTo_univ _ _) h 2).hom z = z :=
  map_apply_eq_self_of_mem_fixing twist_mem_fixing z h

/-- The twist fixes the base point. -/
theorem twist_base : twist base = base :=
  twist_mem_fixing base ((Set.ext_iff.1 manifoldBoundary_holed base).2 ⟨_, by simp, rfl⟩)

/-- **The twist moves the abelianised fundamental group.**  For a loop `x` at the base point and a
homomorphism to `ℤ` the value on the image of `x` exceeds that on `x` by one. -/
theorem exists_twist_loop :
    ∃ (x : FundamentalGroup ↥holed base) (h : FundamentalGroup ↥holed base →* Multiplicative ℤ),
      h (FundamentalGroup.mapOfEq (twist : C(↥holed, ↥holed)) twist_base x) =
        h x * Multiplicative.ofAdd 1 := by
  -- the loop in the second direction
  have hy : ∀ t : ℝ, (Circle.exp (1 / 2), Circle.exp t) ∈ holed := by
    intro t
    rw [mem_holed_iff, StandardSurface.TorusChain.Genus.image_disc_ball]
    intro h
    have h' : StandardSurface.TorusChain.Genus.distSqTo 1
      (Circle.exp (1 / 2), Circle.exp t) < 1 / 4 := h
    rw [StandardSurface.TorusChain.Genus.distSqTo_one] at h'
    change Complex.arg ((Circle.exp (1 / 2) : Circle) : ℂ) ^ 2 + Complex.arg _ ^ 2 < 1 / 4 at h'
    rw [Circle.arg_exp (by linarith [Real.pi_pos]) (by linarith [Real.pi_gt_three])] at h'
    nlinarith [sq_nonneg (Complex.arg ((Circle.exp t : Circle) : ℂ))]
  let γ : Path base base :=
    { toFun := fun t => ⟨(Circle.exp (1 / 2), Circle.loop 0 1 t), hy _⟩
      continuous_toFun :=
        (continuous_const.prodMk (Circle.loop 0 1).continuous).subtype_mk _
      source' := Subtype.ext (by simp [base_eq])
      target' := Subtype.ext (by simp [base_eq]) }
  let pr : C(↥holed, Circle) := ⟨fun p => (p : Circle × Circle).1, by fun_prop⟩
  have hb : Circle.exp (1 / 2) = pr base := by
    change _ = (base : Circle × Circle).1
    rw [base_eq]
  refine ⟨FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ),
    (Circle.fundamentalGroupEquiv (pr base)).toMonoidHom.comp
      (FundamentalGroup.map pr base), ?_⟩
  have key : ∀ (c : Circle) (hc : Circle.exp (1 / 2) = c) (k : ℤ) (p : Path c c),
      (p.cast hc hc).Homotopic (Circle.loop (1 / 2) k) →
      Circle.fundamentalGroupEquiv c (FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk p)) = Multiplicative.ofAdd k := by
    rintro c rfl k p hp
    rw [show Path.Homotopic.Quotient.mk p = Path.Homotopic.Quotient.mk (Circle.loop (1 / 2) k) from
      Quotient.sound hp]
    exact Circle.fundamentalGroupEquiv_loop (1 / 2) k
  -- the loop is sent to a point, and its image by the twist runs once round the circle
  let γ' : Path base base := (γ.map twist.continuous).cast twist_base.symm twist_base.symm
  have hφ : FundamentalGroup.mapOfEq (twist : C(↥holed, ↥holed)) twist_base
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ') :=
    FundamentalGroup.mapOfEq_apply _ _ _
  have h0 : ((γ.map pr.continuous).cast hb hb).Homotopic (Circle.loop (1 / 2) 0) := by
    rw [show (γ.map pr.continuous).cast hb hb = Circle.loop (1 / 2) 0 from
      Path.ext (funext fun t => by simp [γ, pr, Circle.loop])]
  have h1 : ((γ'.map pr.continuous).cast hb hb).Homotopic (Circle.loop (1 / 2) 1) := by
    refine ⟨{
      toFun := fun q => Circle.exp (1 / 2) * bandHomotopy (q.1, Circle.loop 0 1 q.2)
      continuous_toFun := by fun_prop
      map_zero_left := fun t => by
        simp only [γ', γ, pr]
        rfl
      map_one_left := fun t => ?_
      prop' := fun s t ht => ?_ }⟩
    · show _ * bandHomotopy (1, _) = Circle.loop (1 / 2) 1 t
      rw [bandHomotopy_one]
      simp [Circle.loop, Circle.exp_add]
    · show _ * bandHomotopy (s, _) = Circle.exp (1 / 2) * bandHomotopy (0, Circle.loop 0 1 t)
      rcases ht with rfl | rfl <;> simp [bandHomotopy_apply_one]
  rw [hφ]
  show Circle.fundamentalGroupEquiv (pr base) (FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk (γ'.map pr.continuous))) =
    Circle.fundamentalGroupEquiv (pr base) (FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk (γ.map pr.continuous))) * Multiplicative.ofAdd 1
  rw [key _ hb 1 _ h1, key _ hb 0 _ h0, ofAdd_zero, one_mul]

end HomologyCylinder.HoledTorus
