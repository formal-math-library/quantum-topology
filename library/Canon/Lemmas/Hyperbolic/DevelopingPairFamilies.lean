/-
Families of hyperbolic structures with developing pairs: post-composition with an isometry,
shears of a cusp, and a sequence of shears by bumps.
-/
import Canon.Hyperbolic.DevelopingPair
import Canon.Lemmas.Hyperbolic.CuspModel
import Canon.Lemmas.Hyperbolic.GlideReflection
import Canon.Lemmas.Hyperbolic.HalfSpaceTopology

/-!
# Families of developing pairs

* `Hyperbolic.DevelopingPair.postcomp P g`: the developing pair of the hyperbolic structure of
  `P` whose developing map is that of `P` followed by the isometry `g`; its holonomy is the
  conjugate by `g` of the holonomy of `P`.
* `Hyperbolic.DevelopingPair.shearPair hΓ a ha`: for a complete structure whose group consists
  of horizontal translations, the developing pair with the developing map
  `(z, t) ↦ (z + a t, t)` and the holonomy of the complete structure.
* `Hyperbolic.DevelopingPair.bumpPair hΓ n`: the sequence of shears by bumps of height `1` whose
  supports shrink to the height `1` and do not contain it: the developing maps are eventually the
  identity at each point (`eventually_bumpPair_dev_eq`), but each of them moves the point
  `(0, 1 + 1 / (n + 1))` to `(1, 1 + 1 / (n + 1))` (`bumpPair_dev_shearPeak_z`), at distance at least
  `log (3 / 2)` (`log_le_dist_bumpPair_dev_shearPeak`).
-/

open Topology Filter

noncomputable section

namespace Hyperbolic

namespace DevelopingPair

variable {X : Type*} [TopologicalSpace X]

section General

variable {E : Type*} [TopologicalSpace E] {Γ : Type*} [Group Γ] [MulAction Γ E]
  {e : X ≃ₜ MulAction.orbitRel.Quotient Γ E}

/-- Two developing pairs with the same charts, the same developing map and the same holonomy are
equal. -/
theorem eq_of_atlas_eq_of_dev_eq_of_hol_eq {P Q : DevelopingPair e} (h1 : P.atlas = Q.atlas)
    (h2 : P.dev = Q.dev) (h3 : P.hol = Q.hol) : P = Q := by
  obtain ⟨⟨_, _, a, _, _⟩, _, _, d, h, _, _⟩ := P
  obtain ⟨⟨_, _, a', _, _⟩, _, _, d', h', _, _⟩ := Q
  simp only at h1 h2 h3
  subst h1 h2 h3
  rfl

/-! ### Post-composition with an isometry -/

/-- The developing pair of the hyperbolic structure of `P` whose developing map is the
developing map of `P` followed by the isometry `g` of `H³`; its holonomy is `γ ↦ g * P.hol γ *
g⁻¹`. -/
def postcomp (P : DevelopingPair e) (g : UpperHalfSpace ≃ᵢ UpperHalfSpace) : DevelopingPair e where
  toHyperbolicStructure := P.toHyperbolicStructure
  isQuotientCoveringMap := P.isQuotientCoveringMap
  simplyConnectedSpace := P.simplyConnectedSpace
  dev := fun p => g (P.dev p)
  hol := (MulAut.conj g).toMonoidHom.comp P.hol
  dev_eventuallyEq := fun φ hφ p hp => by
    obtain ⟨k, hk⟩ := P.dev_eventuallyEq φ hφ p hp
    exact ⟨g * k, hk.mono fun q hq => congrArg g hq⟩
  dev_apply := fun γ p => by
    change g (P.dev (γ • p)) = (g * P.hol γ * g⁻¹) (g (P.dev p))
    rw [P.dev_apply, IsometryEquiv.mul_apply, IsometryEquiv.mul_apply,
      IsometryEquiv.inv_apply_self]

/-- The developing map of `P.postcomp g`. -/
theorem postcomp_dev (P : DevelopingPair e) (g : UpperHalfSpace ≃ᵢ UpperHalfSpace) (p : E) :
    (P.postcomp g).dev p = g (P.dev p) :=
  rfl

/-- The holonomy of `P.postcomp g`. -/
theorem postcomp_hol (P : DevelopingPair e) (g : UpperHalfSpace ≃ᵢ UpperHalfSpace) (γ : Γ) :
    (P.postcomp g).hol γ = g * P.hol γ * g⁻¹ :=
  rfl

/-- The charts of `P.postcomp g` are those of `P`. -/
theorem postcomp_atlas (P : DevelopingPair e) (g : UpperHalfSpace ≃ᵢ UpperHalfSpace) :
    (P.postcomp g).atlas = P.atlas :=
  rfl

/-- Post-composition with the identity changes nothing. -/
theorem postcomp_one (P : DevelopingPair e) : P.postcomp 1 = P :=
  eq_of_atlas_eq_of_dev_eq_of_hol_eq rfl rfl (MonoidHom.ext fun γ => by
    rw [postcomp_hol, one_mul, inv_one, mul_one])

/-- Post-composition with `g` and then with `h` is post-composition with `h * g`. -/
theorem postcomp_postcomp (P : DevelopingPair e) (g h : UpperHalfSpace ≃ᵢ UpperHalfSpace) :
    (P.postcomp g).postcomp h = P.postcomp (h * g) :=
  eq_of_atlas_eq_of_dev_eq_of_hol_eq rfl rfl (MonoidHom.ext fun γ => by
    rw [postcomp_hol, postcomp_hol, postcomp_hol, mul_inv_rev]
    simp only [mul_assoc])

end General

variable {S : CompleteStructure X}

/-! ### Shears -/

/-- The horizontal shear of `H³` by a function `a` of the height: `(z, t) ↦ (z + a t, t)`. -/
def shearDev (a : ℝ → ℂ) (p : UpperHalfSpace) : UpperHalfSpace :=
  UpperHalfSpace.mk (p.z + a p.t) p.t p.t_pos

/-- The complex coordinate of a sheared point. -/
theorem shearDev_z (a : ℝ → ℂ) (p : UpperHalfSpace) : (shearDev a p).z = p.z + a p.t :=
  rfl

/-- The height of a sheared point. -/
theorem shearDev_t (a : ℝ → ℂ) (p : UpperHalfSpace) : (shearDev a p).t = p.t :=
  rfl

/-- The shear by a continuous function is continuous. -/
theorem continuous_shearDev {a : ℝ → ℂ} (ha : Continuous a) : Continuous (shearDev a) := by
  rw [UpperHalfSpace.isOpenEmbedding_coords.isInducing.continuous_iff]
  have hz : Continuous fun p : UpperHalfSpace => p.z :=
    continuous_fst.comp UpperHalfSpace.continuous_coords
  have ht : Continuous fun p : UpperHalfSpace => p.t :=
    continuous_snd.comp UpperHalfSpace.continuous_coords
  exact (hz.add (ha.comp ht)).prodMk ht

/-- The shear by `-a` undoes the shear by `a`. -/
theorem shearDev_neg_shearDev (a : ℝ → ℂ) (p : UpperHalfSpace) :
    shearDev (fun t => -a t) (shearDev a p) = p :=
  UpperHalfSpace.ext (by simp [shearDev_z, shearDev_t]) rfl

/-- The shear by a continuous function as a homeomorphism of `H³`. -/
def shearHomeomorph (a : ℝ → ℂ) (ha : Continuous a) : UpperHalfSpace ≃ₜ UpperHalfSpace where
  toFun := shearDev a
  invFun := shearDev fun t => -a t
  left_inv := shearDev_neg_shearDev a
  right_inv p := by
    have h := shearDev_neg_shearDev (fun t => -a t) p
    simpa using h
  continuous_toFun := continuous_shearDev ha
  continuous_invFun := continuous_shearDev ha.neg

section Shear

variable (hΓ : ∀ γ ∈ S.Γ, ∃ c : ℂ, ∀ p : UpperHalfSpace,
  γ p = UpperHalfSpace.mk (p.z + c) p.t p.t_pos)

include hΓ in
/-- A shear commutes with the horizontal translations. -/
theorem shearDev_apply (a : ℝ → ℂ) (γ : S.Γ) (p : UpperHalfSpace) :
    shearDev a ((γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) p) =
      (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) (shearDev a p) := by
  obtain ⟨c, hc⟩ := hΓ γ γ.2
  rw [hc, hc]
  refine UpperHalfSpace.ext ?_ rfl
  change p.z + c + a p.t = p.z + a p.t + c
  ring

/-- The sheared structure: for a complete structure `S` whose group consists of horizontal
translations and a continuous function `a` of the height, the hyperbolic structure whose
developing map is the shear `(z, t) ↦ (z + a t, t)`, with the holonomy of the complete
structure. -/
def shearPair (a : ℝ → ℂ) (ha : Continuous a) : DevelopingPair S.homeomorph :=
  haveI := S.t2Space_and_secondCountableTopology.1
  haveI := S.t2Space_and_secondCountableTopology.2
  ofDev S.homeomorph S.isQuotientCoveringMap_quotientMk inferInstance (shearDev a) S.Γ.subtype
    (shearHomeomorph a ha).isLocalHomeomorph fun γ p => shearDev_apply hΓ a γ p

/-- The developing map of a sheared structure. -/
theorem shearPair_dev (a : ℝ → ℂ) (ha : Continuous a) :
    (shearPair hΓ a ha).dev = shearDev a :=
  rfl

/-- The holonomy of a sheared structure is that of the complete structure. -/
theorem shearPair_hol (a : ℝ → ℂ) (ha : Continuous a) (γ : S.Γ) :
    (shearPair hΓ a ha).hol γ = γ :=
  rfl

end Shear

/-! ### A sequence of bumps -/

/-- The bump of height `1` and width `2 / (n + 1) ^ 2` about `1 + 1 / (n + 1)`. -/
def shearBump (n : ℕ) (t : ℝ) : ℝ :=
  max 0 (1 - ((n : ℝ) + 1) ^ 2 * |t - 1 - 1 / ((n : ℝ) + 1)|)

/-- The bumps are continuous. -/
theorem continuous_shearBump (n : ℕ) : Continuous fun t : ℝ => ((shearBump n t : ℝ) : ℂ) := by
  unfold shearBump
  fun_prop

/-- The value of the `n`-th bump at its peak `1 + 1 / (n + 1)` is `1`. -/
theorem shearBump_peak (n : ℕ) : shearBump n (1 + 1 / ((n : ℝ) + 1)) = 1 := by
  simp [shearBump]

/-- At each height the bumps eventually vanish. -/
theorem eventually_shearBump_eq_zero (t : ℝ) : ∀ᶠ n : ℕ in atTop, shearBump n t = 0 := by
  rcases le_or_gt t 1 with ht | ht
  · refine Eventually.of_forall fun n => ?_
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have h1 : 1 / ((n : ℝ) + 1) ≤ |t - 1 - 1 / ((n : ℝ) + 1)| := by
      rw [abs_of_nonpos (by have := one_div_pos.2 hn; linarith)]
      linarith
    have h2 : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 2 * |t - 1 - 1 / ((n : ℝ) + 1)| := by
      calc (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
        _ = ((n : ℝ) + 1) ^ 2 * (1 / ((n : ℝ) + 1)) := by field_simp
        _ ≤ ((n : ℝ) + 1) ^ 2 * |t - 1 - 1 / ((n : ℝ) + 1)| :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
    exact max_eq_left (by linarith)
  · have hpos : 0 < t - 1 := by linarith
    obtain ⟨N, hN⟩ := exists_nat_gt (2 / (t - 1))
    filter_upwards [eventually_ge_atTop N] with n hn
    have hn' : 2 / (t - 1) < (n : ℝ) + 1 := by
      have : (N : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    have hn0 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have h3 : 1 / ((n : ℝ) + 1) < (t - 1) / 2 := by
      rw [div_lt_iff₀ hpos] at hn'
      rw [div_lt_div_iff₀ hn0 two_pos]
      linarith
    have h1 : (t - 1) / 2 ≤ |t - 1 - 1 / ((n : ℝ) + 1)| := by
      rw [abs_of_nonneg (by linarith)]
      linarith
    have h4 : (1 : ℝ) ≤ ((n : ℝ) + 1) * ((t - 1) / 2) := by
      rw [div_lt_iff₀ hpos] at hn'
      linarith
    have h2 : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 2 * |t - 1 - 1 / ((n : ℝ) + 1)| := by
      calc (1 : ℝ) ≤ ((n : ℝ) + 1) * ((t - 1) / 2) := h4
        _ ≤ ((n : ℝ) + 1) ^ 2 * ((t - 1) / 2) := by
          refine mul_le_mul_of_nonneg_right ?_ (by linarith)
          nlinarith [Nat.cast_nonneg (α := ℝ) n]
        _ ≤ ((n : ℝ) + 1) ^ 2 * |t - 1 - 1 / ((n : ℝ) + 1)| :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
    exact max_eq_left (by linarith)

/-- The point `(0, 1 + 1 / (n + 1))` over the peak of the `n`-th bump. -/
def shearPeak (n : ℕ) : UpperHalfSpace :=
  UpperHalfSpace.mk 0 (1 + 1 / ((n : ℝ) + 1)) (by positivity)

/-- The heights of the peaks lie between `1` and `2`. -/
theorem shearPeak_t_mem (n : ℕ) : (shearPeak n).t ∈ Set.Icc (1 : ℝ) 2 := by
  have hn0 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h1 : 1 / ((n : ℝ) + 1) ≤ 1 := by
    rw [div_le_one hn0]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have h2 := one_div_pos.2 hn0
  constructor
  · change (1 : ℝ) ≤ 1 + 1 / ((n : ℝ) + 1)
    linarith
  · change 1 + 1 / ((n : ℝ) + 1) ≤ (2 : ℝ)
    linarith

/-- The vertical segment of the points `(0, t)` with `1 ≤ t ≤ 2`, which contains the peaks. -/
def shearPeakSegment : Set UpperHalfSpace :=
  {p | p.z = 0 ∧ p.t ∈ Set.Icc (1 : ℝ) 2}

/-- The peaks lie on the segment. -/
theorem shearPeak_mem_shearPeakSegment (n : ℕ) : shearPeak n ∈ shearPeakSegment :=
  ⟨rfl, shearPeak_t_mem n⟩

/-- The segment is compact. -/
theorem isCompact_shearPeakSegment : IsCompact shearPeakSegment := by
  have hcont : Continuous fun t : Set.Icc (1 : ℝ) 2 =>
      UpperHalfSpace.mk 0 t (lt_of_lt_of_le one_pos t.2.1) := by
    rw [UpperHalfSpace.isOpenEmbedding_coords.isInducing.continuous_iff]
    exact continuous_const.prodMk continuous_subtype_val
  have h : shearPeakSegment = Set.range fun t : Set.Icc (1 : ℝ) 2 =>
      UpperHalfSpace.mk 0 t (lt_of_lt_of_le one_pos t.2.1) := by
    ext p
    constructor
    · rintro ⟨hz, ht⟩
      exact ⟨⟨p.t, ht⟩, UpperHalfSpace.ext hz.symm rfl⟩
    · rintro ⟨t, rfl⟩
      exact ⟨rfl, t.2⟩
  rw [h]
  exact isCompact_range hcont

section Bump

variable (hΓ : ∀ γ ∈ S.Γ, ∃ c : ℂ, ∀ p : UpperHalfSpace,
  γ p = UpperHalfSpace.mk (p.z + c) p.t p.t_pos)

/-- The sequence of sheared structures whose shears are bumps of height `1` with supports that
shrink to the height `1`. -/
def bumpPair (n : ℕ) : DevelopingPair S.homeomorph :=
  shearPair hΓ (fun t => ((shearBump n t : ℝ) : ℂ)) (continuous_shearBump n)

/-- The developing maps of the bump sequence are eventually the identity at each point. -/
theorem eventually_bumpPair_dev_eq (p : UpperHalfSpace) :
    ∀ᶠ n : ℕ in atTop, (bumpPair hΓ n).dev p = p := by
  filter_upwards [eventually_shearBump_eq_zero p.t] with n hn
  refine UpperHalfSpace.ext ?_ rfl
  change p.z + ((shearBump n p.t : ℝ) : ℂ) = p.z
  rw [hn]
  simp

/-- The `n`-th developing map of the bump sequence moves the `n`-th peak to the point with
complex coordinate `1` at the same height. -/
theorem bumpPair_dev_shearPeak_z (n : ℕ) : ((bumpPair hΓ n).dev (shearPeak n)).z = 1 := by
  change (shearPeak n).z + ((shearBump n (shearPeak n).t : ℝ) : ℂ) = 1
  have h1 : (shearPeak n).t = 1 + 1 / ((n : ℝ) + 1) := rfl
  have h2 : (shearPeak n).z = 0 := rfl
  rw [h1, h2, shearBump_peak]
  simp

/-- The `n`-th developing map of the bump sequence moves the `n`-th peak by at least
`log (3 / 2)`. -/
theorem log_le_dist_bumpPair_dev_shearPeak (n : ℕ) :
    Real.log (3 / 2) ≤ dist ((bumpPair hΓ n).dev (shearPeak n)) (shearPeak n) := by
  by_contra hlt
  rw [not_le] at hlt
  have h3 := Hyperbolic.dist_z_le ((bumpPair hΓ n).dev (shearPeak n)) (shearPeak n)
  have hqz : (shearPeak n).z = 0 := rfl
  rw [bumpPair_dev_shearPeak_z, hqz, dist_zero_right, norm_one] at h3
  have h4 : Real.exp (dist ((bumpPair hΓ n).dev (shearPeak n)) (shearPeak n)) < 3 / 2 := by
    calc Real.exp (dist ((bumpPair hΓ n).dev (shearPeak n)) (shearPeak n))
        < Real.exp (Real.log (3 / 2)) := Real.exp_lt_exp.2 hlt
      _ = 3 / 2 := Real.exp_log (by norm_num)
  have h5 := (shearPeak_t_mem n).2
  have h6 := (shearPeak_t_mem n).1
  nlinarith [Real.exp_pos (dist ((bumpPair hΓ n).dev (shearPeak n)) (shearPeak n))]

end Bump

end DevelopingPair

/-! ### The square cusp -/

/-- The complex numbers `1` and `i` are linearly independent over the reals. -/
theorem linearIndependent_real_one_I : LinearIndependent ℝ ![(1 : ℂ), Complex.I] := by
  rw [LinearIndependent.pair_iff]
  intro s t h
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  simp at h1 h2
  exact ⟨h1, h2⟩

/-- Every covering transformation of the model of a rank two cusp is a horizontal
translation. -/
theorem exists_forall_apply_eq_mk_add_of_mem_cuspModel (w₁ w₂ : ℂ)
    (h : LinearIndependent ℝ ![w₁, w₂]) :
    ∀ γ ∈ (cuspModel w₁ w₂ h).Γ, ∃ c : ℂ, ∀ p : UpperHalfSpace,
      γ p = UpperHalfSpace.mk (p.z + c) p.t p.t_pos := by
  intro γ hγ
  obtain ⟨m, n, rfl⟩ := mem_closure_pair_translation.1 hγ
  exact ⟨_, fun p => translation_apply _ p⟩

/-- In the model of a rank two cusp every horizontal translation commutes with the covering
transformations. -/
theorem translation_mul_comm_of_mem_cuspModel (w₁ w₂ : ℂ) (h : LinearIndependent ℝ ![w₁, w₂])
    (c : ℂ) {γ : UpperHalfSpace ≃ᵢ UpperHalfSpace} (hγ : γ ∈ (cuspModel w₁ w₂ h).Γ) :
    translation c * γ = γ * translation c := by
  obtain ⟨m, n, rfl⟩ := mem_closure_pair_translation.1 hγ
  rw [← translation_add, ← translation_add, add_comm]

end Hyperbolic
