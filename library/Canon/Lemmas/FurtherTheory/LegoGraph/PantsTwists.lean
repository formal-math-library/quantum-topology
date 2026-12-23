/-
Left-handed twists about the boundary circles of the standard pair of pants, and the square of its
half twist.
-/
import Canon.Lemmas.Manifold.CollaredDomain
import Canon.Lemmas.Manifold.Orientation.CollarTwist
import Canon.Lemmas.Manifold.Orientation.Pullback
import Canon.Lemmas.Surface.AnnulusExtension
import Canon.Lemmas.Surface.HalfTwistModel
import Canon.Lemmas.Surface.MappingClassExamples
import Canon.Lemmas.Surface.PointPush.IsotopyOrientation
import Canon.Lemmas.Surface.Primitive
import Canon.Surface.HomeoDehnTwist
import Canon.Surface.Primitive
import Mathlib.Geometry.Manifold.Instances.Icc

/-!
# Turns of collars of the pair of pants

Turning the inside of a round annulus of the standard pair of pants by `-2π` against its outside is
a left-handed Dehn twist about the circle in its middle, also when the annulus touches the boundary.
The square of the half twist is a product of such turns in the collars of the boundary circles.

## Main results

* `FurtherTheory.PantsTwists.exists_leftTwist`: the turn of an annulus is a twist.
* `FurtherTheory.PantsTwists.halfTwist_halfTwist`: the square of the half twist.
* `FurtherTheory.PantsTwists.exists_twists`: it is a product of twists about the boundary circles.
-/

open scoped Manifold ContDiff
open Metric Set Function Surface Surface.Planar Surface.PantsModel

noncomputable section

namespace FurtherTheory.PantsTwists

/-- The rotation about `a` by an angle which depends on the distance to `a`. -/
def spin (a : ℂ) (f : ℝ → ℝ) (z : ℂ) : ℂ :=
  a + Circle.exp (f ‖z - a‖) * (z - a)

theorem norm_spin_sub (a : ℂ) (f : ℝ → ℝ) (z : ℂ) : ‖spin a f z - a‖ = ‖z - a‖ := by
  rw [spin, add_sub_cancel_left, norm_mul, Circle.norm_coe, one_mul]

theorem spin_spin (a : ℂ) (f g : ℝ → ℝ) (z : ℂ) : spin a f (spin a g z) = spin a (f + g) z := by
  rw [spin, norm_spin_sub, spin, add_sub_cancel_left, ← mul_assoc, ← Circle.coe_mul,
    ← Circle.exp_add]
  rfl

theorem spin_of_eq_zero {a : ℂ} {f : ℝ → ℝ} {z : ℂ} (h : f ‖z - a‖ = 0) : spin a f z = z := by
  rw [spin, h, Circle.exp_zero, Circle.coe_one, one_mul, add_sub_cancel]

theorem spin_zero (a z : ℂ) : spin a 0 z = z := spin_of_eq_zero (Pi.zero_apply _)

theorem turn_eq_spin (a : ℂ) (θ r s : ℝ) : turn a θ r s = spin a fun ρ => θ * profile r s ρ :=
  funext fun z => by rw [turn, spin, Circle.coe_exp, mul_comm (z - a)]

/-- The angle vanishes on every circle about `a` which is not inside the pair of pants. -/
def Supported (a : ℂ) (f : ℝ → ℝ) : Prop := ∀ z : ℂ, f ‖z - a‖ ≠ 0 → z ∈ pants.inner

theorem Supported.mem {a : ℂ} {f : ℝ → ℝ} (h : Supported a f) {z : ℂ} (hz : z ∈ pants.carrier) :
    spin a f z ∈ pants.carrier := by
  by_cases h0 : f ‖z - a‖ = 0
  · rwa [spin_of_eq_zero h0]
  · exact pants.inner_subset_carrier (h _ (by rwa [norm_spin_sub]))

theorem Supported.neg {a : ℂ} {f : ℝ → ℝ} (h : Supported a f) : Supported a (-f) := fun z hz =>
  h z fun h0 => hz (by rw [Pi.neg_apply, h0, neg_zero])

theorem continuous_spin (a : ℂ) {f : ℝ → ℝ} (hf : Continuous f) : Continuous (spin a f) := by
  unfold spin
  fun_prop

/-- The rotation as a map of the pair of pants. -/
def spinMap {a : ℂ} {f : ℝ → ℝ} (h : Supported a f) (x : Pants) : Pants := ⟨spin a f x, h.mem x.2⟩

theorem continuous_spinMap {a : ℂ} {f : ℝ → ℝ} (hf : Continuous f) (h : Supported a f) :
    Continuous (spinMap h) :=
  ((continuous_spin a hf).comp continuous_subtype_val).subtype_mk _

theorem coe_spinMap {a : ℂ} {f : ℝ → ℝ} (h : Supported a f) (x : Pants) :
    (spinMap h x : ℂ) = spin a f x := rfl

theorem spinMap_spinMap {a : ℂ} {f g : ℝ → ℝ} (hf : Supported a f) (hg : Supported a g)
    (hfg : f + g = 0) (x : Pants) : spinMap hf (spinMap hg x) = x :=
  Subtype.ext (by rw [coe_spinMap, coe_spinMap, spin_spin, hfg, spin_zero])

/-- The rotation of the pair of pants. -/
def spinHomeo {a : ℂ} {f : ℝ → ℝ} (hf : Continuous f) (h : Supported a f) : Pants ≃ₜ Pants where
  toFun := spinMap h
  invFun := spinMap h.neg
  left_inv := spinMap_spinMap h.neg h (neg_add_cancel f)
  right_inv := spinMap_spinMap h h.neg (add_neg_cancel f)
  continuous_toFun := continuous_spinMap hf h
  continuous_invFun := continuous_spinMap hf.neg h.neg

theorem coe_spinHomeo {a : ℂ} {f : ℝ → ℝ} (hf : Continuous f) (h : Supported a f) (x : Pants) :
    (spinHomeo hf h x : ℂ) = spin a f x := rfl

theorem spinHomeo_eq_self {a : ℂ} {f : ℝ → ℝ} (hf : Continuous f) (h : Supported a f) {x : Pants}
    (hx : f ‖(x : ℂ) - a‖ = 0) : spinHomeo hf h x = x :=
  Subtype.ext ((coe_spinHomeo hf h x).trans (spin_of_eq_zero hx))

/-- A rotation which vanishes near the boundary is isotopic to the identity. -/
theorem exists_spin {a : ℂ} {f : ℝ → ℝ} (hf : Continuous f) (h : Supported a f) :
    ∃ g : homeoGroup eSurface.orientation (∅ : Set Pants),
      (HomeoMod.mk g : HomeoMod eSurface.orientation (∅ : Set Pants)) = 1 ∧
        ∀ x : Pants, ((g : Pants ≃ₜ Pants) x : ℂ) = spin a f x := by
  have hs : ∀ u : unitInterval, Supported a fun ρ => (u : ℝ) * f ρ := fun u z hz =>
    h z (right_ne_zero_of_mul hz)
  let D : unitInterval → Pants ≃ₜ Pants := fun u => spinHomeo (hf.const_mul (u : ℝ)) (hs u)
  have hD : Continuous fun p : unitInterval × Pants => D p.1 p.2 := by
    have : Continuous fun p : unitInterval × Pants =>
        spin a (fun ρ => (p.1 : ℝ) * f ρ) p.2 := by
      unfold spin
      fun_prop
    exact this.subtype_mk _
  have hD0 : D 0 = 1 := Homeomorph.ext fun x => spinHomeo_eq_self _ _ (by simp)
  have hfix : ∀ u, D u ∈ Homeomorph.fixing ((𝓡∂ 2).boundary Pants) := fun u x hx =>
    spinHomeo_eq_self _ (hs u) (by_contra fun h0 => by
      rw [boundary_eq] at hx
      exact hx.2 (hs u _ h0))
  have hm := mem_homeoGroup_of_isotopy (o := eSurface.orientation) hD hD0 hfix
  refine ⟨⟨D 1, hm 1⟩, ?_, fun x => ?_⟩
  · refine (HomeoMod.mk_eq_mk_iff (f := 1).2 ?_).symm.trans (QuotientGroup.mk_one _)
    exact Homeomorph.isotopicThrough_iff.2 ⟨⟨fun p => D p.1 p.2, hD⟩,
      fun x => DFunLike.congr_fun hD0 x, fun x => rfl, fun u => ⟨D u, hm u, fun x => rfl⟩⟩
  · change (spinHomeo (hf.const_mul ((1 : unitInterval) : ℝ)) (hs 1) x : ℂ) = _
    rw [coe_spinHomeo]
    simp

/-- The closed annulus about `a` with the radii `r` and `s`, parametrised from the outside in. -/
private def band (a : ℂ) (r s : ℝ) (p : Circle × Icc (0 : ℝ) 1) : ℂ :=
  a + (s - (s - r) * (p.2 : ℝ)) • (p.1 : ℂ)

private theorem contMDiff_band (a : ℂ) (r s : ℝ) :
    ContMDiff ((𝓡 1).prod (𝓡∂ 1)) 𝓘(ℝ, ℂ) ∞ (band a r s) := by
  haveI : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨Complex.finrank_real_complex⟩
  have h1 : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (fun z : Circle => (z : ℂ)) := contMDiff_coe_sphere
  have h2 : ContMDiff (𝓡∂ 1) 𝓘(ℝ, ℝ) ∞ (fun t : Icc (0 : ℝ) 1 => (t : ℝ)) :=
    contMDiff_subtype_coe_Icc
  have hF : ContDiff ℝ ∞ fun q : ℝ × ℂ => a + (s - (s - r) * q.1) • q.2 := by fun_prop
  exact hF.comp_contMDiff ((h2.comp contMDiff_snd).prodMk_space (h1.comp contMDiff_fst))

local notation "𝕍" => EuclideanSpace ℝ (Fin 1)

/-- Two bases of a line have the same orientation if their vectors are positive multiples. -/
private theorem orientation_eq_iff {k : ℕ} (hk : k = 1) {c b : Module.Basis (Fin k) ℝ 𝕍}
    {i : Fin k} {u : 𝕍} {x : ℝ} (hc : c i = u) (hb : b i = x • u) :
    c.orientation = b.orientation ↔ 0 < x := by
  subst hk
  obtain rfl : i = 0 := Subsingleton.elim _ _
  rw [c.orientation_eq_iff_det_pos, Module.Basis.det_apply, Matrix.det_fin_one,
    Module.Basis.toMatrix_apply, hb, ← hc]
  simp

private theorem orientation_ite_iff {k : ℕ} (hk : k = 1) {c b : Module.Basis (Fin k) ℝ 𝕍}
    {i : Fin k} {v₀ v : 𝕍} {x : ℝ} {Q : Prop} {_ : Decidable Q} (hc : c i = v₀)
    (hv : Q ∧ v = v₀ ∨ ¬Q ∧ v = -v₀) (hb : b i = x • v) :
    (if Q then c.orientation else -c.orientation) = b.orientation ↔ 0 < x := by
  obtain ⟨hQ, rfl⟩ | ⟨hQ, rfl⟩ := hv
  · rw [if_pos hQ]
    exact orientation_eq_iff hk hc hb
  · rw [if_neg hQ]
    have h := orientation_eq_iff hk (x := -x) hc (hb.trans (by rw [smul_neg, neg_smul]))
    have hx : x ≠ 0 := by
      rintro rfl
      exact b.ne_zero i (hb.trans (zero_smul ℝ _))
    obtain e | e := c.orientation_eq_or_eq_neg b.orientation
    · refine iff_of_false (fun e' => Module.Ray.ne_neg_self _ (e'.trans e).symm) (fun h' => ?_)
      have := h.1 e.symm
      linarith
    · refine iff_of_true e.symm ?_
      refine lt_of_le_of_ne (not_lt.1 fun h' => ?_) hx.symm
      exact Module.Ray.ne_neg_self _ ((h.2 (neg_pos.2 h')).trans e)

private theorem map_orientation_eq {E : Type*} [AddCommGroup E] [Module ℝ E] {n m : ℕ}
    (h : n = m) (h' : 2 = m) (B : Module.Basis (Fin n) ℝ E) (A : E ≃ₗ[ℝ] ℂ) {i j : Fin n}
    (hi : (i : ℕ) = 0) (hj : (j : ℕ) = 1) {P : Prop} {_ : Decidable P}
    (hP : P ↔ 0 < (A (B i)).re * (A (B j)).im - (A (B j)).re * (A (B i)).im) :
    Orientation.reindex ℝ ℂ (finCongr h)
      (Orientation.map (Fin n) A (if P then B.orientation else -B.orientation)) =
        Orientation.reindex ℝ ℂ (finCongr h') Complex.orientation := by
  subst h'
  subst h
  obtain rfl : i = 0 := Fin.ext hi
  obtain rfl : j = 1 := Fin.ext hj
  refine congrArg (Orientation.reindex ℝ ℂ (finCongr rfl)) ?_
  have hm : Orientation.map (Fin 2) A B.orientation = (B.map A).orientation :=
    (B.orientation_map A).symm
  have hd : Complex.basisOneI.det (B.map A) =
      (A (B 0)).re * (A (B 1)).im - (A (B 1)).re * (A (B 0)).im := by
    rw [Module.Basis.det_apply, Matrix.det_fin_two]
    simp [Module.Basis.toMatrix_apply]
  have hiff : Complex.orientation = (B.map A).orientation ↔ P :=
    (Complex.basisOneI.orientation_eq_iff_det_pos (B.map A)).trans (by rw [hd]; exact hP.symm)
  split_ifs with hp
  · rw [hm]
    exact (hiff.2 hp).symm
  · rw [Orientation.map_neg, hm]
    obtain e | e := (B.map A).orientation_eq_or_eq_neg Complex.orientation
    · exact absurd (hiff.1 e) hp
    · exact e.symm

private theorem exists_smul {u : 𝕍} (hu : u ≠ 0) (w : 𝕍) : ∃ x : ℝ, x • u = w :=
  (finrank_eq_one_iff_of_nonzero' u hu).1 finrank_euclideanSpace_fin w

private theorem map_prod_orientation {k n m : ℕ} (hk : k = 1) (h : n = m) (h' : 2 = m)
    (b : Module.Basis (Fin k) ℝ 𝕍) (σ : Fin k ⊕ Fin k ≃ Fin n) (A : (𝕍 × 𝕍) ≃ₗ[ℝ] ℂ)
    {o₁ o₂ : _root_.Orientation ℝ 𝕍 (Fin k)} {u v : 𝕍} {ρ d : ℝ} {z : ℂ} (hu0 : u ≠ 0)
    (hv0 : v ≠ 0) (hρ : 0 < ρ) (hd : 0 < d) (hz : z.re * z.re + z.im * z.im = 1)
    (hu : A (u, 0) = ρ • (Complex.I * z)) (hv : A (0, v) = -(d • z))
    {P : Prop} {_ : Decidable P} (hP : P ↔ (o₁ = b.orientation ↔ o₂ = b.orientation))
    (hσ : ∀ i : Fin k, (σ (Sum.inl i) : ℕ) = i)
    (h₁ : ∀ (i : Fin k) (x : ℝ), b i = x • u → (o₁ = b.orientation ↔ 0 < x))
    (h₂ : ∀ (i : Fin k) (x : ℝ), b i = x • v → (o₂ = b.orientation ↔ 0 < x)) :
    Orientation.reindex ℝ ℂ (finCongr h)
      (Orientation.map (Fin n) A (if P then ((b.prod b).reindex σ).orientation
        else -((b.prod b).reindex σ).orientation)) =
        Orientation.reindex ℝ ℂ (finCongr h') Complex.orientation := by
  subst hk
  obtain ⟨x, hx⟩ := exists_smul hu0 (b 0)
  obtain ⟨y, hy⟩ := exists_smul hv0 (b 0)
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact b.ne_zero 0 (hx.symm.trans (zero_smul ℝ _))
  have hy0 : y ≠ 0 := by
    rintro rfl
    exact b.ne_zero 0 (hy.symm.trans (zero_smul ℝ _))
  have hi : (σ (Sum.inl 0) : ℕ) = 0 := hσ 0
  have hj : (σ (Sum.inr 0) : ℕ) = 1 := by
    have h3 := (σ (Sum.inr 0)).isLt
    have h4 : (σ (Sum.inr 0) : ℕ) ≠ (σ (Sum.inl 0) : ℕ) := fun e =>
      Sum.inr_ne_inl (σ.injective (Fin.ext e))
    omega
  refine map_orientation_eq h h' _ A hi hj ?_
  have hB0 : ((b.prod b).reindex σ) (σ (Sum.inl 0)) = (b 0, 0) :=
    Prod.ext (by simp) (by simp)
  have hB1 : ((b.prod b).reindex σ) (σ (Sum.inr 0)) = (0, b 0) :=
    Prod.ext (by simp) (by simp)
  have hA0 : A (b 0, 0) = x • ρ • (Complex.I * z) := by
    have e : (b 0, (0 : 𝕍)) = x • (u, (0 : 𝕍)) := by simp [hx]
    rw [e, map_smul, hu]
  have hA1 : A (0, b 0) = y • -(d • z) := by
    have e : ((0 : 𝕍), b 0) = y • ((0 : 𝕍), v) := by simp [hy]
    rw [e, map_smul, hv]
  have hq : (x • ρ • (Complex.I * z)).re * (y • -(d • z)).im -
      (y • -(d • z)).re * (x • ρ • (Complex.I * z)).im =
        x * y * (ρ * d * (z.re * z.re + z.im * z.im)) := by
    simp only [Complex.smul_re, Complex.smul_im, Complex.mul_re, Complex.mul_im, Complex.I_re,
      Complex.I_im, Complex.neg_re, Complex.neg_im, smul_eq_mul]
    ring
  have hpos : 0 < ρ * d * (z.re * z.re + z.im * z.im) := by
    rw [hz, mul_one]
    exact mul_pos hρ hd
  rw [hB0, hB1, hA0, hA1, hq, mul_pos_iff_of_pos_right hpos, hP, h₁ 0 x hx.symm, h₂ 0 y hy.symm]
  rcases lt_or_gt_of_ne hx0 with h3 | h3 <;> rcases lt_or_gt_of_ne hy0 with h4 | h4
  · exact iff_of_true (iff_of_false (lt_asymm h3) (lt_asymm h4)) (mul_pos_of_neg_of_neg h3 h4)
  · exact iff_of_false (fun e => lt_asymm h3 (e.2 h4)) (lt_asymm (mul_neg_of_neg_of_pos h3 h4))
  · exact iff_of_false (fun e => lt_asymm h4 (e.1 h3)) (lt_asymm (mul_neg_of_pos_of_neg h3 h4))
  · exact iff_of_true (iff_of_true h3 h4) (mul_pos h3 h4)

private theorem exists_equiv (D : 𝕍 × 𝕍 →L[ℝ] ℂ) {u v : 𝕍} {ρ d : ℝ} {z : ℂ} (hu0 : u ≠ 0)
    (hv0 : v ≠ 0) (hρ : 0 < ρ) (hd : 0 < d) (hz : z.re * z.re + z.im * z.im = 1)
    (hu : D (u, 0) = ρ • (Complex.I * z)) (hv : D (0, v) = -(d • z)) :
    ∃ A : (𝕍 × 𝕍) ≃ₗ[ℝ] ℂ, ∀ w, A w = D w := by
  have hinj : Injective (D : 𝕍 × 𝕍 →ₗ[ℝ] ℂ) := by
    refine (injective_iff_map_eq_zero _).2 ?_
    rintro ⟨x, y⟩ h
    change D (x, y) = 0 at h
    obtain ⟨α, rfl⟩ := exists_smul hu0 x
    obtain ⟨β, rfl⟩ := exists_smul hv0 y
    have e : (α • u, β • v) = α • (u, (0 : 𝕍)) + β • ((0 : 𝕍), v) := by simp
    rw [e, map_add, map_smul, map_smul, hu, hv] at h
    have hre := congrArg Complex.re h
    have him := congrArg Complex.im h
    simp only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, Complex.mul_re,
      Complex.mul_im, Complex.I_re, Complex.I_im, Complex.neg_re, Complex.neg_im, smul_eq_mul,
      Complex.zero_re, Complex.zero_im] at hre him
    have h1 : α * ρ = 0 := by linear_combination z.re * him - z.im * hre - α * ρ * hz
    have h2 : β * d = 0 := by linear_combination -z.re * hre - z.im * him - β * d * hz
    rw [(mul_eq_zero.1 h1).resolve_right hρ.ne', (mul_eq_zero.1 h2).resolve_right hd.ne',
      zero_smul, zero_smul]
    rfl
  have hfin : Module.finrank ℝ (𝕍 × 𝕍) = Module.finrank ℝ ℂ := by
    norm_num [Module.finrank_prod, Complex.finrank_real_complex, finrank_euclideanSpace_fin]
  exact ⟨LinearEquiv.ofBijective _ ⟨hinj,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).1 hinj⟩, fun _ => rfl⟩

private theorem ne_zero_of_map {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {L : 𝕍 →L[ℝ] F} {u : 𝕍} {w : F} (h : L u = w) (hw : w ≠ 0) : u ≠ 0 := by
  rintro rfl
  exact hw (h.symm.trans (map_zero L))

/-- The velocity of a rotation of the circle, seen in the plane. -/
private theorem coe_velocity {f : ℝ → Circle} {t : ℝ} {z : Circle} {L : 𝕍 →L[ℝ] ℂ}
    (hL : HasMFDerivAt (𝓡 1) 𝓘(ℝ, ℂ) (fun q : Circle => (q : ℂ)) z L)
    (h : ∀ u : ℝ, (f u : ℂ) = Complex.exp (((u : ℂ) - (t : ℂ)) * Complex.I) * (z : ℂ)) :
    L (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) f t (1 : ℝ)) = Complex.I * (z : ℂ) := by
  haveI : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨Complex.finrank_real_complex⟩
  have ht : f t = z := Subtype.ext ((h t).trans (by simp))
  have hfun : (fun u : ℝ => (f u : ℂ)) =
      fun u : ℝ => Complex.exp (((u : ℂ) - (t : ℂ)) * Complex.I) * (z : ℂ) := funext h
  have hs : ContDiff ℝ ∞ (fun u : ℝ => (f u : ℂ)) := by
    rw [hfun]
    have h0 : ContDiff ℝ ∞ (fun u : ℝ => (u : ℂ)) := Complex.ofRealCLM.contDiff
    exact (((h0.sub contDiff_const).mul contDiff_const).cexp).mul contDiff_const
  have hfs : ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) ∞ f :=
    ContMDiff.codRestrict_sphere hs.contMDiff
      fun u => mem_sphere_zero_iff_norm.2 (Circle.norm_coe (f u))
  have hfm : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 1) f t := hfs.mdifferentiableAt (by simp)
  have hd : HasDerivAt (fun u : ℝ => (f u : ℂ)) (Complex.I * (z : ℂ)) t := by
    rw [hfun]
    have h1 : HasDerivAt
        (fun u : ℝ => Complex.exp (((u : ℂ) - (t : ℂ)) * Complex.I) * (z : ℂ))
        (Complex.exp (((t : ℂ) - (t : ℂ)) * Complex.I) * (((1 : ℝ) : ℂ) * Complex.I) * (z : ℂ))
        t :=
      ((((hasDerivAt_id t).ofReal_comp.sub_const (t : ℂ)).mul_const Complex.I).cexp).mul_const
        (z : ℂ)
    have e : Complex.exp (((t : ℂ) - (t : ℂ)) * Complex.I) * (((1 : ℝ) : ℂ) * Complex.I) *
        (z : ℂ) = Complex.I * (z : ℂ) := by simp
    rw [e] at h1
    exact h1
  subst ht
  have h1 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ((fun q : Circle => (q : ℂ)) ∘ f) t _ :=
    hL.comp t hfm.hasMFDerivAt
  have h2 := DFunLike.congr_fun (hasMFDerivAt_unique h1 hd.hasFDerivAt.hasMFDerivAt) (1 : ℝ)
  exact h2.trans (one_smul ℝ (Complex.I * (f t : ℂ)))

private theorem exists_deriv_circle (z : Circle) : ∃ L : 𝕍 →L[ℝ] ℂ,
    HasMFDerivAt (𝓡 1) 𝓘(ℝ, ℂ) (fun q : Circle => (q : ℂ)) z L ∧
      L (circleTangent z) = Complex.I * (z : ℂ) := by
  haveI : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨Complex.finrank_real_complex⟩
  have h : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (fun q : Circle => (q : ℂ)) := contMDiff_coe_sphere
  obtain ⟨L, hL⟩ : ∃ L : 𝕍 →L[ℝ] ℂ,
      HasMFDerivAt (𝓡 1) 𝓘(ℝ, ℂ) (fun q : Circle => (q : ℂ)) z L :=
    ⟨_, (h.mdifferentiableAt (x := z) (by simp)).hasMFDerivAt⟩
  refine ⟨L, hL, ?_⟩
  have hz : Complex.exp ((Complex.arg (z : ℂ) : ℂ) * Complex.I) = (z : ℂ) := by
    have := Complex.norm_mul_exp_arg_mul_I (z : ℂ)
    rwa [Circle.norm_coe, Complex.ofReal_one, one_mul] at this
  first
    | (unfold circleTangent
       refine coe_velocity hL fun u => ?_
       simp [Circle.coe_exp, mul_comm]
       done)
    | (unfold circleTangent
       refine coe_velocity hL fun u => ?_
       refine Eq.trans ?_ (congrArg (Complex.exp (((u : ℂ) - (Complex.arg (z : ℂ) : ℂ)) *
         Complex.I) * ·) hz)
       simp only [Circle.coe_exp]
       rw [← Complex.exp_add]
       congr 1
       ring)
    | (unfold circleTangent
       rw [← hL.mfderiv]
       exact Classical.choose_spec _)
    | (unfold circleTangent
       rw [← hL.mfderiv]
       exact LinearEquiv.apply_symm_apply _ _)
    | (unfold circleTangent
       done)

private theorem hasMFDerivAt_icc {c κ : ℝ} {t : Icc (0 : ℝ) 1}
    (h : ∀ t' : Icc (0 : ℝ) 1, (t' : ℝ) = c + κ * (extChartAt (𝓡∂ 1) t t') 0) :
    HasMFDerivAt (𝓡∂ 1) 𝓘(ℝ, ℝ) (fun t : Icc (0 : ℝ) 1 => (t : ℝ)) t
      (κ • (EuclideanSpace.proj 0 : 𝕍 →L[ℝ] ℝ) : 𝕍 →L[ℝ] ℝ) := by
  have hw : HasFDerivAt (fun w : 𝕍 => c + κ * w 0)
      (κ • (EuclideanSpace.proj 0 : 𝕍 →L[ℝ] ℝ)) (extChartAt (𝓡∂ 1) t t) :=
    ((EuclideanSpace.proj 0 : 𝕍 →L[ℝ] ℝ).hasFDerivAt.const_mul κ).const_add c
  have hE : ∀ w ∈ (extChartAt (𝓡∂ 1) t).target,
      writtenInExtChartAt (𝓡∂ 1) 𝓘(ℝ, ℝ) t (fun t : Icc (0 : ℝ) 1 => (t : ℝ)) w =
        c + κ * w 0 := fun w hw => by
    have h' := h ((extChartAt (𝓡∂ 1) t).symm w)
    rw [(extChartAt (𝓡∂ 1) t).right_inv hw] at h'
    exact h'
  exact ⟨continuous_subtype_val.continuousAt, hw.hasFDerivWithinAt.congr_of_eventuallyEq
    (Filter.eventually_of_mem (extChartAt_target_mem_nhdsWithin t) hE)
    (hE _ (mem_extChartAt_target t))⟩

private theorem exists_deriv_icc (t : Icc (0 : ℝ) 1) : ∃ (L : 𝕍 →L[ℝ] ℝ) (v : 𝕍),
    HasMFDerivAt (𝓡∂ 1) 𝓘(ℝ, ℝ) (fun t : Icc (0 : ℝ) 1 => (t : ℝ)) t L ∧ L v = 1 ∧
      ((t : ℝ) < 1 ∧ v = EuclideanSpace.basisFun (Fin 1) ℝ 0 ∨
        ¬(t : ℝ) < 1 ∧ v = -EuclideanSpace.basisFun (Fin 1) ℝ 0) := by
  by_cases ht : (t : ℝ) < 1
  · refine ⟨_, _, hasMFDerivAt_icc (c := 0) (κ := 1) fun t' => ?_, ?_, Or.inl ⟨ht, rfl⟩⟩
    · have hc : chartAt (EuclideanHalfSpace 1) t = IccLeftChart (0 : ℝ) 1 := if_pos ht
      have e : (extChartAt (𝓡∂ 1) t t') 0 = (t' : ℝ) - 0 := by
        change ((chartAt (EuclideanHalfSpace 1) t) t').val 0 = _
        rw [hc]
        rfl
      rw [e]
      ring
    · simp
  · refine ⟨_, _, hasMFDerivAt_icc (c := 1) (κ := -1) fun t' => ?_, ?_, Or.inr ⟨ht, rfl⟩⟩
    · have hc : chartAt (EuclideanHalfSpace 1) t = IccRightChart (0 : ℝ) 1 := if_neg ht
      have e : (extChartAt (𝓡∂ 1) t t') 0 = 1 - (t' : ℝ) := by
        change ((chartAt (EuclideanHalfSpace 1) t) t').val 0 = _
        rw [hc]
        rfl
      rw [e]
      ring
    · simp

private theorem exists_deriv_band (a : ℂ) (r s : ℝ) (p : Circle × Icc (0 : ℝ) 1)
    {L₁ : 𝕍 →L[ℝ] ℂ} {L₂ : 𝕍 →L[ℝ] ℝ}
    (h₁ : HasMFDerivAt (𝓡 1) 𝓘(ℝ, ℂ) (fun q : Circle => (q : ℂ)) p.1 L₁)
    (h₂ : HasMFDerivAt (𝓡∂ 1) 𝓘(ℝ, ℝ) (fun t : Icc (0 : ℝ) 1 => (t : ℝ)) p.2 L₂) :
    ∃ D : 𝕍 × 𝕍 →L[ℝ] ℂ,
      HasMFDerivAt ((𝓡 1).prod (𝓡∂ 1)) 𝓘(ℝ, ℂ) (band a r s) p D ∧
        (∀ x : 𝕍, D (x, 0) = (s - (s - r) * (p.2 : ℝ)) • L₁ x) ∧
          ∀ y : 𝕍, D (0, y) = L₂ y • ((-((s - r) * 1)) • (p.1 : ℂ)) := by
  obtain ⟨D, hD⟩ : ∃ D : 𝕍 × 𝕍 →L[ℝ] ℂ,
      HasMFDerivAt ((𝓡 1).prod (𝓡∂ 1)) 𝓘(ℝ, ℂ) (band a r s) p D :=
    ⟨_, ((contMDiff_band a r s).mdifferentiableAt (x := p) (by simp)).hasMFDerivAt⟩
  refine ⟨D, hD, fun x => ?_, fun y => ?_⟩
  · have hs : HasMFDerivAt (𝓡 1) ((𝓡 1).prod (𝓡∂ 1)) (fun q : Circle => (q, p.2)) p.1
        (ContinuousLinearMap.inl ℝ 𝕍 𝕍) := by
      have hc : ContMDiff (𝓡 1) ((𝓡 1).prod (𝓡∂ 1)) ∞ (fun q : Circle => (q, p.2)) :=
        contMDiff_id.prodMk contMDiff_const
      have h := (hc.mdifferentiableAt (x := p.1) (by simp)).hasMFDerivAt
      rw [mfderiv_prod_left] at h
      exact h
    have hG : HasFDerivAt (fun w : ℂ => a + (s - (s - r) * (p.2 : ℝ)) • w)
        ((s - (s - r) * (p.2 : ℝ)) • ContinuousLinearMap.id ℝ ℂ) (p.1 : ℂ) :=
      ((hasFDerivAt_id (𝕜 := ℝ) (p.1 : ℂ)).const_smul (s - (s - r) * (p.2 : ℝ))).const_add a
    have e₁ : HasMFDerivAt (𝓡 1) 𝓘(ℝ, ℂ) (band a r s ∘ fun q : Circle => (q, p.2)) p.1 _ :=
      hD.comp p.1 hs
    have e₂ : HasMFDerivAt (𝓡 1) 𝓘(ℝ, ℂ) ((fun w : ℂ => a + (s - (s - r) * (p.2 : ℝ)) • w) ∘
        fun q : Circle => (q : ℂ)) p.1 _ := hG.hasMFDerivAt.comp p.1 h₁
    have e := DFunLike.congr_fun (hasMFDerivAt_unique e₁ e₂) x
    exact e
  · have hs : HasMFDerivAt (𝓡∂ 1) ((𝓡 1).prod (𝓡∂ 1)) (fun t : Icc (0 : ℝ) 1 => (p.1, t)) p.2
        (ContinuousLinearMap.inr ℝ 𝕍 𝕍) := by
      have hc : ContMDiff (𝓡∂ 1) ((𝓡 1).prod (𝓡∂ 1)) ∞ (fun t : Icc (0 : ℝ) 1 => (p.1, t)) :=
        contMDiff_const.prodMk contMDiff_id
      have h := (hc.mdifferentiableAt (x := p.2) (by simp)).hasMFDerivAt
      rw [mfderiv_prod_right] at h
      exact h
    have hG : HasDerivAt (fun t : ℝ => a + (s - (s - r) * t) • (p.1 : ℂ))
        ((-((s - r) * 1)) • (p.1 : ℂ)) (p.2 : ℝ) :=
      ((((hasDerivAt_id (p.2 : ℝ)).const_mul (s - r)).const_sub s).smul_const
        (p.1 : ℂ)).const_add a
    have e₁ : HasMFDerivAt (𝓡∂ 1) 𝓘(ℝ, ℂ)
        (band a r s ∘ fun t : Icc (0 : ℝ) 1 => (p.1, t)) p.2 _ := hD.comp p.2 hs
    have e₂ : HasMFDerivAt (𝓡∂ 1) 𝓘(ℝ, ℂ) ((fun t : ℝ => a + (s - (s - r) * t) • (p.1 : ℂ)) ∘
        fun t : Icc (0 : ℝ) 1 => (t : ℝ)) p.2 _ := hG.hasFDerivAt.hasMFDerivAt.comp p.2 h₂
    have e := DFunLike.congr_fun (hasMFDerivAt_unique e₁ e₂) y
    exact e

private theorem basisSingleton_reindex {k : ℕ} (h : Module.finrank ℝ 𝕍 = 1) (u : 𝕍) (hu : u ≠ 0)
    (e : Fin 1 ≃ Fin k) (i : Fin k) :
    (FiniteDimensional.basisSingleton (Fin 1) h u hu).reindex e i = u := by
  simp

private theorem basisFun_reindex {k : ℕ} (e : Fin 1 ≃ Fin k) (i : Fin k) :
    (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis.reindex e i =
      EuclideanSpace.basisFun (Fin 1) ℝ 0 := by
  rw [Module.Basis.reindex_apply, Subsingleton.elim (e.symm i) 0, OrthonormalBasis.coe_toBasis]

/-- The band has the orientation of the plane. -/
private theorem preserves_band (a : ℂ) {r s : ℝ} (hr : 0 < r) (hrs : r < s) :
    (circleOrientation.prod (Manifold.Orientation.icc 0 1)).Preserves
      CircleDomain.planeOrientation (band a r s) := by
  intro p
  unfold Manifold.Orientation.PreservesAt
  try unfold circleOrientation
  try unfold Manifold.Orientation.prod
  try unfold Manifold.Orientation.icc
  try unfold CircleDomain.planeOrientation
  try dsimp only
  try unfold _root_.Orientation.prod
  try unfold circleFrame
  try unfold Manifold.Orientation.line
  try unfold Manifold.Orientation.ofModel
  try dsimp only
  obtain ⟨L₁, hL₁, hu⟩ := exists_deriv_circle p.1
  obtain ⟨L₂, v, hL₂, hv, hv'⟩ := exists_deriv_icc p.2
  obtain ⟨D, hD, hD₁, hD₂⟩ := exists_deriv_band a r s p hL₁ hL₂
  have hk : Module.finrank ℝ 𝕍 = 1 := finrank_euclideanSpace_fin
  have hρ : 0 < s - (s - r) * (p.2 : ℝ) := by
    nlinarith [mul_nonneg (sub_nonneg.2 hrs.le) (sub_nonneg.2 p.2.2.2)]
  have hd : 0 < s - r := sub_pos.2 hrs
  have hz : (p.1 : ℂ).re * (p.1 : ℂ).re + (p.1 : ℂ).im * (p.1 : ℂ).im = 1 :=
    (Complex.normSq_apply _).symm.trans (Circle.normSq_coe _)
  have hu0 := ne_zero_of_map hu (mul_ne_zero Complex.I_ne_zero (Circle.coe_ne_zero p.1))
  have hv0 := ne_zero_of_map hv one_ne_zero
  have hDu : D (circleTangent p.1, 0) =
      (s - (s - r) * (p.2 : ℝ)) • (Complex.I * (p.1 : ℂ)) :=
    (hD₁ _).trans (congrArg (fun w : ℂ => (s - (s - r) * (p.2 : ℝ)) • w) hu)
  have hDv : D (0, v) = -((s - r) • (p.1 : ℂ)) :=
    (hD₂ v).trans (by rw [hv, one_smul, mul_one, neg_smul])
  obtain ⟨A, hA⟩ := exists_equiv D hu0 hv0 hρ hd hz hDu hDv
  refine ⟨A, fun w => (hA w).trans (DFunLike.congr_fun hD.mfderiv w).symm, ?_⟩
  refine map_prod_orientation hk _ _ _ _ A hu0 hv0 hρ hd hz ((hA _).trans hDu)
    ((hA _).trans hDv) Iff.rfl ?_ ?_ ?_
  · first
      | exact fun i => rfl
      | (intro i
         simp [Orientation.finSumFinrankEquiv])
  · exact fun i x hx => orientation_eq_iff hk (basisSingleton_reindex _ _ _ _ i) hx
  · exact fun i x hx => orientation_ite_iff hk (basisFun_reindex _ i) hv' hx

theorem norm_band_sub (a : ℂ) {r s : ℝ} (hr : 0 < r) (hrs : r < s) (p : Circle × Icc (0 : ℝ) 1) :
    ‖band a r s p - a‖ = s - (s - r) * (p.2 : ℝ) := by
  rw [band, add_sub_cancel_left, norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg]
  nlinarith [p.2.2.1, p.2.2.2]

/-- Every point of the closed annulus is on the band, at the height given by its radius. -/
theorem exists_band (a : ℂ) {r s : ℝ} (hr : 0 < r) (hrs : r < s) {z : ℂ} (h1 : r ≤ ‖z - a‖)
    (h2 : ‖z - a‖ ≤ s) : ∃ p, band a r s p = z := by
  have hsr : 0 < s - r := sub_pos.2 hrs
  have hn : 0 < ‖z - a‖ := hr.trans_le h1
  refine ⟨(⟨(‖z - a‖⁻¹ : ℝ) • (z - a), mem_sphere_zero_iff_norm.2 ?_⟩, ⟨(s - ‖z - a‖) / (s - r),
    div_nonneg (by linarith) hsr.le, (div_le_one hsr).2 (by linarith)⟩), ?_⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
  · change a + (s - (s - r) * ((s - ‖z - a‖) / (s - r))) • ((‖z - a‖⁻¹ : ℝ) • (z - a)) = z
    rw [mul_div_cancel₀ _ hsr.ne', sub_sub_cancel, smul_smul, mul_inv_cancel₀ hn.ne', one_smul,
      add_sub_cancel]

theorem injective_band (a : ℂ) {r s : ℝ} (hr : 0 < r) (hrs : r < s) : Injective (band a r s) := by
  intro p q h
  have h1 : (p.2 : ℝ) = q.2 := by
    have h' := congrArg (fun z => ‖z - a‖) h
    simp only [norm_band_sub a hr hrs] at h'
    exact mul_left_cancel₀ (sub_ne_zero.2 hrs.ne') (sub_right_injective h')
  have hne : s - (s - r) * (q.2 : ℝ) ≠ 0 := by nlinarith [q.2.2.1, q.2.2.2]
  have h2 : a + (s - (s - r) * (p.2 : ℝ)) • (p.1 : ℂ) =
      a + (s - (s - r) * (q.2 : ℝ)) • (q.1 : ℂ) := h
  rw [h1] at h2
  exact Prod.ext (Subtype.ext (smul_right_injective ℂ hne (add_left_cancel h2))) (Subtype.ext h1)

/-- The band of a closed annulus of the pair of pants has the orientation of the surface. -/
theorem exists_lifted_band (a : ℂ) {r s : ℝ} (hr : 0 < r) (hrs : r < s)
    (h : ∀ z : ℂ, r ≤ ‖z - a‖ → ‖z - a‖ ≤ s → z ∈ pants.carrier) :
    ∃ e : Circle × Icc (0 : ℝ) 1 → Pants, (∀ p, (e p : ℂ) = band a r s p) ∧
      ContMDiff ((𝓡 1).prod (𝓡∂ 1)) (𝓡∂ 2) ∞ e ∧
        (circleOrientation.prod (Manifold.Orientation.icc 0 1)).Preserves
          eSurface.orientation e := by
  have hm : ∀ p, band a r s p ∈ pants.carrier := fun p => by
    have hn := norm_band_sub a hr hrs p
    refine h _ ?_ ?_ <;> rw [hn] <;> nlinarith [p.2.2.1, p.2.2.2]
  let e : Circle × Icc (0 : ℝ) 1 → Pants := fun p => ⟨band a r s p, hm p⟩
  have hv : Subtype.val ∘ e = band a r s := rfl
  have hs : ContMDiff ((𝓡 1).prod (𝓡∂ 1)) (𝓡∂ 2) ∞ e := fun p =>
    Manifold.contMDiffAt_of_comp_val_halfPlaneChartedSpace pants.charts _ e p
      (hv ▸ contMDiff_band a r s p)
  refine ⟨e, fun _ => rfl, hs, fun p => ?_⟩
  have hval := (pants.contMDiff_val.mdifferentiableAt (by simp) : MDifferentiableAt (𝓡∂ 2)
    𝓘(ℝ, ℂ) (Subtype.val : Pants → ℂ) (e p))
  have hed := hs.mdifferentiableAt (x := p) (by simp)
  have hb : Bijective (mfderiv ((𝓡 1).prod (𝓡∂ 1)) (𝓡∂ 2) e p) := by
    have h1 := AnnulusExtension.bijective_mfderiv_of_preserves (preserves_band a hr hrs) p
    rw [← hv, mfderiv_comp p hval hed, ContinuousLinearMap.coe_comp] at h1
    exact ((pants.bijective_mfderiv_val (e p)).of_comp_iff' _).1 h1
  refine (Manifold.Orientation.preservesAt_or_neg (circleOrientation.prod
    (Manifold.Orientation.icc 0 1)) eSurface.orientation hb).resolve_right fun hneg => ?_
  have hv' : (-eSurface.orientation).PreservesAt (-CircleDomain.planeOrientation)
      (Subtype.val : Pants → ℂ) (e p) := by
    obtain ⟨A, hA, h⟩ := Manifold.Orientation.preserves_comap CircleDomain.planeOrientation
      (Subtype.val : Pants → ℂ) (pants.contMDiff_val.of_le (by simp)) pants.bijective_mfderiv_val
      (e p)
    refine ⟨A, hA, ?_⟩
    exact (congrArg (Orientation.reindex ℝ _ _)
      (Orientation.map_neg A (eSurface.orientation.toFun (e p)))).trans
        ((Orientation.reindex_neg _ _).trans (congrArg Neg.neg h))
  exact (preserves_band a hr hrs p).not_neg (hv ▸ hv'.comp hneg hval hed)

/-- The twist of a closed annulus of the pair of pants turns its inside clockwise, with a smooth
angle. -/
theorem exists_smoothTwist (a : ℂ) {r s : ℝ} (hr : 0 < r) (hrs : r < s)
    (h : ∀ z : ℂ, r ≤ ‖z - a‖ → ‖z - a‖ ≤ s → z ∈ pants.carrier) :
    ∃ g : homeoGroup eSurface.orientation (∅ : Set Pants),
      IsLeftDehnTwist eSurface.orientation (lift '' sphere a ((r + s) / 2)) (HomeoMod.mk g) ∧
        ∀ x : Pants, ((g : Pants ≃ₜ Pants) x : ℂ) =
          spin a (-fun ρ => 2 * Real.pi * AnnulusTwist.profile ((s - ρ) / (s - r))) x := by
  obtain ⟨e, he, hs, ho⟩ := exists_lifted_band a hr hrs h
  have hei : Injective e := fun p q hpq =>
    injective_band a hr hrs ((he p).symm.trans ((congrArg Subtype.val hpq).trans (he q)))
  obtain ⟨f, hfe, hfo⟩ := AnnulusExtension.exists_twist eSurface.orientation hei hs
    (AnnulusExtension.bijective_mfderiv_of_preserves ho) (disjoint_empty (range e))
  have hcore : e '' {p | (p.2 : ℝ) = 1 / 2} = lift '' sphere a ((r + s) / 2) := by
    ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      refine ⟨e p, ?_, lift_val _⟩
      rw [mem_sphere_iff_norm, he, norm_band_sub a hr hrs, show (p.2 : ℝ) = 1 / 2 from hp]
      ring
    · rintro ⟨z, hz, rfl⟩
      rw [mem_sphere_iff_norm] at hz
      have h1 : r ≤ ‖z - a‖ := by linarith
      have h2 : ‖z - a‖ ≤ s := by linarith
      obtain ⟨p, rfl⟩ := exists_band a hr hrs h1 h2
      refine ⟨p, ?_, Subtype.ext ((he p).trans (val_lift (h _ h1 h2)).symm)⟩
      rw [norm_band_sub a hr hrs] at hz
      have : (s - r) * (p.2 : ℝ) = (s - r) * (1 / 2) := by linarith
      exact mul_left_cancel₀ (sub_ne_zero.2 hrs.ne') this
  let i := Subgroup.inclusion
    (diffeoGroup_le_homeoGroup (o := eSurface.orientation) (∅ : Set Pants))
  have hp : IsPositiveDehnTwist eSurface.orientation ∅ (e '' {p | (p.2 : ℝ) = 1 / 2})
      (QuotientGroup.mk f⁻¹) := by
    refine ⟨e, f, (hs.continuous.isClosedEmbedding hei).isEmbedding, hs, ho, disjoint_empty _, rfl,
      hfe, hfo, ?_⟩
    rw [QuotientGroup.mk_inv, inv_inv]
  refine ⟨(i f)⁻¹, ⟨1, (i f)⁻¹, f⁻¹, _, rfl, hp, (image_id _).trans hcore, by
    rw [one_mul, inv_one, mul_one]⟩, fun x => ?_⟩
  set σ : ℝ → ℝ := fun ρ => 2 * Real.pi * AnnulusTwist.profile ((s - ρ) / (s - r)) with hσ
  have hf : ∀ y : Pants, ((f : Pants ≃ₜ Pants) y : ℂ) = spin a σ y := by
    intro y
    by_cases hy : r ≤ ‖(y : ℂ) - a‖ ∧ ‖(y : ℂ) - a‖ ≤ s
    · obtain ⟨p, hp⟩ := exists_band a hr hrs hy.1 hy.2
      obtain rfl : e p = y := Subtype.ext ((he p).trans hp)
      rw [hfe, he, he, spin, norm_band_sub a hr hrs, hσ]
      simp only [band, AnnulusTwist.twist_apply, add_sub_cancel_left, sub_sub_cancel,
        mul_div_cancel_left₀ _ (sub_ne_zero.2 hrs.ne'), mul_one, Circle.coe_mul, Complex.real_smul]
      ring
    · rw [hfo y fun ⟨p, hp⟩ => hy (by
        rw [← hp, he, norm_band_sub a hr hrs]
        constructor <;> nlinarith [p.2.2.1, p.2.2.2])]
      have hsr : 0 < s - r := sub_pos.2 hrs
      have hexp : Circle.exp (σ ‖(y : ℂ) - a‖) = 1 := by
        rcases lt_or_ge ‖(y : ℂ) - a‖ r with hlt | hge
        · rw [hσ]
          simp only
          rw [AnnulusTwist.profile_of_ge ((by norm_num : (2 / 3 : ℝ) ≤ 1).trans
            ((one_le_div hsr).2 (by linarith))), mul_one, Circle.exp_two_pi]
        · rw [hσ]
          simp only
          rw [AnnulusTwist.profile_of_le ((div_nonpos_of_nonpos_of_nonneg
            (by linarith [lt_of_not_ge fun h => hy ⟨hge, h⟩]) hsr.le).trans (by norm_num)),
            mul_zero, Circle.exp_zero]
      rw [spin, hexp, Circle.coe_one, one_mul, add_sub_cancel]
  change ((f : Pants ≃ₜ Pants).symm x : ℂ) = _
  have hx := hf ((f : Pants ≃ₜ Pants).symm x)
  rw [Homeomorph.apply_symm_apply] at hx
  rw [hx, spin_spin, neg_add_cancel, spin_zero]

/-- Turning the inside of an annulus by `-2π` is a left-handed twist about the circle in the
middle, also when the annulus touches the boundary. -/
theorem exists_leftTwist (a : ℂ) {r s : ℝ} (hr : 0 < r) (hrs : r < s)
    (h : ∀ z : ℂ, r < ‖z - a‖ → ‖z - a‖ < s → z ∈ pants.inner) :
    ∃ g : homeoGroup eSurface.orientation (∅ : Set Pants),
      IsLeftDehnTwist eSurface.orientation (lift '' sphere a ((r + s) / 2)) (HomeoMod.mk g) ∧
        ∀ x : Pants, ((g : Pants ≃ₜ Pants) x : ℂ) = turn a (-(2 * Real.pi)) r s x := by
  set r' := (2 * r + s) / 3 with hr'
  set s' := (r + 2 * s) / 3 with hs'
  have hrs' : r' < s' := by rw [hr', hs']; linarith
  obtain ⟨g, hg, hform⟩ := exists_smoothTwist a (r := r') (s := s') (by rw [hr']; linarith) hrs'
    fun z h1 h2 => pants.inner_subset_carrier (h z (by linarith) (by linarith))
  set σ : ℝ → ℝ := fun ρ => 2 * Real.pi * AnnulusTwist.profile ((s' - ρ) / (s' - r')) with hσ
  set l : ℝ → ℝ := fun ρ => -(2 * Real.pi) * profile r s ρ with hl
  have hsr : 0 < s' - r' := sub_pos.2 hrs'
  have hc : Continuous (l + σ) := by
    have h1 := continuous_profile r s
    have h2 := AnnulusTwist.contDiff_profile.continuous
    exact (h1.const_mul _).add ((h2.comp (by fun_prop)).const_mul _)
  have hsup : Supported a (l + σ) := by
    refine fun z hz => h z (lt_of_not_ge fun hle => hz ?_) (lt_of_not_ge fun hle => hz ?_)
    · rw [Pi.add_apply, hl, hσ]
      simp only
      rw [profile_eq_one hrs hle, AnnulusTwist.profile_of_ge ((by norm_num : (2 / 3 : ℝ) ≤ 1).trans
        ((one_le_div hsr).2 (by linarith)))]
      ring
    · rw [Pi.add_apply, hl, hσ]
      simp only
      rw [profile_eq_zero hrs hle, AnnulusTwist.profile_of_le ((div_nonpos_of_nonpos_of_nonneg
        (by linarith) hsr.le).trans (by norm_num))]
      ring
  obtain ⟨d, hd, hdform⟩ := exists_spin hc hsup
  refine ⟨d * g, ?_, fun x => ?_⟩
  · have e : (HomeoMod.mk (d * g) : HomeoMod eSurface.orientation (∅ : Set Pants)) =
        HomeoMod.mk g :=
      (QuotientGroup.mk_mul _ d g).trans ((congrArg (· * HomeoMod.mk g) hd).trans (one_mul _))
    rw [e, show (r + s) / 2 = (r' + s') / 2 by rw [hr', hs']; ring]
    exact hg
  · change ((d : Pants ≃ₜ Pants) ((g : Pants ≃ₜ Pants) x) : ℂ) = _
    rw [hdform, hform, spin_spin, add_neg_cancel_right, turn_eq_spin]

/-- Two concentric circles of the pair of pants with nothing between them cobound an annulus. -/
theorem coboundAnnulus_sphere (a : ℂ) {r s : ℝ} (hr : 0 < r) (hrs : r < s)
    (h : ∀ z : ℂ, r ≤ ‖z - a‖ → ‖z - a‖ ≤ s → z ∈ pants.carrier) :
    CoboundAnnulus (lift '' sphere a s) (lift '' sphere a r) := by
  obtain ⟨e, he, hs, -⟩ := exists_lifted_band a hr hrs h
  have hei : Injective e := fun p q hpq =>
    injective_band a hr hrs ((he p).symm.trans ((congrArg Subtype.val hpq).trans (he q)))
  have hside : ∀ (t : unitInterval) (ρ : ℝ), s - (s - r) * (t : ℝ) = ρ →
      e '' {p | p.2 = t} = lift '' sphere a ρ := by
    intro t ρ hρ
    ext x
    constructor
    · rintro ⟨p, rfl, rfl⟩
      exact ⟨e p, by rw [mem_sphere_iff_norm, he, norm_band_sub a hr hrs, hρ], lift_val _⟩
    · rintro ⟨z, hz, rfl⟩
      rw [mem_sphere_iff_norm] at hz
      have h1 : r ≤ ‖z - a‖ := by nlinarith [t.2.2]
      have h2 : ‖z - a‖ ≤ s := by nlinarith [t.2.1]
      obtain ⟨p, rfl⟩ := exists_band a hr hrs h1 h2
      refine ⟨p, Subtype.ext ?_, Subtype.ext ((he p).trans (val_lift (h _ h1 h2)).symm)⟩
      rw [norm_band_sub a hr hrs, ← hρ] at hz
      exact mul_left_cancel₀ (sub_ne_zero.2 hrs.ne') (by linarith)
  exact ⟨e, (hs.continuous.isClosedEmbedding hei).isEmbedding, hside 0 s (by simp),
    hside 1 r (by simp)⟩

/-- Turns of one annulus compose by adding their angles. -/
theorem turn_turn (a : ℂ) (θ θ' r s : ℝ) (z : ℂ) :
    turn a θ r s (turn a θ' r s z) = turn a (θ + θ') r s z := by
  simp only [turn_eq_spin, spin_spin]
  congr 1
  funext ρ
  exact (add_mul _ _ _).symm

/-- The turns of the collars of the two holes commute. -/
theorem turn_comm (θ θ' : ℝ) (z : ℂ) :
    turn (-1) θ (1 / 2) (3 / 5) (turn 1 θ' (1 / 2) (3 / 5) z) =
      turn 1 θ' (1 / 2) (3 / 5) (turn (-1) θ (1 / 2) (3 / 5) z) := by
  have far : ∀ {a b w : ℂ}, ‖b - a‖ = 2 → ‖w - a‖ ≤ 3 / 5 → 3 / 5 ≤ ‖w - b‖ :=
    fun {a b w} hab hw => by
      have h := norm_sub_norm_le (b - a) (w - a)
      rw [sub_sub_sub_cancel_right, norm_sub_rev b w, hab] at h
      linarith
  have h2 : ‖(-1 : ℂ) - 1‖ = 2 := by norm_num
  have h2' : ‖(1 : ℂ) - -1‖ = 2 := by norm_num
  rcases le_total ‖z - 1‖ (3 / 5) with h | h
  · rw [turn_of_ge (by norm_num) (far h2 (by rwa [norm_turn_sub])),
      turn_of_ge (a := -1) (by norm_num) (far h2 h)]
  · rw [turn_of_ge (a := 1) (z := z) (by norm_num) h]
    refine (turn_of_ge (by norm_num) ?_).symm
    rcases le_total ‖z - -1‖ (3 / 5) with h' | h'
    · exact far h2' (by rwa [norm_turn_sub])
    · rwa [turn_of_ge (by norm_num) h']

/-- The rotation of the disc by a half turn exchanges the collars of the holes. -/
theorem turn_pi_turn {a : ℂ} (ha : ‖a‖ = 1) (θ : ℝ) (z : ℂ) :
    turn 0 Real.pi (8 / 5) 2 (turn a θ (1 / 2) (3 / 5) z) =
      turn (-a) θ (1 / 2) (3 / 5) (turn 0 Real.pi (8 / 5) 2 z) := by
  have near : ∀ {w : ℂ}, ‖w - a‖ ≤ 3 / 5 → ‖w‖ ≤ 8 / 5 := fun {w} hw => by
    have h := norm_add_le (w - a) a
    rw [sub_add_cancel, ha] at h
    linarith
  rcases le_total ‖z - a‖ (3 / 5) with h | h
  · rw [turn_pi_of_le (near (by rwa [norm_turn_sub])), turn_pi_of_le (near h), turn, turn,
      show -z - -a = -(z - a) by ring, norm_neg]
    ring
  · rw [turn_of_ge (a := a) (by norm_num) h]
    refine (turn_of_ge (by norm_num) ?_).symm
    rcases le_total ‖z‖ (8 / 5) with h' | h'
    · rwa [turn_pi_of_le h', show -z - -a = -(z - a) by ring, norm_neg]
    · have h1 := norm_turn_sub 0 Real.pi (8 / 5) 2 z
      rw [sub_zero, sub_zero] at h1
      have h2 := norm_sub_norm_le (turn 0 Real.pi (8 / 5) 2 z) (-a)
      rw [norm_neg, ha, h1] at h2
      linarith

/-- Twice the half twist is the full turn of the disc after the turns of the holes back: the
square of the braiding in terms of the twists about the boundary circles. -/
theorem halfTwist_halfTwist (z : ℂ) : halfTwist (halfTwist z) =
    turn 0 (2 * Real.pi) (8 / 5) 2 (turn (-1) (-(2 * Real.pi)) (1 / 2) (3 / 5)
      (turn 1 (-(2 * Real.pi)) (1 / 2) (3 / 5) z)) := by
  have h1 := turn_pi_turn (norm_one (α := ℂ)) (-Real.pi)
  have h2 := turn_pi_turn (a := -1) (by simp) (-Real.pi)
  have h3 := turn_comm (-Real.pi) (-Real.pi)
  rw [neg_neg] at h2
  rw [← mul_neg, two_mul, two_mul, ← turn_turn, ← turn_turn, ← turn_turn]
  unfold halfTwist
  simp only [comp_apply]
  set A := turn (-1) (-Real.pi) (1 / 2) (3 / 5)
  set B := turn 1 (-Real.pi) (1 / 2) (3 / 5)
  set R := turn 0 Real.pi (8 / 5) 2
  rw [h3 (B z), h2 (B (A (B z))), h1 (A (B z)), ← h3]

/-- The class of `g` is a left-handed twist about a circle parallel to a boundary circle. -/
def IsBoundaryTwist (g : homeoGroup eSurface.orientation (∅ : Set Pants)) : Prop :=
  ∃ c d, IsBoundaryCircle (𝓡∂ 2) d ∧ CoboundAnnulus c d ∧
    IsLeftDehnTwist eSurface.orientation c (HomeoMod.mk g)

theorem mem_carrier_pants {z : ℂ} :
    z ∈ pants.carrier ↔ ‖z‖ ≤ 2 ∧ 1 / 2 ≤ ‖z + 1‖ ∧ 1 / 2 ≤ ‖z - 1‖ := by
  rw [carrier_eq]
  simp [holedDisc, pantsHoles, dist_eq_norm]

/-- The turn inside the outer circle is a twist about it. -/
theorem exists_outerTwist : ∃ g : homeoGroup eSurface.orientation (∅ : Set Pants),
    IsBoundaryTwist g ∧
      ∀ x : Pants, ((g : Pants ≃ₜ Pants) x : ℂ) = turn 0 (-(2 * Real.pi)) (8 / 5) 2 x := by
  have hfar : ∀ {z : ℂ}, 8 / 5 ≤ ‖z - 0‖ → 1 / 2 < ‖z + 1‖ ∧ 1 / 2 < ‖z - 1‖ := fun {z} hz => by
    have h1 := norm_sub_norm_le z (-1)
    have h2 := norm_sub_norm_le z 1
    rw [norm_neg, norm_one, sub_neg_eq_add] at h1
    rw [norm_one] at h2
    rw [sub_zero] at hz
    constructor <;> linarith
  obtain ⟨g, hg, hform⟩ := exists_leftTwist 0 (r := 8 / 5) (s := 2) (by norm_num) (by norm_num)
    fun z h1 h2 => by
      rw [inner_eq, mem_openHoledDisc_pants]
      exact ⟨by rwa [sub_zero] at h2, hfar h1.le⟩
  refine ⟨g, ⟨_, _, isBoundaryCircle_lift (mem_insert _ _), ?_, hg⟩, hform⟩
  refine (coboundAnnulus_sphere 0 (by norm_num) (by norm_num) fun z h1 h2 => ?_).symm
  obtain ⟨h3, h4⟩ := hfar (le_trans (by norm_num) h1)
  exact mem_carrier_pants.2 ⟨by rwa [sub_zero] at h2, h3.le, h4.le⟩

/-- The turn around a hole is a twist about its circle. -/
theorem exists_holeTwist {a : ℂ} (ha : a ∈ pantsHoles) :
    ∃ g : homeoGroup eSurface.orientation (∅ : Set Pants), IsBoundaryTwist g ∧
      ∀ x : Pants, ((g : Pants ≃ₜ Pants) x : ℂ) = turn a (-(2 * Real.pi)) (1 / 2) (3 / 5) x := by
  have hnear : ∀ {z : ℂ}, 1 / 2 ≤ ‖z - a‖ → ‖z - a‖ ≤ 3 / 5 →
      ‖z‖ < 2 ∧ 1 / 2 ≤ ‖z + 1‖ ∧ 1 / 2 ≤ ‖z - 1‖ ∧
        (1 / 2 < ‖z - a‖ → 1 / 2 < ‖z + 1‖ ∧ 1 / 2 < ‖z - 1‖) := fun {z} h1 h2 => by
    have h3 := norm_add_le (z - a) a
    rw [sub_add_cancel] at h3
    have h4 := norm_sub_norm_le (2 * a) (-(z - a))
    rw [norm_neg, norm_mul, Complex.norm_ofNat, show 2 * a - -(z - a) = z + a by ring] at h4
    simp only [pantsHoles, Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl <;> simp only [norm_neg, norm_one, sub_neg_eq_add] at *
    · rw [← sub_eq_add_neg] at h4
      refine ⟨by linarith, h1, by linarith, fun h => ⟨h, by linarith⟩⟩
    · refine ⟨by linarith, by linarith, h1, fun h => ⟨by linarith, h⟩⟩
  obtain ⟨g, hg, hform⟩ := exists_leftTwist a (r := 1 / 2) (s := 3 / 5) (by norm_num) (by norm_num)
    fun z h1 h2 => by
      rw [inner_eq, mem_openHoledDisc_pants]
      have h := hnear h1.le h2.le
      exact ⟨h.1, h.2.2.2 h1⟩
  refine ⟨g, ⟨_, _, isBoundaryCircle_lift (mem_insert_of_mem _ (mem_image_of_mem _ ha)), ?_, hg⟩,
    hform⟩
  refine coboundAnnulus_sphere a (by norm_num) (by norm_num) fun z h1 h2 => ?_
  have h := hnear h1 (h2.trans (by norm_num))
  exact mem_carrier_pants.2 ⟨h.1.le, h.2.1, h.2.2.1⟩

/-- The square of the braiding, followed by the twist about the outer circle, is the product of the
twists about the two holes. -/
theorem exists_twists : ∃ f g h : homeoGroup eSurface.orientation (∅ : Set Pants),
    IsBoundaryTwist f ∧ IsBoundaryTwist g ∧ IsBoundaryTwist h ∧ ∀ z ∈ pants.carrier,
      (f : Pants ≃ₜ Pants) (lift (halfTwist (halfTwist z))) =
        (g : Pants ≃ₜ Pants) ((h : Pants ≃ₜ Pants) (lift z)) := by
  obtain ⟨f, hf, hf'⟩ := exists_outerTwist
  obtain ⟨g, hg, hg'⟩ := exists_holeTwist (a := -1) (by simp [pantsHoles])
  obtain ⟨h, hh, hh'⟩ := exists_holeTwist (a := 1) (by simp [pantsHoles])
  refine ⟨f, g, h, hf, hg, hh, fun z hz => ?_⟩
  rw [← Homeomorph.eq_symm_apply]
  set w := (g : Pants ≃ₜ Pants) ((h : Pants ≃ₜ Pants) (lift z)) with hw
  have e := hf' ((f : Pants ≃ₜ Pants).symm w)
  rw [Homeomorph.apply_symm_apply, hw, hg', hh', val_lift hz] at e
  rw [halfTwist_halfTwist, e, turn_turn, add_neg_cancel]
  simp [turn, lift_val, hw]

end FurtherTheory.PantsTwists
