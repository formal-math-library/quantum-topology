import Canon.Lemmas.FurtherTheory.StolzTeichner.QuotientFamily
import Canon.Lemmas.FurtherTheory.StolzTeichner.WholePlane
import Mathlib.Topology.Instances.AddCircle.Defs

/-!
# Super Euclidean tori

The quotients of the super Euclidean plane by the lattices `ℤ + ℤτ`, where `τ` is a smooth function
of the parameters with values in the upper half plane.  The generators may change the sign of `θ`,
which gives the four spin structures.

## Main definitions

* `FurtherTheory.SuperTorus.family`: the family of tori over a superdomain.
-/

open TopologicalSpace Set
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.SuperTorus

open CSManifold

variable {p q : ℕ} {V : Opens (EuclideanSpace ℝ (Fin p))} {τ : EuclideanSpace ℝ (Fin p) → ℂ}
  (hτ : ContDiffOn ℝ ∞ τ V) (h0 : ∀ s : V, 0 < (τ s).im)

/-- The real coordinates of a complex number with respect to the basis `1`, `w`. -/
def realCoords (w z : ℂ) : ℝ × ℝ := (z.re - z.im / w.im * w.re, z.im / w.im)

theorem realCoords_add (w z : ℂ) (x : ℝ × ℝ) (hw : w.im ≠ 0) :
    realCoords w (x.1 + x.2 * w + z) = x + realCoords w z := by
  have : (x.2 * w.im + z.im) / w.im = x.2 + z.im / w.im := by field_simp
  refine Prod.ext ?_ ?_
  · simp [realCoords, this]
    ring
  · simpa [realCoords] using this

theorem realCoords_spec (w z : ℂ) (hw : w.im ≠ 0) :
    (realCoords w z).1 + (realCoords w z).2 * w = z := by
  apply Complex.ext <;> simp [realCoords, hw]

include h0 in
theorem im_ne_zero {s : EuclideanSpace ℝ (Fin p)} (hs : s ∈ V) : (τ s).im ≠ 0 := (h0 ⟨s, hs⟩).ne'

/-- The real coordinates of the plane over the parameters with respect to the basis `1`, `τ`. -/
def coords : joinOpens (wholeOpens V) ≃ₜ V × (ℝ × ℝ) where
  toFun x := (⟨(splitPlane p x.1).1, x.2⟩, realCoords (τ (splitPlane p x.1).1) (splitPlane p x.1).2)
  invFun x := ⟨(splitPlane p).symm (x.1.1, x.2.1 + x.2.2 * τ x.1.1), symm_mem_joinOpens x.1.2⟩
  left_inv x := Subtype.ext ((splitPlane p).symm_apply_eq.2
    (Prod.ext rfl (realCoords_spec _ _ (im_ne_zero h0 x.2))))
  right_inv x := by
    have h := (splitPlane p).apply_symm_apply (x.1.1, x.2.1 + x.2.2 * τ x.1.1)
    refine Prod.ext (Subtype.ext (congrArg Prod.fst h)) ?_
    refine (congrArg (fun y : EuclideanSpace ℝ (Fin p) × ℂ => realCoords (τ y.1) y.2) h).trans ?_
    have h' := realCoords_add (τ x.1) 0 x.2 (im_ne_zero h0 x.1.2)
    rw [add_zero] at h'
    exact h'.trans (by simp [realCoords])
  continuous_toFun := by
    have h : Continuous fun x : joinOpens (wholeOpens V) => τ (splitPlane p x.1).1 :=
      hτ.continuousOn.comp_continuous (by fun_prop) fun x => x.2
    have h' := (Complex.continuous_im.comp (continuous_snd.comp ((splitPlane p).continuous.comp
      continuous_subtype_val))).div (Complex.continuous_im.comp h) fun x => im_ne_zero h0 x.2
    exact (Continuous.subtype_mk (by fun_prop) _).prodMk
      (((Complex.continuous_re.comp (continuous_snd.comp ((splitPlane p).continuous.comp
        continuous_subtype_val))).sub (h'.mul (Complex.continuous_re.comp h))).prodMk h')
  continuous_invFun := by
    have h : Continuous fun x : V × (ℝ × ℝ) => τ x.1.1 :=
      hτ.continuousOn.comp_continuous (by fun_prop) fun x => x.1.2
    exact ((splitPlane p).symm.continuous.comp (Continuous.prodMk (by fun_prop)
      (Continuous.add (by fun_prop) (Continuous.mul (by fun_prop) h)))).subtype_mk _

/-- The points of the tori. -/
abbrev Points (V : Opens (EuclideanSpace ℝ (Fin p))) : Type :=
  V × (AddCircle (1 : ℝ) × AddCircle (1 : ℝ))

theorem isOpenQuotientMap : IsOpenQuotientMap fun x : joinOpens (wholeOpens V) =>
    (((coords hτ h0 x).1, ((coords hτ h0 x).2.1, (coords hτ h0 x).2.2)) : Points V) :=
  (IsOpenQuotientMap.id.prodMap (QuotientAddGroup.isOpenQuotientMap_mk.prodMap
    QuotientAddGroup.isOpenQuotientMap_mk)).comp (coords hτ h0).isOpenQuotientMap

include hτ in
theorem contDiffOn_lattice (k : ℤ × ℤ) : ContDiffOn ℝ ∞ (fun s => (k.1 + k.2 * τ s : ℂ)) V :=
  contDiffOn_const.add (contDiffOn_const.mul hτ)

/-- An element of the lattice as a point of the plane over the parameters. -/
def latticePoint (k : ℤ × ℤ) : PlanePoint (superDomain p q V) ⊤ :=
  smoothPoint q (contDiffOn_lattice hτ k)

/-- The sign by which an element of the lattice acts on `θ`. -/
def sign (s : ℤˣ × ℤˣ) (k : ℤ × ℤ) : ℤˣ := s.1 ^ k.1 * s.2 ^ k.2

/-- The action of the lattice on the plane. -/
def act (s : ℤˣ × ℤˣ) (k : ℤ × ℤ) : Hom (wholePlane q V) (wholePlane q V) :=
  planeMap (.id _) (latticePoint hτ k) (sign s k)

variable (s : ℤˣ × ℤˣ)

theorem act_zero : act (q := q) hτ s 0 = .id _ := by
  have h : latticePoint (q := q) hτ 0 = .odd 0 (by rw [map_zero, neg_zero]) := by
    have e : ∀ w, ((0 : ℤ) + (0 : ℤ) * w : ℂ) = 0 := fun w => by simp
    let f := algebraMap ℂ (ExteriorAlgebra ℂ (Fin q → ℂ))
    exact PlanePoint.ext (Subtype.ext (funext fun x => (congrArg f (e _)).trans (map_zero f)))
      (Subtype.ext (funext fun x => (congrArg f ((congrArg (starRingEnd ℂ) (e _)).trans
        (map_zero (starRingEnd ℂ)))).trans (map_zero f))) rfl
  rw [act, h, sign, Prod.fst_zero, Prod.snd_zero, zpow_zero, zpow_zero, mul_one, planeMap_id]

theorem move_latticePoint (k l : ℤ × ℤ) (ε : ℤˣ) :
    ((latticePoint (q := q) hτ k).comp (.id _)).move ε (latticePoint hτ l) =
      latticePoint hτ (k + l) := by
  have e : ∀ w, ((k + l).1 + (k + l).2 * w : ℂ) = k.1 + k.2 * w + (l.1 + l.2 * w) := fun w => by
    simp
    ring
  let f := algebraMap ℂ (ExteriorAlgebra ℂ (Fin q → ℂ))
  have h0 : (Hom.id (superDomain p q V)).onGlobal 0 = 0 := map_zero (Hom.onGlobal _).toAlgHom
  refine PlanePoint.ext (Subtype.ext (funext fun x => ?_)) ?_ ?_
  · exact ((congrArg f (e _)).trans (map_add f _ _)).symm
  · refine (congrArg (_ + ·) ((congrArg (· * _) h0).trans (zero_mul _))).trans
      ((add_zero _).trans ?_)
    exact Subtype.ext (funext fun x => ((congrArg f ((congrArg (starRingEnd ℂ) (e _)).trans
      (map_add (starRingEnd ℂ) _ _))).trans (map_add f _ _)).symm)
  · exact (congrArg₂ (· + ·) h0 (smul_zero _)).trans (add_zero _)

theorem act_add (k l : ℤ × ℤ) : act (q := q) hτ s (k + l) = (act hτ s k).comp (act hτ s l) := by
  have h : sign s (k + l) = sign s k * sign s l := by
    rw [sign, Prod.fst_add, Prod.snd_add, zpow_add, zpow_add, mul_mul_mul_comm]
    rfl
  rw [act, act, act, planeMap_comp, move_latticePoint, h]
  rfl

theorem hasValue_latticePoint (k : ℤ × ℤ) (v : V) :
    (superDomain p q V).HasValue (latticePoint hτ k).z v (k.1 + k.2 * τ v) :=
  hasValue_ofSmooth (U := ⊤) _ v trivial

theorem splitPlane_act (k : ℤ × ℤ) (x : joinOpens (wholeOpens V)) :
    splitPlane p (act (q := q) hτ s k x).1 = ((splitPlane p x.1).1,
      k.1 + k.2 * τ (splitPlane p x.1).1 + (splitPlane p x.1).2) := by
  refine splitPlane_toWhole (HasValue.add (U := ⊤) trivial ?_ (hasValue_zCoord x))
  exact ((hasValue_latticePoint hτ k (wholeProj q V x)).pullback (wholeProj q V)).restrict _ trivial

theorem coords_act (k : ℤ × ℤ) (x : joinOpens (wholeOpens V)) :
    coords hτ h0 (act (q := q) hτ s k x) =
      ((coords hτ h0 x).1, ((k.1 : ℝ), (k.2 : ℝ)) + (coords hτ h0 x).2) := by
  have h := splitPlane_act (q := q) hτ s k x
  have h₁ := congrArg Prod.fst h
  refine Prod.ext (Subtype.ext h₁) ?_
  refine (congrArg (fun y : EuclideanSpace ℝ (Fin p) × ℂ => realCoords (τ y.1) y.2) h).trans ?_
  exact realCoords_add _ _ ((k.1 : ℝ), (k.2 : ℝ)) (im_ne_zero h0 x.2)

theorem coe_eq_coe_iff {a b : ℝ} : (a : AddCircle (1 : ℝ)) = b ↔ ∃ n : ℤ, n + a = b := by
  rw [eq_comm, ← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
  simp [eq_sub_iff_add_eq]

theorem eq_zero_of_abs_lt {a b : ℝ} {n : ℤ} (h : |a - b| < 1 / 2) (h' : |n + a - b| < 1 / 2) :
    n = 0 := by
  rw [abs_lt] at h h'
  have h₁ : (n : ℝ) < 1 := by linarith
  have h₂ : (-1 : ℝ) < n := by linarith
  have h₃ : n < 1 := by exact_mod_cast h₁
  have h₄ : -1 < n := by exact_mod_cast h₂
  omega

theorem act_eq_iff (k : ℤ × ℤ) {x y : joinOpens (wholeOpens V)} :
    act (q := q) hτ s k x = y ↔ (coords hτ h0 x).1 = (coords hτ h0 y).1 ∧
      k.1 + (coords hτ h0 x).2.1 = (coords hτ h0 y).2.1 ∧
        k.2 + (coords hτ h0 x).2.2 = (coords hτ h0 y).2.2 := by
  refine (coords hτ h0).injective.eq_iff.symm.trans ?_
  rw [coords_act, Prod.ext_iff, Prod.ext_iff]
  rfl

/-- The plane as a covering of the tori. -/
def covering : Covering (wholePlane q V) (Multiplicative (ℤ × ℤ)) (Points V) where
  proj := ⟨_, (isOpenQuotientMap hτ h0).continuous⟩
  isOpenQuotientMap_proj := isOpenQuotientMap hτ h0
  act k := act hτ s k.toAdd
  act_one := act_zero hτ s
  act_mul k l := act_add hτ s _ _
  proj_eq_iff x y := by
    refine Iff.trans (b := (coords hτ h0 x).1 = (coords hτ h0 y).1 ∧
      ((coords hτ h0 x).2.1 : AddCircle (1 : ℝ)) = (coords hτ h0 y).2.1 ∧
        ((coords hτ h0 x).2.2 : AddCircle (1 : ℝ)) = (coords hτ h0 y).2.2) ?_ ?_
    · exact Prod.ext_iff.trans (and_congr_right' Prod.ext_iff)
    rw [coe_eq_coe_iff, coe_eq_coe_iff]
    constructor
    · rintro ⟨h₁, ⟨m, hm⟩, ⟨n, hn⟩⟩
      exact ⟨.ofAdd (m, n), (act_eq_iff hτ h0 s _).2 ⟨h₁, hm, hn⟩⟩
    · rintro ⟨k, hk⟩
      obtain ⟨h₁, h₂, h₃⟩ := (act_eq_iff hτ h0 s k.toAdd).1 hk
      exact ⟨h₁, ⟨_, h₂⟩, ⟨_, h₃⟩⟩
  exists_small x := by
    have hc := (coords hτ h0).continuous.snd
    refine ⟨⟨{y | |(coords hτ h0 y).2.1 - (coords hτ h0 x).2.1| < 1 / 2 ∧
      |(coords hτ h0 y).2.2 - (coords hτ h0 x).2.2| < 1 / 2},
        (isOpen_lt (hc.fst.sub continuous_const).abs continuous_const).inter
          (isOpen_lt (hc.snd.sub continuous_const).abs continuous_const)⟩, by simp,
      fun y hy k hk => ?_⟩
    obtain ⟨-, h₂, h₃⟩ := (act_eq_iff hτ h0 s k.toAdd).1 (rfl : act hτ s k.toAdd y = _)
    exact Prod.ext (eq_zero_of_abs_lt hy.1 (h₂ ▸ hk.1)) (eq_zero_of_abs_lt hy.2 (h₃ ▸ hk.2))

/-- The family of planes with charts on small open sets. -/
def planes : EuclideanFamily (superDomain p q V) :=
  wholeFamily {U | (covering hτ h0 s).IsSmall U} fun y =>
    ((covering hτ h0 s).exists_small y).imp fun _ h => ⟨h.2, h.1⟩

theorem isIsometric : Covering.IsIsometric (Y := planes (q := q) hτ h0 s) (covering hτ h0 s) where
  isSmall := forall_mem_image.2 fun _ h => h
  exists_isometry _ := ⟨wholeIsometry _ _ _, rfl⟩

/-- The family of tori. -/
def family : EuclideanFamily (superDomain p q V) := (isIsometric hτ h0 s).family

theorem proj_apply (x : Points V) : (family (q := q) hτ h0 s).proj x = x.1 := by
  obtain ⟨y, rfl⟩ := (covering (q := q) hτ h0 s).surjective_proj x
  exact (covering hτ h0 s).descMap_proj _ (isIsometric hτ h0 s).proj_comp y

theorem onGlobal_onGlobal_proj (r : (superDomain p q V).functions ⊤) :
    (covering hτ h0 s).toQuotient.onGlobal ((family hτ h0 s).proj.onGlobal r) =
      (wholeProj q V).onGlobal r :=
  (Hom.onGlobal_comp (family hτ h0 s).proj (covering hτ h0 s).toQuotient r).symm.trans
    (congrArg (fun g : Hom (wholePlane q V) (superDomain p q V) => g.onGlobal r)
      ((covering hτ h0 s).desc_comp _ (isIsometric hτ h0 s).proj_comp))

/-- The tori are compact. -/
theorem isProperMap_proj : IsProperMap (family (q := q) hτ h0 s).proj := by
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  have h : IsProperMap (Prod.fst : Points V → V) := isProperMap_fst_of_compactSpace
  exact (funext (proj_apply (q := q) hτ h0 s)).symm ▸ h

end FurtherTheory.SuperTorus

end
