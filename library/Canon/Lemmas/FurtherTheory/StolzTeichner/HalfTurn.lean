import Canon.Lemmas.FurtherTheory.StolzTeichner.CylinderCore
import Canon.Lemmas.FurtherTheory.StolzTeichner.PlaneGroup
import Canon.Lemmas.FurtherTheory.StolzTeichner.TurnedFamily

/-!
# The half turn of the super Euclidean cylinder

The half turn of the plane, which sends `z` to `-z`, descends to the cylinder `ℤ\𝔼^{2|1}`.  It maps
the circle `z = z̄` to itself and exchanges its sides.

## Main definitions

* `FurtherTheory.SuperCylinder.halfTurn V`: the half turn over the open set `V` of parameters.
* `FurtherTheory.SuperCylinder.halfTurnIsometry`: the half turn as an isometry.
-/

open TopologicalSpace Set
open scoped ContDiff

noncomputable section

namespace FurtherTheory.SuperCylinder

open CSManifold

variable {p : ℕ} {V : Opens (EuclideanSpace ℝ (Fin p))}

theorem contDiffOn_inv :
    ContDiffOn ℝ ∞ (fun x : EuclideanSpace ℝ (Fin p) × ℂ => x.2⁻¹) (cylinderOpens V) :=
  contDiffOn_snd.inv fun _ hx => hx.2

theorem inv_mem {x : EuclideanSpace ℝ (Fin p) × ℂ} (hx : x ∈ cylinderOpens V) :
    (x.1, x.2⁻¹) ∈ cylinderOpens V :=
  ⟨hx.1, inv_ne_zero hx.2⟩

variable (V) in
/-- The half turn of the cylinder, which sends `z` to `-z` and `θ` to `-iθ`. -/
def halfTurn : Hom (planeDomain 0 (cylinderOpens V)) (planeDomain 0 (cylinderOpens V)) :=
  domainMap (-Complex.I • .id)
    ⟨fun x => ⟨(splitPlane p).symm ((splitPlane p x.1).1, (splitPlane p x.1).2⁻¹),
      symm_mem_joinOpens (inv_mem x.2)⟩, (contMDiff_fibre contDiffOn_inv).continuous.subtype_mk _⟩
    (contMDiff_fibre contDiffOn_inv)

theorem splitPlane_halfTurn (x : joinOpens (cylinderOpens V)) :
    splitPlane p (halfTurn V x).1 = ((splitPlane p x.1).1, (splitPlane p x.1).2⁻¹) :=
  (splitPlane p).apply_symm_apply _

theorem halfTurn_cover (s : V) (z : ℂ) : halfTurn V (cover (s, z)) = cover (s, -z) :=
  Subtype.ext ((splitPlane p).injective ((splitPlane_halfTurn _).trans (by
    rw [splitPlane_cover, splitPlane_cover, inv_eq_of_mul_eq_one_left (wind_neg_mul z)])))

theorem height_halfTurn (y : joinOpens (cylinderOpens V)) :
    cylinderHeight (halfTurn V y) = -cylinderHeight y := by
  obtain ⟨⟨s, z⟩, rfl⟩ := surjective_cover y
  rw [halfTurn_cover, cylinderHeight_cover, cylinderHeight_cover, Complex.neg_im]

theorem cylinderProj_comp_halfTurn : (cylinderProj V 0).comp (halfTurn V) = cylinderProj V 0 := by
  refine hom_ext (fun i => ?_) fun j => j.elim0
  rw [Hom.onGlobal_comp, cylinderProj, planeProj_evenCoord]
  refine Subtype.ext (funext fun x => (AlgHom.commutes (ExteriorAlgebra.map _) _).trans ?_)
  refine congrArg (fun r : ℝ => algebraMap ℂ (ExteriorAlgebra ℂ (Fin 1 → ℂ)) r) ?_
  exact Fin.append_left ((splitPlane p x.1).1 : Fin p → ℝ) _ i

/-- The pairs that the half turn sends into the domain of a branch. -/
def turnOpens (V : Opens (EuclideanSpace ℝ (Fin p))) (b : ℝ) :
    Opens (EuclideanSpace ℝ (Fin p) × ℂ) :=
  ⟨{x | x ∈ cylinderOpens V ∧ (x.1, x.2⁻¹) ∈ branchOpens V b},
    (continuousOn_fst.prodMk contDiffOn_inv.continuousOn).isOpen_inter_preimage
      (cylinderOpens V).2 (branchOpens V b).2⟩

/-- The square root of `-1` in `Spin(2)`. -/
def quarter : Circle := ⟨Complex.I, mem_sphere_zero_iff_norm.2 Complex.norm_I⟩

theorem quarter_sq : (quarter : ℂ) ^ 2 = -1 := Complex.I_sq

theorem quarter_inv_sq : ((quarter⁻¹ : Circle) : ℂ) ^ 2 = -1 := by
  rw [Circle.coe_inv, inv_pow, quarter_sq, inv_neg_one]

theorem isometricAt_halfTurn (a b : ℝ) {y : joinOpens (cylinderOpens V)}
    (hy : y ∈ (branchChart V 0 a).domain) (hy' : halfTurn V y ∈ (branchChart V 0 b).domain) :
    PlaneChart.IsometricAt (cylinderProj V 0) (branchChart V 0 a)
      ((branchChart V 0 b).pullback (halfTurn V)) y := by
  let c := (branchChart V 0 b).pullback (halfTurn V)
  have hc (x : joinOpens (cylinderOpens V)) :
      x ∈ c.domain ↔ ((splitPlane p x.1).1, (splitPlane p x.1).2⁻¹) ∈ branchOpens V b :=
    iff_of_eq (congrArg (· ∈ branchOpens V b) (splitPlane_halfTurn x))
  have h := isometricAt_branchChart 0 a (W := turnOpens V b) (G := fun x => -branch b x.2⁻¹) ?_
    (τ := 0) contDiffOn_const ?_ (c.turn quarter⁻¹) (fun x hx => (hc x).2 hx.2) (fun x => ?_)
    (fun x => ?_) (fun x => ?_) ⟨y.2, (hc y).1 hy'⟩ hy
  · have e : c.turn 1 = c := congrArg (Sigma.mk c.domain) c.coords.turn_one
    have h' := PlaneChart.isometricAt_turn (cylinderProj V 0) c quarter⁻¹ 1 hy'
    rw [e] at h'
    exact h.trans h'
  · refine ContinuousOn.neg fun x hx => ?_
    have h : x.2⁻¹ * wind (-b) ∈ Complex.slitPlane := hx.2.2
    exact ContinuousAt.comp_continuousWithinAt (g := branch b) (contDiffAt_branch h).continuousAt
      ((contDiffOn_inv.continuousOn x hx.1).mono fun _ h => h.1)
  · intro x hx
    have e := wind_neg_mul (branch b x.2⁻¹)
    rw [wind_branch b (inv_ne_zero hx.1.2)] at e
    rw [eq_inv_of_mul_eq_one_left e, inv_inv, Pi.zero_apply, wind, mul_zero, Complex.exp_zero,
      one_mul]
  · refine Eq.trans (b := ((quarter⁻¹ : Circle) : ℂ) ^ 2 • ExteriorAlgebra.map _ (algebraMap ℂ _
      (branch b (splitPlane p (halfTurn V ⟨x.1, (mem_openImage x).1⟩).1).2))) rfl ?_
    rw [AlgHom.commutes, splitPlane_halfTurn ⟨x.1, (mem_openImage x).1⟩, quarter_inv_sq,
      neg_one_smul, map_neg]
  · refine Eq.trans (b := ((quarter⁻¹⁻¹ : Circle) : ℂ) ^ 2 • ExteriorAlgebra.map _ (algebraMap ℂ _
      (starRingEnd ℂ (branch b (splitPlane p (halfTurn V ⟨x.1, (mem_openImage x).1⟩).1).2)))) rfl ?_
    rw [AlgHom.commutes, splitPlane_halfTurn ⟨x.1, (mem_openImage x).1⟩, inv_inv, quarter_sq,
      neg_one_smul, map_neg, map_neg]
  · refine Eq.trans (b := ((quarter⁻¹⁻¹ : Circle) : ℂ) • ExteriorAlgebra.map
      (-Complex.I • LinearMap.id) (ExteriorAlgebra.ι ℂ (Pi.single (Fin.last 0) 1))) rfl ?_
    rw [ExteriorAlgebra.map_apply_ι, LinearMap.smul_apply, map_smul, smul_smul, inv_inv]
    exact (congrArg (· • _) ((mul_neg _ _).trans (neg_eq_iff_eq_neg.2 Complex.I_mul_I))).trans
      (one_smul ℂ _)

/-- The half turn of the cylinder as an isometry. -/
def halfTurnIsometry :
    EuclideanFamily.Isometry (.id _) (cylinderFamily V 0) (cylinderFamily V 0) where
  map := halfTurn V
  proj_comp := cylinderProj_comp_halfTurn
  isometricAt := by
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ y hy hy'
    exact isometricAt_halfTurn a b hy hy'

/-- The half turn changes the sign of the function `z - z̄`. -/
theorem restrict_halfTurn_sub (a b : ℝ) {W : Opens (joinOpens (cylinderOpens V))}
    (h₁ : W ≤ (branchChart V 0 a).domain)
    (h₂ : W ≤ ((branchChart V 0 b).pullback (halfTurn V)).domain) :
    (planeDomain 0 (cylinderOpens V)).restrict h₂
        (((branchChart V 0 b).pullback (halfTurn V)).coords.z -
          ((branchChart V 0 b).pullback (halfTurn V)).coords.zbar) =
      -(planeDomain 0 (cylinderOpens V)).restrict h₁
        ((branchChart V 0 a).coords.z - (branchChart V 0 a).coords.zbar) := by
  refine Subtype.ext (funext fun x => ?_)
  have hx := (mem_openImage x).1
  refine Eq.trans (b := ExteriorAlgebra.map _ (algebraMap ℂ _ (branch b
      (splitPlane p (halfTurn V ⟨x.1, hx⟩).1).2)) - ExteriorAlgebra.map _ (algebraMap ℂ _
        (starRingEnd ℂ (branch b (splitPlane p (halfTurn V ⟨x.1, hx⟩).1).2)))) rfl ?_
  rw [AlgHom.commutes, AlgHom.commutes, branch_sub_conj _ _ (halfTurn V ⟨x.1, hx⟩).2.2,
    show height (splitPlane p (halfTurn V ⟨x.1, hx⟩).1).2 = -height (splitPlane p x.1).2 from
      height_halfTurn ⟨x.1, hx⟩, mul_neg, Complex.ofReal_neg, neg_mul, map_neg]
  exact congrArg _ (branch_sub_conj _ a hx.2).symm

/-- The half turn preserves the morphisms that pull the functions `z - z̄` back to zero. -/
theorem isAxial_halfTurn_comp {T : CSManifold.{0}} {f : Hom T (planeDomain 0 (cylinderOpens V))}
    (hf : (cylinderFamily V 0).IsAxial f) : (cylinderFamily V 0).IsAxial ((halfTurn V).comp f) := by
  rintro _ ⟨b, rfl⟩
  refine eq_of_locally_eq fun t ht => ?_
  obtain ⟨a, ha⟩ := exists_branchChart V 0 (f t)
  let W := (branchChart V 0 a).domain ⊓ ((branchChart V 0 b).pullback (halfTurn V)).domain
  refine ⟨Opens.comap f.toContinuousMap W, fun x hx => hx.2, ⟨ha, ht⟩, ?_⟩
  have e := congrArg (f.pullback W) (restrict_halfTurn_sub a b (W := W) inf_le_left inf_le_right)
  rw [map_neg, f.pullback_restrict, f.pullback_restrict] at e
  refine (congrArg (fun a => (T.restrict _).toAlgHom ((f.pullback _).toAlgHom a)) (map_sub
    ((halfTurn V).pullback _).toAlgHom (branchChart V 0 b).coords.z _)).trans ?_
  refine e.trans ((congrArg (fun a => -(T.restrict _).toAlgHom a) (hf _ ⟨a, rfl⟩)).trans ?_)
  exact (congrArg Neg.neg (map_zero (T.restrict _).toAlgHom)).trans
    (neg_zero.trans (map_zero (T.restrict _).toAlgHom).symm)

end FurtherTheory.SuperCylinder

end
