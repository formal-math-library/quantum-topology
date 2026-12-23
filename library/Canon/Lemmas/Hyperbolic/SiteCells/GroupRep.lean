/-
The linear action of a Kleinian group and orbits of vectors under it.
-/
import Canon.Lemmas.Hyperbolic.SiteCells.HalfSpace
import Canon.Lemmas.Hyperbolic.SiteCells.Equivariant
import Canon.Lemmas.Hyperbolic.OrbitDistance

/-!
# The linear action of a Kleinian group

A group of orientation preserving isometries of hyperbolic space acts linearly on the future cone.
If it acts freely and a family of vectors has an orbit that is a system of sites, it acts on that
system.

## Main results

* `Hyperbolic.CompleteStructure.linearAction`, `linearAction_ofPoint`
* `Hyperbolic.SiteCells.Orbit`, `Hyperbolic.CompleteStructure.siteAction`
-/

noncomputable section

open Set
open scoped MatrixGroups

namespace Hyperbolic

namespace SiteCells

/-- The orbit of a family of vectors under a representation. -/
def Orbit {G κ : Type*} [Group G] (rep : Representation ℝ G Space) (base : κ → Space) : Type :=
  {v : Space // ∃ g k, rep g (base k) = v}

namespace Orbit

variable {G κ : Type*} [Group G] {rep : Representation ℝ G Space} {base : κ → Space}

/-- The vector of a point of an orbit. -/
def vec (a : Orbit rep base) : Space := a.1

/-- A point of an orbit is determined by its vector. -/
theorem vec_injective : Function.Injective (vec : Orbit rep base → Space) := Subtype.val_injective

/-- The point of the orbit of a member of the family under an element. -/
def of (g : G) (k : κ) : Orbit rep base := ⟨rep g (base k), g, k, rfl⟩

/-- Every point of an orbit comes from a member of the family. -/
theorem exists_of_eq (a : Orbit rep base) : ∃ g k, of g k = a := by
  obtain ⟨g, k, h⟩ := a.2
  exact ⟨g, k, vec_injective h⟩

/-- The action on an orbit. -/
instance : MulAction G (Orbit rep base) where
  smul g a := ⟨rep g a.vec, by
    obtain ⟨g', k, h⟩ := a.2
    exact ⟨g * g', k, by rw [map_mul, Module.End.mul_apply, h]; rfl⟩⟩
  one_smul a := vec_injective (show rep 1 a.vec = a.vec by rw [map_one, Module.End.one_apply])
  mul_smul g g' a := vec_injective (show rep (g * g') a.vec = rep g (rep g' a.vec) by
    rw [map_mul, Module.End.mul_apply])

/-- The vector of a translate. -/
@[simp]
theorem vec_smul (g : G) (a : Orbit rep base) : (g • a).vec = rep g a.vec := rfl

end Orbit

/-- The point of the upper half-space on the ray of a vector of the open cone. -/
def rayPoint (x : Space) (hx : x ∈ future) : UpperHalfSpace :=
  (exists_ofPoint_eq (smul_mem_future (inv_pos.2 (Real.sqrt_pos.2 hx.2)) hx)
    (by rw [quad_smul, inv_pow, Real.sq_sqrt hx.2.le, inv_mul_cancel₀ hx.2.ne'])).choose

/-- A vector of the open cone is a multiple of the vector of its point. -/
theorem smul_ofPoint_rayPoint {x : Space} (hx : x ∈ future) :
    √(quad x) • ofPoint (rayPoint x hx) = x := by
  rw [rayPoint, (exists_ofPoint_eq (smul_mem_future (inv_pos.2 (Real.sqrt_pos.2 hx.2)) hx)
    (by rw [quad_smul, inv_pow, Real.sq_sqrt hx.2.le, inv_mul_cancel₀ hx.2.ne'])).choose_spec,
    smul_smul, mul_inv_cancel₀ (Real.sqrt_pos.2 hx.2).ne', one_smul]

/-- The point of a ray depends continuously on the vector. -/
theorem continuous_rayPoint : Continuous fun x : future => rayPoint x.1 x.2 := by
  have hc : Continuous fun x : future => (√(quad x.1))⁻¹ • x.1 :=
    ((Real.continuous_sqrt.comp (continuous_quad.comp continuous_subtype_val)).inv₀ fun x =>
      (Real.sqrt_pos.2 x.2.2).ne').smul continuous_subtype_val
  have he : ∀ x : future, ofPoint (rayPoint x.1 x.2) = (√(quad x.1))⁻¹ • x.1 := fun x => by
    rw [eq_inv_smul_iff₀ (Real.sqrt_pos.2 x.2.2).ne', smul_ofPoint_rayPoint]
  refine continuous_induced_rng.2 ?_
  have hb : ∀ x : future, 0 < ((√(quad x.1))⁻¹ • x.1).2.1 := fun x =>
    snd_pos_of_mem_future (smul_mem_future (inv_pos.2 (Real.sqrt_pos.2 x.2.2)) x.2)
  have h : Continuous fun x : future =>
      ((((√(quad x.1))⁻¹ • x.1).2.2 / (((√(quad x.1))⁻¹ • x.1).2.1 : ℂ) : ℂ),
        1 / ((√(quad x.1))⁻¹ • x.1).2.1) :=
    ((continuous_snd.comp (continuous_snd.comp hc)).div₀
      (Complex.continuous_ofReal.comp (continuous_fst.comp (continuous_snd.comp hc)))
      fun x => Complex.ofReal_ne_zero.2 (hb x).ne').prodMk
      (continuous_const.div₀ (continuous_fst.comp (continuous_snd.comp hc)) fun x => (hb x).ne')
  refine h.congr fun x => ?_
  rw [← he x]
  have ht := (rayPoint x.1 x.2).t_pos
  refine Prod.ext ?_ ?_
  · show (rayPoint x.1 x.2).z / ((rayPoint x.1 x.2).t : ℂ) /
      ((1 / (rayPoint x.1 x.2).t : ℝ) : ℂ) = (rayPoint x.1 x.2).z
    have : ((rayPoint x.1 x.2).t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht.ne'
    push_cast
    field_simp
  · exact one_div_one_div _

end SiteCells

namespace CompleteStructure

open SiteCells

variable {X : Type*} [TopologicalSpace X] (S : CompleteStructure X)
  (hΓ : S.Γ ≤ orientationPreserving)

/-- The linear action of the group on the future cone. -/
def linearAction : Representation ℝ S.Γ Space where
  toFun γ := congruence (MonoidHom.mem_range.1 (hΓ γ.2)).choose
  map_one' := by
    rw [congruence_eq_of_moebius_eq (g' := 1)
      ((MonoidHom.mem_range.1 (hΓ (1 : S.Γ).2)).choose_spec.trans (map_one moebius).symm),
      map_one]
  map_mul' γ δ := by
    rw [← map_mul congruence]
    refine congruence_eq_of_moebius_eq ?_
    rw [map_mul, (MonoidHom.mem_range.1 (hΓ γ.2)).choose_spec,
      (MonoidHom.mem_range.1 (hΓ δ.2)).choose_spec,
      (MonoidHom.mem_range.1 (hΓ (γ * δ).2)).choose_spec, Subgroup.coe_mul]

/-- The action moves the vectors of points as the group moves the points. -/
theorem linearAction_ofPoint (γ : S.Γ) (p : UpperHalfSpace) :
    S.linearAction hΓ γ (ofPoint p) = ofPoint ((γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) p) := by
  show congruence _ _ = _
  rw [congruence_ofPoint]
  exact congrArg ofPoint (DFunLike.congr_fun (MonoidHom.mem_range.1 (hΓ γ.2)).choose_spec p)

/-- The action preserves the polar form. -/
theorem polar_linearAction (γ : S.Γ) (x y : Space) :
    polar (S.linearAction hΓ γ x) (S.linearAction hΓ γ y) = polar x y :=
  polar_congruence _ x y

/-- The value at a translated point of a translated vector. -/
theorem polar_linearAction_ofPoint (γ : S.Γ) (v : Space) (p : UpperHalfSpace) :
    polar (S.linearAction hΓ γ v) (ofPoint ((γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) p)) =
      polar v (ofPoint p) := by
  rw [← S.linearAction_ofPoint hΓ, S.polar_linearAction]

/-- The ray of a moved vector gives the moved point. -/
theorem linearAction_eq_smul_ofPoint (γ : S.Γ) {x : Space} (hx : x ∈ future) :
    S.linearAction hΓ γ x =
      √(quad x) • ofPoint ((γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) (rayPoint x hx)) := by
  conv_lhs => rw [← smul_ofPoint_rayPoint hx]
  rw [map_smul, S.linearAction_ofPoint]

/-- The action is free on the open cone. -/
theorem eq_one_of_linearAction_eq (γ : S.Γ) (x : Space) (hx : x ∈ future)
    (h : S.linearAction hΓ γ x = x) : γ = 1 := by
  rw [S.linearAction_eq_smul_ofPoint hΓ γ hx] at h
  conv_rhs at h => rw [← smul_ofPoint_rayPoint hx]
  exact Subtype.ext (S.free γ γ.2 _
    (ofPoint_injective (smul_right_injective Space (Real.sqrt_pos.2 hx.2).ne' h)))

/-- A system of sites on an orbit, cocompact through a compact set of points, is acted on by the
group. -/
def siteAction {κ : Type*} {base : κ → Space} (T : Sites (Orbit (S.linearAction hΓ) base))
    (hT : ∀ a, T.site a = a.vec) {K : Set UpperHalfSpace} (hK : IsCompact K)
    (hcov : ∀ p, 1 < (T.minimisers (ofPoint p)).card →
      ∃ γ ∈ S.Γ, γ p ∈ K) : T.Action S.Γ where
  rep := S.linearAction hΓ
  polar_rep := S.polar_linearAction hΓ
  rep_mem_future γ x hx := congruence_mem_future _ hx
  rep_site γ a := by rw [hT, hT, Orbit.vec_smul]
  free := S.eq_one_of_linearAction_eq hΓ
  core := ofPoint '' K
  isCompact_core := hK.image continuous_ofPoint
  core_subset := image_subset_iff.2 fun p _ => ofPoint_mem_future p
  exists_mem_core x hx h1 := by
    have hs := inv_pos.2 (Real.sqrt_pos.2 hx.2)
    rw [← smul_ofPoint_rayPoint hx,
      T.minimisers_smul (Real.sqrt_pos.2 hx.2) (ofPoint_mem_future _)] at h1
    obtain ⟨γ, hγ, hmem⟩ := hcov _ h1
    refine ⟨⟨γ, hγ⟩, (√(quad x))⁻¹, hs, γ (rayPoint x hx), hmem, ?_⟩
    rw [S.linearAction_eq_smul_ofPoint hΓ _ hx, smul_smul,
      inv_mul_cancel₀ (Real.sqrt_pos.2 hx.2).ne', one_smul]

end CompleteStructure

end Hyperbolic
