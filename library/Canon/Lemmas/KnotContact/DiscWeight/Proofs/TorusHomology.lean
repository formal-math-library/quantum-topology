/-
The first homology of the unit conormal lift of a knot.
-/
import Canon.Lemmas.KnotContact.DiscWeight.EndpointPaths
import Canon.Models.FirstHomology

/-!
# The first homology of the conormal lift

The unit conormal lift `Λ_K` of a knot is a torus, with the coordinates `(s, θ)` of a Seifert normal
field.  So `H₁(Λ_K; ℤ)` is free on the class `λ` of the longitude, which runs once along the knot
with the normal field, and the class `μ` of a meridian, which turns once about the knot in a fibre.
The class of a loop is read from the change of the coordinates along it.

## Main definitions

* `KnotContact.ConormalTorus.homeomorph`: the homeomorphism of the torus with the lift.
* `KnotContact.ConormalTorus.longitude`, `KnotContact.ConormalTorus.meridian`: the two loops.

## Main results

* `KnotContact.ConormalTorus.exists_basis`: their classes are a basis of `H₁(Λ_K; ℤ)`.
* `KnotContact.ConormalTorus.cls_eq_iff`: a loop has the class `a λ + b μ` exactly if the
  coordinates change by `2π a` and `2π b` along it.
-/

open Set Topology FirstHomology
open scoped unitInterval

noncomputable section

namespace KnotContact.ConormalTorus

variable {K : SpaceKnot} {N : ℝ → Space} (hN : IsSeifertNormal K N)

/-- The point of the lift with the coordinates `(s, θ)`. -/
def point (s θ : ℝ) : unitConormal K :=
  ⟨torusPoint K N s θ, torusPoint_mem hN s θ⟩

/-- It depends continuously on the coordinates. -/
theorem continuous_point : Continuous fun v : ℝ × ℝ => point hN v.1 v.2 := by
  have h := (ConeDisc.isAngleMap_torusPoint hN).continuous
  exact (h.comp (f := fun v : ℝ × ℝ => ![v.1, v.2]) (by fun_prop)).subtype_mk _

/-- The coordinates are angles. -/
theorem point_eq_iff {s θ s' θ' : ℝ} : point hN s θ = point hN s' θ' ↔
    Circle.exp s = Circle.exp s' ∧ Circle.exp θ = Circle.exp θ' := by
  have h := (ConeDisc.isAngleMap_torusPoint hN).eq_iff (v := ![s', θ']) (w := ![s, θ])
  rw [ConeDisc.mem_turnPairs, Fin.forall_fin_two] at h
  rw [point, point, Subtype.mk.injEq, eq_comm, Circle.exp_eq_exp, Circle.exp_eq_exp]
  refine h.trans (and_congr ?_ ?_) <;> exact exists_congr fun m => sub_eq_iff_eq_add'

/-- The lift is a torus. -/
def homeomorph : Torus ≃ₜ unitConormal K := by
  have ho := isLocalHomeomorph_circleExp.isOpenMap
  have hq : IsQuotientMap fun v : ℝ × ℝ => (Circle.exp v.1, Circle.exp v.2) :=
    (ho.prodMap ho).isQuotientMap (by fun_prop)
      (Circle.exp_surjective.prodMap Circle.exp_surjective)
  refine Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective
    (fun z => point hN (Winding.ang z.1) (Winding.ang z.2)) ⟨fun z w h => ?_, fun x => ?_⟩) ?_
  · simpa [Winding.exp_ang, Prod.ext_iff] using (point_eq_iff hN).1 h
  · obtain ⟨a, ha⟩ := exists_coord hN x
    exact ⟨(Circle.exp (a 0), Circle.exp (a 1)), ((point_eq_iff hN).2
      ⟨Winding.exp_ang _, Winding.exp_ang _⟩).trans (Subtype.ext ha)⟩
  · refine hq.continuous_iff.2 ((continuous_point hN).congr fun v => ?_)
    exact (point_eq_iff hN).2 ⟨(Winding.exp_ang _).symm, (Winding.exp_ang _).symm⟩

/-- The homeomorphism in coordinates. -/
theorem homeomorph_exp (s θ : ℝ) :
    homeomorph hN (Circle.exp s, Circle.exp θ) = point hN s θ :=
  (point_eq_iff hN).2 ⟨Winding.exp_ang _, Winding.exp_ang _⟩

/-- The *longitude*: the loop that runs once along the knot with the normal field. -/
def longitude : Path (point hN 0 0) (point hN 0 0) where
  toFun t := point hN (2 * Real.pi * t) 0
  continuous_toFun := (continuous_point hN).comp
    (f := fun t : I => (2 * Real.pi * (t : ℝ), (0 : ℝ))) (by fun_prop)
  source' := by simp
  target' := by simp [point_eq_iff]

/-- The *meridian*: the loop that turns once about the knot in a fibre. -/
def meridian : Path (point hN 0 0) (point hN 0 0) where
  toFun t := point hN 0 (2 * Real.pi * t)
  continuous_toFun := (continuous_point hN).comp
    (f := fun t : I => ((0 : ℝ), 2 * Real.pi * (t : ℝ))) (by fun_prop)
  source' := by simp
  target' := by simp [point_eq_iff]

/-- The homeomorphism on first homology sends the two standard loops of the torus to the longitude
and the meridian. -/
theorem map_cls_loops :
    H1map ℤ (homeomorph hN : C(Torus, unitConormal K)) (cls ℤ muLoop) = cls ℤ (longitude hN) ∧
    H1map ℤ (homeomorph hN : C(Torus, unitConormal K)) (cls ℤ lamLoop) = cls ℤ (meridian hN) := by
  constructor <;> refine H1map_cls' ℤ _ _ _ fun t => ?_
  · have := homeomorph_exp hN (2 * Real.pi * t) 0
    rwa [Circle.exp_zero] at this
  · have := homeomorph_exp hN 0 (2 * Real.pi * t)
    rwa [Circle.exp_zero] at this

/-- **Longitude and meridian form a basis** of the first homology of the lift. -/
theorem exists_basis : ∃ b : Module.Basis (Fin 2) ℤ (H1 ℤ (unitConormal K)),
    b 0 = cls ℤ (longitude hN) ∧ b 1 = cls ℤ (meridian hN) := by
  have h := map_cls_loops hN
  rw [H1map_cls, H1map_cls] at h
  exact ⟨basisOf ℤ (homeomorph hN), (basisOf_zero ℤ _).trans h.1, (basisOf_one ℤ _).trans h.2⟩

/-- Where the coordinates change by whole turns along a loop, these are the coordinates of its
class. -/
theorem cls_eq_of_changesBy {x : unitConormal K} {γ : Path x x} {A : Fin 2 → ℤ}
    (h : ChangesBy N γ fun l => 2 * Real.pi * A l) :
    cls ℤ γ = A 0 • cls ℤ (longitude hN) + A 1 • cls ℤ (meridian hN) := by
  obtain ⟨a, ha, hA⟩ := h
  let e := homeomorph hN
  let δ : Path (e.symm x) (e.symm x) := γ.map e.symm.continuous
  have hδ (t : I) : δ t = (Circle.exp (a t 0), Circle.exp (a t 1)) :=
    e.symm_apply_eq.2 ((Subtype.ext (ha t)).symm.trans (homeomorph_exp hN _ _).symm)
  have hdeg (p : C(Torus, Circle)) (l : Fin 2) (hp : ∀ t, p (δ t) = Circle.exp (a t l)) :
      degAlong ℤ p (cls ℤ δ) = Int.cast (A l) := by
    refine (circleEquiv_apply ℤ _).trans ?_
    rw [H1map_cls, circleDeg_cls]
    refine congrArg _ (Winding.wn_eq _ (ℓ := fun t => a t l) (by fun_prop)
      (fun t => (hp t).symm) ?_)
    have := congrFun hA l
    simp only [Pi.sub_apply] at this
    rw [this]
    ring
  have h1 := hdeg pr1 0 fun t => congrArg Prod.fst (hδ t)
  have h2 := hdeg pr2 1 fun t => congrArg Prod.snd (hδ t)
  have h3 := deg_decomp ℤ (cls ℤ δ)
  rw [deg1, deg2, h1, h2, Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul] at h3
  rw [← (map_cls_loops hN).1, ← (map_cls_loops hN).2, ← map_zsmul, ← map_zsmul, ← map_add, h3]
  exact (H1map_cls' ℤ _ _ _ fun t => e.apply_symm_apply _).symm

/-- A class has one pair of coordinates. -/
theorem eq_of_cls_eq {A B : Fin 2 → ℤ}
    (h : A 0 • cls ℤ (longitude hN) + A 1 • cls ℤ (meridian hN) =
      B 0 • cls ℤ (longitude hN) + B 1 • cls ℤ (meridian hN)) : A = B := by
  obtain ⟨b, h0, h1⟩ := exists_basis hN
  rw [← h0, ← h1] at h
  have key (l : Fin 2) := congrFun (congrArg DFunLike.coe (congrArg b.repr h)) l
  exact funext (Fin.forall_fin_two.2 ⟨by simpa using key 0, by simpa using key 1⟩)

/-- **The class of a loop** is `a λ + b μ` exactly if the coordinates change by `2π a` and `2π b`
along it. -/
theorem cls_eq_iff {x : unitConormal K} {γ : Path x x} {A : Fin 2 → ℤ} :
    cls ℤ γ = A 0 • cls ℤ (longitude hN) + A 1 • cls ℤ (meridian hN) ↔
      ChangesBy N γ fun l => 2 * Real.pi * A l := by
  refine ⟨fun h => ?_, cls_eq_of_changesBy hN⟩
  obtain ⟨v, hv⟩ := exists_changesBy hN γ
  obtain ⟨a, ha, rfl⟩ := id hv
  obtain ⟨B, hB⟩ : ∃ B : Fin 2 → ℤ, (fun l => 2 * Real.pi * B l) = a 1 - a 0 := by
    have := (ConeDisc.isAngleMap_torusPoint hN).eq_iff.1
      ((ha 0).trans (by rw [γ.source, ← γ.target]; exact (ha 1).symm))
    choose B hB using ConeDisc.mem_turnPairs.1 this
    exact ⟨B, funext fun l => by rw [hB, mul_comm]⟩
  rw [eq_of_cls_eq hN (h.symm.trans (cls_eq_of_changesBy hN (hB ▸ hv))), hB]
  exact hv

end KnotContact.ConormalTorus
