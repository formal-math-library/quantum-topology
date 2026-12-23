/-
Elements of the fundamental group as classes of closed curves through the base point.
-/
import Canon.Lemmas.FundamentalGroup.FreeLoopHomotopy

/-!
# Free loops and the fundamental group: closed curves through the base point

The relation `FundamentalGroup.RepresentsLoop g γ` between an element `g` of `π₁(X, x₀)` and a
closed curve `γ : C(Circle, X)` is expressed here through free homotopy of closed curves, that is,
homotopy of maps of the circle with no condition on a base point: `g` represents `γ` exactly when
`g` is the class of a closed curve through `x₀` that is freely homotopic to `γ`.

## Main results

* `FundamentalGroup.exists_circleMap`: every loop is the loop around a map of the circle.
* `FundamentalGroup.homotopic_of_square`: a continuous family of loops, with moving base point,
  gives a free homotopy of closed curves.
* `FundamentalGroup.homotopic_of_conj`: the closed curve running along a path, around a loop and
  back is freely homotopic to the loop.
* `FundamentalGroup.representsLoop_iff_exists_homotopic`: the characterisation of
  `RepresentsLoop` by free homotopy.
-/

open CategoryTheory Topology unitInterval

namespace FundamentalGroup

variable {X : Type*} [TopologicalSpace X]

/-- A continuous map of the unit square that takes the same values on the two sides `t = 0` and
`t = 1` descends to the cylinder along `(s, t) ↦ (s, exp (2πit))`. -/
theorem exists_cylinder_of_square (F : C(I × I, X)) (hF : ∀ s, F (s, 0) = F (s, 1)) :
    ∃ K : C(I × Circle, X), ∀ s t : I, K (s, Circle.exp (2 * Real.pi * t)) = F (s, t) := by
  have hfac : Function.FactorsThrough F squareToCylinder := by
    rintro ⟨s, t⟩ ⟨s', t'⟩ h
    have hs : s = s' := congrArg Prod.fst h
    have ht : Circle.exp (2 * Real.pi * t) = Circle.exp (2 * Real.pi * t') := congrArg Prod.snd h
    subst hs
    rcases eq_or_of_exp_eq ht with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact hF s
    · exact (hF s).symm
  exact ⟨isQuotientMap_squareToCylinder.lift F hfac, fun s t =>
    congrFun (congrArg DFunLike.coe (isQuotientMap_squareToCylinder.lift_comp F hfac)) (s, t)⟩

/-- A continuous family of loops `F (s, ·)`, whose base point `F (s, 0) = F (s, 1)` may move,
gives a free homotopy between the closed curves at `s = 0` and at `s = 1`. -/
theorem homotopic_of_square (F : C(I × I, X)) (hF : ∀ s, F (s, 0) = F (s, 1))
    {γ₀ γ₁ : C(Circle, X)} (h₀ : ∀ t : I, γ₀ (Circle.exp (2 * Real.pi * t)) = F (0, t))
    (h₁ : ∀ t : I, γ₁ (Circle.exp (2 * Real.pi * t)) = F (1, t)) : γ₀.Homotopic γ₁ := by
  obtain ⟨K, hK⟩ := exists_cylinder_of_square F hF
  refine ⟨{ toContinuousMap := K, map_zero_left := fun z => ?_, map_one_left := fun z => ?_ }⟩
  · obtain ⟨t, rfl⟩ := exists_unitInterval_exp_eq z
    rw [h₀]
    exact hK 0 t
  · obtain ⟨t, rfl⟩ := exists_unitInterval_exp_eq z
    rw [h₁]
    exact hK 1 t

/-- Every loop `p` is the loop around a map of the circle: the closed curve sending
`exp (2πit)` to `p t`. -/
theorem exists_circleMap {x : X} (p : Path x x) :
    ∃ ℓ : C(Circle, X), ∀ t : I, ℓ (Circle.exp (2 * Real.pi * t)) = p t := by
  obtain ⟨K, hK⟩ := exists_cylinder_of_square (p.toContinuousMap.comp ContinuousMap.snd)
    (fun s => by simp)
  exact ⟨K.comp (ContinuousMap.prodMk (ContinuousMap.const _ 0) (ContinuousMap.id _)),
    fun t => hK 0 t⟩

/-- Loops that are homotopic relative to their end points trace freely homotopic closed
curves. -/
theorem homotopic_of_path_homotopic {x : X} {p p' : Path x x} (h : p.Homotopic p')
    {γ γ' : C(Circle, X)} (hγ : ∀ t : I, γ (Circle.exp (2 * Real.pi * t)) = p t)
    (hγ' : ∀ t : I, γ' (Circle.exp (2 * Real.pi * t)) = p' t) : γ.Homotopic γ' := by
  obtain ⟨H⟩ := h
  refine homotopic_of_square H.toContinuousMap (fun s => ?_) (fun t => ?_) (fun t => ?_)
  · exact (H.source s).trans (H.target s).symm
  · rw [hγ]
    exact (H.apply_zero t).symm
  · rw [hγ']
    exact (H.apply_one t).symm

/-- The concatenation of paths depends only on the underlying functions. -/
theorem _root_.Path.trans_apply_congr {a b c a' b' c' : X} {γ₁ : Path a b} {γ₂ : Path b c} {γ₁' : Path a' b'}
    {γ₂' : Path b' c'} (h₁ : ∀ t, γ₁ t = γ₁' t) (h₂ : ∀ t, γ₂ t = γ₂' t) (t : I) :
    (γ₁.trans γ₂) t = (γ₁'.trans γ₂') t := by
  have ha : a = a' := by simpa using h₁ 0
  have hb : b = b' := by simpa using h₁ 1
  have hc : c = c' := by simpa using h₂ 1
  subst ha hb hc
  have e₁ : γ₁ = γ₁' := Path.ext (funext h₁)
  have e₂ : γ₂ = γ₂' := Path.ext (funext h₂)
  rw [e₁, e₂]

/-- The closed curve that runs along a path `q`, around a loop `c` based at the end of `q`, and
back along `q` is freely homotopic to the closed curve of `c`: the base point is pulled along
`q`. -/
theorem homotopic_of_conj {x y : X} (q : Path x y) (c : Path y y) {ℓ γ : C(Circle, X)}
    (hℓ : ∀ t : I, ℓ (Circle.exp (2 * Real.pi * t)) = (q.trans (c.trans q.symm)) t)
    (hγ : ∀ t : I, γ (Circle.exp (2 * Real.pi * t)) = c t) : ℓ.Homotopic γ := by
  -- the closed curve of the loop `c` with constant paths attached
  obtain ⟨ℓ₁, hℓ₁⟩ := exists_circleMap ((Path.refl y).trans (c.trans (Path.refl y).symm))
  have hB : ℓ₁.Homotopic γ := by
    refine homotopic_of_path_homotopic ?_ hℓ₁ hγ
    rw [Path.refl_symm]
    exact ⟨(Path.Homotopy.reflTrans (c.trans (Path.refl y))).trans
      (Path.Homotopy.transRefl c)⟩
  refine ContinuousMap.Homotopic.trans ?_ hB
  -- the family of loops running along the part of `q` after time `s`, around `c`, and back
  let c' : Path (q.extend 1) (q.extend 1) := c.cast q.extend_one q.extend_one
  let fam : ∀ s : I, Path (q.extend (min (s : ℝ) 1)) (q.extend (min (s : ℝ) 1)) := fun s =>
    (q.truncate s 1).trans (c'.trans (q.truncate s 1).symm)
  have h₁ : Continuous ↿(fun s : I => q.truncate s 1) :=
    q.truncate_continuous_family.comp
      (by fun_prop : Continuous fun x : I × I => ((x.1 : ℝ), (1 : ℝ), x.2))
  have hfam : Continuous ↿fam :=
    Path.trans_continuous_family _ h₁ _
      (Path.trans_continuous_family (fun _ => c') (c'.continuous.comp continuous_snd) _
        (Path.symm_continuous_family _ h₁))
  have e0 : ∀ t, q.truncate ((0 : I) : ℝ) 1 t = q t := by
    intro t
    rw [show ((0 : I) : ℝ) = 0 from rfl, Path.truncate_zero_one]
    rfl
  have e1 : ∀ t, q.truncate ((1 : I) : ℝ) 1 t = Path.refl y t := by
    intro t
    rw [show ((1 : I) : ℝ) = 1 from rfl, Path.truncate_one_one]
    rfl
  refine homotopic_of_square ⟨↿fam, hfam⟩ (fun s => ?_) (fun t => ?_) (fun t => ?_)
  · exact ((fam s).source).trans ((fam s).target).symm
  · rw [hℓ]
    refine (Path.trans_apply_congr e0 (Path.trans_apply_congr (fun _ => rfl) fun u => ?_) t).symm
    rw [Path.symm_apply, Path.symm_apply]
    exact e0 _
  · rw [hℓ₁]
    refine (Path.trans_apply_congr e1 (Path.trans_apply_congr (fun _ => rfl) fun u => ?_) t).symm
    rw [Path.symm_apply, Path.symm_apply]
    exact e1 _

/-- The element obtained from the class of the loop around `γ` by the change of base point along
a path `q` from `x₀` to `γ 1` represents `γ`: it is the class of the loop that runs along `q`,
around `γ` and back. -/
theorem representsLoop_symm_circleClass {x₀ : X} {γ : C(Circle, X)} (q : Path x₀ (γ 1)) :
    RepresentsLoop ((fundamentalGroupMulEquivOfPath q).symm (circleClass γ)) γ :=
  ⟨q, by rw [MulEquiv.apply_symm_apply]; rfl⟩

/-- An element `g` of the fundamental group represents the closed curve `γ` exactly when `g` is
the class of a loop `p` at the base point that, seen as a closed curve `ℓ`, is freely homotopic
to `γ`. -/
theorem representsLoop_iff_exists_homotopic {x₀ : X} {g : FundamentalGroup X x₀}
    {γ : C(Circle, X)} :
    RepresentsLoop g γ ↔ ∃ (p : Path x₀ x₀) (ℓ : C(Circle, X)),
      g = fromPath (Path.Homotopic.Quotient.mk p) ∧ (∀ t, p t = circleLoop ℓ t) ∧
        ℓ.Homotopic γ := by
  constructor
  · rintro ⟨q, hq⟩
    obtain ⟨ℓ, hℓ⟩ := exists_circleMap (q.trans ((circleLoop γ).trans q.symm))
    refine ⟨q.trans ((circleLoop γ).trans q.symm), ℓ, ?_, fun t => (hℓ t).symm,
      homotopic_of_conj q (circleLoop γ) hℓ fun t => rfl⟩
    apply (fundamentalGroupMulEquivOfPath q).injective
    rw [hq, fundamentalGroupMulEquivOfPath_eq_comp]
    have key : toArrow (fromPath (Path.Homotopic.Quotient.mk
        (q.trans ((circleLoop γ).trans q.symm)))) =
        FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk q) ≫
          toArrow (circleClass γ) ≫
          Groupoid.inv (FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk q)) := rfl
    rw [key]
    show toArrow (circleClass γ) = _
    simp
  · rintro ⟨p, ℓ, rfl, hp, hℓγ⟩
    exact (representsLoop_fromPath p ℓ fun t => (hp t).symm).of_homotopic hℓγ

end FundamentalGroup
