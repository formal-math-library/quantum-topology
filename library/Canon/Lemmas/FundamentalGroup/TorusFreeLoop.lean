/-
Free loops on the torus: the conjugacy class of a loop is its pair of degrees.
-/
import Canon.Lemmas.FundamentalGroup.CircleFreeLoop
import Canon.Lemmas.FundamentalGroup.Product
import Canon.Lemmas.Topology.TorusLoop
import Canon.Lemmas.Torus.CircleCurve

/-!
# Free loops on the torus

The fundamental group of the torus `Circle × Circle` is `ℤ²`: an element is determined by the
winding numbers of its two projections.  A free loop `γ` on the torus has a class
`Torus.loopClass γ` in `ℤ²`.

* `Torus.representsLoop_iff`: an element of the fundamental group of the torus represents the
  free loop `γ` exactly when its two winding numbers are the two entries of the class of `γ`.
* `Torus.loopClass_slopeMap`: the loop `z ↦ (z ^ p, z ^ q)` has class `(p, q)`.
* `Torus.not_nullhomotopic_slopeMap`: it is not null-homotopic unless `p = q = 0`.
-/

open Topology

namespace Torus

/-- An element of the fundamental group of the torus is determined by the winding numbers of
its two projections. -/
theorem eq_of_winding_eq {x₀ : Circle × Circle} {g g' : FundamentalGroup (Circle × Circle) x₀}
    (h1 : Circle.fundamentalGroupEquiv x₀.1 (FundamentalGroup.map ContinuousMap.fst x₀ g) =
      Circle.fundamentalGroupEquiv x₀.1 (FundamentalGroup.map ContinuousMap.fst x₀ g'))
    (h2 : Circle.fundamentalGroupEquiv x₀.2 (FundamentalGroup.map ContinuousMap.snd x₀ g) =
      Circle.fundamentalGroupEquiv x₀.2 (FundamentalGroup.map ContinuousMap.snd x₀ g')) :
    g = g' := by
  obtain ⟨a, b⟩ := x₀
  apply (FundamentalGroup.prodMulEquiv a b).injective
  refine Prod.ext ?_ ?_
  · exact (Circle.fundamentalGroupEquiv a).injective h1
  · exact (Circle.fundamentalGroupEquiv b).injective h2

/-- On the torus, the elements of the fundamental group representing a free loop `γ` are those
whose winding numbers around the two circle factors are the two entries of the class of `γ`. -/
theorem representsLoop_iff (γ : C(Circle, Circle × Circle)) {x₀ : Circle × Circle}
    (g : FundamentalGroup (Circle × Circle) x₀) :
    FundamentalGroup.RepresentsLoop g γ ↔
      Circle.fundamentalGroupEquiv x₀.1 (FundamentalGroup.map ContinuousMap.fst x₀ g) =
          Multiplicative.ofAdd (loopClass γ 0) ∧
        Circle.fundamentalGroupEquiv x₀.2 (FundamentalGroup.map ContinuousMap.snd x₀ g) =
          Multiplicative.ofAdd (loopClass γ 1) := by
  have key : ∀ g' : FundamentalGroup (Circle × Circle) x₀, FundamentalGroup.RepresentsLoop g' γ →
      Circle.fundamentalGroupEquiv x₀.1 (FundamentalGroup.map ContinuousMap.fst x₀ g') =
          Multiplicative.ofAdd (loopClass γ 0) ∧
        Circle.fundamentalGroupEquiv x₀.2 (FundamentalGroup.map ContinuousMap.snd x₀ g') =
          Multiplicative.ofAdd (loopClass γ 1) := fun g' h =>
    ⟨(Circle.representsLoop_iff _ _).1 (h.map ContinuousMap.fst),
      (Circle.representsLoop_iff _ _).1 (h.map ContinuousMap.snd)⟩
  refine ⟨key g, fun h => ?_⟩
  obtain ⟨g', hg'⟩ := FundamentalGroup.exists_representsLoop x₀ γ
  have h' := key g' hg'
  rw [eq_of_winding_eq (h.1.trans h'.1.symm) (h.2.trans h'.2.symm)]
  exact hg'

/-- The loop `z ↦ (z ^ p, z ^ q)` on the torus has class `(p, q)`. -/
theorem loopClass_slopeMap (p q : ℤ) :
    loopClass ⟨fun z : Circle => (z ^ p, z ^ q), continuous_slopeMap p q⟩ = ![p, q] := by
  have h1 : ContinuousMap.fst.comp
      (⟨fun z : Circle => (z ^ p, z ^ q), continuous_slopeMap p q⟩ : C(Circle, Circle × Circle)) =
      ⟨fun z : Circle => z ^ p, continuous_zpow p⟩ := rfl
  have h2 : ContinuousMap.snd.comp
      (⟨fun z : Circle => (z ^ p, z ^ q), continuous_slopeMap p q⟩ : C(Circle, Circle × Circle)) =
      ⟨fun z : Circle => z ^ q, continuous_zpow q⟩ := rfl
  unfold loopClass
  rw [h1, h2, Circle.degree_zpow, Circle.degree_zpow]

/-- The loop `z ↦ (z ^ p, z ^ q)` on the torus is not null-homotopic unless `p = q = 0`. -/
theorem not_nullhomotopic_slopeMap {p q : ℤ} (h : p ≠ 0 ∨ q ≠ 0) :
    ¬ (⟨fun z : Circle => (z ^ p, z ^ q), continuous_slopeMap p q⟩ :
      C(Circle, Circle × Circle)).Nullhomotopic := by
  rw [← loopClass_eq_zero_iff, loopClass_slopeMap]
  intro h0
  have h1 : p = 0 := by simpa using congrFun h0 0
  have h2 : q = 0 := by simpa using congrFun h0 1
  tauto

/-- Every element of the fundamental group of the torus has winding numbers around the two
circle factors. -/
theorem exists_winding {x₀ : Circle × Circle} (g : FundamentalGroup (Circle × Circle) x₀) :
    ∃ p q : ℤ,
      Circle.fundamentalGroupEquiv x₀.1 (FundamentalGroup.map ContinuousMap.fst x₀ g) =
        Multiplicative.ofAdd p ∧
      Circle.fundamentalGroupEquiv x₀.2 (FundamentalGroup.map ContinuousMap.snd x₀ g) =
        Multiplicative.ofAdd q :=
  ⟨_, _, (ofAdd_toAdd _).symm, (ofAdd_toAdd _).symm⟩

/-- Every pair of integers is the pair of winding numbers of an element of the fundamental group
of the torus. -/
theorem exists_winding_eq (x₀ : Circle × Circle) (a b : ℤ) :
    ∃ s : FundamentalGroup (Circle × Circle) x₀,
      Circle.fundamentalGroupEquiv x₀.1 (FundamentalGroup.map ContinuousMap.fst x₀ s) =
        Multiplicative.ofAdd a ∧
      Circle.fundamentalGroupEquiv x₀.2 (FundamentalGroup.map ContinuousMap.snd x₀ s) =
        Multiplicative.ofAdd b := by
  obtain ⟨x, y⟩ := x₀
  refine ⟨(FundamentalGroup.prodMulEquiv x y).symm
    ((Circle.fundamentalGroupEquiv x).symm (Multiplicative.ofAdd a),
      (Circle.fundamentalGroupEquiv y).symm (Multiplicative.ofAdd b)), ?_, ?_⟩
  · have : FundamentalGroup.map ContinuousMap.fst (x, y)
        ((FundamentalGroup.prodMulEquiv x y).symm
          ((Circle.fundamentalGroupEquiv x).symm (Multiplicative.ofAdd a),
            (Circle.fundamentalGroupEquiv y).symm (Multiplicative.ofAdd b))) =
        (Circle.fundamentalGroupEquiv x).symm (Multiplicative.ofAdd a) :=
      congrArg Prod.fst ((FundamentalGroup.prodMulEquiv x y).apply_symm_apply _)
    rw [this, MulEquiv.apply_symm_apply]
  · have : FundamentalGroup.map ContinuousMap.snd (x, y)
        ((FundamentalGroup.prodMulEquiv x y).symm
          ((Circle.fundamentalGroupEquiv x).symm (Multiplicative.ofAdd a),
            (Circle.fundamentalGroupEquiv y).symm (Multiplicative.ofAdd b))) =
        (Circle.fundamentalGroupEquiv y).symm (Multiplicative.ofAdd b) :=
      congrArg Prod.snd ((FundamentalGroup.prodMulEquiv x y).apply_symm_apply _)
    rw [this, MulEquiv.apply_symm_apply]

/-- The winding numbers of the `k`-th power of an element of the fundamental group of the torus
are `k` times the winding numbers of the element. -/
theorem winding_pow {x₀ : Circle × Circle} (g : FundamentalGroup (Circle × Circle) x₀)
    {p q : ℤ}
    (hp : Circle.fundamentalGroupEquiv x₀.1 (FundamentalGroup.map ContinuousMap.fst x₀ g) =
      Multiplicative.ofAdd p)
    (hq : Circle.fundamentalGroupEquiv x₀.2 (FundamentalGroup.map ContinuousMap.snd x₀ g) =
      Multiplicative.ofAdd q) (k : ℕ) :
    Circle.fundamentalGroupEquiv x₀.1 (FundamentalGroup.map ContinuousMap.fst x₀ (g ^ k)) =
        Multiplicative.ofAdd ((k : ℤ) * p) ∧
      Circle.fundamentalGroupEquiv x₀.2 (FundamentalGroup.map ContinuousMap.snd x₀ (g ^ k)) =
        Multiplicative.ofAdd ((k : ℤ) * q) := by
  constructor
  · have h1 : FundamentalGroup.map ContinuousMap.fst x₀ (g ^ k) =
        FundamentalGroup.map ContinuousMap.fst x₀ g ^ k := map_pow _ _ _
    have h2 : Circle.fundamentalGroupEquiv x₀.1
        ((FundamentalGroup.map ContinuousMap.fst x₀ g : FundamentalGroup Circle x₀.1) ^ k) =
        Circle.fundamentalGroupEquiv x₀.1 (FundamentalGroup.map ContinuousMap.fst x₀ g) ^ k :=
      map_pow _ _ _
    refine (congrArg (Circle.fundamentalGroupEquiv x₀.1) h1).trans (h2.trans ?_)
    rw [hp, ← ofAdd_nsmul, nsmul_eq_mul]
  · have h1 : FundamentalGroup.map ContinuousMap.snd x₀ (g ^ k) =
        FundamentalGroup.map ContinuousMap.snd x₀ g ^ k := map_pow _ _ _
    have h2 : Circle.fundamentalGroupEquiv x₀.2
        ((FundamentalGroup.map ContinuousMap.snd x₀ g : FundamentalGroup Circle x₀.2) ^ k) =
        Circle.fundamentalGroupEquiv x₀.2 (FundamentalGroup.map ContinuousMap.snd x₀ g) ^ k :=
      map_pow _ _ _
    refine (congrArg (Circle.fundamentalGroupEquiv x₀.2) h1).trans (h2.trans ?_)
    rw [hq, ← ofAdd_nsmul, nsmul_eq_mul]

end Torus
