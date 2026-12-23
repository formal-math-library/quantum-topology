/-
Cocycles that are trivial on a loop.
-/
import Canon.Lemmas.FundamentalGroup.CircleMapDegree
import Canon.Lemmas.FundamentalGroup.CocycleHom
import Canon.Lemmas.FundamentalGroup.CocyclePotential

/-!
# Potentials along loops

A cocycle that is trivial on a loop has a potential along it, as the fundamental group of the circle
is cyclic.

## Main result

* `VanKampen.IsCocycleOn.exists_isPotentialAlong_circle`: the potential.
-/

open Set

namespace VanKampen

variable {X H : Type*} [TopologicalSpace X] [Group H] {Φ : ∀ a b : X, Path a b → H}

/-- **A cocycle that is trivial on a loop** has a potential along it. -/
theorem IsCocycleOn.exists_isPotentialAlong_circle (hΦ : IsCocycleOn univ Φ) {c : C(Circle, X)}
    (h : Φ _ _ (FundamentalGroup.circleLoop c) = 1) : ∃ t, IsPotentialAlong Φ c t := by
  let Ψ (a b : Circle) (p : Path a b) : H := Φ _ _ (p.map c.continuous)
  have hΨ {a b e : Circle} (p : Path a b) (q : Path b e) :
      Ψ _ _ (p.trans q) = Ψ _ _ p * Ψ _ _ q := hΦ.map_trans c (fun _ => mem_univ _) p q
  obtain ⟨F, hF⟩ := exists_monoidHom_of_mul Ψ hΨ
    (fun p q hpq => hΦ.eq_of_homotopic (hpq.map c)) 1
  obtain ⟨ι, hι, hι1⟩ : ∃ ι : FundamentalGroup Circle 1,
      Circle.fundamentalGroupEquiv 1 ι = Multiplicative.ofAdd 1 ∧ F ι = 1 :=
    ⟨FundamentalGroup.circleClass (.id Circle), Circle.fundamentalGroupEquiv_circleClass_id,
      (hF _).trans (inv_eq_one.2 h)⟩
  have hι' (g : FundamentalGroup Circle 1) :
      g = ι ^ Multiplicative.toAdd (Circle.fundamentalGroupEquiv 1 g) :=
    (Circle.fundamentalGroupEquiv 1).injective (by
      rw [map_zpow, hι, ← ofAdd_zsmul, smul_eq_mul, mul_one, ofAdd_toAdd])
  -- loops at the base point
  have h1 (l : Path (1 : Circle) 1) : Ψ _ _ l = 1 := by
    rw [← inv_eq_one, ← hF, hι' (FundamentalGroup.fromPath _), map_zpow, hι1, one_zpow]
  refine hΦ.exists_isPotentialAlong fun k => ?_
  let q : Path 1 (k 1) := PathConnectedSpace.somePath _ _
  have h2 := h1 (q.trans ((FundamentalGroup.circleLoop k).trans q.symm))
  have h3 := h1 (q.trans q.symm)
  rw [hΨ, hΨ] at h2
  rw [hΨ] at h3
  rw [← h3, mul_right_inj, mul_eq_right] at h2
  exact h2

end VanKampen
