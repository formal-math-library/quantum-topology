import Canon.DefectTQFT.Bord.Points
import Canon.DefectTQFT.TrivialRT
import Canon.Lemmas.DefectTQFT.TrivialRT.Decorate.Existence
import Canon.Lemmas.DefectTQFT.TrivialRT.Gauge.Expansion

/-!
# Points whose label is zero for their sign

## Main results

* `DefectTQFT.stateOf_eq_zero`: the ball around such a point has the state zero.
-/

open CategoryTheory FurtherTheory

universe u

noncomputable section

namespace DefectTQFT

variable {k : Type u} [Field k]

/-- The state sum of a complex is zero when the label of one of its points is zero for the sign of
the point. -/
theorem Decoration.stateSumMap_eq_zero {K : StratifiedComplex (trivialRTLabel k) 0}
    {M N : StratifiedComplex (trivialRTLabel k) 1} {fi fo : ℕ → ℕ} {μ : ObjectMarking M}
    {ν : ObjectMarking N} (d : Decoration K fi fo μ ν) (z : PointVertex K)
    (hz : z.1.2.element (K.orient {z.1.1}) = 0) : d.stateSumMap = 0 := by
  have := Fintype.ofFinite (PointVertex K)
  have hw (x) : ∏ᶠ z : PointVertex K, d.1.pointWeight x z = 0 := by
    rw [finprod_eq_prod_of_fintype]
    exact Finset.prod_eq_zero (Finset.mem_univ z) (by simp [GraphChoices.pointWeight, hz])
  have h (a : ObjectColouring M) (b : ObjectColouring N) : d.1.stateSum fi fo a b = 0 := by
    simp [GraphChoices.stateSum, hw]
  refine LinearMap.ext fun g => funext fun b => ?_
  exact (finsum_congr fun a => by rw [h, zero_mul]).trans finsum_zero

/-- The ball around a point whose label is zero for its sign has the state zero. -/
theorem stateOf_eq_zero {Z : DefectObj (_root_.trivialRTData k) ⥤ ModuleCat.{u} k} [Z.Braided]
    (hZ : Prebordism.IsTrivialRTTheory Z) {X : DefectObj (_root_.trivialRTData k)}
    {B : DefectBordism (DefectObj.empty (_root_.trivialRTData k)) X} {p : PointLabel k} {s : ℤˣ}
    (hB : FurtherTheory.IsPointBall B p s) (hp : p.element s = 0) : stateOf Z B = 0 := by
  obtain ⟨ι, hinj, -, hmap, -⟩ := hZ
  obtain ⟨a, -, ha, hs, -⟩ := hB
  obtain ⟨μ⟩ := nonempty_objectMarking (DefectObj.empty (_root_.trivialRTData k))
  obtain ⟨ν⟩ := nonempty_objectMarking X
  obtain ⟨d⟩ := nonempty_decoration B.isDecorated μ ν
  exact hinj X ν ((hmap _ X μ ν B d _).trans ((LinearMap.congr_fun (d.stateSumMap_eq_zero
    ⟨(a, p), ha⟩ ((congrArg p.element hs).trans hp)) _).trans (map_zero _).symm))

end DefectTQFT
