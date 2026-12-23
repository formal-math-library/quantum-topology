/-
The number of generators of the diagrams of the three-sphere and of the lens spaces `L(p, 1)`.
-/
import Canon.Lemmas.FurtherTheory.LensDegree.Diagrams

/-!
# The generators of the diagrams of the lens spaces

The circles `y = 0` and `y = -p x + π / 2` of the torus of two angles meet in `p` points, so the
diagram of `L(p, 1)` of genus one has `p` generators.  That of the three-sphere has one.

## Main results

* `FloerTheory.HatBoundary.natCard_generator_lensDiagram`: the diagram of `L(p, 1)`.
* `FloerTheory.HatBoundary.natCard_generator_sphereDiagram`: the diagram of the three-sphere.
-/

open Set HeegaardFloer FloerAnalysis FloerAnalysis.LensDiagram FloerAnalysis.FramedUnknot
open FloerAnalysis.TorusCircles
open scoped Manifold ContDiff Real

namespace FloerTheory.HatBoundary

/-- A point of the circle has `p` roots of order `p`. -/
theorem ncard_pow_eq {p : ℕ} (hp : 0 < p) (c : Circle) : {u : Circle | u ^ p = c}.ncard = p := by
  have : NeZero p := ⟨hp.ne'⟩
  obtain ⟨u, rfl⟩ : ∃ u : Circle, u ^ p = c := by
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective c
    exact ⟨Circle.exp (θ / p), by
      rw [← Circle.exp_natCast_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hp.ne')]⟩
  have h : {v : Circle | v ^ p = u ^ p} =
      range fun ζ : rootsOfUnity p Circle => ((ζ : Circleˣ) : Circle) * u := by
    ext v
    refine ⟨fun hv => ⟨⟨toUnits (v / u), ?_⟩, div_mul_cancel v u⟩, ?_⟩
    · rw [mem_rootsOfUnity', val_toUnits_apply, div_pow, show v ^ p = u ^ p from hv, div_self']
    · rintro ⟨ζ, rfl⟩
      exact (mul_pow _ _ _).trans (by rw [(mem_rootsOfUnity' p _).1 ζ.2, one_mul])
  rw [h, ← image_univ, ncard_image_of_injective _ fun ζ ξ e =>
    Subtype.ext (Units.ext (mul_right_cancel e)), ncard_univ,
    HasEnoughRootsOfUnity.natCard_rootsOfUnity]

/-- The generators of two circles are counted by their common points. -/
theorem natCard_inter_torus {a b : Fin 1 → Set AngleTorus} :
    Nat.card ↥(torus a ∩ torus b) = (a 0 ∩ b 0).ncard := by
  rw [Nat.card_coe_set_eq, ← ncard_image_of_injective (a 0 ∩ b 0)
    (f := fun q => SymmetricProductSpace.mk fun _ : Fin 1 => q)
    fun q q' hq => congrFun (TorusModel.mk_injective hq) 0]
  congr 1
  ext x
  constructor
  · rintro ⟨⟨p, hp, rfl⟩, r, hr, he⟩
    obtain rfl := TorusModel.mk_injective he
    exact ⟨r 0, ⟨hp 0, hr 0⟩, congrArg SymmetricProductSpace.mk
      (funext fun i => congrArg r (Subsingleton.elim 0 i))⟩
  · rintro ⟨q, hq, rfl⟩
    exact ⟨⟨_, fun k => Subsingleton.elim 0 k ▸ hq.1, rfl⟩,
      ⟨_, fun k => Subsingleton.elim 0 k ▸ hq.2, rfl⟩⟩

/-- The circles `y = 0` and `y = -p x + π / 2` meet in `p` points. -/
theorem ncard_inter_curveA_curveC {p : ℕ} (hp : 0 < p) :
    (range (curveA 0) ∩ range (curveC (-p) 0)).ncard = p := by
  have h : range (curveA 0) ∩ range (curveC (-p) 0) =
      (fun u => AngleTorus.mk u 1) '' {u | u ^ p = Circle.exp (π / 2)} := by
    ext q
    constructor
    · intro hq
      have e : q = AngleTorus.mk q.1 1 := Prod.ext rfl (mem_range_meridianCurve.1 hq.1)
      rw [e, mem_inter_curveA_curveC, zpow_neg, zpow_natCast, mul_inv_eq_one] at hq
      exact ⟨_, hq.symm, e.symm⟩
    · rintro ⟨u, hu, rfl⟩
      rw [mem_inter_curveA_curveC, zpow_neg, zpow_natCast, mul_inv_eq_one]
      exact hu.symm
  exact (congrArg ncard h).trans ((ncard_image_of_injective _ fun u v h =>
    congrArg Prod.fst h).trans (ncard_pow_eq hp _))

section Lens

attribute [local instance] Manifold3.finrank_real_complexPlane_eq_three_add_one

/-- **The diagram of `L(p, 1)` has `p` generators.** -/
theorem natCard_generator_lensDiagram {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {p : ℕ}
    {f : Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 → M} {o : Manifold.Orientation (𝓡 3) M}
    (h : Manifold3.IsLensSpaceProjection (𝓡 3) p 1 f) (hp : 0 < p)
    (ho : (Manifold.sphereOrientation 3).Preserves o (f ∘ Manifold3.coordSphere.symm)) :
    Nat.card (lensDiagram h hp ho).Generator = p :=
  natCard_inter_torus.trans (ncard_inter_curveA_curveC hp)

end Lens

/-- The diagram of the three-sphere has one generator. -/
theorem natCard_generator_sphereDiagram : Nat.card sphereDiagram.Generator = 1 := by
  refine natCard_inter_torus.trans (ncard_eq_one.2 ⟨AngleTorus.mk 1 1, ?_⟩)
  ext q
  exact (and_congr (mem_range_meridianCurve (i := 0)) (mem_range_longitudeCurve (i := 0))).trans
    ⟨fun h => Prod.ext h.2 h.1, fun h => h ▸ ⟨rfl, rfl⟩⟩

end FloerTheory.HatBoundary
