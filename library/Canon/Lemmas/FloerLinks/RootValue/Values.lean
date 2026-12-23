/-
Root values after a chain map made of foams of thickness one at the oriented resolutions.
-/
import Canon.Lemmas.FloerLinks.RootValue.Entries
import Canon.FoamCategories.Lasagna.MoveMaps

/-!
# Root values of chain maps

The ratio of the root value of a chain to the factor of its diagram is multiplied by the number of
a foam, when the part of a chain map between the oriented resolutions is that foam and either no
other part reaches the monochrome colouring, or the chain lives on it alone.

## Main definitions

* `FloerLinks.RootValue.rootRatio`: the root value in the factor of the diagram.

## Main results

* `FloerLinks.RootValue.toFun_apply`: a chain map is the sum of its components.
* `FloerLinks.RootValue.rootRatio_differential`: it vanishes on boundaries.
* `FloerLinks.RootValue.stateVector_foamMap_of_top`,
  `FloerLinks.RootValue.stateVector_foamMap_of_single`: the factor of one foam.
* `FloerLinks.RootValue.rootRatio_toFun_of_top`: exact for every chain when only the oriented
  part reaches the colouring.
* `FloerLinks.RootValue.rootRatio_toFun_of_single`: exact for a chain on the oriented
  resolution alone.
-/

namespace FloerLinks.RootValue

open GlFoam GlFoam.Triangulation FoamCat

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {N : ℕ} {D D' : DrawnDiagram} {d : ℤ}

/-- A chain map is the sum of its components. -/
theorem toFun_apply (f : GradedChainMap N D D' d) {i : ℤ} (x : D.Chain N ℤ i) {r' : D'.State}
    (h : D'.stateDegree r' = i) :
    f.toFun i x ⟨r', h⟩ = ∑ r : {r : D.State // D.stateDegree r = i}, f.component r.1 r' (x r) := by
  classical
  conv_lhs => rw [← Finset.univ_sum_single x, map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun r _ => ?_
  obtain ⟨r, hr⟩ := r
  subst hr
  rw [GradedChainMap.component, dif_pos h]
  simp only [LinearMap.comp_apply, LinearMap.proj_apply, LinearMap.single_apply]

/-- The monochrome colouring of the oriented resolution can be filled. -/
theorem isFillable_monochrome (hD : D.IsUncoloured) (a : Fin N) :
    FoamBetween.IsFillable (monochrome (Γ := D.resolution (orientedState D)) a) :=
  (D.hasIntegralSplitting_resolution N _).isFillable
    (isColouring_monochrome (thickness_orientedState hD) a)

variable (D) in
/-- The root value of a chain of degree zero in the factor of the diagram. -/
noncomputable def rootRatio (a : Fin N) :
    D.Chain N ℤ 0 →ₗ[SymPoly N ℤ] FractionRing (MvPolynomial (Fin N) ℤ) where
  toFun x := rootValue D a x * (rootGauge (D.resolution (orientedState D)) a)⁻¹
  map_add' x y := by rw [map_add, add_mul]
  map_smul' k x := by rw [map_smul, smul_mul_assoc, RingHom.id_apply]

/-- The definition. -/
theorem rootRatio_apply (a : Fin N) (x : D.Chain N ℤ 0) :
    rootRatio D a x = rootValue D a x * (rootGauge (D.resolution (orientedState D)) a)⁻¹ :=
  rfl

/-- The ratio vanishes on boundaries. -/
theorem rootRatio_differential (hD : D.IsUncoloured) (a : Fin N) (i : ℤ) (x : D.Chain N ℤ i) :
    rootRatio D a (D.differential N ℤ i 0 x) = 0 := by
  rw [rootRatio_apply, rootValue_differential hD, zero_mul]

variable {W : FoamBetween (D.resolution (orientedState D)) (D'.resolution (orientedState D'))}
 
  {f : GradedChainMap N D D' d}

/-- The entry of the oriented component, in the factors of the diagrams. -/
theorem entry_oriented (hD : D.IsUncoloured) (hD' : D'.IsUncoloured)
    (hW : ∀ g, W.thickness g = 1) (hr : ReachesEnds W) (a : Fin N) :
    FoamBetween.colourMatrix N W (monochrome a) (monochrome a) *
        (rootGauge (D'.resolution (orientedState D')) a)⁻¹ =
      (rootGauge (D.resolution (orientedState D)) a)⁻¹ * foamRoot W hW a := by
  have h := colourMatrix_monochrome (N := N) W hW hr (isFillable_monochrome hD a)
    (isFillable_monochrome hD' a)
  have n₀ := rootGauge_ne_zero (isFillable_monochrome (N := N) hD a)
  have n₁ := rootGauge_ne_zero (isFillable_monochrome (N := N) hD' a)
  field_simp
  linear_combination h

/-- **The foam alone.**  If every facet reaches the top, a foam multiplies the entry at the
monochrome colouring, in the factors of the diagrams, by its number. -/
theorem stateVector_foamMap_of_top (hD : D.IsUncoloured) (hD' : D'.IsUncoloured)
    (hW : ∀ g, W.thickness g = 1) (htop : ∀ g, ∃ e, W.toFoam.facet (W.topSide e).1 = g)
    (a : Fin N) (v : StateSpace N ℤ (D.resolution (orientedState D))) :
    stateVector N D' (orientedState D') (StateSpace.foamMap N ℤ W v) (monochrome a) *
        (rootGauge (D'.resolution (orientedState D')) a)⁻¹ =
      foamRoot W hW a * (stateVector N D (orientedState D) v (monochrome a) *
        (rootGauge (D.resolution (orientedState D)) a)⁻¹) := by
  classical
  rw [stateVector_foamMap, Matrix.vecMul, dotProduct, Finset.sum_eq_single (monochrome a)
    (fun γ _ hne => ?_) (by simp)]
  · linear_combination stateVector N D (orientedState D) v (monochrome a) *
      entry_oriented hD hD' hW (fun g => .inr (htop g)) a
  · refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun y hy => False.elim (hne ?_))
    obtain ⟨-, hb, ht⟩ := Finset.mem_filter.1 hy
    have : y = singleColouring hW a := Subtype.ext (funext fun g => by
      obtain ⟨e, rfl⟩ := htop g
      exact congrFun ht e)
    rw [← hb, this]
    rfl

/-- **The foam on one colouring.**  A foam multiplies the entry at the monochrome colouring of a
class that lives on that colouring alone by its number, in the factors of the diagrams. -/
theorem stateVector_foamMap_of_single (hD : D.IsUncoloured) (hD' : D'.IsUncoloured)
    (hW : ∀ g, W.thickness g = 1) (hr : ReachesEnds W) (a : Fin N)
    {v : StateSpace N ℤ (D.resolution (orientedState D))}
    (hv : ∀ γ, γ ≠ monochrome a → stateVector N D (orientedState D) v γ = 0) :
    stateVector N D' (orientedState D') (StateSpace.foamMap N ℤ W v) (monochrome a) *
        (rootGauge (D'.resolution (orientedState D')) a)⁻¹ =
      foamRoot W hW a * (stateVector N D (orientedState D) v (monochrome a) *
        (rootGauge (D.resolution (orientedState D)) a)⁻¹) := by
  classical
  rw [stateVector_foamMap, Matrix.vecMul, dotProduct, Finset.sum_eq_single (monochrome a)
    (fun γ _ hne => by rw [hv γ hne, zero_mul]) (by simp)]
  linear_combination stateVector N D (orientedState D) v (monochrome a) *
    entry_oriented hD hD' hW hr a

variable {w : FractionRing (MvPolynomial (Fin N) ℤ)}

/-- **Exact for every chain.**  If no other resolution reaches the monochrome colouring and the
part between the oriented resolutions multiplies the entry there by `w`, so does the map the
ratio. -/
theorem rootRatio_toFun_of_top (a : Fin N)
    (hzero : ∀ r, D.stateDegree r = 0 → r ≠ orientedState D → ∀ v,
      stateVector N D' (orientedState D') (f.component r (orientedState D') v) (monochrome a) = 0)
    (hcomp : ∀ v,
      stateVector N D' (orientedState D') (f.component (orientedState D) (orientedState D') v)
          (monochrome a) * (rootGauge (D'.resolution (orientedState D')) a)⁻¹ =
        w * (stateVector N D (orientedState D) v (monochrome a) *
          (rootGauge (D.resolution (orientedState D)) a)⁻¹)) (x : D.Chain N ℤ 0) :
    rootRatio D' a (f.toFun 0 x) = w * rootRatio D a x := by
  classical
  rw [rootRatio_apply, rootValue_apply, toFun_apply, map_sum, Finset.sum_apply,
    Finset.sum_eq_single ⟨orientedState D, stateDegree_orientedState D⟩
      (fun r _ hne => hzero r.1 r.2 (fun e => hne (Subtype.ext e)) _) (by simp),
    hcomp, rootRatio_apply, rootValue_apply]

/-- **Exact for one chain on the oriented resolution alone.** -/
theorem rootRatio_toFun_of_single (a : Fin N) {x : D.Chain N ℤ 0}
    (hx : ∀ r : {r : D.State // D.stateDegree r = 0}, r.1 ≠ orientedState D → x r = 0)
    (hcomp :
      stateVector N D' (orientedState D') (f.component (orientedState D) (orientedState D')
          (x ⟨orientedState D, stateDegree_orientedState D⟩))
          (monochrome a) * (rootGauge (D'.resolution (orientedState D')) a)⁻¹ =
        w * (stateVector N D (orientedState D) (x ⟨orientedState D, stateDegree_orientedState D⟩)
          (monochrome a) * (rootGauge (D.resolution (orientedState D)) a)⁻¹)) :
    rootRatio D' a (f.toFun 0 x) = w * rootRatio D a x := by
  classical
  rw [rootRatio_apply, rootValue_apply, toFun_apply, map_sum, Finset.sum_apply,
    Finset.sum_eq_single ⟨orientedState D, stateDegree_orientedState D⟩
      (fun r _ hne => by rw [hx r fun e => hne (Subtype.ext e), map_zero, map_zero]; rfl)
      (by simp),
    hcomp, rootRatio_apply, rootValue_apply]

end FloerLinks.RootValue
