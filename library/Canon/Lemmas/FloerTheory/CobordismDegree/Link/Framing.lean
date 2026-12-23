/-
The longitude of a component of a framed link and a circle that cobounds an annulus with it.
-/
import Canon.Lemmas.FloerTheory.CobordismDegree.Link.Values
import Canon.Lemmas.HeegaardFloer.AdmissibleCongr
import Canon.Lemmas.Topology.AnnulusCore
import Canon.Lemmas.Topology.LowSpheres

/-!
# Longitudes and framing circles

An annulus in the exterior of a framed link with one end on the longitude of a component gives a
homotopy from the longitude to the circle at its other end, run in one of the two directions.  So a
closed one-cochain of the exterior has the same value on both circles up to sign.

## Main results

* `FloerTheory.CobordismDegree.exists_homotopic_of_annulus`: the two ends of an annulus.
* `FloerTheory.CobordismDegree.IsLinkBordism.exists_longitude_homotopy`: the homotopy.
* `FloerTheory.CobordismDegree.IsLinkBordism.map_longitude_eq`: the values of closed cochains.
-/

open Set Metric Topology AlgebraicTopology FundamentalGroup SingularCochain SingularSimplex
open FloerTheory.NegativeDefinite.TraceSquare
open scoped Manifold ContDiff

noncomputable section

namespace FloerTheory.CobordismDegree

/-- The power map of the circle. -/
abbrev circlePow (z : ℤ) : C(Circle, Circle) := ⟨fun u => u ^ z, continuous_zpow z⟩

/-- **The circle at one end of an annulus** is homotopic to that at the other end, run in one of the
two directions. -/
theorem exists_homotopic_of_annulus {X : Type} [TopologicalSpace X] [T2Space X]
    {A : C(unitInterval × Circle, X)} (hA : Function.Injective A) {γ δ : C(Circle, X)}
    (hγ : Function.Injective γ) (hδ : Function.Injective δ)
    (h0 : range (fun u => A (0, u)) = range γ) (h1 : range (fun u => A (1, u)) = range δ) :
    ∃ z : ℤ, (z = 1 ∨ z = -1) ∧ γ.Homotopic (δ.comp (circlePow z)) := by
  have hAs : ∀ s, IsEmbedding fun u : Circle => A (s, u) := fun s =>
    ((A.continuous.comp (by fun_prop)).isClosedEmbedding fun u v h =>
      congrArg Prod.snd (hA h)).isEmbedding
  obtain ⟨θ, hθ⟩ := HeegaardFloer.exists_homeomorph_of_range_eq (hAs 0)
    (γ.continuous.isClosedEmbedding hγ).isEmbedding h0.symm
  obtain ⟨η, hη⟩ := HeegaardFloer.exists_homeomorph_of_range_eq
    (δ.continuous.isClosedEmbedding hδ).isEmbedding (hAs 1) h1
  refine ⟨Circle.degree (θ.trans η : C(Circle, Circle)), Circle.degree_homeomorph _, ?_⟩
  have h2 : γ.Homotopic (δ.comp (θ.trans η : C(Circle, Circle))) :=
    ⟨⟨⟨fun p => A (p.1, θ p.2), by fun_prop⟩, hθ, fun u => (hη (θ u)).symm⟩⟩
  exact h2.trans (.comp (.refl δ) (Circle.homotopic_of_degree_eq (Circle.degree_zpow _).symm))

variable {M N : BordismB.ClosedOrientedManifold 3} {W : BordismB M N} {n : ℕ}
  {S : Fin n → Manifold.FramedSphere.Embedding M.orientation 1 2}
  {c : M.carrier × unitInterval → W.carrier} {h : Fin n → Plane × Plane → W.carrier}

namespace IsLinkBordism

/-- **The longitude of a component** is homotopic to the other end of an annulus off the tubes. -/
theorem exists_longitude_homotopy (hS : IsLinkBordism S W c h) {U : Set M.carrier}
    {A : Fin n × unitInterval × Circle → M.carrier} (hA : Continuous A)
    (hAi : Function.Injective A)
    (hAU : ∀ q, A q ∈ U ∧ ∀ a p, (S a).toFun p = A q → ‖(p.2 : Plane)‖ = 1) {a : Fin n}
    (h0 : range (fun u => A (a, 0, u)) =
      (S a).toFun '' {p | (p.2 : Plane) = EuclideanSpace.single 0 1})
    {δ : C(Circle, M.carrier)} (hδ : Function.Injective δ)
    (h1 : range (fun u => A (a, 1, u)) = range δ) :
    ∃ z : ℤ, (z = 1 ∨ z = -1) ∧ ∃ F : C(unitInterval × Circle, ↥(U ∩ linkExterior S)),
      (∀ t : ℝ, (F (0, Circle.exp (2 * Real.pi * t)) : M.carrier) = hS.longitude a t) ∧
        ∀ u, (F (1, u) : M.carrier) = δ (u ^ z) := by
  have hmem : ∀ q, A q ∈ U ∩ linkExterior S := fun q => ⟨(hAU q).1, fun hq => by
    obtain ⟨b, p, hp, hpq⟩ := mem_iUnion.1 hq
    exact (ne_of_lt hp) ((hAU q).2 b p hpq)⟩
  have hv : unitVector = EuclideanSpace.single 0 1 := circlePoint_zero.trans <| by
    ext i
    fin_cases i <;> simp
  let v₀ : closedBall (0 : Plane) 1 := ⟨unitVector, circlePoint_mem_closedBall 0⟩
  have hr : range (fun u => A (a, 0, u)) =
      range fun u : Circle => (S a).toFun (Circle.homeomorphSphere u, v₀) := by
    rw [h0]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨⟨u, v⟩, hp, rfl⟩
      exact ⟨Circle.homeomorphSphere.symm u, by
        simp only [Homeomorph.apply_symm_apply]
        rw [show v₀ = v from Subtype.ext (hv.trans hp.symm)]⟩
    · rintro _ ⟨u, rfl⟩
      exact ⟨_, hv, rfl⟩
  let A' : C(unitInterval × Circle, ↥(U ∩ linkExterior S)) :=
    ⟨fun p => ⟨A (a, p), hmem _⟩, (hA.comp (by fun_prop)).subtype_mk _⟩
  have hmem' : ∀ {γ : Circle → M.carrier} {s}, range (fun u => A (a, s, u)) = range γ →
      ∀ u, γ u ∈ U ∩ linkExterior S := fun hγ u => by
    obtain ⟨w, hw⟩ := hγ.ge (mem_range_self u)
    exact hw ▸ hmem _
  let γ' : C(Circle, ↥(U ∩ linkExterior S)) :=
    ⟨fun u => ⟨(S a).toFun (Circle.homeomorphSphere u, v₀), hmem' hr u⟩,
      ((continuous_framedCircle (S a)).comp
        (Circle.homeomorphSphere.continuous.prodMk continuous_const)).subtype_mk _⟩
  let δ' : C(Circle, ↥(U ∩ linkExterior S)) := ⟨fun u => ⟨δ u, hmem' h1 u⟩, by fun_prop⟩
  have hrange : ∀ {γ : Circle → M.carrier} {s : unitInterval} (hγ : range (fun u => A (a, s, u)) =
      range γ), range (fun u => A' (s, u)) = range fun u =>
        (⟨γ u, hmem' hγ u⟩ : ↥(U ∩ linkExterior S)) := fun hγ => by
    refine Subtype.val_injective.image_injective ?_
    rw [← range_comp, ← range_comp]
    exact hγ
  obtain ⟨z, hz, ⟨F⟩⟩ := exists_homotopic_of_annulus (A := A')
    (fun p q hpq => congrArg Prod.snd (hAi (congrArg Subtype.val hpq))) (γ := γ') (δ := δ')
    (fun u w huw => Circle.homeomorphSphere.injective
      (congrArg Prod.fst ((S a).injective' (congrArg Subtype.val huw))))
    (fun u w huw => hδ (congrArg Subtype.val huw)) (hrange hr) (hrange h1)
  refine ⟨z, hz, F.toContinuousMap, fun t => ?_, fun u => ?_⟩
  · refine (congrArg Subtype.val (F.map_zero_left _)).trans ?_
    refine congrArg (S a).toFun (Prod.ext (Subtype.ext ?_) rfl)
    rw [coe_circlePoint]
    ext i
    fin_cases i
    · exact (Circle.homeomorphSphere_apply_zero _).trans
        ((congrArg Complex.re (Circle.coe_exp _)).trans (Complex.exp_ofReal_mul_I_re _))
    · exact (Circle.homeomorphSphere_apply_one _).trans
        ((congrArg Complex.im (Circle.coe_exp _)).trans (Complex.exp_ofReal_mul_I_im _))
  · exact congrArg Subtype.val (F.map_one_left u)

/-- **The values of a closed cochain** on the longitude and on a circle homotopic to it agree up to
sign. -/
theorem map_longitude_eq (hS : IsLinkBordism S W c h) {U : Set M.carrier} {a : Fin n}
    {F : C(unitInterval × Circle, ↥(U ∩ linkExterior S))}
    (h0 : ∀ t : ℝ, (F (0, Circle.exp (2 * Real.pi * t)) : M.carrier) = hS.longitude a t)
    {δ : C(Circle, ↥(linkExterior S))} {z : ℤ} (hz : z = 1 ∨ z = -1)
    (h1 : ∀ u, (F (1, u) : M.carrier) = δ (u ^ z)) {A : Type} [AddCommGroup A]
    {f : singularCochain ↥(linkExterior S) A 1} (hf : f ∈ oneCocycles ↥(linkExterior S) A) :
    f (seg (hS.longitude a) 0 1) = z • f (ofPath (circleLoop δ)) := by
  let K : C(ℝ × ℝ, ↥(linkExterior S)) :=
    ⟨fun p => ⟨F (clampI p.1, Circle.exp (2 * Real.pi * p.2)), (F _).2.2⟩, by fun_prop⟩
  have hK := map_seg_eq_of_homotopy hf K fun s _ => by simp [K]
  have hK0 : ∀ t : ℝ, K (0, t) = hS.longitude a t := fun t => Subtype.ext <| by
    rw [← h0, ← clampI_zero]
    rfl
  have hK1 : ∀ t : ℝ, K (1, t) = δ (Circle.exp (2 * Real.pi * t) ^ z) := fun t => Subtype.ext <| by
    rw [← h1, ← clampI_one]
    rfl
  have e0 : seg K (0, 0) (0, 1) = seg (hS.longitude a) 0 1 := seg_congr fun s _ => by
    simp [hK0]
  rw [← e0, hK]
  rcases hz with rfl | rfl
  · rw [one_smul, seg_eq_ofPath K _ _ (circleLoop δ) fun t => by simp [hK1, circleLoop]]
  · rw [neg_one_smul, ← map_ofPath_symm hf, seg_eq_ofPath K _ _ (circleLoop δ).symm fun t => ?_]
    have ht : (1 - (t : ℝ)) • ((1 : ℝ), (0 : ℝ)) + (t : ℝ) • ((1 : ℝ), (1 : ℝ)) = (1, (t : ℝ)) := by
      simp
    rw [ht, hK1]
    refine congrArg δ (Eq.trans ?_ (congrArg Circle.exp
      (show 2 * Real.pi * (1 - (t : ℝ)) = _ from rfl)))
    rw [zpow_neg_one, ← Circle.exp_neg, mul_sub, mul_one, sub_eq_neg_add, Circle.exp_add_two_pi]

end IsLinkBordism

end FloerTheory.CobordismDegree
