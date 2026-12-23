/-
The winding cochain of a map to the circle and its class.
-/
import Canon.Lemmas.GordonLitherland.Branched.CupNormalisationWinding
import Canon.Manifold.Period

/-!
# Winding cochains and winding homomorphisms

The winding cochain of a continuous map `Φ : X → ℝ / p` is a cocycle which represents the class of
`Φ` in `H¹(X; ℤ) = Hom(H₁(X), ℤ)`: a homomorphism is the winding homomorphism of the corresponding
map to the unit circle exactly when it has the values of the cochain on all loops.

## Main results

* `Published3.Links.WindingCochain.windingCochain_eq`: the value of the cochain on a loop is the
  winding number.
* `Published3.Links.WindingCochain.isWindingHom_iff`: the winding homomorphism is the one given by
  the cochain.
-/

open AlgebraicTopology SingularSimplex

namespace Published3.Links.WindingCochain

variable {X : Type} [TopologicalSpace X] {p : ℝ} {Φ : X → AddCircle p} {s : AddCircle p → ℝ}

/-- The value of the winding cochain on a loop is the change of a lift, in multiples of the
period. -/
theorem windingCochain_eq (hp : 0 < p) (hs : ∀ c, (s c : AddCircle p) = c) (hΦ : Continuous Φ)
    (σ : C(stdSimplex ℝ (Fin 2), X)) (θ : C(stdSimplex ℝ (Fin 2), ℝ))
    (hσ : σ (stdSimplex.vertex 0) = σ (stdSimplex.vertex 1))
    (hθ : ∀ t, ((p * θ t : ℝ) : AddCircle p) = Φ (σ t)) :
    (AddCircle.windingCochain Φ s (ofMap σ) : ℝ) =
      θ (stdSimplex.vertex 1) - θ (stdSimplex.vertex 0) := by
  have hmap : toMap (ofMap σ) = σ := toMap_ofMap σ
  have h := AddCircle.mul_windingCochain_ofPath hp.ne' hs (D := Set.univ) hΦ.continuousOn
    (edgePath (ofMap σ)) fun _ => Set.mem_univ _
  have e : s (Φ (toMap (ofMap σ) (stdSimplex.vertex 1))) -
      s (Φ (toMap (ofMap σ) (stdSimplex.vertex 0))) = 0 := by rw [hmap, hσ, sub_self]
  let ψ : ℝ → ℝ := fun t =>
    p * θ (stdSimplexHomeomorphUnitInterval.symm (Set.projIcc 0 1 zero_le_one t))
  have hψ : Continuous ψ := continuous_const.mul (θ.continuous.comp
    (stdSimplexHomeomorphUnitInterval.symm.continuous.comp continuous_projIcc))
  have hlift := AddCircle.liftIncrease_eq (a := 0) (b := 1) (c := 0)
    (Φ := fun t => Φ ((edgePath (ofMap σ)).extend t)) hψ.continuousOn fun t _ => by
      rw [add_zero, hθ, ← hmap]
      rfl
  rw [ofPath_edgePath, e, sub_zero, hlift] at h
  have h0 : ψ 0 = p * θ (stdSimplex.vertex 0) := by
    simp only [ψ]
    rw [Set.projIcc_left]
    exact congrArg (p * θ ·) (stdSimplexHomeomorphUnitInterval.symm_apply_eq.2
      stdSimplexHomeomorphUnitInterval_zero.symm)
  have h1 : ψ 1 = p * θ (stdSimplex.vertex 1) := by
    simp only [ψ]
    rw [Set.projIcc_right]
    exact congrArg (p * θ ·) (stdSimplexHomeomorphUnitInterval.symm_apply_eq.2
      stdSimplexHomeomorphUnitInterval_one.symm)
  rw [h0, h1, ← mul_sub] at h
  exact mul_left_cancel₀ hp.ne' h

/-- **The class of a map to the circle**: a homomorphism is the winding homomorphism of a map to the
circle exactly when its values on loops are those of the winding cochain. -/
theorem isWindingHom_iff (hp : 0 < p) (hs : ∀ c, (s c : AddCircle p) = c) (hΦ : Continuous Φ)
    (α : (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X)) →+ ℤ) :
    IsWindingHom (fun x => (AddCircle.toCircle (Φ x) : ℂ)) α ↔
      ∀ σ : C(stdSimplex ℝ (Fin 2), X), σ (stdSimplex.vertex 0) = σ (stdSimplex.vertex 1) →
        α (cycleClass ℤ (singularChainComplexB ℤ X) 1 (singularChainComplexB.ofSimplex ℤ 1 σ)) =
          AddCircle.windingCochain Φ s (ofMap σ) := by
  have hp' : (p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hp.ne'
  have hexp : ∀ (x : X) (t : ℝ), (AddCircle.toCircle (Φ x) : ℂ) =
      Complex.exp (2 * Real.pi * t * Complex.I) ↔ ((p * t : ℝ) : AddCircle p) = Φ x := fun x t => by
    have e : Complex.exp (2 * Real.pi * t * Complex.I) =
        (AddCircle.toCircle ((p * t : ℝ) : AddCircle p) : ℂ) := by
      rw [AddCircle.toCircle_apply_mk, Circle.coe_exp]
      congr 2
      push_cast
      field_simp
    rw [e, Circle.coe_inj, (AddCircle.injective_toCircle hp.ne').eq_iff, eq_comm]
  constructor
  · rintro ⟨-, -, h⟩ σ hσ
    have : ContractibleSpace (stdSimplex ℝ (Fin 2)) :=
      (convex_stdSimplex ℝ (Fin 2)).contractibleSpace ⟨_, single_mem_stdSimplex ℝ 0⟩
    have : LocallyPathConnectedSpace (stdSimplex ℝ (Fin 2)) :=
      (convex_stdSimplex ℝ (Fin 2)).locallyPathConnectedSpace
    let f : C(stdSimplex ℝ (Fin 2), AddCircle p) := ⟨fun t => Φ (σ t), hΦ.comp σ.continuous⟩
    obtain ⟨e, he⟩ := QuotientAddGroup.mk_surjective (f (stdSimplex.vertex 0))
    obtain ⟨ψ, ⟨-, hψ⟩, -⟩ := (AddCircle.isCoveringMap_coe p).existsUnique_continuousMap_lifts f
      (stdSimplex.vertex 0) e he
    let θ : C(stdSimplex ℝ (Fin 2), ℝ) := ⟨fun t => ψ t / p, ψ.continuous.div_const p⟩
    have hθ : ∀ t, ((p * θ t : ℝ) : AddCircle p) = Φ (σ t) := fun t => by
      rw [show p * θ t = ψ t from mul_div_cancel₀ _ hp.ne']
      exact congrFun hψ t
    have := (h σ θ hσ fun t => (hexp _ _).2 (hθ t)).trans
      (windingCochain_eq hp hs hΦ σ θ hσ hθ).symm
    exact_mod_cast this
  · refine fun h => ⟨continuous_subtype_val.comp (AddCircle.continuous_toCircle.comp hΦ),
      fun x => Circle.norm_coe _, fun σ θ hσ hθ => ?_⟩
    rw [h σ hσ]
    exact windingCochain_eq hp hs hΦ σ θ hσ fun t => (hexp _ _).1 (hθ t)

end Published3.Links.WindingCochain
