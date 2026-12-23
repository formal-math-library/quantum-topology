/-
Colourings are determined by their highest weight vectors; the invariant pairing of the dual
colours.
-/
import Canon.Lemmas.FloerLinks.Webster.TopFunctional
import Canon.QuantumGroup.LusztigRepDual

/-!
# The modules of the colours and their pairing

In a colouring for the data of the ribbon element the image of `q` has no finite order. So every
module of a colour is the Weyl module of Lusztig's integral form, two colourings are isomorphic by
exactly one map that keeps the highest weight vectors, and this map keeps their duals. The highest
weight vector of the dual has the dual weight and is killed by the `E_i`, so it extends to exactly
one invariant pairing of `V_μ*` with `V_μ`, which is non-degenerate on the side of `V_μ*`.

## Main results

* `KhovanovStudies.WebsterClasses.parameter_pow_ne_one`
* `KhovanovStudies.WebsterClasses.exists_colouringEquiv_of_pow_ne_one`
* `KhovanovStudies.WebsterClasses.exists_integralForm_equiv`
* `KhovanovStudies.WebsterClasses.existsUnique_colouringEquiv`
* `KhovanovStudies.WebsterClasses.dualVec_mem_weight`
* `KhovanovStudies.WebsterClasses.existsUnique_invariantPairing`
* `KhovanovStudies.WebsterClasses.injective_of_invariantPairing`
-/

universe u

open FoamCat.Webster KLR.CupCap QuantumGroup FloerLinks.Webster Module

open scoped LaurentPolynomial

noncomputable section

namespace KhovanovStudies.WebsterClasses

variable {I : Type u} [Fintype I] [DecidableEq I] {C : CartanDatum I} {hC : C.IsFiniteType}
  {hN : C.IsNormalized} {w : List I} {S : STData C hC hN w}

/-- The image of `q` in the data of the ribbon element has no finite order: `q = 1` and the
roots of unity are excluded. -/
theorem parameter_pow_ne_one (S : STData C hC hN w) {n : ℕ} (hn : n ≠ 0) : S.q ^ n ≠ 1 :=
  fun h => S.datum.pow_ne_one_of_qRoot_eq_T S.qRoot_eq n hn h

omit [DecidableEq I] in
/-- For every parameter of infinite order, in particular for every power `T^m` with `m ≠ 0`, the
modules of two colourings are isomorphic by a map that keeps the highest weight vectors and the
weight spaces: the parameter alone determines them. -/
theorem exists_colouringEquiv_of_pow_ne_one {q : ℤ[T;T⁻¹]ˣ} (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    (col col' : Colouring C hC hN q w) (μ : I → ℕ) :
    ∃ g : (col.obj μ).obj.V ≃ₗ[ℤ[T;T⁻¹]] (col'.obj μ).obj.V, g (col.vec μ) = col'.vec μ ∧
      (∀ a z, g ((col.obj μ).obj.ρ a z) = (col'.obj μ).obj.ρ a (g z)) ∧
      ∀ x z, z ∈ (col.obj μ).obj.weight x ↔ g z ∈ (col'.obj μ).obj.weight x := by
  let φ : ℤ[T;T⁻¹] →* FractionRing ℤ[T;T⁻¹] :=
    ((algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹]) : ℤ[T;T⁻¹] →+* FractionRing ℤ[T;T⁻¹]))
  have := (col.obj μ).property.1
  have := (col.obj μ).property.2
  have := (col'.obj μ).property.1
  have := (col'.obj μ).property.2
  refine exists_linearEquiv_of_highestWeight (qL := Units.map φ q) rfl (fun n hn h => hq n hn ?_)
    (n := μ) (fun _ => rfl) (col.vec_mem μ) (col'.vec_mem μ) (col.vec_ne_zero μ)
    (col'.vec_ne_zero μ) (fun i => col.E_vec μ i 1 one_ne_zero)
    (fun i => col'.E_vec μ i 1 one_ne_zero) (col.generated μ) (col'.generated μ)
  refine Units.map_injective (f := φ) (IsFractionRing.injective _ _) ?_
  rw [map_pow, map_one, h]

variable (col : Colouring C hC hN S.q w)

/-- The module of a colour is the Weyl module on a weight basis of Lusztig's integral form of
`V(μ)`, by a map that carries the highest weight vector along and makes the highest weight
vector of the dual the coordinate of the extremal vector of the lowest weight. -/
theorem exists_integralForm_equiv (col : Colouring C hC hN S.q w) (μ : I → ℕ) :
    ∃ (N : ℕ) (e : Basis (Fin N) (RatFunc ℚ) (IntegrableModule.RootForm C μ))
      (deg : Fin N → I →₀ ℕ) (top low : Fin N)
      (he : ∀ s, e s ∈ IntegrableModule.RootForm.weightSpace C μ (deg s))
      (hspan : Submodule.span (laurentSubalgebra ℤ ℚ) (Set.range e) =
        IntegrableModule.RootForm.integralForm C μ)
      (f : (col.obj μ).obj.V ≃ₗ[ℤ[T;T⁻¹]] (Fin N → ℤ[T;T⁻¹])),
      f (col.vec μ) = Pi.single top 1 ∧
      (∀ a z, f ((col.obj μ).obj.ρ a z) =
        weylRep (ReductiveDatum.simplyConnected C hC hN) μ (fun i => (μ i : ℤ)) (fun _ => rfl) e
          deg he hspan ℤ[T;T⁻¹] S.q a (f z)) ∧
      e top = IntegrableModule.RootForm.vector C μ ∧
      e low = IntegrableModule.RootForm.extremalVector C μ w.reverse ∧
      ∀ z, col.dualVec μ z = f z low := by
  obtain ⟨N, e, deg, top, low, he, hspan, htop, hlow⟩ := exists_weightBasis C μ hC S.longest
  obtain ⟨f, hfv, hfρ, -, -, hdual⟩ :=
    exists_linearEquiv_colouring S col μ e deg he hspan htop hlow
  exact ⟨N, e, deg, top, low, he, hspan, f, hfv, hfρ, htop, hlow, hdual⟩

/-- Two colourings differ by exactly one isomorphism that keeps the highest weight vectors, and
it keeps the highest weight vectors of the duals. -/
theorem existsUnique_colouringEquiv (col' : Colouring C hC hN S.q w) (μ : I → ℕ) :
    (∃! g : (col.obj μ).obj.V ≃ₗ[ℤ[T;T⁻¹]] (col'.obj μ).obj.V,
      g (col.vec μ) = col'.vec μ ∧
        ∀ a z, g ((col.obj μ).obj.ρ a z) = (col'.obj μ).obj.ρ a (g z)) ∧
    ∀ g : (col.obj μ).obj.V ≃ₗ[ℤ[T;T⁻¹]] (col'.obj μ).obj.V, g (col.vec μ) = col'.vec μ →
      (∀ a z, g ((col.obj μ).obj.ρ a z) = (col'.obj μ).obj.ρ a (g z)) →
      ∀ z, col'.dualVec μ (g z) = col.dualVec μ z := by
  obtain ⟨N, e, deg, top, low, he, hspan, htop, hlow⟩ := exists_weightBasis C μ hC S.longest
  obtain ⟨f, hfv, hfρ, -, -, hdual⟩ :=
    exists_linearEquiv_colouring S col μ e deg he hspan htop hlow
  obtain ⟨f', hfv', hfρ', -, -, hdual'⟩ :=
    exists_linearEquiv_colouring S col' μ e deg he hspan htop hlow
  have huniq : ∀ g : (col.obj μ).obj.V ≃ₗ[ℤ[T;T⁻¹]] (col'.obj μ).obj.V,
      g (col.vec μ) = col'.vec μ →
      (∀ a z, g ((col.obj μ).obj.ρ a z) = (col'.obj μ).obj.ρ a (g z)) → g = f.trans f'.symm := by
    intro g hgv hgρ
    refine LinearEquiv.ext fun z => f'.injective ?_
    obtain ⟨a, rfl⟩ := col.generated μ z
    simp only [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
    rw [hgρ, hfρ', hgv, hfv', hfρ, hfv]
  refine ⟨⟨f.trans f'.symm, ⟨?_, fun a z => f'.injective ?_⟩, fun g hg => huniq g hg.1 hg.2⟩,
    fun g hgv hgρ z => ?_⟩
  · refine f'.injective ?_
    rw [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply, hfv, hfv']
  · simp only [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
    rw [hfρ, hfρ', LinearEquiv.apply_symm_apply]
  · rw [huniq g hgv hgρ, hdual', hdual, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]

/-- The highest weight vector of the dual has the weight `μ* = -w₀ μ`. -/
theorem dualVec_mem_weight (μ : I → ℕ) :
    col.dualVec μ ∈ (col.obj μ).obj.dual.weight fun i => (dualWeight C w μ i : ℤ) :=
  fun y hy v hv => col.dualVec_eq_zero μ y (fun e => hy (e.trans rfl)) v hv

/-- Pairings of the module of the dual weight with that of a colour that commute with the action
and send the highest weight vectors to the highest weight vector of the dual are injective. -/
theorem injective_of_invariantPairing (μ : I → ℕ)
    (β : (col.obj (dualWeight C w μ)).obj.V →ₗ[ℤ[T;T⁻¹]] Dual ℤ[T;T⁻¹] (col.obj μ).obj.V)
    (hβv : β (col.vec (dualWeight C w μ)) = col.dualVec μ)
    (hβ : ∀ a u, β ((col.obj (dualWeight C w μ)).obj.ρ a u) =
      (col.obj μ).obj.dual.ρ a (β u)) :
    Function.Injective β := by
  let φ : ℤ[T;T⁻¹] →* FractionRing ℤ[T;T⁻¹] :=
    ((algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹]) : ℤ[T;T⁻¹] →+* FractionRing ℤ[T;T⁻¹]))
  have : Module.Free ℤ[T;T⁻¹] (col.obj μ).obj.dual.V :=
    inferInstanceAs (Module.Free ℤ[T;T⁻¹] (Dual ℤ[T;T⁻¹] (col.obj μ).obj.V))
  have : Module.Finite ℤ[T;T⁻¹] (col.obj μ).obj.dual.V :=
    inferInstanceAs (Module.Finite ℤ[T;T⁻¹] (Dual ℤ[T;T⁻¹] (col.obj μ).obj.V))
  have hdual0 : col.dualVec μ ≠ 0 := fun h =>
    one_ne_zero ((col.dualVec_lowVector μ).symm.trans (by rw [h, LinearMap.zero_apply]))
  refine LinearMap.ker_eq_bot.1 (LinearMap.ker_eq_bot'.2 fun u hu => ?_)
  obtain ⟨a, rfl⟩ := col.generated (dualWeight C w μ) u
  rw [hβ, hβv] at hu
  exact rho_apply_eq_zero_of_highestWeight
    (X := (col.obj μ).obj.dual) (Y := (col.obj (dualWeight C w μ)).obj)
    (qL := Units.map φ S.q) rfl
    (StandardForms.SkeinBaseChange.fractionRing_parameter_pow_ne_one S.datum S.qRoot_eq)
    (n := dualWeight C w μ) (fun _ => rfl) (dualVec_mem_weight col μ) (col.vec_mem _) hdual0
    (fun i => contragredient_E_dualVec S col μ i 1 one_ne_zero)
    (fun i => col.E_vec _ i 1 one_ne_zero) hu

/-- **The invariant pairing of `V_μ*` with `V_μ`.**  Exactly one map from the module of the dual
weight to the dual of that of a colour commutes with the action and sends the highest weight
vector to the highest weight vector of the dual; so the pairing is `1` on the highest weight
vector of `V_μ*` and the vector of the lowest weight of `V_μ`. -/
theorem existsUnique_invariantPairing (μ : I → ℕ) :
    ∃! β : (col.obj (dualWeight C w μ)).obj.V →ₗ[ℤ[T;T⁻¹]] Dual ℤ[T;T⁻¹] (col.obj μ).obj.V,
      β (col.vec (dualWeight C w μ)) = col.dualVec μ ∧
      ∀ a u, β ((col.obj (dualWeight C w μ)).obj.ρ a u) = (col.obj μ).obj.dual.ρ a (β u) := by
  let φ : ℤ[T;T⁻¹] →* FractionRing ℤ[T;T⁻¹] :=
    ((algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹]) : ℤ[T;T⁻¹] →+* FractionRing ℤ[T;T⁻¹]))
  let X := (col.obj (dualWeight C w μ)).obj
  let Y := (col.obj μ).obj.dual
  have : Module.Free ℤ[T;T⁻¹] Y.V :=
    inferInstanceAs (Module.Free ℤ[T;T⁻¹] (Dual ℤ[T;T⁻¹] (col.obj μ).obj.V))
  have : Module.Finite ℤ[T;T⁻¹] Y.V :=
    inferInstanceAs (Module.Finite ℤ[T;T⁻¹] (Dual ℤ[T;T⁻¹] (col.obj μ).obj.V))
  let v := col.vec (dualWeight C w μ)
  choose a ha using col.generated (dualWeight C w μ)
  change ∀ u, X.ρ (a u) v = u at ha
  let dv : Y.V := col.dualVec μ
  have key : ∀ b, Y.ρ (a (X.ρ b v)) dv = Y.ρ b dv := fun b => by
    have h0 : Y.ρ (a (X.ρ b v) - b) dv = 0 :=
      rho_apply_eq_zero_of_highestWeight (X := X) (Y := Y)
        (qL := Units.map φ S.q) rfl
        (StandardForms.SkeinBaseChange.fractionRing_parameter_pow_ne_one S.datum S.qRoot_eq)
        (n := dualWeight C w μ) (fun _ => rfl) (col.vec_mem _) (dualVec_mem_weight col μ)
        (col.vec_ne_zero _) (fun i => col.E_vec _ i 1 one_ne_zero)
        (fun i => contragredient_E_dualVec S col μ i 1 one_ne_zero)
        (by rw [map_sub, LinearMap.sub_apply, ha, sub_self])
    rw [map_sub, LinearMap.sub_apply] at h0
    exact sub_eq_zero.1 h0
  let β : X.V →ₗ[ℤ[T;T⁻¹]] Y.V :=
    { toFun := fun u => Y.ρ (a u) dv
      map_add' := fun y z => by
        rw [← LinearMap.add_apply, ← map_add, ← key (a y + a z)]
        simp only [map_add, LinearMap.add_apply, ha]
      map_smul' := fun c z => by
        rw [RingHom.id_apply, ← LinearMap.smul_apply, ← map_smul, ← key (c • a z)]
        simp only [map_smul, LinearMap.smul_apply, ha] }
  have hv : β v = dv := by
    have h := key 1
    rwa [map_one, map_one, Module.End.one_apply, Module.End.one_apply] at h
  have hρ : ∀ b u, β (X.ρ b u) = Y.ρ b (β u) := fun b u => by
    show Y.ρ (a (X.ρ b u)) _ = Y.ρ b (Y.ρ (a u) _)
    conv_lhs => rw [← ha u]
    rw [← Module.End.mul_apply (X.ρ b), ← map_mul, key, map_mul, Module.End.mul_apply]
  refine ⟨β, ⟨hv, hρ⟩, fun γ hγ => LinearMap.ext fun u => ?_⟩
  conv_lhs => rw [← ha u]
  rw [hγ.2, hγ.1]
  rfl

end KhovanovStudies.WebsterClasses
