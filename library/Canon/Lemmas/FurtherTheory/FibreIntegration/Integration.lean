/-
Integration along the fibre of an oriented Borel bundle of the projective line.
-/
import Canon.Lemmas.FurtherTheory.FibreIntegration.BorelSphere

/-!
# Integration along the fibre from a global angular cochain

If an action on `ℂP^1` has a global angular cochain then it has exactly one integration along the
fibre, and any cocycle `π^* b + π^* c ⌣ ψ` of any angular cochain `ψ` goes to the class of `c`.

## Main results

* `FurtherTheory.apply_of_isGlobalAngular`: the value on a decomposition.
* `FurtherTheory.existsUnique_of_isGlobalAngular`: existence and uniqueness.
* `FurtherTheory.exists_eq_map_of_lt_two`: below degree two every class is pulled back.
-/

open AlgebraicTopology KhovanovB MulAction Topology Set DirectSum
open scoped LinearAlgebra.Projectivization

noncomputable section

namespace FurtherTheory

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MulAction G (ℙ ℂ (Fin 2 → ℂ))] [ContinuousSMul G (ℙ ℂ (Fin 2 → ℂ))]


variable {ψ : singularCochain (borelSpace G (ℙ ℂ (Fin 2 → ℂ))) ℤ 2}

/-- The cochain `π^* b + π^* c ⌣ ψ`. -/
abbrev combination (ψ : singularCochain (borelSpace G (ℙ ℂ (Fin 2 → ℂ))) ℤ 2) {n : ℕ}
    (b : singularCochain (MilnorJoin.Base G) ℤ (n + 2))
    (c : singularCochain (MilnorJoin.Base G) ℤ n) :
    singularCochain (borelSpace G (ℙ ℂ (Fin 2 → ℂ))) ℤ (n + 2) :=
  singularCochainMap ℤ ℤ (n + 2) (borelProjection (G := G) (ℙ ℂ (Fin 2 → ℂ))) b +
    cochainCup (LinearMap.mul ℤ ℤ) n 2
      (singularCochainMap ℤ ℤ n (borelProjection (G := G) (ℙ ℂ (Fin 2 → ℂ))) c) ψ

/-- Every class is the class of a combination. -/
theorem exists_combination (hψ : IsGlobalAngularCochain ψ) (n : ℕ)
    (x : singularCohomologyB ℤ (borelSpace G (ℙ ℂ (Fin 2 → ℂ))) ℤ (n + 2)) :
    ∃ (b : singularCochain (MilnorJoin.Base G) ℤ (n + 2))
      (c : singularCocyclesB ℤ (MilnorJoin.Base G) ℤ n)
      (h : combination ψ b c.1 ∈ singularCocyclesB ℤ (borelSpace G (ℙ ℂ (Fin 2 → ℂ))) ℤ (n + 2)),
      (Submodule.Quotient.mk ⟨_, h⟩ :
        singularCohomologyB ℤ (borelSpace G (ℙ ℂ (Fin 2 → ℂ))) ℤ (n + 2)) = x := by
  obtain ⟨w, e₀, hw, hs⟩ := exists_pointClass_isSphereClass
  obtain ⟨ε, hA⟩ := exists_isAngular hψ hw
  exact hA.exists_decomposition hs n x

/-- Combinations along two angular cochains with the same class have the same coefficient. -/
theorem coefficient_eq (hψ : IsGlobalAngularCochain ψ)
    {ψ' : singularCochain (borelSpace G (ℙ ℂ (Fin 2 → ℂ))) ℤ 2}
    (hψ' : IsGlobalAngularCochain ψ') {n : ℕ} {b b' : singularCochain (MilnorJoin.Base G) ℤ (n + 2)}
    {c c' : singularCocyclesB ℤ (MilnorJoin.Base G) ℤ n}
    (h : combination ψ b c.1 ∈ singularCocyclesB ℤ (borelSpace G (ℙ ℂ (Fin 2 → ℂ))) ℤ (n + 2))
    (h' : combination ψ' b' c'.1 ∈ singularCocyclesB ℤ (borelSpace G (ℙ ℂ (Fin 2 → ℂ))) ℤ (n + 2))
    (heq : (Submodule.Quotient.mk ⟨_, h⟩ :
        singularCohomologyB ℤ (borelSpace G (ℙ ℂ (Fin 2 → ℂ))) ℤ (n + 2)) =
      Submodule.Quotient.mk ⟨_, h'⟩) :
    (Submodule.Quotient.mk c : singularCohomologyB ℤ (MilnorJoin.Base G) ℤ n) =
      Submodule.Quotient.mk c' := by
  obtain ⟨w, e₀, hw, hs⟩ := exists_pointClass_isSphereClass
  obtain ⟨ε, hA⟩ := exists_isAngular hψ hw
  obtain ⟨ε', hA'⟩ := exists_isAngular hψ' hw
  obtain ⟨b'', h'', e⟩ := hA.exists_decomposition_of_isAngular hs hA' c' h'
  exact hA.coefficient_unique hs h h'' (heq.trans e.symm)

/-- The coefficient of a class along an angular cochain. -/
def coefficient (hψ : IsGlobalAngularCochain ψ) (n : ℕ) :
    singularCohomologyB ℤ (borelSpace G (ℙ ℂ (Fin 2 → ℂ))) ℤ (n + 2) →+
      singularCohomologyB ℤ (MilnorJoin.Base G) ℤ n :=
  AddMonoidHom.mk' (fun x => Submodule.Quotient.mk (exists_combination hψ n x).choose_spec.choose)
    fun x y => by
      obtain ⟨hx, ex⟩ := (exists_combination hψ n x).choose_spec.choose_spec
      obtain ⟨hy, ey⟩ := (exists_combination hψ n y).choose_spec.choose_spec
      obtain ⟨hxy, exy⟩ := (exists_combination hψ n (x + y)).choose_spec.choose_spec
      set bx := (exists_combination hψ n x).choose
      set by' := (exists_combination hψ n y).choose
      set cx := (exists_combination hψ n x).choose_spec.choose
      set cy := (exists_combination hψ n y).choose_spec.choose
      have e : combination ψ (bx + by') (cx + cy).1 =
          combination ψ bx cx.1 + combination ψ by' cy.1 := by
        simp only [combination, Submodule.coe_add, map_add, LinearMap.add_apply]
        abel
      refine coefficient_eq hψ hψ (b' := bx + by') (c' := cx + cy) hxy
        (by rw [e]; exact Submodule.add_mem _ hx hy) (exy.trans ?_)
      rw [← ex, ← ey]
      exact (classOf_congr e).symm.trans rfl

/-- The integration along the fibre of an angular cochain. -/
def integrationOf (hψ : IsGlobalAngularCochain ψ) :
    (⨁ n, singularCohomologyB ℤ (borelSpace G (ℙ ℂ (Fin 2 → ℂ))) ℤ n) →+
      ⨁ n, singularCohomologyB ℤ (MilnorJoin.Base G) ℤ n :=
  DirectSum.toAddMonoid fun n => match n with
    | 0 => 0
    | 1 => 0
    | m + 2 => (DirectSum.of (fun k => singularCohomologyB ℤ (MilnorJoin.Base G) ℤ k) m).comp
        (coefficient hψ m)

/-- The integration of an angular cochain is an integration along the fibre. -/
theorem isFibreIntegration_integrationOf (hψ : IsGlobalAngularCochain ψ) :
    IsFibreIntegration (integrationOf hψ) := by
  refine ⟨fun n hn x => ?_, ψ, hψ, fun n x => ?_⟩
  · rw [integrationOf, DirectSum.toAddMonoid_of]
    match n, hn with
    | 0, _ => rfl
    | 1, _ => rfl
  · obtain ⟨h, hx⟩ := (exists_combination hψ n x).choose_spec.choose_spec
    refine ⟨_, (exists_combination hψ n x).choose_spec.choose, h, hx, ?_⟩
    exact DirectSum.toAddMonoid_of _ (n + 2) _

variable {f : (⨁ n, singularCohomologyB ℤ (borelSpace G (ℙ ℂ (Fin 2 → ℂ))) ℤ n) →+
  ⨁ n, singularCohomologyB ℤ (MilnorJoin.Base G) ℤ n}

/-- **The value of an integration along the fibre**: it takes the class of a combination along any
angular cochain to the class of its coefficient. -/
theorem apply_of_isGlobalAngular (hf : IsFibreIntegration f) (hψ : IsGlobalAngularCochain ψ)
    {n : ℕ} {b : singularCochain (MilnorJoin.Base G) ℤ (n + 2)}
    {c : singularCocyclesB ℤ (MilnorJoin.Base G) ℤ n}
    (h : combination ψ b c.1 ∈ singularCocyclesB ℤ (borelSpace G (ℙ ℂ (Fin 2 → ℂ))) ℤ (n + 2)) :
    f (DirectSum.of (fun k => singularCohomologyB ℤ (borelSpace G (ℙ ℂ (Fin 2 → ℂ))) ℤ k) (n + 2)
        (Submodule.Quotient.mk ⟨_, h⟩)) =
      DirectSum.of (fun k => singularCohomologyB ℤ (MilnorJoin.Base G) ℤ k) n
          (Submodule.Quotient.mk c) := by
  obtain ⟨-, ψ', hψ', hval⟩ := hf
  obtain ⟨b', c', h', e, hc⟩ := hval n (Submodule.Quotient.mk ⟨_, h⟩)
  rw [hc, coefficient_eq hψ' hψ h' h e]

/-- **Integration along the fibre is unique.** -/
theorem eq_of_isFibreIntegration
    {g : (⨁ n, singularCohomologyB ℤ (borelSpace G (ℙ ℂ (Fin 2 → ℂ))) ℤ n) →+
      ⨁ n, singularCohomologyB ℤ (MilnorJoin.Base G) ℤ n}
    (hf : IsFibreIntegration f) (hg : IsFibreIntegration g) : f = g := by
  obtain ⟨ψ, hψ, -⟩ := hg.2
  refine DirectSum.addHom_ext fun n x => ?_
  match n, x with
  | 0, x => rw [hf.1 0 two_pos x, hg.1 0 two_pos x]
  | 1, x => rw [hf.1 1 one_lt_two x, hg.1 1 one_lt_two x]
  | m + 2, x =>
    obtain ⟨b, c, h, rfl⟩ := exists_combination hψ m x
    rw [apply_of_isGlobalAngular hf hψ h, apply_of_isGlobalAngular hg hψ h]

/-- **An oriented action has exactly one integration along the fibre.** -/
theorem existsUnique_of_isGlobalAngular (hψ : IsGlobalAngularCochain ψ) :
    ∃! f : (⨁ n, singularCohomologyB ℤ (borelSpace G (ℙ ℂ (Fin 2 → ℂ))) ℤ n) →+
        ⨁ n, singularCohomologyB ℤ (MilnorJoin.Base G) ℤ n,
      IsFibreIntegration f :=
  ⟨_, isFibreIntegration_integrationOf hψ,
    fun _ hg => eq_of_isFibreIntegration hg (isFibreIntegration_integrationOf hψ)⟩

/-- An integration along the fibre exists exactly for the actions with a global angular
cochain. -/
theorem exists_isFibreIntegration_iff :
    (∃ f : (⨁ n, singularCohomologyB ℤ (borelSpace G (ℙ ℂ (Fin 2 → ℂ))) ℤ n) →+
      ⨁ n, singularCohomologyB ℤ (MilnorJoin.Base G) ℤ n, IsFibreIntegration f) ↔
      ∃ ψ : singularCochain (borelSpace G (ℙ ℂ (Fin 2 → ℂ))) ℤ 2, IsGlobalAngularCochain ψ :=
  ⟨fun ⟨_, _, ψ, hψ, _⟩ => ⟨ψ, hψ⟩,
    fun ⟨_, hψ⟩ => (existsUnique_of_isGlobalAngular hψ).exists⟩

/-- Pulled back classes go to zero. -/
theorem apply_map_projection (hf : IsFibreIntegration f) (n : ℕ)
    (a : singularCohomologyB ℤ (MilnorJoin.Base G) ℤ (n + 2)) :
    f (DirectSum.of (fun k => singularCohomologyB ℤ (borelSpace G (ℙ ℂ (Fin 2 → ℂ))) ℤ k) (n + 2)
      (singularCohomologyB.map ℤ ℤ (n + 2) (borelProjection (G := G) (ℙ ℂ (Fin 2 → ℂ))) a)) =
      0 := by
  obtain ⟨-, ψ, hψ, -⟩ := id hf
  obtain ⟨φ, rfl⟩ := singularCohomologyB.exists_mk_eq a
  have e : combination ψ φ.1 (0 : singularCocyclesB ℤ (MilnorJoin.Base G) ℤ n).1 =
      singularCochainMap ℤ ℤ (n + 2) (borelProjection (G := G) (ℙ ℂ (Fin 2 → ℂ))) φ.1 := by
    simp [combination]
  have h : combination ψ φ.1 (0 : singularCocyclesB ℤ (MilnorJoin.Base G) ℤ n).1 ∈
      singularCocyclesB ℤ (borelSpace G (ℙ ℂ (Fin 2 → ℂ))) ℤ (n + 2) := by
    rw [e]
    exact (singularCocycleMap ℤ ℤ (n + 2) (borelProjection (G := G) (ℙ ℂ (Fin 2 → ℂ))) φ).2
  rw [map_classOf (borelProjection (G := G) (ℙ ℂ (Fin 2 → ℂ))) φ.2 e.symm h,
      apply_of_isGlobalAngular hf hψ h, Submodule.Quotient.mk_zero]
  exact map_zero _

end FurtherTheory

end
