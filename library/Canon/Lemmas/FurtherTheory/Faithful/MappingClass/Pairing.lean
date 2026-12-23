/-
The pairing of Atiyah and Bott is invariant under the mapping class group.
-/
import Canon.Lemmas.FurtherTheory.Faithful.ComplexStructure.MappingClass

/-!
# Invariance of the pairing of Atiyah and Bott

On the free group the cup product of two cocycles has a primitive `φ`, and the pairing is the value
of `φ` at the relator.  The values of `φ` depend only on the class of a word in the extended surface
group, where the relator is the central generator.  So the pairing is invariant under the
automorphisms of that group that fix its central generator.

## Main results

* `FurtherTheory.Faithful.exists_cupPrimitive`: the primitive.
* `FurtherTheory.Faithful.atiyahBottPairing_precomp`: invariance.
-/

open FlatConnection QuantumRep.SUn Goldman Matrix
open scoped Real commutatorElement

noncomputable section

namespace FurtherTheory.Faithful

variable {g n : ℕ} {d : ZMod n}

/-- The value of a coboundary on the chain of the relator. -/
theorem handleSum_coboundary {Γ M : Type*} [Group Γ] [AddCommGroup M] (a b : Fin g → Γ) {φ : Γ → M}
    (h1 : φ 1 = 0) : handleSum a b (fun x y => φ (x * y) - φ x - φ y) =
      φ (commutatorPrefix a b g) := by
  have key : ∀ i : Fin g, φ (commutatorPrefix a b (i + 1)) - φ (commutatorPrefix a b i) =
      (φ (commutatorPrefix a b i * a i) - φ (commutatorPrefix a b i) - φ (a i)) +
      (φ (commutatorPrefix a b i * a i * b i) - φ (commutatorPrefix a b i * a i) - φ (b i)) +
      (φ (commutatorPrefix a b i * a i * b i * (a i)⁻¹) - φ (commutatorPrefix a b i * a i * b i) -
        φ (a i)⁻¹) +
      (φ (commutatorPrefix a b i * a i * b i * (a i)⁻¹ * (b i)⁻¹) -
        φ (commutatorPrefix a b i * a i * b i * (a i)⁻¹) - φ (b i)⁻¹) -
      (φ (a i * (a i)⁻¹) - φ (a i) - φ (a i)⁻¹) - (φ (b i * (b i)⁻¹) - φ (b i) - φ (b i)⁻¹) :=
    fun i => by
    rw [commutatorPrefix_succ, commutatorElement_def, mul_inv_cancel, mul_inv_cancel, h1]
    simp only [← mul_assoc]
    abel
  rw [handleSum, ← Finset.sum_congr rfl fun i _ => key i,
    Fin.sum_univ_eq_sum_range
      fun i => φ (commutatorPrefix a b (i + 1)) - φ (commutatorPrefix a b i),
    Finset.sum_range_sub (fun i => φ (commutatorPrefix a b i)), commutatorPrefix_zero, h1, sub_zero]

/-- A cocycle of a free group is constant on the words that are equal in the extended surface group
if it is invariant at the relator and the relator acts trivially. -/
theorem freeCocycle_eq_of_mk_eq {W : Type*} [AddCommGroup W] [Module ℝ W]
    {S : Representation ℝ (FreeGroup (Fin g × Fin 2)) W} {u : FreeGroup (Fin g × Fin 2) → W}
    (hu : ∀ x y, u (x * y) = u x + S x (u y)) (hS : S (FreeGroup.mk (surfaceWord g)) = 1)
    (hw : ∀ x, S x (u (FreeGroup.mk (surfaceWord g))) = u (FreeGroup.mk (surfaceWord g)))
    {v v' : FreeGroup (Fin g × Fin 2)}
    (h : PresentedGroup.mk (surfaceExtensionRels g) (FreeGroup.map some v) =
      PresentedGroup.mk _ (FreeGroup.map some v')) : u v = u v' := by
  have h1 : u 1 = 0 := by
    have e := hu 1 1
    rw [mul_one, map_one, Module.End.one_apply] at e
    exact left_eq_add.1 e
  let T : FreeGroup (Fin g × Fin 2) →* Equiv.Perm W := MonoidHom.toHomPerm
    { toFun := fun x p => u x + S x p
      map_one' := funext fun p => by
        show u 1 + S 1 p = p
        simp [h1]
      map_mul' := fun x y => funext fun p => by
        show _ = u x + S x (u y + S y p)
        simp [hu, add_assoc] }
  have hT : ∀ x p, T x p = u x + S x p := fun x p => rfl
  have hc : ∀ x, T (FreeGroup.mk (surfaceWord g)) * T x = T x * T (FreeGroup.mk (surfaceWord g)) :=
    fun x => Equiv.ext fun p => by
      simp only [Equiv.Perm.mul_apply, hT, hS, Module.End.one_apply, map_add, hw]
      abel
  let f : Option (Fin g × Fin 2) → Equiv.Perm W := fun o =>
    o.elim (T (FreeGroup.mk (surfaceWord g))) fun x => T (FreeGroup.of x)
  have hf : (FreeGroup.lift f).comp (FreeGroup.map some) = T := FreeGroup.ext_hom _ _ fun x => by
    simp [f]
  have hrel : ∀ r ∈ surfaceExtensionRels g, FreeGroup.lift f r = 1 := by
    rintro r (rfl | ⟨x, rfl⟩)
    · rw [map_mul, map_inv, ← MonoidHom.comp_apply, hf]
      simp [f]
    · simp only [map_mul, map_inv, FreeGroup.lift_apply_of, f, Option.elim_none, Option.elim_some]
      rw [hc, mul_inv_cancel_right, mul_inv_cancel]
  have e : T v = T v' := by
    rw [← hf]
    exact congrArg (PresentedGroup.toGroup hrel) h
  have e0 := congrArg (fun P : Equiv.Perm W => P 0) e
  simpa [hT] using e0

/-- Two cocycles of a free group that agree at the generators are equal. -/
theorem freeCocycle_ext {X k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    {R : Representation k (FreeGroup X) V} {u u' : FreeGroup X → V}
    (hu : ∀ x y, u (x * y) = u x + R x (u y)) (hu' : ∀ x y, u' (x * y) = u' x + R x (u' y))
    (h : ∀ x, u (FreeGroup.of x) = u' (FreeGroup.of x)) (w : FreeGroup X) : u w = u' w := by
  induction w using FreeGroup.induction_on with
  | C1 => rw [cocycle_one hu, cocycle_one hu']
  | of x => exact h x
  | inv_of x hx => rw [cocycle_inv hu, cocycle_inv hu', hx]
  | mul v w hv hw => rw [hu, hu', hv, hw]

/-- The relator acts trivially. -/
theorem adjointAction_relator (ρ : IrreducibleRep g n d) :
    adjointAction ρ (FreeGroup.mk (surfaceWord g)) = 1 := by
  refine LinearMap.ext fun X => Subtype.ext ?_
  show ρ.holonomy _ * X.1 * star (ρ.holonomy _) = X.1
  obtain ⟨s, hs⟩ : ∃ s : ℂ, ρ.holonomy (FreeGroup.mk (surfaceWord g)) = s • 1 :=
    ⟨_, ρ.holonomy_relator⟩
  rw [show ρ.holonomy (FreeGroup.mk (surfaceWord g)) * X.1 =
    X.1 * ρ.holonomy (FreeGroup.mk (surfaceWord g)) by rw [hs]; simp, mul_assoc,
    ρ.holonomy_mul_star, mul_one]

/-- **The primitive of the cup product** of two cocycles on the free group, whose values depend only
on the class of a word in the extended surface group. -/
theorem exists_cupPrimitive {ρ : IrreducibleRep g n d} (c c' : ρ.tangentCocycles) :
    ∃ φ : FreeGroup (Fin g × Fin 2) → ℝ,
      (∀ x y, φ (x * y) = φ x + φ y +
        skewTraceForm n (cocycleValue c x) (adjointAction ρ x (cocycleValue c' y))) ∧
      ∀ v v', PresentedGroup.mk (surfaceExtensionRels g) (FreeGroup.map some v) =
        PresentedGroup.mk _ (FreeGroup.map some v') → φ v = φ v' := by
  let ℓ := leftTranslated (adjointAction ρ) (cocycleValue c)
  have hℓ : ∀ x y, ℓ (x * y) = adjointAction ρ y⁻¹ (ℓ x) + ℓ y :=
    leftTranslated_mul (cocycleValue_mul c)
  have hinv : ∀ x X Y, skewTraceForm n (adjointAction ρ x⁻¹ X) Y =
      skewTraceForm n X (adjointAction ρ x Y) := fun x X Y => by
    rw [← skewTraceForm_adjointAction (ρ := ρ) x, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel,
      map_one, Module.End.one_apply]
  have hℓ1 : ℓ 1 = 0 := by
    have e := hℓ 1 1
    rw [mul_one, inv_one, map_one, Module.End.one_apply] at e
    exact left_eq_add.1 e
  let S : Representation ℝ (FreeGroup (Fin g × Fin 2)) (ℝ × skewTraceFree n) :=
    { toFun := fun x => (LinearMap.fst ℝ ℝ _ +
        (skewTraceForm n (ℓ x)).comp (LinearMap.snd ℝ ℝ _)).prod
          ((adjointAction ρ x).comp (LinearMap.snd ℝ ℝ _))
      map_one' := LinearMap.ext fun p => by
        simp [hℓ1]
      map_mul' := fun x y => LinearMap.ext fun p => by
        refine Prod.ext ?_ ?_
        · show p.1 + skewTraceForm n (ℓ (x * y)) p.2 =
            p.1 + skewTraceForm n (ℓ y) p.2 + skewTraceForm n (ℓ x) (adjointAction ρ y p.2)
          rw [hℓ, map_add, LinearMap.add_apply, hinv]
          ring
        · show adjointAction ρ (x * y) p.2 = adjointAction ρ x (adjointAction ρ y p.2)
          rw [map_mul, Module.End.mul_apply] }
  have hS : ∀ x p, S x p = (p.1 + skewTraceForm n (ℓ x) p.2, adjointAction ρ x p.2) :=
    fun x p => rfl
  obtain ⟨u, hu, hu0⟩ := exists_freeCocycle S fun x => (0, cocycleValue c' (FreeGroup.of x))
  have hu2 : ∀ x, (u x).2 = cocycleValue c' x := freeCocycle_ext (R := adjointAction ρ)
    (fun x y => congrArg Prod.snd (hu x y)) (cocycleValue_mul c')
    fun x => congrArg Prod.snd (hu0 x)
  have hw : ∀ b : ρ.tangentCocycles, cocycleValue b (FreeGroup.mk (surfaceWord g)) = 0 := fun b =>
    Subtype.ext b.2.2.2
  refine ⟨fun x => (u x).1, fun x y => ?_, fun v v' h => congrArg Prod.fst
    (freeCocycle_eq_of_mk_eq hu ?_ (fun x => ?_) h)⟩
  · simp only [hu, hS, Prod.fst_add, hu2]
    rw [show ℓ x = adjointAction ρ x⁻¹ (cocycleValue c x) from rfl, hinv, add_assoc]
  · refine LinearMap.ext fun p => ?_
    rw [hS, show ℓ _ = adjointAction ρ _ (cocycleValue c _) from rfl, hw, adjointAction_relator]
    simp
  · rw [hS, hu2, hw]
    exact Prod.ext (by simp) (by simp [hu2, hw])

/-- The pairing of Atiyah and Bott is the value at the relator of the primitive of the cup
product. -/
theorem atiyahBottPairing_eq_primitive {ρ : IrreducibleRep g n d} {c c' : ρ.tangentCocycles}
    {φ : FreeGroup (Fin g × Fin 2) → ℝ} (hφ : ∀ x y, φ (x * y) = φ x + φ y +
      skewTraceForm n (cocycleValue c x) (adjointAction ρ x (cocycleValue c' y))) :
    atiyahBottPairing c c' = 1 / (8 * π ^ 2) * φ (FreeGroup.mk (surfaceWord g)) := by
  have h1 : φ 1 = 0 := by
    have e := hφ 1 1
    rw [cocycle_one (cocycleValue_mul c), map_zero, LinearMap.zero_apply, mul_one, add_zero] at e
    exact left_eq_add.1 e
  have e : (fun x y => skewTraceForm n (cocycleValue c x) (adjointAction ρ x (cocycleValue c' y))) =
      fun x y => φ (x * y) - φ x - φ y := funext fun x => funext fun y => by rw [hφ]; ring
  rw [atiyahBottPairing_eq_handleSum, e, handleSum_coboundary _ _ h1, ← mk_handleWord le_rfl,
    handleWord_self]

/-- **The pairing of Atiyah and Bott is invariant** under the automorphisms of the extended surface
group that fix its centre. -/
theorem atiyahBottPairing_precomp {α : SurfaceGroupExtension.centreAut g} {ρ : IrreducibleRep g n d}
    {c c' : ρ.tangentCocycles} {b b' : (precompRep α ρ).tangentCocycles}
    (hb : ∀ x w', PresentedGroup.mk (surfaceExtensionRels g) (FreeGroup.map some w') =
      α.1 (PresentedGroup.of (some x)) → b.1 (FreeGroup.of x) = c.1 w')
    (hb' : ∀ x w', PresentedGroup.mk (surfaceExtensionRels g) (FreeGroup.map some w') =
      α.1 (PresentedGroup.of (some x)) → b'.1 (FreeGroup.of x) = c'.1 w') :
    atiyahBottPairing b b' = atiyahBottPairing c c' := by
  choose a ha using fun x : Fin g × Fin 2 =>
    exists_mk_map_some_eq (α.1 (PresentedGroup.of (some x)))
  let A : FreeGroup (Fin g × Fin 2) →* FreeGroup (Fin g × Fin 2) := FreeGroup.lift a
  have hA : ∀ w, PresentedGroup.mk (surfaceExtensionRels g) (FreeGroup.map some (A w)) =
      α.1 (PresentedGroup.mk _ (FreeGroup.map some w)) := DFunLike.congr_fun
    (show ((PresentedGroup.mk (surfaceExtensionRels g)).comp (FreeGroup.map some)).comp A =
      (α.1.toMonoidHom.comp (PresentedGroup.mk _)).comp (FreeGroup.map some) from
      FreeGroup.ext_hom _ _ fun x => by
        simp only [MonoidHom.comp_apply, A, FreeGroup.lift_apply_of, FreeGroup.map.of]
        exact ha x)
  have hR : ∀ w, adjointAction (precompRep α ρ) w = adjointAction ρ (A w) := fun w =>
    LinearMap.ext fun X => Subtype.ext (by
      show (precompRep α ρ).holonomy w * X.1 * star ((precompRep α ρ).holonomy w) = _
      rw [holonomy_precompRep (hA w)]
      rfl)
  have hcA : ∀ (c : ρ.tangentCocycles) (b : (precompRep α ρ).tangentCocycles),
      (∀ x w', PresentedGroup.mk (surfaceExtensionRels g) (FreeGroup.map some w') =
        α.1 (PresentedGroup.of (some x)) → b.1 (FreeGroup.of x) = c.1 w') →
      ∀ w, cocycleValue b w = cocycleValue c (A w) := fun c b hb =>
    freeCocycle_ext (R := adjointAction (precompRep α ρ)) (cocycleValue_mul b)
      (fun x y => by rw [map_mul, cocycleValue_mul, hR])
      fun x => Subtype.ext (hb x _ (by simpa [A] using ha x))
  obtain ⟨φ, hφ, hφ'⟩ := exists_cupPrimitive c c'
  rw [atiyahBottPairing_eq_primitive hφ, atiyahBottPairing_eq_primitive (φ := fun w => φ (A w))
    fun x y => by rw [map_mul, hφ, hcA c b hb, hcA c' b' hb', hR]]
  congr 1
  refine hφ' _ _ ((hA _).trans ?_)
  rw [mk_map_some_relator]
  exact α.2

end FurtherTheory.Faithful
