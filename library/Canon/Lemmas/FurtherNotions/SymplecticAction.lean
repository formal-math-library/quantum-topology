/-
The mapping class group acts on the moduli space of flat SU(n)-connections by symplectic maps.
-/
import Canon.Lemmas.FurtherNotions.SymplecticAction.CupProduct
import Canon.QuantumRep.SUn.Moduli

/-!
# The mapping class group acts by symplectic maps

The automorphisms of the extended surface group that fix its centre act on the representations with
given central holonomy.  The action is smooth on the irreducible ones: it carries tangent cocycles
to tangent cocycles and velocities to velocities, and it preserves the pairing of Atiyah and Bott.

## Main results

* `FurtherNotions.SymplecticAction.exists_linearEquiv_tangentCocycles`: the action on tangent cocycles.
* `FurtherNotions.SymplecticAction.atiyahBottPairing_velocityCocycle_smul`: the velocities of two curves
  have the same pairing as those of their images.
-/

open FlatConnection QuantumRep.SUn
open scoped ContDiff Real

noncomputable section

namespace FurtherNotions.SymplecticAction

variable {g n : ℕ} {d : ZMod n}

/-- The adjoint action of the words on matrices. -/
def adjoint (ρ : IrreducibleRep g n d) :
    FreeGroup (Fin g × Fin 2) →* AddMonoid.End (Matrix (Fin n) (Fin n) ℂ) where
  toFun w :=
    { toFun := fun X => ρ.holonomy w * X * star (ρ.holonomy w)
      map_zero' := by simp
      map_add' := fun X Y => by rw [mul_add, add_mul] }
  map_one' := DFunLike.ext _ _ fun X => by
    show ρ.holonomy 1 * X * star (ρ.holonomy 1) = X
    simp [IrreducibleRep.holonomy]
  map_mul' v w := DFunLike.ext _ _ fun X => by
    show ρ.holonomy (v * w) * X * star (ρ.holonomy (v * w)) = ρ.holonomy v *
      (ρ.holonomy w * X * star (ρ.holonomy w)) * star (ρ.holonomy v)
    simp only [ρ.holonomy_mul, StarMul.star_mul, mul_assoc]

/-- A word acts on a matrix by conjugation with its holonomy. -/
theorem adjoint_apply (ρ : IrreducibleRep g n d) (w : FreeGroup (Fin g × Fin 2))
    (X : Matrix (Fin n) (Fin n) ℂ) : adjoint ρ w X = ρ.holonomy w * X * star (ρ.holonomy w) := rfl

/-- The trace form. -/
def traceForm (n : ℕ) : Matrix (Fin n) (Fin n) ℂ →+ Matrix (Fin n) (Fin n) ℂ →+ ℂ :=
  AddMonoidHom.mul.compr₂ (Matrix.traceAddMonoidHom (Fin n) ℂ)

/-- The trace form of two matrices is the trace of their product. -/
theorem traceForm_apply (X Y : Matrix (Fin n) (Fin n) ℂ) :
    traceForm n X Y = Matrix.trace (X * Y) := rfl

/-- The adjoint action preserves the trace form. -/
theorem traceForm_adjoint (ρ : IrreducibleRep g n d) (w : FreeGroup (Fin g × Fin 2))
    (X Y : Matrix (Fin n) (Fin n) ℂ) :
    traceForm n (adjoint ρ w X) (adjoint ρ w Y) = traceForm n X Y := by
  have h : star (ρ.holonomy w) * ρ.holonomy w = 1 := mul_eq_one_comm.1 (ρ.holonomy_mul_star w)
  rw [traceForm_apply, traceForm_apply, adjoint_apply, adjoint_apply,
    show ρ.holonomy w * X * star (ρ.holonomy w) * (ρ.holonomy w * Y * star (ρ.holonomy w)) =
      ρ.holonomy w * (X * Y) * star (ρ.holonomy w) by
        simp only [mul_assoc]
        rw [← mul_assoc (star (ρ.holonomy w)) (ρ.holonomy w), h, one_mul],
    Matrix.trace_mul_cycle, h, one_mul]

/-- The relator acts trivially. -/
theorem adjoint_relator (ρ : IrreducibleRep g n d) : adjoint ρ (.mk (surfaceWord g)) = 1 := by
  refine DFunLike.ext _ _ fun X => ?_
  obtain ⟨s, hs⟩ : ∃ s : ℂ, ρ.holonomy (.mk (surfaceWord g)) = s • 1 := ⟨_, ρ.holonomy_relator⟩
  rw [adjoint_apply, show ρ.holonomy (.mk (surfaceWord g)) * X =
    X * ρ.holonomy (.mk (surfaceWord g)) by rw [hs]; simp, mul_assoc, ρ.holonomy_mul_star, mul_one]
  rfl

/-- The pairing of Atiyah and Bott is the cup product for the trace form on the fundamental
class. -/
theorem atiyahBottPairing_eq {ρ : IrreducibleRep g n d} (c c' : ρ.tangentCocycles) :
    atiyahBottPairing c c' = 1 / (16 * π ^ 2) * (cupSum (traceForm n) c.1 c'.1).re := by
  simp only [atiyahBottPairing, cupSum, traceForm_apply, Matrix.trace_sub]

/-- Every element of the extended surface group is the class of a word in the sides. -/
theorem exists_mk_map_some_eq (z : SurfaceGroupExtension g) :
    ∃ w, PresentedGroup.mk (surfaceExtensionRels g) (FreeGroup.map some w) = z := by
  obtain ⟨u, rfl⟩ := PresentedGroup.mk_surjective _ z
  induction u using FreeGroup.induction_on with
  | C1 => exact ⟨1, by rw [map_one]⟩
  | of o =>
    rcases o with _ | x
    · exact ⟨_, mk_relator g⟩
    · exact ⟨.of x, by rw [FreeGroup.map.of]⟩
  | inv_of o h =>
    obtain ⟨w, hw⟩ := h
    exact ⟨w⁻¹, by rw [map_inv, map_inv, hw, map_inv]⟩
  | mul u v hu hv =>
    obtain ⟨w, hw⟩ := hu
    obtain ⟨w', hw'⟩ := hv
    exact ⟨w * w', by rw [map_mul, map_mul, hw, hw', map_mul]⟩

/-- An automorphism of the extended surface group comes from an endomorphism of the free group. -/
theorem exists_lift (α : SurfaceGroupExtension.centreAut g) :
    ∃ a : FreeGroup (Fin g × Fin 2) →* FreeGroup (Fin g × Fin 2), ∀ w,
      PresentedGroup.mk (surfaceExtensionRels g) (FreeGroup.map some (a w)) =
        α.1 (PresentedGroup.mk _ (FreeGroup.map some w)) := by
  choose a ha using fun x : Fin g × Fin 2 =>
    exists_mk_map_some_eq (α.1 (PresentedGroup.mk _ (FreeGroup.map some (.of x))))
  refine ⟨FreeGroup.lift a, DFunLike.congr_fun (f := ((PresentedGroup.mk _).comp
    (FreeGroup.map some)).comp (FreeGroup.lift a)) (g := (α.1.toMonoidHom.comp
      (PresentedGroup.mk _)).comp (FreeGroup.map some)) (FreeGroup.ext_hom _ _ fun x => ?_)⟩
  simpa using ha x

/-- The value of the image of a representation at the image of a word. -/
theorem holonomy_eq_of_eq_smul {α : SurfaceGroupExtension.centreAut g} {ρ σ : IrreducibleRep g n d}
    (h : σ.1 = α • ρ.1) {v w : FreeGroup (Fin g × Fin 2)}
    (hw : PresentedGroup.mk (surfaceExtensionRels g) (FreeGroup.map some w) =
      α.1 (PresentedGroup.mk _ (FreeGroup.map some v))) : σ.holonomy w = ρ.holonomy v := by
  have e : ∀ (τ : IrreducibleRep g n d) u, τ.holonomy u =
      (PresentedGroup.toGroup τ.1.2.1 (PresentedGroup.mk _ (FreeGroup.map some u))).1 :=
    fun τ u => congrArg Subtype.val (DFunLike.congr_fun (FreeGroup.ext_hom
      (FreeGroup.lift fun x => τ.1.1 (some x)) ((FreeGroup.lift τ.1.1).comp (FreeGroup.map some))
      fun x => by simp) u)
  have k : ∀ z, PresentedGroup.toGroup (α • ρ.1).2.1 z =
      PresentedGroup.toGroup ρ.1.2.1 ((α⁻¹).1 z) := fun z =>
    (PresentedGroup.toGroup.unique _ ((PresentedGroup.toGroup ρ.1.2.1).comp
      (α⁻¹).1.toMonoidHom) (fun _ => rfl) (x := z)).symm
  rw [e, e, hw]
  simp only [h]
  rw [k]
  exact congrArg (fun z => (PresentedGroup.toGroup ρ.1.2.1 z).1) (α.1.symm_apply_apply _)

/-- A tangent cocycle depends only on the class of a word in the extended surface group. -/
theorem tangentCocycle_eq_of_mk_eq {ρ : IrreducibleRep g n d} (c : ρ.tangentCocycles)
    {v w : FreeGroup (Fin g × Fin 2)} (h : PresentedGroup.mk (surfaceExtensionRels g)
      (FreeGroup.map some v) = PresentedGroup.mk _ (FreeGroup.map some w)) : c.1 v = c.1 w :=
  cocycle_eq_of_mk_eq (S := adjoint ρ) c.2.2.1 c.2.2.2 (adjoint_relator ρ) h

/-- The composition with an endomorphism of the free group that induces an automorphism of the
extended surface group, as a map of tangent cocycles. -/
def pullback {ρ σ : IrreducibleRep g n d}
    {a : FreeGroup (Fin g × Fin 2) →* FreeGroup (Fin g × Fin 2)}
    (h : ∀ w, σ.holonomy w = ρ.holonomy (a w)) (ha : PresentedGroup.mk (surfaceExtensionRels g)
      (FreeGroup.map some (a (.mk (surfaceWord g)))) = SurfaceGroupExtension.centre g) :
    ρ.tangentCocycles →ₗ[ℝ] σ.tangentCocycles where
  toFun c := ⟨c.1 ∘ a, fun w => c.2.1 (a w), fun v w => by
      simp only [Function.comp_apply, map_mul, c.2.2.1, h],
    (tangentCocycle_eq_of_mk_eq c (ha.trans (mk_relator g).symm)).trans c.2.2.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The pull-back preserves the pairing of Atiyah and Bott. -/
theorem atiyahBottPairing_pullback {ρ σ : IrreducibleRep g n d}
    {a : FreeGroup (Fin g × Fin 2) →* FreeGroup (Fin g × Fin 2)}
    (h : ∀ w, σ.holonomy w = ρ.holonomy (a w)) (ha : PresentedGroup.mk (surfaceExtensionRels g)
      (FreeGroup.map some (a (.mk (surfaceWord g)))) = SurfaceGroupExtension.centre g)
    (c c' : ρ.tangentCocycles) :
    atiyahBottPairing (pullback h ha c) (pullback h ha c') = atiyahBottPairing c c' := by
  rw [atiyahBottPairing_eq, atiyahBottPairing_eq]
  congr 2
  exact cupSum_comp (S := adjoint ρ) (traceForm_adjoint ρ) (fun X Y => Matrix.trace_mul_comm X Y)
    c.2.2.1 c'.2.2.1 c.2.2.2 c'.2.2.2 (adjoint_relator ρ) ha

/-- **The mapping class group acts by symplectic maps.**  An automorphism `α` of the extended
surface group that fixes the centre carries the tangent cocycles at `ρ` to those at `α • ρ`, as it
carries words, and preserves the pairing of Atiyah and Bott. -/
theorem exists_linearEquiv_tangentCocycles (α : SurfaceGroupExtension.centreAut g)
    {ρ σ : IrreducibleRep g n d} (h : σ.1 = α • ρ.1) :
    ∃ e : ρ.tangentCocycles ≃ₗ[ℝ] σ.tangentCocycles,
      (∀ c v w, PresentedGroup.mk (surfaceExtensionRels g) (FreeGroup.map some w) =
        α.1 (PresentedGroup.mk _ (FreeGroup.map some v)) → (e c).1 w = c.1 v) ∧
      ∀ c c', atiyahBottPairing (e c) (e c') = atiyahBottPairing c c' := by
  obtain ⟨a, ha⟩ := exists_lift α⁻¹
  obtain ⟨b, hb⟩ := exists_lift α
  have hab : ∀ w, PresentedGroup.mk (surfaceExtensionRels g) (FreeGroup.map some w) =
      α.1 (PresentedGroup.mk _ (FreeGroup.map some (a w))) := fun w => by
    rw [ha]
    exact (α.1.apply_symm_apply _).symm
  have hr : ∀ (β : SurfaceGroupExtension.centreAut g)
      {f : FreeGroup (Fin g × Fin 2) →* FreeGroup (Fin g × Fin 2)},
      (∀ w, PresentedGroup.mk (surfaceExtensionRels g) (FreeGroup.map some (f w)) =
        β.1 (PresentedGroup.mk _ (FreeGroup.map some w))) →
      PresentedGroup.mk (surfaceExtensionRels g)
        (FreeGroup.map some (f (.mk (surfaceWord g)))) = SurfaceGroupExtension.centre g :=
    fun β f hf => by
      rw [hf, mk_relator]
      exact β.2
  have ep := fun w => holonomy_eq_of_eq_smul h (hab w)
  have eq := fun w => (holonomy_eq_of_eq_smul h (hb w)).symm
  refine ⟨LinearEquiv.ofLinearMap (pullback ep (hr _ ha)) (pullback eq (hr _ hb))
    (LinearMap.ext fun c => Subtype.ext (funext fun w => ?_))
    (LinearMap.ext fun c => Subtype.ext (funext fun w => ?_)), fun c v w hw => ?_,
    atiyahBottPairing_pullback ep (hr _ ha)⟩
  · exact tangentCocycle_eq_of_mk_eq c ((hb _).trans (hab w).symm)
  · refine tangentCocycle_eq_of_mk_eq c (α.1.injective ?_)
    rw [← hab, hb]
  · refine tangentCocycle_eq_of_mk_eq c (α.1.injective ?_)
    rw [← hab, hw]

/-- The image of a smooth curve of representations is smooth. -/
theorem isSmoothRepCurve_of_eq_smul (α : SurfaceGroupExtension.centreAut g)
    {γ δ : ℝ → IrreducibleRep g n d} (hγ : IsSmoothRepCurve γ) (h : ∀ t, (δ t).1 = α • (γ t).1) :
    IsSmoothRepCurve δ := fun x i j => by
  obtain ⟨v, hv⟩ := exists_mk_map_some_eq
    (α.1.symm (PresentedGroup.mk _ (FreeGroup.map some (.of x))))
  have e : ∀ t, (δ t).holonomy (.of x) = (γ t).holonomy v := fun t =>
    holonomy_eq_of_eq_smul (h t) (by rw [hv]; exact (α.1.apply_symm_apply _).symm)
  simp only [e]
  exact hγ.contDiff_holonomy v i j

/-- **The pairing of velocities is invariant**: two smooth curves of representations through one
point and their images under an element of the mapping class group have velocities with the same
pairing. -/
theorem atiyahBottPairing_velocityCocycle_smul (α : SurfaceGroupExtension.centreAut g)
    {γ γ' δ δ' : ℝ → IrreducibleRep g n d} (hγ : IsSmoothRepCurve γ) (hγ' : IsSmoothRepCurve γ')
    (h0 : γ' 0 = γ 0) (hδ : IsSmoothRepCurve δ) (hδ' : IsSmoothRepCurve δ') (h1 : δ' 0 = δ 0)
    (h : ∀ t, (δ t).1 = α • (γ t).1) (h' : ∀ t, (δ' t).1 = α • (γ' t).1) :
    atiyahBottPairing (hδ.velocityCocycle rfl) (hδ'.velocityCocycle h1) =
      atiyahBottPairing (hγ.velocityCocycle rfl) (hγ'.velocityCocycle h0) := by
  obtain ⟨e, he, hp⟩ := exists_linearEquiv_tangentCocycles α (h 0)
  have key : ∀ {γ δ : ℝ → IrreducibleRep g n d}, (∀ t, (δ t).1 = α • (γ t).1) → ∀ w v,
      PresentedGroup.mk (surfaceExtensionRels g) (FreeGroup.map some w) =
        α.1 (PresentedGroup.mk _ (FreeGroup.map some v)) → velocity δ w = velocity γ v :=
    fun h w v hw => by simp only [velocity, fun t => holonomy_eq_of_eq_smul (h t) hw]
  have k : ∀ w, ∃ v, PresentedGroup.mk (surfaceExtensionRels g) (FreeGroup.map some w) =
      α.1 (PresentedGroup.mk _ (FreeGroup.map some v)) := fun w => by
    obtain ⟨v, hv⟩ := exists_mk_map_some_eq (α.1.symm (PresentedGroup.mk _ (FreeGroup.map some w)))
    exact ⟨v, by rw [hv]; exact (α.1.apply_symm_apply _).symm⟩
  rw [← hp]
  congr 1
  · refine Subtype.ext (funext fun w => ?_)
    obtain ⟨v, hv⟩ := k w
    exact (key h w v hv).trans (he (hγ.velocityCocycle rfl) v w hv).symm
  · refine Subtype.ext (funext fun w => ?_)
    obtain ⟨v, hv⟩ := k w
    exact (key h' w v hv).trans (he (hγ'.velocityCocycle h0) v w hv).symm

end FurtherNotions.SymplecticAction
