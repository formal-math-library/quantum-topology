import Canon.Lemmas.FurtherTheory.OblomkovRozansky.FreeInvariants
import Canon.OblomkovRozansky.ClosureInvariants.Cochains

/-!
# Sections as equivariant maps on the product with the Borel subgroup

Let the Borel subgroup `B` act on a space `S`.  A regular map `u` from `S` to a representation goes
to the map `(b, z) ↦ b⁻¹ u (b z)` from the points `(b, z)`, with `b` in `B` and `z` in `S`, which is
equivariant for `c (b, z) = (b c⁻¹, c z)`.

## Main results

* `FurtherTheory.moveBack_mem`: the map is regular and equivariant.
* `FurtherTheory.rep_moveBack`: the action of `B × T_sc` that is left over.
-/

noncomputable section

open CategoryTheory MatrixFactorization MatrixFactorization.BorelSpace OblomkovRozansky
open OblomkovRozansky.FreeTriple (functions)

namespace FurtherTheory

variable {n : ℕ} {S : BorelSpace Unit unitFunctions n 1}

/-! ### Equivariant maps from the points `(b, z)` -/

section Spread

variable {W : Type} [AddCommGroup W] [Module ℂ W] {ρ : Representation ℂ (EquivGroup Unit n 1) W}

variable (S) in
/-- The first part of the points `(b, z)`. -/
def productElement : Morphism (productSpace S) (rightTranslations n) where
  toFun z := z.1
  copies := RelEmbedding.refl _
  regular a ha := by
    induction ha using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with ⟨p, rfl⟩ | ⟨i, rfl⟩
      exacts [entry_mem_productRing p.1 p.2, inv_entry_mem_productRing i]
    | algebraMap c => exact Subalgebra.algebraMap_mem _ c
    | add x y _ _ hx hy => exact add_mem hx hy
    | mul x y _ _ hx hy => exact mul_mem hx hy
  map_smul _ _ := rfl

theorem comp_one_mem {a : ProductPoint S → ℂ} (ha : a ∈ productRing S) :
    (fun z : S.Point => a ((1, z) : ProductPoint S)) ∈ S.ring :=
  comp_productRing_mem (f := fun z : S.Point => ((1, z) : ProductPoint S))
    (fun i j => Subalgebra.algebraMap_mem _ ((1 : GL (Fin n) ℂ).val i j))
    (fun i => Subalgebra.algebraMap_mem _ ((1 : GL (Fin n) ℂ).val i i)⁻¹) (fun _ hc => hc) ha

/-- The map `(b, z) ↦ b⁻¹ u (b z)`. -/
def moveBack (ρ : Representation ℂ (EquivGroup Unit n 1) W) (u : S.Point → W)
    (p : (productSpace S).Point) : W :=
  orbitMap ρ (u (borelIncl Unit n p.1 • p.2)) p.1

theorem moveBack_mem (hρ : IsRationalRep unitFunctions ρ) {u : S.Point → W}
    (hu : u ∈ regularMaps S.ring W) : moveBack ρ u ∈ equivariantMaps (productSpace S) ρ := by
  refine ⟨regularMaps_induction (P := fun u => moveBack ρ u ∈ regularMaps (productRing S) W) hu
    (fun a ha v => ?_) fun f g hf hg => ?_, fun c (p : ProductPoint S) => ?_⟩
  · have h₁ : (fun p : ProductPoint S => a (borelIncl Unit n p.1 • p.2)) ∈ productRing S :=
      comp_prodRing_mem (S.regular_smul a ha)
        (φ := fun p : ProductPoint S => (borelIncl Unit n p.1, p.2))
        (fun c hc => (productElement S).regular _ (comp_borelIncl_mem hc))
        fun c hc => point_mem_productRing hc
    have h₂ : (fun p : ProductPoint S => orbitMap ρ v p.1) ∈ regularMaps (productRing S) W :=
      comp_mem_regularMaps (fun p : ProductPoint S => p.1) (productElement S).regular
        (orbitMap_mem_regularMaps hρ v)
    convert smul_mem_regularMaps h₁ h₂ using 1
    funext p
    exact map_smul _ _ _
  · have e : moveBack ρ (f + g) = moveBack ρ f + moveBack ρ g := funext fun p => map_add _ _ _
    exact e ▸ add_mem hf hg
  · show ρ (borelIncl Unit n (p.1 * c⁻¹)⁻¹)
        (u (borelIncl Unit n (p.1 * c⁻¹) • borelIncl Unit n c • p.2)) =
      ρ (borelIncl Unit n c) (ρ (borelIncl Unit n p.1⁻¹) (u (borelIncl Unit n p.1 • p.2)))
    rw [← SemigroupAction.mul_smul, ← map_mul, inv_mul_cancel_right, ← Module.End.mul_apply,
      ← map_mul, ← map_mul, mul_inv_rev, inv_inv]

/-- The action of `B × T_sc` on the points `(b, z)` is that on the maps. -/
theorem rep_moveBack (h : EquivGroup Unit n 1) (u : S.Point → W) (p : ProductPoint S) :
    ρ (strongIncl Unit n 1 (scalingStrong n h)) (moveBack ρ u
      (translatePoint (h.2.1 0)⁻¹ ((strongIncl Unit n 1 (scalingStrong n h))⁻¹ • p))) =
      moveBack ρ (fun z => ρ h (u (h⁻¹ • z))) p := by
  set q := translatePoint (h.2.1 0)⁻¹ ((strongIncl Unit n 1 (scalingStrong n h))⁻¹ • p)
  have hq : q.1 = (h.2.1 0)⁻¹ * p.1 := congrArg ((h.2.1 0)⁻¹ * ·) (by
    show p.1 * ((strongIncl Unit n 1 (scalingStrong n h))⁻¹.2.1 0)⁻¹ = p.1
    rw [strongIncl_scalingStrong]
    simp [scalingPart])
  have e : strongIncl Unit n 1 (scalingStrong n h) * borelIncl Unit n q.1⁻¹ =
      borelIncl Unit n p.1⁻¹ * h := by
    rw [hq, strongIncl_scalingStrong]
    refine Prod.ext rfl (Prod.ext (funext fun k => ?_) ?_)
    · obtain rfl : k = 0 := Subsingleton.elim _ _
      simp [scalingPart, borelIncl]
    · simp [scalingPart, borelIncl]
  have e' : borelIncl Unit n q.1 * (strongIncl Unit n 1 (scalingStrong n h))⁻¹ =
      h⁻¹ * borelIncl Unit n p.1 := by
    have := congrArg (·⁻¹) e
    simpa only [mul_inv_rev, map_inv, inv_inv] using this
  have e'' : borelIncl Unit n q.1 • q.2 = h⁻¹ • borelIncl Unit n p.1 • p.2 :=
    ((SemigroupAction.mul_smul _ _ p.2).symm.trans (congrArg (· • p.2) e')).trans
      (SemigroupAction.mul_smul _ _ p.2)
  show ρ _ (ρ (borelIncl Unit n q.1⁻¹) (u (borelIncl Unit n q.1 • q.2))) =
    ρ (borelIncl Unit n p.1⁻¹) (ρ h (u (h⁻¹ • borelIncl Unit n p.1 • p.2)))
  rw [← e'', ← Module.End.mul_apply, ← map_mul, e, map_mul, Module.End.mul_apply]

end Spread

theorem productSnd_comap_apply {W V : Type*} [AddCommGroup W] [Module ℂ W] [AddCommGroup V]
    [Module ℂ V] (f : S.Field W V) (T : Finset (Root n 1)) (y : (productSpace S).Point) :
    (productSnd S).comap f T y = f T y.2 := by
  have hT : T = T.map (Root.mapCopy (productSnd S).copies) := by
    refine (Finset.map_refl (s := T)).symm.trans (congrArg (fun f => T.map f) ?_)
    exact Function.Embedding.ext fun _ => rfl
  conv_lhs => rw [hT]
  exact congrFun (Forms.comap_apply_map _ f T) _

/-- An isomorphism of complexes from an equivalence of modules. -/
def isoOfEquiv {Q Q' : PeriodicComplex n} (φ : Q.carrier ≃ₗ[functions n] Q'.carrier)
    (hrep : ∀ h m, φ (Q.rep h m) = Q'.rep h (φ m)) (hsign : ∀ m, φ (Q.sign m) = Q'.sign (φ m))
    (hdiff : ∀ m, φ (Q.differential m) = Q'.differential (φ m)) : Q ≅ Q' where
  hom := ⟨φ.toLinearMap, hrep, hsign, hdiff⟩
  inv := ⟨φ.symm.toLinearMap,
    fun h m => φ.injective (by simp [hrep]), fun m => φ.injective (by simp [hsign]),
    fun m => φ.injective (by simp [hdiff])⟩
  hom_inv_id := PeriodicComplex.Hom.ext (LinearMap.ext φ.symm_apply_apply)
  inv_hom_id := PeriodicComplex.Hom.ext (LinearMap.ext φ.apply_symm_apply)

end FurtherTheory
