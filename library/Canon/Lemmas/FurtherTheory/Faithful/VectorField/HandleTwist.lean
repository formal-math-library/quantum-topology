/-
The Dehn twists along the curves of a handle, on representations of the surface group.
-/
import Canon.Lemmas.FurtherTheory.Faithful.ComplexStructure.MappingClass
import Canon.Lemmas.FurtherTheory.Faithful.Locus.Topology

/-!
# Dehn twists on a handle

The automorphisms of the extended surface group that multiply one generator of a handle by the other
and fix the remaining generators preserve the relator.  They are the Dehn twists along the two
curves of the handle.

## Main results

* `FurtherTheory.Faithful.exists_centreAut`: automorphisms of the free group that fix the relator;
* `FurtherTheory.Faithful.exists_handleTwist`: the Dehn twists.
-/

open FlatConnection QuantumRep.SUn
open scoped commutatorElement

noncomputable section

namespace FurtherTheory.Faithful

variable {g n : ℕ} {d : ZMod n}

/-- A homomorphism of the free group that fixes the relator induces one of the extended surface
group. -/
theorem exists_extensionHom {f : Fin g × Fin 2 → FreeGroup (Fin g × Fin 2)}
    (hf : FreeGroup.lift f (FreeGroup.mk (surfaceWord g)) = FreeGroup.mk (surfaceWord g)) :
    ∃ F : SurfaceGroupExtension g →* SurfaceGroupExtension g, ∀ w,
      F (PresentedGroup.mk _ (FreeGroup.map some w)) =
        PresentedGroup.mk _ (FreeGroup.map some (FreeGroup.lift f w)) := by
  let φ : Option (Fin g × Fin 2) → SurfaceGroupExtension g := fun o =>
    o.elim (SurfaceGroupExtension.centre g) fun x => PresentedGroup.mk _ (FreeGroup.map some (f x))
  have hm : ∀ w, FreeGroup.lift φ (FreeGroup.map some w) =
      PresentedGroup.mk _ (FreeGroup.map some (FreeGroup.lift f w)) := DFunLike.congr_fun
    (FreeGroup.ext_hom ((FreeGroup.lift φ).comp (FreeGroup.map some))
      ((PresentedGroup.mk _).comp ((FreeGroup.map some).comp (FreeGroup.lift f))) fun x => by
        simp [φ])
  have hz : ∀ y, SurfaceGroupExtension.centre g * y = y * SurfaceGroupExtension.centre g :=
    fun y => (Subgroup.mem_centralizer_singleton_iff.1 (PresentedGroup.generated_by _
      (Subgroup.centralizer {SurfaceGroupExtension.centre g}) (fun o => by
        refine Subgroup.mem_centralizer_singleton_iff.2 ?_
        cases o with
        | none => rfl
        | some x =>
          have h := PresentedGroup.one_of_mem (rels := surfaceExtensionRels g)
            (Set.mem_insert_of_mem _ ⟨x, rfl⟩)
          rw [map_mul, map_mul, map_mul, map_inv, map_inv, mul_inv_eq_one, mul_inv_eq_iff_eq_mul]
            at h
          exact h.symm) y)).symm
  have hrel : ∀ r ∈ surfaceExtensionRels g, FreeGroup.lift φ r = 1 := by
    rintro r (rfl | ⟨x, rfl⟩)
    · rw [map_mul, map_inv, hm, hf, mk_map_some_relator, FreeGroup.lift_apply_of]
      exact mul_inv_cancel _
    · simp only [map_mul, map_inv, FreeGroup.lift_apply_of]
      show SurfaceGroupExtension.centre g * φ (some x) * (SurfaceGroupExtension.centre g)⁻¹ *
        (φ (some x))⁻¹ = 1
      rw [hz, mul_inv_cancel_right, mul_inv_cancel]
  exact ⟨PresentedGroup.toGroup hrel, hm⟩

/-- **An automorphism of the free group that fixes the relator** induces an automorphism of the
extended surface group that fixes its centre. -/
theorem exists_centreAut {f f' : Fin g × Fin 2 → FreeGroup (Fin g × Fin 2)}
    (hf : FreeGroup.lift f (FreeGroup.mk (surfaceWord g)) = FreeGroup.mk (surfaceWord g))
    (hff' : ∀ x, FreeGroup.lift f (f' x) = FreeGroup.of x)
    (hf'f : ∀ x, FreeGroup.lift f' (f x) = FreeGroup.of x) :
    ∃ α : SurfaceGroupExtension.centreAut g, (∀ w,
      α.1 (PresentedGroup.mk _ (FreeGroup.map some w)) =
        PresentedGroup.mk _ (FreeGroup.map some (FreeGroup.lift f w))) ∧
      ∀ w, (α⁻¹).1 (PresentedGroup.mk _ (FreeGroup.map some w)) =
        PresentedGroup.mk _ (FreeGroup.map some (FreeGroup.lift f' w)) := by
  have h1 : ∀ {a b : Fin g × Fin 2 → FreeGroup (Fin g × Fin 2)},
      (∀ x, FreeGroup.lift a (b x) = FreeGroup.of x) →
        ∀ w, FreeGroup.lift a (FreeGroup.lift b w) = w := fun {a b} h => DFunLike.congr_fun
    (FreeGroup.ext_hom ((FreeGroup.lift a).comp (FreeGroup.lift b)) (MonoidHom.id _) fun x => by
      simp [h])
  obtain ⟨F, hF⟩ := exists_extensionHom hf
  obtain ⟨F', hF'⟩ := exists_extensionHom (f := f') (by rw [← hf, h1 hf'f, hf])
  have h2 : ∀ y, F' (F y) = y := fun y => by
    obtain ⟨w, rfl⟩ := exists_mk_map_some_eq y
    rw [hF, hF', h1 hf'f]
  have h3 : ∀ y, F (F' y) = y := fun y => by
    obtain ⟨w, rfl⟩ := exists_mk_map_some_eq y
    rw [hF', hF, h1 hff']
  refine ⟨⟨MonoidHom.toMulEquiv F F' (MonoidHom.ext h2) (MonoidHom.ext h3), ?_⟩, hF, hF'⟩
  show F (SurfaceGroupExtension.centre g) = _
  rw [← mk_map_some_relator, hF, hf]

/-- **The Dehn twists along the curves of a handle**: they multiply one generator of the handle by
the other. -/
theorem exists_handleTwist (i : Fin g) (k : Fin 2) :
    ∃ α : SurfaceGroupExtension.centreAut g, (∀ x,
      α.1 (PresentedGroup.mk _ (FreeGroup.map some (FreeGroup.of x))) =
        PresentedGroup.mk _ (FreeGroup.map some (Function.update FreeGroup.of (i, k)
          (FreeGroup.of (i, k) * FreeGroup.of (i, k + 1)) x))) ∧
      ∀ x, (α⁻¹).1 (PresentedGroup.mk _ (FreeGroup.map some (FreeGroup.of x))) =
        PresentedGroup.mk _ (FreeGroup.map some (Function.update FreeGroup.of (i, k)
          (FreeGroup.of (i, k) * (FreeGroup.of (i, k + 1))⁻¹) x)) := by
  have hk : (i, k + 1) ≠ (i, k) := fun h => by
    have := congrArg Prod.snd h
    fin_cases k <;> simp at this
  obtain ⟨α, hα, hα'⟩ := exists_centreAut
    (f := Function.update FreeGroup.of (i, k) (FreeGroup.of (i, k) * FreeGroup.of (i, k + 1)))
    (f' := Function.update FreeGroup.of (i, k) (FreeGroup.of (i, k) * (FreeGroup.of (i, k + 1))⁻¹))
    (by
      rw [mk_surfaceWord, Goldman.commutatorPrefix_self, map_list_prod, List.map_ofFn]
      congr 2
      funext j
      simp only [Function.comp_apply, map_commutatorElement, FreeGroup.lift_apply_of]
      by_cases hj : j = i
      · subst hj
        fin_cases k
        · simp [commutatorElement_def, mul_assoc]
        · simp [commutatorElement_def, mul_assoc]
      · simp [hj])
    (fun x => by
      by_cases hx : x = (i, k)
      · subst hx
        simp [hk]
      · simp [hx])
    (fun x => by
      by_cases hx : x = (i, k)
      · subst hx
        simp [hk]
      · simp [hx])
  exact ⟨α, fun x => by rw [hα, FreeGroup.lift_apply_of], fun x => by
    rw [hα', FreeGroup.lift_apply_of]⟩

end FurtherTheory.Faithful
