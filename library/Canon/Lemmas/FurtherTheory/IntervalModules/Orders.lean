/-
Families of unions of intervals and the orders of little intervals.
-/
import Canon.FurtherTheory.IntervalModules
import Canon.Lemmas.FactorizationHomology.CubeFamiliesEnvelope
import Canon.Lemmas.FurtherTheory.CubeNerve.LittleIntervals

/-!
# Families of unions of intervals and the orders of little intervals

When the members are forgotten, a morphism of families of unions of intervals is a morphism of
little intervals.  The operation on algebra colours that it gives has the orders that the functor
from little intervals to finite sets with ordered fibres gives to this morphism (Lurie, *Higher
algebra*, Example 5.1.0.7).  On families of single intervals nothing is forgotten, so there the two
functors agree.

## Main results

* `FurtherTheory.LittleIntervals.intervalModulesFunctor_fibre_eq_orders`: the orders agree.
* `FurtherTheory.LittleIntervals.bijective_forgetRect_single`: the morphisms of families of single
  intervals are those of little intervals.
-/

open CategoryTheory FactorizationHomology FactorizationHomology.CubeObj InfinityCat
  ChainFactorization
open FoundationalLemmas.LittleCubes (homHomeo homHomeo_index slotEquiv toCorner)
open Operad.LittleCubesTensor (eq_fibreList hi_le_lo_of_disjoint leftEnd_of)

noncomputable section

namespace FurtherTheory.LittleIntervals

variable {m m' l l' : ℕ} {k : Fin m → ℕ} {k' : Fin m' → ℕ} (e : (Σ i, Fin (k i)) ≃ Fin l)
  (e' : (Σ i, Fin (k' i)) ≃ Fin l') (F : RectFam.cubes.{1} (n := 1) k ⟶ RectFam.cubes k')

/-- The interval `x` goes to the base point, or into an interval `y` by a rectilinear map. -/
theorem forgetRect_apply_or (x : Σ i, Fin (k i)) :
    (target F (finSigmaFinEquiv x) = none ∧ (forgetRect e e' F).index (e x) = none) ∨
      ∃ y ρ, target F (finSigmaFinEquiv x) = some (finSigmaFinEquiv y) ∧
        position F (finSigmaFinEquiv x) = ρ.shift 0 ∧
          (forgetRect e e' F).1 (e x) = Sum.inr ⟨e' y, rectHomeomorph 1 ρ⟩ := by
  obtain ⟨i, c⟩ := x
  have hm : middleImage F (finSigmaFinEquiv ⟨i, c⟩) = slotImage (F.1.1 i) (c, middle) :=
    congrArg (fun x => pointImage F.1 (x, middle)) (Equiv.symm_apply_apply finSigmaFinEquiv ⟨i, c⟩)
  have ht : target F (finSigmaFinEquiv ⟨i, c⟩) =
      (slotImage (F.1.1 i) (c, middle)).map fun u => finSigmaFinEquiv u.1 :=
    congrArg (Option.map _) hm
  have hp : position F (finSigmaFinEquiv ⟨i, c⟩) =
      (slotImage (F.1.1 i) (c, middle)).elim 0 fun u => u.2.1 0 :=
    congrArg (fun o : Option (Cubes (RectFam.cubes k').1 × Cube 1) => o.elim 0 fun u => u.2.1 0) hm
  have hr := F.2 i
  rcases hi : F.1.1 i with u | ⟨j, ε⟩
  · rw [hi] at ht
    refine .inl ⟨ht, ?_⟩
    obtain ⟨φ, hφ⟩ := exists_forgetRect_homeomorph e e' (FrFam.Hom.index F.1)
    have h := (φ ⟨F, rfl⟩).2 (e ⟨i, c⟩)
    rw [hφ, Equiv.symm_apply_apply] at h
    exact Option.map_eq_none_iff.1 (h.trans (congrArg FrFam.Slot.index hi))
  · rw [hi] at ht hp hr
    have hε := map_eq_rectPart ε hr c
    exact .inr ⟨⟨j, rectTarget ε c⟩, rectPart ε hr c, ht,
      (hp.trans (congrArg (fun r => (Prod.snd r).1 0) (hε middle))).trans (apply_middle _),
      forgetRect_apply e e' F i c hi hε⟩

/-- **The orders of Example 5.1.0.7.** The intervals that go into one interval are multiplied in the
order that the functor from little intervals to finite sets with ordered fibres gives them. -/
theorem intervalModulesFunctor_fibre_eq_orders (y : Σ i, Fin (k' i)) :
    ((intervalModulesFunctor.1.map F).1.1.fibre (finSigmaFinEquiv y)).map
        (fun a => e (finSigmaFinEquiv.symm a)) =
      (orderMap (forgetRect e e' F)).fibre (e' y) := by
  have hx : ∀ x, x ∈ fibre F (finSigmaFinEquiv y) → ∃ ρ : RectMap 1, position F x = ρ.shift 0 ∧
      (homHomeo 1 l l' (forgetRect e e' F)).1 (e (finSigmaFinEquiv.symm x)) =
        some (e' y, toCorner (rectHomeomorph 1 ρ)) := fun x hx => by
    obtain ⟨x, rfl⟩ := finSigmaFinEquiv.surjective x
    have h := (mem_fibre F _ _).1 hx
    obtain ⟨h', -⟩ | ⟨z, ρ, h', hp, hf⟩ := forgetRect_apply_or e e' F x
    · exact (Option.some_ne_none _ (h.symm.trans h')).elim
    · obtain rfl : z = y := finSigmaFinEquiv.injective (Option.some.inj (h'.symm.trans h))
      exact ⟨ρ, hp, (congrArg (fun z => (homHomeo 1 l l' (forgetRect e e' F)).1 (e z))
        (finSigmaFinEquiv.symm_apply_apply x)).trans (congrArg (slotEquiv 1 l') hf)⟩
  refine eq_fibreList ((nodup_fibre F _).map (e.injective.comp finSigmaFinEquiv.symm.injective))
    (fun a => ?_) (List.pairwise_map.2 ((pairwise_fibre F _).imp_of_mem fun {a a'} ha ha' h => ?_))
  · refine ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨x, hx', rfl⟩ := List.mem_map.1 h
      obtain ⟨ρ, -, hf⟩ := hx x hx'
      exact congrArg (Option.map Prod.fst) hf
    · obtain ⟨x, rfl⟩ := e.surjective a
      have h := (homHomeo_index _ _).symm.trans h
      obtain ⟨-, h'⟩ | ⟨z, ρ, h', -, hf⟩ := forgetRect_apply_or e e' F x
      · exact (Option.some_ne_none _ (h.symm.trans h')).elim
      · obtain rfl : z = y :=
          e'.injective (Option.some.inj ((congrArg CubeFam.Slot.index hf).symm.trans h))
        exact List.mem_map.2 ⟨_, (mem_fibre F _ _).2 h',
          congrArg e (finSigmaFinEquiv.symm_apply_apply x)⟩
  · obtain ⟨ρ, hp, h₁⟩ := hx a ha
    obtain ⟨ρ', hp', h₂⟩ := hx a' ha'
    rw [leftEnd_of h₁, leftEnd_of h₂]
    refine lt_of_not_ge fun hle => ?_
    have hd := hi_le_lo_of_disjoint ((homHomeo 1 _ _ (forgetRect e e' F)).2 _ _ _ _ _ (fun he =>
      h.ne (congrArg _ (finSigmaFinEquiv.symm.injective (e.injective he)).symm)) h₂ h₁) hle
    change (ρ'.shift 0 + ρ'.scale 0 + 1) / 2 ≤ (ρ.shift 0 - ρ.scale 0 + 1) / 2 at hd
    rw [hp, hp'] at h
    linarith [ρ.scale_pos 0, ρ'.scale_pos 0]

/-- The morphisms of families of single intervals are the morphisms of little intervals. -/
theorem bijective_forgetRect_single (m m' : ℕ) :
    Function.Bijective (forgetRect (n := 1) (Equiv.sigmaUnique (Fin m) fun _ => Fin 1)
      (Equiv.sigmaUnique (Fin m') fun _ => Fin 1)) := by
  have h := exists_forgetRect_homeomorph (n := 1) (Equiv.sigmaUnique (Fin m) fun _ => Fin 1)
    (Equiv.sigmaUnique (Fin m') fun _ => Fin 1)
  choose φ hφ using h
  have hi : ∀ F, (forgetRect (n := 1) (Equiv.sigmaUnique (Fin m) fun _ => Fin 1)
      (Equiv.sigmaUnique (Fin m') fun _ => Fin 1) F).index = FrFam.Hom.index F.1 := fun F =>
    funext fun i => (congrArg (fun f => CubeFam.Hom.index f i) (hφ _ ⟨F, rfl⟩)).symm.trans (by
      simpa using (φ _ ⟨F, rfl⟩).2 i)
  refine ⟨fun F G h => ?_, fun f => ?_⟩
  · have hFG : FrFam.Hom.index G.1 = FrFam.Hom.index F.1 := by rw [← hi, ← hi, h]
    exact congrArg Subtype.val ((φ _).injective (a₁ := ⟨F, rfl⟩) (a₂ := ⟨G, hFG⟩)
      (Subtype.ext ((hφ _ ⟨F, rfl⟩).trans (h.trans (hφ _ ⟨G, hFG⟩).symm))))
  · obtain ⟨F, hF⟩ := (φ f.index).surjective ⟨f, fun c => by simp⟩
    exact ⟨F.1, (hφ _ _).symm.trans (congrArg Subtype.val hF)⟩

end FurtherTheory.LittleIntervals
