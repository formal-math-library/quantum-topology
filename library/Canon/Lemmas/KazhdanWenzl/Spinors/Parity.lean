/-
The parity of the spinors in the category of an odd orthogonal quantum group at a root of unity.
-/
import Canon.Lemmas.RootSystem.TypeB.LevelTwo
import Canon.Lemmas.RootSystem.TypeB.LongestWord
import Canon.Lemmas.TensorCat.FusionMultiplicity
import Canon.Lemmas.TensorCat.WeaklyIntegralGrading
import Canon.Lemmas.Tilting.LowRank.Dual
import Canon.Lemmas.Tilting.LowRank.IntegerWeight
import Canon.Lemmas.Tilting.LowRank.RootLatticeGrading
import Canon.Tilting.QuantumGroupHighestWeight

/-!
# Spinors of `so(2n + 5)` at a root of unity

The simple objects whose highest weights have an odd last coordinate in the basis of the
fundamental weights are the spinors.

* `TubaWenzl.exists_spinorGrading`: the spinors are the odd simple objects of a grading of the
  category of the quantum group by the group with two elements.
* `TubaWenzl.finrank_unit_hom_tensor_self_typeB`: all simple objects are self-dual.
-/

open CategoryTheory MonoidalCategory TensorCat Tilting QuantumGroup QuantumGroup.CartanDatum
  QuantumGroup.CartanDatum.FiniteTypes

namespace TubaWenzl

variable {n : ℕ}

/-- The conditions on the order of a root of unity for the category of `so(2n + 1)`. -/
theorem isFusion_conditions (hn : 1 < n) {l : ℕ} (h2 : 2 ∣ l) (hκ : 2 * n ≤ l / 2 + 1) :
    (typeB n).IsSimple ∧ (¬ (typeB n).lacingNumber ∣ l → (typeB n).coxeterNumber ≤ l) ∧
      ((typeB n).lacingNumber ∣ l →
        (typeB n).dualCoxeterNumber ≤ l / (typeB n).lacingNumber) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [lacingNumber_typeB, dualCoxeterNumber_typeB]
  exact ⟨isSimple_typeB, fun h => absurd h2 h, fun _ => by omega⟩

/-- **The parity of the spinors.** -/
theorem exists_spinorGrading (hn : 1 < n) {ζ : ℂˣ} (h2 : 2 ∣ orderOf (ζ ^ 2))
    (hκ : 2 * n ≤ orderOf (ζ ^ 2) / 2 + 1) [IsFusion ℂ (quantumGroupCategory (typeB n) ζ)] :
    ∃ (γ : Grading (Multiplicative (ZMod 2)) (quantumGroupCategory (typeB n) ζ))
      (φ : (typeB n).alcove (orderOf (ζ ^ 2)) ≃ SimpleClass (quantumGroupCategory (typeB n) ζ)),
      (∀ x, quantumGroupCategory.HasHighestWeight (typeB n) ζ x.1 (φ x).out) ∧
      ∀ x g, γ.component g (φ x).out ↔
        Multiplicative.ofAdd ((x.1 ⟨n - 1, Nat.sub_lt hn.le one_pos⟩ : ℤ) : ZMod 2) = g := by
  obtain ⟨hC, h1', h2'⟩ := isFusion_conditions hn h2 hκ
  obtain ⟨φ, hφ⟩ := quantumGroupCategory.exists_equiv_simpleClass _ ζ hC h1' h2'
  obtain ⟨-, hS, -, -⟩ := quantumGroupCategory.isFusion _ ζ hC h1' h2'
  choose T hT using fun x : (typeB n).alcove (orderOf (ζ ^ 2)) => (hS x.1 x.2).1
  have hroot : ∀ x ∈ AddSubgroup.closure (Set.range (typeB n).simpleRoot),
      Even (x ⟨n - 1, Nat.sub_lt hn.le one_pos⟩) := by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn.le
    exact fun x => (mem_closure_simpleRoot_typeB_iff x).1
  let deg : SimpleClass (quantumGroupCategory (typeB n) ζ) → Multiplicative (ZMod 2) := fun a =>
    Multiplicative.ofAdd (((φ.symm a).1 ⟨n - 1, Nat.sub_lt hn.le one_pos⟩ : ℤ) : ZMod 2)
  have hdeg : ∀ a b c, fusionCoeff ℂ a.out b.out c.out ≠ 0 → deg c = deg a * deg b := by
    intro a b c h
    obtain ⟨x, rfl⟩ := φ.surjective a
    obtain ⟨y, rfl⟩ := φ.surjective b
    obtain ⟨z, rfl⟩ := φ.surjective c
    obtain ⟨i⟩ := hφ x _ (hT x)
    obtain ⟨j⟩ := hφ y _ (hT y)
    obtain ⟨l⟩ := hφ z _ (hT z)
    have := Module.nontrivial_of_finrank_pos (Nat.pos_of_ne_zero h)
    obtain ⟨f, hf⟩ := exists_ne (0 : (φ z).out ⟶ (φ x).out ⊗ (φ y).out)
    have h3 := hroot _ (quantumGroupCategory.sub_mem_closure_simpleRoot_of_hom_tensor_ne_zero _ ζ
      _ _ _ (hT x) (hT y) (hT z) (l.inv ≫ f ≫ (i.hom ⊗ₘ j.hom)) fun h0 => hf (by
        rw [← cancel_mono (i ⊗ᵢ j).hom, ← cancel_epi l.inv]
        exact h0.trans (by rw [Limits.zero_comp, Limits.comp_zero])))
    have h4 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).2 (even_iff_two_dvd.1 h3)
    simp only [Pi.sub_apply, Pi.add_apply, Int.cast_sub, Int.cast_add] at h4
    simp only [deg, Equiv.symm_apply_apply, ← ofAdd_add]
    exact congrArg Multiplicative.ofAdd (sub_eq_zero.1 h4)
  refine ⟨Grading.ofSimpleClassDegree ℂ deg hdeg, φ, fun x => ⟨_, hT x, hφ x _ (hT x)⟩,
    fun x g => ?_⟩
  refine (ofSimpleClasses_out_iff ℂ {a | deg a = g} (φ x)).trans ?_
  simp only [deg, Set.mem_ofPred_eq, Equiv.symm_apply_apply]

/-- **The simple objects of an odd orthogonal quantum group are self-dual.** -/
theorem finrank_unit_hom_tensor_self_typeB (hn : 1 < n) {s : ℂˣ}
    (h2 : 2 ∣ orderOf ((s ^ (typeB n).index) ^ 2))
    (hκ : 2 * n ≤ orderOf ((s ^ (typeB n).index) ^ 2) / 2 + 1)
    [IsFusion ℂ (quantumGroupCategory (typeB n) (s ^ (typeB n).index))]
    (S : quantumGroupCategory (typeB n) (s ^ (typeB n).index)) [Simple S] :
    Module.finrank ℂ (𝟙_ (quantumGroupCategory (typeB n) (s ^ (typeB n).index)) ⟶ S ⊗ S) =
      1 := by
  obtain ⟨hC, h1', h2'⟩ := isFusion_conditions hn h2 hκ
  let : RigidCategory (quantumGroupCategory (typeB n) (s ^ (typeB n).index)) :=
    IsMultitensor.rigidCategory ℂ _
  obtain ⟨w, hw⟩ := exists_weightWord_typeB_eq_neg (n := n)
  obtain ⟨e⟩ := quantumGroupCategory.nonempty_iso_rightDual_of_forall (typeB n) s hC h1' h2'
    (w := w) (fun i => ⟨i, hw _⟩) (fun x _ => by rw [hw, neg_neg]) S inferInstance
  exact (Linear.homCongr ℂ (Iso.refl _) (whiskerLeftIso S e)).finrank_eq.trans
    (finrank_unit_hom_tensor_dual ℂ S Sᘁ)

end TubaWenzl
