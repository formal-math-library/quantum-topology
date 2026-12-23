/-
The Gysin sequence of the homotopy quotient by the multiplicative group.
-/
import Canon.Lemmas.StableMappingClass.Recon.Gysin.LineClass

/-!
# The Gysin sequence of a homotopy quotient

For a space with an action of the multiplicative group the pull-back from its homotopy quotient to
the space has as kernel the multiples of the class of the coordinate.

## Main results

* `GromovWitten.gysin_toHomotopyQuotient`.
-/

open Set Topology AlgebraicTopology StableMappingClass.Recon

noncomputable section

namespace GromovWitten

attribute [local instance] nonzeroSeqAction

variable {P : Type} [TopologicalSpace P] [MulAction (Unit → ℂˣ) P] [ContinuousSMul (Unit → ℂˣ) P]

variable (P) in
/-- The Gysin sequence between the homotopy quotient and the product with the sequences. -/
theorem gysin_toHomotopyQuotient :
    (∀ n, n < 2 → Function.Injective (singularCohomologyB.map ℂ ℂ n
      (toHomotopyQuotient (ι := Unit) (P := P)))) ∧
    (∀ n (b : singularCohomologyB ℂ (HomotopyQuotient Unit P) ℂ (n + 2)),
      singularCohomologyB.map ℂ ℂ (n + 2) (toHomotopyQuotient (ι := Unit) (P := P)) b = 0 ↔
        ∃ a, cupProductB (LinearMap.mul ℂ ℂ) a (coordinateClass Unit P ℂ ()) = b) ∧
    ∀ n, Function.Surjective (singularCohomologyB.map ℂ ℂ (n + 1)
        (toHomotopyQuotient (ι := Unit) (P := P))) →
      Function.Injective fun a : singularCohomologyB ℂ (HomotopyQuotient Unit P) ℂ n =>
        cupProductB (LinearMap.mul ℂ ℂ) a (coordinateClass Unit P ℂ ()) := by
  let χ := (Pi.evalMonoidHom (fun _ : Unit => ℂˣ) ()).comp (⊤ : Subgroup (Unit → ℂˣ)).subtype
  have hH : ∀ t, t ∈ torusPart (∅ : Finset Unit) ↔
      ∃ ht : t ∈ (⊤ : Subgroup (Unit → ℂˣ)), χ ⟨t, ht⟩ = 1 := fun t =>
    ⟨fun ht => ⟨Subgroup.mem_top t, ht _ (Finset.notMem_empty _)⟩, fun ⟨_, h1⟩ i _ => h1⟩
  let sec : C(ℂˣ, Unit → ℂˣ) := ⟨fun z _ => z, by fun_prop⟩
  obtain ⟨hlow, hker, hinj⟩ := (coordinateFrame (P := P) (⊤ : Subgroup (Unit → ℂˣ)) ()).gysin hH
    sec (fun z => Subgroup.mem_top _) (fun z => rfl) ℂ
  let q := toOrbitSpace (Q := P × (Unit → NonzeroSeq)) (torusPart (∅ : Finset Unit))
  have hq : Function.Bijective q := ⟨fun x y hxy => by
    obtain ⟨k, rfl⟩ := toOrbitSpace_eq_iff.1 hxy
    rw [Subgroup.smul_def, show k.1 = 1 from funext fun i => k.2 i (Finset.notMem_empty i),
      one_smul], Quotient.mk_surjective⟩
  let e := (Equiv.ofBijective q hq).toHomeomorphOfContinuousOpen q.continuous
    (isOpenQuotientMap_toOrbitSpace _).isOpenMap
  have hbij : ∀ n, Function.Bijective (singularCohomologyB.map ℂ ℂ n q) := fun n =>
    singularCohomologyB.bijective_map_of_homotopyEquiv (R := ℂ) (A := ℂ) e.toHomotopyEquiv q rfl n
  have hmap : ∀ n b, singularCohomologyB.map ℂ ℂ n (toHomotopyQuotient (ι := Unit) (P := P)) b =
      singularCohomologyB.map ℂ ℂ n q (singularCohomologyB.map ℂ ℂ n
        (orbitSpaceMap (Q := P × (Unit → NonzeroSeq)) (CharacterFrame.kernel_le hH)) b) :=
    fun n b => by
      rw [singularCohomologyB.map_map]
      rfl
  refine ⟨fun n hn a b hab => hlow n hn ((hbij n).1 ?_), fun n b => ?_, fun n hn => hinj n ?_⟩
  · rwa [← hmap, ← hmap]
  · rw [hmap, map_eq_zero_iff _ (hbij _).1, hker]
    rfl
  · intro y
    obtain ⟨b, hb⟩ := hn (singularCohomologyB.map ℂ ℂ _ q y)
    exact ⟨b, (hbij _).1 (by rw [← hmap, hb])⟩

end GromovWitten
