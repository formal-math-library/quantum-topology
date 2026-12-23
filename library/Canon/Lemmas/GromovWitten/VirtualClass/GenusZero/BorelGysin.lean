/-
The Gysin sequence of the homotopy quotient.
-/
import Canon.Lemmas.GromovWitten.Orbibundle.AtBasic
import Canon.Lemmas.GromovWitten.VirtualClass.Parameter
import Canon.Lemmas.StableMappingClass.Recon.Gysin.LineClass

/-!
# Division by the parameter

An equivariant class is a multiple of the parameter when its restriction to the space is zero, and
the quotient is unique when the space has no cohomology in the degree between.

## Main results

* `GromovWitten.eq_zero_of_map_atBasic_eq_zero`
* `GromovWitten.exists_mul_borelParameter_eq`
* `GromovWitten.pullback_atBasic_borelParameter`
* `GromovWitten.eq_zero_of_mul_borelParameter_eq_zero`
-/

open AlgebraicTopology Function Set StableMappingClass.Moduli StableMappingClass.Recon Topology

noncomputable section

namespace GromovWitten

attribute [local instance] nonzeroSeqAction

variable (P : Type) [TopologicalSpace P] [MulAction (Unit → ℂˣ) P] [ContinuousSMul (Unit → ℂˣ) P]

/-- The Gysin sequence of the homotopy quotient: the kernel of the restriction to the space, and the
classes that the parameter kills. -/
private theorem gysin_atBasic (n : ℕ) :
    (n < 2 → Injective (singularCohomologyB.map ℂ ℂ n (atBasic P))) ∧
    (∀ b : singularCohomologyB ℂ (HomotopyQuotient Unit P) ℂ (n + 2),
      singularCohomologyB.map ℂ ℂ (n + 2) (atBasic P) b = 0 ↔
        ∃ a, cupProductB (LinearMap.mul ℂ ℂ) a (coordinateClass Unit P ℂ ()) = b) ∧
    (Surjective (singularCohomologyB.map ℂ ℂ (n + 1) (atBasic P)) →
      Injective fun a : singularCohomologyB ℂ (HomotopyQuotient Unit P) ℂ n =>
        cupProductB (LinearMap.mul ℂ ℂ) a (coordinateClass Unit P ℂ ())) := by
  have hH (a : Unit → ℂˣ) : a ∈ (⊥ : Subgroup (Unit → ℂˣ)) ↔ ∃ ha : a ∈ (⊤ : Subgroup (Unit → ℂˣ)),
      ((Pi.evalMonoidHom (fun _ : Unit => ℂˣ) ()).comp (⊤ : Subgroup (Unit → ℂˣ)).subtype)
        ⟨a, ha⟩ = 1 :=
    ⟨fun h => ⟨Subgroup.mem_top a, congrFun h ()⟩, fun ⟨_, h⟩ => funext fun _ => h⟩
  obtain ⟨h0, h1, h2⟩ := (coordinateFrame (P := P) (⊤ : Subgroup (Unit → ℂˣ)) ()).gysin hH
    ⟨fun z _ => z, by fun_prop⟩ (fun _ => Subgroup.mem_top _) (fun _ => rfl) ℂ
  let p := toOrbitSpace (Q := P × (Unit → NonzeroSeq)) (⊥ : Subgroup (Unit → ℂˣ))
  have hp : Bijective p := ⟨fun x y hxy => by
    obtain ⟨k, rfl⟩ := toOrbitSpace_eq_iff.1 hxy
    rw [Subsingleton.elim k 1, one_smul], Quotient.mk_surjective⟩
  let e : (P × (Unit → NonzeroSeq)) ≃ₜ OrbitSpace (⊥ : Subgroup (Unit → ℂˣ)) _ :=
    (Equiv.ofBijective p hp).toHomeomorphOfContinuousOpen p.continuous
      (isOpenQuotientMap_toOrbitSpace _).isOpenMap
  -- the space, with one sequence, in the orbit space of the trivial group
  let s : C(P, OrbitSpace (⊥ : Subgroup (Unit → ℂˣ)) (P × (Unit → NonzeroSeq))) :=
    p.comp (prodSection P fun _ : Unit => NonzeroSeq.basic)
  have hs (m : ℕ) : Bijective (singularCohomologyB.map ℂ ℂ m s) := by
    have hq : Bijective (singularCohomologyB.map ℂ ℂ m
        (prodSection P fun _ : Unit => NonzeroSeq.basic)) := by
      refine ((bijective_map_fst (ι := Unit) (P := P) ℂ m).of_comp_iff _).1 ?_
      convert bijective_id
      refine funext fun x => ?_
      rw [comp_apply, singularCohomologyB.map_map]
      exact DFunLike.congr_fun (singularCohomologyB.map_id ℂ ℂ m) x
    have h := hq.comp (singularCohomologyB.bijective_map_of_homotopyEquiv e.toHomotopyEquiv p rfl m)
    convert h
    exact funext fun x => (singularCohomologyB.map_map ..).symm
  have hsb (m : ℕ) (b : singularCohomologyB ℂ (HomotopyQuotient Unit P) ℂ m) :
      singularCohomologyB.map ℂ ℂ m (atBasic P) b = singularCohomologyB.map ℂ ℂ m s
        (singularCohomologyB.map ℂ ℂ m (orbitSpaceMap (CharacterFrame.kernel_le hH)) b) := by
    rw [singularCohomologyB.map_map]
    rfl
  refine ⟨fun h b b' hb => h0 n h ((hs n).1 ((hsb n b).symm.trans (hb.trans (hsb n b')))),
    fun b => ?_, fun h => h2 n fun y => ?_⟩
  · rw [hsb, map_eq_zero_iff _ (hs _).1]
    exact h1 n b
  · obtain ⟨b, hb⟩ := h (singularCohomologyB.map ℂ ℂ _ s y)
    exact ⟨b, (hs _).1 ((hsb _ b).symm.trans hb)⟩

variable {P} {n : ℕ}

/-- An equivariant class of degree zero or one is zero if its restriction to the space is zero. -/
theorem eq_zero_of_map_atBasic_eq_zero (hn : n < 2)
    {b : singularCohomologyB ℂ (HomotopyQuotient Unit P) ℂ n}
    (hb : singularCohomologyB.map ℂ ℂ n (atBasic P) b = 0) : b = 0 :=
  (gysin_atBasic P n).1 hn (hb.trans (map_zero _).symm)

/-- **Division by the parameter**: an equivariant class whose restriction to the space is zero is a
multiple of the parameter. -/
theorem exists_mul_borelParameter_eq {b : singularCohomologyB ℂ (HomotopyQuotient Unit P) ℂ (n + 2)}
    (hb : singularCohomologyB.map ℂ ℂ (n + 2) (atBasic P) b = 0) :
    ∃ a, ComplexCohomology.of n a * borelParameter P = ComplexCohomology.of (n + 2) b := by
  obtain ⟨a, rfl⟩ := ((gysin_atBasic P n).2.1 b).1 hb
  exact ⟨a, of_mul_of_eq _ _⟩

/-- The restriction of the parameter to the space is zero. -/
theorem pullback_atBasic_borelParameter :
    ComplexCohomology.pullback (atBasic P) (borelParameter P) = 0 := by
  have h : singularCohomologyB.map ℂ ℂ 2 (atBasic P) (coordinateClass Unit P ℂ ()) = 0 := by
    refine ((gysin_atBasic P 0).2.1 _).2 ⟨GradedMonoid.GOne.one, DirectSum.of_injective 2 ?_⟩
    exact (of_mul_of_eq _ _).symm.trans (one_mul (borelParameter P))
  refine (singularCohomologyRingMap_of _ _ _ _).trans ?_
  rw [h, map_zero]

/-- The parameter kills no class of a degree below one where the space has no cohomology. -/
theorem eq_zero_of_mul_borelParameter_eq_zero [Subsingleton (singularCohomologyB ℂ P ℂ (n + 1))]
    {a : singularCohomologyB ℂ (HomotopyQuotient Unit P) ℂ n}
    (ha : ComplexCohomology.of n a * borelParameter P = 0) : a = 0 := by
  rw [borelParameter, of_mul_of_eq] at ha
  refine (gysin_atBasic P n).2.2 (surjective_to_subsingleton _) ?_
  dsimp only
  rw [map_zero]
  exact (DirectSum.of_injective (n + 2) (ha.trans (map_zero _).symm))

end GromovWitten
