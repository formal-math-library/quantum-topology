/-
The surgery cones of every complex with one generator in gradings zero are those of the unknot.
-/
import Canon.Lemmas.FurtherTheory.KnotFloer.ConeGrading
import Canon.Lemmas.FurtherTheory.KnotFloer.OneGenerator
import Canon.Lemmas.FurtherTheory.KnotFloer.SmallKnots
import Canon.Lemmas.KnotFloer.SurgeryFormula.BasisMaps

/-!
# The cones of every complex of the unknot

A knot complex with one generator, in both gradings zero, has exactly one flip equivalence up to
homotopy, and the homology of each of its surgery cones is that of the complex of the unknot, with
its degrees.  So the values for the unknot hold for the complex of every diagram with one generator.

## Main results

* `FurtherTheory.SurgeryCone.hasFlipEquivalence_of_unique`: the flip equivalence.
* `FurtherTheory.SurgeryCone.exists_equiv_unknot_of_unique`: the homology of the cones.
-/

noncomputable section

open Finsupp HeegaardFloer KnotFloer KnotFloer.SurgeryFormula
open scoped Polynomial

namespace FurtherTheory.SurgeryCone

variable {G : Type*} [Unique G] {C : KnotComplex G}

/-- The generator spans the homology of every region. -/
theorem isBottomClass_of_unique [Fintype G] [DecidableEq G] (hδ : C.differential = 0) (β : G → ℤ) :
    IsBottomClass C β default := by
  have h : ∀ f, bottomDifferential C β f = 0 := fun f => funext fun y => by
    simp [bottomDifferential, infinityDifferential_single, hδ]
  refine ⟨h _, fun f hf => ?_, fun f _ => ⟨f default, 0, ?_⟩⟩
  · simpa [h] using congrFun hf default
  · rw [h, add_zero]
    exact funext fun y => by simp [Unique.eq_default y]

/-- The basis elements of a region of a complex with one generator are those of the unknot. -/
def regionEquiv (hA : C.alexander = 0) (S : Set (ℤ × ℤ)) :
    regionBasis C.alexander S ≃ regionBasis unknotComplex.alexander S :=
  ((Equiv.ofUnique G Unit).prodCongr (Equiv.refl ℤ)).subtypeEquiv fun _ =>
    (mem_regionBasis_of_unique hA).trans (mem_regionBasis_of_unique (C := unknotComplex) rfl).symm

/-- The basis of a cone of a complex with one generator is that of the cone of the unknot. -/
def coneEquiv (hA : C.alexander = 0) (s : ℤ → ℤ) : ConeBasis C s ≃ ConeBasis unknotComplex s :=
  (Equiv.sigmaCongrRight fun n => regionEquiv hA (aRegion (s n))).sumCongr
    ((Equiv.refl ℤ).prodCongr (regionEquiv hA bRegion))

/-- The identification of the bases commutes with the variable. -/
theorem mapDomain_regionEquiv_U (hA : C.alexander = 0) {S : Set (ℤ × ℤ)} (hS : S.OrdConnected)
    (p : regionBasis C.alexander S) :
    mapDomain (regionEquiv hA S) ((region C S hS).U (single p 1)) =
      (region unknotComplex S hS).U (single (regionEquiv hA S p) 1) := by
  by_cases h : (p.1.1, p.1.2 - 1) ∈ regionBasis C.alexander S
  · have h' := ((regionEquiv hA S) ⟨_, h⟩).2
    exact (congrArg _ (projection_shift_single 1 _ _ p h)).trans
      (mapDomain_single.trans (projection_shift_single 1 _ _ (regionEquiv hA S p) h').symm)
  · have h' : ((regionEquiv hA S p).1.1, (regionEquiv hA S p).1.2 - 1) ∉
        regionBasis unknotComplex.alexander S := fun h' => h <|
      (mem_regionBasis_of_unique hA).2 ((mem_regionBasis_of_unique (C := unknotComplex) rfl).1 h')
    exact (congrArg _ (projection_shift_single_eq_zero 1 _ _ p h)).trans
      (mapDomain_zero.trans (projection_shift_single_eq_zero 1 _ _ (regionEquiv hA S p) h').symm)

variable (hδ : C.differential = 0) (hM : C.maslov = 0) (hA : C.alexander = 0)

include hδ hM hA

/-- A complex with one generator in gradings zero has exactly one flip equivalence up to
homotopy. -/
theorem hasFlipEquivalence_of_unique : HasFlipEquivalence C := by
  classical
  have := Unique.fintype (α := G)
  exact hasFlipEquivalence
    (hasSphereColumn_of_isBottomClass (isBottomClass_of_unique hδ _) (by simp [hM]))
    (hasSphereRow_of_isBottomClass (isBottomClass_of_unique hδ _) (by simp [hM, hA]))

/-- **The cones of every complex of the unknot.**  The homology of each surgery cone of a complex
with one generator in gradings zero is that of the complex of the unknot, with its degrees. -/
theorem exists_equiv_unknot_of_unique (e : FlipEquivalence C)
    (e' : FlipEquivalence unknotComplex) (s : ℤ → ℤ) (step : ℤ) :
    ∃ Φ : coneHomology C e s step ≃ₗ[(ZMod 2)[X]] coneHomology unknotComplex e' s step,
      ∀ k x, x ∈ coneHomologyDegree C e s step k ↔
        Φ x ∈ coneHomologyDegree unknotComplex e' s step k := by
  have key : ∀ {T : Module.End (ZMod 2) (ConeBasis C s →₀ ZMod 2)}
      {T' : Module.End (ZMod 2) (ConeBasis unknotComplex s →₀ ZMod 2)},
      (∀ b, mapDomain (coneEquiv hA s) (T (single b 1)) = T' (single (coneEquiv hA s b) 1)) →
        ∀ v, mapDomain (coneEquiv hA s) (T v) = T' (mapDomain (coneEquiv hA s) v) :=
    fun {T T'} h v => LinearMap.congr_fun (f := lmapDomain (ZMod 2) (ZMod 2) (coneEquiv hA s) ∘ₗ T)
      (g := T' ∘ₗ lmapDomain (ZMod 2) (ZMod 2) (coneEquiv hA s)) (Finsupp.lhom_ext fun b c => by
        rw [← smul_single_one b c, map_smul, map_smul]
        exact congrArg (c • ·) ((h b).trans (congrArg T' mapDomain_single.symm))) v
  have hU : ∀ v, mapDomain (coneEquiv hA s) (coneU C s v) =
      coneU unknotComplex s (mapDomain (coneEquiv hA s) v) := key fun b => by
    rcases b with ⟨n, p⟩ | ⟨n, p⟩ <;>
      simp only [coneU, linearCombination_single, one_smul, Sum.elim_inl, Sum.elim_inr]
    · refine .trans ?_ (congrArg (coneInclA unknotComplex s n) (mapDomain_regionEquiv_U hA _ p))
      simp only [coneInclA, lmapDomain_apply, ← mapDomain_comp]
      rfl
    · refine .trans ?_ (congrArg (coneInclB unknotComplex s n) (mapDomain_regionEquiv_U hA _ p))
      simp only [coneInclB, lmapDomain_apply, ← mapDomain_comp]
      rfl
  have htarget : ∀ n a, mapDomain (coneEquiv hA s) (target s hA n a) = target s rfl n a :=
    fun n a => by
      unfold target
      split_ifs
      · exact mapDomain_single
      · exact mapDomain_zero
  have hd : ∀ v, mapDomain (coneEquiv hA s) (coneDifferential C e s step v) =
      coneDifferential unknotComplex e' s step (mapDomain (coneEquiv hA s) v) := key fun b => by
    rcases b with ⟨n, p⟩ | q
    · rw [coneDifferential_inl_of_unique hδ hM hA, mapDomain_add, htarget, htarget]
      exact (coneDifferential_inl_of_unique (C := unknotComplex) rfl rfl rfl e' s step n
        (regionEquiv hA _ p)).symm
    · rw [coneDifferential_inr_of_unique hδ, mapDomain_zero]
      exact (coneDifferential_inr_of_unique (C := unknotComplex) rfl e' s step _).symm
  obtain ⟨Φ, hΦ⟩ := exists_gradedEquiv_of_basisEquiv (commute_coneU C e s step)
    (commute_coneU unknotComplex e' s step) (coneEquiv hA s) hU hd
    (gr := coneGrading C s step) (gr' := coneGrading unknotComplex s step) (c := 0) (by
      have hgr : ∀ S (p : regionBasis C.alexander S), infinityGrading C.maslov p.1 =
          infinityGrading unknotComplex.maslov (regionEquiv hA S p).1 := fun S p => by
        simp only [infinityGrading, hM]
        rfl
      rintro (⟨n, p⟩ | ⟨n, p⟩)
      · exact (congrArg (· + coneShift s step n + if step < 0 then 1 else 0)
          (hgr _ p)).symm.trans (add_zero _).symm
      · exact (congrArg (· + coneShift s step n - 1 + if step < 0 then 1 else 0)
          (hgr _ p)).symm.trans (add_zero _).symm)
  refine ⟨Φ, fun k x => ?_⟩
  have := hΦ k x
  rwa [add_zero] at this

end FurtherTheory.SurgeryCone
