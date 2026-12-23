import Canon.Lemmas.FurtherTheory.OblomkovRozansky.Knorrer.UnitMaps
import Canon.Lemmas.FurtherTheory.OblomkovRozansky.Knorrer.Value

/-!
# The unit of the Knörrer functor

A factorization on the reduced space has a universal map to the Knörrer reduction of a factorization
of Koszul form.  It has constant coefficients, and its image consists of the vectors that the first
columns kill.

## Main results

* `FurtherTheory.exists_upperUnit`: the unit over the upper space.
* `FurtherTheory.bijective_upperTransposeHom`: its transpose is universal.
-/

noncomputable section

open CategoryTheory Matrix MatrixFactorization MatrixFactorization.BorelSpace OblomkovRozansky
open LinearAlgebraicGroup (regularFunctions)

namespace FurtherTheory

variable {n : ℕ} {E : MixedFactorization (reducedSpace n) fun z => -reducedPotential n z}

/-- A linear map onto the vectors that the first columns kill. -/
structure KoszulForm.IsTop {B : Finset (Root n 1)}
    {S : BorelSpace (GL (Fin n) ℂ) (regularFunctions (Fin n) ℂ) n 2} {F : S.Point → ℂ}
    {pt : S.Point → ConfigPoint n 2} {P : MixedFactorization S F} (f : KoszulForm E B pt P)
    (t : E.carrier →ₗ[ℂ] P.carrier) : Prop where
  injective : Function.Injective t
  mem_range : ∀ v, v ∈ LinearMap.range t ↔ ∀ x, f.pair (x, 0) v = 0

section Step

variable {A : Finset (Root n 1)} {hA : IsWideClosed A} {a : Root n 1} (ha : a ∈ A)
  (hB : IsWideClosed (A.erase a))
  {M : MixedFactorization (entrySpace A hA) fun z => potential n z.1}
  {f : KoszulForm E Aᶜ Subtype.val M} {t : E.carrier →ₗ[ℂ] M.carrier}

include ha in
theorem KoszulForm.IsTop.mem_range_inr (ht : f.IsTop t) (v : M.carrier × M.carrier) :
    v ∈ LinearMap.range (LinearMap.inr ℂ M.carrier M.carrier ∘ₗ t) ↔
      ∀ x, f.stepPair a (x, 0) v = 0 := by
  have e : ∀ x, f.stepPair a (x, 0) v =
      (f.pair (x, 0) v.1, f.pair (x, 0) v.2 + x a • M.sign v.1) := fun x => by
    rw [f.stepPair_apply]
    simp
  refine ⟨fun ⟨w, h⟩ x => ?_, fun h => ?_⟩
  · rw [e, ← h]
    simp [(ht.mem_range _).1 ⟨w, rfl⟩ x]
  · have h1 : v.1 = 0 := by
      have h2 := congrArg Prod.snd (h (Pi.single a 1))
      rw [e, f.pair_eq_zero _ fun b hb => ⟨Pi.single_eq_of_ne
        (by rintro rfl; exact Finset.mem_compl.1 hb ha) _, rfl⟩] at h2
      rw [← M.sign_sign v.1]
      simpa using congrArg M.sign h2
    obtain ⟨w, hw⟩ := (ht.mem_range v.2).2 fun x => by
      simpa [h1] using congrArg Prod.snd ((e x).symm.trans (h x))
    exact ⟨w, Prod.ext h1.symm hw⟩

theorem KoszulForm.IsTop.step (ht : f.IsTop t)
    (hF : (fun z : (entrySpace (A.erase a) hB).Point => potential n z.1) ∈
      (entrySpace (A.erase a) hB).ring)
    (hF' : ∀ (h : EquivGroup (GL (Fin n) ℂ) n 2) (z : (entrySpace (A.erase a) hB).Point),
      potential n (h • z).1 = (h.2.2.2 : ℂ) ^ 2 * potential n z.1) :
    (f.step ha hB hF hF').IsTop
      ((entryStep (hA := hA) ha hB).koszulInr (F := fun z => potential n z.1) M hF hF' ∘ₗ t) where
  injective _ _ h := ht.injective (congrArg Prod.snd h)
  mem_range := ht.mem_range_inr ha

end Step

/-- The form on the space of all points. -/
theorem KoszulForm.IsTop.exists_whole
    {V : SubMulAction (EquivGroup (GL (Fin n) ℂ) n 2) (configurationSpace n 2).Point}
    [Fact ((configurationSpace n 2).IsClosedLocus V)] (hV : ∀ z, z ∈ V)
    {M : MixedFactorization ((configurationSpace n 2).restrictSpace V)
      fun z => potential n z.1} {B : Finset (Root n 1)} {f : KoszulForm E B Subtype.val M}
    {t : E.carrier →ₗ[ℂ] M.carrier} (ht : f.IsTop t) :
    ∃ (P : MixedFactorization (configurationSpace n 2) (potential n))
      (c : ConstantIso M (((configurationSpace n 2).inclusion V).pullbackObj P))
      (g : KoszulForm E B id P), g.IsTop (c.toEquiv.toLinearMap ∘ₗ t) := by
  let S := configurationSpace n 2
  refine ⟨(toWhole S hV).pullbackObj M, ((ConstantIso.pullbackPullback M (S.inclusion V)
    (toWhole S hV) ((S.inclusion V).comp (toWhole S hV)) (fun _ => rfl) fun _ => rfl).trans
      (pullbackSelf _ (fun _ => rfl) M)).symm, f.whole hV, ht.injective, ht.mem_range⟩

/-- A factorization with the rows away from `A` has a unit to one on `𝒳_2` with all rows. -/
theorem exists_unitForm (A : Finset (Root n 1)) (hA : IsWideClosed A)
    {V : SubMulAction (EquivGroup (GL (Fin n) ℂ) n 2) (configurationSpace n 2).Point}
    [Fact ((configurationSpace n 2).IsClosedLocus V)] (hV : V = entryLocus A hA)
    {χ : EquivGroup (GL (Fin n) ℂ) n 2 →* ℂˣ}
    (hχ : (fun h => (χ h : ℂ)) ∈ equivGroupRing (regularFunctions (Fin n) ℂ) n 2)
    (hχA : χ = ∏ a ∈ A, normalWeight a) {p : ℕ} (hp : p = A.card)
    {M : MixedFactorization ((configurationSpace n 2).restrictSpace V)
      fun z => potential n z.1} {f : KoszulForm E Aᶜ Subtype.val M} {t : E.carrier →ₗ[ℂ] M.carrier}
    (ht : f.IsTop t) :
    ∃ (P : MixedFactorization (configurationSpace n 2) (potential n))
      (L : M.carrier →ₗ[ℂ] P.carrier) (g : KoszulForm E Finset.univ id P),
      IsUnitMap ((configurationSpace n 2).inclusion V) χ hχ p M P L ∧ g.IsTop (L ∘ₗ t) := by
  induction A using Finset.strongInduction generalizing V χ p with
  | _ A ih =>
    subst hV
    rcases A.eq_empty_or_nonempty with rfl | hne
    · have hV : ∀ z, z ∈ entryLocus (n := n) ∅ hA := fun z a ha => absurd ha (Finset.notMem_empty a)
      have h := ht.exists_whole hV
      rw [Finset.compl_empty] at h
      obtain ⟨P, c, g, hg⟩ := h
      obtain rfl : χ = 1 := hχA.trans Finset.prod_empty
      obtain rfl : p = 0 := hp
      exact ⟨P, c.toEquiv.toLinearMap, g, isUnitMap_of_forall_mem hV c hχ, hg⟩
    · obtain ⟨a, ha, hB⟩ := exists_isWideClosed_erase hA hne
      let e := entryStep (hA := hA) ha hB
      have hF : (fun z : (entrySpace (A.erase a) hB).Point => potential n z.1) ∈
          (entrySpace (A.erase a) hB).ring := ⟨_, potential_mem n, rfl⟩
      have hF' : ∀ (h : EquivGroup (GL (Fin n) ℂ) n 2) (z : (entrySpace (A.erase a) hB).Point),
          potential n (h • z).1 = (h.2.2.2 : ℂ) ^ 2 * potential n z.1 := fun h z =>
        potential_smul h z.1
      obtain rfl : χ = e.twist * ∏ b ∈ A.erase a, normalWeight b :=
        hχA.trans (Finset.mul_prod_erase A _ ha).symm
      obtain rfl : p = 1 + (A.erase a).card := by
        rw [hp, ← Finset.card_erase_add_one ha, add_comm]
      have hψ : (fun h => ((∏ b ∈ A.erase a, normalWeight b) h : ℂ)) ∈
          equivGroupRing (regularFunctions (Fin n) ℂ) n 2 :=
        (hasTwistedAdjoints_entryLocus (A.erase a) hB).1
      obtain ⟨P, L, g, hL, hg⟩ := ih _ (Finset.erase_ssubset ha) hB rfl hψ rfl rfl
        (ht.step ha hB hF hF')
      refine ⟨P, L ∘ₗ e.koszulInr M hF hF', g, ?_, hg⟩
      have h := IsUnitMap.comp (i := e.incl) (j := (configurationSpace n 2).inclusion
        (entryLocus (A.erase a) hB)) (F := potential n) (M := M) (K := e.koszul M hF hF') (P := P)
        (L := e.koszulInr M hF hF') (L' := L) (e.isUnitMap M hF hF') hL
      exact h

variable (E)

/-- The unit of the Knörrer functor over the upper space. -/
theorem exists_upperUnit : ∃ (P : MixedFactorization (configurationSpace n 2) (potential n))
    (L : E.carrier →ₗ[ℂ] P.carrier) (g : KoszulForm E Finset.univ id P),
    IsUnitMap (upperInclusion n) (normalCharacter n) normalCharacter_mem
      (Module.finrank ℂ (strictUpper n)) (upperPullbackObj E) P L ∧ g.IsTop L := by
  have h : ∃ f : KoszulForm E (Finset.univ : Finset (Root n 1))ᶜ Subtype.val (upperPullbackObj E),
      f.IsTop LinearMap.id := by
    rw [Finset.compl_univ]
    exact ⟨upperForm E, fun _ _ h => h, fun v => ⟨fun _ _ => rfl, fun _ => ⟨v, rfl⟩⟩⟩
  obtain ⟨f, hf⟩ := h
  exact exists_unitForm Finset.univ isWideClosed_univ entryLocus_univ.symm normalCharacter_mem
    prod_normalWeight.symm (card_root_eq_finrank.trans Finset.card_univ.symm) hf

variable {E} {P : MixedFactorization (configurationSpace n 2) (potential n)}
  {L : E.carrier →ₗ[ℂ] P.carrier}

/-- The transpose of the unit over the upper space is universal for the Knörrer reduction. -/
theorem bijective_upperTransposeHom (hL : IsUnitMap (upperInclusion n) (normalCharacter n)
      normalCharacter_mem (Module.finrank ℂ (strictUpper n)) (upperPullbackObj E) P L)
    (X : LargeHomotopyCategory (configurationSpace n 2) (potential n) (split := false)) :
    Function.Bijective fun g : (toHomotopy _).obj P ⟶ X =>
      (toHomotopy _).map (upperTransposeHom (X := P) hL.isConstant.hom) ≫
        (knorrerReductionHomotopy n).map g := by
  let u : E ⟶ (knorrerReduction n).obj P := upperTransposeHom (X := P) hL.isConstant.hom
  refine ((bijective_upperCounitHomotopy ((toHomotopy _).obj E) X).of_comp_iff' _).1
    ((congrArg Function.Bijective (funext fun g => ?_)).mp (hL.bijective X))
  have h : (upperPullback n).map ((toHomotopy _).map u) ≫
      (upperCounitHomotopy n).app ((toHomotopy _).obj P) = (toHomotopy _).map hL.isConstant.hom :=
    ((toHomotopy _).map_comp (upperPullbackMap u) (upperCounit P)).symm.trans
      (congrArg (toHomotopy _).map (upperPullbackMap_upperTransposeHom (X := P) hL.isConstant.hom))
  refine Eq.trans ?_ ((congrArg (· ≫ _) ((upperPullback n).map_comp _ _)).trans
    (Category.assoc _ _ _)).symm
  refine Eq.trans ?_ (congrArg (_ ≫ ·) ((upperCounitHomotopy n).naturality g)).symm
  exact (congrArg (· ≫ _) h.symm).trans (Category.assoc _ _ _)

end FurtherTheory
