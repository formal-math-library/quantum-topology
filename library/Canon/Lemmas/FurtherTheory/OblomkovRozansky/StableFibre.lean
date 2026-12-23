/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.OblomkovRozansky.FreeHilbertComplex
import Mathlib.Algebra.Category.ModuleCat.Basic

/-!
# Weights of the homology at the stable triples

The fibre of the homology of a periodic complex at a triple `(X, Y, v)` carries the parity and the
action of the elements that fix the triple.  At the stable triples it is an invariant of the object
of the derived category.

## Main definitions

* `FurtherTheory.StableFibre.Fibre`: the fibre of the homology.
* `FurtherTheory.StableFibre.weightSpace`: its vectors of a parity and a weight.

## Main results

* `FurtherTheory.StableFibre.bijective_mapFibre`: quasi-isomorphisms are bijective on fibres.
* `FurtherTheory.StableFibre.nonempty_weightSpace_equiv`: the weights are an invariant.
-/

noncomputable section

open CategoryTheory MatrixFactorization OblomkovRozansky
open OblomkovRozansky.FreeTriple (functions evalAt)

namespace FurtherTheory.StableFibre

variable {n : ℕ} {P Q : PeriodicComplex n} {p : FreeTriple n}

/-- The cycles of a complex. -/
abbrev cycles (P : PeriodicComplex n) : Submodule ℂ P.carrier :=
  (LinearMap.ker P.differential).restrictScalars ℂ

/-- The boundaries and the multiples of cycles with functions that vanish at a triple. -/
def trivialCycles (P : PeriodicComplex n) (p : FreeTriple n) : Submodule ℂ P.carrier :=
  (LinearMap.range P.differential ⊔
    RingHom.ker (evalAt p) • LinearMap.ker P.differential).restrictScalars ℂ

/-- The fibre of the homology at a triple. -/
abbrev Fibre (P : PeriodicComplex n) (p : FreeTriple n) : Type :=
  cycles P ⧸ (trivialCycles P p).comap (cycles P).subtype

theorem differential_mem_trivialCycles (m : P.carrier) : P.differential m ∈ trivialCycles P p :=
  Submodule.mem_sup_left ⟨m, rfl⟩

theorem smul_mem_trivialCycles {a : functions n} (ha : evalAt p a = 0) {m : P.carrier}
    (hm : P.differential m = 0) : a • m ∈ trivialCycles P p :=
  Submodule.mem_sup_right (Submodule.smul_mem_smul ha hm)

theorem function_smul_mem (a : functions n) {m : P.carrier} (hm : m ∈ trivialCycles P p) :
    a • m ∈ trivialCycles P p :=
  (LinearMap.range P.differential ⊔
    RingHom.ker (evalAt p) • LinearMap.ker P.differential).smul_mem a hm

/-- A linear map that sends cycles to cycles, boundaries to boundaries and multiples with functions
that vanish at a triple to such multiples. -/
structure PreservesFibre (p : FreeTriple n) (g : P.carrier →ₗ[ℂ] Q.carrier) : Prop where
  cycle : ∀ m, P.differential m = 0 → Q.differential (g m) = 0
  boundary : ∀ m, g (P.differential m) ∈ LinearMap.range Q.differential
  smul : ∀ a, evalAt p a = 0 → ∀ m, ∃ b, evalAt p b = 0 ∧ g (a • m) = b • g m

theorem PreservesFibre.trivial {g : P.carrier →ₗ[ℂ] Q.carrier} (hg : PreservesFibre p g)
    {m : P.carrier} (hm : m ∈ trivialCycles P p) : g m ∈ trivialCycles Q p := by
  obtain ⟨_, ⟨x, rfl⟩, y, hy, rfl⟩ := Submodule.mem_sup.1
    (show m ∈ LinearMap.range P.differential ⊔
      RingHom.ker (evalAt p) • LinearMap.ker P.differential from hm)
  rw [map_add]
  refine add_mem (Submodule.mem_sup_left (hg.boundary x)) ?_
  refine Submodule.smul_induction_on hy (fun a ha m hm => ?_) fun x y hx hy => ?_
  · obtain ⟨b, hb, e⟩ := hg.smul a ha m
    rw [e]
    exact smul_mem_trivialCycles hb (hg.cycle m hm)
  · rw [map_add]
    exact add_mem hx hy

/-- The map on fibres. -/
def mapFibre {g : P.carrier →ₗ[ℂ] Q.carrier} (hg : PreservesFibre p g) :
    Fibre P p →ₗ[ℂ] Fibre Q p :=
  Submodule.mapQ _ _ (g.restrict fun m hm => hg.cycle m hm) fun _ hm => hg.trivial hm

theorem preservesFibre_linear (p : FreeTriple n) (f : P ⟶ Q) :
    PreservesFibre p (f.linear.restrictScalars ℂ) where
  cycle m hm := by
    show Q.differential (f.linear m) = 0
    rw [← f.map_differential, hm, map_zero]
  boundary m := ⟨f.linear m, (f.map_differential m).symm⟩
  smul a ha m := ⟨a, ha, map_smul f.linear a m⟩

theorem preservesFibre_sign (P : PeriodicComplex n) (p : FreeTriple n) :
    PreservesFibre p (P.sign.restrictScalars ℂ) where
  cycle m hm := by
    show P.differential (P.sign m) = 0
    rw [← neg_eq_zero, ← P.sign_differential, hm, map_zero]
  boundary m := ⟨-P.sign m, by
    rw [map_neg]
    exact (P.sign_differential m).symm⟩
  smul a ha m := ⟨a, ha, map_smul P.sign a m⟩

theorem preservesFibre_rep (P : PeriodicComplex n) {h : EquivGroup Unit n 1} (hp : h • p = p) :
    PreservesFibre p (P.rep h) where
  cycle m hm := by rw [P.differential_rep, hm, map_zero, smul_zero]
  boundary m := ⟨(h.2.2.2 : ℂ)⁻¹ • P.rep h m, by
    rw [LinearMap.map_smul_of_tower, P.differential_rep, inv_smul_smul₀ h.2.2.2.ne_zero]⟩
  smul a ha m := ⟨functionRep n h a, by
    rw [evalAt_functionRep, inv_smul_eq_iff.2 hp.symm, ha], P.rep_smul h a m⟩

theorem homology_eq_zero {m : LinearMap.ker P.differential} :
    (Submodule.Quotient.mk m : P.Homology) = 0 ↔ m.1 ∈ LinearMap.range P.differential :=
  Submodule.Quotient.mk_eq_zero _

theorem fibre_eq_zero {m : cycles P} :
    (Submodule.Quotient.mk m : Fibre P p) = 0 ↔ m.1 ∈ trivialCycles P p :=
  Submodule.Quotient.mk_eq_zero _

section QuasiIso

variable {f : P ⟶ Q} (hf : Function.Bijective
  (LocalizedModule.map (nonvanishing p) (PeriodicComplex.homologyMap f)))

include hf in
theorem exists_cycle {y : Q.carrier} (hy : Q.differential y = 0) :
    ∃ u, evalAt p u ≠ 0 ∧ ∃ w, P.differential w = 0 ∧
      u • y - f.linear w ∈ LinearMap.range Q.differential := by
  obtain ⟨z, hz⟩ := hf.2 (LocalizedModule.mk (Submodule.Quotient.mk ⟨y, hy⟩) 1)
  induction z using LocalizedModule.induction_on with
  | h w s =>
    obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ w
    rw [LocalizedModule.map_mk] at hz
    obtain ⟨t, ht⟩ := LocalizedModule.mk_eq.1 hz
    obtain ⟨x, hx⟩ := (Submodule.Quotient.mk_eq_zero _).1
      (show (Submodule.Quotient.mk ((t : functions n) • (s : functions n) •
        (⟨y, hy⟩ : LinearMap.ker Q.differential) - (t : functions n) • ⟨f.linear w.1, by
          rw [LinearMap.mem_ker, ← f.map_differential, w.2, map_zero]⟩) : Q.Homology) = 0 by
        rw [Submodule.Quotient.mk_sub, sub_eq_zero]
        exact ht.symm.trans (congrArg _ (one_smul (nonvanishing p) _)))
    refine ⟨t * s, (t * s).2.ne_zero, (t : functions n) • w.1, ?_, x, ?_⟩
    · rw [map_smul, w.2, smul_zero]
    · rw [hx, mul_smul, map_smul]
      rfl

include hf in
theorem exists_boundary {w : P.carrier} (hw : P.differential w = 0)
    (hx : f.linear w ∈ LinearMap.range Q.differential) :
    ∃ u, evalAt p u ≠ 0 ∧ u • w ∈ LinearMap.range P.differential := by
  have h₀ : PeriodicComplex.homologyMap f (Submodule.Quotient.mk ⟨w, hw⟩) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).2 hx
  have h : LocalizedModule.mk (Submodule.Quotient.mk ⟨w, hw⟩ : P.Homology) (1 : nonvanishing p) =
      LocalizedModule.mk 0 1 := hf.1 (by rw [LocalizedModule.map_mk, LocalizedModule.map_mk, h₀,
        map_zero])
  obtain ⟨u, hu⟩ := LocalizedModule.mk_eq.1 h
  rw [one_smul, one_smul, smul_zero] at hu
  exact ⟨u, u.2.ne_zero, homology_eq_zero.1 hu⟩

theorem mem_trivialCycles_of_smul {u : functions n} (hu : evalAt p u ≠ 0) {m : P.carrier}
    (hm : P.differential m = 0) (h : u • m ∈ trivialCycles P p) : m ∈ trivialCycles P p := by
  have e : m = (evalAt p u)⁻¹ • (u • m - (u - algebraMap ℂ _ (evalAt p u)) • m) := by
    rw [sub_smul, sub_sub_cancel, algebraMap_smul, inv_smul_smul₀ hu]
  rw [e]
  exact Submodule.smul_mem _ _ (sub_mem h (smul_mem_trivialCycles (by simp) hm))

include hf in
/-- A trivial cycle of the target comes from one of the source, up to a boundary and a function that
does not vanish at the triple. -/
theorem exists_trivial {z : Q.carrier} (hz : z ∈ trivialCycles Q p) :
    ∃ u, evalAt p u ≠ 0 ∧ ∃ w ∈ trivialCycles P p, P.differential w = 0 ∧
      u • z - f.linear w ∈ LinearMap.range Q.differential := by
  obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.1
    (show z ∈ LinearMap.range Q.differential ⊔
      RingHom.ker (evalAt p) • LinearMap.ker Q.differential from hz)
  suffices h : ∃ u, evalAt p u ≠ 0 ∧ ∃ w ∈ trivialCycles P p, P.differential w = 0 ∧
      u • y - f.linear w ∈ LinearMap.range Q.differential by
    obtain ⟨u, hu, w, hw, hw', h⟩ := h
    refine ⟨u, hu, w, hw, hw', ?_⟩
    rw [smul_add, add_sub_assoc]
    exact add_mem (Submodule.smul_mem _ u hx) h
  refine Submodule.smul_induction_on hy (fun a ha m hm => ?_) ?_
  · obtain ⟨u, hu, w, hw, h⟩ := exists_cycle hf hm
    refine ⟨u, hu, a • w, smul_mem_trivialCycles ha hw, by rw [map_smul, hw, smul_zero], ?_⟩
    rw [smul_comm, map_smul, ← smul_sub]
    exact Submodule.smul_mem _ a h
  · rintro y y' ⟨u, hu, w, hw, hd, h⟩ ⟨u', hu', w', hw', hd', h'⟩
    refine ⟨u' * u, by rw [map_mul]; exact mul_ne_zero hu' hu, u' • w + u • w',
      add_mem (function_smul_mem u' hw) (function_smul_mem u hw'), ?_, ?_⟩
    · rw [map_add, map_smul, map_smul, hd, hd', smul_zero, smul_zero, add_zero]
    · have e : (u' * u) • (y + y') - f.linear (u' • w + u • w') =
          u' • (u • y - f.linear w) + u • (u' • y' - f.linear w') := by
        rw [map_add, map_smul, map_smul, smul_add, smul_sub, smul_sub, mul_smul, mul_comm u',
          mul_smul]
        abel
      rw [e]
      exact add_mem (Submodule.smul_mem _ _ h) (Submodule.smul_mem _ _ h')

include hf in
/-- A quasi-isomorphism induces an isomorphism of the fibres. -/
theorem bijective_mapFibre : Function.Bijective (mapFibre (preservesFibre_linear p f)) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx => ?_, fun y => ?_⟩
  · obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    have hm : f.linear m.1 ∈ trivialCycles Q p := fibre_eq_zero.1 hx
    obtain ⟨u, hu, w, hw, hw', h⟩ := exists_trivial hf hm
    have hd : P.differential (u • m.1 - w) = 0 := by
      rw [map_sub, map_smul, hw', sub_zero]
      exact (congrArg (u • ·) m.2).trans (smul_zero u)
    obtain ⟨v, hv, h⟩ := exists_boundary hf hd (by rwa [map_sub, map_smul])
    have hum : P.differential (u • m.1) = 0 := by
      rw [map_smul]
      exact (congrArg (u • ·) m.2).trans (smul_zero u)
    refine fibre_eq_zero.2 (mem_trivialCycles_of_smul hu m.2 (mem_trivialCycles_of_smul hv hum ?_))
    have e : v • u • m.1 = v • (u • m.1 - w) + v • w := by rw [smul_sub, sub_add_cancel]
    rw [e]
    exact add_mem (Submodule.mem_sup_left h) (function_smul_mem v hw)
  · obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    obtain ⟨u, hu, w, hw, h⟩ := exists_cycle hf m.2
    refine ⟨(evalAt p u)⁻¹ • Submodule.Quotient.mk ⟨w, hw⟩, ?_⟩
    rw [map_smul, inv_smul_eq_iff₀ hu, eq_comm, ← sub_eq_zero]
    refine (fibre_eq_zero
      (m := evalAt p u • m - ⟨f.linear w, (preservesFibre_linear p f).cycle w hw⟩)).2 ?_
    have e : evalAt p u • m.1 - f.linear w =
        u • m.1 - f.linear w - (u - algebraMap ℂ _ (evalAt p u)) • m.1 := by
      rw [sub_smul, algebraMap_smul]
      abel
    exact (congrArg (· ∈ trivialCycles Q p) e).mpr
      (sub_mem (Submodule.mem_sup_left h) (smul_mem_trivialCycles (by simp) m.2))

end QuasiIso

/-! ### Weights -/

variable (P p)

/-- The vectors of the fibre on which the parity has the value `ε` and the elements that fix the
triple act by `χ`. -/
def weightSpace (χ : EquivGroup Unit n 1 → ℂ) (ε : ℂ) : Submodule ℂ (Fibre P p) where
  carrier := {x | mapFibre (preservesFibre_sign P p) x = ε • x ∧
    ∀ h (hp : h • p = p), mapFibre (preservesFibre_rep P hp) x = χ h • x}
  zero_mem' := ⟨by rw [map_zero, smul_zero], fun h hp => by rw [map_zero, smul_zero]⟩
  add_mem' hx hy := ⟨by rw [map_add, hx.1, hy.1, smul_add],
    fun h hp => by rw [map_add, hx.2 h hp, hy.2 h hp, smul_add]⟩
  smul_mem' c x hx := ⟨by rw [map_smul, hx.1, smul_comm],
    fun h hp => by rw [map_smul, hx.2 h hp, smul_comm]⟩

variable {P}

variable {p} in
theorem mapFibre_sign (f : P ⟶ Q) (x : Fibre P p) :
    mapFibre (preservesFibre_sign Q p) (mapFibre (preservesFibre_linear p f) x) =
      mapFibre (preservesFibre_linear p f) (mapFibre (preservesFibre_sign P p) x) := by
  obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  exact congrArg Submodule.Quotient.mk (Subtype.ext (f.map_sign m.1).symm)

variable {p} in
theorem mapFibre_rep (f : P ⟶ Q) {h : EquivGroup Unit n 1} (hp : h • p = p) (x : Fibre P p) :
    mapFibre (preservesFibre_rep Q hp) (mapFibre (preservesFibre_linear p f) x) =
      mapFibre (preservesFibre_linear p f) (mapFibre (preservesFibre_rep P hp) x) := by
  obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  exact congrArg Submodule.Quotient.mk (Subtype.ext (f.map_rep h m.1).symm)

theorem mapFibre_mem_weightSpace (f : P ⟶ Q) {χ : EquivGroup Unit n 1 → ℂ} {ε : ℂ} {x : Fibre P p}
    (hx : x ∈ weightSpace P p χ ε) :
    mapFibre (preservesFibre_linear p f) x ∈ weightSpace Q p χ ε :=
  ⟨by rw [mapFibre_sign, hx.1, map_smul],
    fun h hp => by rw [mapFibre_rep f hp, hx.2 h hp, map_smul]⟩

variable {p}

theorem mapFibre_id (x : Fibre P p) : mapFibre (preservesFibre_linear p (𝟙 P)) x = x := by
  obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rfl

theorem mapFibre_comp {R : PeriodicComplex n} (f : P ⟶ Q) (g : Q ⟶ R) (x : Fibre P p) :
    mapFibre (preservesFibre_linear p (f ≫ g)) x =
      mapFibre (preservesFibre_linear p g) (mapFibre (preservesFibre_linear p f) x) := by
  obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rfl

variable (p)

/-- The vectors of a weight, as a functor. -/
def weightFunctor (χ : EquivGroup Unit n 1 → ℂ) (ε : ℂ) : PeriodicComplex n ⥤ ModuleCat.{0} ℂ where
  obj P := ModuleCat.of ℂ (weightSpace P p χ ε)
  map f := ModuleCat.ofHom ((mapFibre (preservesFibre_linear p f)).restrict
    fun _ hx => mapFibre_mem_weightSpace p f hx)
  map_id P := by
    ext x
    exact mapFibre_id x.1
  map_comp f g := by
    ext x
    exact mapFibre_comp f g x.1

variable {p}

/-- **Isomorphic objects of the derived category have the same weights** on the fibres at the stable
triples. -/
theorem nonempty_weightSpace_equiv (e : (stableQuasiIsos n).Q.obj P ≅ (stableQuasiIsos n).Q.obj Q)
    (hp : p ∈ stableLocus n) (χ : EquivGroup Unit n 1 → ℂ) (ε : ℂ) :
    Nonempty (weightSpace P p χ ε ≃ₗ[ℂ] weightSpace Q p χ ε) := by
  have hF : (stableQuasiIsos n).IsInvertedBy (weightFunctor p χ ε) := fun P Q f hf => by
    have hb := bijective_mapFibre (hf p hp)
    refine (LinearEquiv.ofBijective ((mapFibre (preservesFibre_linear p f)).restrict
      fun _ hx => mapFibre_mem_weightSpace p f hx) ⟨fun x y h => Subtype.ext (hb.1
        (congrArg Subtype.val h)), fun y => ?_⟩).toModuleIso.isIso_hom
    obtain ⟨x, hx⟩ := hb.2 y.1
    refine ⟨⟨x, hb.1 ?_, fun h hh => hb.1 ?_⟩, Subtype.ext hx⟩
    · rw [← mapFibre_sign, map_smul, hx, y.2.1]
    · rw [← mapFibre_rep f hh, map_smul, hx, y.2.2 h hh]
  exact ⟨((Localization.Construction.lift _ hF).mapIso e).toLinearEquiv⟩

/-! ### The two parities -/

/-- The complex with the even and the odd part exchanged. -/
def exchange (P : PeriodicComplex n) : PeriodicComplex n :=
  { P with
    sign := -P.sign
    sign_sign := fun m => by simp [P.sign_sign]
    sign_rep := fun h m => by simp [P.sign_rep]
    sign_differential := fun m => by simp [P.sign_differential] }

theorem mem_weightSpace_exchange {χ : EquivGroup Unit n 1 → ℂ} {ε : ℂ} {x : Fibre P p}
    (hx : (x : Fibre (exchange P) p) ∈ weightSpace (exchange P) p χ ε) :
    x ∈ weightSpace P p χ (-ε) := by
  refine ⟨?_, hx.2⟩
  have h := congrArg Neg.neg hx.1
  rw [neg_smul]
  refine Eq.trans ?_ h
  obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  exact congrArg Submodule.Quotient.mk (Subtype.ext (neg_neg _).symm)

end FurtherTheory.StableFibre
