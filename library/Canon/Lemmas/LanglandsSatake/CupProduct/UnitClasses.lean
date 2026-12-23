/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.CoherentDerived.EffaceableExt
import Canon.Lemmas.SatakeTheory.CupCommutation.UnitExtensions

/-!
# Classes of a unit act on every object

Let `T` be a bifunctor on an abelian category with a right unit `v` and a left unit `l` at `o` which
agree at `o`. Suppose that every object is a quotient of one in a class of objects `A` with
`T (-) A` exact, and that short exact sequences ending in this class stay exact under every `T M`.
Then every class `c` in `Ext (o, o)` is the value at `o` of classes `M ⟶ M`, one for every object,
which commute with all classes up to the sign of the degrees.

## Main results

* `LanglandsSatake.exists_natural_classes`: the statement for classes between two objects.
* `LanglandsSatake.exists_natural_classes_unit`: classes of the unit.
-/

noncomputable section

universe w v u

open CategoryTheory Limits Abelian

namespace LanglandsSatake

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]

/-- If every object is a quotient of one of a class, a class of positive degree is a composite with
that of a short exact sequence whose middle term lies in the class. -/
theorem exists_extClass_comp {P : ObjectProperty C} (hepi : ∀ A, ∃ (Q : C) (π : Q ⟶ A), Epi π ∧ P Q)
    {A B : C} {q : ℕ} (e : Ext.{w} A B (q + 1)) :
    ∃ (K Q : C) (i : K ⟶ Q) (p : Q ⟶ A) (w : i ≫ p = 0) (hS : (ShortComplex.mk i p w).ShortExact)
      (e' : Ext.{w} K B q), P Q ∧ hS.extClass.comp e' (add_comm 1 q) = e := by
  obtain ⟨L, p, hp, hpe⟩ := FurtherTheory.exists_epi_comp_eq_zero e
  obtain ⟨Q, π, hπ, hQ⟩ := hepi L
  obtain ⟨e', he'⟩ :=
    Ext.contravariant_sequence_exact₃ (FurtherTheory.shortExact_kernel (π ≫ p)) B e (by
      change (Ext.mk₀ (π ≫ p)).comp e _ = 0
      rw [← Ext.mk₀_comp_mk₀, Ext.comp_assoc_of_second_deg_zero, hpe, Ext.comp_zero]) (add_comm 1 q)
  exact ⟨_, Q, _, _, _, _, e', hQ, he'⟩

variable [EnoughInjectives C]
  (T : C ⥤ C ⥤ C) [∀ M, (T.obj M).Additive] [∀ M, (T.flip.obj M).Additive]
  {P : ObjectProperty C} (hP : ∀ A, P A →
    PreservesFiniteLimits (T.flip.obj A) ∧ PreservesFiniteColimits (T.flip.obj A))
  (hseq : ∀ {S : ShortComplex C}, S.ShortExact → P S.X₃ → ∀ M, (S.map (T.obj M)).ShortExact)
  (hker : ∀ {S : ShortComplex C}, S.ShortExact → P S.X₂ → P S.X₃ → P S.X₁)
  (hepi : ∀ A, ∃ (Q : C) (π : Q ⟶ A), Epi π ∧ P Q) {o : C}

include hP hseq hker hepi

/-- Every class `A ⟶ B` gives classes `T M A ⟶ T M B`, one for every object `M`, which commute with
all classes up to the sign of the degrees and are compatible with a left unit. -/
theorem exists_natural_classes (l : 𝟭 C ⟶ T.obj o) {q : ℕ} {A B : C} (hA : P A)
    [PreservesFiniteLimits (T.flip.obj A)] [PreservesFiniteColimits (T.flip.obj A)]
    [PreservesFiniteLimits (T.flip.obj B)] [PreservesFiniteColimits (T.flip.obj B)]
    (e : Ext.{w} A B q) :
    ∃ τ : ∀ M, Ext.{w} ((T.flip.obj A).obj M) ((T.flip.obj B).obj M) q,
      (∀ {M N : C} {n m : ℕ} (x : Ext.{w} M N n) (h : n + q = m),
        (x.mapExactFunctor (T.flip.obj A)).comp (τ N) h =
          ((-1 : ℤ) ^ (q * n)) • (τ M).comp (x.mapExactFunctor (T.flip.obj B))
            ((add_comm q n).trans h)) ∧
      e.comp (Ext.mk₀ (l.app B)) (add_zero q) = (Ext.mk₀ (l.app A)).comp (τ o) (zero_add q) := by
  induction q generalizing A with
  | zero =>
    obtain ⟨f, rfl⟩ := (Ext.mk₀_bijective A B).2 e
    refine ⟨fun M => Ext.mk₀ ((T.flip.map f).app M), fun {M N n m} x h => ?_, ?_⟩
    · obtain rfl : n = m := by omega
      rw [zero_mul, pow_zero, one_smul]
      exact ExtExternal.mapExactFunctor_naturality (T.flip.map f) x
    · rw [Ext.mk₀_comp_mk₀, Ext.mk₀_comp_mk₀]
      exact congrArg Ext.mk₀ (l.naturality f)
  | succ q ih =>
    obtain ⟨K, Q, i, p, w, hS, e', hQ, rfl⟩ := exists_extClass_comp hepi e
    have hK : P K := hker hS hQ hA
    obtain ⟨_, _⟩ := hP Q hQ
    obtain ⟨_, _⟩ := hP K hK
    obtain ⟨τ, hτ, hl⟩ := ih hK e'
    let E (M : C) : Ext.{w} ((T.flip.obj A).obj M) ((T.flip.obj K).obj M) 1 :=
      (hseq hS hA M).extClass
    refine ⟨fun M => (E M).comp (τ M) (add_comm 1 q), fun {M N n m} x h => ?_, ?_⟩
    · have h₁ : (x.mapExactFunctor (T.flip.obj A)).comp (E N) rfl =
          ((-1 : ℤ) ^ n) • (E M).comp (x.mapExactFunctor (T.flip.obj K)) (add_comm 1 n) :=
        SatakeTheory.extClass_comp_mapExactFunctor (f := T.flip.map i) (g := T.flip.map p)
          (z := fun M => ((ShortComplex.mk i p w).map (T.obj M)).zero) (hseq hS hA) x rfl
      rw [← Ext.comp_assoc _ _ _ rfl (add_comm 1 q) (by omega), h₁, ExtExternal.zsmul_comp,
        Ext.comp_assoc _ _ _ (add_comm 1 n) rfl (by omega), hτ x rfl, ExtExternal.comp_zsmul,
        smul_smul, ← pow_add, ← Ext.comp_assoc _ _ _ (add_comm 1 q) (add_comm q n) (by omega),
        show n + q * n = (q + 1) * n by ring]
    · have h₁ : hS.extClass.comp (Ext.mk₀ (l.app K)) (add_zero 1) =
          (Ext.mk₀ (l.app A)).comp (E o) (zero_add 1) :=
        ShortComplex.ShortExact.extClass_naturality hS (hseq hS hA o)
          ((ShortComplex.mk i p w).mapNatTrans l)
      rw [Ext.comp_assoc _ _ _ (add_comm 1 q) (add_zero q) (by omega), hl,
        ← Ext.comp_assoc _ _ _ (add_zero 1) (zero_add q) (by omega), h₁,
        Ext.comp_assoc _ _ _ (zero_add 1) (add_comm 1 q) (by omega)]

/-- **Every class of the unit acts on every object**: it is the value at the unit of classes
`M ⟶ M` which commute with all classes up to the sign of the degrees. -/
theorem exists_natural_classes_unit (v : 𝟭 C ≅ T.flip.obj o) (l : 𝟭 C ⟶ T.obj o)
    (hvl : l.app o = v.hom.app o) (ho : P o) {q : ℕ} (c : Ext.{w} o o q) :
    ∃ τ : ∀ M, Ext.{w} M M q, τ o = c ∧ ∀ {M N : C} {n m : ℕ} (x : Ext.{w} M N n) (h : n + q = m),
      x.comp (τ N) h = ((-1 : ℤ) ^ (q * n)) • (τ M).comp x ((add_comm q n).trans h) := by
  obtain ⟨_, _⟩ := hP o ho
  obtain ⟨τ, hτ, hl⟩ := exists_natural_classes T hP hseq hker hepi l ho c
  refine ⟨fun M => (Ext.mk₀ (v.hom.app M)).comp ((τ M).comp (Ext.mk₀ (v.inv.app M)) (add_zero q))
    (zero_add q), ?_, fun {M N n m} x h => ?_⟩
  · change (Ext.mk₀ (v.hom.app o)).comp _ _ = c
    rw [← hvl, ← Ext.comp_assoc _ _ _ (zero_add q) (add_zero q) (by omega), ← hl,
      Ext.comp_assoc_of_second_deg_zero, hvl, Ext.mk₀_comp_mk₀, Iso.hom_inv_id_app]
    exact Ext.comp_mk₀_id _
  · have h₁ : x.comp (Ext.mk₀ (v.hom.app N)) (add_zero n) =
        (Ext.mk₀ (v.hom.app M)).comp (x.mapExactFunctor (T.flip.obj o)) (zero_add n) :=
      (congrArg (fun z => Ext.comp z _ _) (SatakeTheory.mapExactFunctor_id x).symm).trans
        (ExtExternal.mapExactFunctor_naturality v.hom x)
    have h₂ : (x.mapExactFunctor (T.flip.obj o)).comp (Ext.mk₀ (v.inv.app N)) (add_zero n) =
        (Ext.mk₀ (v.inv.app M)).comp x (zero_add n) :=
      (ExtExternal.mapExactFunctor_naturality v.inv x).trans
        (congrArg (fun z => Ext.comp _ z _) (SatakeTheory.mapExactFunctor_id x))
    rw [← Ext.comp_assoc x _ _ (add_zero n) (zero_add q) (by omega), h₁,
      Ext.comp_assoc _ _ _ (zero_add n) h (by omega),
      ← Ext.comp_assoc _ _ _ h (add_zero q) (by omega),
      hτ x h, ExtExternal.zsmul_comp, ExtExternal.comp_zsmul,
      Ext.comp_assoc _ _ _ ((add_comm q n).trans h) (add_zero n) (by omega), h₂]
    refine congrArg _ ?_
    rw [Ext.comp_assoc _ _ _ (zero_add q) ((add_comm q n).trans h) (by omega),
      Ext.comp_assoc _ _ _ (add_zero q) (zero_add n) (by omega)]

end LanglandsSatake

end
