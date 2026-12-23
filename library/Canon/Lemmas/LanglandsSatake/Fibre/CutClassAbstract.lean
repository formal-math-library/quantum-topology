/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Homology.ExtInterchange

/-!
# The class that cuts a family

Let `0 ⟶ P₁ ⟶ P₂ ⟶ 𝟭 ⟶ 0` be functors exact at each object, as tensoring with the extension of
the functions by the operators killing `1` is, and `π : P₁ ⟶ C` a map, as the logarithmic
derivative of a coordinate gives to the sections supported on its zeros. The connecting class
followed by `π` is a class `ε_K ∈ Ext¹(K, C K)` for every `K`: it is natural in maps, it commutes
up to the degree with the classes that an exact functor with exact composite to `C` carries, and
exact functors with comparison maps carry it to the class of their target.

## Main definitions

* `LanglandsSatake.cutClass`

## Main results

* `LanglandsSatake.extClass_mapExactFunctor_comp`: natural short exact sequences and classes.
* `LanglandsSatake.cutClass_naturality`
* `LanglandsSatake.cutClass_mapExactFunctor_comp`
* `LanglandsSatake.mapExactFunctor_cutClass`
-/

universe w w' w'' v v' v'' u u' u''

open CategoryTheory Limits Abelian

noncomputable section

namespace LanglandsSatake

section Sequence

variable {A : Type u} [Category.{v} A] [Abelian A] [EnoughInjectives A] [HasExt.{w} A]
  {D : Type u'} [Category.{v'} D] [Abelian D] [HasExt.{w'} D] {F₁ F₂ F₃ : A ⥤ D}
  [F₁.Additive] [F₂.Additive] [F₃.Additive]
  [PreservesFiniteLimits F₁] [PreservesFiniteLimits F₂] [PreservesFiniteLimits F₃]
  [PreservesFiniteColimits F₁] [PreservesFiniteColimits F₂] [PreservesFiniteColimits F₃]
  {f : F₁ ⟶ F₂} {g : F₂ ⟶ F₃} {z : ∀ Y, f.app Y ≫ g.app Y = 0}
  (h : ∀ Y, (ShortComplex.mk (f.app Y) (g.app Y) (z Y)).ShortExact)

include h in
/-- The connecting classes of a natural short exact sequence of exact functors commute with the
images of classes up to their degree. -/
theorem extClass_mapExactFunctor_comp {X Y : A} {q : ℕ} (a : Ext.{w} X Y q) :
    Ext.comp (X := F₃.obj X) (Y := F₁.obj X) (Z := F₁.obj Y) (h X).extClass
        (a.mapExactFunctor F₁) (add_comm 1 q) =
      (-1 : ℤ) ^ q • Ext.comp (X := F₃.obj X) (Y := F₃.obj Y) (Z := F₁.obj Y)
        (a.mapExactFunctor F₃) (h Y).extClass rfl := by
  induction q generalizing Y with
  | zero =>
    obtain ⟨b, rfl⟩ := (Ext.mk₀_bijective X Y).2 a
    rw [Ext.mapExactFunctor_mk₀, Ext.mapExactFunctor_mk₀, pow_zero, one_smul]
    exact ShortComplex.ShortExact.extClass_naturality (h X) (h Y)
      { τ₁ := F₁.map b, τ₂ := F₂.map b, τ₃ := F₃.map b
        comm₁₂ := f.naturality b, comm₂₃ := g.naturality b }
  | succ q ih =>
    obtain ⟨c, rfl⟩ := ExtExternal.exists_comp_extClass a
    rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_comp]
    have hT := ExtExternal.shortExact_injective Y
    rw [← Ext.comp_assoc _ _ _ (add_comm 1 q) rfl (by omega), ih c, ExtExternal.zsmul_comp,
      Ext.comp_assoc _ _ _ rfl rfl (by omega), Ext.comp_assoc _ _ _ rfl rfl (by omega),
      pow_succ, mul_smul, neg_one_smul]
    refine congrArg ((-1 : ℤ) ^ q • ·) ((congrArg (fun z => Ext.comp _ z rfl)
      (eq_neg_of_add_eq_zero_left ?_)).trans (Ext.comp_neg _ _ _))
    rw [Ext.mapExactFunctor_extClass, Ext.mapExactFunctor_extClass]
    exact ExtExternal.extClass_anticomm h hT

end Sequence

section Cut

variable {M : Type u} [Category.{v} M] [Abelian M] [HasExt.{w} M] {P₁ P₂ C : M ⥤ M}
  {i : P₁ ⟶ P₂} {p : P₂ ⟶ 𝟭 M} {z : ∀ K, i.app K ≫ p.app K = 0}
  (hP : ∀ K, (ShortComplex.mk (i.app K) (p.app K) (z K)).ShortExact) (π : P₁ ⟶ C)

/-- **The cut class** `ε_K ∈ Ext¹(K, C K)`. -/
def cutClass (K : M) : Ext.{w} K (C.obj K) 1 :=
  Ext.comp (X := K) (hP K).extClass (Ext.mk₀ (π.app K)) (add_zero 1)

/-- The cut class is natural. -/
theorem cutClass_naturality {K K' : M} (f : K ⟶ K') :
    (Ext.mk₀ f).comp (cutClass hP π K') (zero_add 1) =
      (cutClass hP π K).comp (Ext.mk₀ (C.map f)) (add_zero 1) := by
  have h := ShortComplex.ShortExact.extClass_naturality (hP K) (hP K')
    { τ₁ := P₁.map f, τ₂ := P₂.map f, τ₃ := f
      comm₁₂ := i.naturality f, comm₂₃ := p.naturality f }
  rw [cutClass, cutClass, ← Ext.comp_assoc_of_third_deg_zero]
  refine (congrArg (fun y => Ext.comp y (Ext.mk₀ (π.app K')) (add_zero 1)) h.symm).trans ?_
  rw [Ext.comp_assoc_of_third_deg_zero, Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀,
    Ext.mk₀_comp_mk₀, π.naturality]

section Classes

variable {A : Type u'} [Category.{v'} A] [Abelian A] [EnoughInjectives A] [HasExt.{w'} A]
  (F : A ⥤ M) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [P₁.Additive] [P₂.Additive] [PreservesFiniteLimits P₁] [PreservesFiniteLimits P₂]
  [PreservesFiniteColimits P₁] [PreservesFiniteColimits P₂] [(F ⋙ C).Additive]
  [PreservesFiniteLimits (F ⋙ C)] [PreservesFiniteColimits (F ⋙ C)]

/-- **The cut commutes with classes**, up to their degree, wherever its target is exact. -/
theorem cutClass_mapExactFunctor_comp {X Y : A} {q : ℕ} (a : Ext.{w'} X Y q) :
    (cutClass hP π (F.obj X)).comp (a.mapExactFunctor (F ⋙ C)) (add_comm 1 q) =
      (-1 : ℤ) ^ q • (a.mapExactFunctor F).comp (cutClass hP π (F.obj Y)) rfl := by
  have := comp_preservesFiniteLimits F P₁
  have := comp_preservesFiniteColimits F P₁
  have := comp_preservesFiniteLimits F P₂
  have := comp_preservesFiniteColimits F P₂
  have h := extClass_mapExactFunctor_comp (F₁ := F ⋙ P₁) (F₂ := F ⋙ P₂) (F₃ := F)
    (f := Functor.whiskerLeft F i) (g := Functor.whiskerLeft F p) (fun Z => hP (F.obj Z)) a
  have hn := ExtExternal.mapExactFunctor_naturality (Functor.whiskerLeft F π) a
  rw [cutClass, Ext.comp_assoc_of_second_deg_zero]
  refine (congrArg (fun y => Ext.comp (hP (F.obj X)).extClass y (add_comm 1 q)) hn.symm).trans ?_
  rw [← Ext.comp_assoc _ _ _ (add_comm 1 q) (add_zero q) (by omega)]
  refine (congrArg (fun y => Ext.comp y (Ext.mk₀ (π.app (F.obj Y))) (add_zero (q + 1))) h).trans ?_
  rw [ExtExternal.zsmul_comp, cutClass, Ext.comp_assoc _ _ _ rfl (add_zero 1) (by omega)]

end Classes

section Compatibility

variable {M' : Type u'} [Category.{v'} M'] [Abelian M'] [HasExt.{w'} M'] {Q₁ Q₂ C' : M' ⥤ M'}
  {i' : Q₁ ⟶ Q₂} {p' : Q₂ ⟶ 𝟭 M'} {z' : ∀ K, i'.app K ≫ p'.app K = 0}
  (hQ : ∀ K, (ShortComplex.mk (i'.app K) (p'.app K) (z' K)).ShortExact) (π' : Q₁ ⟶ C')
  (G : M ⥤ M') [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]

/-- **Exact functors with comparison maps carry the cut to the cut.** -/
theorem mapExactFunctor_cutClass (K : M) (t₁ : G.obj (P₁.obj K) ⟶ Q₁.obj (G.obj K))
    (t₂ : G.obj (P₂.obj K) ⟶ Q₂.obj (G.obj K)) (t : G.obj (C.obj K) ⟶ C'.obj (G.obj K))
    (hi : G.map (i.app K) ≫ t₂ = t₁ ≫ i'.app (G.obj K))
    (hp : t₂ ≫ p'.app (G.obj K) = G.map (p.app K))
    (hπ : G.map (π.app K) ≫ t = t₁ ≫ π'.app (G.obj K)) :
    ((cutClass hP π K).mapExactFunctor G).comp (Ext.mk₀ t) (add_zero 1) =
      cutClass hQ π' (G.obj K) := by
  have h := ShortComplex.ShortExact.extClass_naturality ((hP K).map_of_exact G) (hQ (G.obj K))
    { τ₁ := t₁, τ₂ := t₂, τ₃ := 𝟙 _
      comm₁₂ := hi.symm, comm₂₃ := hp.trans (Category.comp_id _).symm }
  replace h := h.trans (Ext.mk₀_id_comp _)
  have e : (cutClass hP π K).mapExactFunctor G =
      Ext.comp (X := G.obj K) ((hP K).map_of_exact G).extClass (Ext.mk₀ (G.map (π.app K)))
        (add_zero 1) := by
    rw [cutClass, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀, Ext.mapExactFunctor_extClass]
    rfl
  refine (congrArg (fun y => Ext.comp y (Ext.mk₀ t) (add_zero 1)) e).trans ?_
  refine (Ext.comp_assoc_of_third_deg_zero _ _ _ _).trans ?_
  refine (congrArg
    (fun y => Ext.comp (X := G.obj K) ((hP K).map_of_exact G).extClass y (add_zero 1))
    ((Ext.mk₀_comp_mk₀ _ _).trans ((congrArg Ext.mk₀ hπ).trans
      (Ext.mk₀_comp_mk₀ t₁ (π'.app (G.obj K))).symm))).trans ?_
  refine (Ext.comp_assoc_of_third_deg_zero _ _ _ _).symm.trans ?_
  exact congrArg (fun y => Ext.comp y (Ext.mk₀ (π'.app (G.obj K))) (add_zero 1)) h

end Compatibility

end Cut

end LanglandsSatake

end
