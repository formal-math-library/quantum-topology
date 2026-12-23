import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Levelwise.TorsionExtensions
import Canon.Lemmas.StatementNotions.WebsterWilliamson.InverseImageCoherence

/-!
# Functors that are bijective up to multiples

A functor of additive categories is bijective on the maps between two objects up to powers of a
number `c`, if powers of `c` kill the maps that vanish, and a multiple by a power of `c` of every
map has a preimage. An exact functor of abelian categories has this property in all degrees of the
derived category, if it has it for extensions.

## Main definitions

* `FurtherNotions.WebsterWilliamson.IsTorsionBijective F c X Y`: the functor `F` on the maps from `X` to
  `Y`.

## Main results

* `FurtherNotions.WebsterWilliamson.isTorsionBijective_mapDerivedPlus`: derived categories.
-/

open CategoryTheory Abelian Limits DerivedCategory

universe w w' v v' u u'

namespace FurtherNotions.WebsterWilliamson

section

variable {C D E : Type*} [Category* C] [Category* D] [Category* E] [Preadditive C] [Preadditive D]
  [Preadditive E]

/-- The functor `F` is bijective up to powers of `c` on the maps from `X` to `Y`. -/
structure IsTorsionBijective (F : C ⥤ D) (c : ℕ) (X Y : C) : Prop where
  /-- Powers of `c` kill the maps that vanish. -/
  injective {f : X ⟶ Y} (hf : F.map f = 0) : ∃ m : ℕ, c ^ m • f = 0
  /-- The multiple of every map by a power of `c` has a preimage. -/
  surjective (g : F.obj X ⟶ F.obj Y) : ∃ (m : ℕ) (f : X ⟶ Y), F.map f = c ^ m • g

namespace IsTorsionBijective

variable {F : C ⥤ D} {c : ℕ} {X Y : C}

theorem of_iso (h : IsTorsionBijective F c X Y) {X' Y' : C} (e : X ≅ X') (e' : Y ≅ Y') :
    IsTorsionBijective F c X' Y' where
  injective {f} hf := by
    obtain ⟨m, hm⟩ := h.injective (f := e.hom ≫ f ≫ e'.inv) (by simp [hf])
    exact ⟨m, by
      rw [← cancel_epi e.hom, ← cancel_mono e'.inv, Preadditive.comp_nsmul, Preadditive.nsmul_comp,
        Category.assoc, hm, comp_zero, zero_comp]⟩
  surjective g := by
    obtain ⟨m, f, hf⟩ := h.surjective (F.map e.hom ≫ g ≫ F.map e'.inv)
    refine ⟨m, e.inv ≫ f ≫ e'.hom, ?_⟩
    rw [F.map_comp, F.map_comp, hf]
    simp [← F.map_comp, ← F.map_comp_assoc]

theorem of_natIso (h : IsTorsionBijective F c X Y) {F' : C ⥤ D} (e : F ≅ F') :
    IsTorsionBijective F' c X Y where
  injective {f} hf := h.injective (by
    rw [← cancel_mono (e.hom.app Y), e.hom.naturality, hf, comp_zero, zero_comp])
  surjective g := by
    obtain ⟨m, f, hf⟩ := h.surjective (e.hom.app X ≫ g ≫ e.inv.app Y)
    refine ⟨m, f, ?_⟩
    rw [← cancel_epi (e.hom.app X), ← e.hom.naturality, hf]
    simp

theorem of_comp_right {G : D ⥤ E} [G.Full] [G.Faithful] [G.Additive]
    (h : IsTorsionBijective (F ⋙ G) c X Y) : IsTorsionBijective F c X Y where
  injective hf := h.injective ((congrArg G.map hf).trans (G.map_zero _ _))
  surjective g := by
    obtain ⟨m, f, hf⟩ := h.surjective (G.map g)
    exact ⟨m, f, G.map_injective (hf.trans (G.map_nsmul).symm)⟩

theorem comp_left {G : E ⥤ C} [G.Full] [G.Faithful] [G.Additive] {X Y : E}
    (h : IsTorsionBijective F c (G.obj X) (G.obj Y)) : IsTorsionBijective (G ⋙ F) c X Y where
  injective {f} hf := by
    obtain ⟨m, hm⟩ := h.injective hf
    exact ⟨m, G.map_injective (G.map_nsmul.trans (hm.trans (G.map_zero _ _).symm))⟩
  surjective g := by
    obtain ⟨m, f, hf⟩ := h.surjective g
    exact ⟨m, G.preimage f, (congrArg F.map (G.map_preimage f)).trans hf⟩

theorem comp {G : D ⥤ E} [F.Additive] [G.Additive] (h : IsTorsionBijective F c X Y)
    (h' : IsTorsionBijective G c (F.obj X) (F.obj Y)) : IsTorsionBijective (F ⋙ G) c X Y where
  injective {f} hf := by
    obtain ⟨m, hm⟩ := h'.injective hf
    obtain ⟨l, hl⟩ := h.injective (F.map_nsmul.trans hm)
    exact ⟨l + m, by rw [pow_add, mul_smul, hl]⟩
  surjective g := by
    obtain ⟨m, f, hf⟩ := h'.surjective g
    obtain ⟨l, f', hf'⟩ := h.surjective f
    exact ⟨l + m, f', (congrArg G.map hf').trans (by rw [G.map_nsmul, hf, pow_add, mul_smul])⟩

end IsTorsionBijective

end

variable {A : Type u} [Category.{v} A] [Abelian A] [HasExt.{w} A] {C : Type u'} [Category.{v'} C]
  [Abelian C] [HasExt.{w'} C] {i : A ⥤ C} [i.Additive] [PreservesFiniteLimits i]
  [PreservesFiniteColimits i] {c : ℕ} {M N : A}

theorem extMap_id {n : ℕ} (x : Ext M N n) :
    extMap i (𝟙 (i.obj M)) N n x = x.mapExactFunctor i := by
  rw [extMap_apply, Ext.mk₀_id_comp]

variable [HasDerivedCategory A] [HasDerivedCategory C]

omit [HasExt.{w} A] in
theorem eq_zero_of_neg {n : ℤ} (hn : n < 0)
    (f : (singleFunctor A 0).obj M ⟶ ((singleFunctor A 0).obj N)⟦n⟧) : f = 0 :=
  have := TStructure.t.isGE_shift ((singleFunctor A 0).obj N) 0 n (-n) (by lia)
  TStructure.t.zero f 0 (-n) (by lia)

theorem isTorsionBijective_mapDerivedCategory (h : IsExtBijective i c (𝟙 (i.obj M)) N) (n : ℤ) :
    IsTorsionBijective i.mapDerivedCategory c ((singleFunctor A 0).obj M)
      (((singleFunctor A 0).obj N)⟦n⟧) := by
  let Φ := i.mapDerivedCategory
  let s := i.mapDerivedCategorySingleFunctor 0
  have key {X Y Z W U : DerivedCategory C} (a : X ≅ Y) {f g : Y ⟶ Z} (b : Z ≅ W) (d : W ≅ U)
      (r : ℕ) (h : a.hom ≫ (f ≫ b.hom) ≫ d.hom = r • (a.hom ≫ (g ≫ b.hom) ≫ d.hom)) :
      f = r • g := by
    rw [← Preadditive.comp_nsmul, ← Preadditive.nsmul_comp, ← Preadditive.nsmul_comp,
      cancel_epi, cancel_mono, cancel_mono] at h
    exact h
  obtain hn | hn := lt_or_ge n 0
  · exact ⟨fun {f} _ ↦ ⟨0, by rw [eq_zero_of_neg hn f, smul_zero]⟩, fun g ↦ ⟨0, 0,
      key (s.symm.app M) ((Φ.commShiftIso n).app _) ((shiftFunctor _ n).mapIso (s.app N)) _
        ((eq_zero_of_neg hn _).trans (eq_zero_of_neg hn _).symm)⟩⟩
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hn
    constructor
    · intro f hf
      obtain ⟨x, rfl⟩ := Ext.homAddEquiv.surjective f
      have hx : x.mapExactFunctor i = 0 := Ext.homAddEquiv.injective (by
        refine (x.mapExactFunctor_hom i).trans ?_
        rw [ShiftedHom.map]
        refine Eq.trans ?_ (map_zero _).symm
        exact (congr(_ ≫ ($hf ≫ _) ≫ _)).trans (by simp))
      obtain ⟨m, hm⟩ := h.injective ((extMap_id x).trans hx)
      exact ⟨m, (map_nsmul _ _ _).symm.trans ((congrArg Ext.homAddEquiv hm).trans (map_zero _))⟩
    · intro g
      obtain ⟨y, hy⟩ := Ext.homAddEquiv.surjective
        (s.inv.app M ≫ (g ≫ (Φ.commShiftIso (n : ℤ)).hom.app _) ≫
          (shiftFunctor _ (n : ℤ)).map (s.hom.app N))
      obtain ⟨m, x, hx⟩ := h.surjective y
      refine ⟨m, Ext.homAddEquiv x, ?_⟩
      rw [extMap_id] at hx
      have := (x.mapExactFunctor_hom i).symm.trans (congrArg Ext.homAddEquiv hx)
      rw [map_nsmul, hy] at this
      exact key (s.symm.app M) ((Φ.commShiftIso (n : ℤ)).app _)
        ((shiftFunctor _ (n : ℤ)).mapIso (s.app N)) _ this

theorem isTorsionBijective_mapDerivedPlus (h : IsExtBijective i c (𝟙 (i.obj M)) N) (n : ℤ) :
    IsTorsionBijective i.mapDerivedPlus c ((Plus.singleFunctor A 0).obj M)
      (((Plus.singleFunctor A 0).obj N)⟦n⟧) := by
  have h₁ : IsTorsionBijective i.mapDerivedCategory c
      (Plus.ι.obj ((Plus.singleFunctor A 0).obj M))
        (Plus.ι.obj (((Plus.singleFunctor A 0).obj N)⟦n⟧)) :=
    (isTorsionBijective_mapDerivedCategory h n).of_iso (.refl _)
      ((Plus.ι.commShiftIso n).symm.app ((Plus.singleFunctor A 0).obj N))
  exact (h₁.comp_left.of_natIso
    (StatementNotions.WebsterWilliamson.mapDerivedPlusι i).symm).of_comp_right

end FurtherNotions.WebsterWilliamson
