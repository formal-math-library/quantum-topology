import Canon.Lemmas.StatementNotions.WebsterWilliamson.DerivedMapComparison
import Canon.Lemmas.StatementNotions.WebsterWilliamson.DerivedOperator

/-!
# Squares of exact functors on derived categories

Let `T` and `T'` be exact functors, and `V` an exact functor with a map `τ : V ⋙ T' ⟶ T ⋙ V`. This
gives maps from `T' (V K)` to `V (T K)` for bounded below complexes `K`. They turn maps from `T K`
to `L` into maps from `T' (V K)` to `V L`.

## Main definitions and results

* `FurtherNotions.WebsterWilliamson.exchangeMap τ`: the maps of complexes.
* `FurtherNotions.WebsterWilliamson.exchangeMap_naturality`
* `FurtherNotions.WebsterWilliamson.bijective_exchangeMap`: a criterion for a bijection of the maps to
  `L` and to `V L`.
-/

open CategoryTheory Limits DerivedCategory WebsterWilliamson StatementNotions.WebsterWilliamson

noncomputable section

namespace FurtherNotions.WebsterWilliamson

section

variable {C : Type*} [Category* C]

theorem comp_eq_of_squares {a b c d e f g : C} {p : a ⟶ b} {q : b ⟶ c} {r : c ⟶ d} {u : d ⟶ e}
    {s : c ⟶ e} {t : b ⟶ f} {w : f ⟶ e} {x : a ⟶ g} {y : g ⟶ f} (h₁ : r ≫ u = s)
    (h₂ : q ≫ s = t ≫ w) (h₃ : p ≫ t = x ≫ y) : (p ≫ q ≫ r) ≫ u = x ≫ y ≫ w := by
  rw [Category.assoc, Category.assoc, h₁, h₂, reassoc_of% h₃]

theorem left_square {a b c d e f g b' b'' c' d' f' h : C} {p : a ⟶ b} {s : b ⟶ c} {q : c ⟶ d}
    {t : d ⟶ e} {z : e ⟶ f} {w : f ⟶ g} {y : b ⟶ b'} {s' : b' ⟶ c'} {q' : c' ⟶ d'} {t₁ : d ⟶ d'}
    {t₂ : d' ⟶ f'} {t₃ : f' ⟶ f} {w' : f' ⟶ h} {m : h ⟶ g} {k : b' ⟶ b''} {n : b'' ⟶ h}
    {x : a ⟶ b''} (h₁ : t ≫ z = t₁ ≫ t₂ ≫ t₃) (h₂ : (s ≫ q) ≫ t₁ = y ≫ s' ≫ q')
    (h₃ : t₃ ≫ w = w' ≫ m) (h₄ : s' ≫ q' ≫ t₂ ≫ w' = k ≫ n) (h₅ : p ≫ y ≫ k = x) :
    (p ≫ s ≫ q ≫ t) ≫ z ≫ w = x ≫ n ≫ m := by
  have h₆ := h₂ =≫ (t₂ ≫ w' ≫ m)
  have h₇ := h₄ =≫ m
  simp only [Category.assoc] at h₆ h₇
  simp only [Category.assoc, reassoc_of% h₁, h₃, h₆, h₇, reassoc_of% h₅]

theorem right_square {a b c c' d d' e f g : C} {s : a ⟶ b} {p : b ⟶ c} {q : c ⟶ d} {z₁ : d ⟶ d'}
    {z₂ : d' ⟶ e} {w : e ⟶ f} {y : c ⟶ c'} {q' : c' ⟶ d'} {v : c' ⟶ f} {k : b ⟶ f} {x : a ⟶ g}
    {n : g ⟶ f} (h₁ : y ≫ q' = q ≫ z₁) (h₂ : q' ≫ z₂ ≫ w = v) (h₃ : p ≫ y ≫ v = k)
    (h₄ : s ≫ k = x ≫ n) : (s ≫ p ≫ q) ≫ (z₁ ≫ z₂) ≫ w = x ≫ n := by
  simp only [Category.assoc, ← reassoc_of% h₁, h₂, h₃, h₄]

theorem map_square {D : Type*} [Category* D] (F : C ⥤ D) {a b c d e f : C} {p : a ⟶ b} {q : b ⟶ c}
    {r : c ⟶ d} {x : a ⟶ e} {y : e ⟶ f} {z : f ⟶ d} (h : p ≫ q ≫ r = x ≫ y ≫ z) :
    F.map p ≫ F.map q ≫ F.map r = F.map x ≫ F.map y ≫ F.map z := by
  simp only [← F.map_comp, h]

theorem square_comp {a b c d e f : C} {s : a ⟶ b} {q : b ⟶ c} {t : c ⟶ d} {w : d ⟶ e} {k : a ⟶ f}
    {n : f ⟶ e} {m : b ⟶ e} (h₁ : q ≫ t ≫ w = m) (h₂ : s ≫ m = k ≫ n) :
    s ≫ q ≫ t ≫ w = k ≫ n := by
  rw [h₁, h₂]

theorem conj_square {a a' b b' c c' d d' e : C} {p : a ⟶ a'} {s' : a' ⟶ b'} {q' : b' ⟶ c'}
    {t : c' ⟶ d} {s : a ⟶ b} {q : b ⟶ c} {m : c ⟶ d} {u : c ⟶ e} {v : d ⟶ d'} {n : e ⟶ d'}
    {w : c' ⟶ d'} (h₁ : p ≫ s' ≫ q' ≫ t = s ≫ q ≫ m) (h₂ : u ≫ n = m ≫ v) (h₃ : w = t ≫ v) :
    (s ≫ q ≫ u) ≫ n = p ≫ s' ≫ q' ≫ w := by
  have h₄ := h₁ =≫ v
  simp only [Category.assoc] at h₄
  rw [h₃, h₄, Category.assoc, Category.assoc, h₂]

theorem natural_square {a b c d e f g a' b' c' g' h' : C} {p : a ⟶ b} {q : b ⟶ c} {p' : a ⟶ b'}
    {q' : b' ⟶ c} {y : c ⟶ d} {z : d ⟶ e} {x : b ⟶ f} {u : f ⟶ g} {v : g ⟶ e} {r : a ⟶ a'}
    {s : a' ⟶ f} {t : a' ⟶ c'} {w : c' ⟶ g} {m : b' ⟶ g'} {n : g' ⟶ d} {l : g' ⟶ h'} {o : h' ⟶ e}
    {i : c' ⟶ h'} (h₁ : q ≫ y ≫ z = x ≫ u ≫ v) (h₂ : p ≫ x = r ≫ s) (h₃ : s ≫ u = t ≫ w)
    (h₄ : q' ≫ y = m ≫ n) (h₅ : n ≫ z = l ≫ o) (h₆ : p' ≫ m ≫ l = r ≫ t ≫ i)
    (h₇ : w ≫ v = i ≫ o) : (p ≫ q) ≫ y ≫ z = (p' ≫ q') ≫ y ≫ z := by
  have h₈ := h₆ =≫ o
  simp only [Category.assoc] at h₈
  rw [Category.assoc, h₁, reassoc_of% h₂, reassoc_of% h₃, h₇, Category.assoc, reassoc_of% h₄, h₅,
    h₈]

end

section

variable {A B C : Type*} [Category* A] [Category* B] [Category* C] [Abelian A] [Abelian B]
  [Abelian C] [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory C] (F : A ⥤ B)
  (G : B ⥤ C) [F.Additive] [G.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G] [PreservesFiniteLimits (F ⋙ G)]
  [PreservesFiniteColimits (F ⋙ G)]

/-- The composite of exact functors on bounded below derived categories, on the class of a
complex. -/
theorem mapDerivedPlusComp_hom_app_Qh (K : HomotopyCategory.Plus A) :
    (F.mapDerivedPlusComp G).hom.app (Plus.Qh.obj K) ≫
      G.mapDerivedPlus.map (F.mapDerivedPlusFactors.hom.app K) ≫
        G.mapDerivedPlusFactors.hom.app (F.mapHomotopyCategoryPlus.obj K) =
      (F ⋙ G).mapDerivedPlusFactors.hom.app K := by
  rw [← mapDerivedPlusComp_app_Qh]
  exact Iso.hom_inv_id_app_assoc (F.mapDerivedPlusComp G) _ _

end

variable {A A' B : Type*} [Category* A] [Category* A'] [Category* B] [Abelian A] [Abelian A']
  [Abelian B] [HasDerivedCategory A] [HasDerivedCategory A'] [HasDerivedCategory B] {V : A ⥤ A'}
  [V.Additive] [PreservesFiniteLimits V] [PreservesFiniteColimits V]

section

variable {T : A ⥤ A} {T' : A' ⥤ A'} [T.Additive] [PreservesFiniteLimits T]
  [PreservesFiniteColimits T] [T'.Additive] [PreservesFiniteLimits T'] [PreservesFiniteColimits T']
  (τ : V ⋙ T' ⟶ T ⋙ V)

/-- A map of composites of exact functors, on bounded below derived categories. -/
def exchangeMap :
    V.mapDerivedPlus ⋙ T'.mapDerivedPlus ⟶ T.mapDerivedPlus ⋙ V.mapDerivedPlus :=
  (V.mapDerivedPlusComp T').inv ≫ NatTrans.mapDerivedPlus τ ≫ (T.mapDerivedPlusComp V).hom

theorem exchangeMap_app_Qh (K : HomotopyCategory.Plus A) : (exchangeMap τ).app (Plus.Qh.obj K) ≫
    V.mapDerivedPlus.map (T.mapDerivedPlusFactors.hom.app K) ≫
      V.mapDerivedPlusFactors.hom.app (T.mapHomotopyCategoryPlus.obj K) =
    T'.mapDerivedPlus.map (V.mapDerivedPlusFactors.hom.app K) ≫
      T'.mapDerivedPlusFactors.hom.app (V.mapHomotopyCategoryPlus.obj K) ≫
        Plus.Qh.map ((homotopyMap τ).app K) :=
  comp_eq_of_squares (mapDerivedPlusComp_hom_app_Qh T V K) (mapDerivedPlus_app_Qh τ K)
    (mapDerivedPlusComp_app_Qh V T' K)

variable {H : A' ⥤ B} [H.Additive] [PreservesFiniteLimits H] [PreservesFiniteColimits H]
  (σ : V ⋙ H ⟶ T ⋙ V ⋙ H) (σ' : H ⟶ T' ⋙ H)
  (h : ∀ M, σ'.app (V.obj M) ≫ H.map (τ.app M) = σ.app M)

include h

theorem comp_exchangeMap (K : Plus A) : (V.mapDerivedPlusComp H).hom.app K ≫
    (NatTrans.mapDerivedPlus σ').app (V.mapDerivedPlus.obj K) ≫
      (T'.mapDerivedPlusComp H).hom.app _ ≫ H.mapDerivedPlus.map ((exchangeMap τ).app K) =
    (NatTrans.mapDerivedPlus σ).app K ≫ (T.mapDerivedPlusComp (V ⋙ H)).hom.app K ≫
      (V.mapDerivedPlusComp H).hom.app (T.mapDerivedPlus.obj K) := by
  let α : (V ⋙ H).mapDerivedPlus ⟶ (T.mapDerivedPlus ⋙ V.mapDerivedPlus) ⋙ H.mapDerivedPlus :=
    (V.mapDerivedPlusComp H).hom ≫ Functor.whiskerLeft V.mapDerivedPlus
      (NatTrans.mapDerivedPlus σ' ≫ (T'.mapDerivedPlusComp H).hom) ≫
        Functor.whiskerRight (exchangeMap τ) H.mapDerivedPlus
  let β : (V ⋙ H).mapDerivedPlus ⟶ (T.mapDerivedPlus ⋙ V.mapDerivedPlus) ⋙ H.mapDerivedPlus :=
    NatTrans.mapDerivedPlus σ ≫ (T.mapDerivedPlusComp (V ⋙ H)).hom ≫
      Functor.whiskerLeft T.mapDerivedPlus (V.mapDerivedPlusComp H).hom
  have h' : α = β := Localization.natTrans_ext Plus.Qh (HomotopyCategory.Plus.quasiIso A) fun K ↦ by
    let z := H.mapDerivedPlus.map (V.mapDerivedPlus.map (T.mapDerivedPlusFactors.hom.app K)) ≫
      H.mapDerivedPlus.map (V.mapDerivedPlusFactors.hom.app (T.mapHomotopyCategoryPlus.obj K))
    let w := H.mapDerivedPlusFactors.hom.app
      (V.mapHomotopyCategoryPlus.obj (T.mapHomotopyCategoryPlus.obj K))
    refine (congrArg (_ ≫ ·) (Category.assoc _ _ _)).trans ?_
    rw [← cancel_mono (z ≫ w)]
    refine (left_square (map_square H.mapDerivedPlus (exchangeMap_app_Qh τ K))
      ((NatTrans.mapDerivedPlus σ' ≫ (T'.mapDerivedPlusComp H).hom).naturality
        (V.mapDerivedPlusFactors.hom.app K)).symm
      (H.mapDerivedPlusFactors.hom.naturality ((homotopyMap τ).app K))
      (square_comp (mapDerivedPlusComp_hom_app_Qh T' H (V.mapHomotopyCategoryPlus.obj K))
        (mapDerivedPlus_app_Qh σ' (V.mapHomotopyCategoryPlus.obj K)))
      (mapDerivedPlusComp_hom_app_Qh V H K)).trans (.trans (congrArg (_ ≫ ·) ?_)
        (right_square ((V.mapDerivedPlusComp H).hom.naturality
          (T.mapDerivedPlusFactors.hom.app K)) (mapDerivedPlusComp_hom_app_Qh V H _)
            (mapDerivedPlusComp_hom_app_Qh T (V ⋙ H) K) (mapDerivedPlus_app_Qh σ K)).symm)
    obtain ⟨K, hK⟩ := K
    obtain ⟨K, rfl⟩ := HomotopyCategory.quotient_obj_surjective K
    refine (Plus.Qh.map_comp _ _).symm.trans (congrArg Plus.Qh.map (ObjectProperty.hom_ext _
      (((HomotopyCategory.quotient B (.up ℤ)).map_comp _ _).symm.trans ?_)))
    exact congrArg (HomotopyCategory.quotient B (.up ℤ)).map
      (HomologicalComplex.hom_ext _ _ fun i ↦ h (K.X i))
  exact (congrArg (_ ≫ ·) (Category.assoc _ _ _)).symm.trans congr(($h').app K)

/-- Let the maps from `T K` to `L` and from `T' (V K)` to `V L` be those between the values of an
exact functor. Then they correspond to each other. -/
theorem bijective_exchangeMap {K L : Plus A}
    (h₁ : Function.Bijective fun f : T.mapDerivedPlus.obj K ⟶ L ↦
      (NatTrans.mapDerivedPlus σ).app K ≫ (T.mapDerivedPlusComp (V ⋙ H)).hom.app K ≫
        (V ⋙ H).mapDerivedPlus.map f)
    (h₂ : Function.Bijective fun f : T'.mapDerivedPlus.obj (V.mapDerivedPlus.obj K) ⟶
      V.mapDerivedPlus.obj L ↦ (NatTrans.mapDerivedPlus σ').app (V.mapDerivedPlus.obj K) ≫
        (T'.mapDerivedPlusComp H).hom.app _ ≫ H.mapDerivedPlus.map f) :
    Function.Bijective fun f : T.mapDerivedPlus.obj K ⟶ L ↦
      (exchangeMap τ).app K ≫ V.mapDerivedPlus.map f := by
  refine (Function.Bijective.of_comp_iff' h₂ _).1 ?_
  let e := V.mapDerivedPlusComp H
  exact Eq.mp (congrArg Function.Bijective (funext fun f ↦ ((e.app K).inv_comp_eq).2
    (conj_square (comp_exchangeMap τ σ σ' h K) (e.hom.naturality f)
      (H.mapDerivedPlus.map_comp _ _)))) (((e.app K).homCongr (e.app L)).bijective.comp h₁)

end

variable {T₁ T₂ : A ⥤ A} {T₁' T₂' : A' ⥤ A'} [T₁.Additive] [PreservesFiniteLimits T₁]
  [PreservesFiniteColimits T₁] [T₂.Additive] [PreservesFiniteLimits T₂]
  [PreservesFiniteColimits T₂] [T₁'.Additive] [PreservesFiniteLimits T₁']
  [PreservesFiniteColimits T₁'] [T₂'.Additive] [PreservesFiniteLimits T₂']
  [PreservesFiniteColimits T₂'] (τ₁ : V ⋙ T₁' ⟶ T₁ ⋙ V) (τ₂ : V ⋙ T₂' ⟶ T₂ ⋙ V) (α : T₁ ⟶ T₂)
  (α' : T₁' ⟶ T₂') (h : ∀ M, α'.app (V.obj M) ≫ τ₂.app M = τ₁.app M ≫ V.map (α.app M))

include h in
theorem exchangeMap_naturality (K : Plus A) :
    (NatTrans.mapDerivedPlus α').app (V.mapDerivedPlus.obj K) ≫ (exchangeMap τ₂).app K =
      (exchangeMap τ₁).app K ≫ V.mapDerivedPlus.map ((NatTrans.mapDerivedPlus α).app K) := by
  have h' : Functor.whiskerLeft V.mapDerivedPlus (NatTrans.mapDerivedPlus α') ≫ exchangeMap τ₂ =
      exchangeMap τ₁ ≫ Functor.whiskerRight (NatTrans.mapDerivedPlus α) V.mapDerivedPlus :=
    Localization.natTrans_ext Plus.Qh (HomotopyCategory.Plus.quasiIso A) fun K ↦ by
      let y := V.mapDerivedPlus.map (T₂.mapDerivedPlusFactors.hom.app K)
      let z := V.mapDerivedPlusFactors.hom.app (T₂.mapHomotopyCategoryPlus.obj K)
      rw [← cancel_mono (y ≫ z)]
      refine natural_square (exchangeMap_app_Qh τ₂ K)
        ((NatTrans.mapDerivedPlus α').naturality (V.mapDerivedPlusFactors.hom.app K)).symm
        (mapDerivedPlus_app_Qh α' (V.mapHomotopyCategoryPlus.obj K))
        ((V.mapDerivedPlus.map_comp _ _).symm.trans ((congrArg V.mapDerivedPlus.map
          (mapDerivedPlus_app_Qh α K)).trans (V.mapDerivedPlus.map_comp _ _)))
        (V.mapDerivedPlusFactors.hom.naturality ((homotopyMap α).app K))
        (exchangeMap_app_Qh τ₁ K) ?_
      refine (Plus.Qh.map_comp _ _).symm.trans (.trans ?_ (Plus.Qh.map_comp _ _))
      obtain ⟨K, hK⟩ := K
      obtain ⟨K, rfl⟩ := HomotopyCategory.quotient_obj_surjective K
      refine congrArg Plus.Qh.map (ObjectProperty.hom_ext _
        (((HomotopyCategory.quotient A' (.up ℤ)).map_comp _ _).symm.trans
          (.trans ?_ ((HomotopyCategory.quotient A' (.up ℤ)).map_comp _ _))))
      exact congrArg (HomotopyCategory.quotient A' (.up ℤ)).map
        (HomologicalComplex.hom_ext _ _ fun i ↦ h (K.X i))
  exact congr(($h').app K)

end FurtherNotions.WebsterWilliamson
