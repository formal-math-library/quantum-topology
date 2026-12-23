import Canon.InfinityCat.CoCartesianSections
import Canon.Lemmas.InfinityCat.CoCartesianSections
import Canon.Lemmas.InfinityCat.CoCartesianQuasicategoryBase
import Canon.Lemmas.InfinityCat.SliceLifting
import Canon.Lemmas.InfinityCat.StronglyInitialContraction
import Canon.Lemmas.InfinityCat.StronglyInitialExtension

/-!
# CoCartesian sections over a base with a strongly initial vertex

Let `q : X ⟶ S` be a coCartesian fibration over a quasicategory, `P` a simplicial set with a
contraction onto a vertex `v₀`, for instance one in which `v₀` is strongly initial, and
`g : P ⊗ Z ⟶ S`.  The sections of `q` over `g` that send every edge in the direction of `P` to a
coCartesian edge form a simplicial set over `Z`, and evaluation at `v₀` is a trivial fibration
from it to the pullback of `q` along `g` at `v₀` (Lurie, *Higher topos theory*, Proposition
4.3.2.15 for the inclusion of an initial vertex).

## Main results

* `InfinityCat.IsCoCartesianFibration.exists_evaluation_trivialFibration_of_contraction`
* `InfinityCat.IsCoCartesianFibration.exists_evaluation_trivialFibration_of_isStronglyInitial`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open MorphismProperty

namespace InfinityCat

variable {P : SSet.{u}}

variable {v₀ : P _⦋0⦌} {c : P ⊗ Δ[1] ⟶ P}

/-- A contraction that is stationary at its centre fixes the simplices at the centre. -/
theorem app_const_of_contraction
    (hcv : lift (SSet.const v₀) (𝟙 Δ[1]) ≫ c = SSet.const v₀) {Δ : SimplexCategoryᵒᵖ}
    (t : (Δ[1] : SSet.{u}).obj Δ) (a : P.obj Δ) :
    c.app Δ ((SSet.const v₀ : P ⟶ P).app Δ a, t) = (SSet.const v₀ : P ⟶ P).app Δ a :=
  congrArg (fun φ : (Δ[1] : SSet.{u}) ⟶ P => φ.app Δ t) hcv

variable {X S Z K L : SSet.{u}} {q : X ⟶ S}

/-- A family of objects indexed by a contractible simplicial set and by a parameter, with
coCartesian edges in the direction of the index, extends along a monomorphism of parameters with
prescribed values at the centre of the contraction. -/
theorem IsCoCartesianFibration.exists_family_extension_of_contraction [Quasicategory S]
    (hq : IsCoCartesianFibration q)
    (hc₀ : ι₀ ≫ c = SSet.const v₀) (hc₁ : ι₁ ≫ c = 𝟙 P)
    (hcv : lift (SSet.const v₀) (𝟙 Δ[1]) ≫ c = SSet.const v₀) (i : K ⟶ L) [Mono i] (f : P ⊗ L ⟶ S)
    (u : P ⊗ K ⟶ X) (v : L ⟶ X) (hu : u ≫ q = P ◁ i ≫ f)
    (hv : v ≫ q = lift (SSet.const v₀) (𝟙 L) ≫ f)
    (huv : lift (SSet.const v₀) (𝟙 K) ≫ u = i ≫ v)
    (hedge : ∀ (e : P _⦋1⦌) (k : K _⦋0⦌),
      IsCoCartesianEdge q (u.app _ (e, K.σ 0 k))) :
    ∃ w : P ⊗ L ⟶ X, w ≫ q = f ∧ P ◁ i ≫ w = u ∧
      lift (SSet.const v₀) (𝟙 L) ≫ w = v ∧
        ∀ (e : P _⦋1⦌) (l : L _⦋0⦌), IsCoCartesianEdge q (w.app _ (e, L.σ 0 l)) := by
  have := hq.1
  let z₀ : L ⟶ P ⊗ L := lift (SSet.const v₀) (𝟙 L)
  let A₁ := Subcomplex.range (P ◁ i)
  let A₂ := Subcomplex.range z₀
  have : Mono z₀ := mono_of_mono_fac (lift_snd _ _ : z₀ ≫ snd _ _ = 𝟙 L)
  have : Mono (P ◁ i) := (NatTrans.mono_iff_mono_app _).2 fun Δ =>
    (mono_iff_injective _).2 fun a b h => Prod.ext (congrArg Prod.fst h :)
      ((mono_iff_injective (i.app Δ)).1 inferInstance (congrArg Prod.snd h :))
  obtain ⟨uM, uM₁', uM₂⟩ := exists_map_on_union (P ◁ i) z₀ u v (by
    rintro Δ ⟨a, k⟩ l h
    obtain rfl : a = (SSet.const v₀ : K ⟶ P).app Δ k :=
      (congrArg Prod.fst h :)
    obtain rfl : i.app Δ k = l := (congrArg Prod.snd h :)
    exact ConcreteCategory.congr_hom (NatTrans.congr_app huv Δ) k)
  have uM₁ : ∀ {Δ} (a : (P).obj Δ) (k : K.obj Δ) (h),
      uM.app Δ ⟨(a, i.app Δ k), h⟩ = u.app Δ (a, k) := fun {Δ} a k h => uM₁' Δ (a, k) h
  have huM : uM ≫ q = (A₁ ⊔ A₂).ι ≫ f := by
    ext Δ ⟨z, (⟨⟨a, k⟩, rfl⟩ | ⟨l, rfl⟩)⟩
    · exact (congrArg (q.app Δ) (uM₁ a k _)).trans
        (ConcreteCategory.congr_hom (NatTrans.congr_app hu Δ) ((a, k) : (P ⊗ K).obj Δ))
    · exact (congrArg (q.app Δ) (uM₂ Δ l _)).trans
        (ConcreteCategory.congr_hom (NatTrans.congr_app hv Δ) l)
  obtain ⟨C, hC⟩ : ∃ C : (P ⊗ L) ⊗ Δ[1] ⟶ P ⊗ L, ∀ Δ (z : (P ⊗ L).obj Δ) t,
      C.app Δ (z, t) = (c.app Δ (z.1, t), z.2) :=
    ⟨lift (fst _ _ ▷ Δ[1] ≫ c) (fst _ _ ≫ snd _ _), fun _ _ _ => rfl⟩
  have hC₀ : ι₀ ≫ C = snd _ _ ≫ z₀ := by
    refine NatTrans.ext (funext fun Δ => ConcreteCategory.hom_ext _ _ fun z => ?_)
    refine (hC _ _ _).trans (Prod.ext ?_ rfl)
    exact ConcreteCategory.congr_hom (NatTrans.congr_app hc₀ Δ) z.1
  have hC₁ : ι₁ ≫ C = 𝟙 _ := by
    refine NatTrans.ext (funext fun Δ => ConcreteCategory.hom_ext _ _ fun z => ?_)
    refine (hC _ _ _).trans (Prod.ext ?_ rfl)
    exact ConcreteCategory.congr_hom (NatTrans.congr_app hc₁ Δ) z.1
  have hCi : ∀ Δ a k t, C.app Δ ((P ◁ i).app Δ (a, k), t) =
      (P ◁ i).app Δ (c.app Δ (a, t), k) := fun Δ a k t => hC _ _ _
  have hCz : ∀ Δ l t, C.app Δ (z₀.app Δ l, t) = z₀.app Δ l := fun Δ l t =>
    (hC _ _ _).trans (Prod.ext (app_const_of_contraction hcv t
      ((SSet.const v₀ : L ⟶ P).app Δ l)) rfl)
  have hCM : Subcomplex.range ((A₁ ⊔ A₂).ι ▷ Δ[1] ≫ C) ≤ A₁ ⊔ A₂ := by
    rintro Δ _ ⟨⟨⟨z, (⟨⟨a, k⟩, rfl⟩ | ⟨l, rfl⟩)⟩, t⟩, rfl⟩
    · exact Or.inl ⟨_, (hCi Δ a k t).symm⟩
    · exact Or.inr ⟨l, (hCz Δ l t).symm⟩
  obtain ⟨g, hg, hg', hg''⟩ :
      ∃ g : ((A₁ ⊔ A₂ : (P ⊗ L).Subcomplex) : SSet.{u}) ⊗ Δ[1] ⟶ X,
        g ≫ q = (A₁ ⊔ A₂).ι ▷ Δ[1] ≫ C ≫ f ∧
        (∀ Δ a k h t, g.app Δ (⟨(P ◁ i).app Δ (a, k), h⟩, t) =
          u.app Δ (c.app Δ (a, t), k)) ∧
        ∀ Δ l h t, g.app Δ (⟨z₀.app Δ l, h⟩, t) = v.app Δ l := by
    refine ⟨Subcomplex.lift _ hCM ≫ uM, ?_, fun Δ a k h t => ?_, fun Δ l h t => ?_⟩
    · rw [Category.assoc, huM, Subcomplex.lift_ι_assoc, Category.assoc]
    · exact (congrArg (uM.app Δ) (Subtype.ext (hCi Δ a k t))).trans
        (uM₁' Δ (_, k) (Or.inl ⟨_, rfl⟩))
    · exact (congrArg (uM.app Δ) (Subtype.ext (hCz Δ l t))).trans (uM₂ Δ l (Or.inr ⟨l, rfl⟩))
  have hg₀ : ι₀ ≫ g = (A₁ ⊔ A₂).ι ≫ snd _ _ ≫ v := by
    ext Δ ⟨z, (⟨⟨a, k⟩, rfl⟩ | ⟨l, rfl⟩)⟩
    · refine (hg' Δ a k _ _).trans (Eq.trans ?_
        (ConcreteCategory.congr_hom (NatTrans.congr_app huv Δ) k))
      exact congrArg (u.app Δ) (Prod.ext
        (ConcreteCategory.congr_hom (NatTrans.congr_app hc₀ Δ) a) rfl)
    · exact hg'' Δ l _ _
  obtain ⟨G, hGq, hGg, hG₀, hGe⟩ := hq.exists_coCartesian_homotopy_of_mono (A₁ ⊔ A₂).ι
    (snd _ _ ≫ v) (C ≫ f) g
    (by rw [← Category.assoc, hC₀, Category.assoc, Category.assoc, ← hv])
    hg hg₀ fun k => by
      rw [component_eq_app_σ]
      obtain ⟨z, (⟨⟨a, k⟩, rfl⟩ | ⟨l, rfl⟩)⟩ := k
      · refine (congrArg (IsCoCartesianEdge q) ((congrArg (fun w => g.app _ (w, _))
          (Subtype.ext (σ_naturality_apply (P ◁ i) 0 ((a, k) : (P ⊗ K) _⦋0⦌)).symm :
            ((A₁ ⊔ A₂ : (P ⊗ L).Subcomplex) : SSet.{u}).σ 0 ⟨_, _⟩ =
              ⟨(P ◁ i).app _ ((P).σ 0 a, K.σ 0 k),
                Or.inl ⟨_, rfl⟩⟩)).trans (hg' _ _ _ _ _))).mpr (hedge _ _)
      · refine (congrArg (IsCoCartesianEdge q) ((congrArg (fun w => g.app _ (w, _))
          (Subtype.ext (σ_naturality_apply z₀ 0 l).symm :
            ((A₁ ⊔ A₂ : (P ⊗ L).Subcomplex) : SSet.{u}).σ 0 ⟨_, _⟩ =
              ⟨z₀.app _ (L.σ 0 l), Or.inr ⟨_, rfl⟩⟩)).trans
          ((hg'' _ _ _ _).trans (σ_naturality_apply v 0 l)))).mpr
          (isCoCartesianEdge_σ hq.1 _)
  have hG' : ∀ {Δ} (z : (P ⊗ L).obj Δ) (hz : z ∈ (A₁ ⊔ A₂).obj Δ),
      (ι₁ ≫ G).app Δ z = (ι₁ ≫ g).app Δ ⟨z, hz⟩ := fun {Δ} z hz =>
    ConcreteCategory.congr_hom (NatTrans.congr_app hGg Δ)
      ((ι₁ : ((A₁ ⊔ A₂ : (P ⊗ L).Subcomplex) : SSet.{u}) ⟶ _).app Δ ⟨z, hz⟩)
  refine ⟨ι₁ ≫ G, ?_, ?_, ?_, fun e l => ?_⟩
  · rw [Category.assoc, hGq, ← Category.assoc, hC₁, Category.id_comp]
  · ext Δ ⟨a, k⟩
    refine (hG' (a, i.app Δ k) (Or.inl ⟨(a, k), rfl⟩)).trans ((hg' Δ a k _ _).trans ?_)
    exact congrArg (u.app Δ) (Prod.ext
      (ConcreteCategory.congr_hom (NatTrans.congr_app hc₁ Δ) a) rfl)
  · ext Δ l
    exact (hG' (z₀.app Δ l) (Or.inr ⟨l, rfl⟩)).trans (hg'' Δ l _ _)
  · let d₁ : (P ⊗ L) _⦋1⦌ := (e, L.σ 0 l)
    have hcomp : ∀ z : (P ⊗ L) _⦋0⦌,
        IsCoCartesianEdge q (G.app _ ((P ⊗ L).σ 0 z, yonedaEquiv (𝟙 Δ[1]))) := fun z => by
      rw [← component_eq_app_σ]
      exact hGe z
    have hdiag : IsCoCartesianEdge q (G.app _ (d₁, yonedaEquiv (𝟙 Δ[1]))) := by
      rw [← δ_one_cylinderUpper, δ_naturality_apply]
      refine IsCoCartesianEdge.long_of_triangle hq.1 _ ?_ ?_
      · rw [← δ_naturality_apply, δ_two_cylinderUpper]
        exact ((ConcreteCategory.congr_hom (NatTrans.congr_app hG₀ _) d₁).trans
          (σ_naturality_apply v 0 l)).symm ▸ isCoCartesianEdge_σ hq.1 (v.app _ l)
      · rw [← δ_naturality_apply, δ_zero_cylinderUpper]
        exact hcomp _
    change IsCoCartesianEdge q (G.app _ ((ι₁ : P ⊗ L ⟶ _).app _ d₁))
    rw [← δ_zero_cylinderLower, δ_naturality_apply]
    refine IsCoCartesianEdge.second_of_triangle hq.1 _ ?_ ?_
    · rw [← δ_naturality_apply, δ_two_cylinderLower]
      exact hcomp _
    · rw [← δ_naturality_apply, δ_one_cylinderLower]
      exact hdiag


variable {q : X ⟶ S} {g : P ⊗ Z ⟶ S}

/-- The family of a map to coCartesian sections, as a map of two variables, lies over `g`. -/
theorem uncurry_coCartesianFamilies_comp {K : SSet.{u}}
    (k : K ⟶ (coCartesianSections q g : SSet.{u})) :
    MonoidalClosed.uncurry (k ≫ (coCartesianSections q g).ι ≫ fst _ _) ≫ q =
      P ◁ (k ≫ (coCartesianSections q g).ι ≫ snd _ _) ≫ g := by
  rw [← MonoidalClosed.uncurry_natural_right, Category.assoc, Category.assoc,
    coCartesianSectionsFamily_comp, ← Category.assoc, ← Category.assoc,
    MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry, Category.assoc]

/-- The family of a map to coCartesian sections has coCartesian edges along `P`. -/
theorem isCoCartesianEdge_uncurry_coCartesianFamilies {K : SSet.{u}}
    (k : K ⟶ (coCartesianSections q g : SSet.{u})) (e : P _⦋1⦌) (z : K _⦋0⦌) :
    IsCoCartesianEdge q ((MonoidalClosed.uncurry (k ≫ (coCartesianSections q g).ι ≫ fst _ _)).app _
      (e, K.σ 0 z)) := by
  have h : IsCoCartesianEdge q (((homVertexEquiv _ X).symm
      ((k ≫ (coCartesianSections q g).ι ≫ fst _ _).app _ z)).app _ e) :=
    (vertex_mem_fullSubcomplex_iff _).1 (k.app _ z).2.2 e
  rw [homVertexEquiv_symm_app_eq_lift_comp_uncurry, NatTrans.comp_app_apply,
    lift_id_const_app_one] at h
  exact h

/-- A family with coCartesian edges along `P` is the family of a map to coCartesian sections. -/
theorem exists_hom_coCartesianFamilies {L : SSet.{u}} (l : P ⊗ L ⟶ X) (c : L ⟶ Z)
    (hlq : l ≫ q = P ◁ c ≫ g)
    (hle : ∀ (e : P _⦋1⦌) (y : L _⦋0⦌), IsCoCartesianEdge q (l.app _ (e, L.σ 0 y))) :
    ∃ h : L ⟶ (coCartesianSections q g : SSet.{u}),
      MonoidalClosed.uncurry (h ≫ (coCartesianSections q g).ι ≫ fst _ _) = l ∧
        h ≫ (coCartesianSections q g).ι ≫ snd _ _ = c := by
  have hfull : ∀ y : L _⦋0⦌, (MonoidalClosed.curry l).app _ y ∈
      ({x | ∀ e : P _⦋1⦌, IsCoCartesianEdge q (((homVertexEquiv _ X).symm x).app _ e)} :
        Set (((ihom P).obj X) _⦋0⦌)) := fun y e => by
    rw [homVertexEquiv_symm_app_eq_lift_comp_uncurry, MonoidalClosed.uncurry_curry,
      NatTrans.comp_app_apply, lift_id_const_app_one]
    exact hle e y
  have heq : MonoidalClosed.curry l ≫ (ihom P).map q = c ≫ MonoidalClosed.curry g := by
    rw [← MonoidalClosed.curry_natural_right, hlq, MonoidalClosed.curry_natural_left]
  have hmem : Subcomplex.range (lift (MonoidalClosed.curry l) c) ≤ coCartesianSections q g := by
    rintro Δ _ ⟨z, rfl⟩
    refine ⟨?_, range_le_fullSubcomplex (MonoidalClosed.curry l) hfull Δ ⟨z, rfl⟩⟩
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app heq Δ) z :)
  refine ⟨Subcomplex.lift _ hmem, ?_, ?_⟩
  · rw [Subcomplex.lift_ι_assoc, lift_fst, MonoidalClosed.uncurry_curry]
  · rw [Subcomplex.lift_ι_assoc, lift_snd]

/-- Maps to coCartesian sections are determined by their families and their projections. -/
theorem coCartesianFamilies_hom_ext {L : SSet.{u}}
    {h h' : L ⟶ (coCartesianSections q g : SSet.{u})}
    (e₁ : MonoidalClosed.uncurry (h ≫ (coCartesianSections q g).ι ≫ fst _ _) =
      MonoidalClosed.uncurry (h' ≫ (coCartesianSections q g).ι ≫ fst _ _))
    (e₂ : h ≫ (coCartesianSections q g).ι ≫ snd _ _ =
      h' ≫ (coCartesianSections q g).ι ≫ snd _ _) : h = h' := by
  rw [← cancel_mono (coCartesianSections q g).ι]
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · rw [Category.assoc, Category.assoc]
    exact MonoidalClosed.uncurry_injective e₁
  · rw [Category.assoc, Category.assoc]
    exact e₂

/-- Evaluation of coCartesian sections at the centre of a contraction is a trivial fibration to the
pullback. -/
theorem IsCoCartesianFibration.exists_evaluation_trivialFibration_of_contraction [Quasicategory S]
    (hq : IsCoCartesianFibration q)
    (hc₀ : ι₀ ≫ c = SSet.const v₀) (hc₁ : ι₁ ≫ c = 𝟙 P)
    (hcv : lift (SSet.const v₀) (𝟙 Δ[1]) ≫ c = SSet.const v₀) {Y : SSet.{u}} {t : Y ⟶ X}
    {π : Y ⟶ Z}
    (sq : IsPullback t π q (lift (SSet.const v₀) (𝟙 Z) ≫ g)) :
    ∃ e : (coCartesianSections q g : SSet.{u}) ⟶ Y,
      e ≫ π = (coCartesianSections q g).ι ≫ snd _ _ ∧
      e ≫ t = lift (SSet.const v₀) (𝟙 _) ≫
        MonoidalClosed.uncurry ((coCartesianSections q g).ι ≫ fst _ _) ∧
      (monomorphisms SSet.{u}).rlp e := by
  have hev : ∀ {K : SSet.{u}} (a : P ⊗ K ⟶ X) (b : K ⟶ Z), a ≫ q = P ◁ b ≫ g →
      (lift (SSet.const v₀) (𝟙 K) ≫ a) ≫ q =
        b ≫ lift (SSet.const v₀) (𝟙 Z) ≫ g := fun a b h => by
    rw [Category.assoc, h]
    exact congrArg (· ≫ g) (comp_lift_const (A := P) v₀ b).symm
  have hι := hev (MonoidalClosed.uncurry ((coCartesianSections q g).ι ≫ fst _ _))
    ((coCartesianSections q g).ι ≫ snd _ _) (by
      have h := uncurry_coCartesianFamilies_comp (𝟙 (coCartesianSections q g : SSet.{u}))
      rwa [Category.id_comp, Category.id_comp] at h)
  refine ⟨sq.lift _ _ hι, sq.lift_snd _ _ hι, sq.lift_fst _ _ hι, ?_⟩
  intro K L i hi
  have : Mono i := hi
  constructor
  intro k b w
  let u := MonoidalClosed.uncurry (k ≫ (coCartesianSections q g).ι ≫ fst _ _)
  have w₁ : lift (SSet.const v₀) (𝟙 K) ≫ u = i ≫ b ≫ t := by
    rw [← reassoc_of% w.w, sq.lift_fst, show u = P ◁ k ≫
      MonoidalClosed.uncurry ((coCartesianSections q g).ι ≫ fst _ _) from
        MonoidalClosed.uncurry_natural_left _ _]
    exact congrArg (· ≫ MonoidalClosed.uncurry ((coCartesianSections q g).ι ≫ fst _ _))
      (comp_lift_const (A := P) v₀ k).symm
  have w₂ : k ≫ (coCartesianSections q g).ι ≫ snd _ _ = i ≫ b ≫ π := by
    rw [← reassoc_of% w.w, sq.lift_snd]
  obtain ⟨l, hlq, hli, hl₀, hle⟩ := hq.exists_family_extension_of_contraction hc₀ hc₁ hcv i
    (P ◁ (b ≫ π) ≫ g) u
    (b ≫ t)
    (by rw [uncurry_coCartesianFamilies_comp, w₂, MonoidalCategory.whiskerLeft_comp,
      Category.assoc])
    (by
      rw [Category.assoc, sq.w]
      exact congrArg (· ≫ g) (comp_lift_const (A := P) v₀ (b ≫ π)))
    w₁ fun e z => isCoCartesianEdge_uncurry_coCartesianFamilies k e z
  obtain ⟨h, h₁, h₂⟩ := exists_hom_coCartesianFamilies l (b ≫ π) hlq hle
  refine ⟨⟨h, ?_, ?_⟩⟩
  · refine coCartesianFamilies_hom_ext ?_ ?_
    · rw [Category.assoc, MonoidalClosed.uncurry_natural_left i, h₁, hli]
    · rw [Category.assoc, h₂, w₂]
  · apply sq.hom_ext
    · rw [MonoidalClosed.uncurry_natural_left h] at h₁
      rw [Category.assoc, sq.lift_fst, ← hl₀, ← h₁]
      exact comp_lift_const_assoc _ h _
    · rw [Category.assoc, sq.lift_snd, h₂]


/-- Evaluation of coCartesian sections at a strongly initial vertex is a trivial fibration to
the pullback. -/
theorem IsCoCartesianFibration.exists_evaluation_trivialFibration_of_isStronglyInitial
    [Quasicategory S]
    (hq : IsCoCartesianFibration q) (hv : IsStronglyInitial v₀) {Y : SSet.{u}} {t : Y ⟶ X}
    {π : Y ⟶ Z} (sq : IsPullback t π q (lift (SSet.const v₀) (𝟙 Z) ≫ g)) :
    ∃ e : (coCartesianSections q g : SSet.{u}) ⟶ Y,
      e ≫ π = (coCartesianSections q g).ι ≫ snd _ _ ∧
      e ≫ t = lift (SSet.const v₀) (𝟙 _) ≫
        MonoidalClosed.uncurry ((coCartesianSections q g).ι ≫ fst _ _) ∧
      (monomorphisms SSet.{u}).rlp e := by
  obtain ⟨c, h₀, h₁, hc⟩ := hv.exists_contraction
  exact hq.exists_evaluation_trivialFibration_of_contraction h₀ h₁ hc sq

end InfinityCat
