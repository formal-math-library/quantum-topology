import Canon.Lemmas.InfinityCat.CoCartesianDegenerate
import Canon.Lemmas.InfinityCat.CylinderNerve
import Canon.Lemmas.InfinityCat.CoCartesianTransportRel

/-!
# Families of objects under an initial object

Let `q : X ⟶ N(D)` be a coCartesian fibration and let `P` be a category with an initial object
`x₀`. A family over `N(P)` and a parameter, all of whose edges in the direction of `P` are
coCartesian, is determined by its values at `x₀`, relative to any monomorphism of parameters: the
contraction of `N(P)` onto `x₀` is lifted by coCartesian transport.

## Main results

* `InfinityCat.exists_map_on_union`
* `InfinityCat.IsCoCartesianFibration.exists_family_extension`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

variable {P : Type u} [Category.{0} P] {x₀ : P}

/-- The nerve homotopy from the constant map at an initial object to the identity. -/
def initialContraction (h₀ : IsInitial x₀) : nerve P ⊗ Δ[1] ⟶ nerve P :=
  nerveHomotopy ({ app := h₀.to, naturality := fun _ _ _ => h₀.hom_ext _ _ } :
    (Functor.const P).obj x₀ ⟶ 𝟭 P)

theorem ι₀_initialContraction (h₀ : IsInitial x₀) :
    ι₀ ≫ initialContraction h₀ = SSet.const (nerveEquiv.symm x₀) :=
  (ι₀_nerveHomotopy _).trans (nerveMap_const x₀)

theorem ι₁_initialContraction (h₀ : IsInitial x₀) : ι₁ ≫ initialContraction h₀ = 𝟙 (nerve P) :=
  (ι₁_nerveHomotopy _).trans (by ext; rfl)

/-- The contraction is stationary at the initial object. -/
theorem initialContraction_app_const (h₀ : IsInitial x₀) {Δ : SimplexCategoryᵒᵖ}
    (t : (Δ[1] : SSet.{u}).obj Δ) (a : (nerve P).obj Δ) :
    (initialContraction h₀).app Δ
        ((SSet.const (nerveEquiv.symm x₀) : nerve P ⟶ nerve P).app Δ a, t) =
      (SSet.const (nerveEquiv.symm x₀) : nerve P ⟶ nerve P).app Δ a := by
  have e : lift (SSet.const (nerveEquiv.symm x₀)) (𝟙 Δ[1]) ≫ initialContraction h₀ =
      SSet.const (nerveEquiv.symm x₀) := by
    apply SSet.yonedaEquiv.injective
    refine (component_nerveHomotopy _ x₀).trans ?_
    refine ComposableArrows.ext₁ rfl rfl ?_
    exact h₀.hom_ext _ _
  exact congrArg (fun φ : (Δ[1] : SSet.{u}) ⟶ nerve P => φ.app Δ t) e

/-- Maps out of two monomorphisms into one simplicial set that agree where these meet glue to a
map on the union of their images. -/
theorem exists_map_on_union {A B Y Z : SSet.{u}} (f₁ : A ⟶ Y) (f₂ : B ⟶ Y) [Mono f₁] [Mono f₂]
    (u : A ⟶ Z) (v : B ⟶ Z)
    (h : ∀ Δ (a : A.obj Δ) (b : B.obj Δ), f₁.app Δ a = f₂.app Δ b → u.app Δ a = v.app Δ b) :
    ∃ w : ((Subcomplex.range f₁ ⊔ Subcomplex.range f₂ : Y.Subcomplex) : SSet.{u}) ⟶ Z,
      (∀ Δ a hmem, w.app Δ ⟨f₁.app Δ a, hmem⟩ = u.app Δ a) ∧
        ∀ Δ b hmem, w.app Δ ⟨f₂.app Δ b, hmem⟩ = v.app Δ b := by
  have sq : Subcomplex.BicartSq (Subcomplex.range f₁ ⊓ Subcomplex.range f₂) (Subcomplex.range f₁)
      (Subcomplex.range f₂) (Subcomplex.range f₁ ⊔ Subcomplex.range f₂) := ⟨rfl, rfl⟩
  have e₁ : Subcomplex.toRange f₁ ≫ inv (Subcomplex.toRange f₁) ≫ u = u :=
    IsIso.hom_inv_id_assoc _ _
  have e₂ : Subcomplex.toRange f₂ ≫ inv (Subcomplex.toRange f₂) ≫ v = v :=
    IsIso.hom_inv_id_assoc _ _
  have hr : Subcomplex.homOfLE sq.le₁₂ ≫ inv (Subcomplex.toRange f₁) ≫ u =
      Subcomplex.homOfLE sq.le₁₃ ≫ inv (Subcomplex.toRange f₂) ≫ v := by
    ext Δ ⟨z, ⟨a, ha⟩, ⟨b, hb⟩⟩
    have p₁ : (⟨z, ⟨a, ha⟩⟩ : (Subcomplex.range f₁ : SSet.{u}).obj Δ) =
        (Subcomplex.toRange f₁).app Δ a := Subtype.ext ha.symm
    have p₂ : (⟨z, ⟨b, hb⟩⟩ : (Subcomplex.range f₂ : SSet.{u}).obj Δ) =
        (Subcomplex.toRange f₂).app Δ b := Subtype.ext hb.symm
    refine Eq.trans (congrArg ((inv (Subcomplex.toRange f₁) ≫ u).app Δ) p₁)
      (Eq.trans ?_ (congrArg ((inv (Subcomplex.toRange f₂) ≫ v).app Δ) p₂).symm)
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app e₁ Δ) a).trans
      ((h Δ a b (ha.trans hb.symm)).trans
        (ConcreteCategory.congr_hom (NatTrans.congr_app e₂ Δ) b).symm)
  refine ⟨sq.isPushout.desc _ _ hr, fun Δ a _ => ?_, fun Δ b _ => ?_⟩
  · refine (ConcreteCategory.congr_hom (NatTrans.congr_app
      (sq.isPushout.inl_desc _ _ hr) Δ) ((Subcomplex.toRange f₁).app Δ a)).trans ?_
    exact ConcreteCategory.congr_hom (NatTrans.congr_app e₁ Δ) a
  · refine (ConcreteCategory.congr_hom (NatTrans.congr_app
      (sq.isPushout.inr_desc _ _ hr) Δ) ((Subcomplex.toRange f₂).app Δ b)).trans ?_
    exact ConcreteCategory.congr_hom (NatTrans.congr_app e₂ Δ) b

variable {D : Type u} [Category.{0} D] {X K L : SSet.{u}} {q : X ⟶ nerve D}

/-- A family of objects indexed by a nerve with an initial object and by a parameter, with
coCartesian edges in the direction of the nerve, extends along a monomorphism of parameters with
prescribed values at the initial object. -/
theorem IsCoCartesianFibration.exists_family_extension (hq : IsCoCartesianFibration q)
    (h₀ : IsInitial x₀) (i : K ⟶ L) [Mono i] (f : nerve P ⊗ L ⟶ nerve D)
    (u : nerve P ⊗ K ⟶ X) (v : L ⟶ X) (hu : u ≫ q = nerve P ◁ i ≫ f)
    (hv : v ≫ q = lift (SSet.const (nerveEquiv.symm x₀)) (𝟙 L) ≫ f)
    (huv : lift (SSet.const (nerveEquiv.symm x₀)) (𝟙 K) ≫ u = i ≫ v)
    (hedge : ∀ (e : (nerve P) _⦋1⦌) (k : K _⦋0⦌),
      IsCoCartesianEdge q (u.app _ (e, K.σ 0 k))) :
    ∃ w : nerve P ⊗ L ⟶ X, w ≫ q = f ∧ nerve P ◁ i ≫ w = u ∧
      lift (SSet.const (nerveEquiv.symm x₀)) (𝟙 L) ≫ w = v ∧
        ∀ (e : (nerve P) _⦋1⦌) (l : L _⦋0⦌), IsCoCartesianEdge q (w.app _ (e, L.σ 0 l)) := by
  let z₀ : L ⟶ nerve P ⊗ L := lift (SSet.const (nerveEquiv.symm x₀)) (𝟙 L)
  let A₁ := Subcomplex.range (nerve P ◁ i)
  let A₂ := Subcomplex.range z₀
  have : Mono z₀ := mono_of_mono_fac (lift_snd _ _ : z₀ ≫ snd _ _ = 𝟙 L)
  have : Mono (nerve P ◁ i) := (NatTrans.mono_iff_mono_app _).2 fun Δ =>
    (mono_iff_injective _).2 fun a b h => Prod.ext (congrArg Prod.fst h :)
      ((mono_iff_injective (i.app Δ)).1 inferInstance (congrArg Prod.snd h :))
  obtain ⟨uM, uM₁', uM₂⟩ := exists_map_on_union (nerve P ◁ i) z₀ u v (by
    rintro Δ ⟨a, k⟩ l h
    obtain rfl : a = (SSet.const (nerveEquiv.symm x₀) : K ⟶ nerve P).app Δ k :=
      (congrArg Prod.fst h :)
    obtain rfl : i.app Δ k = l := (congrArg Prod.snd h :)
    exact ConcreteCategory.congr_hom (NatTrans.congr_app huv Δ) k)
  have uM₁ : ∀ {Δ} (a : (nerve P).obj Δ) (k : K.obj Δ) (h),
      uM.app Δ ⟨(a, i.app Δ k), h⟩ = u.app Δ (a, k) := fun {Δ} a k h => uM₁' Δ (a, k) h
  have huM : uM ≫ q = (A₁ ⊔ A₂).ι ≫ f := by
    ext Δ ⟨z, (⟨⟨a, k⟩, rfl⟩ | ⟨l, rfl⟩)⟩
    · exact (congrArg (q.app Δ) (uM₁ a k _)).trans
        (ConcreteCategory.congr_hom (NatTrans.congr_app hu Δ) ((a, k) : (nerve P ⊗ K).obj Δ))
    · exact (congrArg (q.app Δ) (uM₂ Δ l _)).trans
        (ConcreteCategory.congr_hom (NatTrans.congr_app hv Δ) l)
  obtain ⟨C, hC⟩ : ∃ C : (nerve P ⊗ L) ⊗ Δ[1] ⟶ nerve P ⊗ L, ∀ Δ (z : (nerve P ⊗ L).obj Δ) t,
      C.app Δ (z, t) = ((initialContraction h₀).app Δ (z.1, t), z.2) :=
    ⟨lift (fst _ _ ▷ Δ[1] ≫ initialContraction h₀) (fst _ _ ≫ snd _ _), fun _ _ _ => rfl⟩
  have hC₀ : ι₀ ≫ C = snd _ _ ≫ z₀ := by
    refine NatTrans.ext (funext fun Δ => ConcreteCategory.hom_ext _ _ fun z => ?_)
    refine (hC _ _ _).trans (Prod.ext ?_ rfl)
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (ι₀_initialContraction h₀) Δ) z.1
  have hC₁ : ι₁ ≫ C = 𝟙 _ := by
    refine NatTrans.ext (funext fun Δ => ConcreteCategory.hom_ext _ _ fun z => ?_)
    refine (hC _ _ _).trans (Prod.ext ?_ rfl)
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (ι₁_initialContraction h₀) Δ) z.1
  have hCi : ∀ Δ a k t, C.app Δ ((nerve P ◁ i).app Δ (a, k), t) =
      (nerve P ◁ i).app Δ ((initialContraction h₀).app Δ (a, t), k) := fun Δ a k t => hC _ _ _
  have hCz : ∀ Δ l t, C.app Δ (z₀.app Δ l, t) = z₀.app Δ l := fun Δ l t =>
    (hC _ _ _).trans (Prod.ext (initialContraction_app_const h₀ t
      ((SSet.const (nerveEquiv.symm x₀) : L ⟶ nerve P).app Δ l)) rfl)
  have hCM : Subcomplex.range ((A₁ ⊔ A₂).ι ▷ Δ[1] ≫ C) ≤ A₁ ⊔ A₂ := by
    rintro Δ _ ⟨⟨⟨z, (⟨⟨a, k⟩, rfl⟩ | ⟨l, rfl⟩)⟩, t⟩, rfl⟩
    · exact Or.inl ⟨_, (hCi Δ a k t).symm⟩
    · exact Or.inr ⟨l, (hCz Δ l t).symm⟩
  obtain ⟨g, hg, hg', hg''⟩ :
      ∃ g : ((A₁ ⊔ A₂ : (nerve P ⊗ L).Subcomplex) : SSet.{u}) ⊗ Δ[1] ⟶ X,
        g ≫ q = (A₁ ⊔ A₂).ι ▷ Δ[1] ≫ C ≫ f ∧
        (∀ Δ a k h t, g.app Δ (⟨(nerve P ◁ i).app Δ (a, k), h⟩, t) =
          u.app Δ ((initialContraction h₀).app Δ (a, t), k)) ∧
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
        (ConcreteCategory.congr_hom (NatTrans.congr_app (ι₀_initialContraction h₀) Δ) a) rfl)
    · exact hg'' Δ l _ _
  obtain ⟨G, hGq, hGg, hG₀, hGe⟩ := hq.exists_coCartesian_homotopy_of_mono (A₁ ⊔ A₂).ι
    (snd _ _ ≫ v) (C ≫ f) g
    (by rw [← Category.assoc, hC₀, Category.assoc, Category.assoc, ← hv])
    hg hg₀ fun k => by
      rw [component_eq_app_σ]
      obtain ⟨z, (⟨⟨a, k⟩, rfl⟩ | ⟨l, rfl⟩)⟩ := k
      · refine (congrArg (IsCoCartesianEdge q) ((congrArg (fun w => g.app _ (w, _))
          (Subtype.ext (σ_naturality_apply (nerve P ◁ i) 0 ((a, k) : (nerve P ⊗ K) _⦋0⦌)).symm :
            ((A₁ ⊔ A₂ : (nerve P ⊗ L).Subcomplex) : SSet.{u}).σ 0 ⟨_, _⟩ =
              ⟨(nerve P ◁ i).app _ ((nerve P).σ 0 a, K.σ 0 k),
                Or.inl ⟨_, rfl⟩⟩)).trans (hg' _ _ _ _ _))).mpr (hedge _ _)
      · refine (congrArg (IsCoCartesianEdge q) ((congrArg (fun w => g.app _ (w, _))
          (Subtype.ext (σ_naturality_apply z₀ 0 l).symm :
            ((A₁ ⊔ A₂ : (nerve P ⊗ L).Subcomplex) : SSet.{u}).σ 0 ⟨_, _⟩ =
              ⟨z₀.app _ (L.σ 0 l), Or.inr ⟨_, rfl⟩⟩)).trans
          ((hg'' _ _ _ _).trans (σ_naturality_apply v 0 l)))).mpr
          (isCoCartesianEdge_σ_zero hq.1 _)
  have hG' : ∀ {Δ} (z : (nerve P ⊗ L).obj Δ) (hz : z ∈ (A₁ ⊔ A₂).obj Δ),
      (ι₁ ≫ G).app Δ z = (ι₁ ≫ g).app Δ ⟨z, hz⟩ := fun {Δ} z hz =>
    ConcreteCategory.congr_hom (NatTrans.congr_app hGg Δ)
      ((ι₁ : ((A₁ ⊔ A₂ : (nerve P ⊗ L).Subcomplex) : SSet.{u}) ⟶ _).app Δ ⟨z, hz⟩)
  refine ⟨ι₁ ≫ G, ?_, ?_, ?_, fun e l => ?_⟩
  · rw [Category.assoc, hGq, ← Category.assoc, hC₁, Category.id_comp]
  · ext Δ ⟨a, k⟩
    refine (hG' (a, i.app Δ k) (Or.inl ⟨(a, k), rfl⟩)).trans ((hg' Δ a k _ _).trans ?_)
    exact congrArg (u.app Δ) (Prod.ext
      (ConcreteCategory.congr_hom (NatTrans.congr_app (ι₁_initialContraction h₀) Δ) a) rfl)
  · ext Δ l
    exact (hG' (z₀.app Δ l) (Or.inr ⟨l, rfl⟩)).trans (hg'' Δ l _ _)
  · let c : (nerve P ⊗ L) _⦋1⦌ := (e, L.σ 0 l)
    have hcomp : ∀ z : (nerve P ⊗ L) _⦋0⦌,
        IsCoCartesianEdge q (G.app _ ((nerve P ⊗ L).σ 0 z, yonedaEquiv (𝟙 Δ[1]))) := fun z => by
      rw [← component_eq_app_σ]
      exact hGe z
    have hdiag : IsCoCartesianEdge q (G.app _ (c, yonedaEquiv (𝟙 Δ[1]))) := by
      rw [← δ_one_cylinderUpper, δ_naturality_apply]
      refine IsCoCartesianEdge.of_degenerate_triangle hq.1 _ (v.app _ l) ?_ ?_
      · rw [← δ_naturality_apply, δ_two_cylinderUpper]
        exact (ConcreteCategory.congr_hom (NatTrans.congr_app hG₀ _) c).trans
          (σ_naturality_apply v 0 l)
      · rw [← δ_naturality_apply, δ_zero_cylinderUpper]
        exact hcomp _
    change IsCoCartesianEdge q (G.app _ ((ι₁ : nerve P ⊗ L ⟶ _).app _ c))
    rw [← δ_zero_cylinderLower, δ_naturality_apply]
    refine IsCoCartesianEdge.of_triangle hq.1 _ ?_ ?_
    · rw [← δ_naturality_apply, δ_two_cylinderLower]
      exact hcomp _
    · rw [← δ_naturality_apply, δ_one_cylinderLower]
      exact hdiag

end InfinityCat
