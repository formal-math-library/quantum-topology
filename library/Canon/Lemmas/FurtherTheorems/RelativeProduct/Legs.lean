import Canon.Lemmas.CategoryTheory.ConstMonoidal
import Canon.Lemmas.DeligneProduct.Variables

/-!
# The two legs of a functor of two variables

Let `M`, `N` and `P` be monoidal categories.

* `FurtherTheorems.RelativeProduct.exists_prod'_const_iso`: for monoidal functors `ι : C ⥤ M` and
  `T : M × N ⥤ P`, the functor `ι` followed by the first variable of `T` is `c ↦ T (ι c, 𝟙)`, by a
  monoidal isomorphism.
* `FurtherTheorems.RelativeProduct.exists_const_prod'_iso`: the same for the second variable of `T`.
* `FurtherTheorems.RelativeProduct.exists_fstFunctor_prod_tensor_iso` and
  `FurtherTheorems.RelativeProduct.exists_sndFunctor_prod_tensor_iso`: monoidal functors `a : M ⥤ P`
  and `b : N ⥤ P` into a braided category are the two variables of `(x, y) ↦ a x ⊗ b y`, by
  monoidal isomorphisms.
* `FurtherTheorems.RelativeProduct.exists_fstFunctor_comp_iso` and
  `FurtherTheorems.RelativeProduct.exists_sndFunctor_comp_iso`: if `Φ (T (x, y))` is `F x ⊗ G y`, then
  `F` and `G` are the two variables of `T`, followed by `Φ`, by monoidal isomorphisms.
-/

open CategoryTheory MonoidalCategory TensorCat
open CategoryTheory.Functor.LaxMonoidal

universe v₁ v₂ v₃ v₄ v₅ u₁ u₂ u₃ u₄ u₅

namespace FurtherTheorems.RelativeProduct

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {M : Type u₂} [Category.{v₂} M] [MonoidalCategory M]
  {N : Type u₃} [Category.{v₃} N] [MonoidalCategory N]
  {P : Type u₄} [Category.{v₄} P] [MonoidalCategory P]

/-- For monoidal functors `ι : C ⥤ M` and `T : M × N ⥤ P`, the functor `ι` followed by the first
variable of `T` is `c ↦ T (ι c, 𝟙)`, by a monoidal isomorphism. -/
theorem exists_prod'_const_iso (ι : C ⥤ M) [ι.Monoidal] (T : M × N ⥤ P) [T.Monoidal] :
    letI := Functor.constUnitMonoidalB C (D := N)
    ∃ e : ι ⋙ fstFunctor T ≅ Functor.prod' ι ((Functor.const C).obj (𝟙_ N)) ⋙ T,
      NatTrans.IsMonoidal e.hom := by
  let _ := Functor.constUnitMonoidalB C (D := N)
  refine ⟨NatIso.ofComponents (fun c => Iso.refl (T.obj (ι.obj c, 𝟙_ N))) (fun {c d} f => ?_),
    ?_, ?_⟩
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · have key : ε (Functor.prod' ι ((Functor.const C).obj (𝟙_ N))) =
        Prod.mkHom (ε ι) (𝟙 (𝟙_ N)) := by
      ext <;> simp
      rfl
    change (ε (fstFunctor T) ≫ (fstFunctor T).map (ε ι)) ≫ 𝟙 _ =
      ε T ≫ T.map (ε (Functor.prod' ι ((Functor.const C).obj (𝟙_ N))))
    rw [key, ε_fstFunctor, Category.comp_id]
    rfl
  · intro c d
    have key : μ (Functor.prod' ι ((Functor.const C).obj (𝟙_ N))) c d =
        Prod.mkHom (μ ι c d) (λ_ (𝟙_ N)).hom := by
      ext <;> simp
      rfl
    change (μ (fstFunctor T) (ι.obj c) (ι.obj d) ≫ (fstFunctor T).map (μ ι c d)) ≫ 𝟙 _ =
      (𝟙 _ ⊗ₘ 𝟙 _) ≫ μ T (ι.obj c, 𝟙_ N) (ι.obj d, 𝟙_ N) ≫
        T.map (μ (Functor.prod' ι ((Functor.const C).obj (𝟙_ N))) c d)
    rw [key, μ_fstFunctor, Category.comp_id, id_tensorHom_id, Category.id_comp]
    refine (Category.assoc _ _ _).trans (congrArg (μ T (ι.obj c, 𝟙_ N) (ι.obj d, 𝟙_ N) ≫ ·) ?_)
    refine (T.map_comp _ _).symm.trans (congrArg T.map ?_)
    ext <;> simp

/-- For monoidal functors `κ : C ⥤ N` and `T : M × N ⥤ P`, the functor `κ` followed by the second
variable of `T` is `c ↦ T (𝟙, κ c)`, by a monoidal isomorphism. -/
theorem exists_const_prod'_iso (κ : C ⥤ N) [κ.Monoidal] (T : M × N ⥤ P) [T.Monoidal] :
    letI := Functor.constUnitMonoidalB C (D := M)
    ∃ e : κ ⋙ sndFunctor T ≅ Functor.prod' ((Functor.const C).obj (𝟙_ M)) κ ⋙ T,
      NatTrans.IsMonoidal e.hom := by
  let _ := Functor.constUnitMonoidalB C (D := M)
  refine ⟨NatIso.ofComponents (fun c => Iso.refl (T.obj (𝟙_ M, κ.obj c))) (fun {c d} f => ?_),
    ?_, ?_⟩
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · have key : ε (Functor.prod' ((Functor.const C).obj (𝟙_ M)) κ) =
        Prod.mkHom (𝟙 (𝟙_ M)) (ε κ) := by
      ext <;> simp
      rfl
    change (ε (sndFunctor T) ≫ (sndFunctor T).map (ε κ)) ≫ 𝟙 _ =
      ε T ≫ T.map (ε (Functor.prod' ((Functor.const C).obj (𝟙_ M)) κ))
    rw [key, ε_sndFunctor, Category.comp_id]
    rfl
  · intro c d
    have key : μ (Functor.prod' ((Functor.const C).obj (𝟙_ M)) κ) c d =
        Prod.mkHom (λ_ (𝟙_ M)).hom (μ κ c d) := by
      ext <;> simp
      rfl
    change (μ (sndFunctor T) (κ.obj c) (κ.obj d) ≫ (sndFunctor T).map (μ κ c d)) ≫ 𝟙 _ =
      (𝟙 _ ⊗ₘ 𝟙 _) ≫ μ T (𝟙_ M, κ.obj c) (𝟙_ M, κ.obj d) ≫
        T.map (μ (Functor.prod' ((Functor.const C).obj (𝟙_ M)) κ) c d)
    rw [key, μ_sndFunctor, Category.comp_id, id_tensorHom_id, Category.id_comp]
    refine (Category.assoc _ _ _).trans (congrArg (μ T (𝟙_ M, κ.obj c) (𝟙_ M, κ.obj d) ≫ ·) ?_)
    refine (T.map_comp _ _).symm.trans (congrArg T.map ?_)
    ext <;> simp

variable [BraidedCategory P]

/-- A monoidal functor `a : M ⥤ P` into a braided category is the first variable of
`(x, y) ↦ a x ⊗ b y`, by a monoidal isomorphism. -/
theorem exists_fstFunctor_prod_tensor_iso (a : M ⥤ P) [a.Monoidal] (b : N ⥤ P) [b.Monoidal] :
    ∃ e : a ≅ fstFunctor (a.prod b ⋙ tensor P), NatTrans.IsMonoidal e.hom := by
  refine ⟨NatIso.ofComponents
    (fun x => (ρ_ (a.obj x)).symm ≪≫ whiskerLeftIso (a.obj x) (Functor.Monoidal.εIso b))
    (fun {x y} f => ?_), ?_, ?_⟩
  · change a.map f ≫ (ρ_ (a.obj y)).inv ≫ a.obj y ◁ ε b =
      ((ρ_ (a.obj x)).inv ≫ a.obj x ◁ ε b) ≫ (a.map f ⊗ₘ b.map (𝟙 (𝟙_ N)))
    rw [b.map_id, tensorHom_id, Category.assoc, whisker_exchange,
      rightUnitor_inv_naturality_assoc]
  · change ε a ≫ (ρ_ (a.obj (𝟙_ M))).inv ≫ a.obj (𝟙_ M) ◁ ε b =
      ε (fstFunctor (a.prod b ⋙ tensor P))
    rw [ε_fstFunctor]
    change _ = (λ_ (𝟙_ P)).inv ≫ (ε a ⊗ₘ ε b)
    rw [rightUnitor_inv_naturality_assoc, unitors_inv_equal, tensorHom_def]
  · intro x y
    change μ a x y ≫ (ρ_ (a.obj (x ⊗ y))).inv ≫ a.obj (x ⊗ y) ◁ ε b =
      (((ρ_ (a.obj x)).inv ≫ a.obj x ◁ ε b) ⊗ₘ ((ρ_ (a.obj y)).inv ≫ a.obj y ◁ ε b)) ≫
        μ (fstFunctor (a.prod b ⋙ tensor P)) x y
    rw [μ_fstFunctor]
    change _ = _ ≫ (tensorμ (a.obj x) (b.obj (𝟙_ N)) (a.obj y) (b.obj (𝟙_ N)) ≫
      (μ a x y ⊗ₘ μ b (𝟙_ N) (𝟙_ N))) ≫ (a.map (𝟙 (x ⊗ y)) ⊗ₘ b.map (λ_ (𝟙_ N)).hom)
    have h1 : ((ρ_ (a.obj x)).inv ⊗ₘ (ρ_ (a.obj y)).inv) ≫
        tensorμ (a.obj x) (𝟙_ P) (a.obj y) (𝟙_ P) ≫ (a.obj x ⊗ a.obj y) ◁ (λ_ (𝟙_ P)).hom =
        (ρ_ (a.obj x ⊗ a.obj y)).inv := by
      rw [← cancel_mono (ρ_ (a.obj x ⊗ a.obj y)).hom, Category.assoc, Category.assoc,
        ← rightUnitor_monoidal, tensorHom_comp_tensorHom, Iso.inv_hom_id, Iso.inv_hom_id,
        Iso.inv_hom_id, id_tensorHom_id]
    have h2 : (ε b ⊗ₘ ε b) ≫ μ b (𝟙_ N) (𝟙_ N) ≫ b.map (λ_ (𝟙_ N)).hom =
        (λ_ (𝟙_ P)).hom ≫ ε b := (leftUnitor_hom_comp_ε b).symm
    rw [← tensorHom_comp_tensorHom, ← id_tensorHom (a.obj x), ← id_tensorHom (a.obj y),
      Category.assoc, Category.assoc, tensorμ_natural_assoc, tensorHom_comp_tensorHom,
      tensorHom_comp_tensorHom, h2, id_tensorHom_id, Category.id_comp, a.map_id, Category.comp_id,
      rightUnitor_inv_naturality_assoc, ← h1]
    simp only [Category.assoc, tensorHom_def', MonoidalCategory.whiskerLeft_comp, whisker_exchange]

/-- A monoidal functor `b : N ⥤ P` into a braided category is the second variable of
`(x, y) ↦ a x ⊗ b y`, by a monoidal isomorphism. -/
theorem exists_sndFunctor_prod_tensor_iso (a : M ⥤ P) [a.Monoidal] (b : N ⥤ P) [b.Monoidal] :
    ∃ e : b ≅ sndFunctor (a.prod b ⋙ tensor P), NatTrans.IsMonoidal e.hom := by
  refine ⟨NatIso.ofComponents
    (fun x => (λ_ (b.obj x)).symm ≪≫ whiskerRightIso (Functor.Monoidal.εIso a) (b.obj x))
    (fun {x y} f => ?_), ?_, ?_⟩
  · change b.map f ≫ (λ_ (b.obj y)).inv ≫ ε a ▷ b.obj y =
      ((λ_ (b.obj x)).inv ≫ ε a ▷ b.obj x) ≫ (a.map (𝟙 (𝟙_ M)) ⊗ₘ b.map f)
    rw [a.map_id, id_tensorHom, Category.assoc, ← whisker_exchange,
      leftUnitor_inv_naturality_assoc]
  · change ε b ≫ (λ_ (b.obj (𝟙_ N))).inv ≫ ε a ▷ b.obj (𝟙_ N) =
      ε (sndFunctor (a.prod b ⋙ tensor P))
    rw [ε_sndFunctor]
    change _ = (λ_ (𝟙_ P)).inv ≫ (ε a ⊗ₘ ε b)
    rw [leftUnitor_inv_naturality_assoc, tensorHom_def']
  · intro x y
    change μ b x y ≫ (λ_ (b.obj (x ⊗ y))).inv ≫ ε a ▷ b.obj (x ⊗ y) =
      (((λ_ (b.obj x)).inv ≫ ε a ▷ b.obj x) ⊗ₘ ((λ_ (b.obj y)).inv ≫ ε a ▷ b.obj y)) ≫
        μ (sndFunctor (a.prod b ⋙ tensor P)) x y
    rw [μ_sndFunctor]
    change _ = _ ≫ (tensorμ (a.obj (𝟙_ M)) (b.obj x) (a.obj (𝟙_ M)) (b.obj y) ≫
      (μ a (𝟙_ M) (𝟙_ M) ⊗ₘ μ b x y)) ≫ (a.map (λ_ (𝟙_ M)).hom ⊗ₘ b.map (𝟙 (x ⊗ y)))
    have h1 : ((λ_ (b.obj x)).inv ⊗ₘ (λ_ (b.obj y)).inv) ≫
        tensorμ (𝟙_ P) (b.obj x) (𝟙_ P) (b.obj y) ≫ (λ_ (𝟙_ P)).hom ▷ (b.obj x ⊗ b.obj y) =
        (λ_ (b.obj x ⊗ b.obj y)).inv := by
      rw [← cancel_mono (λ_ (b.obj x ⊗ b.obj y)).hom, Category.assoc, Category.assoc,
        ← leftUnitor_monoidal, tensorHom_comp_tensorHom, Iso.inv_hom_id, Iso.inv_hom_id,
        Iso.inv_hom_id, id_tensorHom_id]
    have h2 : (ε a ⊗ₘ ε a) ≫ μ a (𝟙_ M) (𝟙_ M) ≫ a.map (λ_ (𝟙_ M)).hom =
        (λ_ (𝟙_ P)).hom ≫ ε a := (leftUnitor_hom_comp_ε a).symm
    rw [← tensorHom_comp_tensorHom, ← tensorHom_id _ (b.obj x), ← tensorHom_id _ (b.obj y),
      Category.assoc, Category.assoc, tensorμ_natural_assoc, tensorHom_comp_tensorHom,
      tensorHom_comp_tensorHom, h2, id_tensorHom_id, Category.id_comp, b.map_id, Category.comp_id,
      leftUnitor_inv_naturality_assoc, ← h1]
    simp only [Category.assoc, tensorHom_def, MonoidalCategory.comp_whiskerRight,
      whisker_exchange]

variable {Q : Type u₅} [Category.{v₅} Q] [MonoidalCategory Q] {T : M × N ⥤ Q} [T.Monoidal]
  {Φ : Q ⥤ P} [Φ.Monoidal] {F : M ⥤ P} [F.Monoidal] {G : N ⥤ P} [G.Monoidal]

/-- If a functor `T` of two variables becomes a tensor product `F x ⊗ G y` under a functor `Φ`, then
its first variable becomes `F`. -/
theorem exists_fstFunctor_comp_iso (e : T ⋙ Φ ≅ F.prod G ⋙ tensor P)
    [NatTrans.IsMonoidal e.hom] : ∃ e : F ≅ fstFunctor T ⋙ Φ, NatTrans.IsMonoidal e.hom := by
  let _ := Functor.constUnitMonoidalB M (D := N)
  obtain ⟨i, hi⟩ := exists_fstFunctor_prod_tensor_iso F G
  let K : M ⥤ M × N := Functor.prod' (𝟭 M) ((Functor.const M).obj (𝟙_ N))
  let i' : F ≅ K ⋙ F.prod G ⋙ tensor P := i
  have : NatTrans.IsMonoidal i'.hom := hi
  exact ⟨i' ≪≫ Functor.isoWhiskerLeft K e.symm ≪≫ (Functor.associator K T Φ).symm,
    inferInstanceAs (NatTrans.IsMonoidal (i'.hom ≫ Functor.whiskerLeft K e.inv ≫
      (Functor.associator K T Φ).inv))⟩

/-- If a functor `T` of two variables becomes a tensor product `F x ⊗ G y` under a functor `Φ`, then
its second variable becomes `G`. -/
theorem exists_sndFunctor_comp_iso (e : T ⋙ Φ ≅ F.prod G ⋙ tensor P)
    [NatTrans.IsMonoidal e.hom] : ∃ e : G ≅ sndFunctor T ⋙ Φ, NatTrans.IsMonoidal e.hom := by
  let _ := Functor.constUnitMonoidalB N (D := M)
  obtain ⟨i, hi⟩ := exists_sndFunctor_prod_tensor_iso F G
  let K : N ⥤ M × N := Functor.prod' ((Functor.const N).obj (𝟙_ M)) (𝟭 N)
  let i' : G ≅ K ⋙ F.prod G ⋙ tensor P := i
  have : NatTrans.IsMonoidal i'.hom := hi
  exact ⟨i' ≪≫ Functor.isoWhiskerLeft K e.symm ≪≫ (Functor.associator K T Φ).symm,
    inferInstanceAs (NatTrans.IsMonoidal (i'.hom ≫ Functor.whiskerLeft K e.inv ≫
      (Functor.associator K T Φ).inv))⟩

end FurtherTheorems.RelativeProduct
