import Canon.Lemmas.InfinityCat.CommutativeModules.SegalPartition
import Canon.Lemmas.InfinityCat.Proofs.MapsOverEquivalence
import Canon.Lemmas.InfinityCat.SectionPrecomposition

/-!
# Maps over a base that are determined by several restrictions

Let `O' i ⟶ O` be maps over a base.  If families of maps from `O` to `V` over the base are given by
families of maps from the `O' i`, then the infinity-category of such maps is a product.

## Main results

* `InfinityCat.isEquivalence_pi_lift_mapsOverMap`: a criterion, in terms of families.
* `InfinityCat.isEquivalence_pi_lift_mapsOverMap_of_subset`: smaller sets of maps.
-/

universe u w

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

noncomputable section

namespace InfinityCat

variable {ι : Type w} [HasProductsOfShape ι SSet.{u}] {O V S : SSet.{u}} {O' : ι → SSet.{u}}
  {p : O ⟶ S} {p' : ∀ i, O' i ⟶ S} {q : V ⟶ S} {F : ∀ i, O' i ⟶ O} {A : Set (O ⟶ V)}
  {A' : ∀ i, Set (O' i ⟶ V)}

/-- The family of all maps over the base in `A` lies over the base. -/
theorem uncurry_mapsOver_ι_comp :
    MonoidalClosed.uncurry (mapsOver p q A).ι ≫ q = fst O _ ≫ p := by
  rw [← MonoidalClosed.uncurry_natural_right, mapsOver_ι_comp, uncurry_const_eq_fst_comp,
    Equiv.symm_apply_apply]

/-- The members of a family of maps over the base in `A`. -/
theorem lift_const_comp_uncurry_mem {K : SSet.{u}} (g : K ⟶ (mapsOver p q A : SSet.{u}))
    (k : K _⦋0⦌) :
    lift (𝟙 O) (SSet.const k) ≫ MonoidalClosed.uncurry (g ≫ (mapsOver p q A).ι) ∈ A := by
  rw [← homVertexEquiv_symm_app_eq_lift_comp_uncurry]
  exact (vertex_mem_fullSubcomplex_iff _).1 (g.app _ k).2.2

/-- Restriction to several sources is jointly an equivalence if families of maps over the base
extend and are determined by their restrictions. -/
theorem isEquivalence_pi_lift_mapsOverMap [Quasicategory V] [InnerFibration q]
    (hF : ∀ i, F i ≫ p = p' i) (hA : ∀ i, ∀ a ∈ A, F i ≫ a ≫ 𝟙 V ∈ A' i)
    (hE : ∀ (K : SSet.{u}) (B : ∀ i, O' i ⊗ K ⟶ V), (∀ i, B i ≫ q = fst _ K ≫ p' i) →
      (∀ i k, lift (𝟙 _) (SSet.const k) ≫ B i ∈ A' i) → ∃ G : O ⊗ K ⟶ V, G ≫ q = fst _ K ≫ p ∧
        (∀ k, lift (𝟙 _) (SSet.const k) ≫ G ∈ A) ∧
        ∀ i, AreNaturallyEquivalentOver q (F i ▷ K ≫ G) (B i))
    (hU : ∀ (K : SSet.{u}) (G G' : O ⊗ K ⟶ V), G ≫ q = fst _ K ≫ p → G' ≫ q = fst _ K ≫ p →
      (∀ k, lift (𝟙 _) (SSet.const k) ≫ G ∈ A) → (∀ k, lift (𝟙 _) (SSet.const k) ≫ G' ∈ A) →
      (∀ i, AreNaturallyEquivalentOver q (F i ▷ K ≫ G) (F i ▷ K ≫ G')) →
        AreNaturallyEquivalentOver q G G') :
    IsEquivalence (Pi.lift fun i =>
      mapsOverMap (F i) (𝟙 V) (hF i) (Category.id_comp q) (hA i)) := by
  let M := mapsOver p q A
  let T (i : ι) := mapsOver (p' i) q (A' i)
  let P : SSet.{u} := ∏ᶜ fun i => (T i : SSet.{u})
  let R (i : ι) : (M : SSet.{u}) ⟶ (T i : SSet.{u}) :=
    mapsOverMap (F i) (𝟙 V) (hF i) (Category.id_comp q) (hA i)
  have hR (i : ι) : R i ≫ (T i).ι = M.ι ≫ (MonoidalClosed.pre (F i)).app V := by
    refine (mapsOverMap_ι (hF i) (Category.id_comp q) (hA i)).trans ?_
    rw [ihomMap, CategoryTheory.Functor.map_id, Category.comp_id]
  let B (i : ι) : O' i ⊗ P ⟶ V :=
    MonoidalClosed.uncurry (Pi.π (fun i => (T i : SSet.{u})) i ≫ (T i).ι)
  have : Quasicategory (M : SSet.{u}) := quasicategory_inf_fullSubcomplex _ _
  have (i : ι) : Quasicategory (T i : SSet.{u}) := quasicategory_inf_fullSubcomplex _ _
  obtain ⟨G, hG, hGA, hGB⟩ := hE P B (fun i => by
    rw [show B i = O' i ◁ _ ≫ _ from MonoidalClosed.uncurry_natural_left _ _, Category.assoc,
      uncurry_mapsOver_ι_comp, whiskerLeft_fst_assoc]) fun i k => lift_const_comp_uncurry_mem _ k
  obtain ⟨I, hI⟩ : ∃ I : P ⟶ (M : SSet.{u}), MonoidalClosed.uncurry (I ≫ M.ι) = G :=
    exists_hom_sectionsWith (P := (· ∈ A)) G hG hGA
  have hRI {K : SSet.{u}} (k : K ⟶ (M : SSet.{u})) (i : ι) :
      MonoidalClosed.uncurry ((k ≫ R i) ≫ (T i).ι) =
        F i ▷ K ≫ MonoidalClosed.uncurry (k ≫ M.ι) := by
    rw [Category.assoc, hR, ← Category.assoc, MonoidalClosed.uncurry_natural_left,
      MonoidalClosed.uncurry_pre, whisker_exchange_assoc, ← MonoidalClosed.uncurry_eq]
  have hG' {K : SSet.{u}} (k : K ⟶ (M : SSet.{u})) :
      MonoidalClosed.uncurry (k ≫ M.ι) ≫ q = fst O K ≫ p := by
    rw [MonoidalClosed.uncurry_natural_left, Category.assoc, uncurry_mapsOver_ι_comp,
      whiskerLeft_fst_assoc]
  refine ⟨inferInstance, inferInstance, I, ?_, ?_⟩
  · refine (areNaturallyEquivalent_of_uncurry ?_).symm
    refine hU _ _ _ (hG' _) (hG' _) (fun k => lift_const_comp_uncurry_mem _ k)
      (fun k => lift_const_comp_uncurry_mem _ k) fun i => ?_
    have h₁ : F i ▷ (M : SSet.{u}) ≫ MonoidalClosed.uncurry ((Pi.lift R ≫ I) ≫ M.ι) =
        O' i ◁ Pi.lift R ≫ F i ▷ P ≫ G := by
      rw [Category.assoc, MonoidalClosed.uncurry_natural_left, hI, whisker_exchange_assoc]
    have h₂ : F i ▷ (M : SSet.{u}) ≫ MonoidalClosed.uncurry (𝟙 _ ≫ M.ι) =
        O' i ◁ Pi.lift R ≫ B i := by
      rw [← hRI, Category.id_comp, ← MonoidalClosed.uncurry_natural_left, ← Category.assoc,
        Pi.lift_π]
    exact h₁ ▸ h₂ ▸ (hGB i).precomp_of_quasicategory (O' i ◁ Pi.lift R)
  · have e : I ≫ Pi.lift R = Pi.lift fun i => I ≫ R i :=
      Pi.hom_ext _ _ fun i => by rw [Category.assoc, Pi.lift_π, Pi.lift_π]
    have e' : 𝟙 P = Pi.lift fun i => Pi.π (fun i => (T i : SSet.{u})) i :=
      Pi.hom_ext _ _ fun i => by rw [Category.id_comp, Pi.lift_π]
    refine e ▸ e' ▸ AreNaturallyEquivalent.pi_lift fun i => areNaturallyEquivalent_of_uncurry ?_
    exact ((hRI I i).trans (congrArg (F i ▷ P ≫ ·) hI)) ▸ hGB i

section Full

variable {Z : ι → SSet.{u}}

/-- Vertices of a product are equivalent if their components are. -/
theorem exists_invertibleEdge_pi {x y : (∏ᶜ Z) _⦋0⦌}
    (h : ∀ i, ∃ e : Edge ((Pi.π Z i).app _ x) ((Pi.π Z i).app _ y), IsInvertibleEdge e) :
    ∃ e : Edge x y, IsInvertibleEdge e := by
  choose e he using h
  let s : (∏ᶜ Z) _⦋1⦌ := SSet.yonedaEquiv (Pi.lift fun i => SSet.yonedaEquiv.symm (e i).edge)
  have hs (i : ι) : (Pi.π Z i).app _ s = (e i).edge := by
    rw [← SSet.yonedaEquiv_comp, Pi.lift_π, Equiv.apply_symm_apply]
  refine ⟨Edge.mk s (pi_obj_ext _ _ _ fun i => ?_) (pi_obj_ext _ _ _ fun i => ?_),
    isInvertibleEdge_pi _ fun i => isInvertibleEdge_of_edge_eq (hs i).symm (he i)⟩
  · rw [δ_naturality_apply, hs, (e i).src_eq]
  · rw [δ_naturality_apply, hs, (e i).tgt_eq]

/-- The part of a product whose vertices lie in given parts of the factors is the product of these
parts. -/
def piFullIso (Q : ∀ i, (Z i) _⦋0⦌ → Prop) :
    ((∏ᶜ Z).fullSubcomplex_o (fun b => ∀ i, Q i ((Pi.π Z i).app _ b)) : SSet.{u}) ≅
      ∏ᶜ fun i => ((Z i).fullSubcomplex_o (Q i) : SSet.{u}) where
  hom := Pi.lift fun i => fullPartMap (Pi.π Z i) fun _ hb => hb i
  inv := Subcomplex.lift (Limits.Pi.map fun i => ((Z i).fullSubcomplex_o (Q i)).ι) (by
    rintro Δ _ ⟨x, rfl⟩ v i
    have h := ((Pi.π (fun i => ((Z i).fullSubcomplex_o (Q i) : SSet.{u})) i).app Δ x).2 v
    refine cast (congrArg (Q i) ?_) h
    have e := ConcreteCategory.congr_hom (NatTrans.congr_app
      (Limits.Pi.map_π (fun i => ((Z i).fullSubcomplex_o (Q i)).ι) i) Δ) x
    exact (congrArg ((Z i).map _) e.symm).trans (NatTrans.naturality_apply (Pi.π Z i) _ _).symm)
  hom_inv_id := by
    rw [← cancel_mono (Subcomplex.ι _)]
    refine Pi.hom_ext _ _ fun i => ?_
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (Limits.Pi.map_π (fun i => ((Z i).fullSubcomplex_o (Q i)).ι) i)).trans ?_)
    rw [Pi.lift_π_assoc]
    rfl
  inv_hom_id := Pi.hom_ext _ _ fun i => by
    rw [Category.assoc, Pi.lift_π, Category.id_comp, ← cancel_mono (Subcomplex.ι _), Category.assoc]
    exact (Subcomplex.lift_ι_assoc _ _ _).trans (Limits.Pi.map_π _ i)

theorem piFullIso_hom_π (Q : ∀ i, (Z i) _⦋0⦌ → Prop) (i : ι) :
    (piFullIso Q).hom ≫ Pi.π _ i = fullPartMap (Pi.π Z i) fun _ hb => hb i :=
  Pi.lift_π _ _

end Full

/-- The infinity-category of the maps over the base in `A` is a full part of a larger one. -/
def mapsOverFullIso {A₁ : Set (O ⟶ V)} (hA : ∀ a ∈ A, a ≫ q = p → a ∈ A₁) :
    (mapsOver p q A : SSet.{u}) ≅ ((mapsOver p q A₁ : SSet.{u}).fullSubcomplex_o
      (fun x => (homVertexEquiv O V).symm x.1 ∈ A) : SSet.{u}) where
  hom := Subcomplex.lift (Subcomplex.homOfLE
      ((mapsOver_inf_fullSubcomplex hA).symm.le.trans inf_le_left)) (by
    rintro Δ _ ⟨x, rfl⟩ v
    exact x.2.2 _)
  inv := Subcomplex.lift (Subcomplex.ι _ ≫ (mapsOver p q A₁).ι) (by
    rintro Δ _ ⟨x, rfl⟩
    refine ⟨x.1.2.1, fun v => ?_⟩
    have e := x.2 (v.toOrderHom 0)
    rw [← SimplexCategory.eq_const_of_zero v] at e
    exact e)
  hom_inv_id := rfl
  inv_hom_id := rfl

/-- If restriction to several sources is jointly an equivalence for the maps over the base in `A₁`
and `A₁' i`, then so it is for the maps in smaller sets `A` and `A' i`, provided that all tuples of
maps in the `A' i` come from maps in `A`, up to equivalence over the base. -/
theorem isEquivalence_pi_lift_mapsOverMap_of_subset [Quasicategory V] [InnerFibration q]
    {A₁ : Set (O ⟶ V)} {A₁' : ∀ i, Set (O' i ⟶ V)} {hF : ∀ i, F i ≫ p = p' i}
    {h₁ : ∀ i, ∀ a ∈ A₁, F i ≫ a ≫ 𝟙 V ∈ A₁' i}
    (hE : IsEquivalence (Pi.lift fun i =>
      mapsOverMap (F i) (𝟙 V) (hF i) (Category.id_comp q) (h₁ i)))
    (hA : ∀ a ∈ A, a ≫ q = p → a ∈ A₁) (hA' : ∀ i, ∀ a ∈ A' i, a ≫ q = p' i → a ∈ A₁' i)
    {h : ∀ i, ∀ a ∈ A, F i ≫ a ≫ 𝟙 V ∈ A' i}
    (ess : ∀ a' : ∀ i, O' i ⟶ V, (∀ i, a' i ∈ A' i) → (∀ i, a' i ≫ q = p' i) →
      ∃ a ∈ A, a ≫ q = p ∧ ∀ i, AreNaturallyEquivalentOver q (F i ≫ a) (a' i)) :
    IsEquivalence (Pi.lift fun i => mapsOverMap (F i) (𝟙 V) (hF i) (Category.id_comp q) (h i)) := by
  let M := mapsOver p q A₁
  let T (i : ι) := mapsOver (p' i) q (A₁' i)
  let Q (i : ι) (x : (T i : SSet.{u}) _⦋0⦌) : Prop := (homVertexEquiv (O' i) V).symm x.1 ∈ A' i
  let R (i : ι) : (M : SSet.{u}) ⟶ (T i : SSet.{u}) :=
    mapsOverMap (F i) (𝟙 V) (hF i) (Category.id_comp q) (h₁ i)
  have hR (i : ι) (x : (M : SSet.{u}) _⦋0⦌) :
      (Pi.π (fun i => (T i : SSet.{u})) i).app _ ((Pi.lift R).app _ x) = (R i).app _ x :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (Pi.lift_π R i) (op ⦋0⦌)) x
  have : Quasicategory (M : SSet.{u}) := hE.1
  have : Quasicategory (∏ᶜ fun i => (T i : SSet.{u})) := hE.2.1
  have hPQ (x : (M : SSet.{u}) _⦋0⦌) (hx : (homVertexEquiv O V).symm x.1 ∈ A) (i : ι) :
      Q i ((Pi.π (fun i => (T i : SSet.{u})) i).app _ ((Pi.lift R).app _ x)) :=
    hR i x ▸ (vertex_mem_fullSubcomplex_iff _).1 ((mapsOverMap (F i) (𝟙 V) (hF i)
      (Category.id_comp q) (h i)).app _ ⟨x.1, x.2.1, (vertex_mem_fullSubcomplex_iff _).2 hx⟩).2.2
  have key := isCategoricalEquivalence_fullPartMap
    (P := fun x : (M : SSet.{u}) _⦋0⦌ => (homVertexEquiv O V).symm x.1 ∈ A)
    (Q := fun b => ∀ i, Q i ((Pi.π (fun i => (T i : SSet.{u})) i).app _ b))
    ((isEquivalence_iff_isCategoricalEquivalence _).1 hE) hPQ fun b hb => by
      obtain ⟨a, ha, haq, hab⟩ := ess _ hb fun i => comp_eq_of_mem_mapsOver _
      let x : (M : SSet.{u}) _⦋0⦌ := ⟨_, homVertexEquiv_mem_mapsOver (hA _ ha haq) haq⟩
      obtain ⟨e, he⟩ := exists_invertibleEdge_pi (x := (Pi.lift R).app _ x) (y := b) fun i =>
        (hR i x).symm ▸ exists_edge_mapsOver (x := (R i).app _ x)
          (y := (Pi.π (fun i => (T i : SSet.{u})) i).app _ b) (hab i)
      exact ⟨x, e, ha, he.nonempty_invStruct⟩
  have := SSet.quasicategory_fullSubcomplex (X := (M : SSet.{u}))
    fun x => (homVertexEquiv O V).symm x.1 ∈ A
  have := SSet.quasicategory_fullSubcomplex (X := ∏ᶜ fun i => (T i : SSet.{u}))
    fun b => ∀ i, Q i ((Pi.π (fun i => (T i : SSet.{u})) i).app _ b)
  have hπ (i : ι) : (piFullIso Q).hom ≫ Limits.Pi.map (fun i => (mapsOverFullIso (hA' i)).inv) ≫
      Pi.π (fun i => (mapsOver (p' i) q (A' i) : SSet.{u})) i =
        fullPartMap (Pi.π (fun i => (T i : SSet.{u})) i) (fun _ hb => hb i) ≫
          (mapsOverFullIso (hA' i)).inv := by
    rw [Limits.Pi.map_π, ← Category.assoc, piFullIso_hom_π]
  have e : (Pi.lift fun i => mapsOverMap (F i) (𝟙 V) (hF i) (Category.id_comp q) (h i)) =
      (mapsOverFullIso hA).hom ≫ fullPartMap (Pi.lift R) hPQ ≫
        (piFullIso Q ≪≫ Limits.Pi.mapIso fun i => (mapsOverFullIso (hA' i)).symm).hom := by
    refine Pi.hom_ext _ _ fun i => ?_
    rw [Pi.lift_π, Category.assoc, Category.assoc, Iso.trans_hom, Category.assoc]
    have hc : fullPartMap (Pi.lift R) hPQ ≫ fullPartMap (Pi.π (fun i => (T i : SSet.{u})) i)
        (P := fun b => ∀ i, Q i ((Pi.π (fun i => (T i : SSet.{u})) i).app _ b)) (Q := Q i)
          (fun _ hb => hb i) = fullPartMap (R i) fun x hx => hR i x ▸ hPQ x hx i := by
      rw [← cancel_mono (Subcomplex.ι _)]
      exact congrArg (Subcomplex.ι _ ≫ ·) (Pi.lift_π R i)
    refine Eq.trans ?_ (congrArg ((mapsOverFullIso hA).hom ≫ ·)
      ((congrArg (· ≫ (mapsOverFullIso (hA' i)).inv) hc.symm).trans ((Category.assoc _ _ _).trans
        (congrArg (fullPartMap (Pi.lift R) hPQ ≫ ·) (hπ i).symm))))
    rfl
  rw [e]
  exact ((isEquivalence_iff_isCategoricalEquivalence _).2 key).iso_comp_iso _ _

end InfinityCat
