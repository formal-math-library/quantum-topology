import Canon.InfinityCat.CoCartesian
import Canon.Lemmas.InfinityCat.FamilyColimitExistence.CartesianSections
import Canon.Lemmas.InfinityCat.Monadicity.RelativeNerveFibre

/-!
# Families of infinity-categories along an isomorphism of the base

Following a map by an isomorphism of the base changes neither its fibres nor its coCartesian and
Cartesian edges.  The two infinity-categories of Cartesian sections are isomorphic, and the values
correspond.

## Main results

* `InfinityCat.fibre_comp_of_isIso`, `InfinityCat.isCartesianEdge_comp_iso`.
* `InfinityCat.BaseIso.isCoCartesianFibration`, `InfinityCat.BaseIso.of_isAssociatedFunctor`.
* `InfinityCat.BaseIso.exists_isIso_cartesianSections`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

noncomputable section

namespace InfinityCat

variable {X S T : SSet.{u}} (q : X ⟶ S)

/-- A fibre is the same after an isomorphism of the base. -/
theorem fibre_comp_of_isIso (ψ : S ⟶ T) [IsIso ψ] (s : S _⦋0⦌) :
    fibre (q ≫ ψ) (ψ.app _ s) = fibre q s := by
  ext d x
  have hinj : Function.Injective (ψ.app d) :=
    ((isIso_iff_bijective _).1 inferInstance).1
  have key : ∀ f : d.unop ⟶ ⦋0⦌,
      T.map f.op (ψ.app _ s) = ψ.app d (q.app d x) ↔ S.map f.op s = q.app d x := fun f =>
    ⟨fun h => hinj ((NatTrans.naturality_apply ψ f.op s).trans h),
      fun h => (NatTrans.naturality_apply ψ f.op s).symm.trans (congrArg _ h)⟩
  exact (Subcomplex.mem_ofSimplex_obj_iff _ _).trans
    ((exists_congr key).trans (Subcomplex.mem_ofSimplex_obj_iff _ _).symm)

/-- An isomorphism of the base keeps Cartesian edges. -/
theorem isCartesianEdge_comp_iso (e : S ⟶ T) [IsIso e] {a : X _⦋1⦌}
    (ha : SSet.IsCartesianEdge q a) : SSet.IsCartesianEdge (q ≫ e) a := by
  intro n σ τ hd sq
  have sq' : CommSq σ (Λ[n + 2, Fin.last (n + 2)] : (Δ[n + 2] : SSet.{u}).Subcomplex).ι q
      (τ ≫ inv e) :=
    ⟨by rw [← cancel_mono e]; simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id];
        exact sq.w⟩
  have := ha n σ (τ ≫ inv e) hd sq'
  exact ⟨⟨sq'.lift, sq'.fac_left, by
    rw [← Category.assoc, sq'.fac_right, Category.assoc, IsIso.inv_hom_id, Category.comp_id]⟩⟩

namespace BaseIso

variable (φ : S ≅ T)

/-- A coCartesian fibration stays one after an isomorphism of the base. -/
theorem isCoCartesianFibration (hq : IsCoCartesianFibration q) :
    IsCoCartesianFibration (q ≫ φ.hom) := by
  have := hq.1
  refine ⟨⟨innerFibrations.comp_mem _ _ hq.1.mem
    (MorphismProperty.of_isIso _ φ.hom)⟩, fun x f hf => ?_⟩
  obtain ⟨e, he₁, hef, he⟩ := hq.2 x (φ.inv.app _ f) (by
    rw [← δ_naturality_apply, hf, ← NatTrans.comp_app_apply, Category.assoc, φ.hom_inv_id,
      Category.comp_id])
  refine ⟨e, he₁, ?_, Monadicity.isCoCartesianEdge_comp_iso φ.hom he⟩
  rw [NatTrans.comp_app_apply, hef, ← NatTrans.comp_app_apply, φ.inv_hom_id]
  rfl

/-- A property of the maps between fibres holds for all associated functors after an isomorphism
of the base when it holds for them before. -/
theorem of_isAssociatedFunctor {P : ∀ {A B : SSet.{u}}, (A ⟶ B) → Prop}
    (hP : ∀ (s t : S _⦋0⦌) (f : Edge s t) (F : (fibre q s : SSet.{u}) ⟶ fibre q t),
      IsAssociatedFunctor q f F → P F)
    (s' t' : T _⦋0⦌) (f : Edge s' t')
    (F : (fibre (q ≫ φ.hom) s' : SSet.{u}) ⟶ fibre (q ≫ φ.hom) t')
    (hF : IsAssociatedFunctor (q ≫ φ.hom) f F) : P F := by
  obtain ⟨h, ⟨hh, hc⟩, h₀, h₁⟩ := hF
  have hfib : ∀ t : T _⦋0⦌, fibre (q ≫ φ.hom) t = fibre q (φ.inv.app _ t) := fun t => by
    conv_lhs => rw [show t = φ.hom.app _ (φ.inv.app _ t) by
      rw [← NatTrans.comp_app_apply, φ.inv_hom_id]; rfl]
    exact fibre_comp_of_isIso q φ.hom _
  suffices key : ∀ (A A' : X.Subcomplex), A = fibre q (φ.inv.app _ s') →
      A' = fibre q (φ.inv.app _ t') → ∀ (F : (A : SSet.{u}) ⟶ A') (h : (A : SSet.{u}) ⊗ Δ[1] ⟶ X),
      h ≫ q = snd _ _ ≫ SSet.yonedaEquiv.symm (f.map φ.inv).edge →
      (∀ k, IsCoCartesianEdge q (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ h))) →
      ι₀ ≫ h = A.ι → ι₁ ≫ h = F ≫ A'.ι → P F by
    refine key _ _ (hfib s') (hfib t') F h ?_ (fun k => ?_) h₀ h₁
    · rw [← cancel_mono φ.hom, Category.assoc, hh, Category.assoc,
        SSet.yonedaEquiv_symm_comp, Edge.map_edge, ← NatTrans.comp_app_apply, φ.inv_hom_id]
      rfl
    · have := Monadicity.isCoCartesianEdge_comp_iso φ.inv (hc k)
      rwa [Category.assoc, φ.hom_inv_id, Category.comp_id] at this
  rintro A A' rfl rfl F h hh hc h₀ h₁
  exact hP _ _ (f.map φ.inv) F ⟨h, ⟨hh, hc⟩, h₀, h₁⟩

variable [InnerFibration q] [InnerFibration (q ≫ φ.hom)]

/-- **Cartesian sections along an isomorphism of the base.** -/
theorem exists_isIso_cartesianSections :
    ∃ Θ : (cartesianSections q : SSet.{u}) ⟶ cartesianSections (q ≫ φ.hom), IsIso Θ ∧
      ∀ s, Θ ≫ cartesianSectionsValue (q ≫ φ.hom) (φ.hom.app _ s) ≫
          (fibre (q ≫ φ.hom) (φ.hom.app _ s)).ι =
        cartesianSectionsValue q s ≫ (fibre q s).ι := by
  let j := fun {Z R : SSet.{u}} (p : Z ⟶ R) =>
    (cartesianSections p).ι ≫ (sectionsWith p (𝟙 R) fun _ => True).ι
  have hS : (sectionsWith (q ≫ φ.hom) (𝟙 T) fun _ => True) =
      sectionsWith q φ.inv fun _ => True := by
    have hv : homVertexEquiv T T (𝟙 T) =
        ((ihom T).map φ.hom).app _ (homVertexEquiv T S φ.inv) := by
      apply (homVertexEquiv T T).symm.injective
      rw [homVertexEquiv_symm_map_app, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
        φ.inv_hom_id]
    refine congrArg (fun A => A ⊓ fullSubcomplex ((ihom T).obj X) {_x | True}) ?_
    change fibre ((ihom T).map (q ≫ φ.hom)) _ = fibre ((ihom T).map q) _
    rw [Functor.map_comp, hv]
    exact fibre_comp_of_isIso _ _ _
  let a : (sectionsWith q (𝟙 S) fun _ => True : SSet.{u}) ⟶
      (sectionsWith (q ≫ φ.hom) (𝟙 T) fun _ => True : SSet.{u}) :=
    sectionsPrecomposition (P := fun _ => True) (Category.comp_id φ.inv)
      (fun _ _ _ => trivial) ≫ Subcomplex.homOfLE hS.ge
  let b : (sectionsWith (q ≫ φ.hom) (𝟙 T) fun _ => True : SSet.{u}) ⟶
      (sectionsWith q (𝟙 S) fun _ => True : SSet.{u}) :=
    Subcomplex.homOfLE hS.le ≫ sectionsPrecomposition (P := fun _ => True) φ.hom_inv_id
      (fun _ _ _ => trivial)
  have ha : a ≫ (sectionsWith (q ≫ φ.hom) (𝟙 T) fun _ => True).ι =
      (sectionsWith q (𝟙 S) fun _ => True).ι ≫ (MonoidalClosed.pre φ.inv).app X := by
    rw [Category.assoc, Subcomplex.homOfLE_ι, sectionsPrecomposition_ι]
  have hb : b ≫ (sectionsWith q (𝟙 S) fun _ => True).ι =
      (sectionsWith (q ≫ φ.hom) (𝟙 T) fun _ => True).ι ≫ (MonoidalClosed.pre φ.hom).app X := by
    rw [Category.assoc, sectionsPrecomposition_ι, Subcomplex.homOfLE_ι_assoc]
  let A : (cartesianSections q : SSet.{u}) ⟶ cartesianSections (q ≫ φ.hom) :=
    Subcomplex.lift ((cartesianSections q).ι ≫ a) (range_le_fullSubcomplex _ fun x f => by
      have hx : IsCartesianSection q x.1 :=
        (vertex_mem_fullSubcomplex_iff (P := {z | IsCartesianSection q z}) _).1 x.2
      have e : (((cartesianSections q).ι ≫ a).app _ x).1 =
          ((MonoidalClosed.pre φ.inv).app X).app _ x.1.1 :=
        congrArg (fun k => k.app (op ⦋0⦌) x.1) ha
      rw [e, homVertexEquiv_symm_pre_app, NatTrans.comp_app_apply]
      exact isCartesianEdge_comp_iso q φ.hom (hx _))
  let B : (cartesianSections (q ≫ φ.hom) : SSet.{u}) ⟶ cartesianSections q :=
    Subcomplex.lift ((cartesianSections (q ≫ φ.hom)).ι ≫ b) (range_le_fullSubcomplex _ fun x f => by
      have hx : IsCartesianSection (q ≫ φ.hom) x.1 :=
        (vertex_mem_fullSubcomplex_iff (P := {z | IsCartesianSection (q ≫ φ.hom) z}) _).1 x.2
      have e : (((cartesianSections (q ≫ φ.hom)).ι ≫ b).app _ x).1 =
          ((MonoidalClosed.pre φ.hom).app X).app _ x.1.1 :=
        congrArg (fun k => k.app (op ⦋0⦌) x.1) hb
      rw [e, homVertexEquiv_symm_pre_app, NatTrans.comp_app_apply]
      have := isCartesianEdge_comp_iso (q ≫ φ.hom) φ.inv (hx (φ.hom.app _ f))
      rwa [Category.assoc, φ.hom_inv_id, Category.comp_id] at this)
  have hA : A ≫ j (q ≫ φ.hom) = j q ≫ (MonoidalClosed.pre φ.inv).app X := by
    rw [Subcomplex.lift_ι_assoc, Category.assoc, ha, Category.assoc]
  have hB : B ≫ j q = j (q ≫ φ.hom) ≫ (MonoidalClosed.pre φ.hom).app X := by
    rw [Subcomplex.lift_ι_assoc, Category.assoc, hb, Category.assoc]
  have hpre : ∀ {K L : SSet.{u}} (f : K ⟶ L) (g : L ⟶ K), f ≫ g = 𝟙 K →
      (MonoidalClosed.pre g).app X ≫ (MonoidalClosed.pre f).app X = 𝟙 _ := fun f g h => by
    rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map, h, MonoidalClosed.pre_id, NatTrans.id_app]
  have : ∀ {Z R : SSet.{u}} (p : Z ⟶ R), Mono (j p) := fun p =>
    inferInstanceAs (Mono ((cartesianSections p).ι ≫ _))
  refine ⟨A, ⟨B, ?_, ?_⟩, fun s => ?_⟩
  · rw [← cancel_mono (j q), Category.assoc, hB, reassoc_of% hA, hpre _ _ φ.hom_inv_id,
      Category.comp_id, Category.id_comp]
  · rw [← cancel_mono (j (q ≫ φ.hom)), Category.assoc, hA, reassoc_of% hB,
      hpre _ _ φ.inv_hom_id, Category.comp_id, Category.id_comp]
  · have hev : ∀ {Z R : SSet.{u}} (p : Z ⟶ R) [InnerFibration p] (t : R _⦋0⦌),
        cartesianSectionsValue p t ≫ (fibre p t).ι =
          lift (SSet.const t) (𝟙 _) ≫ MonoidalClosed.uncurry (j p) := fun p _ t => by
      rw [cartesianSectionsValue_ι, cartesianSectionsEval, ← Category.assoc, comp_lift, lift_snd,
        lift_fst]
    rw [hev, hev, ← Category.assoc, comp_lift, comp_const, Category.comp_id,
      show lift (SSet.const (φ.hom.app _ s)) A = lift (SSet.const (φ.hom.app _ s)) (𝟙 _) ≫
        T ◁ A by rw [lift_whiskerLeft, Category.id_comp],
      Category.assoc, ← MonoidalClosed.uncurry_natural_left, hA,
      MonoidalClosed.uncurry_pre_app, ← Category.assoc, lift_whiskerRight, const_comp,
      ← NatTrans.comp_app_apply, φ.hom_inv_id]
    rfl

end BaseIso

end InfinityCat
