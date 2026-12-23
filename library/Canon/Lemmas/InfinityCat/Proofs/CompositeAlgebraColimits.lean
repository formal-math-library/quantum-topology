import Canon.Bridge.Proofs.HigherCat.Morita.UpleSpaces
import Canon.Lemmas.ComparisonTheorems.CompositeAlgebra.KanExtension
import Canon.Lemmas.FoundationalLemmas.SiftedComplete.ConstantDiagram
import Canon.Lemmas.InfinityCat.Proofs.ColimitFamilyPreserves
import Canon.Lemmas.FurtherNotions.GluedExcision.EquivalentCocones
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Centre.SectionTransports

/-!
# Colimits of composite algebras

Sifted colimits of composite algebras exist and are computed place by place, if the underlying
infinity-categories have these colimits and tensor products preserve them.  So restriction of
composite algebras along a map of shapes preserves them.

## Main results

* `InfinityCat.isColimitCocone_of_cones`: colimits commute with colimits.
* `InfinityCat.isComposite_of_family`: colimits of composite algebras are composite.
* `InfinityCat.exists_isColimitCocone_composites`: they exist, place by place.
* `InfinityCat.preservesColimitsOfShape_restrAlg`: restriction preserves them.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open SSet hiding cone core coreMap kanComplex_core rlp_coreMap coreMap_id coreMap_comp
open ComparisonTheorems.CompositeAlgebra

noncomputable section

namespace InfinityCat

section Cones

variable {A K E : SSet.{u}}

/-- **Colimits commute with colimits**, on the product of two cones. -/
theorem isColimitCocone_of_cones [Quasicategory E] (P : cone A ⊗ cone K ⟶ E)
    (hA : ∀ k : K _⦋0⦌, IsColimitCocone
      (pushout.inl _ _ ≫ lift (𝟙 _) (SSet.const ((coneBase K).app _ k)) ≫ P)
      (P.app _ (coneVertex A, (coneBase K).app _ k)))
    (hK : ∀ a : (cone A) _⦋0⦌, IsColimitCocone
      (pushout.inl _ _ ≫ lift (SSet.const a) (𝟙 _) ≫ P) (P.app _ (a, coneVertex K))) :
    IsColimitCocone (pushout.inl _ _ ≫ lift (𝟙 _) (SSet.const (coneVertex K)) ≫ P)
      (P.app _ (coneVertex A, coneVertex K)) := by
  let G : (K ⊗ cone A) ⊗ Δ[1] ⟶ E :=
    lift (fst _ _ ≫ snd _ _) (lift (fst _ _ ≫ fst _ _) (snd _ _) ≫ pushout.inl _ _) ≫ P
  have hv (a : (cone A) _⦋0⦌) : (lift (𝟙 _) (SSet.const (coneVertex K)) : cone A ⟶ _).app _ a =
      (a, coneVertex K) := Prod.ext rfl (SSet.const_app_vertex _ _)
  have := isColimitCocone_comp_colimitFamily G (lift (𝟙 _) (SSet.const (coneVertex K)) ≫ P) ?_
    (fun a => ?_) (pushout.inl _ _) (coneVertex A) ι₁_inl fun k => ?_
  · exact (congrArg (IsColimitCocone _) (congrArg (P.app _) (hv (coneVertex A)))).mp this
  · have e : ι₁ ≫ lift (fst (K ⊗ cone A) Δ[1] ≫ fst _ _) (snd _ _) = fst K (cone A) ≫ ι₁ := by
      ext d x <;> rfl
    rw [← Category.assoc, ← Category.assoc]
    refine congrArg (· ≫ P) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
    · simp
    · rw [Category.assoc, lift_snd, ← Category.assoc, e, Category.assoc, ι₁_inl, comp_const,
        Category.assoc, lift_snd, comp_const]
  · refine (congrArg₂ IsColimitCocone ?_ (congrArg (P.app _) (hv a)).symm).mp (hK a)
    rw [← Category.assoc, ← Category.assoc]
    refine congrArg (· ≫ P) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
    · ext d x
      rfl
    · ext d x
      rfl
  · refine (congrArg₂ IsColimitCocone ?_ rfl).mp (hA k)
    rw [← SSet.const_comp]
    rfl

end Cones

section Sections

/-- A cocone in a full part of a simplicial subset is a colimit cocone if it is one in the
subset. -/
theorem isColimitCocone_of_comp_inf_fullSubcomplex {L X : SSet.{u}} {A : X.Subcomplex}
    {P : Set (X _⦋0⦌)} {h : L ⊗ Δ[1] ⟶ (A ⊓ fullSubcomplex X P : X.Subcomplex)}
    {x : ((A ⊓ fullSubcomplex X P : X.Subcomplex) : SSet.{u}) _⦋0⦌}
    (hh : IsColimitCocone (h ≫ Subcomplex.homOfLE inf_le_left)
      ((Subcomplex.homOfLE (inf_le_left : A ⊓ fullSubcomplex X P ≤ A)).app _ x)) :
    IsColimitCocone h x := by
  let Q : Set ((A : SSet.{u}) _⦋0⦌) := Subtype.val ⁻¹' P
  let e : (fullSubcomplex (A : SSet.{u}) Q : SSet.{u}) ≅
      (A ⊓ fullSubcomplex X P : X.Subcomplex) :=
    { hom := Subcomplex.lift ((fullSubcomplex _ Q).ι ≫ A.ι) (by
        rintro m _ ⟨y, rfl⟩
        exact ⟨y.1.2, fun f => y.2 f⟩)
      inv := Subcomplex.lift (Subcomplex.homOfLE inf_le_left) (by
        rintro m _ ⟨y, rfl⟩
        exact fun f => y.2.2 f) }
  have := (isColimitCocone_of_comp_fullSubcomplex_ι (h ≫ e.inv) (e.inv.app _ x) hh).comp_iso e
  rwa [Category.assoc, e.inv_hom_id, Category.comp_id] at this

variable {K L X S : SSet.{u}} [Quasicategory S] {q : X ⟶ S} {u : K ⟶ S}
  {P : Set (((ihom K).obj X) _⦋0⦌)}

/-- A cocone of sections in a full part is a colimit cocone if its values are colimit cocones and
transports keep colimits. -/
theorem isColimitCocone_fullSections (hq : IsCoCartesianFibration q)
    (hF : ∀ {s t : S _⦋0⦌} (f : Edge s t), ∃ F, IsAssociatedFunctor q f F ∧
      PreservesColimitsOfShape L F)
    {h : L ⊗ Δ[1] ⟶ (fullSections q u P : SSet.{u})} {x : (fullSections q u P : SSet.{u}) _⦋0⦌}
    (hx : ι₁ ≫ h = SSet.const x)
    (hk : ∀ k, IsColimitCocone (h ≫ fullSectionsValue q u P k)
      ((fullSectionsValue q u P k).app _ x)) : IsColimitCocone h x := by
  refine isColimitCocone_of_comp_inf_fullSubcomplex
    (FieldTheoryResults.DefectTriple.isColimitCocone_sections_of_transports hq ?_ fun k t f => ?_)
  · rw [reassoc_of% hx, const_comp]
  · obtain ⟨T, hT, hT'⟩ := hF f
    refine ⟨T, hT, ?_⟩
    have := hT' _ _ (hk k)
    rwa [Category.assoc, Category.assoc] at this

end Sections

variable {n : ℕ} {C L : SSet.{u}} {p : C ⟶ NDelta.{u} n} {I : Fin n → SimplexCategory}

/-- The values at `b` of a family of maps over the base. -/
abbrev overFamilyValue {T : SSet.{u}} (Φ : NDelta.over.{u} I ⊗ T ⟶ C)
    (hΦ : Φ ≫ p = fst _ _ ≫ NDelta.overProj.{u} I) (b : (NDelta.over.{u} I) _⦋0⦌) :
    T ⟶ (fibre p ((NDelta.overProj.{u} I).app _ b) : SSet.{u}) :=
  Subcomplex.lift (lift (SSet.const b) (𝟙 T) ≫ Φ) (range_le_fibre _ _ _ (by
    rw [Category.assoc, hΦ, lift_fst_assoc, SSet.const_comp]))

/-- **Colimits of composite algebras are composite**, if they are taken place by place and stay
colimits after tensoring. -/
theorem isComposite_of_family (hp : IsDeltaMonoidal n p)
    (hgood : ∀ (k : Fin n) (D : SSet.{u}) (r : D ⟶ NDelta.{u} 1),
      IsUnderlyingMonoidal p k r → HasGoodRelativeTensorProducts r)
    (hL : ∀ x : (deltaUnderlying n p : SSet.{u}) _⦋0⦌,
      IsColimitCocone (SSet.const x : L ⊗ Δ[1] ⟶ (deltaUnderlying n p : SSet.{u})) x)
    {Φ : NDelta.over.{u} I ⊗ cone L ⟶ C} (hΦ : Φ ≫ p = fst _ _ ≫ NDelta.overProj.{u} I)
    (hv : ∀ (b : (NDelta.over.{u} I) _⦋0⦌)
      (f : Edge ((NDelta.overProj.{u} I).app _ b) (NDelta.corolla n)),
      ∃ T, IsAssociatedFunctor p f T ∧
        IsColimitCocone (pushout.inl _ _ ≫ overFamilyValue Φ hΦ b ≫ T)
          ((overFamilyValue Φ hΦ b ≫ T).app _ (coneVertex L)))
    (hM : ∀ l : L _⦋0⦌,
      DeltaAlg.IsComposite p I (lift (𝟙 _) (SSet.const ((coneBase L).app _ l)) ≫ Φ))
    (hM' : IsDeltaAlg (NDelta.overProj.{u} I) p (lift (𝟙 _) (SSet.const (coneVertex L)) ≫ Φ)) :
    DeltaAlg.IsComposite p I (lift (𝟙 _) (SSet.const (coneVertex L)) ≫ Φ) := by
  have hc := hp.isCoCartesianFibration
  have := hc.1
  have : Quasicategory (NDelta.{u} n) := inferInstanceAs (Quasicategory (nerve _))
  have : Quasicategory C := quasicategory_of_innerFibration p
  have : Quasicategory (deltaUnderlying n p : SSet.{u}) := quasicategory_fibre p _
  refine (isComposite_iff hp hgood hM').2 fun ξ F hF => ?_
  let κ : cone (cellularSlice ξ : SSet.{u}) ⟶ NDelta.over.{u} I :=
    activeCone (NDelta.overProj I) _ (corollaVertex ξ) ≫ (activePart _).ι
  obtain ⟨P, G, hG, hG₀, hG₁⟩ := exists_isUnderlyingPushforward hc (F := κ ▷ cone L ≫ Φ) (by
    intro y
    have e : (κ ▷ cone L ≫ Φ) ≫ p = (fst _ _ ≫ activeCone (NDelta.overProj I) _
        (corollaVertex ξ)) ≫ (activePart _).ι ≫ NDelta.overProj.{u} I := by
      rw [Category.assoc, hΦ, whiskerRight_fst_assoc, Category.assoc, Category.assoc]
    exact e ▸ isActiveEdge_app _ y)
  have key (t : (cone L) _⦋0⦌) (F : cone (cellularSlice ξ : SSet.{u}) ⟶ (activePart p : SSet.{u}))
      (hF : IsConeAt p (lift (𝟙 _) (SSet.const t) ≫ Φ) ξ F) : IsWeakDeltaOperadicColimit p F ↔
      IsColimitCocone (pushout.inl _ _ ≫ lift (𝟙 _) (SSet.const t) ≫ P)
        (P.app _ (coneVertex _, t)) := by
    obtain ⟨G', hG', h₀, h₁⟩ := IsUnderlyingPushforward.comp ⟨G, hG, hG₀, hG₁⟩
      (lift (𝟙 (cone (cellularSlice ξ : SSet.{u}))) (SSet.const t))
    refine (isWeakDeltaOperadicColimit_iff hG' (h₀.trans (Eq.trans ?_ hF.symm)) h₁).trans
      (iff_of_eq (congrArg (IsColimitCocone _) (congrArg (P.app _)
        (Prod.ext rfl (SSet.const_app_vertex _ _)))))
    refine Eq.trans (b := κ ≫ lift (𝟙 _) (SSet.const t) ≫ Φ) ?_ (Category.assoc _ _ _)
    rw [lift_whiskerRight_assoc, Category.id_comp, comp_lift_assoc, comp_const, Category.comp_id]
  refine (key _ F hF).2 (isColimitCocone_of_cones P (fun l => ?_) fun a => ?_)
  · obtain ⟨F', hF'⟩ := exists_isConeAt (hM l).2.2.1.1 ξ
    exact (key _ F' hF').1 ((isComposite_iff hp hgood (hM l).2.2.1).1 (hM l) ξ F' hF')
  · let e : C _⦋1⦌ := SSet.yonedaEquiv (lift (SSet.const (a, coneVertex L)) (𝟙 Δ[1]) ≫ G)
    let z : (NDelta.over.{u} I ⊗ cone L : SSet.{u}) _⦋0⦌ := (κ.app _ a, coneVertex L)
    have he₁ : C.δ 1 e = Φ.app _ z := (δ_one_component G _).trans
      (congrArg (fun φ => φ.app (op ⦋0⦌) (a, coneVertex L)) hG₀)
    have he₀ : C.δ 0 e = (P.app _ (a, coneVertex L)).1 := (δ_zero_component G _).trans
      (congrArg (fun φ => φ.app (op ⦋0⦌) (a, coneVertex L)) hG₁)
    obtain ⟨T, ⟨H, ⟨hHp, hH⟩, H₀, H₁⟩, hT⟩ := hv (κ.app _ a) (Edge.mk (p.app _ e)
      (by
        rw [← SSet.δ_naturality_apply, he₁]
        exact congrArg (fun φ => φ.app (op ⦋0⦌) z) hΦ)
      (by
        rw [← SSet.δ_naturality_apply, he₀]
        exact (vertex_mem_fibre_iff _ _ _).1 (P.app _ (a, coneVertex L)).2))
    have h₁ : IsUnderlyingPushforward p (lift (SSet.const a) (𝟙 (cone L)) ≫ κ ▷ cone L ≫ Φ)
        (overFamilyValue Φ hΦ (κ.app _ a) ≫ T) := by
      refine ⟨overFamilyValue Φ hΦ (κ.app _ a) ▷ Δ[1] ≫ H, fun l => ?_, ?_, ?_⟩
      · rw [lift_whiskerRight_assoc, SSet.const_comp]
        refine ⟨hH _, ?_⟩
        rw [← SSet.yonedaEquiv_comp, Category.assoc, hHp, lift_snd_assoc, Category.id_comp,
          Equiv.apply_symm_apply]
        exact (hG _).2
      · rw [ι₀_comp_assoc, H₀, Subcomplex.lift_ι, lift_whiskerRight_assoc, SSet.const_comp]
      · rw [ι₁_comp_assoc, H₁, Category.assoc]
    have h₂ := (IsUnderlyingPushforward.comp ⟨G, hG, hG₀, hG₁⟩
      (lift (SSet.const a) (𝟙 (cone L)))).areNaturallyEquivalent hc h₁
    refine FurtherNotions.GluedExcision.isColimitCocone_of_areNaturallyEquivalent hL ?_ hT
      (h₂.comp_left (pushout.inl _ _))
    rw [ι₁_inl_assoc, SSet.const_comp]
    exact congrArg SSet.const (congrArg (P.app _) (Prod.ext (SSet.const_app_vertex _ _) rfl))

/-- The value of a composite algebra at a place. -/
abbrev compositeValue (p : C ⟶ NDelta.{u} n) (I : Fin n → SimplexCategory)
    (b : (NDelta.over.{u} I) _⦋0⦌) :
    (HigherCat.Bridge.predAlg p (DeltaAlg.IsComposite p) I : SSet.{u}) ⟶
      (fibre p ((NDelta.overProj.{u} I).app _ b) : SSet.{u}) :=
  fullSectionsValue p (NDelta.overProj.{u} I) _ b

/-- **Colimits of composite algebras** exist, and they are computed place by place. -/
theorem exists_isColimitCocone_composites (hp : IsDeltaMonoidal n p)
    (hgood : ∀ (k : Fin n) (D : SSet.{u}) (r : D ⟶ NDelta.{u} 1),
      IsUnderlyingMonoidal p k r → HasGoodRelativeTensorProducts r)
    (hL : IsSifted L) (hcol : ∀ s, HasColimitsOfShape L (fibre p s : SSet.{u}))
    (hF : ∀ {s t : (NDelta.{u} n) _⦋0⦌} (f : Edge s t), ∃ F, IsAssociatedFunctor p f F ∧
      PreservesColimitsOfShape L F)
    (d : L ⟶ (HigherCat.Bridge.predAlg p (DeltaAlg.IsComposite p) I : SSet.{u})) :
    ∃ (h : L ⊗ Δ[1] ⟶ (HigherCat.Bridge.predAlg p (DeltaAlg.IsComposite p) I : SSet.{u}))
      (x : (HigherCat.Bridge.predAlg p (DeltaAlg.IsComposite p) I : SSet.{u}) _⦋0⦌),
      ι₀ ≫ h = d ∧ IsColimitCocone h x ∧ ∀ b,
        IsColimitCocone (h ≫ compositeValue p I b) ((compositeValue p I b).app _ x) := by
  have hc := hp.isCoCartesianFibration
  have := hc.1
  have : Quasicategory (NDelta.{u} n) := inferInstanceAs (Quasicategory (nerve _))
  let P₀ : Set (((ihom (NDelta.over.{u} I)).obj C) _⦋0⦌) :=
    {x | IsDeltaAlg (NDelta.overProj.{u} I) p ((homVertexEquiv _ C).symm x)}
  have hle : HigherCat.Bridge.predAlg p (DeltaAlg.IsComposite p) I ≤
      fullSections p (NDelta.overProj.{u} I) P₀ :=
    inf_le_inf_left _ fun _ _ hs v => (hs v).2.2.1
  obtain ⟨h, x, hd, hh, hk⟩ := exists_isColimitCocone_fullSections (u := NDelta.overProj.{u} I)
    (P := P₀) (E := {e | IsCoCartesianEdge (NDelta.overProj.{u} I) e ∧
      NDelta.IsInertEdge ((NDelta.overProj.{u} I).app _ e)}) hc
    (relativeCones.isColimitInFibre_of_isCoCartesianPath (L := L) hc hF)
    (relativeCones.exists_isColimitInFibre hcol)
    (fun v hv => ⟨fun h e he => h.2 e he.1 he.2, fun h =>
      ⟨(homVertexEquiv _ _).injective ((congrArg (((ihom _).map p).app _)
        ((homVertexEquiv _ C).apply_symm_apply v)).trans ((vertex_mem_fibre_iff _ _ _).1 hv)),
        fun e he he' => h e ⟨he, he'⟩⟩⟩) (d ≫ Subcomplex.homOfLE hle)
  have hx := hh.1
  let γ : cone L ⟶ ((ihom (NDelta.over.{u} I)).obj C) :=
    coneDesc h x hx ≫ (fullSections p (NDelta.overProj.{u} I) P₀).ι
  have hΦ : MonoidalClosed.uncurry γ ≫ p = fst _ _ ≫ NDelta.overProj.{u} I :=
    uncurry_sections_comp (coneDesc h x hx ≫ Subcomplex.homOfLE inf_le_left)
  have hγ (t : (cone L) _⦋0⦌) : lift (𝟙 _) (SSet.const t) ≫ MonoidalClosed.uncurry γ =
      (homVertexEquiv _ C).symm (γ.app _ t) :=
    (homVertexEquiv_symm_app_eq_lift_comp_uncurry γ t).symm
  have hγ₀ (l : L _⦋0⦌) : γ.app _ ((coneBase L).app _ l) = (d.app _ l).1 :=
    congrArg (fun φ : L ⟶ (fullSections p (NDelta.overProj.{u} I) P₀ : SSet.{u}) =>
      (φ.app (op ⦋0⦌) l).1) ((coneBase_coneDesc h x hx).trans hd)
  have hγ₁ : γ.app _ (coneVertex L) = x.1 := congrArg Subtype.val (coneDesc_coneVertex h x hx)
  have hxc : DeltaAlg.IsComposite p I ((homVertexEquiv _ C).symm x.1) := by
    rw [← hγ₁, ← hγ]
    refine isComposite_of_family hp hgood
      (FoundationalLemmas.isColimitCocone_const_of_isSifted hL) hΦ (fun b f => ?_) (fun l => ?_) ?_
    · obtain ⟨T, hT, hT'⟩ := hF f
      have e : overFamilyValue (MonoidalClosed.uncurry γ) hΦ b =
          coneDesc h x hx ≫ fullSectionsValue p (NDelta.overProj.{u} I) P₀ b := by
        rw [← cancel_mono (fibre p _).ι, Subcomplex.lift_ι, Category.assoc, Category.assoc,
          sectionValue, Subcomplex.lift_ι]
        exact NatTrans.ext (funext fun m => ConcreteCategory.hom_ext _ _ fun t => rfl)
      refine ⟨T, hT, ?_⟩
      rw [e, Category.assoc, inl_coneDesc_assoc]
      have := hT' _ _ (hk b)
      rw [Category.assoc] at this
      refine (congrArg (IsColimitCocone _) ?_).mp this
      exact congrArg (fun t => (fullSectionsValue p (NDelta.overProj.{u} I) P₀ b ≫ T).app _ t)
        (coneDesc_coneVertex h x hx).symm
    · rw [hγ, hγ₀]
      exact (vertex_mem_fullSubcomplex_iff _).1 (d.app _ l).2.2
    · rw [hγ, hγ₁]
      exact (vertex_mem_fullSubcomplex_iff _).1 x.2.2
  have hv : ∀ y, (h ≫ (fullSections p (NDelta.overProj.{u} I) P₀).ι).app _ y ∈
      {x | DeltaAlg.IsComposite p I ((homVertexEquiv _ C).symm x)} := by
    rintro ⟨l, t⟩
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
    fin_cases i
    · refine (congrArg (fun φ : L ⟶ (fullSections p (NDelta.overProj.{u} I) P₀ : SSet.{u}) =>
        DeltaAlg.IsComposite p I ((homVertexEquiv _ C).symm (φ.app (op ⦋0⦌) l).1)) hd).mpr ?_
      exact (vertex_mem_fullSubcomplex_iff _).1 (d.app _ l).2.2
    · refine (congrArg (fun φ : L ⟶ (fullSections p (NDelta.overProj.{u} I) P₀ : SSet.{u}) =>
        DeltaAlg.IsComposite p I ((homVertexEquiv _ C).symm (φ.app (op ⦋0⦌) l).1)) hx).mpr ?_
      rwa [SSet.const_app_vertex]
  let h' : L ⊗ Δ[1] ⟶ (HigherCat.Bridge.predAlg p (DeltaAlg.IsComposite p) I : SSet.{u}) :=
    Subcomplex.lift (h ≫ (fullSections p (NDelta.overProj.{u} I) P₀).ι) (le_inf (by
      rintro m _ ⟨y, rfl⟩
      exact (h.app _ y).2.1) (range_le_fullSubcomplex _ hv))
  let x' : (HigherCat.Bridge.predAlg p (DeltaAlg.IsComposite p) I : SSet.{u}) _⦋0⦌ :=
    ⟨x.1, x.2.1, (vertex_mem_fullSubcomplex_iff _).2 hxc⟩
  have hh' : h' ≫ Subcomplex.homOfLE hle = h := (cancel_mono (Subcomplex.ι _)).1 rfl
  have hx' : ι₁ ≫ h' = SSet.const x' := by
    rw [← cancel_mono (Subcomplex.homOfLE hle), Category.assoc, hh', hx, const_comp]
    rfl
  refine ⟨h', x', ?_, isColimitCocone_fullSections hc hF hx' hk, hk⟩
  rw [← cancel_mono (Subcomplex.homOfLE hle), Category.assoc, hh', hd]

/-- Cocones in a fibre are colimit cocones if they are in an equal fibre. -/
theorem isColimitCocone_of_comp_fibre_ι_eq {X S : SSet.{u}} {q : X ⟶ S} {s s' : S _⦋0⦌}
    (hs : s = s') {c : L ⊗ Δ[1] ⟶ (fibre q s : SSet.{u})} {x : (fibre q s : SSet.{u}) _⦋0⦌}
    {c' : L ⊗ Δ[1] ⟶ (fibre q s' : SSet.{u})} {x' : (fibre q s' : SSet.{u}) _⦋0⦌}
    (hc : c ≫ (fibre q s).ι = c' ≫ (fibre q s').ι) (hx : x.1 = x'.1) (h : IsColimitCocone c x) :
    IsColimitCocone c' x' := by
  subst hs
  obtain rfl := (cancel_mono (fibre q s).ι).1 hc
  obtain rfl := Subtype.ext hx
  exact h

/-- **Restriction of composite algebras preserves colimits.** -/
theorem preservesColimitsOfShape_restrAlg (hp : IsDeltaMonoidal n p)
    (hgood : ∀ (k : Fin n) (D : SSet.{u}) (r : D ⟶ NDelta.{u} 1),
      IsUnderlyingMonoidal p k r → HasGoodRelativeTensorProducts r)
    (hL : IsSifted L) (hcol : ∀ s, HasColimitsOfShape L (fibre p s : SSet.{u}))
    (hF : ∀ {s t : (NDelta.{u} n) _⦋0⦌} (f : Edge s t), ∃ F, IsAssociatedFunctor p f F ∧
      PreservesColimitsOfShape L F)
    (hP : HigherCat.Bridge.PredStable p (DeltaAlg.IsComposite p)) {J : Fin n → SimplexCategory}
    (f : I ⟶ J) : PreservesColimitsOfShape L (HigherCat.Bridge.restrAlg hP f) := by
  have hc := hp.isCoCartesianFibration
  have := hc.1
  have : Quasicategory (NDelta.{u} n) := inferInstanceAs (Quasicategory (nerve _))
  have : Quasicategory (HigherCat.Bridge.predAlg p (DeltaAlg.IsComposite p) I : SSet.{u}) :=
    quasicategory_inf_fullSubcomplex _ _
  refine preservesColimitsOfShape_of_exists _ fun d => ?_
  obtain ⟨h, x, hd, hh, hk⟩ := exists_isColimitCocone_composites hp hgood hL hcol hF d
  refine ⟨h, x, hd, hh, isColimitCocone_fullSections hc hF ?_ fun b => ?_⟩
  · exact ι₁_comp_comp_eq_const _ hh.1
  · refine isColimitCocone_of_comp_fibre_ι_eq ?_ ?_ ?_
      (hk (((NDelta.overFunctor.{u} n).map f).app _ b))
    · exact congrArg (fun φ : NDelta.over.{u} I ⟶ NDelta.{u} n => φ.app _ b)
        (HigherCat.Bridge.overFunctor_map_overProj f)
    · exact NatTrans.ext (funext fun m => ConcreteCategory.hom_ext _ _ fun t => rfl)
    · rfl

end InfinityCat

end
