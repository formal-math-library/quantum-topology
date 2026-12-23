import Canon.Bridge.Proofs.InfinityCat.NerveCone.CofinalChange
import Canon.Lemmas.InfinityCat.CommutativeModules.SegalPartition
import Canon.Lemmas.InfinityCat.Proofs.ModuleColimits.WedgeCofinal

/-!
# Colimit cones of modules on the bar construction

Let `q` be a symmetric monoidal infinity-category compatible with colimits of simplicial objects.
A cone of modules over a commutative algebra on the two-sided bar construction, with one object at
its apex, is a colimit cone over pointed finite sets as soon as the cone of the underlying objects
is one over `q`.  For the values at the other semi-inert maps arise from these by products with
constant cones (compare Lurie, *Higher algebra*, Proposition 3.4.4.6).

## Main results

* `InfinityCat.commutativeModulesOver.isColimitOver_of_forget`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

noncomputable section

namespace InfinityCat

namespace commutativeModulesOver

open SemiInertAlong KanExtension NerveCone FinPtd

variable {C : SSet.{u}} {q : C ⟶ NFin.{u}} {A : (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}) _⦋0⦌}
  {J : Type u} [Category.{0} J] {γ : J ⥤ FinPtd.{u}}
  (c : nerve J ⟶ (commutativeModulesOver q A : SSet.{u})) (hc : c ≫ proj q A = chain γ)

/-- The values at the identities are the underlying objects. -/
theorem units_values : nerveMap (units γ) ≫ values c hc =
    c ≫ (commutativeModulesOver q A).ι ≫ commutativeModules.forget q := by
  refine SSet.hom_ext fun d ↦ ConcreteCategory.hom_ext _ _ fun z ↦ ?_
  refine congrArg ((CommutativeModuleSimplex.map (c.app d z).1).app d)
    (Subtype.ext (Prod.ext rfl ?_))
  exact congrArg (semiInertArrows.diagonal.app d)
    (ConcreteCategory.congr_hom (NatTrans.congr_app hc d) z).symm

/-- The values at null maps are those of the algebra. -/
theorem nulls_values (r : FinPtd.{u}) : nerveMap (nulls γ r) ≫ values c hc =
    SSet.const ((algebraSection q A).app _ (NFin.pt r.card)) := by
  have h : nerveMap (nulls γ r) ≫ ends γ = (SSet.const (NFin.pt r.card) : nerve J ⟶ NFin.{u}) :=
    SSet.hom_ext fun d ↦ ConcreteCategory.hom_ext _ _ fun z ↦
      CategoryTheory.Functor.hext (fun _ ↦ rfl) fun _ _ _ ↦ HEq.rfl
  rw [← SSet.const_comp, ← h]
  refine SSet.hom_ext fun d ↦ ConcreteCategory.hom_ext _ _ fun z ↦ ?_
  refine (commutativeModules.value_of_mem_null (c.app d z).1 _ (fun _ _ ↦ rfl) _).trans ?_
  rw [toAlgebras_app]
  rfl

/-- The values at arrows that stay at an object and are inert are coCartesian. -/
theorem isCoCartesianEdge_values {a b : SemiInertAlong γ} (g : a ⟶ b) (t : (nerve J) _⦋0⦌)
    (ht : (nerve.edgeMk g.hom.left).edge = (nerve J).σ 0 t)
    (hi : FinPtd.IsInert g.hom.right) :
    IsCoCartesianEdge q ((values c hc).app _ (nerve.edgeMk g).edge) := by
  have h : (nerveMap (base γ)).app _ (nerve.edgeMk g).edge = (nerve J).σ 0 t := by
    refine Eq.trans ?_ ht
    exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
  have hft : (c.app _ ((nerveMap (base γ)).app _ (nerve.edgeMk g).edge)).1 =
      (commutativeModules q).σ 0 (c.app _ t).1 :=
    (congrArg (fun y ↦ (c.app (op ⦋1⦌) y).1) h).trans
      (congrArg Subtype.val (NatTrans.naturality_apply c (SimplexCategory.σ 0).op t))
  exact (congrArg (IsCoCartesianEdge q) (commutativeModules.value_congr hft rfl _)).mpr
    (commutativeModules.isCoCartesianEdge_value (c.app _ t).1
      ((nerveMap (toArrows γ)).app _ (nerve.edgeMk g).edge) hi _)

/-- An identity is a degenerate edge. -/
theorem exists_edgeMk_eq_σ {x : J} {g : x ⟶ x} (h : g = 𝟙 x) :
    ∃ t, (nerve.edgeMk g).edge = (nerve J).σ 0 t :=
  ⟨nerveEquiv.symm x, by rw [h, nerve.σ_zero_nerveEquiv_symm]; rfl⟩

section Partition

variable [IsSymmetricMonoidal q]
  (hq : IsCompatibleWithColimitsOfShape (NDelta.{u} 1) (𝟙 NFin.{u}) q)
  {ω : Join (DeltaN.{u} 1)ᵒᵖ (Fin 1) ⥤ FinPtd.{u}}
  (m : nerve (Join (DeltaN.{u} 1)ᵒᵖ (Fin 1)) ⟶ (commutativeModulesOver q A : SSet.{u}))
  (hm : m ≫ proj q A = chain ω)

include hq

/-- The values of a cone of modules along a cone of semi-inert maps form a colimit cone if those
along inert maps to other cones do, and these maps forget no point of the apex together. -/
theorem isColimitOver_values_of_partition
    {Φ : Join (DeltaN.{u} 1)ᵒᵖ (Fin 1) ⥤ SemiInertAlong ω} {I : Type}
    (Φ' : I → Join (DeltaN.{u} 1)ᵒᵖ (Fin 1) ⥤ SemiInertAlong ω) (τ : ∀ i, Φ ⟶ Φ' i)
    (hl : ∀ i x, ∃ t, (nerve.edgeMk ((τ i).app x).hom.left).edge = (nerve _).σ 0 t)
    (hi : ∀ i x, FinPtd.IsInert ((τ i).app x).hom.right)
    (hz : ∀ z, ∃ i, ((τ i).app (.right 0)).hom.right z ≠ none)
    (hend : ∀ i, IsColimitOver q (nerveMap (Φ' i) ≫ values m hm)) :
    IsColimitOver q (nerveMap Φ ≫ values m hm) := by
  refine isColimitOver_nerveMap_comp_of_partition.{u, 0, u} (q := q) (Ψ := target ω)
    (commutativeModules.valueMap_comp _ _ _) Φ' τ (fun i x ↦ ?_) hend (fun z ↦ ?_) fun F₁ h ↦ ?_
  · obtain ⟨t, ht⟩ := hl i x
    exact isCoCartesianEdge_values m hm _ t ht (hi i x)
  · obtain ⟨i, h⟩ := hz z
    obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.1 h
    exact ⟨i, j, IsInert.comp_rho (α := fun _ : Unit ↦ ((τ i).app (.right 0)).hom.right)
      (c := ()) (hi i _) hj⟩
  · exact isColimitOver_of_isColimitOver_fibre_of_isCompatible (q := q)
      (φ := nerveMap (𝟭 (DeltaN.{u} 1)ᵒᵖ))
      (isCofinal_nerveMap_of_adjunction Adjunction.id) hq h

variable {T : FinPtd.{u}} {s : ω.obj (.right 0) ⟶ T} {hs : FinPtd.IsSemiInert s}

/-- Over a null map out of the apex the values form a colimit cone. -/
theorem isColimitOver_cone_of_isNull (hn : FinPtd.IsNull s) :
    IsColimitOver q (nerveMap (KanExtension.cone isBaseMap (ComposableArrows.mk₀
      (⟨{ left := .right 0, right := T, hom := s }, hs⟩ : SemiInertAlong ω))) ≫ values m hm) := by
  obtain rfl : s = fun _ ↦ none := funext hn
  let e : (nulls ω T).obj (.right 0) ≅ ⟨{ left := .right 0, right := T, hom := _ }, hs⟩ :=
    Iso.refl _
  refine (isColimitOver_restrictIndex_iff (p := q) (isCofinal_toBelow_nulls e)
    IsSymmetricMonoidal.isCoCartesianFibration _).1
      ((congrArg (IsColimitOver q) (Category.assoc _ _ (values m hm))).mp ?_)
  refine isColimitOver_values_of_partition hq m hm (Φ := Join.mapPair _ _ ⋙ KanExtension.cone _ _)
    (I := Unit) (fun _ ↦ nulls ω T) (fun _ ↦ toBelowCone (nulls ω T) _ e) (fun _ x ↦ ?_)
    (fun _ x ↦ ?_) (fun z ↦ ⟨(), ?_⟩) fun _ ↦ ?_
  · rcases x with x | j
    · exact exists_edgeMk_eq_σ rfl
    · obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
      exact exists_edgeMk_eq_σ rfl
  · rcases x with x | j
    · exact FinPtd.IsInert.id _
    · obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
      exact FinPtd.IsInert.id _
  · exact Option.some_ne_none z
  · rw [nulls_values]
    exact isColimitOver_const_of_isCompatible hq _

/-- Over a semi-inert map out of the apex that is not null the values form a colimit cone if the
underlying objects do. -/
theorem isColimitOver_cone_of_forall_ne_none
    (num : ∀ X : (DeltaN.{u} 1)ᵒᵖ, Fin ((X.unop.shape 0).len + 2) ≃ Fin (ω.obj (.left X)).card)
    (hnum : ∀ {X Y : (DeltaN.{u} 1)ᵒᵖ} (f : X ⟶ Y) i, ω.map ((Join.inclLeft _ _).map f) (num X i) =
      some (num Y (SimplexCategory.II.map' (f.unop 0).toOrderHom i)))
    (hedge : ∀ X i, ω.map (Join.edge X 0) i ≠ none)
    (hpt : Subsingleton (Fin (ω.obj (.right 0)).card)) (hn : ∀ i, s i ≠ none)
    (h : IsColimitOver q (m ≫ (commutativeModulesOver q A).ι ≫ commutativeModules.forget q)) :
    IsColimitOver q (nerveMap (KanExtension.cone isBaseMap (ComposableArrows.mk₀
      (⟨{ left := .right 0, right := T, hom := s }, hs⟩ : SemiInertAlong ω))) ≫ values m hm) := by
  obtain ⟨r, e₀, he₀⟩ := exists_iso_wedge hs hn
  let e : (wedges ω r).obj (.right 0) ≅ ⟨{ left := .right 0, right := T, hom := s }, hs⟩ :=
    { hom := ObjectProperty.homMk
        { left := 𝟙 _
          right := e₀.hom
          w := ((congrArg (· ≫ s) (ω.map_id _)).trans (Category.id_comp s)).trans he₀.symm }
      inv := ObjectProperty.homMk
        { left := 𝟙 _
          right := e₀.inv
          w := ((congrArg (· ≫ inl _ r) (ω.map_id _)).trans (Category.id_comp _)).trans
            ((Iso.eq_comp_inv e₀).2 he₀) }
      hom_inv_id := ObjectProperty.hom_ext _
        (CommaMorphism.ext (Category.id_comp (𝟙 _)) e₀.hom_inv_id)
      inv_hom_id := ObjectProperty.hom_ext _
        (CommaMorphism.ext (Category.id_comp (𝟙 _)) e₀.inv_hom_id) }
  refine (isColimitOver_restrictIndex_iff (p := q)
    (isCofinal_toBelow_wedges num hnum hedge hpt e)
    IsSymmetricMonoidal.isCoCartesianFibration _).1
      ((congrArg (IsColimitOver q) (Category.assoc _ _ (values m hm))).mp ?_)
  refine isColimitOver_values_of_partition hq m hm (Φ := Join.mapPair _ _ ⋙ KanExtension.cone _ _)
    (I := Bool) (Bool.rec (nulls ω r) (units ω)) (Bool.rec
      (toBelowCone (wedges ω r) _ e ≫ wedgesToNulls ω r)
      (toBelowCone (wedges ω r) _ e ≫ wedgesToUnits ω r)) (fun i x ↦ ?_) (fun i x ↦ ?_) (fun z ↦ ?_)
    fun i ↦ ?_
  · rcases x with x | j
    · cases i <;> exact exists_edgeMk_eq_σ (Category.id_comp (𝟙 (Join.left x)))
    · obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
      cases i <;> exact exists_edgeMk_eq_σ (Category.id_comp (𝟙 (Join.right 0)))
  · rcases x with x | j
    · cases i
      · exact (FinPtd.IsInert.id _).comp (isInert_toSnd _ _)
      · exact (FinPtd.IsInert.id _).comp (isInert_toFst _ _)
    · obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
      cases i
      · exact (isInert_iso_inv e₀).comp (isInert_toSnd _ _)
      · exact (isInert_iso_inv e₀).comp (isInert_toFst _ _)
  · obtain ⟨w, hw, -⟩ := exists_iso_inv_eq e₀ z
    rcases toFst_ne_none_or w with h | h
    · exact ⟨true, ne_of_eq_of_ne (congrArg (Option.bind · (toFst _ r)) hw) h⟩
    · exact ⟨false, ne_of_eq_of_ne (congrArg (Option.bind · (toSnd _ r)) hw) h⟩
  · cases i
    · exact (nulls_values m hm r).symm ▸ isColimitOver_const_of_isCompatible hq _
    · exact (units_values m hm).symm ▸ h

include hm in
/-- **Colimit cones of modules on the bar construction.**  A cone of modules over a commutative
algebra on the bar construction, with one object at its apex, is a colimit cone if the cone of the
underlying objects is one. -/
theorem isColimitOver_of_forget
    (num : ∀ X : (DeltaN.{u} 1)ᵒᵖ, Fin ((X.unop.shape 0).len + 2) ≃ Fin (ω.obj (.left X)).card)
    (hnum : ∀ {X Y : (DeltaN.{u} 1)ᵒᵖ} (f : X ⟶ Y) i, ω.map ((Join.inclLeft _ _).map f) (num X i) =
      some (num Y (SimplexCategory.II.map' (f.unop 0).toOrderHom i)))
    (hedge : ∀ X i, ω.map (Join.edge X 0) i ≠ none)
    (hpt : Subsingleton (Fin (ω.obj (.right 0)).card))
    (h : IsColimitOver q (m ≫ (commutativeModulesOver q A).ι ≫ commutativeModules.forget q)) :
    IsColimitOver (proj q A) m := by
  have : InnerFibration q := IsSymmetricMonoidal.isCoCartesianFibration.1
  refine isColimitOver_of_values m hm fun b hb ↦ ?_
  obtain ⟨⟨l, T, s⟩, hs⟩ := b
  rcases l with x | j
  · exact absurd ⟨x, rfl⟩ hb
  · obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
    by_cases hn : FinPtd.IsNull s
    · exact isColimitOver_cone_of_isNull hq m hm hn
    · obtain ⟨i, hi⟩ := not_forall.1 hn
      exact isColimitOver_cone_of_forall_ne_none hq m hm num hnum hedge hpt
        (fun i' ↦ Subsingleton.elim i i' ▸ hi) h

end Partition

end commutativeModulesOver

end InfinityCat
