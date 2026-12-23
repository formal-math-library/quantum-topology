import Canon.Lemmas.InfinityCat.BaseChange
import Canon.Lemmas.InfinityCat.EquivalentOver
import Canon.Lemmas.InfinityCat.FamilyTransport
import Canon.Lemmas.InfinityCat.NerveEdges
import Canon.Lemmas.InfinityCat.TransportCalculus

/-!
# Transport in a family at one member

For a coCartesian fibration `(q₁, q₂) : X ⟶ S × N(Fin_*)` the restriction of `q₁` to the
members over the pointed set with one point is a coCartesian fibration, and a functor associated
to an edge for `q₁` that keeps these members is naturally equivalent on them to one associated
for the restriction.

## Main results

* `InfinityCat.isPullback_fibre_snd`: the restriction as a base change.
* `InfinityCat.fibreFibreIso`: fibres of the restriction.
* `InfinityCat.exists_isAssociatedFunctor_fibre_one`: comparison of transports.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {X S T : SSet.{u}}

/-- The fibre of the second component over a vertex is the base change along the slice at it. -/
theorem isPullback_fibre_snd (q₁ : X ⟶ S) (q₂ : X ⟶ T) (t : T _⦋0⦌) :
    IsPullback (fibre q₂ t).ι ((fibre q₂ t).ι ≫ q₁) (lift q₁ q₂)
      (lift (𝟙 S) (SSet.const t)) := by
  refine IsPullback.mk' ?_ (fun C a b h _ => (cancel_mono (fibre q₂ t).ι).1 h) fun C a b w => ?_
  · rw [comp_lift, comp_lift, Category.comp_id, comp_const, fibre_ι_comp]
  · have w₁ := w =≫ fst _ _
    have w₂ := w =≫ snd _ _
    simp only [Category.assoc, lift_fst, lift_snd, Category.comp_id, comp_const] at w₁ w₂
    exact ⟨Subcomplex.lift a (range_le_fibre _ _ _ w₂), Subcomplex.lift_ι _ _,
      (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ q₁) (Subcomplex.lift_ι _ _)).trans w₁)⟩

/-- A fibre of a fibre, with the two maps in either order. -/
noncomputable def fibreFibreIso (q₁ : X ⟶ S) (q₂ : X ⟶ T) (s : S _⦋0⦌) (t : T _⦋0⦌) :
    (fibre ((fibre q₂ t).ι ≫ q₁) s : SSet.{u}) ≅ (fibre ((fibre q₁ s).ι ≫ q₂) t : SSet.{u}) where
  hom := Subcomplex.lift (Subcomplex.lift ((fibre _ s).ι ≫ (fibre q₂ t).ι)
      (range_le_fibre q₁ s _ (by rw [Category.assoc, fibre_ι_comp])))
    (range_le_fibre _ t _ (by
      rw [Subcomplex.lift_ι_assoc, Category.assoc, fibre_ι_comp, comp_const]))
  inv := Subcomplex.lift (Subcomplex.lift ((fibre _ t).ι ≫ (fibre q₁ s).ι)
      (range_le_fibre q₂ t _ (by rw [Category.assoc, fibre_ι_comp])))
    (range_le_fibre _ s _ (by
      rw [Subcomplex.lift_ι_assoc, Category.assoc, fibre_ι_comp, comp_const]))
  hom_inv_id := by
    rw [← cancel_mono (fibre _ s).ι, ← cancel_mono (fibre q₂ t).ι]
    simp [Subcomplex.lift_ι, Subcomplex.lift_ι_assoc]
  inv_hom_id := by
    rw [← cancel_mono (fibre _ t).ι, ← cancel_mono (fibre q₁ s).ι]
    simp [Subcomplex.lift_ι, Subcomplex.lift_ι_assoc]

/-- The inclusions of the two fibres of fibres agree. -/
theorem fibreFibreIso_hom_ι (q₁ : X ⟶ S) (q₂ : X ⟶ T) (s : S _⦋0⦌) (t : T _⦋0⦌) :
    (fibreFibreIso q₁ q₂ s t).hom ≫ (fibre ((fibre q₁ s).ι ≫ q₂) t).ι ≫ (fibre q₁ s).ι =
      (fibre ((fibre q₂ t).ι ≫ q₁) s).ι ≫ (fibre q₂ t).ι := by
  rw [fibreFibreIso, Subcomplex.lift_ι_assoc, Subcomplex.lift_ι]

/-- An invertible endomorphism of `{*, 1}` is the identity. -/
theorem NFin.eq_σ_pt_one_of_invertible {a b : NFin.{u} _⦋0⦌} (e : Edge a b)
    (ha : a = NFin.pt.{u} 1) (hb : b = NFin.pt.{u} 1) (he : IsInvertibleEdge e) :
    e.edge = NFin.{u}.σ 0 (NFin.pt.{u} 1) := by
  subst ha hb
  obtain ⟨f, rfl⟩ := nerve.edgeMk_surjective (C := FinPtd.{u})
    (x := FinPtd.of.{u} 1) (y := FinPtd.of.{u} 1) e
  have h := (isInvertibleEdge_iff_isIso_homEquiv (B := FinPtd.{u}) (nerve.edgeMk f)).1 he
  rw [nerve.homEquiv_edgeMk] at h
  have hiso : IsIso f := h
  have : f = 𝟙 _ := by
    funext j
    obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    cases hf : f (0 : Fin 1) with
    | none =>
      have hi := congrFun (IsIso.hom_inv_id f) (0 : Fin 1)
      change (f (0 : Fin 1)).bind (inv f) = some (0 : Fin 1) at hi
      simp [hf] at hi
    | some l => exact congrArg some (Subsingleton.elim (α := Fin 1) _ _)
  subst this
  exact ComposableArrows.ext₁ rfl rfl rfl

/-- A transformation to `N(Fin_*)` from the constant map at `{*, 1}` with invertible components
and the same end is constant. -/
theorem NFin.eq_const_of_invertible {Z : SSet.{u}} (w : Z ⊗ Δ[1] ⟶ NFin.{u})
    (h₀ : ι₀ ≫ w = SSet.const (NFin.pt.{u} 1)) (h₁ : ι₁ ≫ w = SSet.const (NFin.pt.{u} 1))
    (hw : IsInvertibleTransformation w) : w = SSet.const (NFin.pt.{u} 1) := by
  have : NFin.{u}.IsStrictSegal := inferInstanceAs ((nerve FinPtd.{u}).IsStrictSegal)
  refine hom_ext_of_app_one fun e => ?_
  rw [const_app_one]
  rcases cylinder_edge_cases e with h | h | h <;> rw [h]
  · exact (ConcreteCategory.congr_hom (NatTrans.congr_app h₀ _) e.1).trans
      (const_app_one _ _)
  · exact (ConcreteCategory.congr_hom (NatTrans.congr_app h₁ _) e.1).trans
      (const_app_one _ _)
  · have hvert : ∀ z : Z _⦋0⦌, w.app _ (Z.σ 0 z, SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u}))) =
        NFin.{u}.σ 0 (NFin.pt.{u} 1) := fun z => by
      have he : SSet.yonedaEquiv (lift (SSet.const z) (𝟙 (Δ[1] : SSet.{u})) ≫ w) =
          w.app _ (Z.σ 0 z, SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u}))) := by
        rw [SSet.yonedaEquiv_comp]
        exact congrArg (w.app _) (Prod.ext (yonedaEquiv_const_one z) rfl)
      refine he.symm.trans ((congrArg id ?_).trans rfl)
      refine NFin.eq_σ_pt_one_of_invertible (Edge.mk' _) ?_ ?_ (hw z)
      · exact (δ_one_component _ _).trans
          ((ConcreteCategory.congr_hom (NatTrans.congr_app h₀ _) z).trans (const_app_vertex _ _))
      · exact (δ_zero_component _ _).trans
          ((ConcreteCategory.congr_hom (NatTrans.congr_app h₁ _) z).trans (const_app_vertex _ _))
    have hθ : w.app _ (cylinderUpper e.1) =
        NFin.{u}.σ 0 (NFin.{u}.σ 0 (NFin.pt.{u} 1)) := by
      refine eq_of_δ_two_of_δ_zero ?_ ?_
      · rw [← δ_naturality_apply, δ_two_cylinderUpper]
        refine ((ConcreteCategory.congr_hom (NatTrans.congr_app h₀ _) e.1).trans
          (const_app_one _ _)).trans ?_
        exact ((δ_comp_σ_of_gt_apply (S := NFin.{u}) (i := (1 : Fin 2)) (j := (0 : Fin 1))
          (by decide) _).trans
            (congrArg _ (δ_comp_σ_succ_apply (S := NFin.{u}) (0 : Fin 1) _))).symm
      · rw [← δ_naturality_apply, δ_zero_cylinderUpper, hvert]
        exact (δ_comp_σ_self_apply (S := NFin.{u}) (0 : Fin 2) _).symm
    rw [← δ_one_cylinderUpper, δ_naturality_apply, hθ]
    exact δ_comp_σ_succ_apply (S := NFin.{u}) (0 : Fin 2) _

variable {q₁ : X ⟶ S} {q₂ : X ⟶ NFin.{u}}

/-- The first component of a coCartesian fibration over `S × N(Fin_*)` is one. -/
theorem IsCoCartesianFibration.of_lift_fst (hq : IsCoCartesianFibration (lift q₁ q₂)) :
    IsCoCartesianFibration q₁ := by
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  have hfst := innerFibration_fst (S := S) (K := NFin.{u})
  rw [← lift_fst q₁ q₂]
  refine ⟨⟨innerFibrations.comp_mem _ _ hq.1.mem hfst.mem⟩, fun x f hf => ?_⟩
  obtain ⟨e, he, hpe, hco⟩ := hq.2 x (f, NFin.{u}.σ 0 (q₂.app _ x))
    (Prod.ext (hf.trans (congrArg (fun φ => φ.app _ x) (lift_fst q₁ q₂)))
      (δ_comp_σ_succ_apply (S := NFin.{u}) (0 : Fin 1) _))
  refine ⟨e, he, congrArg Prod.fst hpe, hco.comp_of_app ?_⟩
  rw [hpe]
  exact isCoCartesianEdge_fst_of_invertible ⟨(SSet.Edge.InvStruct.invStructId _).ofEq rfl⟩

/-- A functor associated to an edge that keeps the members over `{*, 1}` is naturally
equivalent on them to one associated to it for their family. -/
theorem exists_isAssociatedFunctor_fibre_one [Quasicategory S]
    (hq : IsCoCartesianFibration (lift q₁ q₂)) {s t : S _⦋0⦌} (f : Edge s t)
    {F : (fibre q₁ s : SSet.{u}) ⟶ fibre q₁ t} (hF : IsAssociatedFunctor q₁ f F)
    {F₁ : (fibre ((fibre q₁ s).ι ≫ q₂) (NFin.pt.{u} 1) : SSet.{u}) ⟶
      fibre ((fibre q₁ t).ι ≫ q₂) (NFin.pt.{u} 1)}
    (h₁ : F₁ ≫ (fibre _ _).ι = (fibre _ _).ι ≫ F) :
    ∃ F₂ : (fibre ((fibre q₂ (NFin.pt.{u} 1)).ι ≫ q₁) s : SSet.{u}) ⟶
        fibre ((fibre q₂ (NFin.pt.{u} 1)).ι ≫ q₁) t,
      IsAssociatedFunctor ((fibre q₂ (NFin.pt.{u} 1)).ι ≫ q₁) f F₂ ∧
        AreNaturallyEquivalent ((fibreFibreIso q₁ q₂ s _).hom ≫ F₁ ≫
          (fibreFibreIso q₁ q₂ t _).inv) F₂ := by
  let pt : NFin.{u} _⦋0⦌ := NFin.pt.{u} 1
  let q' := (fibre q₂ pt).ι ≫ q₁
  have sq := isPullback_fibre_snd q₁ q₂ pt
  have hq' : IsCoCartesianFibration q' := hq.of_isPullback sq
  have hq₁ := hq.of_lift_fst
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  obtain ⟨F₂, hF₂⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hq' f
  refine ⟨F₂, hF₂, ?_⟩
  obtain ⟨h', ⟨h'p, h'c⟩, h'₀, h'₁⟩ := hF₂
  obtain ⟨h, ⟨hp, hc⟩, h₀, h₁'⟩ := hF
  let i : (fibre q' s : SSet.{u}) ⟶ (fibre q₁ s : SSet.{u}) :=
    (fibreFibreIso q₁ q₂ s pt).hom ≫ (fibre ((fibre q₁ s).ι ≫ q₂) pt).ι
  let j : (fibre q' t : SSet.{u}) ⟶ (fibre q₁ t : SSet.{u}) :=
    (fibreFibreIso q₁ q₂ t pt).hom ≫ (fibre ((fibre q₁ t).ι ≫ q₂) pt).ι
  have hi : i ≫ (fibre q₁ s).ι = (fibre q' s).ι ≫ (fibre q₂ pt).ι := by
    rw [Category.assoc]; exact fibreFibreIso_hom_ι q₁ q₂ s pt
  have hj : j ≫ (fibre q₁ t).ι = (fibre q' t).ι ≫ (fibre q₂ pt).ι := by
    rw [Category.assoc]; exact fibreFibreIso_hom_ι q₁ q₂ t pt
  have hG : IsCoCartesianTransformation q₁ f.edge (i ▷ Δ[1] ≫ h) :=
    ⟨by rw [Category.assoc, hp, whiskerRight_snd_assoc], fun k => by
      rw [lift_whiskerRight_assoc, const_comp]; exact hc _⟩
  have hG' : IsCoCartesianTransformation q₁ f.edge (h' ≫ (fibre q₂ pt).ι) := by
    refine ⟨(Category.assoc _ _ _).trans h'p, fun k => ?_⟩
    rw [← Category.assoc, SSet.yonedaEquiv_comp, ← lift_fst q₁ q₂]
    refine ((Straightening.isCoCartesianEdge_app_iff_of_isPullback hq sq _).2
      (h'c k)).comp_of_app (isCoCartesianEdge_fst_of_invertible ?_)
    have : ((lift q₁ q₂).app _ ((fibre q₂ pt).ι.app _
        (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 (Δ[1] : SSet.{u})) ≫ h')))).2 =
          NFin.{u}.σ 0 pt := by
      refine Eq.trans (congrArg (fun φ : (fibre q₂ pt : SSet.{u}) ⟶ NFin.{u} => φ.app _
        (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 (Δ[1] : SSet.{u})) ≫ h')))
          (fibre_ι_comp q₂ pt)) ?_
      exact const_app_one _ _
    rw [this]
    exact ⟨(SSet.Edge.InvStruct.invStructId _).ofEq rfl⟩
  have e₀ : ι₀ ≫ i ▷ Δ[1] ≫ h = ι₀ ≫ h' ≫ (fibre q₂ pt).ι := by
    rw [ι₀_comp_assoc, h₀, hi, ← Category.assoc ι₀, h'₀]
  let g : (fibre q' s : SSet.{u}) ⟶ (fibre q₁ t : SSet.{u}) := i ≫ F
  have e₁ : ι₁ ≫ i ▷ Δ[1] ≫ h = g ≫ (fibre q₁ t).ι := by
    simp only [g, ι₁_comp_assoc, h₁', Category.assoc]
  have e₂ : ι₁ ≫ h' ≫ (fibre q₂ pt).ι = (F₂ ≫ j) ≫ (fibre q₁ t).ι := by
    rw [Category.assoc, hj, ← Category.assoc ι₁, h'₁, Category.assoc]
  obtain ⟨m, m₀, m₁, hm⟩ := Straightening.areNaturallyEquivalent_of_transformations hq₁
    f.tgt_eq hG hG' e₀ e₁ e₂
  let v := (fibre q₁ t).ι ≫ q₂
  have hv : ∀ {Z : SSet.{u}} (φ : Z ⟶ (fibre v pt : SSet.{u})),
      (φ ≫ (fibre v pt).ι) ≫ v = SSet.const pt := fun φ => by
    rw [Category.assoc, fibre_ι_comp, comp_const]
  have hgF : g = ((fibreFibreIso q₁ q₂ s pt).hom ≫ F₁) ≫ (fibre v pt).ι := by
    simp only [g, i, Category.assoc]
    rw [h₁]
  have hmc : m ≫ v = SSet.const pt := by
    refine NFin.eq_const_of_invertible (m ≫ v) ?_ ?_ fun k => ?_
    · rw [← Category.assoc, m₀, hgF, hv]
    · rw [← Category.assoc, m₁]
      simp only [j, ← Category.assoc]
      rw [hv]
    · exact isInvertibleEdge_of_edge_eq (f := (Edge.mk' _).map v)
        ((SSet.yonedaEquiv_comp _ v).symm.trans (congrArg SSet.yonedaEquiv (Category.assoc _ _ _)))
        ((hm k).map v)
  let m' : (fibre q' s : SSet.{u}) ⊗ Δ[1] ⟶ (fibre v pt : SSet.{u}) :=
    Subcomplex.lift m (range_le_fibre _ _ _ hmc)
  have hvt : InnerFibration v := (hq.of_isPullback (isPullback_fibre_lift q₁ q₂ t)).1
  refine ⟨m' ≫ (fibreFibreIso q₁ q₂ t pt).inv, ?_, ?_, fun k => ?_⟩
  · have : ι₀ ≫ m' = (fibreFibreIso q₁ q₂ s pt).hom ≫ F₁ := by
      rw [← cancel_mono (fibre v pt).ι, Category.assoc, Subcomplex.lift_ι, m₀, hgF]
    rw [← Category.assoc, this, Category.assoc]
  · have : ι₁ ≫ m' = F₂ ≫ (fibreFibreIso q₁ q₂ t pt).hom := by
      rw [← cancel_mono (fibre v pt).ι, Category.assoc, Subcomplex.lift_ι, m₁, Category.assoc]
    rw [← Category.assoc, this, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  · obtain ⟨e, he, hei⟩ := exists_invertible_fibre_edge (q := v) (s := pt) (hm k) (by
      refine (SSet.yonedaEquiv_comp _ v).symm.trans ?_
      rw [Category.assoc, hmc, comp_const]
      exact yonedaEquiv_const_one _)
    refine isInvertibleEdge_of_edge_eq
      (f := (Edge.mk' e).map (fibreFibreIso q₁ q₂ t pt).inv) ?_
      (hei.map (fibreFibreIso q₁ q₂ t pt).inv)
    refine Eq.trans ?_ (congrArg SSet.yonedaEquiv (Category.assoc _ _ _))
    rw [SSet.yonedaEquiv_comp]
    refine congrArg ((fibreFibreIso q₁ q₂ t pt).inv.app _) (Subtype.ext (he.trans ?_))
    exact (congrArg SSet.yonedaEquiv (by rw [Category.assoc, Subcomplex.lift_ι]) :
      SSet.yonedaEquiv (lift (SSet.const k) (𝟙 (Δ[1] : SSet.{u})) ≫ m) =
        SSet.yonedaEquiv ((lift (SSet.const k) (𝟙 (Δ[1] : SSet.{u})) ≫ m') ≫ (fibre v pt).ι)).trans
      (SSet.yonedaEquiv_comp _ _)

end InfinityCat
