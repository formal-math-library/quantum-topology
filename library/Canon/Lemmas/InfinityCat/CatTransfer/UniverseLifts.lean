import Canon.Lemmas.InfinityCat.LocalizationBridge
import Canon.Lemmas.InfinityCat.LocalizationExistence
import Canon.Lemmas.InfinityCat.SmallModelSubcomplex
import Canon.Lemmas.SSet.UliftUniverse

/-!
# Localisations do not depend on the universe

A map into a quasicategory `E` of a larger universe from simplicial sets of a universe `u` lands
in a quasicategory with `u`-small sets of simplices that sees the same invertible edges: close the
image under fillers of inner horns, after adding inverses of its invertible edges.  So the lifting
property that makes a map a localisation ascends to larger universes, and every simplicial set
has, at every class of edges, one map that is a localisation in all universes containing `u`.

## Main results

* `InfinityCat.CatTransfer.exists_small_quasicategory_subcomplex`,
  `InfinityCat.CatTransfer.exists_small_model`.
* `InfinityCat.CatTransfer.liftsInverting_uliftMap`: the lifting property ascends.
* `InfinityCat.CatTransfer.exists_isLocalization_uliftMap`: localisations in all universes.
-/

universe u v

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet
open MonoidalClosed (pre curry uncurry)
open SSet (yonedaEquiv)

namespace InfinityCat.CatTransfer

open LocalizationExistence (InvertsEdges LiftsInverting)

variable {E : SSet.{max u v}}

/-- A simplicial subset with small sets of simplices of a quasicategory lies in a quasicategory
with small sets of simplices. -/
theorem exists_small_quasicategory_subcomplex [Quasicategory E] (J₀ : E.Subcomplex)
    (h₀ : ∀ d, Small.{u} (J₀.obj d)) :
    ∃ J : E.Subcomplex, J₀ ≤ J ∧ (∀ d, Small.{u} (J.obj d)) ∧
      Quasicategory (J : SSet.{max u v}) := by
  let P : ℕ → Σ n, Fin (n + 3) := fun i => ⟨i.unpair.1, Fin.ofNat _ i.unpair.2⟩
  let T : ℕ → SSet.{max u v} := fun i => (Λ[(P i).1 + 2, (P i).2] : SSet.{max u v})
  let values : ∀ i, (T i ⟶ E) → Set (Σ n, E _⦋n⦌) := fun i σ =>
    {s | ∃ (h₀ : 0 < (P i).2) (hn : (P i).2 < Fin.last ((P i).1 + 2)),
      s = ⟨_, yonedaEquiv (Quasicategory.hornFilling h₀ hn σ).choose⟩}
  have : ∀ i, (T i).Finite := fun i =>
    inferInstanceAs (Λ[(P i).1 + 2, (P i).2] : SSet.{max u v}).Finite
  obtain ⟨J, hle, hJ, hclosed⟩ := exists_closed_subcomplex.{u} J₀ h₀ T values fun i σ =>
    have : Subsingleton (values i σ) := ⟨fun ⟨s, _, _, hs⟩ ⟨t, _, _, ht⟩ =>
      Subtype.ext (hs.trans ht.symm)⟩
    inferInstance
  refine ⟨J, hle, hJ, ⟨fun n k σ₀ hk₀ hkn => ?_⟩⟩
  obtain ⟨i, hi⟩ : ∃ i, P i = ⟨n, k⟩ := ⟨Nat.pair n k.1,
    (congrArg (fun q : ℕ × ℕ => (⟨q.1, Fin.ofNat (q.1 + 3) q.2⟩ : Σ n, Fin (n + 3)))
      (Nat.unpair_pair n k.1)).trans (congrArg (Sigma.mk n) (Fin.ext (Nat.mod_eq_of_lt k.2)))⟩
  have key : ∀ (m : Σ n, Fin (n + 3)) (hm : P i = m)
      (τ : (Λ[m.1 + 2, m.2] : SSet.{max u v}) ⟶ (J : SSet.{max u v})),
      0 < m.2 → m.2 < Fin.last (m.1 + 2) → ∃ g, τ = Λ[m.1 + 2, m.2].ι ≫ g := by
    rintro m rfl τ h₀ hn
    let g := (Quasicategory.hornFilling h₀ hn (τ ≫ J.ι)).choose
    have hg : τ ≫ J.ι = Λ[(P i).1 + 2, (P i).2].ι ≫ g :=
      (Quasicategory.hornFilling h₀ hn (τ ≫ J.ι)).choose_spec
    have hgJ : Subcomplex.range g ≤ J := by
      rw [Subcomplex.range_eq_ofSimplex, Subfunctor.ofSection_le_iff]
      exact hclosed i (τ ≫ J.ι) (by rintro d _ ⟨x, rfl⟩; exact (τ.app d x).2) _ ⟨h₀, hn, rfl⟩
    exact ⟨Subcomplex.lift g hgJ, (cancel_mono J.ι).1 (by
      rw [Category.assoc, Subcomplex.lift_ι, hg])⟩
  exact key ⟨n, k⟩ hi σ₀ hk₀ hkn

/-- The image of a map from a lifted simplicial set has small sets of simplices. -/
theorem small_range_obj {A : SSet.{u}} (f : SSet.uliftFunctor.{v, u}.obj A ⟶ E)
    (d : SimplexCategoryᵒᵖ) : Small.{u} ((Subcomplex.range f).obj d) := by
  have : Small.{u} ((SSet.uliftFunctor.{v, u}.obj A).obj d) :=
    (SSet.Ulift.small_obj_iff A d).2 inferInstance
  exact small_range _

/-- A simplicial subset with small sets of simplices of a quasicategory lies in a lifted
quasicategory that sees the invertibility of its edges. -/
theorem exists_small_model [Quasicategory E] (J₀ : E.Subcomplex)
    (h₀ : ∀ d, Small.{u} (J₀.obj d)) :
    ∃ (E' : SSet.{u}) (j : SSet.uliftFunctor.{v, u}.obj E' ⟶ E), Quasicategory E' ∧ Mono j ∧
      (∀ (A : SSet.{u}) (f : SSet.uliftFunctor.{v, u}.obj A ⟶ E), Subcomplex.range f ≤ J₀ →
        ∃ f' : A ⟶ E', SSet.uliftFunctor.{v, u}.map f' ≫ j = f) ∧
      ∀ e : E' _⦋1⦌, j.app _ ⟨e⟩ ∈ J₀.obj _ → E.IsInvertibleEdge (j.app _ ⟨e⟩) →
        E'.IsInvertibleEdge e := by
  let ι : Type (max u v) := {e : J₀.obj (op ⦋1⦌) // E.IsInvertibleEdge e.1}
  have : Small.{u} ι := have := h₀ (op ⦋1⦌); inferInstance
  let I : ∀ e : ι, (Edge.mk e.1.1 rfl rfl : Edge (E.δ 1 e.1.1) (E.δ 0 e.1.1)).InvStruct :=
    fun e => e.2.some
  let S : ι ⊕ ι → E _⦋2⦌ := Sum.elim (fun e => (I e).homInvId.simplex)
    (fun e => (I e).invHomId.simplex)
  obtain ⟨J, hle, hJ, hq⟩ := exists_small_quasicategory_subcomplex.{u, v}
    (J₀ ⊔ ⨆ e : ι ⊕ ι, Subcomplex.ofSimplex (S e)) fun d => by
      have := h₀ d
      have := small_iSup_obj.{u} (fun e : ι ⊕ ι => Subcomplex.ofSimplex (S e))
        (fun e d => small_ofSimplex_obj.{u} _ d) d
      exact small_union _ _
  have : ∀ d, Small.{u} ((J : SSet.{max u v}).obj d) := hJ
  obtain ⟨E', ⟨φ⟩⟩ := SSet.Ulift.exists_iso.{v, u} (J : SSet.{max u v})
  have hE' : Quasicategory E' :=
    (SSet.Ulift.quasicategory_iff.{v} E').1 (quasicategory_of_iso φ.symm)
  have hS : ∀ e, S e ∈ J.obj _ := fun e => hle _ (le_sup_right (a := J₀) _
    (le_iSup (fun e : ι ⊕ ι => Subcomplex.ofSimplex (S e)) e _ (Subcomplex.mem_ofSimplex_obj _)))
  refine ⟨E', φ.hom ≫ J.ι, hE', inferInstance, fun A f hf => ?_, fun e he₀ he => ?_⟩
  · refine ⟨SSet.Ulift.fullyFaithful.preimage
      (Subcomplex.lift f (hf.trans (le_sup_left.trans hle)) ≫ φ.inv), ?_⟩
    rw [CategoryTheory.Functor.FullyFaithful.map_preimage, Category.assoc,
      Iso.inv_hom_id_assoc, Subcomplex.lift_ι]
  · let j := φ.hom ≫ J.ι
    have hinj : ∀ {d} {x y : E'.obj d}, j.app d ⟨x⟩ = j.app d ⟨y⟩ → x = y := fun {d} {x y} h =>
      congrArg ULift.down ((mono_iff_injective (j.app d)).1 inferInstance h)
    have hsurj : ∀ {d} {x : E.obj d}, x ∈ J.obj d → ∃ y : E'.obj d, j.app d ⟨y⟩ = x :=
      fun {d} {x} hx => by
        let z : (J : SSet.{max u v}).obj d := ⟨x, hx⟩
        refine ⟨(φ.inv.app d z).down, ?_⟩
        have h := congrArg Subtype.val (ConcreteCategory.congr_hom
          (NatTrans.congr_app φ.inv_hom_id d) z)
        rw [NatTrans.comp_app_apply] at h
        exact h
    have hnat : ∀ {d d'} (g : d ⟶ d') (x : E'.obj d), j.app d' ⟨E'.map g x⟩ = E.map g (j.app d ⟨x⟩) :=
      fun g x => NatTrans.naturality_apply j g
        (⟨x⟩ : (SSet.uliftFunctor.{v, u}.obj E').obj _)
    obtain ⟨s, hs⟩ := hsurj (hS (Sum.inl ⟨⟨_, he₀⟩, he⟩))
    obtain ⟨t, ht⟩ := hsurj (hS (Sum.inr ⟨⟨_, he₀⟩, he⟩))
    let K := I ⟨⟨_, he₀⟩, he⟩
    let inv : Edge (E'.δ 0 e) (E'.δ 1 e) := Edge.mk (E'.δ 0 s)
      (hinj ((hnat _ _).trans ((congrArg (E.δ 1) ((hnat _ _).trans ((congrArg (E.δ 0) hs).trans
        K.homInvId.d₀))).trans (K.inv.src_eq.trans (hnat _ _).symm))))
      (hinj ((hnat _ _).trans ((congrArg (E.δ 0) ((hnat _ _).trans ((congrArg (E.δ 0) hs).trans
        K.homInvId.d₀))).trans (K.inv.tgt_eq.trans (hnat _ _).symm))))
    have hinv : j.app _ ⟨inv.edge⟩ = K.inv.edge :=
      (hnat _ _).trans ((congrArg (E.δ 0) hs).trans K.homInvId.d₀)
    have hid : ∀ w : E' _⦋0⦌, j.app _ ⟨(Edge.id w).edge⟩ = (Edge.id (j.app _ ⟨w⟩)).edge :=
      fun w => hnat _ _
    exact ⟨⟨inv,
      Edge.CompStruct.mk s (hinj ((hnat _ _).trans ((congrArg (E.δ 2) hs).trans K.homInvId.d₂)))
        rfl (hinj ((hnat _ _).trans ((congrArg (E.δ 1) hs).trans (K.homInvId.d₁.trans
          ((congrArg (fun w => (Edge.id w).edge) (hnat _ e).symm).trans (hid _).symm))))),
      Edge.CompStruct.mk t
        (hinj ((hnat _ _).trans ((congrArg (E.δ 2) ht).trans (K.invHomId.d₂.trans hinv.symm))))
        (hinj ((hnat _ _).trans ((congrArg (E.δ 0) ht).trans K.invHomId.d₀)))
        (hinj ((hnat _ _).trans ((congrArg (E.δ 1) ht).trans (K.invHomId.d₁.trans
          ((congrArg (fun w => (Edge.id w).edge) (hnat _ e).symm).trans (hid _).symm)))))⟩⟩

variable {C D : SSet.{u}}

/-- The product with the standard simplex of the larger universe. -/
noncomputable def prismIso (A : SSet.{u}) (n : ℕ) :
    SSet.uliftFunctor.{v, u}.obj (A ⊗ Δ[n]) ≅ SSet.uliftFunctor.{v, u}.obj A ⊗ Δ[n] :=
  SSet.Ulift.tensorIso A Δ[n] ≪≫ whiskerLeftIso _ (SSet.Ulift.simplexIso ⦋n⦌)

/-- The product with the boundary of the standard simplex of the larger universe. -/
noncomputable def boundaryPrismIso (A : SSet.{u}) (n : ℕ) :
    SSet.uliftFunctor.{v, u}.obj (A ⊗ (∂Δ[n] : SSet.{u})) ≅
      SSet.uliftFunctor.{v, u}.obj A ⊗ (∂Δ[n] : SSet.{max u v}) :=
  SSet.Ulift.tensorIso A (∂Δ[n] : SSet.{u}) ≪≫
    whiskerLeftIso _ (Arrow.leftFunc.mapIso (SSet.Ulift.boundaryArrowIso n))

/-- The boundary prism goes into the prism. -/
theorem boundaryPrismIso_hom_comp (A : SSet.{u}) (n : ℕ) :
    (boundaryPrismIso.{u, v} A n).hom ≫ _ ◁ ∂Δ[n].ι =
      SSet.uliftFunctor.{v, u}.map (A ◁ ∂Δ[n].ι) ≫ (prismIso A n).hom := by
  ext m z <;> rfl

/-- The prisms are natural in the first factor. -/
theorem prismIso_hom_natural (i : C ⟶ D) (n : ℕ) :
    SSet.uliftFunctor.{v, u}.map (i ▷ Δ[n]) ≫ (prismIso D n).hom =
      (prismIso C n).hom ≫ SSet.uliftFunctor.{v, u}.map i ▷ Δ[n] := by
  ext m z <;> rfl

/-- The boundary prisms are natural in the first factor. -/
theorem boundaryPrismIso_hom_natural (i : C ⟶ D) (n : ℕ) :
    SSet.uliftFunctor.{v, u}.map (i ▷ (∂Δ[n] : SSet.{u})) ≫ (boundaryPrismIso D n).hom =
      (boundaryPrismIso C n).hom ≫
        SSet.uliftFunctor.{v, u}.map i ▷ (∂Δ[n] : SSet.{max u v}) := by
  ext m z <;> rfl

/-- The map of a vertex of a curried map. -/
theorem homOfVertex_app {X Y Z : SSet.{u}} (w : Z ⟶ (ihom X).obj Y) (k : Z _⦋0⦌) :
    homOfVertex (w.app _ k) = lift (𝟙 X) (SSet.const k) ≫ uncurry w := by
  rw [homOfVertex, MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_eq, lift_whiskerLeft_assoc,
    lift_whiskerLeft_assoc, const_comp, SSet.yonedaEquiv_symm_zero, comp_const]

/-- **The lifting property of a localisation ascends to larger universes.** -/
theorem liftsInverting_uliftMap {S : C _⦋1⦌ → Prop} {i : C ⟶ D} (hi : LiftsInverting S i) :
    LiftsInverting (fun e : (SSet.uliftFunctor.{v, u}.obj C) _⦋1⦌ => S e.down)
      (SSet.uliftFunctor.{v, u}.map i) := by
  intro E _ n u₀ v₀ huv hv
  let a := boundaryPrismIso.{u, v} D n
  let b := prismIso.{u, v} C n
  let U := a.hom ≫ uncurry u₀
  let V := b.hom ≫ uncurry v₀
  obtain ⟨E', j, hE', hj, hfac, hinv⟩ := exists_small_model.{u, v}
    (Subcomplex.range U ⊔ Subcomplex.range V) fun d => by
      have := small_range_obj.{u, v} U d
      have := small_range_obj.{u, v} V d
      exact small_union _ _
  obtain ⟨U', hU⟩ := hfac _ U le_sup_left
  obtain ⟨V', hV⟩ := hfac _ V le_sup_right
  have hw : _ ◁ ∂Δ[n].ι ≫ uncurry v₀ = SSet.uliftFunctor.{v, u}.map i ▷ _ ≫ uncurry u₀ := by
    rw [← MonoidalClosed.uncurry_natural_left, ← huv, MonoidalClosed.uncurry_pre_app]
  have hw' : C ◁ ∂Δ[n].ι ≫ V' = i ▷ _ ≫ U' := by
    apply SSet.Ulift.fullyFaithful.{v, u}.map_injective
    rw [← cancel_mono j, CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp,
      Category.assoc, Category.assoc, hU, hV]
    simp only [U, V, a, b]
    rw [← reassoc_of% (boundaryPrismIso_hom_comp C n),
      reassoc_of% (boundaryPrismIso_hom_natural i n), hw]
  obtain ⟨w, hwu, hwv⟩ := hi E' n (curry U') (curry V')
    (by rw [MonoidalClosed.curry_pre_app, ← MonoidalClosed.curry_natural_left, hw'])
    fun k e he => by
      rw [homOfVertex_app, MonoidalClosed.uncurry_curry]
      let k' : (Δ[n] : SSet.{max u v}) _⦋0⦌ :=
        (SSet.Ulift.simplexIso.{v, u} ⦋n⦌).hom.app _ ⟨k⟩
      have he' := hv k' ⟨e⟩ he
      rw [homOfVertex_app] at he'
      let z : (SSet.uliftFunctor.{v, u}.obj (C ⊗ Δ[n])).obj (op ⦋1⦌) :=
        ⟨((lift (𝟙 C) (SSet.const k) : C ⟶ C ⊗ Δ[n]).app _ e : (C ⊗ Δ[n] : SSet.{u}) _⦋1⦌)⟩
      have hz : j.app _ ⟨(lift (𝟙 C) (SSet.const k) ≫ V').app _ e⟩ = V.app (op ⦋1⦌) z :=
        ConcreteCategory.congr_hom (NatTrans.congr_app hV (op ⦋1⦌)) z
      have hje : j.app _ ⟨(lift (𝟙 C) (SSet.const k) ≫ V').app _ e⟩ =
          (lift (𝟙 (SSet.uliftFunctor.{v, u}.obj C)) (SSet.const k') ≫ uncurry v₀).app _ ⟨e⟩ := by
        refine hz.trans ?_
        rfl
      refine hinv _ ?_ (hje ▸ he')
      exact le_sup_right (a := Subcomplex.range U) _ ⟨z, hz.symm⟩
  let W := (prismIso.{u, v} D n).inv ≫ SSet.uliftFunctor.{v, u}.map (uncurry w) ≫ j
  have hwu' : D ◁ ∂Δ[n].ι ≫ uncurry w = U' := by
    rw [← MonoidalClosed.uncurry_natural_left, hwu, MonoidalClosed.uncurry_curry]
  have hwv' : i ▷ _ ≫ uncurry w = V' := by
    rw [← MonoidalClosed.uncurry_pre_app, hwv, MonoidalClosed.uncurry_curry]
  refine ⟨curry W, MonoidalClosed.uncurry_injective ?_, MonoidalClosed.uncurry_injective ?_⟩
  · rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry, ← cancel_epi a.hom]
    simp only [W, a]
    rw [reassoc_of% (boundaryPrismIso_hom_comp D n), Iso.hom_inv_id_assoc, ← Category.assoc,
      ← CategoryTheory.Functor.map_comp, hwu', hU]
  · rw [MonoidalClosed.uncurry_pre_app, MonoidalClosed.uncurry_curry, ← cancel_epi b.hom]
    simp only [W, b]
    rw [← reassoc_of% (prismIso_hom_natural i n), Iso.hom_inv_id_assoc, ← Category.assoc,
      ← CategoryTheory.Functor.map_comp, hwv', hV]

/-- A map with the lifting property into a quasicategory is a localisation in every larger
universe. -/
theorem isLocalization_uliftMap_of_liftsInverting [Quasicategory D] {S : C _⦋1⦌ → Prop}
    (i : C ⟶ D) (hS : InvertsEdges S i) (hi : LiftsInverting S i) :
    IsLocalization (SSet.uliftFunctor.{v, u}.map i) {f | S f.down} :=
  isLocalization_of_isLocalizationAt_mem (LocalizationExistence.isLocalizationAt_of_liftsInverting _
    (fun f hf => by
      obtain ⟨I⟩ := hS f.down hf
      exact ⟨⟨Edge.mk ⟨I.inv.edge⟩ (ULift.ext _ _ I.inv.src_eq) (ULift.ext _ _ I.inv.tgt_eq),
        Edge.CompStruct.mk ⟨I.homInvId.simplex⟩ (ULift.ext _ _ I.homInvId.d₂)
          (ULift.ext _ _ I.homInvId.d₀) (ULift.ext _ _ I.homInvId.d₁),
        Edge.CompStruct.mk ⟨I.invHomId.simplex⟩ (ULift.ext _ _ I.invHomId.d₂)
          (ULift.ext _ _ I.invHomId.d₀) (ULift.ext _ _ I.invHomId.d₁)⟩⟩)
    (liftsInverting_uliftMap hi))

/-- **Every simplicial set has, at every class of its edges, a map that is a localisation in
all larger universes.** -/
theorem exists_isLocalization_uliftMap (S : C _⦋1⦌ → Prop) :
    ∃ (L : SSet.{u}) (i : C ⟶ L), Quasicategory L ∧ InvertsEdges S i ∧ LiftsInverting S i ∧
      IsLocalization (SSet.uliftFunctor.{v, u}.map i) {f | S f.down} := by
  obtain ⟨L, i, hL, hS, hi⟩ := LocalizationExistence.exists_liftsInverting S
  exact ⟨L, i, hL, hS, hi, isLocalization_uliftMap_of_liftsInverting i hS hi⟩

end InfinityCat.CatTransfer
