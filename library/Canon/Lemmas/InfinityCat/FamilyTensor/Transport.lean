import Canon.InfinityCat.CoCartesian
import Canon.Lemmas.InfinityCat.CoCartesianFamiliesFibration
import Canon.Lemmas.InfinityCat.CoCartesianHomotopy
import Canon.Lemmas.InfinityCat.FamilyTensor.SectionPostcomposition

/-!
# Transport of the objects of a family along an edge of pointed finite sets

For a coCartesian family `q : X ⟶ S × N(Fin_*)` over parameters `f : P ⟶ S`, transport along an
edge `v ⟶ w` of `N(Fin_*)` is a map over `P` from the objects over `v` to those over `w` that
preserves coCartesian edges.  On coCartesian sections over any map to `P` it gives a functor
associated to the edge.

## Main definitions and results

* `InfinityCat.familyOver.IsOperation`, and `IsTransport` with `exists_isTransport`.
* `InfinityCat.familyOver.IsTransport.isCoCartesianEdge_app`: it preserves coCartesian edges.
* `InfinityCat.familyOver.IsTransport.isAssociatedFunctor`: it gives associated functors.
* `InfinityCat.familyOver.exists_operation`: transformations over an edge act on sections.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

noncomputable section

namespace InfinityCat.familyOver

variable {X S P K : SSet.{u}} {q : X ⟶ S ⊗ NFin.{u}} {f : P ⟶ S} {v w : NFin.{u} _⦋0⦌}

/-- `d` is an operation over the edge `α` from `d₀` to `d₁`, with coCartesian components. -/
structure IsOperation (α : Edge v w) {r : NFin.{u} _⦋0⦌}
    (d₀ : familyOver q f r ⟶ familyOver q f v) (d₁ : familyOver q f r ⟶ familyOver q f w)
    (d : familyOver q f r ⊗ Δ[1] ⟶ X) : Prop where
  start : ι₀ ≫ d = d₀ ≫ toTotal q f v
  finish : ι₁ ≫ d = d₁ ≫ toTotal q f w
  comp_family : d ≫ q = CartesianMonoidalCategory.lift (fst _ _ ≫ proj q f r ≫ f)
    (snd _ _ ≫ SSet.yonedaEquiv.symm α.edge)
  component : ∀ z, IsCoCartesianEdge q
    (SSet.yonedaEquiv (CartesianMonoidalCategory.lift (SSet.const z) (𝟙 Δ[1]) ≫ d))

/-- `Θ` exhibits `Ψ` as the transport of the objects over `v` along the edge `α`. -/
structure IsTransport (α : Edge v w) (Ψ : familyOver q f v ⟶ familyOver q f w)
    (Θ : familyOver q f v ⊗ Δ[1] ⟶ X) : Prop where
  comp_proj : Ψ ≫ proj q f w = proj q f v
  operation : IsOperation α (𝟙 _) Ψ Θ

/-- Operations act on families of objects. -/
theorem IsOperation.precomp {α : Edge v w} {r r' : NFin.{u} _⦋0⦌}
    {d₀ : familyOver q f r ⟶ familyOver q f v} {d₁ : familyOver q f r ⟶ familyOver q f w}
    {d : familyOver q f r ⊗ Δ[1] ⟶ X} (h : IsOperation α d₀ d₁ d)
    (c : familyOver q f r' ⟶ familyOver q f r) (hc : c ≫ proj q f r = proj q f r') :
    IsOperation α (c ≫ d₀) (c ≫ d₁) (c ▷ Δ[1] ≫ d) where
  start := by rw [ι₀_comp_assoc, h.start, Category.assoc]
  finish := by rw [ι₁_comp_assoc, h.finish, Category.assoc]
  comp_family := by
    rw [Category.assoc, h.comp_family, comp_lift, whiskerRight_fst_assoc, reassoc_of% hc,
      whiskerRight_snd_assoc]
  component z := by
    rw [← Category.assoc, lift_whiskerRight, const_comp]
    exact h.component _

/-- Transports exist. -/
theorem exists_isTransport (hq : IsCoCartesianFibration q) (α : Edge v w) :
    ∃ Ψ Θ, IsTransport (q := q) (f := f) α Ψ Θ := by
  let H : familyOver q f v ⊗ Δ[1] ⟶ S ⊗ NFin.{u} := CartesianMonoidalCategory.lift
    (fst _ _ ≫ proj q f v ≫ f) (snd _ _ ≫ SSet.yonedaEquiv.symm α.edge)
  obtain ⟨Θ, hΘq, hΘ₀, hΘ⟩ := hq.exists_coCartesian_homotopy (toTotal q f v) H (by
    rw [toTotal_comp, comp_lift, comp_lift, comp_const, ι₀_fst_assoc, ι₀_snd_assoc, const_comp,
      yonedaEquiv_symm_app_vertex_zero, α.src_eq])
  have hend : (ι₁ ≫ Θ) ≫ q =
      proj q f v ≫ CartesianMonoidalCategory.lift f (SSet.const w) := by
    rw [Category.assoc, hΘq, comp_lift, comp_lift, comp_const, ι₁_fst_assoc, ι₁_snd_assoc,
      const_comp, yonedaEquiv_symm_app_vertex_one, α.tgt_eq]
  exact ⟨pullback.lift (ι₁ ≫ Θ) (proj q f v) hend, Θ, pullback.lift_snd _ _ _,
    ⟨hΘ₀.trans (Category.id_comp _).symm, (pullback.lift_fst _ _ _).symm, hΘq, hΘ⟩⟩

section Operations

variable [Quasicategory S] [Quasicategory P] (hq : IsCoCartesianFibration q) {r : NFin.{u} _⦋0⦌}
  (h : K ⟶ P) (α : Edge v w)

include hq

/-- A transformation over an edge between maps that act on the sections acts on them, with values
in all sections. -/
theorem exists_operation {d₀ : familyOver q f r ⟶ familyOver q f v}
    {d₁ : familyOver q f r ⟶ familyOver q f w} {d : familyOver q f r ⊗ Δ[1] ⟶ X}
    (hd : IsOperation α d₀ d₁ d)
    {φ₀ : (sectionsAt q (h ▷ NFin.{u} ≫ f ▷ NFin.{u}) r : SSet.{u}) ⟶
      (sectionsAt q (h ▷ NFin.{u} ≫ f ▷ NFin.{u}) v : SSet.{u})}
    {φ₁ : (sectionsAt q (h ▷ NFin.{u} ≫ f ▷ NFin.{u}) r : SSet.{u}) ⟶
      (sectionsAt q (h ▷ NFin.{u} ≫ f ▷ NFin.{u}) w : SSet.{u})}
    (hφ₀ : K ◁ φ₀ ≫ sectionFamily q f v h = sectionFamily q f r h ≫ d₀)
    (hφ₁ : K ◁ φ₁ ≫ sectionFamily q f w h = sectionFamily q f r h ≫ d₁) :
    ∃ H : (sectionsAt q (h ▷ NFin.{u} ≫ f ▷ NFin.{u}) r : SSet.{u}) ⊗ Δ[1] ⟶
        (coCartesianSections q (h ▷ NFin.{u} ≫ f ▷ NFin.{u}) : SSet.{u}),
      K ◁ H ≫ familiesMap q (h ▷ NFin.{u} ≫ f ▷ NFin.{u}) =
        (α_ K _ Δ[1]).inv ≫ sectionFamily q f r h ▷ Δ[1] ≫ d ∧
      H ≫ coCartesianSectionsProj q (h ▷ NFin.{u} ≫ f ▷ NFin.{u}) =
        snd _ _ ≫ SSet.yonedaEquiv.symm α.edge ∧
      ι₀ ≫ H = φ₀ ≫ (sectionsAt q (h ▷ NFin.{u} ≫ f ▷ NFin.{u}) v).ι ∧
      ι₁ ≫ H = φ₁ ≫ (sectionsAt q (h ▷ NFin.{u} ≫ f ▷ NFin.{u}) w).ι ∧
      ∀ z, IsCoCartesianEdge (coCartesianSectionsProj q (h ▷ NFin.{u} ≫ f ▷ NFin.{u}))
        (SSet.yonedaEquiv (CartesianMonoidalCategory.lift (SSet.const z) (𝟙 Δ[1]) ≫ H)) := by
  have := quasicategory_tensor_NFin S
  let G := h ▷ NFin.{u} ≫ f ▷ NFin.{u}
  let A : SSet.{u} := (sectionsAt q G r : SSet.{u})
  let c : A ⊗ Δ[1] ⟶ NFin.{u} := snd _ _ ≫ SSet.yonedaEquiv.symm α.edge
  let l : K ⊗ (A ⊗ Δ[1]) ⟶ X := (α_ K A Δ[1]).inv ≫ sectionFamily q f r h ▷ Δ[1] ≫ d
  have hl₀ : K ◁ (ι₀ : A ⟶ A ⊗ Δ[1]) ≫ l = K ◁ φ₀ ≫ sectionsAt.family q G v := by
    rw [whiskerLeft_ι₀_associator_inv_whiskerRight_assoc, hd.start, ← sectionFamily_toTotal h,
      reassoc_of% hφ₀]
  have hl₁ : K ◁ (ι₁ : A ⟶ A ⊗ Δ[1]) ≫ l = K ◁ φ₁ ≫ sectionsAt.family q G w := by
    rw [whiskerLeft_ι₁_associator_inv_whiskerRight_assoc, hd.finish, ← sectionFamily_toTotal h,
      reassoc_of% hφ₁]
  obtain ⟨H, hH, hHc⟩ := exists_hom_coCartesianSections (q := q) (g := G) l c
    (by
      rw [Category.assoc, Category.assoc, hd.comp_family]
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · rw [Category.assoc, Category.assoc, lift_fst, whiskerRight_fst_assoc,
          sectionFamily_proj_assoc, associator_inv_fst_fst_assoc, Category.assoc, Category.assoc,
          whiskerRight_fst, whiskerRight_fst_assoc, whiskerLeft_fst_assoc]
      · rw [Category.assoc, Category.assoc, lift_snd, whiskerRight_snd_assoc,
          associator_inv_snd_assoc, Category.assoc, Category.assoc, whiskerRight_snd,
          whiskerRight_snd, whiskerLeft_snd])
    (fun e ⟨z, i⟩ => by
      obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective i
      match i with
      | 0 =>
        have := sectionsAt.isCoCartesianEdge_value (φ₀.app _ z) e
        rw [sectionsAt.value, ← const_comp, ← lift_whiskerLeft_assoc, ← hl₀,
          lift_whiskerLeft_assoc, const_comp, NatTrans.comp_app_apply,
          lift_id_const_app_one] at this
        exact this
      | 1 =>
        have := sectionsAt.isCoCartesianEdge_value (φ₁.app _ z) e
        rw [sectionsAt.value, ← const_comp, ← lift_whiskerLeft_assoc, ← hl₁,
          lift_whiskerLeft_assoc, const_comp, NatTrans.comp_app_apply,
          lift_id_const_app_one] at this
        exact this)
  have hH' : K ◁ H ≫ familiesMap q G = l := (uncurry_eq_familiesMap _).symm.trans hH
  refine ⟨H, hH', hHc, ?_, ?_, fun z => hq.isCoCartesianEdge_familiesProj _ fun k => ?_⟩
  · refine coCartesianSections_hom_ext ?_ ?_
    · rw [Category.assoc, MonoidalClosed.uncurry_natural_left, hH, hl₀, uncurry_eq_familiesMap,
        MonoidalCategory.whiskerLeft_comp, Category.assoc]
    · rw [Category.assoc, hHc, ι₀_snd_assoc, const_comp, yonedaEquiv_symm_app_vertex_zero,
        α.src_eq]
      refine ((Category.assoc _ _ _).trans ((congrArg (φ₀ ≫ ·)
        (fibre_ι_comp (coCartesianSectionsProj q G) v)).trans ?_)).symm
      exact comp_const _ _
  · refine coCartesianSections_hom_ext ?_ ?_
    · rw [Category.assoc, MonoidalClosed.uncurry_natural_left, hH, hl₁, uncurry_eq_familiesMap,
        MonoidalCategory.whiskerLeft_comp, Category.assoc]
    · rw [Category.assoc, hHc, ι₁_snd_assoc, const_comp, yonedaEquiv_symm_app_vertex_one,
        α.tgt_eq]
      refine ((Category.assoc _ _ _).trans ((congrArg (φ₁ ≫ ·)
        (fibre_ι_comp (coCartesianSectionsProj q G) w)).trans ?_)).symm
      exact comp_const _ _
  · have e := ConcreteCategory.congr_hom (NatTrans.congr_app hH' (op ⦋1⦌))
      ((K.σ 0 k, SSet.yonedaEquiv (CartesianMonoidalCategory.lift (SSet.const z) (𝟙 Δ[1]))) :
        (K ⊗ (A ⊗ Δ[1]) : SSet.{u}) _⦋1⦌)
    rw [SSet.yonedaEquiv_comp]
    refine (congrArg (IsCoCartesianEdge q) e).mpr ?_
    refine (congrArg (IsCoCartesianEdge q) ?_).mp
      (hd.component ((sectionFamily q f r h).app _ (k, z)))
    rw [SSet.yonedaEquiv_comp]
    refine congrArg (d.app _) (Prod.ext ?_ rfl)
    refine (const_app_one _ (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u})))).trans
      ((σ_naturality_apply (sectionFamily q f r h) 0
        ((k, z) : (K ⊗ A : SSet.{u}) _⦋0⦌)).symm.trans ?_)
    exact congrArg ((sectionFamily q f r h).app _) (Prod.ext rfl
      (const_app_one z (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u})))).symm)

end Operations

namespace IsTransport

variable [Quasicategory S] [Quasicategory P] (hq : IsCoCartesianFibration q) {α : Edge v w}
  {Ψ : familyOver q f v ⟶ familyOver q f w} {Θ : familyOver q f v ⊗ Δ[1] ⟶ X}
  (hΨ : IsTransport α Ψ Θ)

include hq hΨ

/-- A transport preserves coCartesian edges. -/
theorem isCoCartesianEdge_app (e : (familyOver q f v) _⦋1⦌)
    (he : IsCoCartesianEdge (proj q f v) e) : IsCoCartesianEdge (proj q f w) (Ψ.app _ e) := by
  have := quasicategory_tensor_NFin S
  rw [isCoCartesianEdge_iff hq, ← NatTrans.comp_app_apply, ← hΨ.operation.finish]
  exact isCoCartesianEdge_app_end hq.1 Θ e
    ((hΨ.operation.start.trans (Category.id_comp _)).symm ▸ (isCoCartesianEdge_iff hq).1 he)
    hΨ.operation.component

/-- The action of a transport on sections is associated to the edge. -/
theorem isAssociatedFunctor (h : K ⟶ P)
    {φ : (sectionsAt q (h ▷ NFin.{u} ≫ f ▷ NFin.{u}) v : SSet.{u}) ⟶
      (sectionsAt q (h ▷ NFin.{u} ≫ f ▷ NFin.{u}) w : SSet.{u})}
    (hφ : K ◁ φ ≫ sectionFamily q f w h = sectionFamily q f v h ≫ Ψ) :
    IsAssociatedFunctor (coCartesianSectionsProj q (h ▷ NFin.{u} ≫ f ▷ NFin.{u})) α φ := by
  obtain ⟨H, -, hHc, h₀, h₁, hH⟩ := exists_operation hq h α hΨ.operation (φ₀ := 𝟙 _)
    (by rw [MonoidalCategory.whiskerLeft_id, Category.id_comp, Category.comp_id]) hφ
  exact ⟨H, ⟨hHc, hH⟩, h₀.trans (Category.id_comp _), h₁⟩

end IsTransport

end InfinityCat.familyOver
