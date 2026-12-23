import Canon.Bridge.Proofs.InfinityCat.NerveCone.FibreColimit
import Canon.Bridge.Proofs.InfinityCat.RelativeNerveComposite.Associated
import Canon.Bridge.Proofs.InfinityCat.RelativeNerveComposite.BarColimits
import Canon.Lemmas.InfinityCat.SectionKan.SlotTransport
import Canon.Lemmas.InfinityCat.TraceFunctor.Elements

/-!
# Colimit cones in a relative nerve

A simplex of the relative nerve of a diagram `F` of infinity-categories is a chain of arrows of the
index category with values in `F` at its objects.  If the chains of a map to the relative nerve come
from a category with a terminal object `T`, all values can be pushed forward to the value of `F` at
`T`.  The result is the end of every coCartesian homotopy from the map to the fibre over `T`.  So a
cone is a colimit cone over the base if the values pushed forward to its apex form a colimit cocone,
and still do so after any further arrow.

## Main definition

* `InfinityCat.terminalValue`: the values of a map, pushed forward to a terminal object.

## Main results

* `InfinityCat.areEquivalentMaps_terminalValue`: it is the end of a coCartesian homotopy.
* `InfinityCat.NerveCone.isColimitOver_of_terminalValue`: colimit cones in a relative nerve.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open HigherCat.Bridge (diagramBase downFunctor)
open Canon (MultiSimplex)

noncomputable section

namespace InfinityCat

variable {n : ℕ} {F : (MultiSimplex n)ᵒᵖ ⥤ SSet.{u}} {E : Type u} [Category.{0} E] {T : E}
  (hT : IsTerminal T) (γ : E ⥤ (MultiSimplex n)ᵒᵖ) {P P' : SSet.{u}}

/-- The values of a functor map to the value at a terminal object. -/
def toTerminalValue : γ ⟶ (Functor.const E).obj (γ.obj T) where
  app z := γ.map (hT.from z)
  naturality _ _ f := ((γ.map_comp f _).symm.trans
    (congrArg γ.map (hT.hom_ext _ _))).trans (Category.comp_id _).symm

/-- The values of a map to a relative nerve, whose chains come from a category with a terminal
object, pushed forward to the value at that object. -/
def terminalValue (π : P ⟶ nerve E) (ψ : P ⟶ Canon.relativeNerve F)
    (h : ∀ m (x : P.obj m), (ψ.app m x).base = π.app m x ⋙ γ) : P ⟶ F.obj (γ.obj T) :=
  Canon.RelativeNerve.valueMap (pushNerve (toTerminalValue hT γ) π ψ h) _ fun _ _ ↦ rfl

variable {hT γ} {π : P ⟶ nerve E} {ψ : P ⟶ Canon.relativeNerve F}

theorem comp_terminalValue (h : ∀ m (x : P.obj m), (ψ.app m x).base = π.app m x ⋙ γ) (f : P' ⟶ P) :
    f ≫ terminalValue hT γ π ψ h = terminalValue hT γ (f ≫ π) (f ≫ ψ) fun m x ↦ h m (f.app m x) :=
  rfl

theorem terminalValue_congr {π' : P ⟶ nerve E} {ψ' : P ⟶ Canon.relativeNerve F} (hπ : π = π')
    (hψ : ψ = ψ') (h : ∀ m (x : P.obj m), (ψ.app m x).base = π.app m x ⋙ γ)
    (h' : ∀ m (x : P.obj m), (ψ'.app m x).base = π'.app m x ⋙ γ) :
    terminalValue hT γ π ψ h = terminalValue hT γ π' ψ' h' := by
  subst hπ hψ
  rfl

/-- A coCartesian edge goes to an equivalence. -/
theorem isEquivalenceEdge_terminalValue [∀ c, Quasicategory (F.obj c)]
    (h : ∀ m (x : P.obj m), (ψ.app m x).base = π.app m x ⋙ γ) (e : P _⦋1⦌)
    (he : Canon.RelativeNerve.IsCocartesianEdge (ψ.app _ e)) :
    IsEquivalenceEdge_o (Edge.mk' ((terminalValue hT γ π ψ h).app _ e)) :=
  isEquivalenceEdge_mk'_app (isEquivalenceEdge_mk'_app he (F.map _)) (F.map _)

/-- Over the terminal object nothing is pushed forward. -/
theorem terminalValue_fibre {γ : E ⥤ (DeltaN.{u} n)ᵒᵖ}
    (f : P ⟶ (fibre (diagramBase F) (nerveEquiv.symm (γ.obj T)) : SSet.{u}))
    (h : ∀ m (x : P.obj m), ((f ≫ (fibre (diagramBase F) _).ι).app m x).base =
      (SSet.const (nerveEquiv.symm T) : P ⟶ nerve E).app m x ⋙ γ ⋙ (downFunctor.{u} n).op) :
    terminalValue hT (γ ⋙ (downFunctor.{u} n).op) (SSet.const (nerveEquiv.symm T))
        (f ≫ (fibre (diagramBase F) _).ι) h =
      f ≫ (fibreValueIso F (γ.obj T).unop.shape).hom := by
  refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_
  let t := ((f ≫ (fibre (diagramBase F) _).ι).app m x)
  let γ' := γ ⋙ (downFunctor.{u} n).op
  let a : t.base.obj (Fin.last _) ⟶ γ'.obj T :=
    (eqToHom (h m x) ≫ Functor.whiskerLeft _ (toTerminalValue hT γ')).app (Fin.last _)
  have ha : a = eqToHom (Functor.congr_obj (h m x) (Fin.last _)) := by
    refine eq_of_heq ((Canon.RelativeNerve.eqToHom_comp_app_heq _ _ _).trans ?_)
    refine (heq_of_eq (?_ : γ'.map (hT.from T) = 𝟙 _)).trans ?_
    · rw [hT.hom_ext (hT.from T) (𝟙 T), γ'.map_id]
    · exact (eqToHom_heq_id_cod _ _ _).symm
  change (F.map (𝟙 _)).app m ((F.map a).app m (t.fibre (Fin.last _))) =
    (F.map (eqToHom _)).app m (t.fibre (Fin.last _))
  rw [ha, CategoryTheory.Functor.map_id]
  rfl

/-- The chains of a map to a relative nerve, from its image in the base. -/
theorem base_eq_of_comp_diagramBase {γ : E ⥤ (DeltaN.{u} n)ᵒᵖ} (hψ : ψ ≫ diagramBase F =
    π ≫ nerveMap γ) (m) (x : P.obj m) : (ψ.app m x).base = π.app m x ⋙ γ ⋙ (downFunctor n).op := by
  have h : (diagramBase F).app m (ψ.app m x) = (nerveMap γ).app m (π.app m x) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app hψ m) x
  exact congrArg
    (fun c : ComposableArrows (DeltaN.{u} n)ᵒᵖ m.unop.len ↦ c ⋙ (downFunctor.{u} n).op) h

/-- The values of a map, pushed forward to a terminal object, are the end of every coCartesian
homotopy to the fibre over that object. -/
theorem areEquivalentMaps_terminalValue [∀ c, Quasicategory (F.obj c)] {γ : E ⥤ (DeltaN.{u} n)ᵒᵖ}
    {π : P ⊗ Δ[1] ⟶ nerve E} {h : P ⊗ Δ[1] ⟶ Canon.relativeNerve F}
    (hh : h ≫ diagramBase F = π ≫ nerveMap γ) (hπ : ι₁ ≫ π = SSet.const (nerveEquiv.symm T))
    (hc : ∀ k : P _⦋0⦌,
      IsCoCartesianEdge (diagramBase F) (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ h)))
    {f : P ⟶ (fibre (diagramBase F) (nerveEquiv.symm (γ.obj T)) : SSet.{u})}
    (hf : f ≫ (fibre (diagramBase F) _).ι = ι₁ ≫ h) {π₀ : P ⟶ nerve E}
    {ψ : P ⟶ Canon.relativeNerve F} (hψ : ψ ≫ diagramBase F = π₀ ≫ nerveMap γ) (hπ₀ : ι₀ ≫ π = π₀)
    (hh₀ : ι₀ ≫ h = ψ) :
    AreEquivalentMaps (terminalValue hT (γ ⋙ (downFunctor.{u} n).op) π₀ ψ
      (base_eq_of_comp_diagramBase hψ)) (f ≫ (fibreValueIso F (γ.obj T).unop.shape).hom) := by
  subst hπ₀ hh₀
  let V := terminalValue hT _ π h (base_eq_of_comp_diagramBase hh)
  refine AreEquivalentMaps.of_homotopy (Homotopy.ofCylinder V (comp_terminalValue _ _) ?_)
      ((isInvertibleTransformation_iff_isInvertible _).1 fun x ↦ ?_)
  · have e : (f ≫ (fibre (diagramBase F) _).ι) ≫ diagramBase F =
        SSet.const (nerveEquiv.symm T) ≫ nerveMap γ := by
      rw [hf, Category.assoc, hh]
      exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ nerveMap γ) hπ)
    exact (comp_terminalValue _ _).trans ((terminalValue_congr hπ hf.symm _
      (base_eq_of_comp_diagramBase e)).trans (terminalValue_fibre f _))
  · rw [isInvertibleEdge_iff_isEquivalenceEdge]
    exact isEquivalenceEdge_of_edge_eq (e := Edge.mk' _) rfl
      (isEquivalenceEdge_terminalValue _ _ ((isCoCartesianEdge_diagramBase_iff _).1 (hc x)))

namespace NerveCone

variable {K : Type u} [Category.{0} K] [∀ c, Quasicategory (F.obj c)]
  {γ : Join K (Fin 1) ⥤ (DeltaN.{u} n)ᵒᵖ} {ψ : nerve (Join K (Fin 1)) ⟶ Canon.relativeNerve F}

/-- **Colimit cones in a relative nerve.**  A cone is a colimit cone over the base if its values,
pushed forward to the apex and from there along any arrow, form a colimit cocone. -/
theorem isColimitOver_of_terminalValue (hψ : ψ ≫ diagramBase F = 𝟙 _ ≫ nerveMap γ)
    (hcol : ∀ {c} (f : (γ ⋙ (downFunctor.{u} n).op).obj (.right 0) ⟶ c),
      IsColimitCylinder (cylinder K ≫ terminalValue (isTerminalRightZero K) _ (𝟙 _) ψ
        (base_eq_of_comp_diagramBase hψ) ≫ F.map f)
        ((terminalValue (isTerminalRightZero K) _ (𝟙 _) ψ (base_eq_of_comp_diagramBase hψ) ≫
          F.map f).app _ (rightVertex K 0 0))) :
    IsColimitOver (diagramBase F) ψ := by
  have hp : IsCoCartesianFibration (diagramBase F) := isCoCartesianFibration_diagramBase
  have := hp.1
  let J := Join K (Fin 1)
  let T : J := .right 0
  -- move the cone to the fibre over the apex
  obtain ⟨h, hhp, hh₀, hhc⟩ := hp.exists_lift_nerveHomotopy
    (Functor.whiskerRight (toPosition K 0) γ) ψ (hψ.trans (Category.id_comp _))
  let H : Δ[1] ⊗ nerve J ⟶ Canon.relativeNerve F := lift (snd _ _) (fst _ _) ≫ h
  have h₀ : atEnd 0 H = ψ := Eq.trans rfl hh₀
  have h₁ : atEnd 1 H = ι₁ ≫ h := rfl
  rw [← h₀]
  refine isColimitOver_of_toApex hp γ (H := H) (fun v ↦ ?_) ?_ ?_
  · refine (congrArg (IsCoCartesianEdge _) ?_).mpr (hhc v)
    refine congrArg SSet.yonedaEquiv ?_
    change _ ≫ lift (snd _ _) (fst _ _) ≫ h = _
    rw [← Category.assoc, comp_lift, lift_snd, lift_fst]
  · exact (Category.assoc _ _ _).trans (congrArg (lift (snd _ _) (fst _ _) ≫ ·) hhp)
  rw [h₁]
  have hτ : ι₁ ≫ nerveHomotopy (toPosition K 0) = SSet.const (nerveEquiv.symm T) := by
    rw [ι₁_nerveHomotopy, ← nerveMap_const]
    exact congrArg nerveMap (functor_ext_right _ ((Functor.const _).obj (Join.right 0)) (fun _ ↦ 0)
      (fun z ↦ congrArg Join.right (Subsingleton.elim (α := Fin 1) _ _)) fun _ ↦ rfl)
  have hhτ : h ≫ diagramBase F = nerveHomotopy (toPosition K 0) ≫ nerveMap γ :=
    hhp.trans (nerveHomotopy_whiskerRight (toPosition K 0) γ)
  have hh₁ : (ι₁ ≫ h) ≫ diagramBase F = SSet.const (nerveEquiv.symm (γ.obj T)) := by
    rw [Category.assoc, hhτ]
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ nerveMap γ) hτ).trans ?_)
    exact (const_comp _ _).trans (congrArg SSet.const (ComposableArrows.ext₀ rfl))
  obtain ⟨f, hf⟩ : ∃ f : nerve J ⟶ (fibre (diagramBase F) (nerveEquiv.symm (γ.obj T)) : SSet.{u}),
      f ≫ (fibre (diagramBase F) _).ι = ι₁ ≫ h :=
    ⟨Subcomplex.lift (ι₁ ≫ h) (range_le_fibre _ _ _ hh₁), Subcomplex.lift_ι _ _⟩
  have hV := areEquivalentMaps_terminalValue (hT := isTerminalRightZero K) hhτ hτ hhc hf hψ
    (ι₀_nerveHomotopy _) hh₀
  rw [← hf]
  -- a cone in a fibre is a colimit cone if its images in the other fibres are
  refine isColimitOver_of_isColimitCocone_comp hp (s := γ.obj T) (F := f) fun {t} φ G hG ↦ ?_
  have := fun c ↦ quasicategory_fibre (diagramBase F) c
  let φ' : (γ ⋙ (downFunctor.{u} n).op).obj (.right 0) ⟶ (downFunctor.{u} n).op.obj t :=
    (downFunctor.{u} n).op.map φ
  have hG' : AreEquivalentMaps (G ≫ (fibreValueIso F t.unop.shape).hom)
      ((fibreValueIso F (γ.obj T).unop.shape).hom ≫ F.map φ') :=
    areEquivalentMaps_of_isAssociatedFunctor (F := F)
      (show t.unop.shape ⟶ (γ.obj T).unop.shape from φ.unop) hG
  have hc (Z : SSet.{u}) (g : nerve J ⟶ Z) :
      ι₁ ≫ cylinder K ≫ g = SSet.const (g.app _ (rightVertex K 0 0)) :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ g) ι₁_cylinder).trans (const_comp _ _))
  refine isColimitCocone_iff_isColimitCylinder.2 ?_
  refine (isColimitCylinder_comp_iso_iff (fibreValueIso F t.unop.shape) ?_).1 ?_
  · exact (congrArg (ι₁ ≫ ·) (Category.assoc _ _ _)).trans (hc _ _)
  have h₂ := (IsColimitCylinder.comp_iff_of_equivalent (k := cylinder K) ι₁_cylinder
    (hV.postcomp (F.map φ'))).1 (hcol φ')
  exact (congrArg (IsColimitCylinder · _) (Category.assoc _ _ _)).mpr
    ((IsColimitCylinder.comp_iff_of_equivalent (hc _ f) hG').2
      ((congrArg (IsColimitCylinder · _) ((congrArg (cylinder K ≫ ·) (Category.assoc _ _ _)).trans
        (Category.assoc _ _ _).symm)).mp h₂))

end NerveCone

end InfinityCat
