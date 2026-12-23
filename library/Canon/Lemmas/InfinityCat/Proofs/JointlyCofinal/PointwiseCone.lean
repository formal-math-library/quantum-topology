import Canon.Bridge.Proofs.InfinityCat.JointlyCofinal.Components
import Canon.Lemmas.InfinityCat.Proofs.JointlyCofinal.BaseChangeCone

/-!
# Colimit cones of families, point by point

Let `q` be a coCartesian fibration over the nerve of a category `L` and `p` its base change along a
functor `g : B ⥤ L`.  A cone over `p` is a colimit cone if for every arrow `φ` out of its apex its
transport to the fibre of `q` over the image of the target of `φ` is one.  If `q` is symmetric
monoidal, it is enough to look at the transports to the points of this image.

## Main definitions

* `InfinityCat.IsCoCartesianTransport`: transports of diagrams to a fibre.

## Main results

* `InfinityCat.NerveCone.isColimitOver_of_transports`
* `InfinityCat.isColimitOver_of_points`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

noncomputable section

namespace InfinityCat

section Transport

variable {J D : Type u} [Category.{0} J] [Category.{0} D] {X : SSet.{u}} (p : X ⟶ nerve D)

/-- A diagram `e` in the fibre over `c` is a *transport* of the diagram `d` along a transformation
`τ` from its image in the base to `c`, if coCartesian arrows over `τ` lead from `d` to `e`. -/
def IsCoCartesianTransport {F : J ⥤ D} {c : D} (τ : F ⟶ (Functor.const J).obj c) (d : nerve J ⟶ X)
    (e : nerve J ⟶ (fibre p (nerveEquiv.symm c) : SSet.{u})) : Prop :=
  ∃ T : nerve J ⊗ Δ[1] ⟶ X, T ≫ p = nerveHomotopy τ ∧ ι₀ ≫ T = d ∧ ι₁ ≫ T = e ≫ (fibre p _).ι ∧
    ∀ k : (nerve J) _⦋0⦌,
      IsCoCartesianEdge p (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ T))

variable {p} {F : J ⥤ D} {b c : D} {d : nerve J ⟶ X}

/-- Transports exist. -/
theorem IsCoCartesianFibration.exists_isCoCartesianTransport (hp : IsCoCartesianFibration p)
    (τ : F ⟶ (Functor.const J).obj c) (hd : d ≫ p = nerveMap F) :
    ∃ e, IsCoCartesianTransport p τ d e := by
  obtain ⟨T, hT, h₀, hc⟩ := hp.exists_lift_nerveHomotopy τ d hd
  exact ⟨Subcomplex.lift (ι₁ ≫ T) (range_le_fibre p _ _ (by
    rw [Category.assoc, hT, ι₁_nerveHomotopy, nerveMap_const])), T, hT, h₀,
    (Subcomplex.lift_ι _ _).symm, hc⟩

/-- **A transport along `α` moved along `ρ`** is a transport along the composite. -/
theorem IsCoCartesianTransport.areNaturallyEquivalent (hp : IsCoCartesianFibration p) {ρ : b ⟶ c}
    {α : F ⟶ (Functor.const J).obj b} {τ : F ⟶ (Functor.const J).obj c}
    {e : nerve J ⟶ (fibre p (nerveEquiv.symm b) : SSet.{u})} (he : IsCoCartesianTransport p α d e)
    {e' : nerve J ⟶ (fibre p (nerveEquiv.symm c) : SSet.{u})}
    (he' : IsCoCartesianTransport p τ d e')
    (hτ : ∀ j, τ.app j = α.app j ≫ ρ)
    {G : (fibre p (nerveEquiv.symm b) : SSet.{u}) ⟶ fibre p (nerveEquiv.symm c)}
    (hG : IsAssociatedFunctor p (nerve.edgeMk ρ) G) : AreNaturallyEquivalent (e ≫ G) e' := by
  obtain ⟨H, hH, hH₀, hH₁, hHc⟩ := he
  obtain ⟨T, hT, hT₀, hT₁, hTc⟩ := he'
  refine hp.areNaturallyEquivalent_transport_square (η := τ) (β := 𝟙 _)
    (hβ := fst _ _ ≫ ι₁ ≫ T) (fun j ↦ (hτ j).symm.trans (Category.comp_id _).symm) hH hT ?_
    (hT₀.trans hH₀.symm) (by rw [ι₀_fst_assoc]) hHc hTc (fun k ↦ ?_) hH₁
    (by rw [ι₁_fst_assoc, hT₁]) hG
  · rw [Category.assoc, Category.assoc, hT, ι₁_nerveHomotopy, nerveHomotopy_id]
  · rw [← Category.assoc, lift_fst, const_comp]
    refine (congrArg (IsCoCartesianEdge p) ?_).mpr
      (Straightening.isCoCartesianEdge_degenerateEdge hp ((ι₁ ≫ T).app _ k))
    exact congrArg (fun φ : ⦋1⦌ ⟶ ⦋0⦌ ↦ X.map φ.op ((ι₁ ≫ T).app _ k)) (Subsingleton.elim _ _)

end Transport

namespace NerveCone

/-- The arrows of a cone to its apex. -/
def arrowsToApex {K A : Type u} [Category.{0} K] [Category.{0} A] (Γ : Join K (Fin 1) ⥤ A) :
    Γ ⟶ (Functor.const _).obj (Γ.obj (.right 0)) where
  app
    | .left a => Γ.map (Join.edge a 0)
    | .right j => Γ.map ((Join.inclRight K (Fin 1)).map (homOfLE (Subsingleton.elim j 0).le))
  naturality z z' f := by
    have h (z) (r r' : z ⟶ (.right 0 : Join K (Fin 1))) : Γ.map r = Γ.map r' :=
      congrArg Γ.map ((hom_right_subsingleton z 0).elim _ _)
    rcases z with a | j <;> rcases z' with a' | j' <;>
      exact (Γ.map_comp _ _).symm.trans ((h _ _ _).trans (Category.comp_id _).symm)

/-- The cocone of a cone ends at its apex. -/
theorem ι₁_cylinder_comp {K : Type u} [Category.{0} K] {Y : SSet.{u}}
    (M : nerve (Join K (Fin 1)) ⟶ Y) :
    ι₁ ≫ cylinder K ≫ M = SSet.const (M.app _ (rightVertex K 0 0)) := by
  rw [← Category.assoc, ι₁_cylinder, const_comp]

variable {B K L : Type u} [Category.{0} B] [Category.{0} K] [Category.{0} L] {V X : SSet.{u}}
  {q : V ⟶ nerve L} (hq : IsCoCartesianFibration q) {g : B ⥤ L} {top : X ⟶ V} {p : X ⟶ nerve B}
  (sq : IsPullback top p q (nerveMap g)) {γ : Join K (Fin 1) ⥤ B}

include hq sq

/-- **A cone over a base change is a colimit cone** if its transports to the fibres are. -/
theorem isColimitOver_of_transports {F : nerve (Join K (Fin 1)) ⟶ X} (hF : F ≫ p = nerveMap γ)
    (h : ∀ {b : B} (φ : γ.obj (.right 0) ⟶ b),
      ∃ F₁ : nerve (Join K (Fin 1)) ⟶ (fibre q (nerveEquiv.symm (g.obj b)) : SSet.{u}),
        IsCoCartesianTransport q (arrowsToApex (γ ⋙ g) ≫ (Functor.const _).map (g.map φ))
            (F ≫ top) F₁ ∧
          IsColimitCocone (cylinder K ≫ F₁) (F₁.app _ (rightVertex K 0 0))) :
    IsColimitOver p F := by
  have hp : IsCoCartesianFibration p := hq.of_isPullback sq
  have := hq.1
  have := hp.1
  have : ∀ b : L, Quasicategory (fibre q (nerveEquiv.symm b) : SSet.{u}) :=
    fun _ ↦ quasicategory_fibre _ _
  have : ∀ b : B, Quasicategory (fibre p (nerveEquiv.symm b) : SSet.{u}) :=
    fun _ ↦ quasicategory_fibre _ _
  -- the transport to the apex
  obtain ⟨H, hHp, hH₀, hH⟩ := hp.exists_transport_homotopy F (toApex γ)
    (by rw [hF]; exact atEnd_zero_leftHomotopy _)
  obtain ⟨F', hF'⟩ : ∃ F' : nerve (Join K (Fin 1)) ⟶
      (fibre p (nerveEquiv.symm (γ.obj (.right 0))) : SSet.{u}), F' ≫ (fibre p _).ι = atEnd 1 H :=
    ⟨Subcomplex.lift (atEnd 1 H) (range_le_fibre p _ _
      ((Category.assoc _ _ _).trans ((congrArg _ hHp).trans (atEnd_one_toApex γ)))),
      Subcomplex.lift_ι _ _⟩
  refine Eq.mp (congrArg (IsColimitOver p) hH₀) (isColimitOver_of_toApex hp γ hH hHp ?_)
  rw [← hF']
  refine isColimitOver_of_isColimitCocone_comp hp fun {t} φ G hG ↦ ?_
  -- the fibres are those of `q`
  have hfib : ∀ b : B, ∃ E : (fibre p (nerveEquiv.symm b) : SSet.{u}) ≅
      (fibre q (nerveEquiv.symm (g.obj b)) : SSet.{u}),
      E.hom ≫ (fibre q _).ι = (fibre p _).ι ≫ top := fun b ↦
    SectionKan.exists_fibreIso sq (nerveMap_app_mk₀ g b)
  choose E hE using hfib
  obtain ⟨F₁, hF₁, hcol⟩ := h φ
  obtain ⟨R, hR⟩ := hq.exists_isAssociatedFunctor (nerve.edgeMk (g.map φ))
  have hα : IsCoCartesianTransport q (c := g.obj (γ.obj (.right 0))) (arrowsToApex (γ ⋙ g))
      (F ≫ top) (F' ≫ (E _).hom) := by
    refine ⟨lift (snd _ _) (fst _ _) ≫ H ≫ top, ?_, congrArg (· ≫ top) hH₀, ?_, fun k ↦ ?_⟩
    · rw [Category.assoc, Category.assoc, sq.w, ← Category.assoc H, hHp, toApex, leftHomotopy,
        Category.assoc, ← nerveHomotopy_whiskerRight, ← Category.assoc, comp_lift, lift_snd,
        lift_fst, lift_fst_snd, Category.id_comp]
      refine nerveHomotopy_congr rfl ?_ fun z ↦ ?_
      · refine (congrArg (· ⋙ γ ⋙ g) (functor_ext_right _ ((Functor.const _).obj (Join.right 0))
          (fun _ ↦ 0) (fun z ↦ congrArg Join.right (Subsingleton.elim (α := Fin 1) _ _))
          fun _ ↦ rfl)).trans ?_
        exact CategoryTheory.Functor.hext (fun _ ↦ rfl) fun _ _ _ ↦
          heq_of_eq ((γ ⋙ g).map_id _)
      · rcases z with a | j
        · rfl
        · obtain rfl : j = 0 := Subsingleton.elim _ _
          exact heq_of_eq (congrArg (γ ⋙ g).map ((hom_right_subsingleton _ 0).elim _ _))
    · rw [Category.assoc, hE, ← Category.assoc F', hF']
      rfl
    · rw [← Category.assoc, ← Category.assoc, SSet.yonedaEquiv_comp, comp_lift, lift_snd, lift_fst]
      exact (Straightening.isCoCartesianEdge_app_iff_of_isPullback hq sq _).2 (hH k)
  have hGR : AreNaturallyEquivalent (G ≫ (E t).hom) ((E _).hom ≫ R) := by
    have h₁ := (hG.areNaturallyEquivalent hp rfl (IsAssociatedFunctor.of_isPullback_named sq
      (nerve.edgeMk φ) (nerve.edgeMk (g.map φ)) (nerveMap_app_mk₁ g φ) (nerveMap_app_mk₀ g _)
      (nerveMap_app_mk₀ g t) (hE _) (hE t) hR)).comp_right (E t).hom
    simpa only [Category.assoc, Iso.inv_hom_id, Category.comp_id] using h₁
  have hFR : AreNaturallyEquivalent (F' ≫ G ≫ (E t).hom) F₁ := (hGR.comp_left F').trans
    (by simpa only [Category.assoc] using hα.areNaturallyEquivalent hq hF₁ (fun _ ↦ rfl) hR)
  rw [isColimitCocone_iff_isColimitCylinder, Category.assoc]
  refine (isColimitCylinder_comp_iso_iff (E t) (ι₁_cylinder_comp (F' ≫ G))).1 ?_
  exact (IsColimitCylinder.comp_iff_of_equivalent (k := cylinder K) (z := rightVertex K 0 0)
    ι₁_cylinder hFR.areEquivalentMaps).2 (isColimitCocone_iff_isColimitCylinder.1 hcol)

end NerveCone

variable {B K : Type u} [Category.{0} B] [Category.{0} K] {V X : SSet.{u}} {q : V ⟶ NFin.{u}}
  [hq : IsSymmetricMonoidal q] {g : B ⥤ FinPtd.{u}} {top : X ⟶ V} {p : X ⟶ nerve B}
  (sq : IsPullback top p q (nerveMap g : nerve B ⟶ NFin.{u})) {γ : Join K (Fin 1) ⥤ B}

open NerveCone

include hq sq

/-- **A cone of families is a colimit cone** if its transports to all points are. -/
theorem isColimitOver_of_points {F : nerve (Join K (Fin 1)) ⟶ X} (hF : F ≫ p = nerveMap γ)
    (h : ∀ {b : B} (φ : γ.obj (.right 0) ⟶ b) (i : Fin (g.obj b).card),
      ∃ F₁ : nerve (Join K (Fin 1)) ⟶ (fibre q (NFin.pt 1) : SSet.{u}),
        IsCoCartesianTransport q (c := FinPtd.of 1) (arrowsToApex (γ ⋙ g) ≫
          (Functor.const _).map (g.map φ ≫ FinPtd.rho _ i)) (F ≫ top) F₁ ∧
          IsColimitCocone (cylinder K ≫ F₁) (F₁.app _ (rightVertex K 0 0))) :
    IsColimitOver p F := by
  have hc := hq.isCoCartesianFibration
  have := hc.1
  have : ∀ v, Quasicategory (fibre q v : SSet.{u}) := fun _ ↦ quasicategory_fibre _ _
  refine isColimitOver_of_transports hc sq hF fun {b} φ ↦ ?_
  obtain ⟨F₁, hF₁⟩ := hc.exists_isCoCartesianTransport (d := F ≫ top)
    (arrowsToApex (γ ⋙ g) ≫ (Functor.const _).map (g.map φ))
    ((Category.assoc _ _ _).trans ((congrArg (F ≫ ·) sq.w).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ nerveMap g) hF))))
  refine ⟨F₁, hF₁, isColimitCocone_iff_isColimitCylinder.2 ?_⟩
  obtain ⟨S, hS, hSe⟩ := hq.segal (g.obj b).card
  refine (isColimitCylinder_iff_components
    ((isEquivalence_iff_isCategoricalEquivalence _).1 hSe) (ι₁_cylinder_comp F₁)).2 fun i ↦ ?_
  obtain ⟨F₂, hF₂, hcol⟩ := h φ i
  have he : AreNaturallyEquivalent (Y := (fibre q (NFin.pt 1) : SSet.{u})) (F₁ ≫ S i) F₂ :=
    hF₁.areNaturallyEquivalent hc hF₂ (fun _ ↦ (Category.assoc _ _ _).symm) (hS i)
  exact (IsColimitCylinder.comp_iff_of_equivalent (k := cylinder K) (z := rightVertex K 0 0)
    ι₁_cylinder he.areEquivalentMaps).2 (isColimitCocone_iff_isColimitCylinder.1 hcol)

end InfinityCat
