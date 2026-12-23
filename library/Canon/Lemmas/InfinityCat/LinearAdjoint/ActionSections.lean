import Canon.Lemmas.InfinityCat.LinearAdjoint.MateComparison
import Canon.Lemmas.InfinityCat.LinearFibreAdjoint
import Canon.Lemmas.InfinityCat.TwoCellsEquivalence

/-!
# Families of pairs and of their values

In an infinity-category `r : M ⟶ A` tensored over `p : A ⟶ N(Δᵒᵖ)` the pairs of the objects of the
underlying infinity-category of `A` and a fixed `m` form a functor to the fibre over `[1]`, and
the values of the coCartesian transports of these pairs are the values of an action functor at
`m`.  A linear functor commutes with the transports through invertible 2-cells, compatibly with
the coCartesian edges.

## Main results

* `InfinityCat.IsCoCartesianFibration.exists_fibreMap_comparison`: the compatibility of maps
  that keep coCartesian edges with transports.
* `InfinityCat.IsLeftTensored.exists_transports`: the two transports from the fibre over `[1]`.
* `InfinityCat.exists_actionSection`: the family of pairs.
-/

universe v u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open SSet.Truncated (HomotopyCategory)
open InfinityCat.MapEdge (component)
open InfinityCat.HomotopyAction CategoryTheory.SegalAction

namespace InfinityCat

open TwoCells

attribute [local instance] TwoCells.homCategoryQCat

section

variable {D : Type u} [Category.{v} D] {X Y : SSet.{max u v}} {p : X ⟶ nerve D} {q : Y ⟶ nerve D}

/-- A map over the nerve that keeps coCartesian edges joins two coCartesian transports by an
invertible transformation that carries their edges into each other. -/
theorem IsCoCartesianFibration.exists_fibreMap_comparison (hq : IsCoCartesianFibration q)
    (F : X ⟶ Y) (hF : F ≫ q = p)
    (hFc : ∀ e : X _⦋1⦌, IsCoCartesianEdge p e → IsCoCartesianEdge q (F.app _ e))
    {s t : (nerve D) _⦋0⦌} (f : Edge s t) {G : (fibre p s : SSet.{max u v}) ⟶ fibre p t}
    {h : (fibre p s : SSet.{max u v}) ⊗ Δ[1] ⟶ X} (hh : IsCoCartesianTransformation p f.edge h)
    (h₀ : ι₀ ≫ h = (fibre p s).ι) (h₁ : ι₁ ≫ h = G ≫ (fibre p t).ι)
    {G' : (fibre q s : SSet.{max u v}) ⟶ fibre q t}
    {h' : (fibre q s : SSet.{max u v}) ⊗ Δ[1] ⟶ Y} (hh' : IsCoCartesianTransformation q f.edge h')
    (h₀' : ι₀ ≫ h' = (fibre q s).ι) (h₁' : ι₁ ≫ h' = G' ≫ (fibre q t).ι) :
    ∃ (m : (fibre p s : SSet.{max u v}) ⊗ Δ[1] ⟶ fibre q t) (m₀ : ι₀ ≫ m = fibreMap F hF s ≫ G')
      (m₁ : ι₁ ≫ m = G ≫ fibreMap F hF t), IsInvertibleTransformation m ∧
      ∀ k, HomotopyCategory.homMk (component h' h₀' h₁' ((fibreMap F hF s).app _ k)).toTruncated ≫
          (toBaseHo (fibre q t).ι).map (HomotopyCategory.homMk (component m m₀ m₁ k).toTruncated) =
        (toBaseHo F).map (HomotopyCategory.homMk (component h h₀ h₁ k).toTruncated) := by
  have hFι : ∀ v, fibreMap F hF v ≫ (fibre q v).ι = (fibre p v).ι ≫ F := fun v =>
    Subcomplex.lift_ι _ _
  obtain ⟨m, m₀, m₁, hm, hrel⟩ := hq.exists_transport_comparison f
    (h := fibreMap F hF s ▷ Δ[1] ≫ h') (h' := h ≫ F)
    ⟨by rw [Category.assoc, hh'.1, whiskerRight_snd_assoc], fun k => by
      rw [lift_whiskerRight_assoc, const_comp]
      exact hh'.2 _⟩
    ⟨by rw [Category.assoc, hF, hh.1], fun k => by
      rw [← Category.assoc, SSet.yonedaEquiv_comp]
      exact hFc _ (hh.2 k)⟩
    (by rw [ι₀_comp_assoc, h₀', hFι, ← Category.assoc ι₀, h₀])
    (g := fibreMap F hF s ≫ G') (g' := G ≫ fibreMap F hF t)
    (by rw [ι₁_comp_assoc, h₁', Category.assoc])
    (by rw [← Category.assoc, h₁, Category.assoc, Category.assoc, hFι])
  refine ⟨m, m₀, m₁, hm, fun k => ?_⟩
  have hk : (ι₀ ≫ fibreMap F hF s ▷ Δ[1] ≫ h').app _ k = F.app _ k.1 :=
    ConcreteCategory.congr_hom (congrArg (fun φ : (fibre p s : SSet.{max u v}) ⟶ Y => φ.app _)
      (show ι₀ ≫ fibreMap F hF s ▷ Δ[1] ≫ h' = (fibre p s).ι ≫ F by
        rw [ι₀_comp_assoc, h₀', hFι])) k
  let a := component h' h₀' h₁' ((fibreMap F hF s).app _ k)
  let a' := (component h h₀ h₁ k).map F
  let d := (component m m₀ m₁ k).map (fibre q t).ι
  have key := hrel k (Edge.mk a.edge (a.src_eq.trans hk.symm) a.tgt_eq)
    (Edge.mk a'.edge (a'.src_eq.trans hk.symm) a'.tgt_eq)
    (Edge.mk d.edge d.src_eq d.tgt_eq) ?_ ?_ rfl
  · have key₂ := HoCat.square_congr (c := Edge.id _) (a' := a) (b' := d) (c' := Edge.id _)
      (d' := a') (key.trans ((Category.id_comp _).symm.trans
        (congrArg (· ≫ _) (HomotopyCategory.homMk_id _).symm))) rfl rfl
      (congrArg (Y.σ 0) hk) rfl
    exact key₂.trans
      ((congrArg (· ≫ _) (HomotopyCategory.homMk_id _)).trans (Category.id_comp _))
  · rw [lift_whiskerRight_assoc, const_comp]
    rfl
  · exact (SSet.yonedaEquiv_comp _ _).symm.trans
      (congrArg SSet.yonedaEquiv (Category.assoc _ _ _))

end

variable {A M : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {r : M ⟶ A}
  [InnerFibration p] [InnerFibration (r ≫ p)]

/-- The pairs of the objects of the underlying infinity-category of `A` and a fixed `m`: a family
over the identity whose transport along the last vertex is constant and whose transport along the
other vertex is the value of an action functor at `m`. -/
theorem exists_actionSection
    {T D : fibreQCatAt (r ≫ p) (NDelta.pt fun _ : Fin 1 => ⦋1⦌) ⟶
      fibreQCatAt (r ≫ p) (NDelta.pt fun _ : Fin 1 => ⦋0⦌)}
    (hTe : IsEquivalence (lift (fibreMap r rfl (NDelta.pt fun _ : Fin 1 => ⦋1⦌)) T.hom))
    (hT' : IsAssociatedFunctor (r ≫ p) (NDelta.edgeOf (SimplexCategory.δ (0 : Fin 2))) T.hom)
    (hD : IsAssociatedFunctor (r ≫ p) (NDelta.edgeOf (SimplexCategory.δ (1 : Fin 2))) D.hom)
    (m : (fibre (r ≫ p) (NDelta.pt fun _ : Fin 1 => ⦋0⦌) : SSet.{u}) _⦋0⦌) :
    ∃ (σ : fibreQCatAt p (NDelta.pt fun _ : Fin 1 => ⦋1⦌) ⟶
        fibreQCatAt (r ≫ p) (NDelta.pt fun _ : Fin 1 => ⦋1⦌))
      (_ : σ ≫ ObjectProperty.homMk (fibreMap r rfl _) ≅ 𝟙 _)
      (_ : σ ≫ T ≅ ObjectProperty.homMk (SSet.const m)), ∃ S, IsActionFunctor p r S ∧
        σ.hom ≫ D.hom = lift (𝟙 _) (SSet.const m) ≫ S := by
  let A₁ := fibreQCatAt p (NDelta.pt fun _ : Fin 1 => ⦋1⦌)
  let Q₀ := fibreQCatAt (r ≫ p) (NDelta.pt fun _ : Fin 1 => ⦋0⦌)
  let Φ : fibreQCatAt (r ≫ p) (NDelta.pt fun _ : Fin 1 => ⦋1⦌) ⟶ timesQCat A₁ Q₀ :=
    ObjectProperty.homMk (lift (fibreMap r rfl _) T.hom)
  obtain ⟨Ψ, -, -, ⟨η⟩, ⟨ε⟩⟩ := exists_adjoints_of_isEquivalence (Φ := Φ) hTe
  let π₁ : timesQCat A₁ Q₀ ⟶ A₁ := ObjectProperty.homMk (fst A₁.obj Q₀.obj)
  let π₂ : timesQCat A₁ Q₀ ⟶ Q₀ := ObjectProperty.homMk (snd A₁.obj Q₀.obj)
  let s := sliceMap A₁ (E := Q₀) m
  let back : (s ≫ Ψ) ≫ Φ ≅ s := Bicategory.associator s Ψ Φ ≪≫
    Bicategory.whiskerLeftIso s ε ≪≫ Bicategory.rightUnitor s
  have h₁ : (s ≫ Ψ) ≫ ObjectProperty.homMk (fibreMap r rfl _) = ((s ≫ Ψ) ≫ Φ) ≫ π₁ :=
    ObjectProperty.hom_ext _ ((congrArg ((s ≫ Ψ).hom ≫ ·) (lift_fst _ T.hom).symm).trans
      (Category.assoc _ _ _).symm)
  have h₂ : (s ≫ Ψ) ≫ T = ((s ≫ Ψ) ≫ Φ) ≫ π₂ :=
    ObjectProperty.hom_ext _ ((congrArg ((s ≫ Ψ).hom ≫ ·)
      (lift_snd (fibreMap r rfl _) T.hom).symm).trans (Category.assoc _ _ _).symm)
  have s₁ : s ≫ π₁ = 𝟙 A₁ := ObjectProperty.hom_ext _ (lift_fst _ _)
  have s₂ : s ≫ π₂ = ObjectProperty.homMk (SSet.const m) :=
    ObjectProperty.hom_ext _ (lift_snd _ _)
  let i := eqToIso h₁ ≪≫ Bicategory.whiskerRightIso back π₁ ≪≫ eqToIso s₁
  let j := eqToIso h₂ ≪≫ Bicategory.whiskerRightIso back π₂ ≪≫ eqToIso s₂
  refine ⟨s ≫ Ψ, i, j, Ψ.hom ≫ D.hom,
    ⟨T.hom, D.hom, hT', hD, ?_⟩, Category.assoc _ _ _⟩
  let e : D ≅ Φ ≫ Ψ ≫ D := (Bicategory.leftUnitor D).symm ≪≫
    Bicategory.whiskerRightIso η D ≪≫ Bicategory.associator Φ Ψ D
  obtain ⟨h, h₀, h₁', hh⟩ := exists_twoCell_eq e.hom
  have : IsIso (twoCell h h₀ h₁') := hh ▸ e.isIso_hom
  exact ⟨h, h₀, h₁', isInvertibleTransformation_of_isIso_twoCell h h₀ h₁'⟩

omit [InnerFibration p] in
/-- A left-tensored infinity-category has transports along both vertices of `[1]`, the one along
the last vertex giving Segal's equivalence. -/
theorem IsLeftTensored.exists_transports (hM : IsLeftTensored p r) :
    ∃ (T D : fibreQCatAt (r ≫ p) (NDelta.pt fun _ : Fin 1 => ⦋1⦌) ⟶
        fibreQCatAt (r ≫ p) (NDelta.pt fun _ : Fin 1 => ⦋0⦌))
      (H K : (fibre (r ≫ p) (NDelta.pt fun _ : Fin 1 => ⦋1⦌) : SSet.{u}) ⊗ Δ[1] ⟶ M),
      IsEquivalence (lift (fibreMap r rfl (NDelta.pt fun _ : Fin 1 => ⦋1⦌)) T.hom) ∧
      (IsCoCartesianTransformation (r ≫ p)
          (NDelta.edgeOf.{u} (SimplexCategory.δ (0 : Fin 2))).edge H ∧
        ι₀ ≫ H = (fibre (r ≫ p) _).ι ∧ ι₁ ≫ H = T.hom ≫ (fibre (r ≫ p) _).ι) ∧
      IsCoCartesianTransformation (r ≫ p)
          (NDelta.edgeOf.{u} (SimplexCategory.δ (1 : Fin 2))).edge K ∧
        ι₀ ≫ K = (fibre (r ≫ p) _).ι ∧ ι₁ ≫ K = D.hom ≫ (fibre (r ≫ p) _).ι := by
  obtain ⟨T, ⟨H, hH, H₀, H₁⟩, hTe⟩ := hM.segal 1
  obtain ⟨D, K, hK, K₀, K₁⟩ := hM.isCoCartesianFibration.exists_isAssociatedFunctor
    (NDelta.edgeOf.{u} (SimplexCategory.δ (1 : Fin 2)))
  have e : (NDelta.lastVertexEdge.{u} 1).edge =
      (NDelta.edgeOf.{u} (SimplexCategory.δ (0 : Fin 2))).edge :=
    congrArg (fun g => (NDelta.edgeOf.{u} g).edge)
      (show SimplexCategory.const ⦋0⦌ ⦋1⦌ (Fin.last 1) = SimplexCategory.δ (0 : Fin 2) by decide)
  exact ⟨ObjectProperty.homMk T, ObjectProperty.homMk D, H, K, hTe, ⟨e ▸ hH, H₀, H₁⟩, hK, K₀, K₁⟩

end InfinityCat
