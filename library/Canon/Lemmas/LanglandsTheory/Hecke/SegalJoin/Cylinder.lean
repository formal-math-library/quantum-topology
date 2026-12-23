import Canon.Lemmas.LanglandsTheory.Hecke.SegalJoin.PointPairs
import Canon.Lemmas.LanglandsTheory.Hecke.SegalJoin.SquareFunctor

/-!
# The comparison of a square of operations with the fibre product

Transports of objects along a map of operations come with paths whose chains of objects are the
maps to the images.  Along a commuting square of operations any cylinder between composites of
such paths has as its chains the isomorphism of the two transports, so with the two projections it
gives the map from the points over the first operation to the fibre product by paths of those over
the middle ones.  This map is a pointwise equivalence when the square is a pullback of objects
over reduced algebras.

See more: Gaitsgory and Rozenblyum, *A study in derived algebraic geometry* I.3, 2.2.

## Main results

* `LanglandsTheory.Hecke.exists_transportPath`: paths of transports with their chains.
* `LanglandsTheory.Hecke.vertical_of_triangle`: chains of composite paths.
* `LanglandsTheory.Hecke.exists_fibreProduct_of_cylinder`: the map to the fibre product of a
  cylinder is a pointwise equivalence.
-/

universe u v

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat DerivedGeometry LanglandsSpectral
open DerivedGeometry.ClassicalPrestack (deRhamMap deRhamPoints fiberProduct fiberProductFst
  fiberProductSnd pointsMap)

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LanglandsTheory.Hecke

section Conjugate

variable {k : Type u} [CommRing k] {X X' U U' V V' : Prestack k}

/-- Isomorphic cospans have isomorphic fibre products by paths, compatibly with the projections
and the paths. -/
theorem exists_fibreProduct_conj {f : X ⟶ V} {g : U ⟶ V} {f' : X' ⟶ V'} {g' : U' ⟶ V'}
    (a : X ⟶ X') (b : U ⟶ U') (c : V ⟶ V') (hf : a ≫ f' = f ≫ c) (hg : b ≫ g' = g ≫ c) :
    ∃ M : Prestack.fibreProduct f g ⟶ Prestack.fibreProduct f' g',
      M ≫ Prestack.fibreProduct.fst f' g' = Prestack.fibreProduct.fst f g ≫ a ∧
      M ≫ Prestack.fibreProduct.snd f' g' = Prestack.fibreProduct.snd f g ≫ b ∧
      Prestack.Hom.points M ▷ Δ[1] ≫ InfinityCat.pathFibreProduct.homotopy f'.hom g'.hom =
        InfinityCat.pathFibreProduct.homotopy f.hom g.hom ≫ Prestack.Hom.points c := by
  have h₀ : ι₀ ≫ InfinityCat.pathFibreProduct.homotopy f.hom g.hom ≫ Prestack.Hom.points c =
      ((Prestack.fibreProduct.fst f g).hom ≫ a.hom).left ≫ f'.hom.left := by
    rw [← Category.assoc, InfinityCat.pathFibreProduct.ι₀_homotopy]
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (congrArg (fun m => Prestack.Hom.points m) hf).symm).trans (Category.assoc _ _ _).symm)
  have h₁ : ι₁ ≫ InfinityCat.pathFibreProduct.homotopy f.hom g.hom ≫ Prestack.Hom.points c =
      ((Prestack.fibreProduct.snd f g).hom ≫ b.hom).left ≫ g'.hom.left := by
    rw [← Category.assoc, InfinityCat.pathFibreProduct.ι₁_homotopy]
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (congrArg (fun m => Prestack.Hom.points m) hg).symm).trans (Category.assoc _ _ _).symm)
  have hv : (InfinityCat.pathFibreProduct.homotopy f.hom g.hom ≫ Prestack.Hom.points c) ≫
      V'.proj = fst _ _ ≫ (Prestack.fibreProduct f g).proj := by
    rw [Category.assoc, Prestack.Hom.points_proj]
    exact Prestack.fibreProduct.homotopy_proj f g
  exact ⟨ObjectProperty.homMk (InfinityCat.pathFibreProduct.ofPath
      ((Prestack.fibreProduct.fst f g).hom ≫ a.hom) ((Prestack.fibreProduct.snd f g).hom ≫ b.hom)
      _ hv h₀ h₁),
    ObjectProperty.hom_ext _ (InfinityCat.pathFibreProduct.ofPath_fst _ _ _ hv h₀ h₁),
    ObjectProperty.hom_ext _ (InfinityCat.pathFibreProduct.ofPath_snd _ _ _ hv h₀ h₁),
    InfinityCat.pathFibreProduct.ofPath_homotopy _ _ _ hv h₀ h₁⟩

/-- Maps to a fibre product by paths agree when their projections and paths do. -/
theorem fibreProduct_points_hom_ext {f : X ⟶ V} {g : U ⟶ V} {T : Prestack k}
    {φ ψ : T ⟶ Prestack.fibreProduct f g}
    (h₁ : φ ≫ Prestack.fibreProduct.fst f g = ψ ≫ Prestack.fibreProduct.fst f g)
    (h₂ : φ ≫ Prestack.fibreProduct.snd f g = ψ ≫ Prestack.fibreProduct.snd f g)
    (h₃ : Prestack.Hom.points φ ▷ Δ[1] ≫ InfinityCat.pathFibreProduct.homotopy f.hom g.hom =
      Prestack.Hom.points ψ ▷ Δ[1] ≫ InfinityCat.pathFibreProduct.homotopy f.hom g.hom) :
    φ = ψ := by
  refine ObjectProperty.hom_ext _ (Over.OverMorphism.ext (Prestack.fibreProduct.hom_ext_left
    (congrArg (fun m => Prestack.Hom.points m) h₁) (congrArg (fun m => Prestack.Hom.points m) h₂)
    (SSet.VerticalPath.hom_ext _ ?_)))
  simp only [comp_whiskerRight, Category.assoc] at h₃ ⊢
  exact h₃

/-- Isomorphisms of cospans give pointwise equivalences of fibre products by paths. -/
theorem exists_fibreProduct_conjIso {f : X ⟶ V} {g : U ⟶ V} {f' : X' ⟶ V'} {g' : U' ⟶ V'}
    (a : X ≅ X') (b : U ≅ U') (c : V ≅ V') (hf : a.hom ≫ f' = f ≫ c.hom)
    (hg : b.hom ≫ g' = g ≫ c.hom) :
    ∃ M : Prestack.fibreProduct f g ⟶ Prestack.fibreProduct f' g',
      M ≫ Prestack.fibreProduct.fst f' g' = Prestack.fibreProduct.fst f g ≫ a.hom ∧
      M ≫ Prestack.fibreProduct.snd f' g' = Prestack.fibreProduct.snd f g ≫ b.hom ∧
      Prestack.Hom.points M ▷ Δ[1] ≫ InfinityCat.pathFibreProduct.homotopy f'.hom g'.hom =
        InfinityCat.pathFibreProduct.homotopy f.hom g.hom ≫ Prestack.Hom.points c.hom ∧
      Prestack.IsPointwiseEquivalence M := by
  obtain ⟨M, hM₁, hM₂, hM₃⟩ := exists_fibreProduct_conj a.hom b.hom c.hom hf hg
  obtain ⟨N, hN₁, hN₂, hN₃⟩ := exists_fibreProduct_conj (f := f') (g := g') (f' := f) (g' := g)
    a.inv b.inv c.inv ((Iso.inv_comp_eq a).2 (by rw [← Category.assoc, hf]; simp))
    ((Iso.inv_comp_eq b).2 (by rw [← Category.assoc, hg]; simp))
  have hMN : M ≫ N = 𝟙 _ := by
    refine fibreProduct_points_hom_ext ?_ ?_ ?_
    · rw [Category.assoc, hN₁, reassoc_of% hM₁, a.hom_inv_id, Category.comp_id, Category.id_comp]
    · rw [Category.assoc, hN₂, reassoc_of% hM₂, b.hom_inv_id, Category.comp_id, Category.id_comp]
    · refine (congrArg (· ≫ _) (comp_whiskerRight (Prestack.Hom.points M) (Prestack.Hom.points N)
        _)).trans ((Category.assoc _ _ _).trans ?_)
      rw [hN₃, reassoc_of% hM₃]
      refine (congrArg (fun m => _ ≫ Prestack.Hom.points m) c.hom_inv_id).trans
        ((Category.comp_id _).trans ?_)
      exact (Category.id_comp _).symm.trans
        (congrArg (· ≫ _) (id_whiskerRight _ _).symm)
  have hNM : N ≫ M = 𝟙 _ := by
    refine fibreProduct_points_hom_ext ?_ ?_ ?_
    · rw [Category.assoc, hM₁, reassoc_of% hN₁, a.inv_hom_id, Category.comp_id, Category.id_comp]
    · rw [Category.assoc, hM₂, reassoc_of% hN₂, b.inv_hom_id, Category.comp_id, Category.id_comp]
    · refine (congrArg (· ≫ _) (comp_whiskerRight (Prestack.Hom.points N) (Prestack.Hom.points M)
        _)).trans ((Category.assoc _ _ _).trans ?_)
      rw [hM₃, reassoc_of% hN₃]
      refine (congrArg (fun m => _ ≫ Prestack.Hom.points m) c.inv_hom_id).trans
        ((Category.comp_id _).trans ?_)
      exact (Category.id_comp _).symm.trans
        (congrArg (· ≫ _) (id_whiskerRight _ _).symm)
  have : IsIso (Prestack.Hom.points M) :=
    ⟨Prestack.Hom.points N, congrArg (fun m => Prestack.Hom.points m) hMN,
      congrArg (fun m => Prestack.Hom.points m) hNM⟩
  exact ⟨M, hM₁, hM₂, hM₃, Prestack.isPointwiseEquivalence_of_rlp fun _ _ _ _ => inferInstance⟩

end Conjugate

variable {k : Type u} [CommRing k] {O : Type (u + 1)} [Category.{0} O] {π : O ⥤ FinPtd.{u + 1}}
  {C : Type (u + 1)} [Category.{u} C] {p : C ⥤ Operation π × CommAlgCat.{u} k}
  (hlift : ∀ (a : C) {d : Operation π × CommAlgCat.{u} k} (f : p.obj a ⟶ d),
    ∃ (b : C) (φ : a ⟶ b), p.IsHomLift f φ)
  (hfac : ∀ {a b c : C} (φ : a ⟶ b) (g : a ⟶ c) (w : p.obj b ⟶ p.obj c),
    p.map φ ≫ w = p.map g → ∃! χ : b ⟶ c, p.map χ = w ∧ φ ≫ χ = g)
  {W : SSet.{u + 1}} {ω : W ⟶ nerve (Operation π)} {a : W ⟶ animatedAlgebras k}
  {c : W ⟶ nerve C}
  (hc : IsPullback c (lift ω a)
    (lift (smallNerveMap (p ⋙ CategoryTheory.Prod.fst _ _))
      (nerveMap (p ⋙ CategoryTheory.Prod.snd _ _)))
    (nerve (Operation π) ◁ animatedAlgebras.reducedPiZero k))
  (hW : SSet.leftFibrations (lift ω a))

/-- The map of prestacks of points of a transport. -/
abbrev transportPoints {ρ σ : Operation π} (f : ρ ⟶ σ) :
    operationPrestack ω a hW ρ ⟶ operationPrestack ω a hW σ :=
  (operationFibreIso hlift hfac hc hW ρ).inv ≫
    deRhamMap (operationTransport p hlift hfac f) ≫
      (operationFibreIso hlift hfac hc hW σ).hom

/-- The points over an operation, seen as points of the space. -/
abbrev pointIncl (ρ : Operation π) : (operationPrestack ω a hW ρ).points ⟶ W :=
  pullback.snd _ _

/-- The object under a point over an operation. -/
theorem exists_pointObject {ρ : Operation π} (z : (operationPrestack ω a hW ρ).points _⦋0⦌) :
    ∃ x : OperationObjects p ρ,
      c.app _ ((pointIncl hW ρ).app _ z) = nerveEquiv.symm x.1 ∧
        ((deRhamPoints (operationFibre p hlift hfac ρ)).app _
          ((Prestack.Hom.points (operationFibreIso hlift hfac hc hW ρ).inv).app _ z)) =
          nerveEquiv.symm x := by
  let w := (deRhamPoints (operationFibre p hlift hfac ρ)).app _
    ((Prestack.Hom.points (operationFibreIso hlift hfac hc hW ρ).inv).app _ z)
  refine ⟨nerveEquiv w, ?_, (nerveEquiv.symm_apply_apply w).symm⟩
  have e := congrArg (fun m => m.app (op ⦋0⦌)
    ((Prestack.Hom.points (operationFibreIso hlift hfac hc hW ρ).inv).app _ z))
    (operationFibreIso_hom_chains hlift @hfac hc hW ρ)
  have e' : (Prestack.Hom.points (operationFibreIso hlift hfac hc hW ρ).hom).app _
      ((Prestack.Hom.points (operationFibreIso hlift hfac hc hW ρ).inv).app _ z) = z :=
    congrArg (fun m => (Prestack.Hom.points m).app (op ⦋0⦌) z)
      (operationFibreIso hlift hfac hc hW ρ).inv_hom_id
  refine ((congrArg (fun z' => c.app _ ((pointIncl hW ρ).app _ z')) e'.symm).trans e).trans ?_
  exact ComposableArrows.ext₀ rfl

include hc hW in
/-- **Transport lifts a map of operations with known chains**: the chains of the paths are the
maps to the images. -/
theorem exists_transportPath {ρ σ : Operation π} (f : ρ ⟶ σ) :
    ∃ L : operationPoints ω ρ ⊗ (Δ[1] : SSet.{u + 1}) ⟶ W,
      L ≫ ω = snd _ _ ≫ SSet.yonedaEquiv.symm (nerve.edgeMk f).edge ∧
        L ≫ a = fst _ _ ≫ operationPoints.base ω a ρ ∧ ι₀ ≫ L = pullback.snd _ _ ∧
          ι₁ ≫ L = Prestack.Hom.points (transportPoints hlift hfac hc hW f) ≫ pullback.snd _ _ ∧
            L ≫ c = Prestack.Hom.points (operationFibreIso hlift hfac hc hW ρ).inv ▷ Δ[1] ≫
              transportPath hlift hfac f := by
  obtain ⟨L, hω, ha, h₀, h₁⟩ := exists_operationPrestackMap_transport hlift @hfac hc hW f
  let e := operationFibreIso hlift hfac hc hW ρ
  have hcω : c ≫ smallNerveMap (p ⋙ CategoryTheory.Prod.fst _ _) = ω := by
    simpa using congrArg (· ≫ fst _ _) hc.w
  have hca : c ≫ nerveMap (p ⋙ CategoryTheory.Prod.snd _ _) =
      a ≫ animatedAlgebras.reducedPiZero k := by
    simpa using congrArg (· ≫ snd _ _) hc.w
  let T := InfinityCat.nerveHomotopy (transportTransformation p hlift hfac f)
  have hsnd : T ≫ nerveMap (p ⋙ CategoryTheory.Prod.snd _ _) =
      fst _ _ ≫ (operationFibre p hlift hfac ρ).pointsProjection := by
    ext m ⟨s, t⟩
    exact (Functor.assoc _ _ _).trans (congrArg
      ((SimplexCategory.toCat.map (stdSimplex.objEquiv t)).toFunctor.prod' s ⋙ ·)
      (transformationFunctor_snd hlift @hfac f))
  let L' : operationPoints ω ρ ⊗ (Δ[1] : SSet.{u + 1}) ⟶ W :=
    hc.lift (Prestack.Hom.points e.inv ▷ Δ[1] ≫ transportPath hlift hfac f) (L ≫ lift ω a) (by
      apply CartesianMonoidalCategory.hom_ext
      · simp only [Category.assoc, lift_fst, whiskerLeft_fst, comp_lift_assoc, hω,
          transportPath_fst, whiskerRight_snd_assoc]
        rfl
      · simp only [Category.assoc, lift_snd, whiskerLeft_snd, lift_snd_assoc, reassoc_of% ha]
        refine (congrArg (fun m => _ ≫ _ ▷ _ ≫ m) hsnd).trans ?_
        let Y := operationFibre p hlift hfac ρ
        refine (congrArg (fun m => Prestack.Hom.points e.inv ▷ Δ[1] ≫ m)
          ((whiskerRight_fst_assoc (deRhamPoints Y) (Δ[1] : SSet.{u + 1}) Y.pointsProjection).trans
            (congrArg (fun m => fst Y.deRham.points (Δ[1] : SSet.{u + 1}) ≫ m)
              (deRhamPoints_pointsProjection (Y := Y))))).trans ?_
        refine (whiskerRight_fst_assoc (Prestack.Hom.points e.inv) (Δ[1] : SSet.{u + 1})
          (Y.deRham.proj ≫ animatedAlgebras.reducedPiZero k)).trans ?_
        refine congrArg (fun m => fst _ (Δ[1] : SSet.{u + 1}) ≫ m)
          ((Category.assoc _ _ _).symm.trans
          ((congrArg (fun m => m ≫ animatedAlgebras.reducedPiZero k)
            (Prestack.Hom.points_proj e.inv)).trans (Category.assoc _ _ _))))
  have hL : L' ≫ lift ω a = L ≫ lift ω a := hc.lift_snd _ _ _
  have hLω : L' ≫ ω = L ≫ ω := by simpa using congrArg (· ≫ fst _ _) hL
  have hLa : L' ≫ a = L ≫ a := by simpa using congrArg (· ≫ snd _ _) hL
  have hLc : L' ≫ c = Prestack.Hom.points e.inv ▷ Δ[1] ≫ transportPath hlift hfac f :=
    hc.lift_fst _ _ _
  refine ⟨L', hLω.trans hω, hLa.trans ha, ?_, ?_, hLc⟩
  · refine points_hom_ext hc ?_ ?_ ?_
    · rw [Category.assoc, hLc]
      refine Eq.trans ?_ ((congrArg (· ≫ pullback.snd _ ω ≫ c)
        (congrArg (fun m => Prestack.Hom.points m) e.inv_hom_id)).trans (Category.id_comp _))
      refine Eq.trans ?_ ((congrArg (Prestack.Hom.points e.inv ≫ ·)
        (operationFibreIso_hom_chains hlift @hfac hc hW ρ)).symm.trans (Category.assoc _ _ _).symm)
      exact congrArg (fun m => Prestack.Hom.points e.inv ≫ deRhamPoints _ ≫ m)
        (InfinityCat.ι₀_nerveHomotopy (transportTransformation p hlift hfac f))
    · rw [Category.assoc, hLω, ← Category.assoc, h₀]
    · rw [Category.assoc, hLa, ← Category.assoc, h₀]
  · refine points_hom_ext hc ?_ ?_ ?_
    · rw [Category.assoc, hLc]
      refine Eq.trans ?_ (congrArg (fun m => Prestack.Hom.points e.inv ≫
        Prestack.Hom.points (deRhamMap (operationTransport p hlift hfac f)) ≫ m)
        (operationFibreIso_hom_chains hlift @hfac hc hW σ)).symm
      exact congrArg (fun m => Prestack.Hom.points e.inv ≫ deRhamPoints _ ≫ m)
        (InfinityCat.ι₁_nerveHomotopy (transportTransformation p hlift hfac f))
    · rw [Category.assoc, hLω, ← Category.assoc, h₁]
    · rw [Category.assoc, hLa, ← Category.assoc, h₁]

/-- The chain over a vertex of a path of a transport is the map to the image. -/
theorem transportPath_vertical {ρ σ : Operation π} (f : ρ ⟶ σ)
    {L : operationPoints ω ρ ⊗ (Δ[1] : SSet.{u + 1}) ⟶ W}
    (hL : L ≫ c = Prestack.Hom.points (operationFibreIso hlift hfac hc hW ρ).inv ▷ Δ[1] ≫
      transportPath hlift hfac f)
    (z : (operationPrestack ω a hW ρ).points _⦋0⦌) {x : OperationObjects p ρ}
    (hx : (deRhamPoints (operationFibre p hlift hfac ρ)).app _
      ((Prestack.Hom.points (operationFibreIso hlift hfac hc hW ρ).inv).app _ z) =
        nerveEquiv.symm x) :
    c.app _ (L.app _ ((operationPoints ω ρ).σ 0 z, verticalEdge)) =
      ComposableArrows.mk₁ (transportHom p hlift f x) := by
  refine (congrArg (fun m => m.app _ ((operationPoints ω ρ).σ 0 z, verticalEdge)) hL).trans ?_
  refine Eq.trans ?_ (nerveHomotopy_vertical (transportTransformation p hlift hfac f) x)
  refine congrArg (fun w => (InfinityCat.nerveHomotopy
    (transportTransformation p hlift hfac f)).app _ (w, verticalEdge)) ?_
  refine (congrArg ((deRhamPoints (operationFibre p hlift hfac ρ)).app _)
    (σ_naturality_apply _ 0 z)).trans ?_
  exact (σ_naturality_apply _ 0 _).trans (congrArg _ hx)

/-- A triangle of paths whose two sides have given chains over a vertex has the composite as the
chain of its long side. -/
theorem vertical_of_triangle {P : SSet.{u + 1}} (L : P ⊗ Δ[2] ⟶ W) (z : P _⦋0⦌) {A B D : C}
    {m : A ⟶ B} {n : B ⟶ D}
    (h₂ : c.app _ ((P ◁ stdSimplex.δ 2 ≫ L).app _ (P.σ 0 z, verticalEdge)) =
      ComposableArrows.mk₁ m)
    (h₀ : c.app _ ((P ◁ stdSimplex.δ 0 ≫ L).app _ (P.σ 0 z, verticalEdge)) =
      ComposableArrows.mk₁ n) :
    c.app _ ((P ◁ stdSimplex.δ 1 ≫ L).app _ (P.σ 0 z, verticalEdge)) =
      ComposableArrows.mk₁ (m ≫ n) := by
  let t : (Δ[2] : SSet.{u + 1}) _⦋2⦌ := SSet.yonedaEquiv (𝟙 _)
  let S : (P ⊗ Δ[2]) _⦋2⦌ := (P.σ 0 (P.σ 0 z), t)
  have hP : ∀ i : Fin 3, P.δ i (P.σ 0 (P.σ 0 z)) = P.σ 0 z := fun i => by
    fin_cases i
    · exact δ_comp_σ_self_apply (i := 0) _
    · exact δ_comp_σ_succ_apply (i := 0) _
    · exact (δ_comp_σ_of_gt_apply (i := 1) (j := 0) (by decide) _).trans
        (congrArg (P.σ 0) (δ_comp_σ_succ_apply (i := 0) z))
  have ht : ∀ i : Fin 3, (Δ[2] : SSet.{u + 1}).δ i t =
      (stdSimplex.δ i : (Δ[1] : SSet.{u + 1}) ⟶ Δ[2]).app _ verticalEdge := by decide
  have hface : ∀ i : Fin 3, (nerve C).δ i ((L ≫ c).app _ S) =
      c.app _ ((P ◁ stdSimplex.δ i ≫ L).app _ (P.σ 0 z, verticalEdge)) := fun i =>
    (δ_naturality_apply (L ≫ c) i S).symm.trans
      (congrArg ((L ≫ c).app _) (Prod.ext (hP i) (ht i)))
  rw [← hface 2] at h₂
  rw [← hface 0] at h₀
  rw [← hface 1]
  exact (congrArg ((nerve C).δ 1) (nerve_triangle_ext (h₂.trans (nerve.δ₂_mk₂_eq m n).symm)
    (h₀.trans (nerve.δ₀_mk₂_eq m n).symm))).trans (nerve.δ₁_mk₂_eq m n)

/-- A constant map at an edge is degenerate. -/
private theorem const_app_edge {X Y : SSet.{u + 1}} (y : Y _⦋0⦌) (s : X _⦋1⦌) :
    (SSet.const y : X ⟶ Y).app (op ⦋1⦌) s = Y.σ 0 y :=
  congrArg (fun α => Y.map α y) (congrArg Quiver.Hom.op (Subsingleton.elim _ _))

/-- A functor that sends an arrow to a degenerate one sends it to an identification. -/
private theorem map_eq_eqToHom_of_mk₁ {E' D : Type*} [Category* E'] [Category* D] (F : E' ⥤ D)
    {A B : E'}
    (t : A ⟶ B) {R : D} (q : ComposableArrows.mk₁ t ⋙ F = ComposableArrows.mk₁ (𝟙 R)) :
    F.map t = eqToHom ((Functor.congr_obj q 0).trans (Functor.congr_obj q 1).symm) :=
  (Functor.congr_hom q (homOfLE (Fin.zero_le 1) : (0 : Fin 2) ⟶ 1)).trans
    (by simp; exact (congrArg (_ ≫ ·) (Category.id_comp _)).trans (eqToHom_trans _ _))

/-- The de Rham map of a composite of maps of prestacks is the composite of the de Rham maps. -/
private theorem deRham_comp {A B D : ClassicalPrestack k}
    (F : A.toBasedCategory ⥤ᵇ B.toBasedCategory)
    (G : B.toBasedCategory ⥤ᵇ D.toBasedCategory) :
    deRhamMap (F.comp G) = deRhamMap F ≫ deRhamMap G :=
  ObjectProperty.hom_ext _ (Over.OverMorphism.ext rfl)

/-- The chains of a composite of two transports of points. -/
theorem transportPoints_chains {ρ σ τ : Operation π} (g : ρ ⟶ σ) (g' : σ ⟶ τ) :
    Prestack.Hom.points (operationFibreIso hlift hfac hc hW ρ).hom ≫
        Prestack.Hom.points (transportPoints hlift hfac hc hW g ≫
          transportPoints hlift hfac hc hW g') ≫ pointIncl hW τ ≫ c =
      Prestack.Hom.points (deRhamMap ((operationTransport p hlift hfac g).comp
        (operationTransport p hlift hfac g'))) ≫ fibreChains hlift hfac τ := by
  have key : (operationFibreIso hlift hfac hc hW ρ).hom ≫ transportPoints hlift hfac hc hW g ≫
      transportPoints hlift hfac hc hW g' = deRhamMap ((operationTransport p hlift hfac g).comp
        (operationTransport p hlift hfac g')) ≫ (operationFibreIso hlift hfac hc hW τ).hom := by
    rw [deRham_comp]
    simp [transportPoints]
  refine (Category.assoc _ _ _).symm.trans ((congrArg (fun m => Prestack.Hom.points m ≫
    pointIncl hW τ ≫ c) key).trans ((Category.assoc _ _ _).trans ?_))
  exact congrArg (fun m => _ ≫ m) (operationFibreIso_hom_chains hlift @hfac hc hW τ)

variable {x y u' v' : Operation π} {e : x ⟶ y} {f : x ⟶ u'} {e' : u' ⟶ v'} {f' : y ⟶ v'}
  (hsq : f ≫ e' = e ≫ f')

include hc in
/-- The chains of a cylinder between composite paths are the isomorphisms of the transports. -/
theorem cylinder_vertical
    {r : (operationPrestack ω a hW x).points ⊗ (Δ[1] : SSet.{u + 1}) ⟶
      (operationPrestack ω a hW v').points}
    (hr : r ≫ (operationPrestack ω a hW v').proj = fst _ _ ≫ (operationPrestack ω a hW x).proj)
    (H : ((operationPrestack ω a hW x).points ⊗ (Δ[1] : SSet.{u + 1})) ⊗
      (Δ[1] : SSet.{u + 1}) ⟶ W)
    (H₀ : ι₀ ≫ H = fst _ _ ≫ pointIncl hW x) (H₁ : ι₁ ≫ H = r ≫ pointIncl hW v')
    (z : (operationPrestack ω a hW x).points _⦋0⦌) {o : OperationObjects p x}
    (ho : c.app _ ((pointIncl hW x).app _ z) = nerveEquiv.symm o.1)
    (P₀ : c.app _ ((ι₀ ▷ Δ[1] ≫ H).app _
        ((operationPrestack ω a hW x).points.σ 0 z, verticalEdge)) =
      ComposableArrows.mk₁ (transportHom p hlift f o ≫
        transportHom p hlift e' (transportObj p hlift f o)))
    (P₁ : c.app _ ((ι₁ ▷ Δ[1] ≫ H).app _
        ((operationPrestack ω a hW x).points.σ 0 z, verticalEdge)) =
      ComposableArrows.mk₁ (transportHom p hlift e o ≫
        transportHom p hlift f' (transportObj p hlift e o))) :
    c.app _ ((pointIncl hW v').app _
        (r.app _ ((operationPrestack ω a hW x).points.σ 0 z, verticalEdge))) =
      ComposableArrows.mk₁ (squareHom hlift hfac hsq o).1 := by
  let P := (operationPrestack ω a hW x).points
  let E : (P ⊗ (Δ[1] : SSet.{u + 1})) _⦋1⦌ := (P.σ 0 z, verticalEdge)
  let d : ComposableArrows C 1 := c.app _ ((pointIncl hW v').app _ (r.app _ E))
  let A := (transportObj p hlift e' (transportObj p hlift f o)).1
  let B := (transportObj p hlift f' (transportObj p hlift e o)).1
  have e₀ : (P ⊗ (Δ[1] : SSet.{u + 1})).δ 1 E = (z, stdSimplex.const 1 0 (op ⦋0⦌)) :=
    Prod.ext (δ_comp_σ_succ_apply (i := 0) z)
      (show (Δ[1] : SSet.{u + 1}).δ 1 verticalEdge = stdSimplex.const 1 0 (op ⦋0⦌) by decide)
  have e₁ : (P ⊗ (Δ[1] : SSet.{u + 1})).δ 0 E = (z, stdSimplex.const 1 1 (op ⦋0⦌)) :=
    Prod.ext (δ_comp_σ_self_apply (i := 0) z)
      (show (Δ[1] : SSet.{u + 1}).δ 0 verticalEdge = stdSimplex.const 1 1 (op ⦋0⦌) by decide)
  have hd' : d = (H ≫ c).app _ (E, stdSimplex.const 1 1 (op ⦋1⦌)) :=
    congrArg (fun m => c.app _ (m.app _ E)) H₁.symm
  have hl : (H ≫ c).app _ ((P ⊗ (Δ[1] : SSet.{u + 1})).σ 0
      ((P ⊗ (Δ[1] : SSet.{u + 1})).δ 1 E), verticalEdge) =
      ComposableArrows.mk₁ (transportHom p hlift f o ≫
        transportHom p hlift e' (transportObj p hlift f o)) := by
    rw [e₀]
    exact P₀
  have hr' : (H ≫ c).app _ ((P ⊗ (Δ[1] : SSet.{u + 1})).σ 0
      ((P ⊗ (Δ[1] : SSet.{u + 1})).δ 0 E), verticalEdge) =
      ComposableArrows.mk₁ (transportHom p hlift e o ≫
        transportHom p hlift f' (transportObj p hlift e o)) := by
    rw [e₁]
    exact P₁
  have hA : d.obj 0 = A := by
    have h := congrArg (fun s : ComposableArrows C 1 => s.obj 1) hl
    refine Eq.trans ?_ h
    rw [hd']
    exact congrArg (fun s : ComposableArrows C 0 => s.obj 0)
      ((δ_naturality_apply (H ≫ c) 1 _).symm.trans ((congrArg ((H ≫ c).app _)
        (Prod.ext (δ_comp_σ_self_apply (i := 0) ((P ⊗ (Δ[1] : SSet.{u + 1})).δ 1 E)).symm
          (show (Δ[1] : SSet.{u + 1}).δ 1 (stdSimplex.const 1 1 (op ⦋1⦌)) =
            (Δ[1] : SSet.{u + 1}).δ 0 verticalEdge from by decide))).trans
        (δ_naturality_apply (H ≫ c) 0 _)))
  have hB : d.obj 1 = B := by
    have h := congrArg (fun s : ComposableArrows C 1 => s.obj 1) hr'
    refine Eq.trans ?_ h
    rw [hd']
    exact congrArg (fun s : ComposableArrows C 0 => s.obj 0)
      ((δ_naturality_apply (H ≫ c) 0 _).symm.trans ((congrArg ((H ≫ c).app _)
        (Prod.ext (δ_comp_σ_self_apply (i := 0) ((P ⊗ (Δ[1] : SSet.{u + 1})).δ 0 E)).symm
          (show (Δ[1] : SSet.{u + 1}).δ 0 (stdSimplex.const 1 1 (op ⦋1⦌)) =
            (Δ[1] : SSet.{u + 1}).δ 0 verticalEdge from by decide))).trans
        (δ_naturality_apply (H ≫ c) 0 _)))
  let t : A ⟶ B := eqToHom hA.symm ≫ d.map' 0 1 ≫ eqToHom hB
  have hd : d = ComposableArrows.mk₁ t :=
    ComposableArrows.ext₁ hA hB (by simp [t, ComposableArrows.hom])
  -- the square of the filler
  have ha : (H ≫ c).app _ (E, stdSimplex.const 1 0 (op ⦋1⦌)) =
      ComposableArrows.mk₁ (𝟙 o.1) := by
    refine (congrArg (fun m => c.app _ (m.app _ E)) H₀).trans ?_
    refine (congrArg (c.app _) (σ_naturality_apply (pointIncl hW x) 0 z)).trans ?_
    refine ((σ_naturality_apply c 0 _).trans (congrArg _ ho)).trans ?_
    exact nerve.σ_zero_nerveEquiv_symm o.1
  have hsquare : 𝟙 o.1 ≫ transportHom p hlift e o ≫
      transportHom p hlift f' (transportObj p hlift e o) =
        (transportHom p hlift f o ≫ transportHom p hlift e' (transportObj p hlift f o)) ≫ t :=
    nerve_cylinder_naturality (H ≫ c) E ha hr' hl (hd'.symm.trans hd)
  -- it lies over the identities
  have hmap : p.map t = p.map (squareHom hlift hfac hsq o).1 := by
    have hωc : c ≫ smallNerveMap (p ⋙ CategoryTheory.Prod.fst _ _) = ω := by
      simpa using congrArg (· ≫ fst _ _) hc.w
    have hac : c ≫ nerveMap (p ⋙ CategoryTheory.Prod.snd _ _) =
        a ≫ animatedAlgebras.reducedPiZero k := by
      simpa using congrArg (· ≫ snd _ _) hc.w
    have q₁ : ComposableArrows.mk₁ t ⋙ (p ⋙ CategoryTheory.Prod.fst _ _) =
        ComposableArrows.mk₁ (𝟙 v') := by
      rw [← hd]
      refine (congrArg (fun m => m.app _ ((pointIncl hW v').app _ (r.app _ E))) hωc).trans ?_
      have hω' : pointIncl hW v' ≫ ω = SSet.const (nerveEquiv.symm v') :=
        pullback.condition.symm.trans (SSet.comp_const _ _)
      refine (congrArg (fun m => m.app _ (r.app _ E)) hω').trans ?_
      exact (const_app_edge (Y := nerve (Operation π)) (nerveEquiv.symm v') (r.app _ E)).trans
        (nerve.σ_zero_nerveEquiv_symm v')
    have q₂ : ∃ R, ComposableArrows.mk₁ t ⋙ (p ⋙ CategoryTheory.Prod.snd _ _) =
        ComposableArrows.mk₁ (𝟙 R) := by
      refine ⟨nerveEquiv ((animatedAlgebras.reducedPiZero k).app _
        ((operationPrestack ω a hW x).proj.app _ z)), ?_⟩
      rw [← hd]
      refine (congrArg (fun m => m.app _ ((pointIncl hW v').app _ (r.app _ E))) hac).trans ?_
      have hr₁ : a.app (op ⦋1⦌) ((pointIncl hW v').app (op ⦋1⦌) (r.app (op ⦋1⦌) E)) =
          (operationPrestack ω a hW x).proj.app (op ⦋1⦌) (P.σ 0 z) :=
        congrArg (fun m : P ⊗ (Δ[1] : SSet.{u + 1}) ⟶ animatedAlgebras k => m.app (op ⦋1⦌) E) hr
      refine (congrArg (fun s => (animatedAlgebras.reducedPiZero k).app (op ⦋1⦌) s)
        (hr₁.trans (σ_naturality_apply (operationPrestack ω a hW x).proj 0 z))).trans ?_
      refine (σ_naturality_apply (animatedAlgebras.reducedPiZero k) 0 _).trans ?_
      exact (congrArg ((nerve (CommAlgCat.{u} k)).σ 0) (nerveEquiv.symm_apply_apply _).symm).trans
        (nerve.σ_zero_nerveEquiv_symm _)
    obtain ⟨R, q₂⟩ := q₂
    refine Prod.ext ?_ ?_
    · exact (map_eq_eqToHom_of_mk₁ _ t q₁).trans
        (fiber_map_fst p (squareHom hlift hfac hsq o)).symm
    · exact (map_eq_eqToHom_of_mk₁ _ t q₂).trans
          (congrArg Prod.snd
            (existsUnique_squareHom hlift @hfac hsq o).choose_spec.1.1).symm
  have ht : t = (squareHom hlift hfac hsq o).1 :=
    eq_squareHom hlift @hfac hsq o hmap (hsquare.symm.trans (Category.id_comp _))
  exact hd.trans (congrArg ComposableArrows.mk₁ ht)

include hsq in
/-- **The comparison with the fibre product of a cylinder is a pointwise equivalence** when the
square is a pullback of objects over reduced algebras: for a cylinder between the composites of
the transports whose filler restricts to paths with the composites of the maps to the images as
chains, the map with the two projections and the cylinder as path. -/
theorem exists_fibreProduct_of_cylinder (hP : IsObjectPullback p e f e' f')
    {r : (operationPrestack ω a hW x).points ⊗ (Δ[1] : SSet.{u + 1}) ⟶
      (operationPrestack ω a hW v').points}
    (r₀ : ι₀ ≫ r = Prestack.Hom.points
      (transportPoints hlift hfac hc hW f ≫ transportPoints hlift hfac hc hW e'))
    (r₁ : ι₁ ≫ r = Prestack.Hom.points
      (transportPoints hlift hfac hc hW e ≫ transportPoints hlift hfac hc hW f'))
    (hr : r ≫ (operationPrestack ω a hW v').proj = fst _ _ ≫ (operationPrestack ω a hW x).proj)
    (H : ((operationPrestack ω a hW x).points ⊗ (Δ[1] : SSet.{u + 1})) ⊗
      (Δ[1] : SSet.{u + 1}) ⟶ W)
    (H₀ : ι₀ ≫ H = fst _ _ ≫ pointIncl hW x) (H₁ : ι₁ ≫ H = r ≫ pointIncl hW v')
    (P₀ : ∀ (z : (operationPrestack ω a hW x).points _⦋0⦌) (o : OperationObjects p x),
      (deRhamPoints (operationFibre p hlift hfac x)).app _
          ((Prestack.Hom.points (operationFibreIso hlift hfac hc hW x).inv).app _ z) =
        nerveEquiv.symm o →
      c.app _ ((ι₀ ▷ Δ[1] ≫ H).app _
          ((operationPrestack ω a hW x).points.σ 0 z, verticalEdge)) =
        ComposableArrows.mk₁ (transportHom p hlift f o ≫
          transportHom p hlift e' (transportObj p hlift f o)))
    (P₁ : ∀ (z : (operationPrestack ω a hW x).points _⦋0⦌) (o : OperationObjects p x),
      (deRhamPoints (operationFibre p hlift hfac x)).app _
          ((Prestack.Hom.points (operationFibreIso hlift hfac hc hW x).inv).app _ z) =
        nerveEquiv.symm o →
      c.app _ ((ι₁ ▷ Δ[1] ≫ H).app _
          ((operationPrestack ω a hW x).points.σ 0 z, verticalEdge)) =
        ComposableArrows.mk₁ (transportHom p hlift e o ≫
          transportHom p hlift f' (transportObj p hlift e o))) :
    ∃ φ : operationPrestack ω a hW x ⟶ Prestack.fibreProduct
        (transportPoints hlift hfac hc hW e') (transportPoints hlift hfac hc hW f'),
      φ ≫ Prestack.fibreProduct.fst _ _ = transportPoints hlift hfac hc hW f ∧
      φ ≫ Prestack.fibreProduct.snd _ _ = transportPoints hlift hfac hc hW e ∧
      Prestack.Hom.points φ ▷ Δ[1] ≫ InfinityCat.pathFibreProduct.homotopy
        (transportPoints hlift hfac hc hW e').hom (transportPoints hlift hfac hc hW f').hom = r ∧
      Prestack.IsPointwiseEquivalence φ := by
  let ι : ∀ ρ, (operationFibre p hlift hfac ρ).deRham ≅ operationPrestack ω a hW ρ :=
    fun ρ => operationFibreIso hlift hfac hc hW ρ
  let S := squareFunctor hlift hfac hsq
  let pm := pairMap (operationTransport p hlift hfac e') (operationTransport p hlift hfac f')
  obtain ⟨M, hM₁, hM₂, hM₃, hM⟩ := exists_fibreProduct_conjIso
    (f := deRhamMap (operationTransport p hlift hfac e'))
    (g := deRhamMap (operationTransport p hlift hfac f'))
    (f' := transportPoints hlift hfac hc hW e') (g' := transportPoints hlift hfac hc hW f')
    (ι u') (ι y) (ι v') (by simp [ι, transportPoints]) (by simp [ι, transportPoints])
  have hS : Prestack.IsPointwiseEquivalence (deRhamMap S) :=
    ClassicalPrestack.isWeakEquivalence_fibre_deRhamMap S
      (isEquivalence_fiber_squareFunctor hlift @hfac hsq hP)
  have hinv : IsIso (Prestack.Hom.points (ι x).inv) :=
    ⟨Prestack.Hom.points (ι x).hom, congrArg (fun m => Prestack.Hom.points m) (ι x).inv_hom_id,
      congrArg (fun m => Prestack.Hom.points m) (ι x).hom_inv_id⟩
  refine ⟨(ι x).inv ≫ deRhamMap S ≫ pm ≫ M, ?_, ?_, ?_, ?_⟩
  · rw [Category.assoc, Category.assoc, Category.assoc, hM₁, reassoc_of% (pairMap_fst _ _)]
    rfl
  · rw [Category.assoc, Category.assoc, Category.assoc, hM₂, reassoc_of% (pairMap_snd _ _)]
    rfl
  · -- both paths are determined by their chains
    have hpath : Prestack.Hom.points ((ι x).inv ≫ deRhamMap S ≫ pm ≫ M) ▷ Δ[1] ≫
        InfinityCat.pathFibreProduct.homotopy (transportPoints hlift hfac hc hW e').hom
          (transportPoints hlift hfac hc hW f').hom =
        Prestack.Hom.points (ι x).inv ▷ Δ[1] ≫ Prestack.Hom.points (deRhamMap S) ▷ Δ[1] ≫
          ClassicalPrestack.deRhamHomotopy (pairTransformation _ _) ≫
            Prestack.Hom.points (ι v').hom := by
      rw [← pairMap_homotopy, Category.assoc, ← hM₃]
      simp only [← comp_whiskerRight_assoc]
      rfl
    rw [hpath]
    -- chains of both sides
    let D := ClassicalPrestack.deRhamHomotopy (pairTransformation
      (operationTransport p hlift hfac e') (operationTransport p hlift hfac f'))
    have hch : Prestack.Hom.points (ι v').inv ≫ fibreChains hlift hfac v' =
        pointIncl hW v' ≫ c := by
      rw [← operationFibreIso_hom_chains hlift @hfac hc hW v', ← Category.assoc]
      exact (congrArg (· ≫ pointIncl hW v' ≫ c) (congrArg (fun m => Prestack.Hom.points m)
        (ι v').inv_hom_id)).trans (Category.id_comp _)
    have hR : (Prestack.Hom.points (ι x).hom ▷ Δ[1] ≫ r) ≫ Prestack.Hom.points (ι v').inv =
        Prestack.Hom.points (deRhamMap S) ▷ Δ[1] ≫ D := by
      refine deRham_hom_ext ?_ ?_
      · refine (isPullback_nerveMap_fiberInclusion (p ⋙ CategoryTheory.Prod.fst _ _) v').hom_ext
          ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)
        refine ((Category.assoc _ _ _).trans ((Category.assoc _ _ _).trans (congrArg
          (fun m => (Prestack.Hom.points (ι x).hom ▷ Δ[1] ≫ r) ≫ m) hch))).trans ?_
        refine ((Category.assoc _ _ _).trans ?_).trans ((Category.assoc _ _ _).trans
          ((Category.assoc _ _ _).trans (congrArg
            (fun m => Prestack.Hom.points (deRhamMap S) ▷ Δ[1] ≫ m)
            (rfl : D ≫ fibreChains hlift hfac v' = _)))).symm
        refine nerve_cylinder_ext ?_ ?_ fun z => ?_
        · rw [ι₀_comp_assoc, ← Category.assoc ι₀ r, r₀, ι₀_comp_assoc,
            reassoc_of% (ClassicalPrestack.ι₀_deRhamHomotopy (pairTransformation
              (operationTransport p hlift hfac e') (operationTransport p hlift hfac f')))]
          refine (transportPoints_chains hlift @hfac hc hW f e').trans ?_
          exact (congrArg (fun m => Prestack.Hom.points m ≫ fibreChains hlift hfac v')
            (deRham_comp S ((fiberProductFst _ _).comp (operationTransport p hlift hfac e')))
            ).trans (Category.assoc _ _ _)
        · rw [ι₁_comp_assoc, ← Category.assoc ι₁ r, r₁, ι₁_comp_assoc,
            reassoc_of% (ClassicalPrestack.ι₁_deRhamHomotopy (pairTransformation
              (operationTransport p hlift hfac e') (operationTransport p hlift hfac f')))]
          refine (transportPoints_chains hlift @hfac hc hW e f').trans ?_
          exact (congrArg (fun m => Prestack.Hom.points m ≫ fibreChains hlift hfac v')
            (deRham_comp S ((fiberProductSnd _ _).comp (operationTransport p hlift hfac f')))
            ).trans (Category.assoc _ _ _)
        · let zx := (Prestack.Hom.points (ι x).hom).app _ z
          obtain ⟨o, ho, ho'⟩ := exists_pointObject hlift @hfac hc hW zx
          refine ((congrArg (fun w => c.app _ ((pointIncl hW v').app _ (r.app _ (w, verticalEdge))))
            (σ_naturality_apply (Prestack.Hom.points (ι x).hom) 0 z)).trans
            (cylinder_vertical hlift @hfac hc hW hsq hr H H₀ H₁ zx ho (P₀ zx o ho')
              (P₁ zx o ho'))).trans ?_
          have hz : (deRhamPoints (operationFibre p hlift hfac x)).app _ z = nerveEquiv.symm o :=
            (congrArg _ (congrArg (fun m => (Prestack.Hom.points m).app (op ⦋0⦌) z)
              (ι x).hom_inv_id).symm).trans ho'
          have hS₀ : (deRhamPoints (fiberProduct (operationTransport p hlift hfac e')
              (operationTransport p hlift hfac f'))).app _
                ((Prestack.Hom.points (deRhamMap S)).app (op ⦋0⦌) z) =
              nerveEquiv.symm (S.obj o) := by
            refine (congrArg (fun m => m.app (op ⦋0⦌) z)
              (ClassicalPrestack.isPullback_deRhamPoints S).w.symm).trans
                ((congrArg ((pointsMap S).app _) hz).trans ?_)
            exact ComposableArrows.ext₀ rfl
          refine Eq.trans ?_ (congrArg (fun m => (nerveMap (Functor.Fiber.fiberInclusion
              (p := p ⋙ CategoryTheory.Prod.fst _ _) (S := v'))).app _
              (m.app _ ((Prestack.Hom.points (deRhamMap S) ▷ Δ[1]).app _
                (((operationFibre p hlift hfac x).deRham.points).σ 0 z, verticalEdge))))
            (deRhamHomotopy_deRhamPoints (pairTransformation (operationTransport p hlift hfac e')
              (operationTransport p hlift hfac f')))).symm
          refine Eq.trans ?_ (congrArg (fun w => (nerveMap (Functor.Fiber.fiberInclusion
              (p := p ⋙ CategoryTheory.Prod.fst _ _) (S := v'))).app _
              ((InfinityCat.nerveHomotopy (pairTransformation (operationTransport p hlift hfac e')
                (operationTransport p hlift hfac f')).toNatTrans).app _ (w, verticalEdge)))
            (((congrArg ((deRhamPoints _).app _)
              (σ_naturality_apply (Prestack.Hom.points (deRhamMap S)) 0 z)).trans
                (σ_naturality_apply (deRhamPoints _) 0 _)).trans (congrArg _ hS₀))).symm
          refine Eq.trans ?_ (congrArg (fun q => (nerveMap (Functor.Fiber.fiberInclusion
              (p := p ⋙ CategoryTheory.Prod.fst _ _) (S := v'))).app _ q)
            (nerveHomotopy_vertical (pairTransformation (operationTransport p hlift hfac e')
              (operationTransport p hlift hfac f')).toNatTrans (S.obj o))).symm
          exact ComposableArrows.ext₁ rfl rfl (by simp; rfl)
      · rw [Category.assoc, Category.assoc, Prestack.Hom.points_proj, hr, whiskerRight_fst_assoc,
          Prestack.Hom.points_proj, Category.assoc, ClassicalPrestack.deRhamHomotopy_proj,
          whiskerRight_fst_assoc, Prestack.Hom.points_proj]
    refine (congrArg (fun m => Prestack.Hom.points (ι x).inv ▷ Δ[1] ≫ m)
      ((Category.assoc _ _ _).symm.trans
        (congrArg (fun m => m ≫ Prestack.Hom.points (ι v').hom) hR.symm))).trans ?_
    have hx₁ : Prestack.Hom.points (ι x).inv ▷ Δ[1] ≫ Prestack.Hom.points (ι x).hom ▷ Δ[1] =
        𝟙 _ :=
      (comp_whiskerRight _ _ _).symm.trans
        ((congrArg (fun m => Prestack.Hom.points m ▷ Δ[1]) (ι x).inv_hom_id).trans
          (id_whiskerRight _ _))
    have hv₁ : Prestack.Hom.points (ι v').inv ≫ Prestack.Hom.points (ι v').hom = 𝟙 _ :=
      congrArg (fun m => Prestack.Hom.points m) (ι v').inv_hom_id
    simp only [Category.assoc]
    rw [hv₁, reassoc_of% hx₁]
    exact Category.comp_id _
  · refine (Prestack.isPointwiseEquivalence_of_rlp fun _ _ _ _ => ?_).comp
      (hS.comp ((isPointwiseEquivalence_pairMap _ _).comp hM))
    infer_instance

end LanglandsTheory.Hecke

end
