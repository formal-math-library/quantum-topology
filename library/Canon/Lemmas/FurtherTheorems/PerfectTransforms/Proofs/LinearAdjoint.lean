import Canon.Bridge.Proofs.InfinityCat.LinearTransform.AdjunctionOfDualisables
import Canon.Bridge.Proofs.InfinityCat.LinearTransform.FreeCounit
import Canon.Bridge.Proofs.InfinityCat.LinearTransform.ModuleActionMap
import Canon.Lemmas.FurtherTheory.ModuleAlong.ActionColimits
import Canon.Lemmas.InfinityCat.LinearAdjoint.ComparisonExistence
import Canon.Lemmas.InfinityCat.Operators.AssociativeUnderlyingMap

/-!
# Linear right adjoints from the projection formula

Let `C ⟶ E` be a symmetric monoidal functor under a symmetric monoidal infinity-category `A` whose
functor of underlying infinity-categories has a right adjoint that preserves small colimits and
satisfies the projection formula.  Then the functor from `C` to `E`, as tensored over `A`, has a
right adjoint among linear functors, and it preserves small colimits.  No condition on `A` is
needed: the comparison map `a ⊗ G n ⟶ G (a ⊗ n)` is a projection map.

See more: Ben-Zvi, Francis and Nadler, *Integral transforms and Drinfeld centers*, Section 3.2.

## Main results

* `FurtherTheorems.PerfectTransforms.isInvertibleEdge_rightComparison_of_isIso_projectionMap`
* `FurtherTheorems.PerfectTransforms.exists_moduleMap_rightAdjoint_of_projectionFormula`
-/

universe w u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open SSet hiding core coreMap kanComplex_core rlp_coreMap coreMap_id coreMap_comp
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

namespace FurtherTheorems.PerfectTransforms

open InfinityCat InfinityCat.SymmetricMonoidalInfinityCategory InfinityCat.Operators
open InfinityCat.leftModuleOfFunctor InfinityCat.HomotopyAction

section Category

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] {D : Type u₂} [Category.{v₂} D]
  [MonoidalCategory D] {F : C ⥤ D} [F.Monoidal] {G : D ⥤ C}

open Functor.OplaxMonoidal

/-- A map whose adjunct is `F B` tensored with a universal counit is invertible when the
projection map is. -/
theorem isIso_of_isIso_projectionMap (adj : F ⊣ G) {A : D} {B : C} {R R' : C}
    (c : F.obj R ⟶ A) (c' : F.obj R' ⟶ F.obj B ⊗ A)
    (hc : ∀ V, Function.Bijective fun x : V ⟶ R => F.map x ≫ c)
    (hc' : ∀ V, Function.Bijective fun x : V ⟶ R' => F.map x ≫ c') (d : B ⊗ R ⟶ R')
    (hd : F.map d ≫ c' = δ F B R ≫ F.obj B ◁ c) [IsIso (adj.projectionMap B A)] : IsIso d := by
  obtain ⟨φ, hφ⟩ := exists_iso_of_universal_counit adj c hc
  obtain ⟨φ', hφ'⟩ := exists_iso_of_universal_counit adj c' hc'
  have key : B ◁ φ.hom ≫ adj.projectionMap B A = d ≫ φ'.hom := by
    apply (adj.homEquiv _ _).symm.injective
    rw [Adjunction.projectionMap, ← adj.homEquiv_naturality_left, Equiv.symm_apply_apply,
      adj.homEquiv_counit, F.map_comp, Category.assoc, hφ', hd, ← δ_natural_right_assoc,
      ← MonoidalCategory.whiskerLeft_comp, hφ]
  exact IsIso.of_isIso_fac_right key.symm

omit G in
/-- The adjunct of a comparison of two products, computed from its squares. -/
theorem map_comp_eq_of_squares {B R Y R' : C} {P Q N Z Y' R₀ : D} (i : Y ≅ B ⊗ R) (m : Y ⟶ R')
    (c : F.obj R' ⟶ Z) (j : Z ≅ Q ⊗ N) (j' : Y' ≅ P ⊗ R₀) (θ : Y' ⟶ Z) (y : F.obj Y ⟶ Y')
    (v : P ⟶ Q) (ε : R₀ ⟶ N) (a : F.obj B ⟶ P) (b : F.obj R ⟶ R₀) (q : Q ⟶ F.obj B)
    (h₁ : F.map m ≫ c = y ≫ θ) (h₂ : θ ≫ j.hom = j'.hom ≫ (v ⊗ₘ ε))
    (h₃ : F.map i.hom ≫ δ F B R ≫ (a ⊗ₘ b) = y ≫ j'.hom) (h₄ : a ≫ v ≫ q = 𝟙 _) :
    F.map (i.inv ≫ m) ≫ c ≫ j.hom ≫ q ▷ N = δ F B R ≫ F.obj B ◁ (b ≫ ε) := by
  have h : F.map i.inv ≫ F.map i.hom = 𝟙 _ := by rw [← F.map_comp, i.inv_hom_id, F.map_id]
  rw [F.map_comp, Category.assoc, reassoc_of% h₁, reassoc_of% h₂, ← reassoc_of% h₃,
    reassoc_of% h, ← MonoidalCategory.tensorHom_id, MonoidalCategory.tensorHom_comp_tensorHom,
    MonoidalCategory.tensorHom_comp_tensorHom, h₄, Category.comp_id,
    MonoidalCategory.id_tensorHom]

end Category

/-- The class of a degenerate edge is an identity. -/
theorem homMk_eq_eqToHom {X : SSet.{u}} {s t a : X _⦋0⦌} (e : Edge s t)
    (h : e.edge = (Edge.id a).edge) :
    ∃ hst : HomotopyCategory.mk (V := (truncation 2).obj X) s = HomotopyCategory.mk t,
      HomotopyCategory.homMk e.toTruncated = eqToHom hst := by
  obtain rfl : s = a := e.src_eq.symm.trans ((congrArg _ h).trans (Edge.id a).src_eq)
  obtain rfl : t = s := e.tgt_eq.symm.trans ((congrArg _ h).trans (Edge.id s).tgt_eq)
  exact ⟨rfl, (congrArg (fun d : Edge _ _ => HomotopyCategory.homMk d.toTruncated)
    (Edge.ext h)).trans (HomotopyCategory.homMk_id _)⟩

section Span

variable {A M : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {r : M ⟶ A}
  {a : (deltaUnderlying 1 p : SSet.{u}) _⦋0⦌} {m y : (tensoredUnderlying p r : SSet.{u}) _⦋0⦌}
  {x : M _⦋0⦌} {π : Edge x m.1} {c : Edge x y.1}

/-- The source of an action span lies over `[1]`. -/
theorem mem_fibre_of_isActionSpan (h : IsActionSpan p r a m y π c) :
    x ∈ (fibre (r ≫ p) (NDelta.pt fun _ : Fin 1 => ⦋1⦌)).obj (op ⦋0⦌) :=
  (vertex_mem_fibre_iff _ _ _).2
    ((congrArg (p.app _) h.1).trans ((vertex_mem_fibre_iff _ _ _).1 a.2))

/-- The face pair of an action span. -/
def facePair (h : IsActionSpan p r a m y π c) :
    FacePair (r ≫ p) ⟨x, mem_fibre_of_isActionSpan h⟩ m y where
  face₀ := π
  face₁ := c
  app_face₀ := h.2.1.1
  app_face₁ := h.2.2.1
  isCoCartesian_face₀ := h.2.1.2
  isCoCartesian_face₁ := h.2.2.2

end Span

variable {A C E : SymmetricMonoidalInfinityCategory.{u}}
  {g : associativeMonoidalTotal A.proj ⟶ associativeMonoidalTotal C.proj}
  {hC : associativeMonoidalTotal C.proj ⟶ associativeMonoidalTotal E.proj}
  {cf : C.total ⟶ E.total} (hcf : IsSymmetricMonoidalFunctor C E cf)
  (hCc : hC ≫ pullback.fst E.proj (NDelta.cut 1) = pullback.fst C.proj (NDelta.cut 1) ≫ cf)
  (hg : IsMonoidalFunctor (associativeMonoidal A.proj) (associativeMonoidal C.proj) g)
  (hhC : IsMonoidalFunctor (associativeMonoidal C.proj) (associativeMonoidal E.proj) hC)
  {φ : leftModuleOfFunctor (associativeMonoidal C.proj) g ⟶
    leftModuleOfFunctor (associativeMonoidal E.proj) (g ≫ hC)}
  (hφa : φ ≫ arrow (associativeMonoidal E.proj) (g ≫ hC) =
    arrow (associativeMonoidal C.proj) g ≫ (ihom (Δ[1] : SSet.{u})).map hC)
  (hl : IsLinearFunctor (associativeMonoidal A.proj) (toAlgebra (associativeMonoidal C.proj) g)
    (toAlgebra (associativeMonoidal E.proj) (g ≫ hC)) φ)
  [hM₀ : Quasicategory (tensoredUnderlying (associativeMonoidal A.proj)
    (toAlgebra (associativeMonoidal C.proj) g) : SSet.{u})]
  [hN₀ : Quasicategory (tensoredUnderlying (associativeMonoidal A.proj)
    (toAlgebra (associativeMonoidal E.proj) (g ≫ hC)) : SSet.{u})]

include hCc hg hhC hφa in
/-- **Comparison maps from the projection formula.** -/
theorem isInvertibleEdge_rightComparison_of_isIso_projectionMap
    {G : (⟨_, hN₀⟩ : SSet.QCat.{u}) ⟶ ⟨_, hM₀⟩}
    (adj : InfinityCat.Adjunction
      (ObjectProperty.homMk hl.underlying : (⟨_, hM₀⟩ : SSet.QCat.{u}) ⟶ ⟨_, hN₀⟩) G)
    {Γ : Colours (isOperatorCategory_homotopyIndex E) ⥤
      Colours (isOperatorCategory_homotopyIndex C)}
    (adjC : colourMap hcf ⊣ Γ) (hpf : ∀ B A, IsIso (adjC.projectionMap B A))
    {a : (deltaUnderlying 1 (associativeMonoidal A.proj) : SSet.{u}) _⦋0⦌}
    {n : (tensoredUnderlying (associativeMonoidal A.proj)
      (toAlgebra (associativeMonoidal E.proj) (g ≫ hC)) : SSet.{u}) _⦋0⦌}
    {ψ : (tensoredUnderlying (associativeMonoidal A.proj)
      (toAlgebra (associativeMonoidal C.proj) g) : SSet.{u}) _⦋1⦌}
    (h : IsRightAdjointComparison hl G.hom adj.counit a n ψ) : SSet.IsInvertibleEdge _ ψ := by
  obtain ⟨x, x', y, z, π, c, π', c', v, εn, εz, θ, e, d, d', rfl, hεn, hεz, hs, hs', hv,
    ⟨s₁⟩, ⟨s₂⟩, ⟨s₃⟩, ⟨s₄⟩, ⟨s₅⟩⟩ := h
  have hp := isDeltaMonoidal_associativeMonoidal (hq := A.isSymmetricMonoidal) A.proj
  have hpc := hp.isCoCartesianFibration
  have hgE : IsMonoidalFunctor (associativeMonoidal A.proj) (associativeMonoidal E.proj)
      (g ≫ hC) := ⟨hg.comp_proj hhC, fun e he => hhC.2 _ (hg.2 e he)⟩
  let K := colourMap hcf
  let U := markedColours hg.1
  let U' := markedColours hgE.1
  have : U.IsEquivalence := isEquivalence_markedColours hg
  have : U'.IsEquivalence := isEquivalence_markedColours hgE
  have hU : U ⋙ K = HoCat.functor (ObjectProperty.homMk hl.underlying :
      (⟨_, hM₀⟩ : SSet.QCat.{u}) ⟶ ⟨_, hN₀⟩) ⋙ U' :=
    markedColours_comp_colourMap hcf hCc hl.1 hφa hg.1 hgE.1
  let α := eqToIso hU
  let ah := adj.homotopyCategoryAdjunction
  let Fx := facePair hs
  let Fx' := facePair hs'
  let FF := Fx.map φ (map_comp_base hl.1) hl.2
  have hvp : (toAlgebra (associativeMonoidal E.proj) (g ≫ hC) ≫ associativeMonoidal A.proj).app _
      v.edge = (NDelta.{u} 1).map (SimplexCategory.σ 0).op (NDelta.pt fun _ : Fin 1 => ⦋1⦌) := by
    refine (congrArg ((associativeMonoidal A.proj).app _) hv).trans ?_
    rw [Edge.id_edge, σ_naturality_apply, (vertex_mem_fibre_iff _ _ _).1 a.2]
    rfl
  let v' : Edge ((fibreMap φ (map_comp_base hl.1) _).app _
      (⟨x, mem_fibre_of_isActionSpan hs⟩ : (fibre (toAlgebra (associativeMonoidal C.proj) g ≫
        associativeMonoidal A.proj) (NDelta.pt fun _ : Fin 1 => ⦋1⦌) : SSet.{u}) _⦋0⦌))
      (⟨x', mem_fibre_of_isActionSpan hs'⟩ : (fibre (toAlgebra (associativeMonoidal E.proj)
        (g ≫ hC) ≫ associativeMonoidal A.proj) (NDelta.pt fun _ : Fin 1 => ⦋1⦌) : SSet.{u}) _⦋0⦌) :=
    Edge.mk ⟨v.edge, mem_fibre_of_app_eq (SimplexCategory.σ 0) hvp⟩
      (Subtype.ext v.src_eq) (Subtype.ext v.tgt_eq)
  obtain ⟨ha, hb, hw, hact⟩ := colourMap_actionIso hcf hCc hl.1 hφa hpc hg hgE hl.2 Fx
  have hnat := actionIso_natural hgE hpc FF Fx' v' εn θ
    ((HomotopyCategory.homMk_comp_homMk s₁.toTruncated).trans
      (HomotopyCategory.homMk_comp_homMk s₂.toTruncated).symm)
    ((HomotopyCategory.homMk_comp_homMk s₃.toTruncated).trans
      (HomotopyCategory.homMk_comp_homMk s₄.toTruncated).symm)
  obtain ⟨hent, hent'⟩ := homMk_eq_eqToHom (v'.map entry) (a := a) (Subtype.ext hv)
  have counit_eq : ∀ (k : (tensoredUnderlying (associativeMonoidal A.proj)
      (toAlgebra (associativeMonoidal E.proj) (g ≫ hC)) : SSet.{u}) _⦋0⦌)
      (εk : Edge (hl.underlying.app _ (G.hom.app _ k)) k),
      εk.edge = SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ adj.counit) →
        ah.counit.app (HomotopyCategory.mk k) = HomotopyCategory.homMk εk.toTruncated :=
    fun k εk hk => congrArg (fun d : Edge _ _ => HomotopyCategory.homMk d.toTruncated)
      (Edge.ext hk.symm)
  let B := (entryColours hg.1).obj (HomotopyCategory.mk (entry.app _
    (⟨x, mem_fibre_of_isActionSpan hs⟩ : (fibre (toAlgebra (associativeMonoidal C.proj) g ≫
        associativeMonoidal A.proj) (NDelta.pt fun _ : Fin 1 => ⦋1⦌) : SSet.{u}) _⦋0⦌)))
  let N := U'.obj (HomotopyCategory.mk n)
  let em : HomotopyCategory.mk (V := (truncation 2).obj (tensoredUnderlying
      (associativeMonoidal A.proj) (toAlgebra (associativeMonoidal C.proj) g) : SSet.{u})) y ⟶
      HomotopyCategory.mk (G.hom.app _ z) := HomotopyCategory.homMk e.toTruncated
  let hB := (congrArg (entryColours hgE.1).obj hent).symm.trans ha.symm
  let c₁ : K.obj (U.obj (HomotopyCategory.mk (G.hom.app _ n))) ⟶ N :=
    α.hom.app (HomotopyCategory.mk (G.hom.app _ n)) ≫
      U'.map (ah.counit.app (HomotopyCategory.mk n))
  let c₂ : K.obj (U.obj (HomotopyCategory.mk (G.hom.app _ z))) ⟶ U'.obj (HomotopyCategory.mk z) :=
    α.hom.app (HomotopyCategory.mk (G.hom.app _ z)) ≫
      U'.map (ah.counit.app (HomotopyCategory.mk z))
  let j : U'.obj (HomotopyCategory.mk z) ≅ K.obj B ⊗ N :=
    actionIso hgE hpc Fx' ≪≫ whiskerRightIso (eqToIso hB) N
  have hd : IsIso ((actionIso hg hpc Fx).inv ≫ U.map em) := by
    refine isIso_of_isIso_projectionMap adjC (B := B) c₁ (c₂ ≫ j.hom)
      (bijective_transport_counit ah α (HomotopyCategory.mk n)) (fun V => ?_) _ ?_
    · exact (congrArg Function.Bijective (funext fun w => Category.assoc (K.map w) c₂ j.hom)).mp
        (j.homToEquiv.bijective.comp (bijective_transport_counit ah α (HomotopyCategory.mk z) V))
    · have hα₁ : α.hom.app (HomotopyCategory.mk y) = eqToHom hw := eqToHom_app hU _
      have hα₂ : α.hom.app (HomotopyCategory.mk (G.hom.app _ n)) = eqToHom hb := eqToHom_app hU _
      refine (map_comp_eq_of_squares (F := K) (actionIso hg hpc Fx) (U.map em) c₂
        (actionIso hgE hpc Fx') (actionIso hgE hpc FF)
        (U'.map (HomotopyCategory.homMk θ.toTruncated)) (α.hom.app (HomotopyCategory.mk y))
        ((entryColours hgE.1).map (HomotopyCategory.homMk (v'.map entry).toTruncated))
        (U'.map (HomotopyCategory.homMk εn.toTruncated)) (eqToHom ha)
        (α.hom.app (HomotopyCategory.mk (G.hom.app _ n))) (eqToHom hB) ?_ hnat ?_ ?_).trans ?_
      · refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (α.hom.naturality em)).trans
          ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((U'.map_comp _ _).symm.trans
            (congrArg U'.map ((congrArg (_ ≫ ·) (counit_eq z εz hεz)).trans
              (HomotopyCategory.homMk_comp_homMk s₅.toTruncated)))))))
      · rw [hα₁, hα₂]
        exact hact
      · rw [hent', eqToHom_map]
        exact (congrArg (_ ≫ ·) (eqToHom_trans _ _)).trans ((eqToHom_trans _ _).trans rfl)
      · exact congrArg (fun t => Functor.OplaxMonoidal.δ K B _ ≫ K.obj B ◁
          (α.hom.app (HomotopyCategory.mk (G.hom.app _ n)) ≫ U'.map t)) (counit_eq n εn hεn).symm
  have : IsIso (U.map em) := IsIso.of_isIso_comp_left (actionIso hg hpc Fx).inv _
  have : IsIso em := isIso_of_reflects_iso em U
  exact (isInvertibleEdge_iff_edge _).1 ((isInvertibleEdge_iff_isIso_class e).2 this)

omit hM₀ hN₀ in
include hCc hg hhC in
/-- **Linear right adjoints from the projection formula.**  If the functor of underlying
infinity-categories of a symmetric monoidal functor has a right adjoint that preserves small
colimits and satisfies the projection formula, then the map that it induces on infinity-categories
tensored over a base has a linear right adjoint that preserves small colimits. -/
theorem exists_moduleMap_rightAdjoint_of_projectionFormula
    {Gc : underlyingQCat E ⟶ underlyingQCat C}
    (adjc : InfinityCat.Adjunction (underlyingFunctor hcf) Gc)
    (hGc : SSet.PreservesSmallColimits.{w} Gc.hom) (hpf : SatisfiesProjectionFormula hcf adjc) :
    ∃ (φ : leftModuleOfFunctor (associativeMonoidal C.proj) g ⟶
        leftModuleOfFunctor (associativeMonoidal E.proj) (g ≫ hC))
      (_ : φ ≫ arrow (associativeMonoidal E.proj) (g ≫ hC) =
        arrow (associativeMonoidal C.proj) g ≫ (ihom (Δ[1] : SSet.{u})).map hC)
      (hM : Quasicategory (leftModuleOfFunctor (associativeMonoidal C.proj) g))
      (hN : Quasicategory (leftModuleOfFunctor (associativeMonoidal E.proj) (g ≫ hC)))
      (R : leftModuleOfFunctor (associativeMonoidal E.proj) (g ≫ hC) ⟶
        leftModuleOfFunctor (associativeMonoidal C.proj) g)
      (a : InfinityCat.Adjunction (C := ⟨_, hM⟩) (D := ⟨_, hN⟩) (ObjectProperty.homMk φ)
        (ObjectProperty.homMk R))
      (ha : IsLinearAdjunction (associativeMonoidal A.proj) (M := ⟨_, hM⟩) (N := ⟨_, hN⟩)
        (toAlgebra (associativeMonoidal C.proj) g)
        (toAlgebra (associativeMonoidal E.proj) (g ≫ hC)) a),
      SSet.PreservesSmallColimits.{w} ha.2.1.underlying := by
  have := A.isSymmetricMonoidal
  have := C.isSymmetricMonoidal
  have := E.isSymmetricMonoidal
  have hp := isDeltaMonoidal_associativeMonoidal A.proj
  have hqC := isDeltaMonoidal_associativeMonoidal C.proj
  have hqE := isDeltaMonoidal_associativeMonoidal E.proj
  have hgE : IsMonoidalFunctor (associativeMonoidal A.proj) (associativeMonoidal E.proj)
      (g ≫ hC) := ⟨hg.comp_proj hhC, fun e he => hhC.2 _ (hg.2 e he)⟩
  obtain ⟨φ, hφ, hφa⟩ := IsMonoidalFunctor.exists_moduleMap g hhC
  have hl := IsMonoidalFunctor.isLinearFunctor_moduleMap hφ hφa hhC hg hp.isCoCartesianFibration
    hqC.isCoCartesianFibration hqE.isCoCartesianFibration
  have hM' := hg.isLeftTensored_module hp hqC
  have hN' := hgE.isLeftTensored_module hp hqE
  have := hp.isCoCartesianFibration.1
  have := quasicategory_nDelta_one.{u}
  have := hM'.isCoCartesianFibration.1
  have := hN'.isCoCartesianFibration.1
  have hM : Quasicategory (leftModuleOfFunctor (associativeMonoidal C.proj) g) :=
    quasicategory_of_innerFibration
      (toAlgebra (associativeMonoidal C.proj) g ≫ associativeMonoidal A.proj)
  have hN : Quasicategory (leftModuleOfFunctor (associativeMonoidal E.proj) (g ≫ hC)) :=
    quasicategory_of_innerFibration
      (toAlgebra (associativeMonoidal E.proj) (g ≫ hC) ≫ associativeMonoidal A.proj)
  have hM₀ : Quasicategory (tensoredUnderlying (associativeMonoidal A.proj)
    (toAlgebra (associativeMonoidal C.proj) g) : SSet.{u}) := quasicategory_fibre _ _
  have hN₀ : Quasicategory (tensoredUnderlying (associativeMonoidal A.proj)
    (toAlgebra (associativeMonoidal E.proj) (g ≫ hC)) : SSet.{u}) := quasicategory_fibre _ _
  have hC₀ : Quasicategory (deltaUnderlying 1 (associativeMonoidal C.proj) : SSet.{u}) :=
    have := hqC.isCoCartesianFibration.1
    quasicategory_fibre _ _
  have hE₀ : Quasicategory (deltaUnderlying 1 (associativeMonoidal E.proj) : SSet.{u}) :=
    have := hqE.isCoCartesianFibration.1
    quasicategory_fibre _ _
  have := isIso_associativeUnderlying C.proj
  have := isIso_associativeUnderlying E.proj
  have : Quasicategory (underlyingQCat C).obj := (underlyingQCat C).property
  have : Quasicategory (underlyingQCat E).obj := (underlyingQCat E).property
  let ΦC : (⟨_, hM₀⟩ : SSet.QCat.{u}) ⟶ underlyingQCat C :=
    ObjectProperty.homMk (fibreSource hg.1 0 ≫ associativeUnderlying C.proj)
  let ΦE : (⟨_, hN₀⟩ : SSet.QCat.{u}) ⟶ underlyingQCat E :=
    ObjectProperty.homMk (fibreSource hgE.1 0 ≫ associativeUnderlying E.proj)
  have := hqC.isCoCartesianFibration.1
  have := hqE.isCoCartesianFibration.1
  have := quasicategory_fibre (associativeMonoidal C.proj) (NDelta.corolla.{u} 1)
  have := quasicategory_fibre (associativeMonoidal E.proj) (NDelta.corolla.{u} 1)
  have hΦC : InfinityCat.IsEquivalence ΦC.hom :=
    ((isEquivalence_iff_isCategoricalEquivalence _).2
      (isCategoricalEquivalence_fibreSource_zero hp hqC hg)).comp
        (isEquivalence_of_isIso (associativeUnderlying C.proj))
  have hΦE : InfinityCat.IsEquivalence ΦE.hom :=
    ((isEquivalence_iff_isCategoricalEquivalence _).2
      (isCategoricalEquivalence_fibreSource_zero hp hqE hgE)).comp
        (isEquivalence_of_isIso (associativeUnderlying E.proj))
  have hsq : hl.underlying ≫ ΦE.hom = ΦC.hom ≫ (underlyingFunctor hcf).hom :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
      (IsMonoidalFunctor.underlying_moduleMap_fibreSource hφa hhC hg hl)).trans
        ((Category.assoc _ _ _).trans ((congrArg (fibreSource hg.1 0 ≫ ·)
          (fibreMap_associativeUnderlying hcf hhC.1 hCc)).trans (Category.assoc _ _ _).symm)))
  obtain ⟨G₀, ⟨adj₀⟩, hG₀⟩ := exists_rightAdjoint_square
    (ObjectProperty.homMk hl.underlying : (⟨_, hM₀⟩ : SSet.QCat.{u}) ⟶ ⟨_, hN₀⟩) adjc hΦC hΦE
    (hsq ▸ areNaturallyEquivalent_refl _)
  have hG₀c : SSet.PreservesSmallColimits.{w} G₀.hom :=
    FurtherTheory.ModuleAlong.preservesSmallColimits_of_comp hΦC
      ((FoundationalLemmas.PrL.preservesSmallColimits_iff_of_areNaturallyEquivalent hG₀).2
        (PresentableObj.preservesSmallColimits_comp hΦE.preservesSmallColimits hGc))
  have : (colourMap hcf).IsLeftAdjoint := isLeftAdjoint_colourFunctor hcf adjc
  let adjC := CategoryTheory.Adjunction.ofIsLeftAdjoint (colourMap hcf)
  obtain ⟨R, adj, hadj, hR', hR⟩ :=
    IsLinearFunctor.exists_linear_rightAdjoint_of_mates (M := ⟨_, hM⟩) (N := ⟨_, hN⟩)
      (F := ObjectProperty.homMk φ) hM' hN' hl adj₀ fun a _ adj' k => by
        have := hM'.isCoCartesianFibration.quasicategory_nDelta
        have := isEquivalence_fibreHo (p := associativeMonoidal A.proj)
          (r := toAlgebra (associativeMonoidal E.proj) (g ≫ hC)) hN'.isCoCartesianFibration.1 0
        let E' := fibreHo (associativeMonoidal A.proj)
          (toAlgebra (associativeMonoidal E.proj) (g ≫ hC)) 0
        obtain ⟨n, hn⟩ := HomotopyCategory.mk_surjective (E'.objPreimage k)
        obtain ⟨ψ, hψ⟩ := hl.exists_isRightAdjointComparison hM' hN' adj₀ a n
        have := (hl.isInvertibleEdge_rightComparison_iff hM' hN' adj₀ a adj' n ψ hψ).1
          (isInvertibleEdge_rightComparison_of_isIso_projectionMap hcf hCc hg hhC hφa hl adj₀ adjC
            (isIso_projectionMap hcf adjc hpf adjC) hψ)
        exact adj'.isIso_homEquiv_of_iso _
          (eqToIso (congrArg E'.obj hn) ≪≫ E'.objObjPreimageIso k)
  exact ⟨φ, hφa, hM, hN, R.hom, adj, hadj,
    (FoundationalLemmas.PrL.preservesSmallColimits_iff_of_areNaturallyEquivalent
      (areNaturallyEquivalent_iff_natEquiv.2 hR)).2 hG₀c⟩

end FurtherTheorems.PerfectTransforms
