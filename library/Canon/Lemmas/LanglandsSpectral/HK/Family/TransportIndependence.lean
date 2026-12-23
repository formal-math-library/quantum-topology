import Canon.Lemmas.InfinityCat.CompactObjects.Transport
import Canon.Lemmas.LanglandsSpectral.HK.Family.UniversalValue

/-!
# Universality does not depend on the transport

Two transports along a map of parts have a cylinder of transports between them, as paths over a
map of operations from given points are unique up to homotopy.  Pullback to either end of the
cylinder is an equivalence of sections, so a value that is universal along one transport is
universal along every other.

## Main results

* `LanglandsSpectral.PartTransport.IsCylinder`: cylinders of transports, with
  `PartTransport.exists_cylinder`.
* `LanglandsSpectral.PartTransport.IsCylinder.exists_valueEdge`: the edge of sections on one.
* `LanglandsSpectral.IsUniversalValue.forall_transport`: universality along every transport.
-/

universe w

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

noncomputable section

namespace LanglandsSpectral

/-- The map of the square to the triangle that contracts its first side in the second direction
and sends the second to the last edge. -/
def squareToTriangle : (Δ[1] : SSet.{w}) ⊗ Δ[1] ⟶ Δ[2] where
  app _ := ↾fun z => stdSimplex.objMk
    ⟨fun i => if stdSimplex.asOrderHom z.2 i = 0 then 0 else
      if stdSimplex.asOrderHom z.1 i = 0 then 1 else 2, fun i j hij => by
      have h₁ := (stdSimplex.asOrderHom z.1).monotone hij
      have h₂ := (stdSimplex.asOrderHom z.2).monotone hij
      dsimp only
      revert h₁ h₂
      generalize stdSimplex.asOrderHom z.1 i = a
      generalize stdSimplex.asOrderHom z.1 j = b
      generalize stdSimplex.asOrderHom z.2 i = c
      generalize stdSimplex.asOrderHom z.2 j = d
      revert a b c d
      decide⟩
  naturality _ _ _ := rfl

/-- The square lies over its second direction along the collapse of the last edge. -/
theorem squareToTriangle_σ :
    squareToTriangle.{w} ≫ stdSimplex.σ 1 = snd (Δ[1] : SSet.{w}) Δ[1] := by
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun z => ?_)
  refine SSet.stdSimplex.ext _ _ fun i => ?_
  change Fin.predAbove 1 (if stdSimplex.asOrderHom z.2 i = 0 then 0 else
    if stdSimplex.asOrderHom z.1 i = 0 then 1 else 2) = stdSimplex.asOrderHom z.2 i
  generalize stdSimplex.asOrderHom z.1 i = a
  generalize stdSimplex.asOrderHom z.2 i = c
  revert a c
  decide

variable {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}} {n : ℕ} {σ : ComposableArrows O n}
  {B E W : SSet.{w}} {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B} {p : E ⟶ B ⊗ NFin.{w}}
  {s : partPoints ω σ ⟶ E} {x y : SubOperation π σ} {f : x ⟶ y}

namespace PartTransport

/-- A map from the cylinder on the space of the first part is a *cylinder* between two transports
when it extends them to a homotopy of paths over the map of parts, constant in the base. -/
def IsCylinder (h h' : PartTransport ω β f)
    (r : partSpace ω x ⊗ (Δ[1] : SSet.{w}) ⟶ partSpace ω y) : Prop :=
  ι₀ ≫ r = h.target ∧ ι₁ ≫ r = h'.target ∧
    r ≫ partSpace.base ω β y = fst _ _ ≫ partSpace.base ω β x ∧
    ∃ H : (partSpace ω x ⊗ (Δ[1] : SSet.{w})) ⊗ (Δ[1] : SSet.{w}) ⟶ W,
      H ≫ ω = snd _ _ ≫ partEdge f ≫ nerveMap (SubOperation.toOperation σ) ∧
      H ≫ β = fst _ _ ≫ fst _ _ ≫ partSpace.base ω β x ∧
      ι₀ ≫ H = fst _ _ ≫ pullback.snd _ _ ∧ ι₁ ≫ H = r ≫ pullback.snd _ _ ∧
      ι₀ ▷ Δ[1] ≫ H = h.path ∧ ι₁ ▷ Δ[1] ≫ H = h'.path

/-- **A cylinder of transports** between two transports along one map of parts exists. -/
theorem exists_cylinder (hW : leftFibrations (lift ω β)) (h h' : PartTransport ω β f) :
    ∃ r, IsCylinder h h' r := by
  let G : partSpace ω x ⊗ Δ[2] ⟶ nerve (Operation π) ⊗ B :=
    lift (snd _ _ ≫ stdSimplex.σ 1 ≫ partEdge f ≫ nerveMap (SubOperation.toOperation σ))
      (fst _ _ ≫ partSpace.base ω β x)
  have e₂ : stdSimplex.δ 2 ≫ stdSimplex.σ 1 = 𝟙 (Δ[1] : SSet.{w}) :=
    stdSimplex.{w}.δ_comp_σ_succ (i := 1)
  have e₁ : stdSimplex.δ 1 ≫ stdSimplex.σ 1 = 𝟙 (Δ[1] : SSet.{w}) :=
    stdSimplex.{w}.δ_comp_σ_self (i := 1)
  obtain ⟨L, hL, hL₂, hL₁⟩ := hW.exists_triangle_lift₀ G h.path h'.path (by
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · simp only [G, Category.assoc, lift_fst, h.path_toOperation, whiskerLeft_snd_assoc,
          reassoc_of% e₂]
      · simp only [G, Category.assoc, lift_snd, h.path_base, whiskerLeft_fst_assoc]) (by
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · simp only [G, Category.assoc, lift_fst, h'.path_toOperation, whiskerLeft_snd_assoc,
          reassoc_of% e₁]
      · simp only [G, Category.assoc, lift_snd, h'.path_base, whiskerLeft_fst_assoc])
    (h.ι₀_path.trans h'.ι₀_path.symm)
  have hLω : L ≫ ω =
      snd _ _ ≫ stdSimplex.σ 1 ≫ partEdge f ≫ nerveMap (SubOperation.toOperation σ) := by
    simpa only [G, Category.assoc, lift_fst] using hL =≫ fst _ _
  have hLβ : L ≫ β = fst _ _ ≫ partSpace.base ω β x := by
    simpa only [G, Category.assoc, lift_snd] using hL =≫ snd _ _
  let P := (α_ (partSpace ω x) (Δ[1] : SSet.{w}) Δ[1]).hom ≫
    partSpace ω x ◁ squareToTriangle
  have hP₁ : (ι₁ : partSpace ω x ⊗ (Δ[1] : SSet.{w}) ⟶ _) ≫ P =
      partSpace ω x ◁ stdSimplex.δ 0 := by
    refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun z => ?_)
    refine Prod.ext rfl (SSet.stdSimplex.ext _ _ fun i => ?_)
    change (if (1 : Fin 2) = 0 then (0 : Fin 3) else
      if stdSimplex.asOrderHom z.2 i = 0 then 1 else 2) =
        Fin.succAbove 0 (stdSimplex.asOrderHom z.2 i)
    generalize stdSimplex.asOrderHom z.2 i = a
    revert a
    decide
  have hP₀ : (ι₀ : partSpace ω x ⊗ (Δ[1] : SSet.{w}) ⟶ _) ≫ P =
      fst _ _ ≫ triangleVertex (partSpace ω x) 0 := by
    refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun z => ?_)
    exact Prod.ext rfl (SSet.stdSimplex.ext _ _ fun i => rfl)
  have hP₀' : (ι₀ : partSpace ω x ⟶ _) ▷ (Δ[1] : SSet.{w}) ≫ P =
      partSpace ω x ◁ stdSimplex.δ 2 := by
    refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun z => ?_)
    refine Prod.ext rfl (SSet.stdSimplex.ext _ _ fun i => ?_)
    change (if stdSimplex.asOrderHom z.2 i = 0 then (0 : Fin 3) else
      if (0 : Fin 2) = 0 then 1 else 2) = Fin.succAbove 2 (stdSimplex.asOrderHom z.2 i)
    generalize stdSimplex.asOrderHom z.2 i = a
    revert a
    decide
  have hP₁' : (ι₁ : partSpace ω x ⟶ _) ▷ (Δ[1] : SSet.{w}) ≫ P =
      partSpace ω x ◁ stdSimplex.δ 1 := by
    refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun z => ?_)
    refine Prod.ext rfl (SSet.stdSimplex.ext _ _ fun i => ?_)
    change (if stdSimplex.asOrderHom z.2 i = 0 then (0 : Fin 3) else
      if (1 : Fin 2) = 0 then 1 else 2) = Fin.succAbove 1 (stdSimplex.asOrderHom z.2 i)
    generalize stdSimplex.asOrderHom z.2 i = a
    revert a
    decide
  have hend : (partSpace ω x ◁ stdSimplex.δ 0 ≫ L) ≫ ω =
      SSet.const (nerveEquiv.symm ((SubOperation.toOperation σ).obj y)) := by
    have e₀ : stdSimplex.δ 0 ≫ stdSimplex.σ 1 =
        SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2) :
          (Δ[1] : SSet.{w}) _⦋0⦌) := by decide
    rw [Category.assoc, hLω, whiskerLeft_snd_assoc, reassoc_of% e₀, ← Category.assoc (SSet.const _),
      SSet.const_comp _ (partEdge f), yonedaEquiv_symm_app_one, (nerve.edgeMk f).tgt_eq,
      const_nerveMap_toOperation]
    exact SSet.comp_const _ _
  let r : partSpace ω x ⊗ (Δ[1] : SSet.{w}) ⟶ partSpace ω y :=
    pullback.lift (SSet.stdSimplex.isTerminalObj₀.from _) (partSpace ω x ◁ stdSimplex.δ 0 ≫ L)
      ((SSet.comp_const _ _).trans hend.symm)
  have hends : ∀ (v : partSpace ω x ⟶ partSpace ω x ⊗ (Δ[1] : SSet.{w}))
      (t : PartTransport ω β f), v ▷ Δ[1] ≫ P ≫ L = t.path → v ≫ r = t.target := by
    intro v t ht
    refine pullback.hom_ext (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ?_
    rw [Category.assoc, pullback.lift_snd, ← t.ι₁_path, ← ht, ← reassoc_of% hP₁]
    simp only [← Category.assoc]
    refine congrArg (· ≫ L) (congrArg (· ≫ P) ?_)
    ext : 1 <;> simp
  have p₀ : (ι₀ : partSpace ω x ⟶ _) ▷ (Δ[1] : SSet.{w}) ≫ P ≫ L = h.path := by
    rw [reassoc_of% hP₀', hL₂]
  have p₁ : (ι₁ : partSpace ω x ⟶ _) ▷ (Δ[1] : SSet.{w}) ≫ P ≫ L = h'.path := by
    rw [reassoc_of% hP₁', hL₁]
  refine ⟨r, hends _ h p₀, hends _ h' p₁, ?_, P ≫ L, ?_, ?_, ?_, ?_, p₀, p₁⟩
  · refine (pullback.lift_snd_assoc _ _ _ β).trans ?_
    rw [Category.assoc, hLβ, whiskerLeft_fst_assoc]
  · simp only [P, Category.assoc, hLω, whiskerLeft_snd_assoc]
    rw [← Category.assoc squareToTriangle, squareToTriangle_σ, associator_hom_snd_snd_assoc]
  · simp only [P, Category.assoc, hLβ, whiskerLeft_fst_assoc, associator_hom_fst_assoc]
  · rw [reassoc_of% hP₀]
    refine congrArg (fst _ _ ≫ ·) ?_
    rw [← h.ι₀_path, ← hL₂, ι₀_whiskerLeft_δ_triangleVertex_assoc]
    rfl
  · rw [reassoc_of% hP₁, pullback.lift_snd]

end PartTransport

variable (hs : IsCorrespondenceSection ω β p σ s)

/-- Universality along a transport, read on a space over the base through which it factors. -/
theorem PartTransport.isUniversalOver_valueHom_iff (t : PartTransport ω β f) {c : FinPtd.{w}}
    {ψ : (SubOperation.toFinPtd σ).obj y ⟶ c} {K : SSet.{w}} {a : K ⟶ B}
    (v : partSpace ω x ⟶ K) (hv : v ≫ a = partSpace.base ω β x)
    [(sectionsFunctor p v hv).IsEquivalence] (r : K ⟶ partSpace ω y)
    (hr : r ≫ partSpace.base ω β y = a) (ht : v ≫ r = t.target) {z : (sectionsOn p a) _⦋0⦌}
    (e : Edge z ((sectionsPullback p r hr).app _ (SSet.yonedaEquiv (partValue y hs))))
    (he : (sectionsPullback p v hv).app _ e.edge = (t.valueEdge hs).edge) :
    IsUniversalOver (PartSections.index ω β p x) (PartSections.index ω β p y) (t.pullFunctor p)
        ((SubOperation.toFinPtd σ).map f) ψ (t.valueHom hs) ↔
      IsUniversalOver (sectionsIndex p a) (PartSections.index ω β p y)
        (sectionsFunctor p r hr) ((SubOperation.toFinPtd σ).map f) ψ
        (HomotopyCategory.homMk e.toTruncated :
          (HomotopyCategory.mk z : SectionsHo p a) ⟶
            (sectionsFunctor p r hr).obj (valueObj hs y)) := by
  refine Iff.trans ?_ (IsUniversalOver.map_iff (sectionsFunctor_index p v hv))
  have hfun : sectionsFunctor p r hr ⋙ sectionsFunctor p v hv = t.pullFunctor p := by
    rw [sectionsFunctor_comp]
    congr 1
  have hz : (sectionsPullback p v hv).app _ z = SSet.yonedaEquiv (partValue x hs) :=
    (e.map _).src_eq.symm.trans ((congrArg _ he).trans (t.valueEdge hs).src_eq)
  exact isUniversalOver_congr hfun
    (congrArg (fun u => (HomotopyCategory.mk u : PartSections ω β p x)) hz.symm)
    (homMk_heq_of_edge_eq (sectionsPullback p v hv) e (t.valueEdge hs) he)

/-- **The edge of sections on a cylinder**: it restricts to the edges of both transports. -/
theorem PartTransport.IsCylinder.exists_valueEdge {h h' : PartTransport ω β f}
    {r : partSpace ω x ⊗ (Δ[1] : SSet.{w}) ⟶ partSpace ω y} (hc : IsCylinder h h' r) :
    ∃ e : Edge ((sectionsPullback p (fst _ _)
          (rfl : fst _ _ ≫ partSpace.base ω β x = _)).app _ (SSet.yonedaEquiv (partValue x hs)))
        ((sectionsPullback p r hc.2.2.1).app _ (SSet.yonedaEquiv (partValue y hs))),
      (sectionsPullback p ι₀ (ι₀_fst_assoc (X := partSpace ω x) _)).app _ e.edge =
          (h.valueEdge hs).edge ∧
        (sectionsPullback p ι₁ (ι₁_fst_assoc (X := partSpace ω x) _)).app _ e.edge =
          (h'.valueEdge hs).edge := by
  obtain ⟨r₀, r₁, hr, H, hω, hβ, H₀, H₁, P₀, P₁⟩ := hc
  let a : partSpace ω x ⊗ (Δ[1] : SSet.{w}) ⟶ B := fst _ _ ≫ partSpace.base ω β x
  let V := partsValue (partEdge f) H hω a hβ hs
  let Xc : (sectionsOn p a) _⦋0⦌ :=
    (sectionsPullback p (fst _ _) (rfl : fst _ _ ≫ partSpace.base ω β x = a)).app _
      (SSet.yonedaEquiv (partValue x hs))
  have hvert : ∀ (i : Fin 2) (z : SubOperation π σ) (d : partSpace ω x ⊗ (Δ[1] : SSet.{w}) ⟶
      partSpace ω z) (hd : d ≫ partSpace.base ω β z = a),
      SSet.const (stdSimplex.obj₀Equiv.symm i) ≫ partEdge f = partVertex z →
      lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ H = d ≫ pullback.snd _ _ →
      SSet.yonedaEquiv (SSet.const (stdSimplex.obj₀Equiv.symm i) ≫ V) =
        (sectionsPullback p d hd).app _ (SSet.yonedaEquiv (partValue z hs)) := by
    intro i z d hd hv hH
    refine Eq.trans (congrArg SSet.yonedaEquiv ?_) (SSet.yonedaEquiv_comp _ _)
    have e : (partSpace ω x ⊗ (Δ[1] : SSet.{w})) ◁
        (SSet.const (stdSimplex.obj₀Equiv.symm i) : (Δ[0] : SSet.{w}) ⟶ Δ[1]) =
        fst _ (Δ[0] : SSet.{w}) ≫ lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm i)) := by
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · rw [whiskerLeft_fst, Category.assoc, lift_fst, Category.comp_id]
      · rw [whiskerLeft_snd, Category.assoc, lift_snd]
        rfl
    refine (partsValue_whiskerLeft (partEdge f) H hω a hβ hs _
      (by rw [Category.assoc, hω, whiskerLeft_snd_assoc, Category.assoc])
      (by rw [Category.assoc, hβ, whiskerLeft_fst_assoc])).symm.trans ?_
    simp only [hv]
    exact partsValue_comp p (partVertex z) _ (partVertex_toOperation z) (Category.assoc _ _ _) hs
      d hd (by rw [e, Category.assoc, hH, whiskerRight_fst_assoc]) _ _
  let ec : Edge Xc ((sectionsPullback p r hr).app _ (SSet.yonedaEquiv (partValue y hs))) :=
    Edge.mk (SSet.yonedaEquiv V)
    ((δ_one_yonedaEquiv _).trans (hvert 0 x _ rfl (by
      rw [SSet.const_comp, yonedaEquiv_symm_app_zero, (nerve.edgeMk f).src_eq]) H₀))
    ((δ_zero_yonedaEquiv _).trans (hvert 1 y r hr (by
      rw [SSet.const_comp, yonedaEquiv_symm_app_one, (nerve.edgeMk f).tgt_eq]) H₁))
  exact ⟨ec, (SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv
      (partsValue_comp p (partEdge f) H hω hβ hs ι₀ _ P₀ h.path_toOperation h.path_base).symm),
    (SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv
      (partsValue_comp p (partEdge f) H hω hβ hs ι₁ _ P₁ h'.path_toOperation h'.path_base).symm)⟩

/-- **Universality holds along every transport** once it holds along one. -/
theorem IsUniversalValue.forall_transport [Quasicategory (B ⊗ NFin.{w})]
    (hp : IsCoCartesianFibration p) (hW : leftFibrations (lift ω β)) {c : FinPtd.{w}}
    {ψ : (SubOperation.toFinPtd σ).obj y ⟶ c} (hf : IsUniversalValue hs f ψ)
    (h' : PartTransport ω β f) :
    IsUniversalOver (PartSections.index ω β p x) (PartSections.index ω β p y) (h'.pullFunctor p)
      ((SubOperation.toFinPtd σ).map f) ψ (h'.valueHom hs) := by
  obtain ⟨h, hh⟩ := hf
  obtain ⟨r, hc⟩ := PartTransport.exists_cylinder hW h h'
  obtain ⟨e, e₀, e₁⟩ := hc.exists_valueEdge hs
  have := isEquivalence_sectionsFunctor_ι₀ p hp (partSpace.base ω β x)
  have := isEquivalence_sectionsFunctor_ι₁ p hp (partSpace.base ω β x)
  exact (h'.isUniversalOver_valueHom_iff hs ι₁ _ r hc.2.2.1 hc.2.1 e e₁).2
    ((h.isUniversalOver_valueHom_iff hs ι₀ _ r hc.2.2.1 hc.1 e e₀).1 hh)

end LanglandsSpectral
