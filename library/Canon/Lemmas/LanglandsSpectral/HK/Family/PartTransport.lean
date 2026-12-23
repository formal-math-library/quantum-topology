import Canon.Lemmas.LanglandsSpectral.HK.Family.OperationValues
import Canon.Lemmas.InfinityCat.Boundary

/-!
# Transports along maps of parts and their values

A map of parts of a chain is a map of their operations, so in a family of spaces that is
covariant in the operations it moves the space of the first part to that of the second along
paths that stay in place in the base.  A section on the parts then gives an arrow between
coCartesian sections on the first space, from the value at the first part to the pullback of the
value at the second.

## Main definitions and results

* `LanglandsSpectral.PartTransport`: a map of spaces with paths over a map of parts.
* `LanglandsSpectral.partValue`: the value of a section at a part.
* `LanglandsSpectral.PartTransport.edgeValue`: the arrow of a transport, with its two ends
  `edgeValue_source` and `edgeValue_target`.
-/

universe w

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat

noncomputable section

namespace LanglandsSpectral

variable {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}} {n : ℕ} {σ : ComposableArrows O n}
  {B E W : SSet.{w}} (ω : W ⟶ nerve (Operation π)) (β : W ⟶ B) {p : E ⟶ B ⊗ NFin.{w}}
  {s : partPoints ω σ ⟶ E}

/-- A part as a point of the parts. -/
abbrev partVertex (x : SubOperation π σ) : (Δ[0] : SSet.{w}) ⟶ nerve (SubOperation π σ) :=
  SSet.const (nerveEquiv.symm x)

/-- A map of parts as an edge of the parts. -/
abbrev partEdge {x y : SubOperation π σ} (f : x ⟶ y) :
    (Δ[1] : SSet.{w}) ⟶ nerve (SubOperation π σ) :=
  SSet.yonedaEquiv.symm (nerve.edgeMk f).edge

/-- The space of the operation of a part. -/
abbrev partSpace (x : SubOperation π σ) : SSet.{w} :=
  operationPoints ω ((SubOperation.toOperation σ).obj x)

/-- Its base. -/
abbrev partSpace.base (x : SubOperation π σ) : partSpace ω x ⟶ B :=
  operationPoints.base ω β _

/-- A map between the spaces of two parts with paths to it over a map of the parts, constant in
the base. -/
structure PartTransport {x y : SubOperation π σ} (f : x ⟶ y) where
  /-- The map of spaces. -/
  target : partSpace ω x ⟶ partSpace ω y
  /-- The paths. -/
  path : partSpace ω x ⊗ (Δ[1] : SSet.{w}) ⟶ W
  /-- They lie over the map of parts. -/
  path_toOperation : path ≫ ω = snd _ _ ≫ partEdge f ≫ nerveMap (SubOperation.toOperation σ)
  /-- They are constant in the base. -/
  path_base : path ≫ β = fst _ _ ≫ partSpace.base ω β x
  /-- They start at the point. -/
  ι₀_path : ι₀ ≫ path = pullback.snd _ _
  /-- They end at its image. -/
  ι₁_path : ι₁ ≫ path = target ≫ pullback.snd _ _

variable {ω β}

/-- The operation at a part. -/
@[reassoc]
theorem const_nerveMap_toOperation {K : SSet.{w}} (x : SubOperation π σ) :
    (SSet.const (nerveEquiv.symm x) : K ⟶ nerve (SubOperation π σ)) ≫
        nerveMap (SubOperation.toOperation σ) =
      SSet.const (nerveEquiv.symm ((SubOperation.toOperation σ).obj x)) :=
  (SSet.const_comp _ _).trans (congrArg SSet.const (ComposableArrows.ext₀ rfl))

/-- The points over a part lie over it. -/
theorem partVertex_toOperation (x : SubOperation π σ) :
    (fst (partSpace ω x) (Δ[0] : SSet.{w}) ≫ pullback.snd _ _) ≫ ω =
      snd _ _ ≫ partVertex x ≫ nerveMap (SubOperation.toOperation σ) := by
  rw [Category.assoc, ← pullback.condition]
  refine (Category.assoc _ _ _).symm.trans
    (congrArg₂ (· ≫ ·) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
      (const_nerveMap_toOperation x).symm)

/-- The value of a section at a part, as a point of the sections on its space. -/
def partValue (x : SubOperation π σ) (hs : IsCorrespondenceSection ω β p σ s) :
    (Δ[0] : SSet.{w}) ⟶
      (coCartesianSections p (partSpace.base ω β x ▷ NFin.{w}) : SSet.{w}) :=
  partsValue (partVertex x) (fst _ _ ≫ pullback.snd _ _) (partVertex_toOperation x) _
    (Category.assoc _ _ _) hs

namespace PartTransport

variable {x y : SubOperation π σ} {f : x ⟶ y} (h : PartTransport ω β f)

include h in
/-- The map of spaces lies over the base. -/
theorem target_base : h.target ≫ partSpace.base ω β y = partSpace.base ω β x := by
  have e := (congrArg (· ≫ β) h.ι₁_path).symm
  simp only [Category.assoc, h.path_base, ι₁_fst_assoc] at e
  exact e

/-- The arrow of sections of a transport. -/
def edgeValue (hs : IsCorrespondenceSection ω β p σ s) :
    (Δ[1] : SSet.{w}) ⟶
      (coCartesianSections p (partSpace.base ω β x ▷ NFin.{w}) : SSet.{w}) :=
  partsValue (partEdge f) h.path h.path_toOperation _ h.path_base hs

/-- It starts at the value at the first part. -/
theorem edgeValue_source (hs : IsCorrespondenceSection ω β p σ s) :
    SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) ≫ h.edgeValue hs =
      partValue x hs := by
  have e : partSpace ω x ◁ SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) =
      fst (partSpace ω x) (Δ[0] : SSet.{w}) ≫ ι₀ := by
    ext : 1 <;> simp
  have hv : (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) :
      (Δ[0] : SSet.{w}) ⟶ Δ[1]) ≫ partEdge f = partVertex x := by
    rw [SSet.const_comp, yonedaEquiv_symm_app_zero, (nerve.edgeMk f).src_eq]
  refine (partsValue_whiskerLeft (partEdge f) h.path h.path_toOperation _ h.path_base hs _
    (by rw [Category.assoc, h.path_toOperation, whiskerLeft_snd_assoc, Category.assoc])
    (by rw [Category.assoc, h.path_base, whiskerLeft_fst_assoc])).symm.trans ?_
  simp only [hv, e, Category.assoc, h.ι₀_path]
  rfl

/-- It ends at the pullback of the value at the second part. -/
theorem edgeValue_target (hs : IsCorrespondenceSection ω β p σ s) :
    SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) ≫ h.edgeValue hs =
      partValue y hs ≫ coCartesianSectionsRestrict p _ h.target ≫
        eqToHom (by rw [← MonoidalCategory.comp_whiskerRight, h.target_base]) := by
  have e : partSpace ω x ◁ SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) =
      fst (partSpace ω x) (Δ[0] : SSet.{w}) ≫ ι₁ := by
    ext : 1 <;> simp
  have hv : (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) :
      (Δ[0] : SSet.{w}) ⟶ Δ[1]) ≫ partEdge f = partVertex y := by
    rw [SSet.const_comp, yonedaEquiv_symm_app_one, (nerve.edgeMk f).tgt_eq]
  refine (partsValue_whiskerLeft (partEdge f) h.path h.path_toOperation _ h.path_base hs _
    (by rw [Category.assoc, h.path_toOperation, whiskerLeft_snd_assoc, Category.assoc])
    (by rw [Category.assoc, h.path_base, whiskerLeft_fst_assoc])).symm.trans ?_
  simp only [hv, e, Category.assoc, h.ι₁_path]
  have e' : h.target ▷ (Δ[0] : SSet.{w}) ≫ fst _ _ ≫ pullback.snd _ _ =
      fst (partSpace ω x) _ ≫ h.target ≫ pullback.snd _ _ := whiskerRight_fst_assoc _ _ _
  refine Eq.trans ?_ (partsValue_comp_restrict (partVertex y) _ (partVertex_toOperation y) _
    (Category.assoc _ _ _) hs h.target h.target_base
    (by rw [Category.assoc, partVertex_toOperation, whiskerRight_snd_assoc])
    (by rw [Category.assoc, Category.assoc, whiskerRight_fst_assoc, ← h.target_base]))
  simp only [e']

end PartTransport

end LanglandsSpectral
