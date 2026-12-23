import Canon.Lemmas.InfinityCat.CompactObjects.EventuallyTrivial
import Canon.Lemmas.InfinityCat.TriangleLift
import Canon.Lemmas.LanglandsSpectral.HK.Family.PartTransport

/-!
# Existence and composition of transports along maps of parts

Spaces that are covariant in the operations, and move in the base only as their algebras do, have
transports along every map of parts.  Transports along composable maps have a composite, whose
arrow of sections is the composite of the first arrow with the pullback of the second.

## Main results

* `LanglandsSpectral.exists_partTransport`: existence.
* `LanglandsSpectral.PartTransport.exists_isComposite`: composition, with
  `PartTransport.IsComposite.exists_triangle`: the triangle of arrows.
-/

universe w

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat

noncomputable section

namespace LanglandsSpectral

variable {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}} {n : ℕ} {σ : ComposableArrows O n}
  {B E W : SSet.{w}} {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B} {p : E ⟶ B ⊗ NFin.{w}}
  {s : partPoints ω σ ⟶ E}

/-- The start of a map of parts is its first part. -/
theorem ι₀_snd_partEdge {x y : SubOperation π σ} (f : x ⟶ y) (K : SSet.{w}) :
    (ι₀ : K ⟶ K ⊗ Δ[1]) ≫ snd _ _ ≫ partEdge f = SSet.const (nerveEquiv.symm x) := by
  rw [ι₀_snd_assoc, SSet.const_comp, yonedaEquiv_symm_app_zero, (nerve.edgeMk f).src_eq]

/-- **Transports exist** along every map of parts. -/
theorem exists_partTransport (hW : leftFibrations (lift ω β)) {x y : SubOperation π σ}
    (f : x ⟶ y) : Nonempty (PartTransport ω β f) := by
  obtain ⟨L, hL, h₀⟩ := hW.exists_homotopy_lift₀
    (lift (snd (partSpace ω x) Δ[1] ≫ partEdge f ≫ nerveMap (SubOperation.toOperation σ))
      (fst (partSpace ω x) Δ[1] ≫ partSpace.base ω β x)) (pullback.snd _ _) (by
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · simp only [Category.assoc, lift_fst]
        rw [← pullback.condition, reassoc_of% (ι₀_snd_partEdge f (partSpace ω x))]
        exact (SSet.comp_const _ _).trans (const_nerveMap_toOperation x).symm
      · simp only [Category.assoc, lift_snd, ι₀_fst_assoc])
  have hω : L ≫ ω =
      snd (partSpace ω x) Δ[1] ≫ partEdge f ≫ nerveMap (SubOperation.toOperation σ) := by
    simpa only [Category.assoc, lift_fst] using hL =≫ fst _ _
  refine ⟨⟨pullback.lift (SSet.stdSimplex.isTerminalObj₀.from _) (ι₁ ≫ L) ?_, L, hω, ?_, h₀,
    (pullback.lift_snd _ _ _).symm⟩⟩
  · rw [Category.assoc, hω, ι₁_snd_assoc, ← Category.assoc (SSet.const _) (partEdge f),
      SSet.const_comp _ (partEdge f), yonedaEquiv_symm_app_one, (nerve.edgeMk f).tgt_eq]
    exact (SSet.comp_const _ _).trans (const_nerveMap_toOperation y).symm
  · simpa only [Category.assoc, lift_snd] using hL =≫ snd _ _

namespace PartTransport

variable {x y z : SubOperation π σ} {f : x ⟶ y} {g : y ⟶ z}

/-- Two composable maps of parts as a triangle of parts. -/
abbrev partTriangle (f : x ⟶ y) (g : y ⟶ z) : (Δ[2] : SSet.{w}) ⟶ nerve (SubOperation π σ) :=
  (SSet.yonedaEquiv (X := nerve (SubOperation π σ)) (n := ⦋2⦌)).symm (ComposableArrows.mk₂ f g)

/-- The faces of the triangle are the two maps and their composite. -/
theorem δ_partTriangle (f : x ⟶ y) (g : y ⟶ z) :
    stdSimplex.δ 2 ≫ partTriangle f g = partEdge f ∧
      stdSimplex.δ 0 ≫ partTriangle f g = partEdge g ∧
      stdSimplex.δ 1 ≫ partTriangle f g = partEdge (f ≫ g) := by
  refine ⟨?_, ?_, ?_⟩ <;>
    refine (stdSimplex.δ_comp_yonedaEquiv_symm _ _).trans (congrArg _ ?_)
  · exact nerve.δ₂_mk₂_eq f g
  · exact nerve.δ₀_mk₂_eq f g
  · exact nerve.δ₁_mk₂_eq f g

/-- A transport along a composite is a *composite* of two transports when a triangle of paths over
the maps of parts, constant in the base, joins the path of the first, that of the second at its
target and that of the composite. -/
def IsComposite (h : PartTransport ω β f) (h' : PartTransport ω β g)
    (h'' : PartTransport ω β (f ≫ g)) : Prop :=
  h''.target = h.target ≫ h'.target ∧
    ∃ L : partSpace ω x ⊗ Δ[2] ⟶ W,
      L ≫ ω = snd _ _ ≫ partTriangle f g ≫ nerveMap (SubOperation.toOperation σ) ∧
      L ≫ β = fst _ _ ≫ partSpace.base ω β x ∧
      partSpace ω x ◁ stdSimplex.δ 2 ≫ L = h.path ∧
      partSpace ω x ◁ stdSimplex.δ 0 ≫ L = h.target ▷ Δ[1] ≫ h'.path ∧
      partSpace ω x ◁ stdSimplex.δ 1 ≫ L = h''.path

/-- **Transports compose.** -/
theorem exists_isComposite (hW : leftFibrations (lift ω β)) (h : PartTransport ω β f)
    (h' : PartTransport ω β g) : ∃ h'', IsComposite h h' h'' := by
  obtain ⟨t₂, t₀, t₁⟩ := δ_partTriangle f g
  let G : partSpace ω x ⊗ Δ[2] ⟶ nerve (Operation π) ⊗ B :=
    lift (snd _ _ ≫ partTriangle f g ≫ nerveMap (SubOperation.toOperation σ))
      (fst _ _ ≫ partSpace.base ω β x)
  let H₀ : partSpace ω x ⊗ Δ[1] ⟶ W := h.target ▷ Δ[1] ≫ h'.path
  have hH₀ω : H₀ ≫ ω = snd _ _ ≫ partEdge g ≫ nerveMap (SubOperation.toOperation σ) := by
    rw [Category.assoc, h'.path_toOperation, whiskerRight_snd_assoc]
  have hH₀β : H₀ ≫ β = fst _ _ ≫ partSpace.base ω β x := by
    rw [Category.assoc, h'.path_base, whiskerRight_fst_assoc, h.target_base]
  obtain ⟨L, hL, hL₂, hL₀⟩ := hW.exists_triangle_lift_one G h.path H₀ (by
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · simp only [G, Category.assoc, lift_fst, h.path_toOperation, whiskerLeft_snd_assoc,
          reassoc_of% t₂]
      · simp only [G, Category.assoc, lift_snd, h.path_base, whiskerLeft_fst_assoc]) (by
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · simp only [G, Category.assoc, lift_fst, hH₀ω, whiskerLeft_snd_assoc, reassoc_of% t₀]
      · simp only [G, Category.assoc, lift_snd, hH₀β, whiskerLeft_fst_assoc]) (by
      have e : (ι₀ : partSpace ω x ⟶ partSpace ω x ⊗ Δ[1]) ≫ h.target ▷ Δ[1] = h.target ≫ ι₀ := by
        ext : 1 <;> simp
      rw [h.ι₁_path, reassoc_of% e, h'.ι₀_path])
  have hLω : L ≫ ω = snd _ _ ≫ partTriangle f g ≫ nerveMap (SubOperation.toOperation σ) := by
    simpa only [G, Category.assoc, lift_fst] using hL =≫ fst _ _
  have hLβ : L ≫ β = fst _ _ ≫ partSpace.base ω β x := by
    simpa only [G, Category.assoc, lift_snd] using hL =≫ snd _ _
  let h'' : PartTransport ω β (f ≫ g) :=
    { target := h.target ≫ h'.target
      path := partSpace ω x ◁ stdSimplex.δ 1 ≫ L
      path_toOperation := by
        rw [Category.assoc, hLω, whiskerLeft_snd_assoc, reassoc_of% t₁]
      path_base := by rw [Category.assoc, hLβ, whiskerLeft_fst_assoc]
      ι₀_path := by
        rw [ι₀_whiskerLeft_δ_triangleVertex_assoc]
        refine Eq.trans ?_ h.ι₀_path
        rw [← hL₂, ι₀_whiskerLeft_δ_triangleVertex_assoc]
        rfl
      ι₁_path := by
        have e : (ι₁ : partSpace ω x ⟶ partSpace ω x ⊗ Δ[1]) ≫ h.target ▷ Δ[1] = h.target ≫ ι₁ := by
          ext : 1 <;> simp
        rw [Category.assoc, ← h'.ι₁_path, ← reassoc_of% e,
          ι₁_whiskerLeft_δ_triangleVertex_assoc]
        refine Eq.trans ?_ (congrArg (ι₁ ≫ ·) hL₀)
        rw [ι₁_whiskerLeft_δ_triangleVertex_assoc]
        rfl }
  exact ⟨h'', rfl, L, hLω, hLβ, hL₂, hL₀, rfl⟩

/-- **The arrow of a composite is the composite** of the first arrow with the pullback of the
second, by a triangle of sections. -/
theorem IsComposite.exists_triangle {h : PartTransport ω β f} {h' : PartTransport ω β g}
    {h'' : PartTransport ω β (f ≫ g)} (hc : IsComposite h h' h'')
    (hs : IsCorrespondenceSection ω β p σ s) :
    ∃ v : (Δ[2] : SSet.{w}) ⟶
        (coCartesianSections p (partSpace.base ω β x ▷ NFin.{w}) : SSet.{w}),
      stdSimplex.δ 2 ≫ v = h.edgeValue hs ∧
      stdSimplex.δ 0 ≫ v = h'.edgeValue hs ≫ coCartesianSectionsRestrict p _ h.target ≫
        eqToHom (by rw [← MonoidalCategory.comp_whiskerRight, h.target_base]) ∧
      stdSimplex.δ 1 ≫ v = h''.edgeValue hs := by
  obtain ⟨-, L, hLω, hLβ, hL₂, hL₀, hL₁⟩ := hc
  obtain ⟨t₂, t₀, t₁⟩ := δ_partTriangle f g
  have hH₀ω : (h.target ▷ Δ[1] ≫ h'.path) ≫ ω =
      snd _ _ ≫ partEdge g ≫ nerveMap (SubOperation.toOperation σ) := by
    rw [Category.assoc, h'.path_toOperation, whiskerRight_snd_assoc]
  have hH₀β : (h.target ▷ Δ[1] ≫ h'.path) ≫ β = fst _ _ ≫ partSpace.base ω β x := by
    rw [Category.assoc, h'.path_base, whiskerRight_fst_assoc, h.target_base]
  refine ⟨partsValue (partTriangle f g) L hLω _ hLβ hs, ?_, ?_, ?_⟩
  · refine (partsValue_whiskerLeft _ L hLω _ hLβ hs _
      (by rw [Category.assoc, hLω, whiskerLeft_snd_assoc, Category.assoc])
      (by rw [Category.assoc, hLβ, whiskerLeft_fst_assoc])).symm.trans ?_
    simp only [t₂, hL₂]
    rfl
  · refine (partsValue_whiskerLeft _ L hLω _ hLβ hs _
      (by rw [Category.assoc, hLω, whiskerLeft_snd_assoc, Category.assoc])
      (by rw [Category.assoc, hLβ, whiskerLeft_fst_assoc])).symm.trans ?_
    simp only [t₀, hL₀]
    exact partsValue_comp_restrict (partEdge g) h'.path h'.path_toOperation _ h'.path_base hs
      h.target h.target_base hH₀ω hH₀β
  · refine (partsValue_whiskerLeft _ L hLω _ hLβ hs _
      (by rw [Category.assoc, hLω, whiskerLeft_snd_assoc, Category.assoc])
      (by rw [Category.assoc, hLβ, whiskerLeft_fst_assoc])).symm.trans ?_
    simp only [t₁, hL₁]
    rfl

end PartTransport

end LanglandsSpectral
