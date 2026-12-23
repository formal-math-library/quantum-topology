/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.BunG.StackAtlas.Disjoint
import Canon.Lemmas.FurtherProofs.BasicBundle.SchematicDescent
import Canon.Lemmas.FurtherProofs.BasicBundle.TangentSmooth
import Mathlib.AlgebraicGeometry.AlgClosed.Basic

/-!
# Smooth charts of a stack and deformations

An object of a smooth stack over a scheme smooth over an algebraically closed field is a smooth
chart near a rational point exactly if all first-order deformations of its restriction to that
point are pulled back from it.

## Main results

* `ClassicalLanglands.exists_opens_isSchematicAt_smooth`
* `ClassicalLanglands.exists_span_of_points`
-/

noncomputable section

universe w u

open CategoryTheory Limits AlgebraicGeometry
open CategoryTheory.Functor CategoryTheory.Functor.IsFiberedInGroupoids

namespace AlgebraicGeometry

variable {k : Type u} [Field k] [IsAlgClosed k] {X Y : Scheme.{u}}

/-- Every nonempty open set of a scheme locally of finite type over an algebraically closed field
has a rational point. -/
theorem exists_point_mem (q : X ⟶ Spec (.of k)) [LocallyOfFiniteType q] {V : Set X}
    (hV : IsLocallyClosed V) (hne : V.Nonempty) :
    ∃ z : Spec (.of k) ⟶ X, z ≫ q = 𝟙 _ ∧ ∀ s, z s ∈ V := by
  have := LocallyOfFiniteType.jacobsonSpace q
  obtain ⟨y, hy, (hy' : IsClosed {y})⟩ := nonempty_inter_closedPoints hne hV
  exact ⟨pointOfClosedPoint q y hy', pointOfClosedPoint_comp q y hy', fun s => by
    rwa [pointOfClosedPoint_apply]⟩

/-- A rational point that is the image of a point of an open set is the image of a rational point
of this set. -/
theorem exists_point_mem_comp_eq (f : X ⟶ Y) [LocallyOfFiniteType f] {V : X.Opens} {x : X}
    (hx : x ∈ V) {u : Spec (.of k) ⟶ Y} {s : Spec (.of k)} (hs : f x = u s) :
    ∃ z : Spec (.of k) ⟶ X, z ≫ f = u ∧ ∀ s, z s ∈ V := by
  obtain ⟨y, hy, -⟩ := Scheme.Pullback.exists_preimage_pullback x s hs
  obtain ⟨z, hz, hzV⟩ := exists_point_mem (pullback.snd f u) (V := pullback.fst f u ⁻¹ᵁ V)
    (pullback.fst f u ⁻¹ᵁ V).2.isLocallyClosed ⟨y, by
      change pullback.fst f u y ∈ V
      rwa [hy]⟩
  exact ⟨z ≫ pullback.fst f u, by rw [Category.assoc, pullback.condition, ← Category.assoc, hz,
    Category.id_comp], fun s => hzV s⟩

end AlgebraicGeometry

namespace ClassicalLanglands

variable {k : Type u} [Field k] {𝒳 : Type w} [Category.{u} 𝒳]
  {p : 𝒳 ⥤ Over (Spec (CommRingCat.of k))}

variable (p) in
/-- The first-order deformations of the restriction of `x` to the rational point `u` of its base
are pulled back from `x`. -/
def LiftsDeformations (x : 𝒳) (u : pointBase k ⟶ p.obj x) : Prop :=
  ∀ ⦃P₀ P : 𝒳⦄ (j : P₀ ⟶ P) (i : P₀ ⟶ x), p.IsHomLift (squareZeroPoint k k) j →
    p.IsHomLift u i → ∃ f : P ⟶ x, j ≫ f = i

variable [p.IsFiberedInGroupoids]

/-- It is enough to lift the deformations of one object over the point. -/
theorem liftsDeformations_of_deformation {x P₀ : 𝒳} {u : pointBase k ⟶ p.obj x} (i : P₀ ⟶ x)
    [p.IsHomLift u i] (h : ∀ d : Deformation (M := k) p P₀, ∃ f : d.obj ⟶ x, d.incl ≫ f = i) :
    LiftsDeformations p x u := by
  intro Q₀ P j i' hj hi'
  have h₀ : p.obj P₀ = pointBase k := IsHomLift.domain_eq p u i
  have h₀' : p.obj Q₀ = pointBase k := IsHomLift.domain_eq p u i'
  obtain ⟨e, ⟨he, hei⟩, -⟩ := existsUnique_lift i' i (eqToHom (h₀.trans h₀'.symm)) (by
    rw [IsHomLift.fac' p u i, IsHomLift.fac' p u i']
    simp)
  have : IsIso (p.map e) := by rw [he]; infer_instance
  have : IsIso e := isIso_of_isIso_map (p := p) e
  have hd : p.IsHomLift (squareZeroPoint k k) (e ≫ j) := by
    refine IsHomLift.of_fac' _ _ _ h₀ (IsHomLift.codomain_eq p (squareZeroPoint k k) j) ?_
    rw [p.map_comp, he, IsHomLift.fac' p (squareZeroPoint k k) j]
    simp
  obtain ⟨f, hf⟩ := h ⟨P, e ≫ j, inferInstance⟩
  exact ⟨f, (cancel_epi e).1 (by rw [← Category.assoc, hf, hei])⟩

/-- **Deformations lift along a map smooth at the point.** -/
theorem exists_hom_of_mem_smoothLocus {b c P₀ P : 𝒳} (ψ : c ⟶ b)
    [LocallyOfFinitePresentation (p.map ψ).left] (j : P₀ ⟶ P)
    (hj : p.IsHomLift (squareZeroPoint k k) j) (i : P₀ ⟶ c) (g : P ⟶ b) (hg : j ≫ g = i ≫ ψ)
    (hz : ∀ s, (p.map i).left s ∈ (p.map ψ).left.smoothLocus) :
    ∃ f : P ⟶ c, j ≫ f = i ∧ f ≫ ψ = g := by
  have h₀ : p.obj P₀ = pointBase k := IsHomLift.domain_eq p (squareZeroPoint k k) j
  have h₁ : p.obj P = squareZeroBase k k := IsHomLift.codomain_eq p (squareZeroPoint k k) j
  have hpj : squareZeroPoint k k ≫ eqToHom h₁.symm = eqToHom h₀.symm ≫ p.map j := by
    rw [IsHomLift.fac' p (squareZeroPoint k k) j]
    simp
  let z : pointBase k ⟶ p.obj c := eqToHom h₀.symm ≫ p.map i
  let u : squareZeroBase k k ⟶ p.obj b := eqToHom h₁.symm ≫ p.map g
  have hu : squareZeroPoint k k ≫ u = z ≫ p.map ψ := by
    rw [← Category.assoc, hpj, Category.assoc, Category.assoc, ← p.map_comp, ← p.map_comp, hg]
  obtain ⟨v, hv, hvψ⟩ := exists_tangent_lift (p.map ψ).left (z := z.left) (u := u.left)
    (fun s => by
      rw [Over.comp_left, Scheme.Hom.comp_apply]
      exact hz _)
    (congrArg (fun m => m.left) hu)
  let vB : squareZeroBase k k ⟶ p.obj c := Over.homMk v (by
    rw [← Over.w (p.map ψ), ← Category.assoc, hvψ, Over.w])
  have hvB : vB ≫ p.map ψ = u := Over.OverMorphism.ext hvψ
  have hvz : squareZeroPoint k k ≫ vB = z := Over.OverMorphism.ext hv
  obtain ⟨f, ⟨hf, hfψ⟩, -⟩ := existsUnique_lift ψ g (eqToHom h₁ ≫ vB) (by
    rw [Category.assoc, hvB, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp])
  refine ⟨f, hom_ext (p := p) ψ ?_ (by rw [Category.assoc, hfψ, hg]), hfψ⟩
  have hj' : p.map j ≫ eqToHom h₁ = eqToHom h₀ ≫ squareZeroPoint k k := by
    rw [IsHomLift.fac' p (squareZeroPoint k k) j]
    simp
  rw [p.map_comp, hf, ← Category.assoc, hj', Category.assoc, hvz, eqToHom_trans_assoc,
    eqToHom_refl, Category.id_comp]

/-- **Lifting at smooth points of the product with an atlas.** Let `c` be the product of `x` with an
atlas `a`. If `c ⟶ a` is smooth at a rational point, the deformations of the restriction of `x` to
the image of this point are pulled back from `x`. -/
theorem liftsDeformations_of_mem_smoothLocus {x a c : 𝒳}
    (ha : p.IsSchematicAt (@Smooth ⊓ @Surjective) a) {φ : c ⟶ x} {ψ : c ⟶ a}
    [LocallyOfFinitePresentation (p.map ψ).left] {z : pointBase k ⟶ p.obj c}
    (hz : ∀ s, z.left s ∈ (p.map ψ).left.smoothLocus) :
    LiftsDeformations p x (z ≫ p.map φ) := by
  intro P₀ P j i hj hi
  have h₀ : p.obj P₀ = pointBase k := IsHomLift.domain_eq p (squareZeroPoint k k) j
  -- the object over the point of the product
  obtain ⟨i', ⟨hi', hi'φ⟩, -⟩ := existsUnique_lift φ i (eqToHom h₀ ≫ z) (by
    rw [IsHomLift.fac' p (z ≫ p.map φ) i]
    simp)
  -- the deformation maps to the atlas
  obtain ⟨e, εa, εP, ⟨he⟩, hsm, -⟩ := ha P
  obtain ⟨l, hl₁, hl₂⟩ := BinaryFan.IsLimit.lift' he (i' ≫ ψ) j
  have : Smooth (p.map εP).left := hsm
  obtain ⟨g, hg, -⟩ := exists_hom_of_mem_smoothLocus εP j hj l (𝟙 P)
    ((Category.comp_id _).trans hl₂.symm) fun s => by
      rw [Scheme.Hom.smoothLocus_eq_top]
      trivial
  obtain ⟨f, hf, -⟩ := exists_hom_of_mem_smoothLocus ψ j hj i' (g ≫ εa)
    (by rw [← Category.assoc, hg]; exact hl₁) fun s => by
      rw [hi', Over.comp_left, Scheme.Hom.comp_apply]
      exact hz _
  exact ⟨f ≫ φ, by rw [← Category.assoc, hf, hi'φ]⟩

/-- The converse: if the deformations are pulled back from `x`, the map `c ⟶ a` is smooth at the
rational point. -/
theorem mem_smoothLocus_of_liftsDeformations {x a c : 𝒳} {φ : c ⟶ x} {ψ : c ⟶ a}
    (hc : IsLimit (BinaryFan.mk φ ψ)) [Smooth (p.obj a).hom] [Smooth (p.obj c).hom]
    [LocallyOfFinitePresentation (p.map ψ).left] {z : pointBase k ⟶ p.obj c}
    (h : LiftsDeformations p x (z ≫ p.map φ)) (s : Spec (.of k)) :
    z.left s ∈ (p.map ψ).left.smoothLocus := by
  have : Smooth ((p.map ψ).left ≫ (p.obj a).hom) := by
    rw [Over.w]
    infer_instance
  refine mem_smoothLocus_of_tangent (p.map ψ).left (p.obj a).hom z.left
    (by rw [Over.w, Over.w]; rfl) (fun u huk hu => ?_) s
  -- the deformation given by a tangent vector of the atlas
  let u' : squareZeroBase k k ⟶ p.obj a := Over.homMk u huk
  have hu' : squareZeroPoint k k ≫ u' = z ≫ p.map ψ := Over.OverMorphism.ext hu
  let P : 𝒳 := restrict p a u'
  have hP : p.obj P = squareZeroBase k k := restrict_obj p a u'
  let j₀ : pointBase k ⟶ p.obj P := squareZeroPoint k k ≫ eqToHom hP.symm
  let P₀ : 𝒳 := restrict p P j₀
  have hP₀ : p.obj P₀ = pointBase k := restrict_obj p P j₀
  let j : P₀ ⟶ P := restrictMap p P j₀
  have hpj : p.map j = eqToHom hP₀ ≫ squareZeroPoint k k ≫ eqToHom hP.symm := map_restrictMap p P j₀
  have hj : p.IsHomLift (squareZeroPoint k k) j := IsHomLift.of_fac' _ _ _ hP₀ hP hpj
  let r : P ⟶ a := restrictMap p a u'
  have hr : p.map r = eqToHom hP ≫ u' := map_restrictMap p a u'
  obtain ⟨i, ⟨hi, hiψ⟩, -⟩ := existsUnique_lift ψ (j ≫ r) (eqToHom hP₀ ≫ z) (by
    rw [p.map_comp, hpj, hr, Category.assoc, ← hu']
    simp)
  have hiφ : p.IsHomLift (z ≫ p.map φ) (i ≫ φ) :=
    IsHomLift.of_fac' _ _ _ hP₀ rfl (by rw [p.map_comp, hi]; simp)
  obtain ⟨f, hf⟩ := h j (i ≫ φ) hj hiφ
  obtain ⟨l, hl₁, hl₂⟩ := BinaryFan.IsLimit.lift' hc f r
  replace hl₁ : l ≫ φ = f := hl₁
  replace hl₂ : l ≫ ψ = r := hl₂
  have hjl : j ≫ l = i := BinaryFan.IsLimit.hom_ext hc
    ((Category.assoc _ _ _).trans ((congrArg (j ≫ ·) hl₁).trans hf))
    ((Category.assoc _ _ _).trans ((congrArg (j ≫ ·) hl₂).trans hiψ.symm))
  let v : squareZeroBase k k ⟶ p.obj c := eqToHom hP.symm ≫ p.map l
  have hv : squareZeroPoint k k ≫ v = z := by
    have : eqToHom hP₀ ≫ squareZeroPoint k k ≫ v = eqToHom hP₀ ≫ z := by
      rw [← hi, ← hjl, p.map_comp, hpj]
      simp [v]
    exact (cancel_epi _).1 this
  have hvψ : v ≫ p.map ψ = u' := by
    rw [Category.assoc, ← p.map_comp, hl₂, hr, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  exact ⟨v.left, congrArg (fun m => m.left) hv, congrArg (fun m => m.left) hvψ⟩

omit [p.IsFiberedInGroupoids] in
/-- A deformation has only one point. -/
theorem surjective_map_left {P₀ P : 𝒳} (j : P₀ ⟶ P) (hj : p.IsHomLift (squareZeroPoint k k) j) :
    Function.Surjective (p.map j).left := by
  have h₀ : p.obj P₀ = pointBase k := IsHomLift.domain_eq p (squareZeroPoint k k) j
  have h₁ : p.obj P = squareZeroBase k k := IsHomLift.codomain_eq p (squareZeroPoint k k) j
  have e : eqToHom h₀.symm ≫ p.map j ≫ eqToHom h₁ = squareZeroPoint k k :=
    (IsHomLift.fac p (squareZeroPoint k k) j).symm
  intro t
  obtain ⟨s, hs⟩ := surjective_dualNumbersPoint ((eqToHom h₁).left t)
  refine ⟨(eqToHom h₀.symm).left s, ?_⟩
  have : IsIso (eqToHom h₁).left := inferInstanceAs (IsIso ((Over.forget _).map (eqToHom h₁)))
  refine (eqToHom h₁).left.injective ?_
  rw [← hs, ← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, ← Over.comp_left, ← Over.comp_left]
  exact congrArg (fun m : pointBase k ⟶ squareZeroBase k k => m.left s)
    ((Category.assoc _ _ _).trans e)

/-- Lifting deformations is a property of the restriction to an open part of the base. -/
theorem LiftsDeformations.of_isOpenImmersion {x x' : 𝒳} (m : x' ⟶ x)
    [IsOpenImmersion (p.map m).left] {u : pointBase k ⟶ p.obj x'}
    (h : LiftsDeformations p x (u ≫ p.map m)) : LiftsDeformations p x' u := by
  intro P₀ P j i hj hi
  have h₀ : p.obj P₀ = pointBase k := IsHomLift.domain_eq p (squareZeroPoint k k) j
  have h₁ : p.obj P = squareZeroBase k k := IsHomLift.codomain_eq p (squareZeroPoint k k) j
  obtain ⟨f, hf⟩ := h j (i ≫ m) hj (IsHomLift.of_fac' _ _ _ h₀ rfl (by
    rw [p.map_comp, IsHomLift.fac' p u i]
    simp))
  obtain ⟨f', hf'⟩ := exists_lift_of_range_subset (p := p) m f (by
    rintro _ ⟨t, rfl⟩
    obtain ⟨s, rfl⟩ := surjective_map_left j hj t
    rw [← Scheme.Hom.comp_apply, ← Over.comp_left, ← p.map_comp, hf, p.map_comp, Over.comp_left,
      Scheme.Hom.comp_apply]
    exact ⟨_, rfl⟩)
  have : Mono (p.map m).left := inferInstance
  exact ⟨f', hom_ext_of_mono (p := p) m (by rw [Category.assoc, hf', hf])⟩

omit [p.IsFiberedInGroupoids] in
/-- The product of an object with a smooth atlas. -/
theorem exists_product_atlas {a : 𝒳} (ha : p.IsSchematicAt (@Smooth ⊓ @Surjective) a)
    [Smooth (p.obj a).hom] (x : 𝒳) [Smooth (p.obj x).hom] :
    ∃ (c : 𝒳) (φ : c ⟶ x) (ψ : c ⟶ a), Nonempty (IsLimit (BinaryFan.mk φ ψ)) ∧
      Smooth (p.map φ).left ∧ Surjective (p.map φ).left ∧ Smooth (p.obj c).hom ∧
        LocallyOfFinitePresentation (p.map ψ).left := by
  obtain ⟨c, ψ, φ, ⟨hc⟩, hsm, hsurj⟩ := ha x
  have : Smooth (p.map φ).left := hsm
  have hcs : Smooth (p.obj c).hom := by
    rw [← Over.w (p.map φ)]
    infer_instance
  have : LocallyOfFiniteType ((p.map ψ).left ≫ (p.obj a).hom) := by
    rw [Over.w]
    infer_instance
  have : LocallyOfFiniteType (p.map ψ).left := locallyOfFiniteType_of_comp _ (p.obj a).hom
  have : IsLocallyNoetherian (p.obj a).left := LocallyOfFiniteType.isLocallyNoetherian (p.obj a).hom
  exact ⟨c, φ, ψ, ⟨BinaryFan.isLimitFlip hc⟩, hsm, hsurj, hcs, inferInstance⟩

variable [IsAlgClosed k]

set_option backward.isDefEq.respectTransparency.types false in
/-- **Smooth charts and deformations.** In a smooth stack over an algebraically closed field the
rational points at which the deformations are pulled back from `x` are those of an open set, over
which `x` is a smooth chart. -/
theorem exists_opens_isSchematicAt_smooth (hΔ : p.HasSchematicDiagonal ⊤) {a : 𝒳}
    (ha : p.IsSchematicAt (@Smooth ⊓ @Surjective) a) [Smooth (p.obj a).hom] (x : 𝒳)
    [Smooth (p.obj x).hom] :
    ∃ U : (p.obj x).left.Opens,
      (∀ u : pointBase k ⟶ p.obj x, (∀ s, u.left s ∈ U) ↔ LiftsDeformations p x u) ∧
        ∀ (x' : 𝒳) (m : x' ⟶ x), IsOpenImmersion (p.map m).left →
          Set.range (p.map m).left ⊆ U → p.IsSchematicAt @Smooth x' := by
  obtain ⟨c, φ, ψ, ⟨hc⟩, hφ, hφs, hcs, hψ⟩ := exists_product_atlas ha x
  let U : (p.obj x).left.Opens :=
    ⟨(p.map φ).left '' (p.map ψ).left.smoothLocus, (p.map φ).left.isOpenMap _
      (p.map ψ).left.smoothLocus.2⟩
  have key (u : pointBase k ⟶ p.obj x) : (∀ s, u.left s ∈ U) ↔ LiftsDeformations p x u := by
    refine ⟨fun h => ?_, fun h s => ?_⟩
    · obtain ⟨v, hv, hvu⟩ := h (IsLocalRing.closedPoint k)
      obtain ⟨z, hz, hzV⟩ := exists_point_mem_comp_eq (p.map φ).left hv hvu
      let z' : pointBase k ⟶ p.obj c := Over.homMk z (by
        rw [← Over.w (p.map φ), ← Category.assoc, hz, Over.w])
      have hz' : z' ≫ p.map φ = u := Over.OverMorphism.ext hz
      exact hz' ▸ liftsDeformations_of_mem_smoothLocus ha (φ := φ) (ψ := ψ) (z := z') hzV
    · obtain ⟨v, hv⟩ := (p.map φ).left.surjective (u.left s)
      obtain ⟨z, hz, -⟩ := exists_point_mem_comp_eq (p.map φ).left (V := ⊤) (x := v) trivial hv
      let z' : pointBase k ⟶ p.obj c := Over.homMk z (by
        rw [← Over.w (p.map φ), ← Category.assoc, hz, Over.w])
      have hz' : z' ≫ p.map φ = u := Over.OverMorphism.ext hz
      refine ⟨z s, mem_smoothLocus_of_liftsDeformations hc (z := z') (hz' ▸ h) s, ?_⟩
      rw [← Scheme.Hom.comp_apply, hz]
  refine ⟨U, key, fun x' m hm hU => ?_⟩
  have : Smooth (p.obj x').hom := by
    rw [← Over.w (p.map m)]
    infer_instance
  obtain ⟨c', φ', ψ', ⟨hc'⟩, hφ', -, hcs', hψ'⟩ := exists_product_atlas ha x'
  have : IsZariskiLocalAtTarget @Smooth.{u} :=
    HasRingHomProperty.instIsZariskiLocalAtTarget (P := @Smooth.{u})
  refine isSchematicAt_of_atlas hΔ ha hc' (Scheme.Hom.smoothLocus_eq_top_iff.1 ?_)
  by_contra hne
  obtain ⟨z, hz, hzV⟩ := exists_point_mem (p.obj c').hom
    (V := ((p.map ψ').left.smoothLocus : Set (p.obj c').left)ᶜ)
    (p.map ψ').left.smoothLocus.2.isClosed_compl.isLocallyClosed (by
      rw [Set.nonempty_compl]
      exact fun h => hne (SetLike.coe_injective h))
  let z' : pointBase k ⟶ p.obj c' := Over.homMk z hz
  refine hzV (IsLocalRing.closedPoint k)
    (mem_smoothLocus_of_liftsDeformations hc' (z := z') (.of_isOpenImmersion m ((key _).1 ?_)) _)
  exact fun s => hU ⟨_, rfl⟩

/-- **Smooth charts that meet all rational points are jointly surjective.** -/
theorem exists_span_of_points {a : 𝒳} (ha : p.IsSchematicAt (@Smooth ⊓ @Surjective) a)
    [LocallyOfFiniteType (p.obj a).hom] {ι : Type*} {x : ι → 𝒳}
    (hx : ∀ i, p.IsSchematicAt @Smooth (x i))
    (h : ∀ P₀ : 𝒳, p.obj P₀ = pointBase k → ∃ i, Nonempty (P₀ ⟶ x i)) (t : 𝒳)
    (s : (p.obj t).left) :
    ∃ (i : ι) (c : 𝒳) (_ : c ⟶ x i) (g : c ⟶ t), s ∈ Set.range (p.map g).left := by
  choose c φ ψ hc hψ using fun i => hx i a
  let W : Set (p.obj a).left := ⋃ i, Set.range (p.map (ψ i)).left
  have hW : IsOpen W := isOpen_iUnion fun i =>
    have : Smooth (p.map (ψ i)).left := hψ i
    (p.map (ψ i)).left.isOpenMap.isOpen_range
  have huniv : W = Set.univ := by
    by_contra hne
    obtain ⟨z, hz, hzW⟩ := exists_point_mem (p.obj a).hom (V := Wᶜ)
      hW.isClosed_compl.isLocallyClosed (Set.nonempty_compl.2 hne)
    let z' : pointBase k ⟶ p.obj a := Over.homMk z hz
    obtain ⟨i, ⟨f⟩⟩ := h (restrict p a z') (restrict_obj p a z')
    obtain ⟨l, -, hl⟩ := BinaryFan.IsLimit.lift' (hc i).some f (restrictMap p a z')
    let m : pointBase k ⟶ p.obj (c i) := eqToHom (restrict_obj p a z').symm ≫ p.map l
    have e : m ≫ p.map (ψ i) = z' := by
      rw [Category.assoc, ← p.map_comp, show l ≫ ψ i = restrictMap p a z' from hl,
        map_restrictMap, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    let s₀ : Spec (CommRingCat.of k) := IsLocalRing.closedPoint k
    exact hzW s₀ (Set.mem_iUnion.2 ⟨i, m.left s₀,
      congrArg (fun f : pointBase k ⟶ p.obj a => f.left s₀) e⟩)
  obtain ⟨d, δa, δt, -, -, hsurj⟩ := ha t
  obtain ⟨y, rfl⟩ := hsurj.surj s
  obtain ⟨i, v, hv⟩ := Set.mem_iUnion.1 (huniv.ge (Set.mem_univ ((p.map δa).left y)))
  obtain ⟨e, φe, ψe, ⟨he⟩, -⟩ := hx i d
  obtain ⟨n, hn₁, hn₂⟩ := BinaryFan.IsLimit.lift' (hc i).some φe (ψe ≫ δa)
  obtain ⟨w, -, hw⟩ := Scheme.exists_preimage_of_isPullback
    (isPullback_map_left (p := p) (hc i).some he δa hn₁ hn₂) v y hv
  exact ⟨i, e, φe, ψe ≫ δt, w, by
    rw [p.map_comp, Over.comp_left, Scheme.Hom.comp_apply, hw]⟩

end ClassicalLanglands
