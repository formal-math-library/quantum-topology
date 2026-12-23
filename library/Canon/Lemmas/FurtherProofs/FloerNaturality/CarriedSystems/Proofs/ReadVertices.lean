/-
The complexes of diagrams in a manifold, read in a transitive system on another surface.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.CarriedSystems.Proofs.CarriedStructures
import Canon.Lemmas.FurtherProofs.FloerNaturality.Readings.Proofs.SurfaceUniqueness

/-!
# Floer complexes in a transitive system

The surface of a diagram in a based manifold may be marked by the surface of another diagram `Q`,
so that its circles, in some order, are those of a vertex of a transitive system over `Q`.  Then
its Floer complex is a part of the complex of that vertex.  When the system of the structure on the
surface of the diagram is carried to that over `Q`, these parts do not depend on the vertex, and
the naturality maps on the surface are the identifications of the system over `Q`.

## Main definitions

* `FurtherProofs.FloerNaturality.IsReadVertex`: a vertex is read in a transitive system.
* `FurtherProofs.FloerNaturality.IsReadVertex.hom`: its complex in that of the system.

## Main results

* `FurtherProofs.FloerNaturality.IsReadVertex.mono_hom`: this is a monomorphism.
* `FurtherProofs.FloerNaturality.IsReadVertex.surface_comp_hom`: naturality maps on one surface.
* `FurtherProofs.FloerNaturality.IsReadVertex.hom_comp_vertexIso`: two readings.
* `FurtherProofs.FloerNaturality.exists_isReadVertex`: there are readings.
-/

open CategoryTheory Set Function HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
open FloerAnalysis.Isotopy (IsDiagramFamily withCircles)
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {X : BasedThreeManifold} {f : Flavour} {s : X.SpinClass} {Q : PointedDiagram}
  {m : Fin Q.k} {S : TupleSystem Q}
  {R : ∀ {N : ℕ}, Flavour → (Fin N → CircleFamily Q) → Set (Fin N) → Set (Fin N) → Prop}
  {a₀ b₀ : CircleFamily Q} [Fact (1 ≤ (3 : ℝ≥0∞))]

omit [Fact (1 ≤ (3 : ℝ≥0∞))] in
/-- What is carried by a composite is carried by its second map. -/
theorem carries_of_comp_eq {S₀ S₁ S₂ : Type*} [TopologicalSpace S₀] [TopologicalSpace S₁]
    [TopologicalSpace S₂] {n₀ n₁ n₂ : ℕ} {Ψ : S₀ → S₁} {ψ : S₁ → S₂} {κ : S₀ → S₂} (h : ψ ∘ Ψ = κ)
    {x : SymmetricProductSpace S₀ n₀} {y : SymmetricProductSpace S₁ n₁}
    {z : SymmetricProductSpace S₂ n₂} (hy : Carries Ψ x y) (hz : Carries κ x z) :
    Carries ψ y z := by
  obtain ⟨p, σ, rfl, rfl⟩ := hy
  obtain ⟨q, τ, hq, rfl⟩ := hz
  obtain ⟨π, rfl⟩ := (SymmetricProductSpace.mk_eq_mk_iff p q).1 hq.symm
  refine ⟨Ψ ∘ p ∘ σ, τ.trans (π.trans σ.symm), rfl, congrArg _ (funext fun i => ?_)⟩
  simp [← h]

/-- Each vertex is read over its own surface. -/
theorem exists_isReadBy (n : FloerVertex X f s) (hd : 0 < n.diagram.genus + 1 - 1)
    {χ : C(n.diagram.Surface, AddCircle (1 : ℝ)) →+ ℝ}
    (hχ : IsChernFunction n.diagram.inclusion X.orientation s χ) :
    ∃ (v : SpinVertex f s hd χ) (g : _), IsReadBy n v g := by
  have ho := isOver_self hd
  obtain ⟨-, ha, hb⟩ := isPair_of hd ho.lowerBody ho.upperBody ho.basepoint
  obtain ⟨Z, k, hk⟩ := ho.isRelatedPair.toIsPair.exists_isReading n n.inclusion_basepoint
    ho.lowerBody ho.upperBody ha hb
  obtain ⟨r, H⟩ : ∃ r, IsReading s ho.isRelatedPair.toIsPair n Z r k := hk n.path n.mem_generic
  exact ⟨ho.vertex hχ n.isAdmissible r, _, rfl, rfl, k, H, rfl⟩

/-- The diffeomorphism `ψ` carries the circles of the vertex `w` to those of the diagram of `n`, the
generators of `n` are read as tuples of `w`, and the path of `w` is a copy of that of `n`. -/
structure IsReadVertex (n : FloerVertex X f s)
    (ψ : Q.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ n.diagram.Surface) (w : CircleVertex m f S R a₀ b₀) :
    Prop where
  /-- The circles. -/
  marking : IsDiagramMarking (withCircles w.isLower w.isUpper w.crosses) n.diagram ψ
  /-- The generators. -/
  mem : ∀ (x : n.diagram.spinGenerators s) {y}, Carries ψ y x.1.1 → y ∈ S w.lower w.upper
  /-- The paths. -/
  path : ∃ k : w.surface.Carrier ≃ₜ n.diagram.Surface,
    (MDifferentiable 𝓘(ℂ) 𝓘(ℂ) k ∧ MDifferentiable 𝓘(ℂ) 𝓘(ℂ) k.symm) ∧
      (∀ p, k (w.surface.map p) = ψ p) ∧ IntertwinesPaths k w.path.2.1 n.path

namespace IsReadVertex

variable {n : FloerVertex X f s} {ψ : Q.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ n.diagram.Surface}
  {w : CircleVertex m f S R a₀ b₀} (hw : IsReadVertex n ψ w)
  {B : AnalyticDiagram X.orientation} {hd : 0 < B.genus + 1 - 1}
  {R₁ : ∀ {N : ℕ}, Flavour → (Fin N → CircleFamily (AnalyticBridge.pointed B hd)) → Set (Fin N) →
    Set (Fin N) → Prop} {a₁ b₁ : CircleFamily (AnalyticBridge.pointed B hd)}
  {v : CircleVertex (E := AnalyticBridge.pointed B hd) (0 : Fin 1) f (spinTuples s B) R₁ a₁ b₁}
  {k : v.surface.Carrier ≃ₜ n.diagram.Surface}
  (H : IsReading s ⟨v.isLower, v.isUpper, v.crosses⟩ n v.surface v.path k)
  {Ψ : B.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ Q.Surface}

include hw H

/-- **Readings of a vertex are carried to each other.** -/
theorem isCarriedVertex (hk : Q.k = 1) (hΨ : IsOrientationPreservingOn Ψ univ)
    (h : ∀ p, ψ (Ψ p) = k (v.surface.map p)) : IsCarriedVertex Ψ v w := by
  have hi : ψ ∘ Ψ = k ∘ v.surface.map := funext h
  have D : IsCarriedDiagram (withCircles v.isLower v.isUpper v.crosses)
      (withCircles w.isLower w.isUpper w.crosses) Ψ :=
    ⟨rfl, hk, hΨ, fun _ j => ψ.injective ((h _).trans (H.basepoint.trans
        (hw.marking.basepoint j).symm)),
      range_range_eq_of_inclusion ψ.injective hi (H.lower.trans hw.marking.lower.symm),
      range_range_eq_of_inclusion ψ.injective hi (H.upper.trans hw.marking.upper.symm)⟩
  refine ⟨D, fun x hx => ?_, ?_⟩
  · obtain ⟨e, he⟩ := H.exists_equiv
    exact hw.mem (e.symm ⟨x, hx⟩) (carries_of_comp_eq hi (D.carries_iff.2 rfl)
      ((he _ _).2 (e.apply_symm_apply ⟨x, hx⟩).symm))
  · obtain ⟨k', hk', hmap, hJ⟩ := hw.path
    have e₁ : B.genus + 1 - 1 = n.diagram.genus + 1 - 1 :=
      let ⟨π, _⟩ := H.exists_equiv_circles
      (Fin.equiv_iff_eq.1 ⟨π⟩).symm
    have e₂ : n.diagram.genus + 1 - 1 = Q.d := hw.marking.points_eq
    refine IsCopy.of_intertwinesPaths (κ := k.trans k'.symm)
      ⟨hk'.2.comp H.holomorphic.1, H.holomorphic.2.comp hk'.1⟩
      (fun p => k'.symm_apply_eq.2 ((h p).symm.trans (hmap _).symm)) ?_
    have h₁ := hJ.symm (exists_diffeomorph_carries_of_mdifferentiable hk'.1 hk'.2 e₂)
    have h₂ := (intertwinesPaths_castPath_self (S := w.surface.Carrier) D.d_eq w.path.2.1).symm
      (h := Homeomorph.refl _) (exists_diffeomorph_carries_of_mdifferentiable mdifferentiable_id
        mdifferentiable_id D.d_eq)
    have h₃ := H.path.comp h₁ (exists_diffeomorph_carries_of_mdifferentiable H.holomorphic.1
      H.holomorphic.2 e₁.symm) (exists_diffeomorph_carries_of_mdifferentiable (h := k'.symm) hk'.2
        hk'.1 e₂.symm)
    exact h₃.comp h₂ (exists_diffeomorph_carries_of_mdifferentiable (h := k.trans k'.symm)
      (hk'.2.comp H.holomorphic.1) (H.holomorphic.2.comp hk'.1) D.d_eq)
        (exists_diffeomorph_carries_of_mdifferentiable (h := Homeomorph.refl _)
          mdifferentiable_id mdifferentiable_id D.d_eq.symm)

omit H

/-- The generators of `n` as tuples of `w`. -/
def member (x : n.diagram.spinGenerators s) :
    {y : (withCircles w.isLower w.isUpper w.crosses).Generator | y.1 ∈ S w.lower w.upper} :=
  ⟨hw.marking.exists_generatorEquiv.choose x, hw.mem x
    ((hw.marking.exists_generatorEquiv.choose_spec x.1 _).2 rfl)⟩

/-- They are the tuples that are carried to the generators. -/
theorem carries_iff {x : n.diagram.spinGenerators s}
    {y : {y : (withCircles w.isLower w.isUpper w.crosses).Generator | y.1 ∈ S w.lower w.upper}} :
    Carries ψ y.1.1 x.1.1 ↔ y = hw.member x :=
  (hw.marking.exists_generatorEquiv.choose_spec x.1 y.1).trans
    ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩

include H

/-- **The map of the complexes.** -/
theorem comp_hom (hQ : IsSidedClass (E := AnalyticBridge.pointed B hd) (0 : Fin 1) (spinTuples s B)
      R₁) (hc : IsCarriedVertex Ψ v w) (h : ∀ p, ψ (Ψ p) = k (v.surface.map p)) :
    ∃ h₀ : IsEquivariantChainMap n.chainU n.chainDifferential w.complex.variableMap
        w.complex.differential (chainsOn (ZMod 2) f.levels hw.member),
      (VariableComplex.isoOfBijective (C := vertexComplex n) (C' := v.complex)
        H.isEquivariantChainMap.1 H.isEquivariantChainMap.2).hom ≫ hc.hom hQ =
          VariableComplex.homMk (C := vertexComplex n) (C' := w.complex) _ h₀ := by
  obtain ⟨e, he⟩ := H.exists_equiv
  have key : chainsOn (ZMod 2) f.levels (hc.diagram.member hc.mem) ∘ₗ LinearMap.id ∘ₗ
      readingMap s ⟨v.isLower, v.isUpper, v.crosses⟩ n (k ∘ v.surface.map) =
        chainsOn (ZMod 2) f.levels hw.member := by
    rw [show readingMap s ⟨v.isLower, v.isUpper, v.crosses⟩ n (k ∘ v.surface.map) =
      chainsOn (ZMod 2) f.levels e from levelMap_pointCoefficient_equiv e he f.levels]
    refine (Finsupp.lmapDomain_comp _ _ _ _).symm.trans (congrArg _ (funext fun x => ?_))
    exact Prod.ext (hw.carries_iff.1 (carries_of_comp_eq (funext h) (hc.diagram.carries_iff.2 rfl)
      ((he x.1 _).2 rfl))) rfl
  have h₁ : IsEquivariantChainMap n.chainU n.chainDifferential w.complex.variableMap
      w.complex.differential (chainsOn (ZMod 2) f.levels (hc.diagram.member hc.mem) ∘ₗ
        LinearMap.id ∘ₗ readingMap s ⟨v.isLower, v.isUpper, v.crosses⟩ n (k ∘ v.surface.map)) :=
    (hc.diagram.isEquivariantChainMap_chainsOn hc.mem 0 f m (hQ.isClassClosed v) w.path.2.1).comp
      ((IsCopy.isEquivariantChainMap_id (D := withCircles v.isLower v.isUpper v.crosses) 0
        hc.isCopy).comp H.isEquivariantChainMap.1)
  have h₂ : ∀ {φ φ' : n.Chains →ₗ[ZMod 2] w.complex.carrier} (e : φ = φ') (h₀ : _),
      VariableComplex.homMk (C := vertexComplex n) (C' := w.complex) φ h₀ =
        VariableComplex.homMk (C := vertexComplex n) (C' := w.complex) φ' (e ▸ h₀) := by
    rintro _ _ rfl _
    rfl
  exact ⟨_, h₂ key h₁⟩

omit H

/-- The chains of `n` are chains of `w`. -/
theorem isEquivariantChainMap (hk : Q.k = 1) :
    IsEquivariantChainMap n.chainU n.chainDifferential w.complex.variableMap w.complex.differential
      (chainsOn (ZMod 2) f.levels hw.member) := by
  have hd := hw.marking.genus_pos
  obtain ⟨χ, hχ⟩ := exists_isChernFunction_inclusion n.diagram s
  obtain ⟨v, g, -, -, k, H, rfl⟩ := exists_isReadBy n hd hχ
  have h : ∀ p, ψ (ψ.symm p) = k (v.surface.map p) := fun p =>
    (ψ.apply_symm_apply p).trans (n.diagram.isDiagram.complexStructure.isEmbedding.injective
      (congrFun H.inclusion p).symm)
  exact (hw.comp_hom H (isSidedClass_spinTuples hd hχ) (hw.isCarriedVertex H hk
    (MOV.isOrientationPreservingOn_symm hw.marking.orientation) h) h).choose

/-- **The complex of `n` in that of `w`.** -/
def hom (hk : Q.k = 1) : vertexComplex n ⟶ w.complex :=
  VariableComplex.homMk (C := vertexComplex n) (C' := w.complex) _ (hw.isEquivariantChainMap hk)

include H in
/-- It is the reading on any surface, carried along. -/
theorem comp_hom_eq (hk : Q.k = 1) (hQ : IsSidedClass (E := AnalyticBridge.pointed B hd) (0 : Fin 1)
      (spinTuples s B) R₁) (hc : IsCarriedVertex Ψ v w)
    (h : ∀ p, ψ (Ψ p) = k (v.surface.map p)) :
    (VariableComplex.isoOfBijective (C := vertexComplex n) (C' := v.complex)
      H.isEquivariantChainMap.1 H.isEquivariantChainMap.2).hom ≫ hc.hom hQ = hw.hom hk :=
  (hw.comp_hom H hQ hc h).choose_spec

/-- The reading of `n` over its own surface is carried to `w`. -/
theorem exists_isCarriedVertex (hk : Q.k = 1) (hd : 0 < n.diagram.genus + 1 - 1)
    {χ : C(n.diagram.Surface, AddCircle (1 : ℝ)) →+ ℝ} {v : SpinVertex f s hd χ} {g : _}
    (hg : IsReadBy n v g) : ∃ hc : IsCarriedVertex ψ.symm v w,
      ∀ hQ, g.hom ≫ hc.hom hQ = hw.hom hk := by
  obtain ⟨-, -, k, H, rfl⟩ := hg
  have h : ∀ p, ψ (ψ.symm p) = k (v.surface.map p) := fun p =>
    (ψ.apply_symm_apply p).trans (n.diagram.isDiagram.complexStructure.isEmbedding.injective
      (congrFun H.inclusion p).symm)
  have hc := hw.isCarriedVertex H hk (MOV.isOrientationPreservingOn_symm hw.marking.orientation) h
  exact ⟨hc, fun hQ => hw.comp_hom_eq H hk hQ hc h⟩

/-- **The complex of `n` is a part of that of `w`.** -/
theorem mono_hom (hk : Q.k = 1) : Mono (hw.hom hk) := by
  have hd := hw.marking.genus_pos
  obtain ⟨χ, hχ⟩ := exists_isChernFunction_inclusion n.diagram s
  obtain ⟨v, g, hg⟩ := exists_isReadBy n hd hχ
  obtain ⟨hc, h⟩ := hw.exists_isCarriedVertex hk hd hg
  have hQ := isSidedClass_spinTuples hd hχ
  have := hc.mono_hom hQ (hasReferences_spinTuples hd hχ)
  exact h hQ ▸ mono_comp g.hom (hc.hom hQ)

section System

variable {n' : FloerVertex X f s} {ψ' : Q.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ n'.diagram.Surface}
  {w' : CircleVertex m f S R a₀ b₀} (hw' : IsReadVertex n' ψ' w') (hk : Q.k = 1)
  {hd : 0 < n.diagram.genus + 1 - 1} {χ : C(n.diagram.Surface, AddCircle (1 : ℝ)) →+ ℝ}
  (hχ : IsChernFunction n.diagram.inclusion X.orientation s χ)
  (C : IsCarriedSystem (P := AnalyticBridge.pointed n.diagram hd) ψ.symm (0 : Fin 1)
    (spinTuples s n.diagram) (fun {_} => IsGuardedSetting χ (0 : Fin 1) n.diagram.lower
      n.diagram.upper) n.diagram.lower n.diagram.upper m S R a₀ b₀)
  (hR : IsSidedClass m S R) (hE : HasReferences m R a₀ b₀)
include hχ C

/-- **Naturality maps on one surface** are the identifications of the transitive system. -/
theorem surface_comp_hom {φ : n.Chains →ₗ[ZMod 2] n'.Chains} (hφ : IsSurfaceMap n n' φ) (h₀ : _)
    (hψ : n'.diagram.inclusion ∘ ψ' = n.diagram.inclusion ∘ ψ) :
    VariableComplex.homMk (C := vertexComplex n) (C' := vertexComplex n') φ h₀ ≫ hw'.hom hk =
      hw.hom hk ≫ (vertexIso hR hE w w').hom := by
  have hQ := isSidedClass_spinTuples hd hχ
  have hQR := hasReferences_spinTuples hd hχ
  obtain ⟨h₁, v, v', g, g', hg, ⟨hl, hu, k', H', rfl⟩, e⟩ :=
    hφ.isIdentification hQ hQR hχ (isOver_self hd)
  obtain ⟨hc, h⟩ := hw.exists_isCarriedVertex hk hd hg
  have h' : ∀ p, ψ' (ψ.symm p) = k' (v'.surface.map p) := fun p =>
    n'.diagram.isDiagram.complexStructure.isEmbedding.injective ((congrFun hψ _).trans
      ((congrArg n.diagram.inclusion (ψ.apply_symm_apply p)).trans (congrFun H'.inclusion p).symm))
  have hc' := hw'.isCarriedVertex H' hk (MOV.isOrientationPreservingOn_symm hw.marking.orientation)
    h'
  have hT := (C.commSq hQ hQR hR hE hc hc').w
  rw [← hw'.comp_hom_eq H' hk hQ hc' h', ← h hQ, ← Category.assoc]
  refine (congrArg (· ≫ hc'.hom hQ) e).trans ?_
  rw [Iso.trans_hom, Category.assoc, hT, Category.assoc]

omit hw' in
/-- **Two readings of one vertex** differ by the identification of the transitive system. -/
theorem hom_comp_vertexIso (hw' : IsReadVertex n ψ w') :
    hw.hom hk ≫ (vertexIso hR hE w w').hom = hw'.hom hk := by
  have hQ := isSidedClass_spinTuples hd hχ
  have hQR := hasReferences_spinTuples hd hχ
  obtain ⟨v, g, hg⟩ := exists_isReadBy n hd hχ
  obtain ⟨hc, h⟩ := hw.exists_isCarriedVertex hk hd hg
  obtain ⟨hc', h'⟩ := hw'.exists_isCarriedVertex hk hd hg
  have hT := (C.commSq hQ hQR hR hE hc hc').w
  rw [← h hQ, ← h' hQ, Category.assoc, ← hT, vertexIso_self]
  exact congrArg (g.hom ≫ ·) (Category.id_comp _)

end System

end IsReadVertex

/-- **Each vertex is read** in the system. -/
theorem exists_isReadVertex {n : FloerVertex X f s}
    {ψ : Q.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ n.diagram.Surface} (hk : Q.k = 1)
    (hψ : IsOrientationPreservingOn ψ univ) (hm : ψ (Q.w m) = n.diagram.basepoint)
    {hd : 0 < n.diagram.genus + 1 - 1} {χ : C(n.diagram.Surface, AddCircle (1 : ℝ)) →+ ℝ}
    (hχ : IsChernFunction n.diagram.inclusion X.orientation s χ)
    (C : IsCarriedSystem (P := AnalyticBridge.pointed n.diagram hd) ψ.symm (0 : Fin 1)
      (spinTuples s n.diagram) (fun {_} => IsGuardedSetting χ (0 : Fin 1) n.diagram.lower
        n.diagram.upper) n.diagram.lower n.diagram.upper m S R a₀ b₀) (hR : IsSidedClass m S R) :
    ∃ w : CircleVertex m f S R a₀ b₀, IsReadVertex n ψ w := by
  set D := AnalyticBridge.pointed n.diagram hd
  obtain ⟨v, g, hl, hu, k, H, -⟩ := exists_isReadBy n hd hχ
  have hid : k ∘ v.surface.map = id := funext fun p =>
    n.diagram.isDiagram.complexStructure.isEmbedding.injective (congrFun H.inclusion p)
  have hQD : Q.d = D.d := by
    have h1 := Q.isOfType.genus_unique (D.isOfType.of_homeomorph ψ.symm.toHomeomorph)
    have h2 := Q.d_add_one
    have h3 := D.d_add_one
    have h4 : D.k = 1 := rfl
    omega
  have hm' : ψ.symm (D.w (0 : Fin 1)) = Q.w m := ψ.toEquiv.symm_apply_eq.2 hm.symm
  have ha := isDiagramFamily_imageCircles hQD rfl hk hm' v.isLower
  have hb := isDiagramFamily_imageCircles hQD rfl hk hm' v.isUpper
  have ea := range_imageCircles (Φ := ψ.symm) hQD v.lower
  have eb := range_imageCircles (Φ := ψ.symm) hQD v.upper
  have hs : R f ![imageCircles ψ.symm hQD v.lower, imageCircles ψ.symm hQD v.upper] {0} {1} :=
    C.setting v.isSetting (Fin.forall_fin_two.2 ⟨ha, hb⟩) (Fin.forall_fin_two.2 ⟨ea, eb⟩)
  have hx := (hR.isSided hs).choose.crosses 0 1 (by decide)
  have hk' : Subsingleton (Fin Q.k) := by rw [hk]; infer_instance
  have D' : IsDiagramMarking (withCircles ha hb hx) n.diagram ψ :=
    ⟨hψ, fun j => Subsingleton.elim m j ▸ hm,
      (range_range_symm_comp ψ.symm.toEquiv ea).trans (congrArg (fun φ => range fun i =>
        range (φ ∘ v.lower i)) hid.symm |>.trans H.lower),
      (range_range_symm_comp ψ.symm.toEquiv eb).trans (congrArg (fun φ => range fun i =>
        range (φ ∘ v.upper i)) hid.symm |>.trans H.upper)⟩
  obtain ⟨e, he⟩ := H.exists_equiv
  refine ⟨⟨_, _, ha, hb, hx, C.lower v.related_lower ha ea, C.upper v.related_upper hb eb, hs,
    D'.surface, D'.vertexDatum _⟩, D', fun x y hy => ?_, Homeomorph.refl _,
    ⟨mdifferentiable_id, mdifferentiable_id⟩, fun _ => rfl, D'.intertwinesPaths n.path⟩
  have h := ((he x (e x)).2 rfl).trans (Carries.symm (h := ψ.toHomeomorph) hy)
  rw [hid] at h
  exact C.mem v.isLower v.isUpper v.crosses v.related_lower v.related_upper ha hb ea eb (e x).1.2
    (e x).2 h

end FurtherProofs.FloerNaturality
