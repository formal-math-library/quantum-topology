/-
Naturality maps on one surface are unique up to homotopy.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Potentials.Proofs.CopiedVertices
import Canon.Lemmas.FurtherProofs.FloerNaturality.Readings.Proofs.ContinuationReading
import Canon.Lemmas.FurtherProofs.FloerNaturality.Readings.Proofs.RelatedDiagrams
import Canon.Lemmas.FurtherProofs.FloerNaturality.Readings.Proofs.SmallPerturbation
import Canon.Lemmas.FurtherProofs.FloerNaturality.Readings.Proofs.VertexReading
import Canon.Lemmas.FurtherProofs.FloerNaturality.SpinReferences.Proofs.SpinSettings
import Canon.Lemmas.FurtherProofs.FloerNaturality.SpinReferences.Proofs.SpinSteps

/-!
# Uniqueness of naturality maps on one surface

The complexes of the diagrams on one embedded Heegaard surface are read over one copy of the
surface, where the complexes of related families of circles form a transitive system.  The maps of
the moves on the surface are the identifications of this system, so that all composites of such maps
with the same ends are homotopic.

## Main definitions

* `FurtherProofs.FloerNaturality.SpinVertex`: the vertices of the transitive system.
* `FurtherProofs.FloerNaturality.IsReadBy`: the vertices that read the complex of a diagram.
* `FurtherProofs.FloerNaturality.IsIdentification`: the maps that are identifications.

## Main results

* `FurtherProofs.FloerNaturality.IsSurfaceMap.isIdentification`: naturality maps on one surface.
* `FurtherProofs.FloerNaturality.IsSurfaceMap.areHomotopic`: they are unique up to homotopy.
-/

open CategoryTheory Set Function HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
open FloerAnalysis.Isotopy (IsDiagramFamily)
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {X : BasedThreeManifold} {f : Flavour} {s : X.SpinClass}
  {B : AnalyticDiagram X.orientation} {hd : 0 < B.genus + 1 - 1}

section Readings

variable {a b : Fin (B.genus + 1 - 1) → Circle → B.Surface} {h : IsPair hd a b}
  {n n' : FloerVertex X f s} {Z Z' : MarkedSurface B.Surface} {r : PathDatum (h.generators s) Z}
  {r' : PathDatum (h.generators s) Z'} {k : Z.Carrier ≃ₜ n.diagram.Surface}

/-- Two readings of a vertex are the same map of the surfaces. -/
theorem IsReading.comp_map_eq {k' : Z'.Carrier ≃ₜ n.diagram.Surface} (H : IsReading s h n Z r k)
    (H' : IsReading s h n Z' r' k') : k ∘ Z.map = k' ∘ Z'.map :=
  funext fun p => n.diagram.isDiagram.complexStructure.isEmbedding.injective
    ((congrFun H.inclusion p).trans (congrFun H'.inclusion p).symm)

/-- Readings of two records of a vertex are copies of each other. -/
theorem IsReading.isCopy {k' : Z'.Carrier ≃ₜ n'.diagram.Surface} (H : IsReading s h n Z r k)
    (H' : IsReading s h n' Z' r' k') {κ : n.diagram.Surface ≃ₜ n'.diagram.Surface}
    (hι : n'.diagram.inclusion ∘ κ = n.diagram.inclusion) (hκ : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) κ)
    (hκ' : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) κ.symm) (hJ : IntertwinesPaths κ n.path n'.path) :
    IsCopy r.2.1 r'.2.1 := by
  obtain ⟨π, -⟩ := H.exists_equiv_circles
  obtain ⟨π', -⟩ := H'.exists_equiv_circles
  have e := Fin.equiv_iff_eq.1 ⟨π⟩
  have e' := Fin.equiv_iff_eq.1 ⟨π'⟩
  have h₁ := exists_diffeomorph_carries_of_mdifferentiable H.holomorphic.1 H.holomorphic.2 e
  have h₂ := exists_diffeomorph_carries_of_mdifferentiable hκ hκ' (e'.trans e.symm)
  refine IsCopy.of_intertwinesPaths (κ := (k.trans κ).trans k'.symm)
    ⟨H'.holomorphic.2.comp (hκ.comp H.holomorphic.1),
      (H.holomorphic.2.comp hκ').comp H'.holomorphic.1⟩
    (fun p => k'.symm_apply_eq.2 (n'.diagram.isDiagram.complexStructure.isEmbedding.injective
      ((congrFun hι _).trans ((congrFun H.inclusion p).trans (congrFun H'.inclusion p).symm)))) ?_
  exact (H.path.comp hJ h₁ h₂).comp (H'.path.symm (exists_diffeomorph_carries_of_mdifferentiable
    H'.holomorphic.1 H'.holomorphic.2 e')) (exists_diffeomorph_carries_of_mdifferentiable
      (h := k.trans κ) (hκ.comp H.holomorphic.1) (H.holomorphic.2.comp hκ') e')
        (exists_diffeomorph_carries_of_mdifferentiable (h := k'.symm) H'.holomorphic.2
          H'.holomorphic.1 e'.symm)

/-- The readings of two records of one diagram have the same generators. -/
theorem IsReading.comp_sameGenerators {k' : Z'.Carrier ≃ₜ n'.diagram.Surface}
    (H : IsReading s h n Z r k) (H' : IsReading s h n' Z' r' k')
    {κ : n.diagram.Surface ≃ₜ n'.diagram.Surface}
    (hκ : IsImageDiagram (Diffeomorph.refl (𝓡 3) X.carrier ∞) n.diagram n'.diagram κ) :
    readingMap s h n' (k' ∘ Z'.map) ∘ₗ sameGenerators f s κ = readingMap s h n (k ∘ Z.map) := by
  obtain ⟨e₀, he₀⟩ := exists_equiv_spinGenerators s hκ
  obtain ⟨e, he⟩ := H.exists_equiv
  obtain ⟨e', he'⟩ := H'.exists_equiv
  have hk : κ ∘ k ∘ Z.map = k' ∘ Z'.map := funext fun p =>
    n'.diagram.isDiagram.complexStructure.isEmbedding.injective
      ((congrFun hκ.2.2.2.1 _).trans ((congrFun H.inclusion p).trans
        (congrFun H'.inclusion p).symm))
  have hx : ∀ x, e' (e₀ x) = e x := fun x =>
    ((he' _ _).1 (hk ▸ ((he x _).2 rfl).comp ((he₀ x _).2 rfl))).symm
  rw [show readingMap s h n (k ∘ Z.map) = relabel (ZMod 2) f.levels e from
      levelMap_pointCoefficient_equiv e he f.levels,
    show readingMap s h n' (k' ∘ Z'.map) = relabel (ZMod 2) f.levels e' from
      levelMap_pointCoefficient_equiv e' he' f.levels,
    show sameGenerators f s κ = relabel (ZMod 2) f.levels e₀ from
      levelMap_pointCoefficient_equiv e₀ he₀ f.levels]
  refine (Finsupp.lmapDomain_comp _ _ _ _).symm.trans (congrArg _ (funext fun x => ?_))
  exact Prod.ext (hx x.1) rfl

end Readings

variable {χ : C(B.Surface, AddCircle (1 : ℝ)) →+ ℝ} [Fact (1 ≤ (3 : ℝ≥0∞))]

variable (f s hd χ) in
/-- The vertices of the transitive system of one structure on the surface of `B`. -/
abbrev SpinVertex : Type 1 :=
  CircleVertex (E := AnalyticBridge.pointed B hd) (0 : Fin 1) f (spinTuples s B)
    (fun {_} => IsGuardedSetting χ (0 : Fin 1) B.lower B.upper) B.lower B.upper

/-- The vertex of a path for the circles of an admissible diagram. -/
abbrev IsOver.vertex {D : AnalyticDiagram X.orientation} (h : IsOver hd D)
    (hχ : IsChernFunction B.inclusion X.orientation s χ) (ha : D.IsAdmissibleFor f s)
    {Z : MarkedSurface B.Surface} (r : PathDatum (h.isRelatedPair.toIsPair.generators s) Z) :
    SpinVertex f s hd χ :=
  ⟨lowerOf hd D, upperOf hd D, h.isRelatedPair.lower, h.isRelatedPair.upper,
    h.isRelatedPair.crosses, h.lower_rel, h.upper_rel, h.isSetting hχ ha, Z, r⟩

/-- The circles of a vertex. -/
theorem SpinVertex.isPair (v : SpinVertex f s hd χ) : IsPair hd v.lower v.upper :=
  ⟨v.isLower, v.isUpper, v.crosses⟩

/-- The vertex `v` has the chosen circles of `n` and reads its path, and `g` is the identification
of their complexes. -/
def IsReadBy (n : FloerVertex X f s) (v : SpinVertex f s hd χ) (g : vertexComplex n ≅ v.complex) :
    Prop :=
  v.lower = lowerOf hd n.diagram ∧ v.upper = upperOf hd n.diagram ∧
    ∃ (k : v.surface.Carrier ≃ₜ n.diagram.Surface)
      (H : IsReading s (SpinVertex.isPair v) n v.surface v.path k),
      g = VariableComplex.isoOfBijective H.isEquivariantChainMap.1 H.isEquivariantChainMap.2

variable {n n' : FloerVertex X f s}
  (hQ : IsSidedClass (E := AnalyticBridge.pointed B hd) (0 : Fin 1) (spinTuples s B)
    fun {_} => IsGuardedSetting χ (0 : Fin 1) B.lower B.upper)
  (hR : HasReferences (E := AnalyticBridge.pointed B hd) (0 : Fin 1)
    (fun {_} => IsGuardedSetting χ (0 : Fin 1) B.lower B.upper) B.lower B.upper)

/-- **Readings differ by the identification of their vertices.** -/
theorem IsReadBy.trans_vertexIso {v v' : SpinVertex f s hd χ} {g g'} (h : IsReadBy n v g)
    (h' : IsReadBy n v' g') : g ≪≫ vertexIso hQ hR v v' = g' := by
  obtain ⟨a, b, ha, hb, hx, hra, hrb, hs, Z, r⟩ := v
  obtain ⟨a', b', ha', hb', hx', hra', hrb', hs', Z', r'⟩ := v'
  obtain ⟨h1, h2, k, H, rfl⟩ := h
  obtain ⟨h1', h2', k', H', rfl⟩ := h'
  dsimp only at h1 h2 h1' h2'
  subst h1 h2 h1' h2'
  have hc : IsCopy r.2.1 r'.2.1 := H.isCopy H' (κ := .refl _) rfl mdifferentiable_id
    mdifferentiable_id (intertwinesPaths_castPath_self rfl _)
  refine Iso.ext ?_
  obtain ⟨h₀, e⟩ := vertexIso_eq_homMk_id hQ hR ⟨_, _, ha, hb, hx, hra, hrb, hs, Z, r⟩ r' hc
  rw [Iso.trans_hom]
  refine Eq.trans (congrArg (CategoryStruct.comp (VariableComplex.isoOfBijective
    H.isEquivariantChainMap.1 H.isEquivariantChainMap.2).hom) e) ?_
  refine (VariableComplex.homMk_comp H.isEquivariantChainMap.1 _).trans ?_
  refine (VariableComplex.homMk_eq_iff _ H'.isEquivariantChainMap.1).2 ?_
  have e₁ := (LinearMap.id_comp (readingMap s ⟨ha, hb, hx⟩ n (k ∘ Z.map))).trans
    (congrArg (readingMap s ⟨ha, hb, hx⟩ n) (H.comp_map_eq H'))
  exact e₁ ▸ H'.isEquivariantChainMap.1.homotopic

variable (n n') in
/-- The map `φ` is the identification of two vertices that read its ends. -/
def IsIdentification (φ : n.Chains →ₗ[ZMod 2] n'.Chains) : Prop :=
  ∃ (hφ : IsEquivariantChainMap n.chainU n.chainDifferential n'.chainU n'.chainDifferential φ)
    (v v' : SpinVertex f s hd χ) (g : _) (g' : _), IsReadBy n v g ∧ IsReadBy n' v' g' ∧
      CategoryStruct.comp (VariableComplex.homMk (C := vertexComplex n) (C' := vertexComplex n') φ
        hφ) g'.hom = (g ≪≫ vertexIso hQ hR v v').hom

/-- A map between two vertices with given readings. -/
theorem isIdentification_of_eq {v v' : SpinVertex f s hd χ} (h1 : v.lower = lowerOf hd n.diagram)
    (h2 : v.upper = upperOf hd n.diagram) (h1' : v'.lower = lowerOf hd n'.diagram)
    (h2' : v'.upper = upperOf hd n'.diagram) {k k'}
    (H : IsReading s (SpinVertex.isPair v) n v.surface v.path k)
    (H' : IsReading s (SpinVertex.isPair v') n' v'.surface v'.path k') {φ₁ h₁}
    (e : (vertexIso hQ hR v v').hom = VariableComplex.homMk (C := v.complex) (C' := v'.complex) φ₁
      h₁) {φ : n.Chains →ₗ[ZMod 2] n'.Chains}
    (hφ : IsEquivariantChainMap n.chainU n.chainDifferential n'.chainU n'.chainDifferential φ)
    (h : AreEquivariantlyHomotopic n.chainU n.chainDifferential v'.complex.variableMap
      v'.complex.differential (readingMap s (SpinVertex.isPair v') n' (k' ∘ v'.surface.map) ∘ₗ φ)
        (φ₁ ∘ₗ readingMap s (SpinVertex.isPair v) n (k ∘ v.surface.map))) :
    IsIdentification n n' hQ hR φ := by
  refine ⟨hφ, v, v', _, _, ⟨h1, h2, k, H, rfl⟩, ⟨h1', h2', k', H', rfl⟩, ?_⟩
  refine Eq.trans ?_ (congrArg (CategoryStruct.comp (VariableComplex.isoOfBijective
    H.isEquivariantChainMap.1 H.isEquivariantChainMap.2).hom) e).symm
  exact (VariableComplex.homMk_eq_iff (H'.isEquivariantChainMap.1.comp hφ)
    (h₁.comp H.isEquivariantChainMap.1)).2 h

/-- Homotopy inverses of identifications. -/
theorem IsIdentification.symm {φ : n.Chains →ₗ[ZMod 2] n'.Chains}
    {ψ : n'.Chains →ₗ[ZMod 2] n.Chains} (h : IsIdentification n n' hQ hR φ)
    (hψ : n.IsHomotopyInverse n' φ ψ) : IsIdentification n' n hQ hR ψ := by
  obtain ⟨hφ, v, v', g, g', hg, hg', e⟩ := h
  exact ⟨hψ.2.1, v', v, g', g, hg', hg, (CommSq.horiz_inv (f := VariableComplex.isoMk
    (C := vertexComplex n) (C' := vertexComplex n') hψ) (i := vertexIso hQ hR v v') ⟨e⟩).w.trans
      (congrArg (g'.hom ≫ ·) ((isEdgeRelation_vertexIso hQ hR).inv (g := vertexIso hQ hR v v')
        rfl).symm)⟩

variable {hQ hR} in
/-- Composites of identifications. -/
theorem IsIdentification.trans {n'' : FloerVertex X f s} {φ : n.Chains →ₗ[ZMod 2] n'.Chains}
    {φ' : n'.Chains →ₗ[ZMod 2] n''.Chains} (h : IsIdentification n n' hQ hR φ)
    (h' : IsIdentification n' n'' hQ hR φ') : IsIdentification n n'' hQ hR (φ' ∘ₗ φ) := by
  obtain ⟨hφ, v, v₁, g, g₁, hg, hg₁, e⟩ := h
  obtain ⟨hφ', v₂, v', g₂, g', hg₂, hg', e'⟩ := h'
  refine ⟨hφ'.comp hφ, v, v', g, g', hg, hg', ?_⟩
  have e₁ := congrArg (· ≫ (vertexIso hQ hR v₁ v').hom) e
  simp only [← hg₁.trans_vertexIso hQ hR hg₂, Iso.trans_assoc, vertexIso_trans] at e'
  simp only [Iso.trans_hom, Category.assoc, ← vertexIso_trans hQ hR v v₁ v'] at e₁ e' ⊢
  exact ((Category.assoc (VariableComplex.homMk _ hφ) (VariableComplex.homMk _ hφ') g'.hom).trans
    (congrArg (CategoryStruct.comp (VariableComplex.homMk _ hφ)) e')).trans e₁

variable {hQ hR} in
/-- Identifications of the same vertices are homotopic. -/
theorem IsIdentification.areHomotopic {φ ψ : n.Chains →ₗ[ZMod 2] n'.Chains}
    (h : IsIdentification n n' hQ hR φ) (h' : IsIdentification n n' hQ hR ψ) :
    n.AreHomotopic n' φ ψ := by
  obtain ⟨hφ, v, v', g, g', hg, hg', e⟩ := h
  obtain ⟨hψ, v₁, v₁', g₁, g₁', hg₁, hg₁', e'⟩ := h'
  have e₁ := congrArg (· ≫ (vertexIso hQ hR v' v₁').hom) e
  rw [← hg.trans_vertexIso hQ hR hg₁, ← hg'.trans_vertexIso hQ hR hg₁'] at e'
  rw [Iso.trans_assoc, vertexIso_trans] at e'
  rw [← Iso.trans_hom, Iso.trans_assoc, vertexIso_trans, Category.assoc, ← Iso.trans_hom] at e₁
  exact (VariableComplex.homMk_eq_iff hφ hψ).1 ((cancel_mono _).1 (e₁.trans e'.symm))

variable (hχ : IsChernFunction B.inclusion X.orientation s χ)
include hχ

/-- **Changes of the upper circles.** -/
theorem isIdentification_upper (σ : UpperTriangleStep f s n.diagram n.path n'.diagram n'.path)
    {φ : n.Chains →ₗ[ZMod 2] n'.Chains} (hφ : IsUpperChainMap n n' σ φ)
    (ho : IsOver hd n.diagram) : IsIdentification n n' hQ hR φ := by
  have ho' := (isOver_upper σ).1 ho
  have hB := ho.basepoint.symm.trans n.inclusion_basepoint
  obtain ⟨hp, ha, hb⟩ := isPair_of hd ho.lowerBody ho.upperBody ho.basepoint
  obtain ⟨hp', ha', hb'⟩ := isPair_of hd ho'.lowerBody ho'.upperBody ho'.basepoint
  have hlower : (range fun i => range (n.diagram.inclusion ∘ n.diagram.lower i)) =
      range fun i => range (n'.diagram.inclusion ∘ n'.diagram.lower i) := by
    simpa using FloerTheory.TriangleEdges.image_family_eq σ.inclusion_eq.1 σ.lower_eq
  have hthird : (range fun i => range (n.diagram.inclusion ∘ σ.third i)) =
      range fun i => range (n'.diagram.inclusion ∘ n'.diagram.upper i) := by
    simpa using FloerTheory.TriangleEdges.image_family_eq σ.inclusion_eq.1 σ.upper_eq
  have hl : lowerOf hd n.diagram = lowerOf hd n'.diagram := congrArg (familyOf hd) hlower
  have hc := areFamilies_third hd ho.lowerBody ho.upperBody ho.basepoint σ.toTripleData hp'.upper
    (hb'.trans hthird.symm)
  have hguard := isGuardedSetting_upper hχ hc ho.lowerBody ho.upperBody ho.basepoint σ ho.lower_rel
    ho.upper_rel ho'.upper_rel ha hb hb'
  have hp₂ : IsPair hd (lowerOf hd n.diagram) (upperOf hd n'.diagram) := hl ▸ hp'
  have hs₂ := ho'.isSetting hχ n'.isAdmissible
  rw [← hl] at hs₂
  obtain ⟨Z, r, q, k, k', Δ, φ₁, H, H', hr, hq, hrule, hhom⟩ :=
    exists_isUpperRule hc hB hp hp₂ hφ ho.lowerBody ho.upperBody ha hb hb'
  obtain ⟨Φ, -, -⟩ := exists_marking hd ho.lowerBody ho.upperBody
  have hd' : 0 < n.diagram.genus + 1 - 1 := by
    rwa [FloerTheory.TriangleEdges.genus_eq_of_homeomorph Φ.toHomeomorph]
  obtain ⟨_, _, _, _, _, _, hφ'⟩ := exists_upperTriangles hd' hφ
  let v : SpinVertex f s hd χ := ⟨lowerOf hd n.diagram, upperOf hd n.diagram, hp.lower, hp.upper,
    hp.crosses, ho.lower_rel, ho.upper_rel, ho.isSetting hχ n.isAdmissible, Z, r⟩
  obtain ⟨h₁, e⟩ := upperHom_eq_homMk hc (i := 0) (j := 1) (l := 2) (hi := hp.lower)
    (hj := hp.upper) (hl := hp'.upper) (hij := hp.crosses) (hil := hp₂.crosses) (hQ.isSided hguard)
    (by decide) (by decide) (by decide) hr hq hrule
  exact isIdentification_of_eq hQ hR (v := v) (v' := ⟨lowerOf hd n.diagram, upperOf hd n'.diagram,
    hp.lower, hp'.upper, hp₂.crosses, ho.lower_rel, ho'.upper_rel, hs₂, Z, q⟩) rfl rfl hl rfl H H'
    (((isEdgeRelation_vertexIso hQ hR).upper v q (hQ.isSided hguard) hguard).trans e) hφ'.1 hhom

/-- **Changes of the lower circles.** -/
theorem isIdentification_lower (σ : LowerTriangleStep f s n.diagram n.path n'.diagram n'.path)
    {φ : n.Chains →ₗ[ZMod 2] n'.Chains} (hφ : IsLowerChainMap n n' σ φ)
    (ho : IsOver hd n.diagram) : IsIdentification n n' hQ hR φ := by
  have ho' := (isOver_lower σ).1 ho
  have hB := ho.basepoint.symm.trans n.inclusion_basepoint
  obtain ⟨hp, ha, hb⟩ := isPair_of hd ho.lowerBody ho.upperBody ho.basepoint
  obtain ⟨hp', ha', hb'⟩ := isPair_of hd ho'.lowerBody ho'.upperBody ho'.basepoint
  have hupper : (range fun i => range (n.diagram.inclusion ∘ n.diagram.upper i)) =
      range fun i => range (n'.diagram.inclusion ∘ n'.diagram.upper i) := by
    simpa using FloerTheory.TriangleEdges.image_family_eq σ.inclusion_eq.1 σ.upper_eq
  have hthird : (range fun i => range (n.diagram.inclusion ∘ σ.third i)) =
      range fun i => range (n'.diagram.inclusion ∘ n'.diagram.lower i) := by
    simpa using FloerTheory.TriangleEdges.image_family_eq σ.inclusion_eq.1 σ.lower_eq
  have hu : upperOf hd n.diagram = upperOf hd n'.diagram := congrArg (familyOf hd) hupper
  have hc : AreFamilies (AnalyticBridge.pointed B hd)
      ![lowerOf hd n'.diagram, lowerOf hd n.diagram, upperOf hd n.diagram] := by
    convert (areFamilies_third hd ho.lowerBody ho.upperBody ho.basepoint σ.toTripleData
      hp'.lower (ha'.trans hthird.symm)).comp (e := ![2, 0, 1]) (by decide) (by norm_num) using 1
    funext a
    fin_cases a <;> rfl
  have hguard := isGuardedSetting_lower hχ hc ho.lowerBody ho.upperBody ho.basepoint σ ho'.lower_rel
    ho.lower_rel ho.upper_rel ha' ha hb
  have hp₂ : IsPair hd (lowerOf hd n'.diagram) (upperOf hd n.diagram) := hu ▸ hp'
  have hs₂ := ho'.isSetting hχ n'.isAdmissible
  rw [← hu] at hs₂
  obtain ⟨Z, r, q, k, k', Δ, φ₁, H, H', hr, hq, hrule, hhom⟩ :=
    exists_isLowerRule hc hB hp hp₂ hφ ho.lowerBody ho.upperBody ha' ha hb
  obtain ⟨Φ, -, -⟩ := exists_marking hd ho.lowerBody ho.upperBody
  have hd' : 0 < n.diagram.genus + 1 - 1 := by
    rwa [FloerTheory.TriangleEdges.genus_eq_of_homeomorph Φ.toHomeomorph]
  obtain ⟨_, _, _, _, _, _, hφ'⟩ := exists_lowerTriangles hd' hφ
  let v : SpinVertex f s hd χ := ⟨lowerOf hd n.diagram, upperOf hd n.diagram, hp.lower, hp.upper,
    hp.crosses, ho.lower_rel, ho.upper_rel, ho.isSetting hχ n.isAdmissible, Z, r⟩
  obtain ⟨h₁, e⟩ := lowerHom_eq_homMk hc (i := 0) (j := 1) (l := 2) (hi := hp'.lower)
    (hj := hp.lower) (hl := hp.upper) (hjl := hp.crosses) (hil := hp₂.crosses) (hQ.isSided hguard)
    (by decide) (by decide) (by decide) hr hq hrule
  exact isIdentification_of_eq hQ hR (v := v) (v' := ⟨lowerOf hd n'.diagram, upperOf hd n.diagram,
    hp'.lower, hp.upper, hp₂.crosses, ho'.lower_rel, ho.upper_rel, hs₂, Z, q⟩) rfl rfl rfl hu H H'
    (((isEdgeRelation_vertexIso hQ hR).lower v q (hQ.isSided hguard) hguard).trans e) hφ'.1 hhom

/-- **Other records of one diagram** with the same complex. -/
theorem isIdentification_same {κ : n.diagram.Surface ≃ₜ n'.diagram.Surface}
    (hκ : IsImageDiagram (Diffeomorph.refl (𝓡 3) X.carrier ∞) n.diagram n'.diagram κ)
    {φ : n.Chains →ₗ[ZMod 2] n'.Chains} (hφ : n.AreHomotopic n' φ (sameGenerators f s κ))
    (ho : IsOver hd n.diagram)
    (h : ∀ {Z Z'} {r : PathDatum (ho.isRelatedPair.toIsPair.generators s) Z}
      {r' : PathDatum (ho.isRelatedPair.toIsPair.generators s) Z'} {k k'},
      IsReading s ho.isRelatedPair.toIsPair n Z r k →
      IsReading s ho.isRelatedPair.toIsPair n' Z' r' k' →
      ∃ hid, (vertexIso hQ hR (ho.vertex hχ n.isAdmissible r)
        (ho.vertex hχ n.isAdmissible r')).hom = VariableComplex.homMk
          (C := (ho.vertex hχ n.isAdmissible r).complex)
          (C' := (ho.vertex hχ n.isAdmissible r').complex) (LinearMap.id (R := ZMod 2)
            (M := ho.isRelatedPair.toIsPair.generators s × f.levels →₀ ZMod 2)) hid) :
    IsIdentification n n' hQ hR φ := by
  obtain ⟨h₁, hl, hu⟩ := isOver_image (hd := hd) hκ
  have ho' := h₁.1 ho
  have hB := ho.basepoint.symm.trans n.inclusion_basepoint
  obtain ⟨-, ha, hb⟩ := isPair_of hd ho.lowerBody ho.upperBody ho.basepoint
  obtain ⟨-, ha', hb'⟩ := isPair_of hd ho'.lowerBody ho'.upperBody ho'.basepoint
  rw [← hl] at ha'
  rw [← hu] at hb'
  obtain ⟨Z, k, hk⟩ := ho.isRelatedPair.toIsPair.exists_isReading n hB ho.lowerBody ho.upperBody ha
    hb
  obtain ⟨Z', k', hk'⟩ := ho.isRelatedPair.toIsPair.exists_isReading n' hB ho'.lowerBody
    ho'.upperBody ha' hb'
  obtain ⟨r, H⟩ : ∃ r, IsReading s ho.isRelatedPair.toIsPair n Z r k := hk n.path n.mem_generic
  obtain ⟨r', H'⟩ : ∃ r', IsReading s ho.isRelatedPair.toIsPair n' Z' r' k' :=
    hk' n'.path n'.mem_generic
  obtain ⟨hid, e⟩ := h H H'
  exact isIdentification_of_eq hQ hR rfl rfl hl hu H H' e hφ.1 (Eq.mp
    (congrArg (AreEquivariantlyHomotopic _ _ _ _ _) (H.comp_sameGenerators H' hκ))
      (hφ.comp_left H'.isEquivariantChainMap.1))

/-- **Other records** of a diagram with its path. -/
theorem isIdentification_record {κ : n.diagram.Surface ≃ₜ n'.diagram.Surface}
    (hκ : IsTransport (Diffeomorph.refl (𝓡 3) X.carrier ∞) n.diagram n.path n'.diagram n'.path κ)
    {φ : n.Chains →ₗ[ZMod 2] n'.Chains} (hφ : n.AreHomotopic n' φ (sameGenerators f s κ))
    (ho : IsOver hd n.diagram) : IsIdentification n n' hQ hR φ := by
  refine isIdentification_same hQ hR hχ hκ.1 hφ ho fun {Z Z' r r' k k'} H H' => ?_
  have hc : IsCopy r.2.1 r'.2.1 := H.isCopy H' hκ.1.2.2.2.1 hκ.2.1 hκ.2.2.1 hκ.2.2.2
  exact vertexIso_eq_homMk_id hQ hR (ho.vertex hχ n.isAdmissible r) r' hc

/-- **Changes through regular choices.** -/
theorem isIdentification_perturbation
    (hs : AreJoinedByRegularChoices s n.diagram n.path n'.diagram n'.path)
    {κ : n.diagram.Surface ≃ₜ n'.diagram.Surface}
    (hκ : IsImageDiagram (Diffeomorph.refl (𝓡 3) X.carrier ∞) n.diagram n'.diagram κ)
    {φ : n.Chains →ₗ[ZMod 2] n'.Chains} (hφ : n.AreHomotopic n' φ (sameGenerators f s κ))
    (ho : IsOver hd n.diagram) : IsIdentification n n' hQ hR φ := by
  refine isIdentification_same hQ hR hχ hκ hφ ho fun {Z Z' r r' k k'} H H' => ?_
  have hq := ho.isSetting hχ hs.1
  have hst := (hQ.isSided hq).isStrong (i := 0) (j := 1) (ha := ho.isRelatedPair.lower)
    (hb := ho.isRelatedPair.upper) (hx := ho.isRelatedPair.crosses) rfl rfl
  obtain ⟨hid, e⟩ := transport_eq_homMk_id_of_joined (f := f) hst.1 hst.2 hs H H'
  exact ⟨hid, ((isEdgeRelation_vertexIso hQ hR).transport (ho.vertex hχ n.isAdmissible r) r'
    (hk := rfl) (hS := hst.1) (hord := hst.2) hq).trans e⟩

/-- **Maps of families over the strip.** -/
theorem isIdentification_of_isStripFamily {J : n.diagram.StructurePath}
    {hJ : J ∈ GenericPaths n.diagram} {T : ℝ}
    {U : Set (EndomorphismField 𝓘(ℝ, Fin (n.diagram.genus + 1 - 1) → ℂ) n.diagram.SymProduct)}
    {K : StripFamily 𝓘(ℝ, Fin (n.diagram.genus + 1 - 1) → ℂ) n.diagram.SymProduct}
    (hK : IsStripFamily (range ∘ n.diagram.lower) (range ∘ n.diagram.upper) n.diagram.marked
      n.diagram.nearDiagonal n.diagram.metric U n.path J T K)
    (hreg : IsRegularStripFamily (range ∘ n.diagram.lower) (range ∘ n.diagram.upper) K) {φ}
    (hφ : n.AreHomotopic { n with path := J, mem_generic := hJ } φ
      (continuationChainMap n.diagram f s K)) (ho : IsOver hd n.diagram) :
    IsIdentification n { n with path := J, mem_generic := hJ } hQ hR φ := by
  obtain ⟨-, ha, hb⟩ := isPair_of hd ho.lowerBody ho.upperBody ho.basepoint
  obtain ⟨Z, k, hk⟩ := ho.isRelatedPair.toIsPair.exists_isReading n
    (ho.basepoint.symm.trans n.inclusion_basepoint) ho.lowerBody ho.upperBody ha hb
  obtain ⟨r, H⟩ : ∃ r, IsReading s ho.isRelatedPair.toIsPair n Z r k := hk n.path n.mem_generic
  obtain ⟨q, H'⟩ := hk J hJ
  obtain ⟨A, N, T, hN, h⟩ := H.exists_joining_of_isStripFamily hK hreg hφ H'
  have hS := (hQ.isSided (ho.isSetting hχ n.isAdmissible)).isDiscSetting (i := 0) (j := 1)
    (ha := ho.isRelatedPair.lower) (hb := ho.isRelatedPair.upper) (hx := ho.isRelatedPair.crosses)
    rfl rfl
  exact isIdentification_of_eq hQ hR (n' := { n with path := J, mem_generic := hJ })
    (v := ho.vertex hχ n.isAdmissible r) (v' := ho.vertex hχ n.isAdmissible q) rfl rfl rfl rfl H H'
    ((vertexIso_eq_pathIso hQ hR (ho.vertex hχ n.isAdmissible r) q (hk := rfl) (hS := hS)).trans
      (pathIso_hom_eq (r := r) (r' := q) hN)) hφ.1 h

/-- **Naturality maps on one surface** are identifications. -/
theorem IsSurfaceMap.isIdentification {φ : n.Chains →ₗ[ZMod 2] n'.Chains}
    (h : IsSurfaceMap n n' φ) (ho : IsOver hd n.diagram) : IsIdentification n n' hQ hR φ := by
  induction h with
  | lower σ φ hφ => exact isIdentification_lower hQ hR hχ σ hφ ho
  | upper σ φ hφ => exact isIdentification_upper hQ hR hχ σ hφ ho
  | record κ hκ φ hφ => exact isIdentification_record hQ hR hχ hκ hφ ho
  | continuation φ hφ =>
    obtain ⟨_, hφ⟩ := hφ
    cases_type* Exists And
    exact isIdentification_of_isStripFamily hQ hR hχ ‹_› ‹_› ‹_› ho
  | perturbation hs κ hκ φ hφ => exact isIdentification_perturbation hQ hR hχ hs hκ hφ ho
  | symm h ψ hψ ih => exact (ih (h.isOver_iff.2 ho)).symm hQ hR hψ
  | trans h _ ih ih' => exact (ih ho).trans (ih' (h.isOver_iff.1 ho))

omit hχ [Fact (1 ≤ (3 : ℝ≥0∞))] in
/-- **Naturality maps on one surface are unique** up to homotopy. -/
theorem IsSurfaceMap.areHomotopic (hg : 0 < n.diagram.genus) {φ ψ : n.Chains →ₗ[ZMod 2] n'.Chains}
    (hφ : IsSurfaceMap n n' φ) (hψ : IsSurfaceMap n n' ψ) : n.AreHomotopic n' φ ψ := by
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  have hd : 0 < n.diagram.genus + 1 - 1 := hg
  obtain ⟨χ, hχ⟩ := exists_isChernFunction_inclusion n.diagram s
  have hQ := isSidedClass_spinTuples hd hχ
  have hR := hasReferences_spinTuples hd hχ
  exact (hφ.isIdentification hQ hR hχ (isOver_self hd)).areHomotopic
    (hψ.isIdentification hQ hR hχ (isOver_self hd))

end FurtherProofs.FloerNaturality
