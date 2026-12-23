/-
Bend morphisms and chain maps of stabilisations, compared on one short neck.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.CarriedSystems.Proofs.CarriedReadings
import Canon.Lemmas.FurtherProofs.FloerNaturality.Pairs.Proofs.BendReferences

/-!
# Stabilisations and bend morphisms on one neck

The chain map of a stabilisation and a bend morphism are both the map `x ↦ x × {c}` on short necks.
When the necks are carried to each other, with one path, the two agree on the complexes that are
read.

## Main results

* `FurtherProofs.FloerNaturality.neck_comp_hom`: the two maps of the neck.
* `FurtherProofs.FloerNaturality.IsReadVertex.stabilisation_comp`: the stabilisation and the bend
  morphism.
-/

open CategoryTheory Set Function Metric HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
open FloerAnalysis.Stab FloerAnalysis.FlavourLevels Filter
open FloerAnalysis.Isotopy (IsDiagramFamily withCircles)
open scoped Manifold ContDiff ENNReal NNReal Topology

noncomputable section

namespace FurtherProofs.FloerNaturality

/-- Composites of maps of chains that agree on the generators. -/
theorem chainsOn_comp_eq {R G G₁ G₂ G₃ G' : Type*} [CommRing R] {L : Set ℤ} {i₁ : G → G₁}
    {i₂ : G₁ → G₂} {i₃ : G₂ → G₃} {j₁ : G → G'} {j₂ : G' → G₃}
    (h : ∀ x, i₃ (i₂ (i₁ x)) = j₂ (j₁ x)) :
    ((chainsOn R L i₃ ∘ₗ LinearMap.id) ∘ₗ chainsOn R L i₂) ∘ₗ chainsOn R L i₁ =
      chainsOn R L j₂ ∘ₗ chainsOn R L j₁ :=
  Finsupp.lhom_ext fun p a => by simp [Prod.map, h]

/-- Two ways around commuting faces. -/
theorem comp_comp_eq_of_faces {C : Type*} [Category C] {A B A' L₀ L L₁ W W' V U : C} {φ : A ⟶ B}
    {v : B ⟶ A'} {h' : B ⟶ W'} {a : A ⟶ L₀} {k : L₀ ⟶ L} {t₁ : L ⟶ A'} {t₂ : A' ⟶ L₁} {t₃ : L ⟶ L₁}
    {i : L₁ ⟶ W} {h : A ⟶ U} {r : U ⟶ W} {j₁ : W' ⟶ W} {j₂ : W ⟶ V} {j₃ : W' ⟶ V}
    (h₁ : φ ≫ v = a ≫ k ≫ t₁) (h₂ : v ≫ t₂ ≫ i = h' ≫ j₁) (h₃ : a ≫ k ≫ t₃ ≫ i = h ≫ r)
    (h₄ : t₁ ≫ t₂ = t₃) (h₅ : j₁ ≫ j₂ = j₃) : φ ≫ h' ≫ j₃ = h ≫ r ≫ j₂ := by
  subst h₄ h₅
  rw [← reassoc_of% h₂, reassoc_of% h₁, ← reassoc_of% h₃]

variable [Fact (1 ≤ (3 : ℝ≥0∞))] {X : BasedThreeManifold} {f : Flavour} {s : X.SpinClass}
  {n n' : FloerVertex X f s} {E : PointedDiagram} {N : NeckPlace E} {m : Fin E.k}
  {S : TupleSystem E}
  {Q : ∀ {n : ℕ}, Flavour → (Fin n → CircleFamily E) → Set (Fin n) → Set (Fin n) → Prop}
  {a₀ b₀ : CircleFamily E} {c : BoundaryCoordinates E.Surface 1}
  {hc : IsShrunkCoordinate c N.coord (1 / 2)} {S' : TupleSystem (N.model hc)}
  {Q' : ∀ {n : ℕ}, Flavour → (Fin n → CircleFamily (N.model hc)) → Set (Fin n) → Set (Fin n) →
    Prop} {a₀' b₀' : CircleFamily (N.model hc)} {hB : N.Bends hc m S Q a₀ b₀ S' Q' a₀' b₀'}
  {hQ' : IsSidedClass (E := N.model hc) m S' Q'}
  {hR' : HasReferences (E := N.model hc) m Q' a₀' b₀'} {u : CircleVertex m f S Q a₀ b₀}
  {hu : u.IsGood N} {ψ : E.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ n.diagram.Surface}
  (hr : IsReadVertex n ψ u) {hd : 0 < n.diagram.genus + 1 - 1}
  {N₁ : NeckPlace (AnalyticBridge.pointed n.diagram hd)} {l : ℝ}
  {c' : BoundaryCoordinates n.diagram.Surface 1} {hc' : IsShrunkCoordinate c' N₁.coord l}
  {Φ : ModelSurface c ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ModelSurface c'}
  (C : IsCarriedDiagram (hu.place.model hc) (N₁.model hc') Φ)
  (hΦ : ∀ {x : (withCircles u.isLower u.isUpper u.crosses).Generator}
    {x' : (AnalyticBridge.pointed n.diagram hd).Generator}, Carries ψ x.1 x'.1 →
      Carries Φ (modelGenerator (D := withCircles u.isLower u.isUpper u.crosses) hc.target
        (disjoint_source_of_shrunk hc hu.place.disjoint) x).1 (modelGenerator hc'.target
          (disjoint_source_of_shrunk hc' N₁.disjoint) x').1)
  {S₀ : Set (AnalyticBridge.pointed n.diagram hd).Generator}
  (hS₀ : ∀ x, x ∈ S₀ ↔ ∃ y : n.diagram.spinGenerators s, y.1.1 = x.1)

include hΦ in
theorem generatorEquiv_modelGenerator (x : n.diagram.spinGenerators s)
    {x₀ : (AnalyticBridge.pointed n.diagram hd).Generator} (h : x.1.1 = x₀.1) :
    C.symm.generatorEquiv (modelGenerator hc'.target
      (disjoint_source_of_shrunk hc' N₁.disjoint) x₀) = (hu.equiv hB (hr.member x)).1 := by
  refine C.symm.carries_iff.1 (Carries.symm (h := Φ.toHomeomorph) (hΦ ?_))
  exact h ▸ hr.carries_iff.2 rfl

include hr hB hΦ hS₀ in
theorem mem_gens_of_mem {x : (N₁.model hc').Generator} (hx : x ∈ N₁.generators hc' S₀) :
    C.symm.generatorEquiv x ∈ hu.gens S' := by
  obtain ⟨x₀, h₀, rfl⟩ := hx
  obtain ⟨y, hy⟩ := (hS₀ x₀).1 h₀
  exact generatorEquiv_modelGenerator (hB := hB) hr C hΦ y hy ▸ (hu.equiv hB (hr.member y)).2

variable (hS₁ : ∀ x ∈ N₁.generators hc' S₀, C.symm.generatorEquiv x ∈ hu.gens S')
  {Y : MarkedSurface (N₁.model hc').Surface} (r : PathDatum (N₁.generators hc' S₀) Y)
  (ρ : PathDatum (D := hu.place.model hc) (hu.gens S') (markedThrough C.surface Y))
  (hρ : ρ.2.1 = castPath (S := Y.Carrier) C.d_eq r.2.1)

include hΦ hρ in
theorem neck_comp_hom {m₁ : Fin (N₁.model hc').k} {hk : (N₁.model hc').k = 1}
    {hcl : IsClassClosed (N₁.model hc') (N₁.generators hc' S₀)}
    {hord : HasDomainOrder (N₁.model hc') (N₁.generators hc' S₀)}
    (H₀ : IsDiagramMarking (AnalyticBridge.pointed n.diagram hd) n.diagram
      (Diffeomorph.refl 𝓘(ℝ, ℂ) n.diagram.Surface ∞)) (hk' : E.k = 1) (hσ) (h) :
    (H₀.vertexIso (n := n) (readsGenerators_refl hS₀) (0 : Fin 1)).hom ≫
        VariableComplex.homMk (C := lowComplex (D := AnalyticBridge.pointed n.diagram hd)
          (0 : Fin 1) f S₀ H₀.surface (H₀.vertexDatum S₀).2.1)
          (C' := lowComplex m₁ f (N₁.generators hc' S₀) Y r.2.1) (neckMap N₁ hc' S₀ f) hσ ≫
        (transport (D := N₁.model hc') m₁ f hk hcl hord r (C.symm.datum hS₁ ρ)).hom ≫
        C.symm.hom hS₁ m₁ f m hcl ρ =
      hr.hom hk' ≫ VariableComplex.homMk (C := u.complex) (C' := (hu.bend hB ρ).complex)
        (relabel (ZMod 2) f.levels (hu.equiv hB)) h := by
  have hcopy : IsCopy r.2.1 (C.symm.datum hS₁ ρ).2.1 :=
    (congrArg (fun J => IsCopy (Z := Y) (Z' := markedThrough C.symm.surface (markedThrough C.surface
      Y)) r.2.1 (castPath (S := Y.Carrier) C.symm.d_eq J)) hρ).mpr (C.isCopy_castPath r.2.1)
  obtain ⟨h₀, e⟩ := IsCopy.isIdentityTransport (m := m₁) (f := f) (hk := hk) (hS := hcl)
    (hord := hord) hcopy
  rw [e]
  have h₁ := (H₀.isEquivariantChainMap_complexMap (f := f) (readsGenerators_refl hS₀) (0 : Fin 1)
    n.path).1
  have h₂ := C.symm.isEquivariantChainMap_chainsOn (Y := markedThrough C.surface Y) hS₁ m₁ f m hcl
    ρ.2.1
  have h₃ := hr.isEquivariantChainMap hk'
  let L₀ := lowComplex (D := AnalyticBridge.pointed n.diagram hd) (0 : Fin 1) f S₀ H₀.surface
    (H₀.vertexDatum S₀).2.1
  let L := lowComplex m₁ f (N₁.generators hc' S₀) Y r.2.1
  let L' := lowComplex (D := N₁.model hc') m₁ f (N₁.generators hc' S₀)
    (markedThrough C.symm.surface (markedThrough C.surface Y)) (C.symm.datum hS₁ ρ).2.1
  have e₁ : VariableComplex.homMk (C := L) (C' := L') _ h₀ ≫ C.symm.hom hS₁ m₁ f m hcl ρ =
      VariableComplex.homMk (C := L) (C' := (hu.bend hB ρ).complex) _ (h₂.comp h₀) :=
    VariableComplex.homMk_comp (C := L) (C' := L') (C'' := (hu.bend hB ρ).complex) h₀ h₂
  have e₂ : VariableComplex.homMk (C := L₀) (C' := L) (neckMap N₁ hc' S₀ f) hσ ≫
      VariableComplex.homMk (C := L) (C' := (hu.bend hB ρ).complex) _ (h₂.comp h₀) =
      VariableComplex.homMk (C := L₀) (C' := (hu.bend hB ρ).complex) _ ((h₂.comp h₀).comp hσ) :=
    VariableComplex.homMk_comp (C := L₀) (C' := L) (C'' := (hu.bend hB ρ).complex) hσ _
  refine (congrArg (fun i => (H₀.vertexIso (n := n) (readsGenerators_refl hS₀) (0 : Fin 1)).hom ≫
    VariableComplex.homMk (C := L₀) (C' := L) (neckMap N₁ hc' S₀ f) hσ ≫ i) e₁).trans
    ((congrArg ((H₀.vertexIso (n := n) (readsGenerators_refl hS₀) (0 : Fin 1)).hom ≫ ·) e₂).trans
    ((VariableComplex.homMk_comp (C := vertexComplex n) (C' := L₀) (C'' := (hu.bend hB ρ).complex)
      h₁ _).trans (Eq.trans (homMk_congr (C := vertexComplex n) (C' := (hu.bend hB ρ).complex) _ _
        ?_) (VariableComplex.homMk_comp (C := vertexComplex n) (C' := u.complex)
          (C'' := (hu.bend hB ρ).complex) h₃ h).symm)))
  obtain ⟨e, he⟩ := H₀.exists_spinEquiv (readsGenerators_refl hS₀)
  rw [show complexMap (Q := AnalyticBridge.pointed n.diagram hd) n.diagram f s
    (Diffeomorph.refl 𝓘(ℝ, ℂ) n.diagram.Surface ∞) S₀ = relabel (ZMod 2) f.levels e from
      levelMap_pointCoefficient_equiv e he f.levels]
  exact chainsOn_comp_eq fun x => Subtype.ext (generatorEquiv_modelGenerator hr C hΦ x
    ((carries_id_iff _ _).1 ((he x _).2 rfl)))

include hΦ hρ hS₁ in
theorem IsReadVertex.stabilisation_comp {m₁ : Fin (N₁.model hc').k} {hk : (N₁.model hc').k = 1}
    {hcl : IsClassClosed (N₁.model hc') (N₁.generators hc' S₀)}
    {hord : HasDomainOrder (N₁.model hc') (N₁.generators hc' S₀)}
    (H₀ : IsDiagramMarking (AnalyticBridge.pointed n.diagram hd) n.diagram
      (Diffeomorph.refl 𝓘(ℝ, ℂ) n.diagram.Surface ∞)) (hk' : E.k = 1) {hσ}
    {κ : (N₁.model hc').Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ n'.diagram.Surface}
    (H : IsDiagramMarking (N₁.model hc') n'.diagram κ)
    (hread : ReadsGenerators n'.diagram s κ (N₁.generators hc' S₀))
    {φ : n.Chains →ₗ[ZMod 2] n'.Chains} {h₀}
    (h₁ : VariableComplex.homMk (C := vertexComplex n) (C' := vertexComplex n') φ h₀ ≫
        (H.vertexIso hread m₁).hom =
      (H₀.vertexIso (n := n) (readsGenerators_refl hS₀) (0 : Fin 1)).hom ≫
        VariableComplex.homMk (C := lowComplex (D := AnalyticBridge.pointed n.diagram hd)
          (0 : Fin 1) f S₀ H₀.surface (H₀.vertexDatum S₀).2.1)
          (C' := lowComplex m₁ f (N₁.generators hc' S₀) Y r.2.1) (neckMap N₁ hc' S₀ f) hσ ≫
        (transport (D := N₁.model hc') m₁ f hk hcl hord r (H.vertexDatum _)).hom)
    {v' : CircleVertex (E := N.model hc) m f S' Q' a₀' b₀'} {g : u.complex ⟶ v'.complex}
    (hg : ∃ h, g = VariableComplex.homMk (C := u.complex) (C' := (hu.bend hB ρ).complex)
      (relabel (ZMod 2) f.levels (hu.equiv hB)) h ≫ (vertexIso hQ' hR' (hu.bend hB ρ) v').hom)
    {Y' : MarkedSurface (N.model hc).Surface}
    {ρ' : PathDatum (D := hu.place.model hc) (hu.gens S') Y'}
    {ψ' : (N.model hc).Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ n'.diagram.Surface}
    (hw : IsReadVertex n' ψ' (hu.bend hB ρ')) (hκ : ∀ p, ψ' (Φ.symm p) = κ p) :
    VariableComplex.homMk (C := vertexComplex n) (C' := vertexComplex n') φ h₀ ≫ hw.hom hk' ≫
        (vertexIso hQ' hR' (hu.bend hB ρ') v').hom = hr.hom hk' ≫ g := by
  obtain ⟨h, rfl⟩ := hg
  have hs := hB.pair hu.lower hu.upper hu.strong
  have F₁ := IsReadVertex.comp_transport_hom_vertexIso (w := hu.bend hB ρ) C.symm hκ H hread hS₁ hQ'
    hR' hs hcl hord hw (m₁ := m₁)
  have F₂ := neck_comp_hom hr C hΦ hS₀ hS₁ r ρ hρ (hk := hk) (hcl := hcl) (hord := hord) H₀ hk' hσ h
  have F₃ := congrArg Iso.hom (transport_trans m₁ f hk hcl hord r (H.vertexDatum _)
    (C.symm.datum hS₁ ρ))
  have F₄ := congrArg Iso.hom (vertexIso_trans hQ' hR' (hu.bend hB ρ') (hu.bend hB ρ) v')
  exact comp_comp_eq_of_faces h₁ F₁ F₂ F₃ F₄

end FurtherProofs.FloerNaturality
