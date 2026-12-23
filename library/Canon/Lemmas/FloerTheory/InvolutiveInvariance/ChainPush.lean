/-
The chain maps of moves and the conjugation maps carried along a based diffeomorphism.
-/
import Canon.HeegaardFloer.Conjugation
import Canon.Lemmas.EulerStructure.ConjBoundaryless
import Canon.Lemmas.FloerAnalysis.Naturality.CountedMaps
import Canon.Lemmas.FloerAnalysis.Naturality.PushMoves
import Canon.Lemmas.HeegaardFloer.MinusGrading
import Canon.HeegaardFloer.MinusGrading

/-!
# Complexes carried along a based diffeomorphism

A based diffeomorphism carries a vertex to a vertex with the same surface, circles and path, so
the two complexes are one complex on two sets of generators that are equal.  Under this
identification the chain maps of moves, their composites, conjugate pairs and conjugation maps
are carried to maps of the same kind, and so are gradings when the degrees agree.

## Main definitions

* `FloerAnalysis.FloerVertex.pushChains`: the isomorphism of complexes to the carried vertex.
* `FloerAnalysis.FloerVertex.pushHom`: a map of complexes read on the carried vertices.

## Main results

* `FloerAnalysis.IsChainMoveComposite.push`: composites along chains of moves.
* `FloerAnalysis.FloerVertex.IsConjugationMap.push`: conjugation maps.
* `FloerAnalysis.FloerVertex.IsMinusGrading.push`, `FloerAnalysis.FloerVertex.HasDegree.push`:
  gradings.
-/

open scoped Manifold ContDiff Polynomial
open Set HeegaardFloer Topology

noncomputable section

namespace FloerAnalysis

section Congr

variable {G G' : Type*} {A B : Set G} {A' B' : Set G'}

/-- The isomorphism of the modules on generators and levels given by an equality of sets of
generators. -/
def chainsCongr (h : A = B) (L : Set ℤ) :
    (A × L →₀ ZMod 2) ≃ₗ[ZMod 2] (B × L →₀ ZMod 2) :=
  Finsupp.domLCongr (Equiv.prodCongr (Equiv.setCongr h) (Equiv.refl L))

/-- The isomorphism of the trivial equality is the identity. -/
theorem chainsCongr_rfl (A : Set G) (L : Set ℤ) :
    chainsCongr (rfl : A = A) L = LinearEquiv.refl (ZMod 2) _ := by
  refine LinearEquiv.ext fun v => Finsupp.ext fun p => ?_
  rw [chainsCongr, Finsupp.domLCongr_apply, Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply]
  exact congrArg v (Prod.ext (Subtype.ext rfl) rfl)

/-- The isomorphism commutes with the variable. -/
theorem chainsCongr_lowerLevel (h : A = B) (L : Set ℤ) :
    (chainsCongr h L).toLinearMap ∘ₗ lowerLevel (ZMod 2) A L =
      lowerLevel (ZMod 2) B L ∘ₗ (chainsCongr h L).toLinearMap := by
  subst h
  rw [chainsCongr_rfl]
  rfl

/-- The isomorphism commutes with differentials given by one family of coefficients. -/
theorem chainsCongr_levelDifferential (h : A = B) (L : Set ℤ) (c : G → G → ℤ → ZMod 2) :
    (chainsCongr h L).toLinearMap ∘ₗ levelDifferential (fun x y : A => c x.1 y.1) L =
      levelDifferential (fun x y : B => c x.1 y.1) L ∘ₗ (chainsCongr h L).toLinearMap := by
  subst h
  rw [chainsCongr_rfl]
  rfl

/-- A map given by coefficients, read along equalities of sets of generators, is given by the
same coefficients. -/
theorem chainsCongr_comp_levelMap (h : A = B) (h' : A' = B') (L : Set ℤ)
    (c : A → A' → ℤ → ZMod 2) (c₂ : B → B' → ℤ → ZMod 2)
    (hc : ∀ x y k, c₂ ⟨x.1, h ▸ x.2⟩ ⟨y.1, h' ▸ y.2⟩ k = c x y k) :
    (chainsCongr h' L).toLinearMap ∘ₗ levelMap c L ∘ₗ (chainsCongr h L).symm.toLinearMap =
      levelMap c₂ L := by
  subst h h'
  obtain rfl : c₂ = c := funext fun x => funext fun y => funext fun n => hc x y n
  rw [chainsCongr_rfl, chainsCongr_rfl]
  rfl

/-- The entries of a map read along equalities of sets of generators. -/
theorem chainsCongr_apply_single (h : A = B) (h' : A' = B') {L : Set ℤ}
    (φ : (A × L →₀ ZMod 2) →ₗ[ZMod 2] (A' × L →₀ ZMod 2)) (p : B × L) (p' : B' × L) :
    ((chainsCongr h' L).toLinearMap ∘ₗ φ ∘ₗ (chainsCongr h L).symm.toLinearMap)
        (Finsupp.single p 1) p' =
      φ (Finsupp.single (⟨p.1.1, h.symm ▸ p.1.2⟩, p.2) 1) (⟨p'.1.1, h'.symm ▸ p'.1.2⟩, p'.2) := by
  subst h h'
  rw [chainsCongr_rfl, chainsCongr_rfl]
  rfl

end Congr

section Transport

variable {R M M' N N' : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup M']
  [Module R M'] [AddCommGroup N] [Module R N] [AddCommGroup N'] [Module R N']
  {U δ : Module.End R M} {U' δ' : Module.End R M'} {V ε : Module.End R N}
  {V' ε' : Module.End R N'} {e : M ≃ₗ[R] N} {e' : M' ≃ₗ[R] N'}

/-- The inverse of an isomorphism that carries one endomorphism to another carries it back. -/
theorem symm_comp_eq_of_comp_eq {A : Module.End R M} {B : Module.End R N}
    (h : e.toLinearMap ∘ₗ A = B ∘ₗ e.toLinearMap) :
    A ∘ₗ e.symm.toLinearMap = e.symm.toLinearMap ∘ₗ B := by
  refine LinearMap.ext fun v => e.injective ?_
  have h' := LinearMap.congr_fun h (e.symm v)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at h' ⊢
  exact h'

/-- Chain maps read along isomorphisms of complexes are chain maps. -/
theorem IsEquivariantChainMap.transport {φ : M →ₗ[R] M'} (h : IsEquivariantChainMap U δ U' δ' φ)
    (hU : e.toLinearMap ∘ₗ U = V ∘ₗ e.toLinearMap) (hδ : e.toLinearMap ∘ₗ δ = ε ∘ₗ e.toLinearMap)
    (hU' : e'.toLinearMap ∘ₗ U' = V' ∘ₗ e'.toLinearMap)
    (hδ' : e'.toLinearMap ∘ₗ δ' = ε' ∘ₗ e'.toLinearMap) :
    IsEquivariantChainMap V ε V' ε' (e'.toLinearMap ∘ₗ φ ∘ₗ e.symm.toLinearMap) := by
  constructor
  · simp only [LinearMap.comp_assoc]
    rw [← symm_comp_eq_of_comp_eq hU, ← LinearMap.comp_assoc _ U φ, h.1, LinearMap.comp_assoc,
      ← LinearMap.comp_assoc _ U' e'.toLinearMap, hU', LinearMap.comp_assoc]
  · simp only [LinearMap.comp_assoc]
    rw [← symm_comp_eq_of_comp_eq hδ, ← LinearMap.comp_assoc _ δ φ, h.2, LinearMap.comp_assoc,
      ← LinearMap.comp_assoc _ δ' e'.toLinearMap, hδ', LinearMap.comp_assoc]

/-- Homotopic maps read along isomorphisms of complexes are homotopic. -/
theorem AreEquivariantlyHomotopic.transport {φ ψ : M →ₗ[R] M'}
    (h : AreEquivariantlyHomotopic U δ U' δ' φ ψ)
    (hU : e.toLinearMap ∘ₗ U = V ∘ₗ e.toLinearMap) (hδ : e.toLinearMap ∘ₗ δ = ε ∘ₗ e.toLinearMap)
    (hU' : e'.toLinearMap ∘ₗ U' = V' ∘ₗ e'.toLinearMap)
    (hδ' : e'.toLinearMap ∘ₗ δ' = ε' ∘ₗ e'.toLinearMap) :
    AreEquivariantlyHomotopic V ε V' ε' (e'.toLinearMap ∘ₗ φ ∘ₗ e.symm.toLinearMap)
      (e'.toLinearMap ∘ₗ ψ ∘ₗ e.symm.toLinearMap) := by
  obtain ⟨hφ, hψ, H, hHU, hH⟩ := h
  refine ⟨hφ.transport hU hδ hU' hδ', hψ.transport hU hδ hU' hδ',
    e'.toLinearMap ∘ₗ H ∘ₗ e.symm.toLinearMap, ?_, ?_⟩
  · simp only [LinearMap.comp_assoc]
    rw [← symm_comp_eq_of_comp_eq hU, ← LinearMap.comp_assoc _ U H, hHU, LinearMap.comp_assoc,
      ← LinearMap.comp_assoc _ U' e'.toLinearMap, hU', LinearMap.comp_assoc]
  · rw [← LinearMap.comp_sub, ← LinearMap.sub_comp, hH, LinearMap.add_comp, LinearMap.comp_add,
      ← LinearMap.comp_assoc _ (δ' ∘ₗ H) e'.toLinearMap, ← LinearMap.comp_assoc H δ', hδ']
    simp only [LinearMap.comp_assoc]
    rw [symm_comp_eq_of_comp_eq hδ]

/-- The isomorphism read along itself on both sides is the identity. -/
theorem transport_id :
    e.toLinearMap ∘ₗ LinearMap.id ∘ₗ e.symm.toLinearMap = LinearMap.id := by
  ext v
  simp

end Transport

variable {X X' : BasedThreeManifold} {d : BasedDiffeomorphism X X'} {f : Flavour}
  {s : X.SpinClass} {s' : X'.SpinClass}

namespace FloerVertex

variable (n n' n'' : FloerVertex X f s) (hs : d.PushesForward s s')

/-- The isomorphism of complexes that keeps every generator. -/
def pushChains : n.Chains ≃ₗ[ZMod 2] (n.push d hs).Chains :=
  chainsCongr (B := (carriedDiagram d n.diagram).spinGenerators s') (n.spinGenerators_push hs)
    f.levels

/-- The isomorphism commutes with the variable. -/
theorem pushChains_chainU :
    (n.pushChains hs).toLinearMap ∘ₗ n.chainU =
      (n.push d hs).chainU ∘ₗ (n.pushChains hs).toLinearMap :=
  chainsCongr_lowerLevel _ _

/-- The isomorphism commutes with the differential. -/
theorem pushChains_chainDifferential :
    (n.pushChains hs).toLinearMap ∘ₗ n.chainDifferential =
      (n.push d hs).chainDifferential ∘ₗ (n.pushChains hs).toLinearMap := by
  have h := chainsCongr_levelDifferential (B := (carriedDiagram d n.diagram).spinGenerators s')
    (n.spinGenerators_push hs) f.levels fun x y => levelCount SymmetricProductSpace.mk
      (Set.range ∘ n.diagram.lower) (Set.range ∘ n.diagram.upper) n.diagram.basepoint n.path x.1 y.1
  unfold chainDifferential
  exact h

variable {n n' n''}

/-- A map of complexes read on the carried vertices. -/
def pushHom (φ : n.Chains →ₗ[ZMod 2] n'.Chains) :
    (n.push d hs).Chains →ₗ[ZMod 2] (n'.push d hs).Chains :=
  (n'.pushChains hs).toLinearMap ∘ₗ φ ∘ₗ (n.pushChains hs).symm.toLinearMap

/-- The carried map of the identity is the identity. -/
theorem pushHom_id : pushHom (n := n) (n' := n) hs LinearMap.id = LinearMap.id :=
  transport_id

/-- The carried map of a composite is the composite of the carried maps. -/
theorem pushHom_comp (φ' : n'.Chains →ₗ[ZMod 2] n''.Chains) (φ : n.Chains →ₗ[ZMod 2] n'.Chains) :
    pushHom (n := n) (n' := n'') hs (φ' ∘ₗ φ) = pushHom hs φ' ∘ₗ pushHom hs φ := by
  ext1 v
  simp [pushHom]

/-- The carried map of a map given by coefficients is given by the same coefficients. -/
theorem pushHom_levelMap (c : n.diagram.spinGenerators s → n'.diagram.spinGenerators s → ℤ → ZMod 2)
    (c₂ : (carriedDiagram d n.diagram).spinGenerators s' →
      (carriedDiagram d n'.diagram).spinGenerators s' → ℤ → ZMod 2)
    (hc : ∀ x y k, c₂ ⟨x.1, n.spinGenerators_push hs ▸ x.2⟩
      ⟨y.1, n'.spinGenerators_push hs ▸ y.2⟩ k = c x y k) :
    pushHom (n := n) (n' := n') hs (levelMap c f.levels) = levelMap c₂ f.levels :=
  chainsCongr_comp_levelMap _ _ _ c c₂ hc

/-- Homotopic maps are carried to homotopic maps. -/
theorem AreHomotopic.push {φ ψ : n.Chains →ₗ[ZMod 2] n'.Chains} (h : n.AreHomotopic n' φ ψ) :
    (n.push d hs).AreHomotopic (n'.push d hs) (pushHom hs φ) (pushHom hs ψ) :=
  AreEquivariantlyHomotopic.transport h (n.pushChains_chainU hs)
    (n.pushChains_chainDifferential hs) (n'.pushChains_chainU hs)
    (n'.pushChains_chainDifferential hs)

/-- Homotopy inverses are carried to homotopy inverses. -/
theorem IsHomotopyInverse.push {φ : n.Chains →ₗ[ZMod 2] n'.Chains}
    {ψ : n'.Chains →ₗ[ZMod 2] n.Chains} (h : n.IsHomotopyInverse n' φ ψ) :
    (n.push d hs).IsHomotopyInverse (n'.push d hs) (pushHom hs φ) (pushHom hs ψ) := by
  refine ⟨IsEquivariantChainMap.transport h.1 (n.pushChains_chainU hs)
      (n.pushChains_chainDifferential hs) (n'.pushChains_chainU hs)
      (n'.pushChains_chainDifferential hs),
    IsEquivariantChainMap.transport h.2.1 (n'.pushChains_chainU hs)
      (n'.pushChains_chainDifferential hs) (n.pushChains_chainU hs)
      (n.pushChains_chainDifferential hs), ?_, ?_⟩
  · have h' := AreHomotopic.push (n := n) (n' := n) hs h.2.2.1
    rwa [pushHom_comp, pushHom_id] at h'
  · have h' := AreHomotopic.push (n := n') (n' := n') hs h.2.2.2
    rwa [pushHom_comp, pushHom_id] at h'

/-- A map homotopic to one given by coefficients is carried to a map homotopic to the one given by
the same coefficients. -/
theorem AreHomotopic.push_levelMap {φ : n.Chains →ₗ[ZMod 2] n'.Chains}
    {c : n.diagram.spinGenerators s → n'.diagram.spinGenerators s → ℤ → ZMod 2}
    (h : n.AreHomotopic n' φ (levelMap c f.levels))
    (c₂ : (carriedDiagram d n.diagram).spinGenerators s' →
      (carriedDiagram d n'.diagram).spinGenerators s' → ℤ → ZMod 2)
    (hc : ∀ x y k, c₂ ⟨x.1, n.spinGenerators_push hs ▸ x.2⟩
      ⟨y.1, n'.spinGenerators_push hs ▸ y.2⟩ k = c x y k) :
    (n.push d hs).AreHomotopic (n'.push d hs) (pushHom hs φ) (levelMap c₂ f.levels) := by
  rw [← pushHom_levelMap hs c c₂ hc]
  exact AreHomotopic.push hs h

end FloerVertex

open FloerVertex

variable {n n' : FloerVertex X f s}

/-- The carried map of a stabilisation map of complexes is one of the carried datum. -/
theorem IsStabilisationChainMap.push (hs : d.PushesForward s s')
    {K₀ : StabilisationDatum n.diagram n.path} {ε : ℝ} {J' : n'.diagram.StructurePath}
    {φ : n.Chains →ₗ[ZMod 2] n'.Chains} (hφ : IsStabilisationChainMap n n' K₀ ε J' φ) :
    IsStabilisationChainMap (n.push d hs) (n'.push d hs) (K₀.push d) ε J' (pushHom hs φ) := by
  obtain ⟨hε, h, _, σ, hh, rfl, hσ, T, K, hK, hreg, hhom⟩ := hφ
  refine ⟨hε, h, _, (homologyCongr n'.diagram J' f
      (A' := (carriedDiagram d n'.diagram).spinGenerators s')
      (n'.spinGenerators_push hs)).toLinearMap ∘ₗ σ ∘ₗ (n.pushEquiv hs).symm.toLinearMap,
    hh.push, rfl, InducesOnHomology.congr_sets n.diagram n.path f (D' := n'.diagram) (J' := J')
      (B := (carriedDiagram d n.diagram).spinGenerators s')
      (B' := (carriedDiagram d n'.diagram).spinGenerators s')
      (n.spinGenerators_push hs) (n'.spinGenerators_push hs) hσ _ fun _ _ _ => rfl,
    T, K, hK, hreg, ?_⟩
  have h' := AreHomotopic.push hs hhom
  unfold continuationChainMap at h' ⊢
  let c₁ := fun (x y : n'.diagram.spinGenerators s) => continuationCount
    (Set.range ∘ n'.diagram.lower) (Set.range ∘ n'.diagram.upper) n'.diagram.basepoint K x.1.1 y.1.1
  let c₂ := pointCoefficient fun (x : n.diagram.spinGenerators s)
    (y : n'.diagram.spinGenerators s) => K₀.AppendsCrossing ⟨ε, hε⟩ h x.1.1 y.1.1
  have h₁ := pushHom_levelMap (n := n') (n' := n') hs c₁
    (fun (x y : (carriedDiagram d n'.diagram).spinGenerators s') => continuationCount
      (Set.range ∘ n'.diagram.lower) (Set.range ∘ n'.diagram.upper) n'.diagram.basepoint K
      x.1.1 y.1.1) fun _ _ _ => rfl
  have h₂ := pushHom_levelMap (n := n) (n' := n') hs c₂
    (pointCoefficient fun (x : (carriedDiagram d n.diagram).spinGenerators s')
      (y : (carriedDiagram d n'.diagram).spinGenerators s') =>
        K₀.AppendsCrossing ⟨ε, hε⟩ h x.1.1 y.1.1) fun _ _ _ => rfl
  have e := (pushHom_comp (n := n) (n' := n') (n'' := n') hs (levelMap c₁ f.levels)
    (levelMap c₂ f.levels)).trans (congrArg₂ (fun a b => LinearMap.comp a b) h₁ h₂)
  exact e ▸ h'

/-- **The chain maps of a move are carried to chain maps of a move.** -/
theorem ElementaryMove.exists_pushChain (hs : d.PushesForward s s') (μ : ElementaryMove n n')
    {φ : n.Chains →ₗ[ZMod 2] n'.Chains} (hφ : μ.IsChainMap φ) :
    ∃ μ' : ElementaryMove (n.push d hs) (n'.push d hs), μ'.IsChainMap (pushHom hs φ) := by
  cases μ with
  | tautological _ _ ψ hψ tr =>
    obtain ⟨h, ⟨hI, h1, h2, h3⟩, hom⟩ := hφ
    exact ⟨.tautological _ _ (d.comp (ψ.comp d.inv)) (hψ.conj d) ⟨h, hI.conj, h1, h2, h3⟩,
      h, ⟨hI.conj, h1, h2, h3⟩, AreHomotopic.push_levelMap hs hom _ fun _ _ _ => rfl⟩
  | continuation _ J hJP =>
    obtain ⟨U, hU, T, K, hK, hreg, hom⟩ := hφ
    rw [continuationChainMap_eq_levelMap] at hom
    refine ⟨.continuation (n.push d hs) J hJP, U, hU, T, K, hK, hreg, ?_⟩
    rw [continuationChainMap_eq_levelMap (n.push d hs).diagram f s' K]
    exact AreHomotopic.push_levelMap hs hom _ fun _ _ _ => rfl
  | deformation _ _ joined =>
    obtain ⟨T, E, F, F', K, hK, hom⟩ := hφ
    exact ⟨.deformation _ _ joined.push, T, fun t => carriedDiagram d (E t), F, F', K,
      hK.push, AreHomotopic.push_levelMap hs hom _ fun _ _ _ => rfl⟩
  | upper _ _ σ =>
    refine ⟨.upper _ _ (σ.push hs), ?_⟩
    obtain ⟨G, hG, hG', hGm⟩ := hφ
    refine ⟨G, hG, hG', fun J hJ => ?_⟩
    obtain ⟨hθ, hall⟩ := hGm J hJ
    refine ⟨hθ, fun θ hθ' T hT => ?_⟩
    obtain ⟨hex, G', h1, h2, h3⟩ := hall θ hθ' T hT
    exact ⟨hex, G', h1, h2, fun K hK =>
      AreHomotopic.push_levelMap hs (h3 K hK) _ fun _ _ _ => rfl⟩
  | lower _ _ σ =>
    refine ⟨.lower _ _ (σ.push hs), ?_⟩
    obtain ⟨G, hG, hG', hGm⟩ := hφ
    refine ⟨G, hG, hG', fun J hJ => ?_⟩
    obtain ⟨hθ, hall⟩ := hGm J hJ
    refine ⟨hθ, fun θ hθ' T hT => ?_⟩
    obtain ⟨hex, G', h1, h2, h3⟩ := hall θ hθ' T hT
    exact ⟨hex, G', h1, h2, fun K hK =>
      AreHomotopic.push_levelMap hs (h3 K hK) _ fun _ _ _ => rfl⟩
  | stabilisation _ _ K hsa hgen ε J' hst hlong =>
    exact ⟨.stabilisation (n.push d hs) (n'.push d hs) (K.push d)
      (isAdmissibleFor_pushforwardDiagram hsa d.toDiffeomorph d.preserves hs) (hgen.push hs) ε J'
      hst.push (hlong.push hs), IsStabilisationChainMap.push hs hφ⟩
  | destabilisation _ _ K hsa hgen ε J' hst hlong =>
    obtain ⟨ψ, hψ, hinv⟩ := hφ
    exact ⟨.destabilisation (n'.push d hs) (n.push d hs) (K.push d)
      (isAdmissibleFor_pushforwardDiagram hsa d.toDiffeomorph d.preserves hs) (hgen.push hs) ε J'
      hst.push (hlong.push hs), pushHom hs ψ, IsStabilisationChainMap.push hs hψ,
      IsHomotopyInverse.push hs hinv⟩

/-- **Composites of chain maps along chains of moves are carried to such composites.** -/
theorem IsChainMoveComposite.push (hs : d.PushesForward s s')
    {φ : n.Chains →ₗ[ZMod 2] n'.Chains} (h : IsChainMoveComposite n n' φ) :
    IsChainMoveComposite (n.push d hs) (n'.push d hs) (pushHom hs φ) := by
  induction h with
  | refl n =>
    rw [pushHom_id]
    exact .refl _
  | move μ φ hφ =>
    obtain ⟨μ', hμ'⟩ := μ.exists_pushChain hs hφ
    exact .move μ' _ hμ'
  | symm _ ψ hψ ih => exact ih.symm _ (IsHomotopyInverse.push hs hψ)
  | @trans n n' n'' φ φ' _ _ ih ih' =>
    rw [pushHom_comp (n' := n')]
    exact ih.trans ih'

/-- Conjugation commutes with carrying along a diffeomorphism. -/
theorem IsCarriedBy.conj {Φ : X.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ X'.carrier} (h : IsCarriedBy Φ s s') :
    IsCarriedBy Φ (SmoothEulerStructure.conj s) (SmoothEulerStructure.conj s') := by
  obtain ⟨u, hu, u', hu', rfl, rfl, huu'⟩ := h
  refine ⟨fun q => -u q, hu.neg, fun q => -u' q, hu'.neg,
    (SmoothEulerStructure.conj_mk_eq_mk_neg hu).symm,
    (SmoothEulerStructure.conj_mk_eq_mk_neg hu').symm, fun q => ?_⟩
  show -u' (Φ q) = _
  rw [huu' q]
  exact (map_neg _ _).symm

/-- The image of a self-conjugate structure is self-conjugate. -/
theorem IsCarriedBy.conj_eq {Φ : X.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ X'.carrier} (h : IsCarriedBy Φ s s')
    (hs : SmoothEulerStructure.conj s = s) : SmoothEulerStructure.conj s' = s' := by
  have h' := h.conj
  rw [hs] at h'
  exact h'.eq Φ h

namespace FloerVertex

variable (hs : d.PushesForward s s')

/-- Conjugate pairs are carried to conjugate pairs. -/
theorem IsConjugate.push {h : n.diagram.Surface ≃ₜ n'.diagram.Surface}
    (hc : n.IsConjugate n' h) : (n.push d hs).IsConjugate (n'.push d hs) h := by
  obtain ⟨⟨g, l, u, c, ha, a, b, z⟩, hp⟩ := hc
  have key : ∀ {α : Fin (n'.diagram.genus + 1 - 1) → Circle → n'.diagram.Surface}
      {α' : Fin (n.diagram.genus + 1 - 1) → Circle → n.diagram.Surface},
      (range fun i => range (n'.diagram.inclusion ∘ α i)) =
          (range fun i => range (n.diagram.inclusion ∘ α' i)) →
      (range fun i => range (d.toDiffeomorph ∘ n'.diagram.inclusion ∘ α i)) =
        range fun i => range (d.toDiffeomorph ∘ n.diagram.inclusion ∘ α' i) := by
    intro α α' e
    simp only [range_comp d.toDiffeomorph]
    have e' := congrArg (fun T => (d.toDiffeomorph '' ·) '' T) e
    simpa only [← range_comp (fun T => d.toDiffeomorph '' T), Function.comp_def] using e'
  exact ⟨⟨g, congrArg (d.toDiffeomorph '' ·) l, congrArg (d.toDiffeomorph '' ·) u,
    congrArg (d.toDiffeomorph ∘ ·) c, ha, key a, key b, z⟩, hp⟩

/-- The maps `η` are carried to the maps `η`. -/
theorem pushHom_conjugationIso {h : n.diagram.Surface ≃ₜ n'.diagram.Surface}
    (hconj : SmoothEulerStructure.conj s = s) (hc : n.IsConjugate n' h) :
    pushHom hs (n.conjugationIso n' h) = (n.push d hs).conjugationIso (n'.push d hs) h := by
  rw [hc.conjugationIso_eq hconj, (IsConjugate.push hs hc).conjugationIso_eq
    (IsCarriedBy.conj_eq (Φ := d.toDiffeomorph) hs hconj)]
  exact pushHom_levelMap hs _ _ fun _ _ _ => rfl

/-- **Conjugation maps are carried to conjugation maps.** -/
theorem IsConjugationMap.push {φ : n.Chains →ₗ[ZMod 2] n.Chains}
    (hφ : n.IsConjugationMap φ) : (n.push d hs).IsConjugationMap (pushHom hs φ) := by
  obtain ⟨hconj, m, h, Φ, hc, hΦ, hom⟩ := hφ
  refine ⟨IsCarriedBy.conj_eq (Φ := d.toDiffeomorph) hs hconj, m.push d hs, h, pushHom hs Φ,
    IsConjugate.push hs hc, hΦ.push hs, ?_⟩
  have h' := AreHomotopic.push hs hom
  rw [pushHom_comp (n' := m), pushHom_conjugationIso hs hconj hc] at h'
  exact h'

variable {deg : DegreeFamily}

/-- A grading of the minus complex is one of the carried vertex, the degrees being the same. -/
theorem IsMinusGrading.push {gr : n.diagram.spinGenerators s × f.levels → ℤ} {c : ℚ}
    (h : n.IsMinusGrading deg gr c) (ht : HasTorsionChernClass X'.orientation s')
    (hdeg : ∀ x ∈ n.diagram.spinGenerators s,
      deg (carriedDiagram d n.diagram) x = deg n.diagram x) :
    (n.push d hs).IsMinusGrading deg
      (fun p => gr (⟨p.1.1, (n.spinGenerators_push hs).symm ▸ p.1.2⟩, p.2)) c := by
  obtain ⟨hf, -, ha, h0, -, hgr⟩ := h
  have e := n.spinGenerators_push hs
  refine isMinusGrading_of_forall hf ht ha
    (fun hg x hx => (hdeg x (e.symm ▸ hx)).trans (h0 hg x (e.symm ▸ hx)))
    fun p => (hgr _).trans ?_
  exact congrArg (· + 2 * ((p.2 : ℤ) : ℚ)) (hdeg p.1.1 (e.symm ▸ p.1.2)).symm

/-- The degree of a map is that of the carried map, the degrees being the same. -/
theorem HasDegree.push {k : ℚ} {φ : n.Chains →ₗ[ZMod 2] n'.Chains}
    (h : n.HasDegree deg n' k φ)
    (hdeg : ∀ x ∈ n.diagram.spinGenerators s,
      deg (carriedDiagram d n.diagram) x = deg n.diagram x)
    (hdeg' : ∀ x ∈ n'.diagram.spinGenerators s,
      deg (carriedDiagram d n'.diagram) x = deg n'.diagram x) :
    (n.push d hs).HasDegree deg (n'.push d hs) k (pushHom hs φ) := by
  intro p p' hp
  replace hp := Finsupp.mem_support_iff.1 hp
  have e := chainsCongr_apply_single (B := (carriedDiagram d n.diagram).spinGenerators s')
    (B' := (carriedDiagram d n'.diagram).spinGenerators s')
    (n.spinGenerators_push hs) (n'.spinGenerators_push hs) φ p p'
  have := h _ _ (Finsupp.mem_support_iff.2 fun h0 => hp (e.trans h0))
  have e₁ := hdeg p.1.1 ((n.spinGenerators_push hs).symm ▸ p.1.2)
  have e₂ := hdeg' p'.1.1 ((n'.spinGenerators_push hs).symm ▸ p'.1.2)
  exact (congrArg (· + 2 * ((p'.2 : ℤ) : ℚ)) e₂).trans
    (this.trans (congrArg (· + 2 * ((p.2 : ℤ) : ℚ) + k) e₁).symm)

end FloerVertex

end FloerAnalysis

end
