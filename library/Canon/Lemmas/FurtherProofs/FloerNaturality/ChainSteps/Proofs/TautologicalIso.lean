/-
The tautological isomorphisms of the Floer complexes at the vertices of based manifolds.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.Steps.HomotopyCategory
import Canon.Lemmas.FloerTheory.InvolutiveInvariance.ChainPush
import Canon.Lemmas.FloerAnalysis.Naturality.TransportIso

/-!
# Tautological isomorphisms of complexes

A diffeomorphism that carries one vertex to another matches their generators, and this gives an
isomorphism of the Floer complexes. These isomorphisms compose, and they depend on the
diffeomorphism only along the surface.

## Main definitions

* `FurtherProofs.FloerNaturality.pushComplex`: the isomorphism to the carried vertex.
* `FurtherProofs.FloerNaturality.tautologicalIso`: the isomorphism to an image of a vertex.
* `FurtherProofs.FloerNaturality.pushComplexIso`: an isomorphism read on the carried vertices.

## Main results

* `FurtherProofs.FloerNaturality.pushComplex_trans_tautologicalIso`: they compose.
* `FurtherProofs.FloerNaturality.tautologicalIso_congr`: only the values on the surface matter.
-/

open CategoryTheory HeegaardFloer HeegaardFloer.Conjugation FloerAnalysis
  FurtherTheory.FloerNaturality
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.FloerNaturality

section Algebra

variable {R M M' : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M']
  {U δ : Module.End R M} {U' δ' : Module.End R M'}

/-- An isomorphism of complexes is inverse to its inverse. -/
theorem isEquivariantHomotopyInverse_of_equiv {e : M ≃ₗ[R] M'}
    (h : IsEquivariantChainMap U δ U' δ' e.toLinearMap) :
    IsEquivariantHomotopyInverse U δ U' δ' e.toLinearMap e.symm.toLinearMap := by
  refine ⟨h, ⟨(symm_comp_eq_of_comp_eq h.1).symm, (symm_comp_eq_of_comp_eq h.2).symm⟩, ?_, ?_⟩
  · rw [LinearEquiv.symm_comp]
    exact IsEquivariantChainMap.id.homotopic
  · rw [LinearEquiv.comp_symm]
    exact IsEquivariantChainMap.id.homotopic

end Algebra

variable {X X' X'' : BasedThreeManifold} {f : Flavour} {s : X.SpinClass} {s' : X'.SpinClass}
  {s'' : X''.SpinClass} {d : BasedDiffeomorphism X X'} {e : BasedDiffeomorphism X' X''}
  {n n' : FloerVertex X f s} {m m' : FloerVertex X' f s'} {k : FloerVertex X'' f s''}

variable (n) in
/-- The isomorphism from the complex at a vertex to that at the carried vertex. -/
def pushComplex (hs : d.PushesForward s s') : vertexComplex n ≅ vertexComplex (n.push d hs) :=
  VariableComplex.isoMk (isEquivariantHomotopyInverse_of_equiv
    ⟨n.pushChains_chainU hs, n.pushChains_chainDifferential hs⟩)

/-- An isomorphism of complexes read on the carried vertices. -/
def pushComplexIso (hs : d.PushesForward s s') (φ : vertexComplex n ≅ vertexComplex n') :
    vertexComplex (n.push d hs) ≅ vertexComplex (n'.push d hs) :=
  (pushComplex n hs).symm ≪≫ φ ≪≫ pushComplex n' hs

/-- The generators of a vertex and of an image of it are matched. -/
theorem exists_equiv_of_isTransport (hs : d.PushesForward s s')
    {h : n.diagram.Surface ≃ₜ m.diagram.Surface}
    (hh : IsTransport d.toDiffeomorph n.diagram n.path m.diagram m.path h) :
    ∃ e : n.diagram.spinGenerators s ≃ m.diagram.spinGenerators s',
      ∀ x y, Carries h x.1.1 y.1.1 ↔ y = e x := by
  obtain ⟨hI, h1, -, -⟩ := hh
  have hI' : IsImageDiagram (BasedDiffeomorphism.id X').toDiffeomorph (carriedDiagram d n.diagram)
      m.diagram h := by
    rw [isImageDiagram_carriedDiagram_iff, BasedDiffeomorphism.id_comp]
    exact hI
  obtain ⟨e₁, he₁⟩ := (isConjugateDiagram_conjugateDiagram
    (carriedDiagram d n.diagram)).exists_matching (s := s') rfl (conj_conj_class s')
  obtain ⟨e₂, he₂⟩ := (hI'.isConjugateDiagram h1).exists_matching
    (s := SmoothEulerStructure.conj s') (conj_conj_class s') rfl
  have hcar : ∀ x, Carries h x.1.1 (e₂ (e₁ x)).1.1 := fun x => by
    have := ((he₁ x _).2 rfl).comp ((he₂ (e₁ x) _).2 rfl)
    rwa [show ((conjugateHomeomorph (carriedDiagram d n.diagram)).symm.trans h) ∘
      (conjugateHomeomorph (carriedDiagram d n.diagram)) = h from
        funext fun q => congrArg h ((conjugateHomeomorph
          (carriedDiagram d n.diagram)).symm_apply_apply q)] at this
  have hset := n.spinGenerators_push hs
  refine ⟨(Equiv.setCongr hset).trans (e₁.trans e₂), fun x y => ?_⟩
  have h2 := hcar (Equiv.setCongr hset x)
  exact ⟨fun hxy => Subtype.ext (Subtype.ext (Carries.unique hxy h2)), fun hy => hy ▸ h2⟩

variable (n m) in
/-- The map of complexes that matches the generators along a map of the surfaces. -/
def matchingMap (h : n.diagram.Surface → m.diagram.Surface) : n.Chains →ₗ[ZMod 2] m.Chains :=
  levelMap (pointCoefficient fun (x : n.diagram.spinGenerators s)
    (y : m.diagram.spinGenerators s') => Carries h x.1.1 y.1.1) f.levels

/-- The surfaces of a vertex and of an image of it are identified in one way. -/
theorem transport_unique {h h' : n.diagram.Surface ≃ₜ m.diagram.Surface}
    (hh : IsTransport d.toDiffeomorph n.diagram n.path m.diagram m.path h)
    (hh' : IsTransport d.toDiffeomorph n.diagram n.path m.diagram m.path h') : h = h' :=
  Homeomorph.ext fun p => m.diagram.isDiagram.complexStructure.isEmbedding.injective
    ((congrFun hh.1.2.2.2.1 p).trans (congrFun hh'.1.2.2.2.1 p).symm)

/-- The matching of generators is an isomorphism of complexes. -/
theorem exists_equiv_matchingMap (hs : d.PushesForward s s')
    {h : n.diagram.Surface ≃ₜ m.diagram.Surface}
    (hh : IsTransport d.toDiffeomorph n.diagram n.path m.diagram m.path h) :
    ∃ E : n.Chains ≃ₗ[ZMod 2] m.Chains, E.toLinearMap = matchingMap n m h ∧
      IsEquivariantChainMap n.chainU n.chainDifferential m.chainU m.chainDifferential
        E.toLinearMap := by
  obtain ⟨e, he⟩ := exists_equiv_of_isTransport hs hh
  have hE : (Finsupp.domLCongr (R := ZMod 2) (M := ZMod 2)
      (e.prodCongr (Equiv.refl f.levels))).toLinearMap = matchingMap n m h := by
    refine (Finsupp.lhom_ext fun p r => ?_).trans (levelMap_pointCoefficient_equiv e he _).symm
    simp [Finsupp.mapDomain_single]
  refine ⟨_, hE, ?_⟩
  obtain ⟨_, ⟨-, k, hk, hi⟩, -⟩ := exists_isTautologicalMap hs (n := n) (n' := m) ⟨h, hh⟩
  obtain rfl := transport_unique hk hh
  rw [hE]
  exact ⟨hi.2.1, hi.1⟩

/-- **The tautological isomorphism** from the complex at a vertex to that at an image of it. -/
def tautologicalIso (hs : d.PushesForward s s') (h : n.IsImage d m) :
    vertexComplex n ≅ vertexComplex m :=
  VariableComplex.isoMk (isEquivariantHomotopyInverse_of_equiv
    (exists_equiv_matchingMap hs h.choose_spec).choose_spec.2)

/-- The matching of generators is a chain map. -/
theorem isEquivariantChainMap_matchingMap (hs : d.PushesForward s s')
    {h : n.diagram.Surface ≃ₜ m.diagram.Surface}
    (hh : IsTransport d.toDiffeomorph n.diagram n.path m.diagram m.path h) :
    IsEquivariantChainMap n.chainU n.chainDifferential m.chainU m.chainDifferential
      (matchingMap n m h) := by
  obtain ⟨E, hE, hc⟩ := exists_equiv_matchingMap hs hh
  exact hE ▸ hc

/-- The tautological isomorphism is the class of the matching. -/
theorem tautologicalIso_hom (hs : d.PushesForward s s')
    {h : n.diagram.Surface ≃ₜ m.diagram.Surface}
    (hh : IsTransport d.toDiffeomorph n.diagram n.path m.diagram m.path h) :
    (tautologicalIso hs ⟨h, hh⟩).hom = VariableComplex.homMk (C := vertexComplex n)
      (C' := vertexComplex m) (matchingMap n m h) (isEquivariantChainMap_matchingMap hs hh) := by
  have h1 : n.IsImage d m := ⟨h, hh⟩
  have h2 := (exists_equiv_matchingMap hs h1.choose_spec).choose_spec.1
  obtain rfl := transport_unique h1.choose_spec hh
  refine (VariableComplex.homMk_eq_iff _ _).2 ?_
  rw [h2]
  exact (isEquivariantChainMap_matchingMap hs hh).homotopic

/-- The isomorphism of an equality of sets of generators matches every generator with itself. -/
theorem chainsCongr_eq_levelMap {S : Type*} [TopologicalSpace S] {g : ℕ}
    {P : SymmetricProductSpace S g → Prop} {A B : Set {x // P x}} (h : A = B) (L : Set ℤ) :
    (chainsCongr h L).toLinearMap =
      levelMap (pointCoefficient fun (x : A) (y : B) => Carries id x.1.1 y.1.1) L := by
  subst h
  rw [levelMap_pointCoefficient_equiv (Equiv.refl A)
      (r := fun (x y : A) => Carries id x.1.1 y.1.1) fun x y =>
      (carries_id_iff _ _).trans ⟨fun e => Subtype.ext (Subtype.ext e), fun e => by rw [e]; rfl⟩,
    chainsCongr_rfl]
  exact (Finsupp.lmapDomain_id (ZMod 2) (ZMod 2)).symm

/-- The isomorphism to the carried vertex matches every generator with itself. -/
theorem pushChains_eq_matchingMap (hs : d.PushesForward s s') :
    (n.pushChains hs).toLinearMap = matchingMap n (n.push d hs) id := by
  unfold FloerVertex.pushChains matchingMap
  exact chainsCongr_eq_levelMap (B := (carriedDiagram d n.diagram).spinGenerators s')
    (n.spinGenerators_push hs) f.levels

/-- The isomorphism to the carried vertex is the tautological one. -/
theorem pushComplex_eq (hs : d.PushesForward s s') :
    pushComplex n hs = tautologicalIso hs (n.isImage_push hs) := by
  have hh := isTransport_carriedDiagram d n.diagram n.path
  refine Iso.ext (Eq.trans ?_ (tautologicalIso_hom (m := n.push d hs) hs hh).symm)
  refine (VariableComplex.homMk_eq_iff _ _).2 ?_
  rw [pushChains_eq_matchingMap]
  exact (isEquivariantChainMap_matchingMap (m := n.push d hs) hs hh).homotopic

/-- The matching along a map of the surface after the isomorphism to the carried vertex. -/
theorem matchingMap_comp_pushChains (hs : d.PushesForward s s')
    (h : n.diagram.Surface → k.diagram.Surface) :
    matchingMap (n.push d hs) k h ∘ₗ (n.pushChains hs).toLinearMap = matchingMap n k h := by
  rw [pushChains_eq_matchingMap]
  exact levelMap_comp_carriesId n.diagram (A' := (carriedDiagram d n.diagram).spinGenerators s')
    (n.spinGenerators_push hs) f.levels
    (pointCoefficient fun (x : (carriedDiagram d n.diagram).spinGenerators s')
      (y : k.diagram.spinGenerators s'') => Carries h x.1.1 y.1.1)

/-- **Tautological isomorphisms compose.** -/
theorem pushComplex_trans_tautologicalIso (hs : d.PushesForward s s') (he : e.PushesForward s' s'')
    (h : (n.push d hs).IsImage e k) :
    pushComplex n hs ≪≫ tautologicalIso he h =
      tautologicalIso (hs.comp he) ((FloerVertex.isImage_push_iff hs).1 h) := by
  obtain ⟨h, hh⟩ := h
  have hh' : IsTransport (e.comp d).toDiffeomorph n.diagram n.path k.diagram k.path h :=
    ⟨isImageDiagram_carriedDiagram_iff.1 hh.1, hh.2⟩
  refine Iso.ext (Eq.trans ?_ (tautologicalIso_hom (hs.comp he) hh').symm)
  rw [Iso.trans_hom, tautologicalIso_hom he hh]
  refine (VariableComplex.homMk_eq_iff _ _).2 ?_
  have h2 := matchingMap_comp_pushChains (n := n) (k := k) hs h
  exact h2 ▸ (isEquivariantChainMap_matchingMap (hs.comp he) hh').homotopic

/-- **Tautological isomorphisms depend on the diffeomorphism only along the surface.** -/
theorem tautologicalIso_congr {d' : BasedDiffeomorphism X X'} (hs : d.PushesForward s s')
    (hs' : d'.PushesForward s s') (h : n.IsImage d m) (h' : n.IsImage d' m)
    (hd : ∀ p, d (n.diagram.inclusion p) = d' (n.diagram.inclusion p)) :
    tautologicalIso hs h = tautologicalIso hs' h' := by
  obtain ⟨k, hk⟩ := h
  obtain ⟨k', hk'⟩ := h'
  obtain rfl : k = k' := Homeomorph.ext fun p =>
    m.diagram.isDiagram.complexStructure.isEmbedding.injective
      ((congrFun hk.1.2.2.2.1 p).trans ((hd p).trans (congrFun hk'.1.2.2.2.1 p).symm))
  exact Iso.ext ((tautologicalIso_hom hs hk).trans (tautologicalIso_hom hs' hk').symm)

/-- The carried isomorphism after the isomorphism to the carried vertex. -/
theorem pushComplex_trans_pushComplexIso (hs : d.PushesForward s s')
    (φ : vertexComplex n ≅ vertexComplex n') :
    pushComplex n hs ≪≫ pushComplexIso hs φ = φ ≪≫ pushComplex n' hs := by
  rw [pushComplexIso, Iso.self_symm_id_assoc]

/-- The carried isomorphism of a composite. -/
theorem pushComplexIso_trans {n'' : FloerVertex X f s} (hs : d.PushesForward s s')
    (φ : vertexComplex n ≅ vertexComplex n') (ψ : vertexComplex n' ≅ vertexComplex n'') :
    pushComplexIso hs (φ ≪≫ ψ) = pushComplexIso hs φ ≪≫ pushComplexIso hs ψ := by
  simp [pushComplexIso]

/-- A carried homotopy equivalence gives the carried isomorphism. -/
theorem pushComplexIso_isoMk (hs : d.PushesForward s s') {φ : n.Chains →ₗ[ZMod 2] n'.Chains}
    {ψ : n'.Chains →ₗ[ZMod 2] n.Chains} (h : n.IsHomotopyInverse n' φ ψ) :
    pushComplexIso (n := n) (n' := n') hs (VariableComplex.isoMk h) =
      VariableComplex.isoMk (C := vertexComplex (n.push d hs)) (C' := vertexComplex (n'.push d hs))
        (FloerVertex.IsHomotopyInverse.push hs h) :=
  Iso.ext rfl

end FurtherProofs.FloerNaturality

end
