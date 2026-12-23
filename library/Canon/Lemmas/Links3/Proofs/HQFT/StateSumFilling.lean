import Canon.AlgebraicTopology.HQFT.GradedStateSum.Proofs.Theory.StateSum
import Canon.Lemmas.Links3.HQFT.FillingPaths
import Mathlib.Topology.Homotopy.Product

/-!
# Trivialized surfaces, fillings and their state sums, twice

The proofs on the state sum homotopy quantum field theory have their own marks of surfaces, with
paths instead of a characteristic system, and their own fillings of cobordisms with a value. A mark
with base points among its vertices and constant paths there gives an official trivialization, with
the same colourings, and a filling gives an official one. All official trivializations and fillings
arise in this way. The value puts the weights of the ends on the outgoing one and the official state
sum on the incoming one, so that they are conjugate by these weights.

## Main definitions

* `Published3.Links.StateSumFilling.trivialization`: the trivialization of a mark.
* `Published3.Links.StateSumFilling.edgeColouringEquiv`, `colouringEquiv`: the colourings.
* `Published3.Links.StateSumFilling.filling`: the official filling of a filling.

## Main results

* `Published3.Links.StateSumFilling.exists_trivialization_eq`: all trivializations come from marks.
* `Published3.Links.StateSumFilling.trivialization_eq_iff`: homotopic paths give the same one.
* `Published3.Links.StateSumFilling.filling_surjective`: all fillings come from fillings.
* `Published3.Links.StateSumFilling.stateSum_eq`: the state sums.
-/

open CategoryTheory MonoidalCategory TensorCat HQFT.StateSum
open scoped Manifold

universe u w w' v u₁ v₁

noncomputable section

namespace Published3.Links.StateSumFilling

variable {X : Type v} [TopologicalSpace X] {x : X} {G : Type w'} [Group G]
  (φ : FundamentalGroup.Concat X x ≃* G) {M : HQFT.XManifold.{u} X x 2}

/-- The base points of the surface are vertices of the mark, and their paths are constant. -/
def IsBased (m : Mark x M) : Prop :=
  M.basepoints ⊆ Set.range m.T.vertex ∧
    ∀ v, m.T.vertex v ∈ M.basepoints → ∀ t, m.path v t = x

/-- **The official trivialization of a mark**: the classes of the edges are the characteristic
system. -/
def trivialization {m : Mark x M} (hm : IsBased m) : XTrivialization M where
  T := m.T
  isOfClass := m.isOfClass
  basepoints_subset := hm.1
  system := edgeHolonomy (MulEquiv.refl _) m.T M.charMap m.path
  isCharacteristicSystem :=
    (VertexPaths.exists_hasEdgeHolonomy_iff _ _ _ hm.1 _).2 ⟨m.path, hm.2, rfl⟩

/-- **Every official trivialization comes from a mark.** -/
theorem exists_trivialization_eq (τ : XTrivialization M) :
    ∃ (m : Mark x M) (hm : IsBased m), trivialization hm = τ := by
  obtain ⟨T, hT, hB, g, hg⟩ := τ
  obtain ⟨δ, hδ, rfl⟩ := (VertexPaths.exists_hasEdgeHolonomy_iff _ _ _ hB _).1 hg
  exact ⟨⟨T, hT, δ⟩, ⟨hB, hδ⟩, rfl⟩

/-- **Marks with the same triangulation give the same trivialization exactly when their paths are
homotopic.** -/
theorem trivialization_eq_iff {T : TriangulationB M.M} {hT : T.IsOfClass (𝓡 2) 1}
    {δ δ' : ∀ v, Path (M.charMap (T.vertex v)) x} (h : IsBased ⟨T, hT, δ⟩)
    (h' : IsBased ⟨T, hT, δ'⟩) :
    trivialization h = trivialization h' ↔ ∀ v, (δ v).Homotopic (δ' v) := by
  refine ⟨fun he v => XTrivialization.homotopic_of_edgeHolonomy_eq h.1 (fun v hv => ?_)
    (φ := MulEquiv.refl _) (eq_of_heq (XTrivialization.mk.inj he).2) v, fun he => ?_⟩
  · change (δ v).Homotopic (δ' v)
    rw [show δ v = δ' v from Path.ext (funext fun t => (h.2 v hv t).trans (h'.2 v hv t).symm)]
  · unfold trivialization
    congr 1
    exact VertexPaths.edgeHolonomy_congr T _ M.charMap he

/-- The degree of an edge is the inverse of its official holonomy. -/
theorem deg_eq {m : Mark x M} (hm : IsBased m)
    (e : m.T.complex.toPreAbstractSimplicialComplex.OrdEdge) :
    m.deg φ e.1.1 e.1.2 = ((trivialization hm).holonomy φ e)⁻¹ :=
  edgeDegree_of_mem _ _ _ _ e.2.2

variable {k : Type w} [Field k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [IsAdditiveSpherical k C] {γ : Grading G C} (R : Reps k γ)

/-- **The colourings of the edges of a marked surface are the official ones.** -/
def edgeColouringEquiv {m : Mark x M} (hm : IsBased m) :
    m.EdgeColouring φ R ≃ (trivialization hm).EdgeColouring φ R.n :=
  Equiv.piCongrRight fun e => m.edgeEquivGraded (deg_eq φ hm) e

/-- **The colourings of a marked surface are the official ones.** -/
def colouringEquiv {m : Mark x M} (hm : IsBased m) :
    m.Col φ R ≃ (trivialization hm).Colouring φ (gradedSimples R.isRepresentative) :=
  Equiv.sigmaCongr (edgeColouringEquiv φ R hm) fun _ => Equiv.refl _

variable {W : HQFT.XCobordism.{u} X x 2} {m₀ : Mark x W.xBase₀} {m₁ : Mark x W.xBase₁}
  (h₀ : IsBased m₀) (h₁ : IsBased m₁)

/-- **The official filling of a filling.** -/
def filling (F : Filling W m₀ m₁) : XFilling W (trivialization h₀) (trivialization h₁) :=
  .ofPaths
    { T := F.T
      sign := F.sign
      isFundamentalCycle := F.isFundamentalCycle
      ι₀ := F.ι₀
      ι₁ := F.ι₁
      isSubtriangulation₀ := ⟨F.injective₀, F.lt₀, F.mem₀, F.apply₀⟩
      isSubtriangulation₁ := ⟨F.injective₁, F.lt₁, F.mem₁, F.apply₁⟩ }
    F.isOfClass h₀.2 h₁.2 rfl rfl F.path₀ F.path₁

/-- **Every official filling comes from a filling.** -/
theorem filling_surjective : Function.Surjective (filling (W := W) h₀ h₁) := fun F => by
  obtain ⟨δ, hδ, hδ₀, hδ₁⟩ := F.exists_paths h₀.2 h₁.2 rfl rfl
  refine ⟨{ T := F.T
            isOfClass := F.isOfClass
            sign := F.sign
            isFundamentalCycle := F.isFundamentalCycle
            ι₀ := F.ι₀
            ι₁ := F.ι₁
            injective₀ := F.isSubtriangulation₀.injective
            injective₁ := F.isSubtriangulation₁.injective
            lt₀ := F.isSubtriangulation₀.lt
            lt₁ := F.isSubtriangulation₁.lt
            mem₀ := F.isSubtriangulation₀.mem
            mem₁ := F.isSubtriangulation₁.mem
            apply₀ := F.isSubtriangulation₀.apply
            apply₁ := F.isSubtriangulation₁.apply
            path := δ
            path₀ := hδ₀
            path₁ := hδ₁ }, ?_⟩
  have h {g} (hg : g = F.system) (h1 h2 h3) :
      (⟨F.toCobordismTriangulation, F.isOfClass, g, h1, h2, h3⟩ : XFilling W _ _) = F := by
    subst hg
    rfl
  exact h hδ _ _ _

/-- The square that a path runs through in a homotopy. -/
theorem homotopic_square {N : Type*} [TopologicalSpace N] {f f' : C(N, X)}
    (H : ContinuousMap.Homotopy f f') {a b : N} (p : Path a b) :
    ((p.map f.continuous).trans (H.evalAt b)).Homotopic
      ((H.evalAt a).trans (p.map f'.continuous)) := by
  obtain ⟨K, h₀, h₁⟩ := H
  obtain rfl : f = K.comp ⟨fun m => (0, m), by fun_prop⟩ :=
    ContinuousMap.ext fun m => (h₀ m).symm
  obtain rfl : f' = K.comp ⟨fun m => (1, m), by fun_prop⟩ :=
    ContinuousMap.ext fun m => (h₁ m).symm
  let α : Path (0 : unitInterval) 1 := ⟨ContinuousMap.id _, rfl, rfl⟩
  have h : (((Path.refl (0 : unitInterval)).prod p).trans (α.prod (Path.refl b))).Homotopic
      ((α.prod (Path.refl a)).trans ((Path.refl (1 : unitInterval)).prod p)) := by
    rw [Path.trans_prod_eq_prod_trans, Path.trans_prod_eq_prod_trans]
    exact ⟨(Path.Homotopic.prodHomotopy (Path.Homotopy.reflTrans α)
      (Path.Homotopy.transRefl p)).trans (Path.Homotopic.prodHomotopy
        (Path.Homotopy.transRefl α) (Path.Homotopy.reflTrans p)).symm⟩
  have h' := h.map K
  rw [Path.map_trans, Path.map_trans] at h'
  exact h'

/-- The loops at the base point that a square gives. -/
theorem homotopic_loop {a b c d : X} {A : Path a c} {B : Path b d} {P : Path a b} {Q : Path c d}
    (h : (P.trans B).Homotopic (A.trans Q)) (hc : c = x) (hd : d = x) {δ : Path c x}
    {δ' : Path d x} (hδ : ∀ t, δ t = x) (hδ' : ∀ t, δ' t = x) :
    (((A.cast rfl hc.symm).symm.trans P).trans (B.cast rfl hd.symm)).Homotopic
      ((δ.symm.trans Q).trans δ') := by
  subst hc
  subst hd
  obtain rfl : δ = Path.refl _ := Path.ext (funext hδ)
  obtain rfl : δ' = Path.refl _ := Path.ext (funext hδ')
  rw [Path.refl_symm]
  have e₁ : ((A.symm.trans P).trans B).Homotopic (A.symm.trans (P.trans B)) :=
    ⟨Path.Homotopy.transAssoc _ _ _⟩
  have e₂ : (A.symm.trans (P.trans B)).Homotopic (A.symm.trans (A.trans Q)) :=
    Path.Homotopic.hcomp (Path.Homotopic.refl _) h
  have e₃ : (A.symm.trans (A.trans Q)).Homotopic ((A.symm.trans A).trans Q) :=
    ⟨(Path.Homotopy.transAssoc _ _ _).symm⟩
  have e₄ : ((A.symm.trans A).trans Q).Homotopic ((Path.refl _).trans Q) :=
    Path.Homotopic.hcomp ⟨(Path.Homotopy.reflSymmTrans A).symm⟩ (Path.Homotopic.refl _)
  have e₅ : ((Path.refl _).trans Q).Homotopic (((Path.refl _).trans Q).trans (Path.refl _)) :=
    ⟨(Path.Homotopy.transRefl _).symm⟩
  exact e₁.trans (e₂.trans (e₃.trans (e₄.trans e₅)))

open DefectTQFT HQFT in
/-- With the paths of the official state sum, the edges have the holonomies of the system. -/
theorem edgeLabel_eq {τ₀ : XTrivialization W.xBase₀} {τ₁ : XTrivialization W.xBase₁}
    (F : XFilling W τ₀ τ₁) :
    edgeLabel (φ : FundamentalGroup.Concat X x →* G) F.T W.charMap
      (fun v =>
        (F.isCharacteristicSystem.choose_spec.1.some.toHomotopy.evalAt (F.T.vertex v)).cast rfl
          (F.isCharacteristicSystem.choose_spec.2.1 v).symm) = fun e => φ (F.system e) := by
  have hs := F.isCharacteristicSystem.choose_spec
  obtain ⟨δ, hδ, hg⟩ : ∃ δ : ∀ v, Path (F.isCharacteristicSystem.choose (F.T.vertex v)) x,
      (∀ v, F.T.vertex v ∈ Set.range F.T.vertex → ∀ t, δ v t = x) ∧
        edgeHolonomy (MulEquiv.refl _) F.T F.isCharacteristicSystem.choose δ = F.system :=
    Iff.mp (VertexPaths.exists_hasEdgeHolonomy_iff _ _ _ subset_rfl _)
      ⟨_, ContinuousMap.HomotopicRel.refl _, hs.2⟩
  funext e
  refine Eq.trans ?_ (congrArg φ (congrFun hg e))
  have h := fun p : Path (F.T.vertex e.1.1) (F.T.vertex e.1.2) =>
    homotopic_loop (homotopic_square hs.1.some.toHomotopy p) (hs.2.1 e.1.1) (hs.2.1 e.1.2)
      (hδ e.1.1 ⟨_, rfl⟩) (hδ e.1.2 ⟨_, rfl⟩)
  first
    | refine congrArg φ (Quotient.sound (s := Path.Homotopic.setoid x x) ?_)
    | refine congrArg (fun q => φ (MulOpposite.op q))
        (Quotient.sound (s := Path.Homotopic.setoid x x) ?_)
  change Path.Homotopic _ _
  first
    | exact h _
    | (try refine Path.Homotopic.trans ⟨(Path.Homotopy.transAssoc _ _ _).symm⟩ ?_
       try refine Path.Homotopic.trans ?_ ⟨Path.Homotopy.transAssoc _ _ _⟩
       exact h _)

variable (hγ : γ.IsGFusion k) {n : G → ℕ} {S : ∀ a, Fin (n a) → C}
  (hS : ∀ a, γ.IsRepresentativeSimples k a (S a))

open DefectTQFT HQFT in
/-- The state sum for given paths is the one for the labels of the edges. -/
theorem gradedStateSum_eq {T₀ : TriangulationB W.xBase₀.M} {T₁ : TriangulationB W.xBase₁.M}
    (F : DefectTQFT.CobordismTriangulation W T₀ T₁)
    (ε : ∀ v, Path (W.charMap (F.T.vertex v)) x)
    {α : F.T.complex.toPreAbstractSimplicialComplex.OrdEdge → G}
    {α₀ : T₀.complex.toPreAbstractSimplicialComplex.OrdEdge → G}
    {α₁ : T₁.complex.toPreAbstractSimplicialComplex.OrdEdge → G}
    (h : edgeLabel (φ : FundamentalGroup.Concat X x →* G) F.T W.charMap ε = α)
    (hα₀ : α ∘ F.isSubtriangulation₀.edge = α₀) (hα₁ : α ∘ F.isSubtriangulation₁.edge = α₁) :
    DefectTQFT.CobordismTriangulation.gradedStateSum (S := gradedSimples hS) (φ := φ) (F := F)
        (ε := ε) (α₀ := α₀) (α₁ := α₁) =
      DefectTQFT.orientedGradedStateSum (gradedSimples hS) F.T F.sign α
        T₀.complex.toPreAbstractSimplicialComplex α₀ F.ι₀
        T₁.complex.toPreAbstractSimplicialComplex α₁ F.ι₁ := by
  subst h
  subst hα₀
  subst hα₁
  refine Eq.trans (dif_pos ⟨rfl, rfl⟩) ?_
  exact FurtherTheory.labelledStateSum_eq_fusionStateSum ..

/-- The official state sum is the one for the holonomies of the system. -/
theorem stateSum_eq_orientedGradedStateSum {τ₀ : XTrivialization W.xBase₀}
    {τ₁ : XTrivialization W.xBase₁} (F : XFilling W τ₀ τ₁) :
    F.stateSum φ (gradedSimples hS) =
      DefectTQFT.orientedGradedStateSum (gradedSimples hS) F.T F.sign (fun e => φ (F.system e))
        τ₀.T.complex.toPreAbstractSimplicialComplex (τ₀.holonomy φ) F.ι₀
        τ₁.T.complex.toPreAbstractSimplicialComplex (τ₁.holonomy φ) F.ι₁ :=
  gradedStateSum_eq φ hS F.toCobordismTriangulation _ (edgeLabel_eq φ F)
    (funext fun e => congrArg φ (F.system_incoming e (F.isSubtriangulation₀.edge e) rfl))
    (funext fun e => congrArg φ (F.system_outgoing e (F.isSubtriangulation₁.edge e) rfl))

/-- **The state sums agree up to the weights of the ends.** The official state sum of a filling, in
the standard bases of the spaces of the triangles, is its value conjugated by the weights of the
coloured ends. -/
theorem stateSum_eq (hD : PivotalCategoryB.categoryDim k (S 1) ≠ 0) (F : Filling W m₀ m₁)
    (c₁ : m₁.Col φ (Reps.ofFamily hγ n S hS)) (c₀ : m₀.Col φ (Reps.ofFamily hγ n S hS)) :
    (filling h₀ h₁ F).stateSum φ (gradedSimples hS) (colouringEquiv φ _ h₁ c₁)
        (colouringEquiv φ _ h₀ c₀) =
      (gradedWeight hS m₁.T (colouringEquiv φ _ h₁ c₁))⁻¹ *
          F.value φ (Reps.ofFamily hγ n S hS) c₁ c₀ *
        gradedWeight hS m₀.T (colouringEquiv φ _ h₀ c₀) := by
  rw [stateSum_eq_orientedGradedStateSum φ hS (filling h₀ h₁ F)]
  exact F.orientedGradedStateSum_eq_value hγ hS (deg_eq φ h₀) (deg_eq φ h₁)
    (fun e => edgeDegree_of_mem _ _ _ _ e.2.2) hD c₁ c₀

end Published3.Links.StateSumFilling
