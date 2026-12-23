/-
The tautological maps of isotopies away from the circles.
-/
import Canon.Lemmas.FloerApplications.Signs.Marked.DiffeotopyOrientation
import Canon.Lemmas.FurtherTheory.FloerNaturality.Proofs.Continuity.SideIsotopy
import Canon.Lemmas.FloerTheory.GenericPaths.Proofs.Nonempty
import Canon.Lemmas.FurtherProofs.FloerNaturality.AtRest.Proofs.MovedFamily
import Canon.Lemmas.SymmetricProduct.Topology

/-!
# The tautological maps of isotopies away from the circles

An isotopy of a based manifold that keeps the surface of a vertex and is at rest near its circles
carries some vertex on the same embedded diagram to one that regular choices join to it, and the
tautological map is induced by `[x, i] ↦ [x, i]`.

## Main results

* `FurtherProofs.FloerNaturality.exists_joined_of_atRest`: the path of regular choices.
* `FurtherProofs.FloerNaturality.exists_sameGenerators_of_atRest`: the tautological maps.
-/

open scoped Manifold ContDiff Topology Polynomial
open Set Function HeegaardFloer FloerAnalysis SymmetricProductSpace FurtherTheory.FloerNaturality

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {X : BasedThreeManifold} {f : Flavour} {s : X.SpinClass}

/-- The diagram with a larger open set whose closure misses the tori. -/
@[reducible]
def enlarge (D : AnalyticDiagram X.orientation) {V : Set D.SymProduct} (hV : IsOpen V)
    (hDV : D.nearDiagonal ⊆ V) (hT : Disjoint (closure V)
      (torus (range ∘ D.lower) ∪ torus (range ∘ D.upper))) : AnalyticDiagram X.orientation :=
  { D with
    nearDiagonal := V
    exists_isNearlySymmetric := by
      obtain ⟨J, ⟨h1, h2, -, h4, h5, -, h7⟩, -⟩ := D.exists_isNearlySymmetric
      exact ⟨_, ⟨h1, h2, hV, h4.trans hDV, h5.trans hDV, hT.mono_left subset_closure, h7⟩,
        ComplexStructurePath.isNearlySymmetricPathFor_smul_I (h4.trans hDV) _⟩
    disjoint_closure := hT }

/-- A larger open set whose closure misses two tori and that contains all tuples with a point
outside a given neighbourhood of the circles. -/
theorem exists_nearDiagonal {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [Nonempty S] {d : ℕ} {V₀ : Set (SymmetricProductSpace S d)}
    {c c' : Fin d → Circle → S} (hc : ∀ i, Continuous (c i)) (hc' : ∀ i, Continuous (c' i))
    (h₀ : Disjoint (closure V₀) (torus (range ∘ c) ∪ torus (range ∘ c'))) {O : Set S}
    (hO : IsOpen O) (hcO : ∀ i t, c i t ∈ O) (hcO' : ∀ i t, c' i t ∈ O) :
    ∃ V : Set (SymmetricProductSpace S d), IsOpen V ∧ V₀ ⊆ V ∧
      Disjoint (closure V) (torus (range ∘ c) ∪ torus (range ∘ c')) ∧
      ∀ x ∉ V, ∀ p ∈ points x, p ∈ O := by
  have : LocallyCompactSpace (SymmetricProductSpace S d) :=
    Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ, Fin d → ℂ)
  have hT : ∀ {c : Fin d → Circle → S}, (∀ i, Continuous (c i)) → (∀ i t, c i t ∈ O) →
      IsCompact (torus (range ∘ c)) ∧ torus (range ∘ c) ⊆ {x | ∀ p ∈ points x, p ∈ O} :=
    fun {c} hc hcO => by
      refine ⟨?_, ?_⟩
      · convert (isCompact_univ_pi fun i => isCompact_range (hc i)).image
          SymmetricProductSpace.mk.continuous
        ext x
        exact ⟨fun ⟨q, hq, e⟩ => ⟨q, fun i _ => hq i, e⟩,
          fun ⟨q, hq, e⟩ => ⟨q, fun i => hq i trivial, e⟩⟩
      · rintro _ ⟨q, hq, rfl⟩ p hp
        obtain ⟨i, rfl⟩ := mem_points_mk.1 hp
        obtain ⟨t, ht⟩ := hq i
        exact ht ▸ hcO i t
  obtain ⟨hl1, hl2⟩ := hT hc hcO
  obtain ⟨hu1, hu2⟩ := hT hc' hcO'
  obtain ⟨U, hU, hTU, hUW⟩ := (hl1.union hu1).exists_isOpen_closure_subset
    (((isOpen_setOf_forall_mem hO).inter
      (isClosed_closure (s := V₀)).isOpen_compl).mem_nhdsSet.2 fun x hx =>
        ⟨union_subset hl2 hu2 hx, fun h => disjoint_left.1 h₀ h hx⟩)
  refine ⟨(closure U)ᶜ, isClosed_closure.isOpen_compl, fun x hx hxU => ?_, ?_, fun x hx => ?_⟩
  · exact (hUW hxU).2 (subset_closure hx)
  · refine disjoint_left.2 fun x hx hxT => ?_
    have h1 : closure (closure U)ᶜ ⊆ Uᶜ :=
      closure_minimal (compl_subset_compl.2 subset_closure) hU.isClosed_compl
    exact h1 hx (hTU hxT)
  · exact (hUW (not_not.1 hx)).1

/-- The vertex on the moved diagram. -/
@[reducible]
def IsAtRest.vertex {n : FloerVertex X f s} {O : Set n.diagram.Surface}
    {e : n.diagram.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ n.diagram.Surface} (h : IsAtRest n.diagram O e) :
    FloerVertex X f s where
  diagram := h.diagram
  path := n.path
  inclusion_basepoint :=
    (congrArg n.diagram.inclusion h.apply_basepoint).trans n.inclusion_basepoint
  isAdmissible := h.isAdmissibleFor n.isAdmissible
  mem_generic := h.genericPaths_diagram ▸ n.mem_generic

/-- **Isotopies away from the circles.**  On the embedded diagram of a strongly admissible vertex
there is a vertex that regular choices join to an image of it under the isotopy, for which the
isotopy matches the generators as the identity does. -/
theorem exists_joined_of_atRest (n : FloerVertex X f s)
    (hadm : n.diagram.IsAdmissibleFor .minus s) {Ψ : ℝ → BasedDiffeomorphism X X}
    (hΨ : IsSideIsotopy n.diagram.lowerBody Ψ) {O : Set X.carrier} (hO : IsOpen O)
    (hl : ∀ i, range (n.diagram.inclusion ∘ n.diagram.lower i) ⊆ O)
    (hu : ∀ i, range (n.diagram.inclusion ∘ n.diagram.upper i) ⊆ O)
    (hfix : ∀ t p, n.diagram.inclusion p ∈ O →
      Ψ t (n.diagram.inclusion p) = n.diagram.inclusion p) :
    ∃ m m' : FloerVertex X f s, m.diagram.lowerBody = n.diagram.lowerBody ∧
      AreJoinedByRegularChoices s m.diagram m.path m'.diagram m'.path ∧
      ∃ k h : m.diagram.Surface ≃ₜ m'.diagram.Surface,
        IsTransport (Ψ 1).toDiffeomorph m.diagram m.path m'.diagram m'.path k ∧
        IsImageDiagram (Diffeomorph.refl (𝓡 3) X.carrier ∞) m.diagram m'.diagram h ∧
        ∀ (x : m.diagram.spinGenerators s) (y : m'.diagram.spinGenerators s),
          Carries k x.1.1 y.1.1 ↔ Carries h x.1.1 y.1.1 := by
  have hemb := isSmoothEmbedding_inclusion n.diagram
  have : T2Space n.diagram.Surface := hemb.isEmbedding.t2Space
  obtain ⟨Φ, hΦ, hΦΨ⟩ := hΨ.exists_restrict n.inclusion_basepoint
  obtain ⟨V, hV, hDV, hVT, hVO⟩ := exists_nearDiagonal
    (fun i => ((AnalyticBridge.pointed n.diagram i.pos).lower_isSmoothEmbedding
      i).isEmbedding.continuous)
    (fun i => ((AnalyticBridge.pointed n.diagram i.pos).upper_isSmoothEmbedding
      i).isEmbedding.continuous) n.diagram.disjoint_closure
    (hO.preimage hemb.contMDiff.continuous) (fun i t => hl i ⟨t, rfl⟩) fun i t => hu i ⟨t, rfl⟩
  obtain ⟨J, hJ⟩ := FloerTheory.GenericPaths.nonempty_genericPaths (enlarge n.diagram hV hDV hVT)
  set m : FloerVertex X f s :=
    { diagram := enlarge n.diagram hV hDV hVT
      path := J
      inclusion_basepoint := n.inclusion_basepoint
      isAdmissible := n.isAdmissible
      mem_generic := hJ } with hm
  have h : ∀ t, IsAtRest m.diagram (n.diagram.inclusion ⁻¹' O) (Φ t) := fun t =>
    { isOpen := hO.preimage hemb.contMDiff.continuous
      mem_of_notMem := hVO
      eqOn := fun p hp => hemb.isEmbedding.injective ((hΦΨ t p).trans (hfix t p hp))
      det_pos := fun p => FarFloer.Signs.isOrientationPreservingOn_of_diffeotopy Φ hΦ.contMDiff
        hΦ.apply_zero t p (mem_univ p)
      apply_basepoint := hΦ.eq_of_mem t _ rfl }
  have h1 : ∀ p, (Ψ 1).toDiffeomorph (n.diagram.inclusion (Φ 0 p)) = n.diagram.inclusion (Φ 1 p) :=
    fun p => by
      rw [hΦ.apply_zero]
      exact (hΦΨ 1 p).symm
  have hc : ∀ {c : Fin (n.diagram.genus + 1 - 1) → Circle → n.diagram.Surface},
      (range fun i => (Ψ 1).toDiffeomorph '' range ((n.diagram.inclusion ∘ Φ 0) ∘ c i)) =
        range fun i => range ((n.diagram.inclusion ∘ Φ 1) ∘ c i) := fun {c} =>
    congrArg range (funext fun i => (range_comp _ _).symm.trans
      (congrArg range (funext fun t => h1 (c i t))))
  have him : IsTransport (Ψ 1).toDiffeomorph (h 0).diagram J (h 1).diagram J
      (Homeomorph.refl n.diagram.Surface) :=
    ⟨⟨rfl, hΨ.image_eq 1, image_upperBody_eq (hΨ.image_eq 1), funext fun p => (h1 p).symm, hc, hc,
      rfl⟩, mdifferentiable_id, mdifferentiable_id, intertwinesPaths_id J⟩
  refine ⟨(h 0).vertex, (h 1).vertex, rfl,
    IsAtRest.areJoinedByRegularChoices (D := m.diagram) hadm h hΦ.contMDiff hJ, _, _, him,
    ((h 0).agreeUpToStructure (h 1)).1, fun x y => ?_⟩
  refine exists₂_congr fun p σ => and_congr_right fun hp => ?_
  have hpO : ∀ k, (Φ 0).trans (Φ 1).symm (p k) = p k := fun k =>
    ((h 0).trans_symm_apply (h 1) (hVO x.1.1 (fun hV => disjoint_left.1 hVT (subset_closure hV)
      (Or.inl x.1.2.1)) _ (hp ▸ mem_points_mk.2 ⟨k, rfl⟩))).1
  rw [show ⇑(Homeomorph.refl n.diagram.Surface) ∘ p ∘ σ =
    ((Φ 0).trans (Φ 1).symm).toHomeomorph ∘ p ∘ σ from funext fun k => (hpO (σ k)).symm]

/-- The tautological maps of the isotopy are the maps `[x, i] ↦ [x, i]`. -/
theorem exists_sameGenerators_of_atRest (n : FloerVertex X f s)
    (hadm : n.diagram.IsAdmissibleFor .minus s) {Ψ : ℝ → BasedDiffeomorphism X X}
    (hΨ : IsSideIsotopy n.diagram.lowerBody Ψ) {O : Set X.carrier} (hO : IsOpen O)
    (hl : ∀ i, range (n.diagram.inclusion ∘ n.diagram.lower i) ⊆ O)
    (hu : ∀ i, range (n.diagram.inclusion ∘ n.diagram.upper i) ⊆ O)
    (hfix : ∀ t p, n.diagram.inclusion p ∈ O →
      Ψ t (n.diagram.inclusion p) = n.diagram.inclusion p) :
    ∃ m m' : FloerVertex X f s, m.diagram.lowerBody = n.diagram.lowerBody ∧ m.IsImage (Ψ 1) m' ∧
      AreJoinedByRegularChoices s m.diagram m.path m'.diagram m'.path ∧
      ∃ h : m.diagram.Surface ≃ₜ m'.diagram.Surface,
        IsImageDiagram (Diffeomorph.refl (𝓡 3) X.carrier ∞) m.diagram m'.diagram h ∧
        ∀ t, IsTautologicalMap (Ψ 1) f s s m.diagram m.path m'.diagram m'.path t →
          InducesOnHomology (sameGenerators f s h) t := by
  obtain ⟨m, m', hm, hp, k, h, hk, hh, hkh⟩ :=
    exists_joined_of_atRest n hadm hΨ hO hl hu hfix
  refine ⟨m, m', hm, ⟨k, hk⟩, hp, h, hh, fun t ⟨_, k', hk', ht⟩ => ?_⟩
  obtain rfl : k' = k := Homeomorph.ext fun p =>
    m'.diagram.isDiagram.complexStructure.isEmbedding.injective
      ((congrFun hk'.1.2.2.2.1 p).trans (congrFun hk.1.2.2.2.1 p).symm)
  unfold sameGenerators
  simp only [hkh] at ht
  exact ht

end FurtherProofs.FloerNaturality
