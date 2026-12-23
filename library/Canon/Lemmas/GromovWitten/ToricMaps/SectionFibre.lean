/-
The sections of the tangent bundle along the fixed maps with one graph, as a representation.
-/
import Canon.Lemmas.GromovWitten.ToricMaps.JoinedField
import Canon.Lemmas.GromovWitten.ToricMaps.SectionParts

/-!
# The sections of the pulled back tangent bundle as a representation

The graph of a fixed map to a toric threefold `X` gives a map `f` on every curve `C` that is put
together along the graph.  Here the spaces `H⁰(C, f^*TX)` are made a natural representation of the
torus.

## Main definitions

* `GromovWitten.ToricTriangulation.pullTangentSections`: the pull-back of sections.
* `GromovWitten.ToricTriangulation.MapGraph.sections`: the representation.

## Main result

* `GromovWitten.ToricTriangulation.MapGraph.tendsto_section_iff`: converging sections.
-/

open Filter Function Set Topology RiemannSurface StableMappingClass.Moduli
open scoped Manifold

noncomputable section

namespace GromovWitten.ToricTriangulation

variable {X : ToricTriangulation}

section pull

variable {n : ℕ} {C C' : NodalCurve n} {f : C.carrier → X.ComplexPoints}
  {f' : C'.carrier → X.ComplexPoints} {H : Biholomorph C.carrier C'.carrier}
  (hn : Sym2.map H.toEquiv '' C.nodePairs = C'.nodePairs) (hf : ∀ x, f' (H.toEquiv x) = f x)

/-- The **pull-back of sections** of the pulled back tangent bundle. -/
def pullTangentSections : tangentSections C'.node f' →ₗ[ℂ] tangentSections C.node f where
  toFun w := ⟨fun σ l y => w.1 σ l (H.toEquiv y), fun σ l y => by
      rw [← hf]
      exact ⟨fun hy => ((w.2.1 σ l _).1 hy).comp y (H.mdifferentiable_toFun y), (w.2.1 σ l _).2⟩,
    fun σ τ y => by
      rw [← hf]
      exact w.2.2.1 σ τ _, fun σ l k => apply_eq_of_mem_nodePairs w.2 (hn ▸ ⟨_, ⟨k, rfl⟩, rfl⟩)
        (Sym2.mem_mk_left _ _) (Sym2.mem_mk_right _ _) σ l⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- **The pull-back of sections respects the torus.** -/
theorem tangentSectionAction_pullTangentSections (hd : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin 3 → ℂ) f)
    (hd' : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin 3 → ℂ) f') {u : Fin 3 → ℂ} {ξ : atlas ℂ C.carrier → ℂ → ℂ}
    {ξ' : atlas ℂ C'.carrier → ℂ → ℂ} (hξ : IsTorusField C.node f u ξ)
    (hξ' : IsTorusField C'.node f' u ξ')
    (hH : tensorMap (-1) (biholHomeomorph H).toOpenPartialHomeomorph.symm ξ' = ξ)
    (w : tangentSections C'.node f') :
    tangentSectionAction hd hξ (pullTangentSections hn hf w) =
      pullTangentSections hn hf (tangentSectionAction hd' hξ' w) := by
  refine Subtype.ext (funext₂ fun σ l => funext fun y => ?_)
  by_cases hy : f' (H.toEquiv y) ∈ (chart σ).source
  · have : Nonempty C.carrier := ⟨y⟩
    have ho : IsOpenEmbedding H.toEquiv := (biholHomeomorph H).isOpenEmbedding
    have hE : (biholHomeomorph H).toOpenPartialHomeomorph =
        ho.toOpenPartialHomeomorph H.toEquiv := by
      refine OpenPartialHomeomorph.ext _ _ (fun _ => rfl) (fun x => ?_) (by simp)
      obtain ⟨x, rfl⟩ := H.toEquiv.surjective x
      exact ((biholHomeomorph H).symm_apply_apply x).trans
        (ho.toOpenPartialHomeomorph_left_inv _).symm
    have h := FixedMaps.fieldDerivative_tensorMap (j := H.toEquiv) H.mdifferentiable_toFun ho
      hξ'.mem_vectorFields ((w.2.1 σ l _).1 hy)
    rw [← hE, hH] at h
    exact (tangentSectionAction_apply hd hξ _ l (hf y ▸ hy)).trans ((congrArg (_ - ·) h).trans
      (tangentSectionAction_apply hd' hξ' w l hy).symm)
  · exact (((tangentSectionAction hd hξ (pullTangentSections hn hf w)).2.1 σ l y).2
      (hf y ▸ hy)).trans (((tangentSectionAction hd' hξ' w).2.1 σ l _).2 hy).symm

end pull

namespace MapGraph

open CurveGraph

variable {V E : Type} [DecidableEq V] [Finite E] {n : ℕ} (Γ : X.MapGraph V E n)
  (hΓ : Γ.IsConnected) (u : Fin 3 → ℂ)

/-- The spaces **`H⁰(C, f^*TX)`** of the joined curves `C` with their maps `f` to `X`.  Sections
converge when their values do so. -/
def sections : Γ.joinedCurves.Representation where
  space A := tangentSections A.domain.node (Γ.toMap A)
  action A := tangentSectionAction (Γ.mdifferentiable_toMap A) (isTorusField_toMap A hΓ u)
  map I := pullTangentSections I.symm.image_nodePairs (toMap_domain I.symm)
  map_action I w := (tangentSectionAction_pullTangentSections I.symm.image_nodePairs
    (toMap_domain I.symm) _ _ _ _ (I.symm.tensorMap_torusField hΓ _) w).symm
  TendsTo {A D} h w w₀ := ∀ σ l y, Tendsto
    (fun k => (w k).1 σ l (A.extend (D k) (fun v => h v k) y)) atTop (𝓝 (w₀.1 σ l y))

variable {Γ}

omit [Finite E] in
/-- The points at a vertex correspond. -/
theorem extend_mem_vertexSet {A D : JoinedCurve Γ.toCurveGraph}
    (h : ∀ v, (A.part v).carrier → (D.part v).carrier) {v : V} {y : A.domain.carrier}
    (hy : y ∈ vertexSet Γ A.curve A.cover v) :
    A.extend D h y ∈ vertexSet Γ D.curve D.cover v := by
  rcases hy with ⟨hv, x, rfl⟩ | ⟨s, hs, rfl⟩
  · exact .inl ⟨hv, _, (A.extend_curve D h hv x).symm⟩
  · exact .inr ⟨s, hs, (A.extend_cover D h _ _).symm⟩

omit [Finite E] in
/-- **Sections over joined curves converge** when their parts do. -/
theorem tendsto_section_iff (hp : ∀ v, Γ.IsPoint v → ∃ s, Γ.slotVertex (.inl s) = v)
    {A : JoinedCurve Γ.toCurveGraph} {D : ℕ → JoinedCurve Γ.toCurveGraph}
    (h : ∀ v k, (A.part v).carrier → ((D k).part v).carrier)
    (w : ∀ k, tangentSections (D k).domain.node (Γ.toMap (D k)))
    (w₀ : tangentSections A.domain.node (Γ.toMap A)) :
    (∀ σ l y, Tendsto (fun k => (w k).1 σ l (A.extend (D k) (fun v => h v k) y)) atTop
        (𝓝 (w₀.1 σ l y))) ↔
      Tendsto (fun k => (isAssembly_toMap (D k)).sectionParts hp (w k)) atTop
        (𝓝 ((isAssembly_toMap A).sectionParts hp w₀)) := by
  simp only [Prod.tendsto_iff, tendsto_pi_nhds, tendsto_subtype_rng]
  constructor
  · intro H
    refine ⟨fun v l => ?_, fun i σ l z => ?_⟩
    · obtain ⟨y, hy⟩ := nonempty_vertexSet (i := A.curve) (j := A.cover) hp v
      rw [(isAssembly_toMap A).sectionParts_fst_eq hp w₀ hy]
      exact (H _ l y).congr fun k =>
        ((isAssembly_toMap (D k)).sectionParts_fst_eq hp (w k) (extend_mem_vertexSet _ hy) l).symm
    · exact (H σ l (A.cover i z)).congr fun k =>
        congrArg ((w k).1 σ l) (A.extend_cover (D k) (fun v => h v k) i z)
  · rintro ⟨H1, H2⟩ σ l y
    obtain ⟨⟨⟨v, hv⟩, x⟩ | ⟨i, z⟩, rfl⟩ := A.isJoined.bijective.2 y
    · have hy : A.curve v x ∈ vertexSet Γ A.curve A.cover v := .inl ⟨hv, x, rfl⟩
      by_cases hσ : Γ.place v = σ
      · subst hσ
        have h1 := H1 v l
        rw [(isAssembly_toMap A).sectionParts_fst_eq hp w₀ hy] at h1
        exact h1.congr fun k =>
          (isAssembly_toMap (D k)).sectionParts_fst_eq hp (w k) (extend_mem_vertexSet _ hy) l
      · have h1 (A : JoinedCurve Γ.toCurveGraph) (w : tangentSections A.domain.node (Γ.toMap A)) {y}
            (hy : y ∈ vertexSet Γ A.curve A.cover v) : w.1 σ l y = 0 := by
          refine (w.2.1 σ l y).2 fun h => hσ ?_
          rwa [(isAssembly_toMap A).apply_of_mem_vertexSet hy, fixedPoint_mem_source] at h
        exact (h1 A w₀ hy).symm ▸ tendsto_const_nhds.congr fun k =>
          (h1 (D k) (w k) (extend_mem_vertexSet _ hy)).symm
    · exact (H2 i σ l z).congr fun k =>
        (congrArg ((w k).1 σ l) (A.extend_cover (D k) (fun v => h v k) i z)).symm

end MapGraph

end GromovWitten.ToricTriangulation
