import Canon.LanglandsStatement.LocalSystem
import Canon.Lemmas.DerivedGeometry.MappingPrestack.FieldPoints
import Canon.Lemmas.LanglandsTheory.RepresentationObject.IncidenceEdges
import Mathlib.AlgebraicGeometry.Group.Affine
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

/-!
# Points of the de Rham prestack of an affine scheme are seen by fields

A point of `Y_dR` over an edge of animated algebras is determined by its start.  For affine `Y`
two different points over `A` stay different along some edge from `A` to a field, since the ring
`(π₀ A)_red` is reduced.

## Main results

* `LanglandsTheory.FieldValues.deRham_ext`: simplices of `Y_dR` are determined by their algebras
  and their first vertex.
* `LanglandsTheory.FieldValues.exists_edge_separating`: different points of an affine `Y_dR` over
  an algebra differ at a field.
* `LanglandsTheory.FieldValues.exists_eq_of_liesInGraphs`: over a field a point in the graphs of a
  tuple is the point of one of the labels.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat ClassicalLanglands CartesianMonoidalCategory LanglandsStatement

noncomputable section

namespace LanglandsTheory.FieldValues

variable {k : Type u} [Field k]

/-- The reduced ring of components of a vertex. -/
abbrev reducedRing (B : (animatedAlgebras k) _⦋0⦌) : CommAlgCat.{u} k :=
  nerveEquiv ((animatedAlgebras.reducedPiZero k).app _ B)

/-- The map of reduced rings of an edge. -/
abbrev reducedMap {B B' : (animatedAlgebras k) _⦋0⦌} (e : SSet.Edge B B') :
    reducedRing B ⟶ reducedRing B' :=
  nerve.homEquiv (e.map (animatedAlgebras.reducedPiZero k))

/-- A nonzero element of the reduced ring of components survives in some field. -/
theorem exists_edge_ne_zero (B : (animatedAlgebras k) _⦋0⦌) {r : reducedRing B} (hr : r ≠ 0) :
    ∃ (t : (animatedAlgebras k) _⦋0⦌) (e : SSet.Edge B t),
      IsField (reducedRing t) ∧ (reducedMap e).hom r ≠ 0 := by
  let R := pointRing (animatedAlgebras.piZero k) (𝟙 (animatedAlgebras k)) B
  obtain ⟨r₀, rfl⟩ : ∃ r₀ : R, (CommAlgCat.toReduction k).app R r₀ = r :=
    Ideal.Quotient.mk_surjective r
  have hr₀ : r₀ ∉ nilradical R := fun h => hr (Ideal.Quotient.eq_zero_iff_mem.2 h)
  rw [nilradical_eq_sInf, Submodule.mem_sInf] at hr₀
  push Not at hr₀
  obtain ⟨q, hq, hrq⟩ := hr₀
  obtain ⟨t, e, ht, hs⟩ := exists_edge_field B ⟨q, hq⟩
  let S := pointRing (animatedAlgebras.piZero k) (𝟙 (animatedAlgebras k)) t
  let φ : R ⟶ S := nerve.homEquiv (e.map (animatedAlgebras.piZero k))
  have hφ : φ.hom r₀ ≠ 0 := fun h => by
    have := ht.isDomain
    have hb : (PrimeSpectrum.comap φ.hom.toRingHom) ⟨⊥, Ideal.isPrime_bot⟩ ∈
        ({⟨q, hq⟩} : Set (PrimeSpectrum R)) := hs ⟨_, rfl⟩
    exact hrq ((SetLike.ext_iff.1
      (congrArg PrimeSpectrum.asIdeal (Set.mem_singleton_iff.1 hb)) r₀).1 h)
  have hn : nilradical S = ⊥ := by
    have := ht.isDomain
    exact nilradical_eq_zero S
  have hred : reducedMap e = (CommAlgCat.nilradicalReduction k).map φ :=
    homEquiv_map_nerveMap (CommAlgCat.nilradicalReduction k) (e.map (animatedAlgebras.piZero k))
  refine ⟨t, e, ?_, fun h => ?_⟩
  · let f : S →+* reducedRing t := Ideal.Quotient.mk (nilradical S)
    have hf : Function.Bijective f := ⟨(RingHom.injective_iff_ker_eq_bot f).2
      (Ideal.mk_ker.trans hn), Ideal.Quotient.mk_surjective⟩
    exact (RingEquiv.ofBijective f hf).symm.toMulEquiv.isField ht
  · rw [hred] at h
    have h' : Ideal.Quotient.mk (nilradical S) (φ.hom r₀) = 0 := h
    rw [Ideal.Quotient.eq_zero_iff_mem, hn, Ideal.mem_bot] at h'
    exact hφ h'

section Points

variable {Y : Over (Spec (CommRingCat.of k))}

/-- Simplices of the de Rham prestack with the same algebras and the same first vertex are
equal. -/
theorem deRham_ext {n : SimplexCategory} {p p' : (schemeDeRham Y).points.obj (op n)}
    (h : (schemeDeRham Y).proj.app _ p = (schemeDeRham Y).proj.app _ p')
    (h₀ : vertexOf p 0 = vertexOf p' 0) : p = p' := by
  refine Subtype.ext (Prod.ext ?_ h)
  refine IncidenceEdges.elementsChain_ext
    (p.2.trans ((congrArg _ h).trans p'.2.symm)) ?_
  exact congrArg (fun z : (schemeDeRham Y).points _⦋0⦌ =>
    (z.1.1 : ComposableArrows ((Scheme.schemePoints (CommRingCat.of k)).obj Y).Elements 0).obj 0) h₀

/-- The point of `Y_dR` over `B` with a given value at the reduced ring of components. -/
def deRhamVertex (B : (animatedAlgebras k) _⦋0⦌) (y : testScheme (reducedRing B) ⟶ Y) :
    (schemeDeRham Y).points _⦋0⦌ :=
  ⟨(ComposableArrows.mk₀ (⟨reducedRing B, y⟩ :
    ((Scheme.schemePoints (CommRingCat.of k)).obj Y).Elements), B), ComposableArrows.ext₀ rfl⟩

/-- Every point over `B` is one of these. -/
theorem exists_deRhamVertex_eq (p : (schemeDeRham Y).points _⦋0⦌) {B : (animatedAlgebras k) _⦋0⦌}
    (h : (schemeDeRham Y).proj.app _ p = B) : ∃ y, p = deRhamVertex B y := by
  subst h
  obtain ⟨y, hy⟩ := exists_eq_mk (show ((p.1.1 : ComposableArrows
    ((Scheme.schemePoints (CommRingCat.of k)).obj Y).Elements 0).obj 0).1 = reducedRing p.1.2 from
      congrArg (fun c : ComposableArrows (CommAlgCat.{u} k) 0 => c.obj 0) p.2)
  exact ⟨y, Subtype.ext (Prod.ext (ComposableArrows.ext₀ hy) rfl)⟩
where
  /-- An element over an object equal to a given one is an element over the given one. -/
  exists_eq_mk {x : ((Scheme.schemePoints (CommRingCat.of k)).obj Y).Elements}
      {R : CommAlgCat.{u} k} (h : x.1 = R) : ∃ a, x = ⟨R, a⟩ := by
    subst h
    exact ⟨x.2, rfl⟩

/-- Points with the same value are equal, and conversely. -/
theorem deRhamVertex_injective (B : (animatedAlgebras k) _⦋0⦌) :
    Function.Injective (deRhamVertex (Y := Y) B) := fun _ _ h =>
  eq_of_heq (Sigma.mk.inj (congrArg (fun z : (schemeDeRham Y).points _⦋0⦌ =>
    (z.1.1 : ComposableArrows ((Scheme.schemePoints (CommRingCat.of k)).obj Y).Elements 0).obj 0)
      h)).2

/-- Along an edge of algebras the value of a point moves by the map of reduced rings. -/
theorem δ_zero_eq {B B' : (animatedAlgebras k) _⦋0⦌} (e : SSet.Edge B B')
    (p : (schemeDeRham Y).points _⦋1⦌) (hp : (schemeDeRham Y).proj.app _ p = e.edge)
    (y : testScheme (reducedRing B) ⟶ Y)
    (hy : (schemeDeRham Y).points.δ 1 p = deRhamVertex B y) :
    (schemeDeRham Y).points.δ 0 p =
      deRhamVertex B' ((algSpec (CommRingCat.of k)).map (reducedMap e).op ≫ y) := by
  let c : ComposableArrows ((Scheme.schemePoints (CommRingCat.of k)).obj Y).Elements 1 :=
    ComposableArrows.mk₁ (CategoryOfElements.homMk ⟨reducedRing B, y⟩
      ⟨reducedRing B', (algSpec (CommRingCat.of k)).map (reducedMap e).op ≫ y⟩ (reducedMap e) rfl)
  have hc : c ⋙ CategoryOfElements.π _ = (animatedAlgebras.reducedPiZero k).app _ e.edge := by
    refine Eq.trans ?_ (congrArg SSet.Edge.edge
      (nerve.homEquiv.symm_apply_apply (e.map (animatedAlgebras.reducedPiZero k))))
    exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
  obtain rfl : p = ⟨(c, e.edge), hc⟩ := deRham_ext hp (by
    erw [vertexOf_zero_one, vertexOf_zero_one]
    refine hy.trans ?_
    exact Subtype.ext (Prod.ext (ComposableArrows.ext₀ rfl) e.src_eq.symm))
  exact Subtype.ext (Prod.ext (ComposableArrows.ext₀ rfl) e.tgt_eq)

end Points

/-- Two different points of an affine scheme with values in an algebra differ by a nonzero
element, which the maps under which they agree kill. -/
theorem exists_element_separating (A R : CommAlgCat.{u} k)
    {y y' : testScheme R ⟶ (algSpec (CommRingCat.of k)).obj (op A)} (hne : y ≠ y') :
    ∃ r : R, r ≠ 0 ∧ ∀ (R' : CommAlgCat.{u} k) (χ : R ⟶ R'),
      (algSpec (CommRingCat.of k)).map χ.op ≫ y = (algSpec (CommRingCat.of k)).map χ.op ≫ y' →
        χ.hom r = 0 := by
  have hFF := algSpec.fullyFaithful (R := CommRingCat.of k)
  have := hFF.full
  have := hFF.faithful
  obtain ⟨φ, rfl⟩ := (algSpec (CommRingCat.of k)).map_surjective y
  obtain ⟨ψ, rfl⟩ := (algSpec (CommRingCat.of k)).map_surjective y'
  obtain ⟨a, ha⟩ : ∃ a, φ.unop.hom a - ψ.unop.hom a ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hne (congrArg ((algSpec (CommRingCat.of k)).map)
      (Quiver.Hom.unop_inj (CommAlgCat.hom_ext (AlgHom.ext fun a => sub_eq_zero.1 (hc a)))))
  refine ⟨_, ha, fun R' χ h => ?_⟩
  erw [← Functor.map_comp, ← Functor.map_comp] at h
  have h₃ := congrArg (fun f => (f.unop).hom a) ((algSpec (CommRingCat.of k)).map_injective h)
  rw [map_sub, sub_eq_zero]
  exact h₃

/-- **Different points of an affine `Y_dR` over an algebra differ at a field**: some edge to an
algebra with a field as reduced ring of components has no two lifts with these starts and the
same end. -/
theorem exists_edge_separating (A : CommAlgCat.{u} k) (B : (animatedAlgebras k) _⦋0⦌)
    {p p' : (schemeDeRham ((algSpec (CommRingCat.of k)).obj (op A))).points _⦋0⦌}
    (hp : (schemeDeRham ((algSpec (CommRingCat.of k)).obj (op A))).proj.app _ p = B)
    (hp' : (schemeDeRham ((algSpec (CommRingCat.of k)).obj (op A))).proj.app _ p' = B)
    (hne : p ≠ p') :
    ∃ (t : (animatedAlgebras k) _⦋0⦌) (e : SSet.Edge B t), IsField (reducedRing t) ∧
      ∀ P P' : (schemeDeRham ((algSpec (CommRingCat.of k)).obj (op A))).points _⦋1⦌,
        (schemeDeRham ((algSpec (CommRingCat.of k)).obj (op A))).proj.app _ P = e.edge →
        (schemeDeRham ((algSpec (CommRingCat.of k)).obj (op A))).proj.app _ P' = e.edge →
        (schemeDeRham ((algSpec (CommRingCat.of k)).obj (op A))).points.δ 1 P = p →
        (schemeDeRham ((algSpec (CommRingCat.of k)).obj (op A))).points.δ 1 P' = p' →
        (schemeDeRham ((algSpec (CommRingCat.of k)).obj (op A))).points.δ 0 P ≠
          (schemeDeRham ((algSpec (CommRingCat.of k)).obj (op A))).points.δ 0 P' := by
  obtain ⟨y, rfl⟩ := exists_deRhamVertex_eq p hp
  obtain ⟨y', rfl⟩ := exists_deRhamVertex_eq p' hp'
  obtain ⟨r, hr₀, hr⟩ := exists_element_separating A (reducedRing B) (y := y) (y' := y')
    fun h => hne (congrArg _ h)
  obtain ⟨t, e, ht, hne'⟩ := exists_edge_ne_zero B hr₀
  refine ⟨t, e, ht, fun P P' h h' h₁ h₁' heq => hne' (hr _ (reducedMap e) ?_)⟩
  exact deRhamVertex_injective t ((δ_zero_eq e P h _ h₁).symm.trans
    (heq.trans (δ_zero_eq e P' h' _ h₁')))

/-- Over a field a point in the graphs of a tuple is the point of one of the labels. -/
theorem exists_eq_of_liesInGraphs {X : Over (Spec (CommRingCat.of k))} {R : CommAlgCat.{u} k}
    (hR : IsField R) {ι : Type*} (x : ι → (testScheme R ⟶ X)) (y : testScheme R ⟶ X)
    (h : LiesInGraphs (fun i => (x i).left) (𝟙 _) y.left) : ∃ i, y = x i := by
  have := hR.isDomain
  have : Subsingleton (PrimeSpectrum R) := by
    let := hR.toField
    infer_instance
  have : Nonempty (PrimeSpectrum R) := inferInstance
  let t : Spec (CommRingCat.of R) := this.some
  obtain ⟨i, hi⟩ := h t
  have hs : Subsingleton (Spec (CommRingCat.of R)) :=
    inferInstanceAs (Subsingleton (PrimeSpectrum R))
  have : IsIso ((Spec (CommRingCat.of R)).fromSpecResidueField t) := by
    have : IsClosedImmersion ((Spec (CommRingCat.of R)).fromSpecResidueField t) :=
      .of_isPreimmersion _ (isClosed_discrete _)
    have : Surjective ((Spec (CommRingCat.of R)).fromSpecResidueField t) :=
      ⟨fun x ↦ ⟨IsLocalRing.closedPoint _, Subsingleton.elim _ _⟩⟩
    exact isIso_of_isClosedImmersion_of_surjective _
  have : IsIso ((testScheme R).left.fromSpecResidueField t) := this
  refine ⟨i, Over.OverMorphism.ext ?_⟩
  simpa [cancel_epi] using hi

end LanglandsTheory.FieldValues

end
