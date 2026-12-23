/-
The complex of a pair of handlebodies is the sum of the complexes of a diagram for all structures.
-/
import Canon.Lemmas.FloerAnalysis.SpinClass.Proofs.GeneratorClasses
import Canon.Lemmas.FurtherProofs.FloerNaturality.Pairs.Proofs.ModelReading
import Canon.Lemmas.FurtherProofs.FloerNaturality.Sides.Proofs.ReadComplexes
import Canon.Lemmas.FurtherProofs.FloerNaturality.Surgeries.HomotopySums

/-!
# The summands of the complex of a pair

All generators of a diagram in a based manifold, whatever their `Spin^c` structures, are tuples of
the vertices of the transitive system of its pair of handlebodies. So the complex of the pair is the
direct sum of the complexes of the diagram for all structures.

## Main results

* `FurtherProofs.FloerNaturality.exists_forall_isReadVertex`: one vertex of the system reads the
  diagram for all structures.
* `FurtherProofs.FloerNaturality.exists_summands`: the complexes for all structures are summands,
  on every surface on which the diagram is read.
-/

open CategoryTheory Set Function Canon HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
open FloerAnalysis.Isotopy (IsDiagramFamily withCircles isDiagramFamily_lower isDiagramFamily_upper)
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

open BasedSurface

universe u v

section Parts

variable {ι : Type*} {R : Type*} [CommRing R] {L : Set ℤ} {G : Type*} {K : ι → Type*}
  {ν : ∀ s, K s → G} (hν : ∀ s, Injective (ν s)) (hne : ∀ s t, s ≠ t → ∀ x y, ν s x ≠ ν t y)
  (hsurj : ∀ y, ∃ s x, ν s x = y)

include hsurj in
/-- Linear maps agree when they do so on the chains on all parts. -/
theorem linearMap_ext_chainsOn {M : Type*} [AddCommGroup M] [Module R M]
    {f g : (G × L →₀ R) →ₗ[R] M}
    (h : ∀ s, f ∘ₗ chainsOn R L (ν s) = g ∘ₗ chainsOn R L (ν s)) : f = g := by
  refine Finsupp.lhom_ext fun ⟨z, i⟩ r => ?_
  obtain ⟨s, x, rfl⟩ := hsurj z
  simpa using LinearMap.congr_fun (h s) (Finsupp.single (x, i) r)

include hne hsurj in
/-- A chain is the sum of its parts. -/
theorem sum_chainsOn_comp_partOn [Fintype ι] :
    ∑ s, chainsOn R L (ν s) ∘ₗ partOn R L (hν s) = LinearMap.id := by
  classical
  refine linearMap_ext_chainsOn hsurj fun t => LinearMap.ext fun v => ?_
  rw [LinearMap.comp_apply, LinearMap.sum_apply, Finset.sum_eq_single t]
  · exact congrArg (chainsOn R L (ν t)) (LinearMap.congr_fun (partOn_comp_chainsOn (hν t)) v)
  · exact fun s _ hst => (congrArg (chainsOn R L (ν s)) (LinearMap.congr_fun
      (partOn_comp_chainsOn_eq_zero (hν s) (hne t s hst.symm)) v)).trans (map_zero _)
  · exact fun h => absurd (Finset.mem_univ t) h

include hne hsurj in
/-- **The projections to the parts** of a complex are chain maps when the inclusions are. -/
theorem isEquivariantChainMap_partOn_of_chainsOn {U δ : Module.End R (G × L →₀ R)}
    {U' δ' : ∀ s, Module.End R (K s × L →₀ R)}
    (h : ∀ s, IsEquivariantChainMap (U' s) (δ' s) U δ (chainsOn R L (ν s))) (s : ι) :
    IsEquivariantChainMap U δ (U' s) (δ' s) (partOn R L (hν s)) := by
  have key : ∀ {A : Module.End R (G × L →₀ R)} {A' : ∀ s, Module.End R (K s × L →₀ R)},
      (∀ s, chainsOn R L (ν s) ∘ₗ A' s = A ∘ₗ chainsOn R L (ν s)) →
        partOn R L (hν s) ∘ₗ A = A' s ∘ₗ partOn R L (hν s) := fun {A A'} h => by
    refine linearMap_ext_chainsOn hsurj fun t => ?_
    rw [LinearMap.comp_assoc, ← h t, LinearMap.comp_assoc, ← LinearMap.comp_assoc (A' t)]
    by_cases hst : t = s
    · subst hst
      rw [partOn_comp_chainsOn, LinearMap.id_comp, LinearMap.comp_id]
    · rw [partOn_comp_chainsOn_eq_zero _ (hne t s hst), LinearMap.zero_comp, LinearMap.comp_zero]
  exact ⟨key fun s => (h s).1, key fun s => (h s).2⟩

end Parts

/-- The morphism of a sum of chain maps. -/
theorem exists_sum_homMk {R : Type u} [CommRing R] {C C' : VariableComplex.{u, v} R} {ι : Type*}
    (A : Finset ι) {φ : ι → C.carrier →ₗ[R] C'.carrier}
    (h : ∀ i, IsEquivariantChainMap C.variableMap C.differential C'.variableMap C'.differential
      (φ i)) :
    ∃ h₀, ∑ i ∈ A, VariableComplex.homMk (φ i) (h i) = VariableComplex.homMk (∑ i ∈ A, φ i) h₀ := by
  classical
  induction A using Finset.induction_on with
  | empty => exact ⟨.zero, rfl⟩
  | insert i A hi ih =>
    obtain ⟨h₀, e⟩ := ih
    rw [Finset.sum_insert hi, Finset.sum_insert hi, e]
    exact ⟨(h i).add h₀, rfl⟩

variable {X : BasedThreeManifold} {f : Flavour} {D : AnalyticDiagram X.orientation}
  {J : D.StructurePath}

/-- The vertices of one diagram with one path, for all structures. -/
abbrev vertexOf (hb : D.inclusion D.basepoint = X.basepoint)
    (ha : ∀ s : X.SpinClass, D.IsAdmissibleFor f s) (hJ : J ∈ GenericPaths D) (s : X.SpinClass) :
    FloerVertex X f s :=
  ⟨D, J, hb, ha s, hJ⟩

variable {hb : D.inclusion D.basepoint = X.basepoint}
  {ha : ∀ s : X.SpinClass, D.IsAdmissibleFor f s} {hJ : J ∈ GenericPaths D}
  {F : BasedSurface} {E : PointedDiagram} {e : E.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F} {m : Fin E.k}
  {d : D.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F} {P : BodyPair F} [Fact (1 ≤ (3 : ℝ≥0∞))]

/-- **One reading for all structures.** -/
theorem exists_forall_isReadVertex (hk : E.k = 1) (he : F.IsReadOn (E.w m) e)
    (hD : Nonempty D.Generator) (h : ∀ s : X.SpinClass, IsDiagramPair s D d P) :
    ∃ w : PairVertex e m f P, ∀ s, IsReadVertex (vertexOf hb ha hJ s) (e.trans d.symm) w := by
  obtain ⟨x₀⟩ := hD
  obtain ⟨t, ht, -⟩ := SpinClass.existsUnique_mem_spinGenerators D x₀
  obtain ⟨w, hw⟩ :=
    IsDiagramPair.exists_isReadVertex (n := vertexOf hb ha hJ t) hk he (h t) ⟨x₀, ht⟩
  refine ⟨w, fun s => ⟨hw.marking, fun x y hy => ?_, hw.path⟩⟩
  have hg := genus_pos_of_diffeomorph (n := vertexOf hb ha hJ s) (e := e) hk d
  obtain ⟨χ, hχ⟩ := exists_isChernFunction_inclusion D s
  have C := (h s).isCarriedSystem (hg := hg) ⟨x.1, x.2⟩ hχ hk he
  let B := AnalyticBridge.pointed D hg
  exact C.mem (isDiagramFamily_lower B) (isDiagramFamily_upper B) B.crosses .refl .refl
    w.isLower w.isUpper (range_range_symm_comp (e.trans d.symm).toEquiv hw.marking.lower)
    (range_range_symm_comp (e.trans d.symm).toEquiv hw.marking.upper) x.1.2 x.2
    (Carries.symm (h := (e.trans d.symm).toHomeomorph) hy)

/-- **The summands of a complex**: the complexes at the vertices of one diagram with one path, for
all structures, make up the complex in which they are read. -/
theorem exists_summands_of_isReadVertex {S : TupleSystem E}
    {Q : ∀ {N : ℕ}, Flavour → (Fin N → CircleFamily E) → Set (Fin N) → Set (Fin N) → Prop}
    {a₀ b₀ : CircleFamily E} {w : CircleVertex m f S Q a₀ b₀}
    {ψ : E.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D.Surface}
    (hw : ∀ s, IsReadVertex (vertexOf hb ha hJ s) ψ w) (hk : E.k = 1) (hD : Nonempty D.Generator) :
    ∃ π : ∀ s, w.complex ⟶ vertexComplex (vertexOf hb ha hJ s),
      (∀ s, (hw s).hom hk ≫ π s = 𝟙 _) ∧ (∀ s t, s ≠ t → (hw s).hom hk ≫ π t = 0) ∧
        ∀ [Fintype X.SpinClass], ∑ s, π s ≫ (hw s).hom hk = 𝟙 _ := by
  have hc : ∀ s x, Carries ψ ((hw s).member x).1.1 x.1.1 := fun s x => (hw s).carries_iff.2 rfl
  have hν : ∀ s, Injective (hw s).member := fun s x y h =>
    Subtype.ext (Subtype.ext ((hc s x).unique (h ▸ hc s y)))
  have hne : ∀ s t, s ≠ t → ∀ x y, (hw s).member x ≠ (hw t).member y := fun s t hst x y h => by
    have e : x.1 = y.1 := Subtype.ext ((hc s x).unique (h ▸ hc t y))
    exact hst ((SpinClass.existsUnique_mem_spinGenerators D x.1).unique x.2 (e ▸ y.2))
  have hsurj : ∀ y, ∃ s x, (hw s).member x = y := fun y => by
    obtain ⟨t, -, -⟩ := SpinClass.existsUnique_mem_spinGenerators D hD.some
    obtain ⟨e, he⟩ := (hw t).marking.exists_generatorEquiv
    obtain ⟨s, hs, -⟩ := SpinClass.existsUnique_mem_spinGenerators D (e.symm y.1)
    exact ⟨s, ⟨_, hs⟩, ((hw s).carries_iff.1 ((he _ _).2 (e.apply_symm_apply y.1).symm)).symm⟩
  have hπ := isEquivariantChainMap_partOn_of_chainsOn (L := f.levels) hν hne hsurj fun s =>
    (hw s).isEquivariantChainMap hk
  have key : ∀ {C C' : VariableComplex.{0, 0} (ZMod 2)} {φ φ' : C.carrier →ₗ[ZMod 2] C'.carrier}
      (e : φ = φ') (h₀ h₀'), VariableComplex.homMk φ h₀ = VariableComplex.homMk φ' h₀' := by
    rintro _ _ _ _ rfl _ _
    rfl
  refine ⟨fun s => VariableComplex.homMk (C := w.complex)
    (C' := vertexComplex (vertexOf hb ha hJ s)) _ (hπ s), fun s => ?_, fun s t hst => ?_, ?_⟩
  · exact (VariableComplex.homMk_comp (C := vertexComplex (vertexOf hb ha hJ s)) (C' := w.complex)
      (C'' := vertexComplex (vertexOf hb ha hJ s)) _ _).trans
        (key (C := vertexComplex (vertexOf hb ha hJ s)) (C' := vertexComplex (vertexOf hb ha hJ s))
          (partOn_comp_chainsOn (hν s)) _ ⟨rfl, rfl⟩)
  · exact (VariableComplex.homMk_comp (C := vertexComplex (vertexOf hb ha hJ s)) (C' := w.complex)
      (C'' := vertexComplex (vertexOf hb ha hJ t)) _ _).trans
        (key (C := vertexComplex (vertexOf hb ha hJ s)) (C' := vertexComplex (vertexOf hb ha hJ t))
          (partOn_comp_chainsOn_eq_zero (hν t) (hne s t hst)) _ .zero)
  · intro _
    have h₁ : ∀ s, IsEquivariantChainMap w.complex.variableMap w.complex.differential
        w.complex.variableMap w.complex.differential
          (chainsOn (ZMod 2) f.levels (hw s).member ∘ₗ partOn (ZMod 2) f.levels (hν s)) := fun s =>
      ((hw s).isEquivariantChainMap hk).comp (hπ s)
    obtain ⟨h₀, e⟩ := exists_sum_homMk (C := w.complex) (C' := w.complex) Finset.univ h₁
    refine Eq.trans ?_ (e.trans (key (C := w.complex) (C' := w.complex)
      (sum_chainsOn_comp_partOn hν hne hsurj) _ ⟨rfl, rfl⟩))
    exact Finset.sum_congr rfl fun s _ => VariableComplex.homMk_comp (C := w.complex)
      (C' := vertexComplex (vertexOf hb ha hJ s)) (C'' := w.complex) _ _

/-- The summands over the surface of another diagram. -/
theorem exists_summands_hom (hk : E.k = 1) (he : F.IsReadOn (E.w m) e) (hD : Nonempty D.Generator)
    (h : ∀ s : X.SpinClass, IsDiagramPair s D d P) (v : PairVertex e m f P) :
    ∃ π : ∀ s, v.complex ⟶ vertexComplex (vertexOf hb ha hJ s),
      (∀ s, IsDiagramPair.hom (n := vertexOf hb ha hJ s) hk he (h s) v ≫ π s = 𝟙 _) ∧
        (∀ s t, s ≠ t → IsDiagramPair.hom (n := vertexOf hb ha hJ s) hk he (h s) v ≫ π t = 0) ∧
          ∀ [Fintype X.SpinClass],
            ∑ s, π s ≫ IsDiagramPair.hom (n := vertexOf hb ha hJ s) hk he (h s) v = 𝟙 _ := by
  obtain ⟨w, hw⟩ := exists_forall_isReadVertex (hb := hb) (ha := ha) (hJ := hJ) hk he hD h
  obtain ⟨π, h₁, h₂, h₃⟩ := exists_summands_of_isReadVertex (w := w) (ψ := e.trans d.symm) hw hk hD
  let i := vertexIso (isSidedClass_isPairSetting hk he) (hasReferences_isPairSetting hk he) w v
  have e₀ : ∀ s, (hw s).hom hk ≫ i.hom =
      IsDiagramPair.hom (n := vertexOf hb ha hJ s) hk he (h s) v := fun s =>
    IsDiagramPair.hom_eq hk he (h s) (hw s) v
  refine ⟨fun s => i.inv ≫ π s, fun s => ?_, fun s t hst => ?_, ?_⟩
  · rw [← e₀, Category.assoc, i.hom_inv_id_assoc, h₁]
  · rw [← e₀, Category.assoc, i.hom_inv_id_assoc, h₂ s t hst]
  · intro _
    have e₁ : ∀ s, (i.inv ≫ π s) ≫ IsDiagramPair.hom (n := vertexOf hb ha hJ s) hk he (h s) v =
        i.inv ≫ (π s ≫ (hw s).hom hk) ≫ i.hom := fun s => by
      rw [← e₀, Category.assoc, Category.assoc]
    rw [Finset.sum_congr rfl fun s _ => e₁ s, ← Preadditive.comp_sum, ← Preadditive.sum_comp, h₃,
      Category.id_comp, i.inv_hom_id]

omit [Fact (1 ≤ (3 : ℝ≥0∞))]

private local instance : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩

/-- The summands over the models. -/
private theorem exists_summands_model {g : ℕ} (hD : Nonempty D.Generator)
    {d : D.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ modelSurface g} {P : BodyPair (modelSurface g)}
    (h : ∀ s : X.SpinClass, IsDiagramPair s D d P) :
    ∃ π : ∀ s, (pairModel f).obj P ⟶ vertexComplex (vertexOf hb ha hJ s),
      (∀ s, (pairReading f s).hom (n := vertexOf hb ha hJ s) (h s) ≫ π s = 𝟙 _) ∧
        (∀ s t, s ≠ t → (pairReading f s).hom (n := vertexOf hb ha hJ s) (h s) ≫ π t = 0) ∧
          ∀ [Fintype X.SpinClass],
            ∑ s, π s ≫ (pairReading f s).hom (n := vertexOf hb ha hJ s) (h s) = 𝟙 _ :=
  match g with
  | 0 => (isEmpty_bodyPair.false P).elim
  | g + 1 => exists_summands_hom (modelStage g).k_eq_one (modelStage g).isReadOn_chart hD h
      ((modelStage g).vertex f P)

/-- **The complex of a pair of handlebodies** is the sum of the complexes at the vertices of a
diagram that is read there, for all structures. -/
theorem exists_summands {F : BasedSurface} (hD : Nonempty D.Generator)
    {d : D.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F} {P : BodyPair F}
    (h : ∀ s : X.SpinClass, IsDiagramPair s D d P) :
    ∃ π : ∀ s, (pairModel f).objAll P ⟶ vertexComplex (vertexOf hb ha hJ s),
      (∀ s, (pairReading f s).homAll (n := vertexOf hb ha hJ s) (h s) ≫ π s = 𝟙 _) ∧
        (∀ s t, s ≠ t → (pairReading f s).homAll (n := vertexOf hb ha hJ s) (h s) ≫ π t = 0) ∧
          ∀ [Fintype X.SpinClass],
            ∑ s, π s ≫ (pairReading f s).homAll (n := vertexOf hb ha hJ s) (h s) = 𝟙 _ :=
  exists_summands_model hD fun s => (h s).map ((pairModel f).chart F)

end FurtherProofs.FloerNaturality
