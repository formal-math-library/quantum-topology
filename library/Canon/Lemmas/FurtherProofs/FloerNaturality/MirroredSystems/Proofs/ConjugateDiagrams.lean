/-
Pointed diagrams and multi-diagrams on the conjugate surface.
-/
import Canon.FloerAnalysis.MultiDiagram
import Canon.Lemmas.HeegaardFloer.Conjugation.Diagram

/-!
# Conjugate diagrams

The same circles on the conjugate surface, with the two families exchanged, make a pointed diagram
again.  Its generators, its analytic data and its paths of almost complex structures are the
conjugates of those of the diagram.  So are the data of a multi-diagram on the conjugate surface,
where a pair of families becomes the pair in the other order.

## Main definitions

* `FurtherProofs.FloerNaturality.conjDiagram`, `conjMulti`: the diagrams.
* `FurtherProofs.FloerNaturality.conjPoint`: their generators.
* `FurtherProofs.FloerNaturality.conjData`, `conjMultiData`: their data.
* `FurtherProofs.FloerNaturality.conjStructures`: their paths of almost complex structures.

## Main results

* `FurtherProofs.FloerNaturality.isConjugateTriple_conjData`: the data are conjugate.
* `FurtherProofs.FloerNaturality.isPath_conjStructures_iff`: the paths of the conjugate data.
-/

open Set Function HeegaardFloer HeegaardFloer.Conjugation FloerAnalysis
open scoped Manifold ContDiff ComplexConjugate

noncomputable section

namespace FurtherProofs.FloerNaturality

section Surface

variable (S : Type) [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]

/-- The identity, as a diffeomorphism from a surface to its conjugate. -/
abbrev conjDiffeo : S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ConjSurface S :=
  surfaceDiffeomorph isAntiBiholomorphic_toConj

variable {S} {d : ℕ}

omit [Nonempty S] in
/-- A diffeomorphism of surfaces carries smoothly embedded circles to such circles. -/
private theorem isSmoothEmbedding_comp_surfaceDiffeomorph {S' : Type} [TopologicalSpace S']
    [ChartedSpace ℂ S'] [RiemannSurface S'] (φ : S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S') {c : Circle → S}
    (h : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c) :
    Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (φ ∘ c) := by
  have hgr : ∀ e : OpenPartialHomeomorph ℂ ℂ, ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ e e.source →
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ e.symm e.target → e ∈ contDiffGroupoid ∞ 𝓘(ℝ, ℂ) := by
    intro e h₁ h₂
    rw [contDiffGroupoid, mem_groupoid_of_pregroupoid]
    exact ⟨(contMDiffOn_iff_contDiffOn.1 h₁).mono fun _ hx => hx.1,
      (contMDiffOn_iff_contDiffOn.1 h₂).mono fun _ hx => hx.1⟩
  have hcomp : ∀ a b : OpenPartialHomeomorph S' ℂ,
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ a a.source →
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ a.symm a.target →
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ b b.source →
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ b.symm b.target →
      a.symm.trans b ∈ contDiffGroupoid ∞ 𝓘(ℝ, ℂ) := by
    intro a b ha ha' hb hb'
    refine hgr _ ?_ ?_
    · rw [OpenPartialHomeomorph.trans_source]
      exact hb.comp (ha'.mono fun _ hx => hx.1) fun _ hx => hx.2
    · rw [OpenPartialHomeomorph.trans_target]
      exact ha.comp (hb'.mono fun _ hx => hx.1) fun _ hx => hx.2
  have hmem : ∀ e ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ S,
      φ.symm.toHomeomorph.toOpenPartialHomeomorph.trans e ∈
        IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ S' := by
    intro e he
    have h₁ : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞
        (φ.symm.toHomeomorph.toOpenPartialHomeomorph.trans e)
        (φ.symm.toHomeomorph.toOpenPartialHomeomorph.trans e).source := by
      rw [OpenPartialHomeomorph.trans_source]
      exact (contMDiffOn_of_mem_maximalAtlas he).comp φ.symm.contMDiff.contMDiffOn
        fun _ hx => hx.2
    have h₂ : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞
        (φ.symm.toHomeomorph.toOpenPartialHomeomorph.trans e).symm
        (φ.symm.toHomeomorph.toOpenPartialHomeomorph.trans e).target := by
      rw [OpenPartialHomeomorph.trans_target]
      exact φ.contMDiff.comp_contMDiffOn
        ((contMDiffOn_symm_of_mem_maximalAtlas he).mono fun _ hx => hx.1)
    refine fun e' he' => ?_
    have he' := IsManifold.subset_maximalAtlas (I := 𝓘(ℝ, ℂ)) (n := ∞) he'
    have h₃ := contMDiffOn_of_mem_maximalAtlas he'
    have h₄ := contMDiffOn_symm_of_mem_maximalAtlas he'
    exact ⟨hcomp _ _ h₁ h₂ h₃ h₄, hcomp _ _ h₃ h₄ h₁ h₂⟩
  obtain ⟨F, i₁, i₂, hF⟩ := h.isImmersion
  refine ⟨⟨F, i₁, i₂, fun x => ?_⟩, φ.toHomeomorph.isEmbedding.comp h.isEmbedding⟩
  have hx : Manifold.IsImmersionAtOfComplement F (𝓡 1) 𝓘(ℝ, ℂ) ∞ c x := hF x
  have hs : ∀ y, c y ∈ hx.codChart.source → (φ ∘ c) y ∈
      (φ.symm.toHomeomorph.toOpenPartialHomeomorph.trans hx.codChart).source := by
    intro y hy
    rw [OpenPartialHomeomorph.trans_source]
    refine ⟨mem_univ _, ?_⟩
    show φ.symm (φ (c y)) ∈ hx.codChart.source
    rwa [φ.symm_apply_apply]
  exact Manifold.IsImmersionAtOfComplement.mk_of_charts hx.equiv hx.domChart
    (φ.symm.toHomeomorph.toOpenPartialHomeomorph.trans hx.codChart) hx.mem_domChart_source
    (hs x hx.mem_codChart_source) hx.domChart_mem_maximalAtlas
    (hmem _ hx.codChart_mem_maximalAtlas)
    (fun y hy => hs y (hx.source_subset_preimage_source hy))
    fun z hz => (congrArg (hx.codChart.extend 𝓘(ℝ, ℂ))
      (φ.symm_apply_apply (c ((hx.domChart.extend (𝓡 1)).symm z)))).trans (hx.writtenInCharts hz)

/-- The path of almost complex structures on the symmetric product of the conjugate surface. -/
abbrev conjStructures (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)) :
    EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace (ConjSurface S) d) :=
  conjPath isAntiBiholomorphic_toConj J

/-- The metric `g` on the conjugate surface. -/
def conjMetric (g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
      fun p : S => TangentSpace 𝓘(ℝ, ℂ) p) : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
        fun p : ConjSurface S => TangentSpace 𝓘(ℝ, ℂ) p :=
  (Transport.exists_metric_map (conjDiffeo S) g).choose

omit [Nonempty S] in
/-- Its values. -/
theorem conjMetric_spec (g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
      fun p : S => TangentSpace 𝓘(ℝ, ℂ) p) (x : S) (v w : ℂ) :
    (conjMetric g).inner (toConj S x) (surfaceDeriv (toConj S) x v) (surfaceDeriv (toConj S) x w) =
      g.inner x v w :=
  (Transport.exists_metric_map (conjDiffeo S) g).choose_spec x v w

omit [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] in
/-- The tori of the circles on the conjugate surface. -/
theorem torus_toConj (c : Fin d → Circle → S) :
    torus (range ∘ fun i => toConj S ∘ c i) = symHomeomorph (toConj S) d '' torus (range ∘ c) :=
  (image_torus (toConj S) (σ := Equiv.refl _) fun _ => range_comp _ _).symm

omit [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] in
/-- Each region of the circles on the conjugate surface has one base point, if this holds on the
surface. -/
theorem existsUnique_toConj {ι κ : Type} {c : ι → Circle → S} {w : κ → S}
    (h : ∀ p ∉ ⋃ i, range (c i), ∃! m, w m ∈ connectedComponentIn (⋃ i, range (c i))ᶜ p) :
    ∀ x ∉ ⋃ i, range (toConj S ∘ c i),
      ∃! m, (toConj S ∘ w) m ∈ connectedComponentIn (⋃ i, range (toConj S ∘ c i))ᶜ x := by
  intro x hx
  obtain ⟨p, rfl⟩ := (toConj S).surjective x
  have hU : (⋃ i, range (toConj S ∘ c i)) = toConj S '' ⋃ i, range (c i) := by
    simp only [range_comp, image_iUnion]
  rw [hU] at hx ⊢
  have hp : p ∉ ⋃ i, range (c i) := fun h => hx ⟨p, h, rfl⟩
  refine (existsUnique_congr fun m => ?_).2 (h p hp)
  rw [← Set.image_compl_eq (toConj S).bijective, ← (toConj S).image_connectedComponentIn hp]
  exact (toConj S).injective.mem_set_image

/-- The common points of two tori, on the conjugate surface in the other order. -/
def conjPoint (a b : Fin d → Circle → S) : ↥(torus (range ∘ a) ∩ torus (range ∘ b)) ≃
    ↥(torus (range ∘ fun i => toConj S ∘ b i) ∩ torus (range ∘ fun i => toConj S ∘ a i)) :=
  (symHomeomorph (toConj S) d).toEquiv.subtypeEquiv fun x => by
    have h : ∀ c : Fin d → Circle → S, x ∈ torus (range ∘ c) ↔
        symHomeomorph (toConj S) d x ∈ torus (range ∘ fun i => toConj S ∘ c i) := fun c => by
      rw [torus_toConj, (symHomeomorph (toConj S) d).injective.mem_set_image]
    exact (and_congr (h a) (h b)).trans and_comm

omit [Nonempty S] in
/-- The data of two families on the conjugate surface, with the families exchanged. -/
theorem isConjugateTriple_conj (a b : Fin d → Circle → S) (B : Set S)
    (V : Set (SymmetricProductSpace S d)) (g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
      fun p : S => TangentSpace 𝓘(ℝ, ℂ) p) :
    IsConjugateTriple (toConj S) (range ∘ a) (range ∘ b) B V g
      (range ∘ fun i => toConj S ∘ b i) (range ∘ fun i => toConj S ∘ a i) (toConj S '' B)
      (symHomeomorph (toConj S) d '' V) (conjMetric g) where
  anti := isAntiBiholomorphic_toConj
  union_eq := by
    simp only [comp_apply, range_comp, ← image_union, ← image_iUnion]
    exact congrArg _ (iUnion_congr fun _ => union_comm _ _)
  torus_eq := by rw [torus_toConj, torus_toConj, ← image_union, union_comm]
  marked_eq := rfl
  nearDiagonal_eq := rfl
  metric_eq := conjMetric_spec g

end Surface

section Diagram

variable (D : PointedDiagram)

/-- The diagram `D` on the conjugate surface, with the two families exchanged. -/
abbrev conjDiagram : PointedDiagram where
  genus := D.genus
  k := D.k
  d := D.d
  d_add_one := D.d_add_one
  d_pos := D.d_pos
  Surface := ConjSurface D.Surface
  isOfType := by
    obtain ⟨E, P, h₁, h₂, h₃, h₄, ⟨e⟩⟩ := D.isOfType
    exact ⟨E, P, h₁, h₂, h₃, h₄, ⟨(toConj D.Surface).symm.trans e⟩⟩
  lower i := toConj D.Surface ∘ D.upper i
  upper i := toConj D.Surface ∘ D.lower i
  w := toConj D.Surface ∘ D.w
  lower_isSmoothEmbedding i :=
    isSmoothEmbedding_comp_surfaceDiffeomorph (conjDiffeo D.Surface) (D.upper_isSmoothEmbedding i)
  upper_isSmoothEmbedding i :=
    isSmoothEmbedding_comp_surfaceDiffeomorph (conjDiffeo D.Surface) (D.lower_isSmoothEmbedding i)
  lower_disjoint i j hij := by
    simpa only [range_comp] using
      (disjoint_image_iff (toConj D.Surface).injective).2 (D.upper_disjoint hij)
  upper_disjoint i j hij := by
    simpa only [range_comp] using
      (disjoint_image_iff (toConj D.Surface).injective).2 (D.lower_disjoint hij)
  transverse i j s t h := by
    have h := D.transverse j i t s ((toConj D.Surface).injective h).symm
    refine ne_of_eq_of_ne (congrArg Complex.im ?_) h
    exact (congrArg₂ (fun u v : ℂ => conj u * v) (velocity_toConj _ _)
      (velocity_toConj _ _)).trans ((congrArg (· * _) (Complex.conj_conj _)).trans (mul_comm _ _))
  w_injective := (toConj D.Surface).injective.comp D.w_injective
  w_notMem m h := D.w_notMem m (by
    simpa only [range_comp, ← image_iUnion, ← image_union, union_comm,
      comp_apply, (toConj D.Surface).injective.mem_set_image] using h)
  lower_component := existsUnique_toConj D.upper_component
  upper_component := existsUnique_toConj D.lower_component

variable {D} (A : AnalyticData D)

/-- The data `A` on the conjugate surface. -/
def conjData : AnalyticData (conjDiagram D) where
  marked := toConj D.Surface '' A.marked
  nearDiagonal := symHomeomorph (toConj D.Surface) D.d '' A.nearDiagonal
  metric := (conjMetric A.metric :)
  isData := by
    obtain ⟨J, hJ⟩ := A.exists_isNearlySymmetric
    exact ((isConjugateTriple_conj D.lower D.upper A.marked A.nearDiagonal
      A.metric).isNearlySymmetric_conjField hJ).1
  meetsEveryRegion x hx := by
    have hU := (isConjugateTriple_conj D.lower D.upper A.marked A.nearDiagonal A.metric).union_eq
    obtain ⟨p, rfl⟩ := (toConj D.Surface).surjective x
    rw [hU] at hx ⊢
    have hp : p ∉ ⋃ k, (range ∘ D.lower) k ∪ (range ∘ D.upper) k := fun h => hx ⟨p, h, rfl⟩
    obtain ⟨z, hz, hzc⟩ := A.meetsEveryRegion p hp
    refine ⟨toConj D.Surface z, mem_image_of_mem _ hz, ?_⟩
    rw [← Set.image_compl_eq (toConj D.Surface).bijective,
      ← (toConj D.Surface).image_connectedComponentIn hp]
    exact mem_image_of_mem _ hzc
  w_mem m := mem_image_of_mem _ (A.w_mem m)
  disjoint_closure := by
    rw [(isConjugateTriple_conj D.lower D.upper A.marked A.nearDiagonal A.metric).torus_eq,
      ← (symHomeomorph (toConj D.Surface) D.d).image_closure]
    exact disjoint_image_of_injective (symHomeomorph (toConj D.Surface) D.d).injective
      A.disjoint_closure

/-- The data on the conjugate surface are the conjugates of the data. -/
theorem isConjugateTriple_conjData : IsConjugateTriple (toConj D.Surface) (range ∘ D.lower)
    (range ∘ D.upper) A.marked A.nearDiagonal A.metric (range ∘ (conjDiagram D).lower)
    (range ∘ (conjDiagram D).upper) (conjData A).marked (conjData A).nearDiagonal
    (conjData A).metric :=
  isConjugateTriple_conj D.lower D.upper A.marked A.nearDiagonal A.metric

/-- The paths of the data on the conjugate surface. -/
theorem isPath_conjStructures_iff {J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ)
      (SymmetricProductSpace D.Surface D.d)} :
    (conjData A).IsPath (conjStructures J :) ↔ A.IsPath J := by
  refine ⟨fun h => ?_, fun h => (isConjugateTriple_conjData A).isNearlySymmetricPathFor_conjPath h⟩
  have h := (isConjugateTriple_conjData A).symm.isNearlySymmetricPathFor_conjPath h
  rwa [show conjPath (isConjugateTriple_conjData A).symm.anti (conjStructures J) = J from
    conjPath_symm_conjPath isAntiBiholomorphic_toConj J] at h

end Diagram

section Multi

variable {N : ℕ} (M : MultiDiagram N)

/-- The multi-diagram `M` on the conjugate surface. -/
abbrev conjMulti : MultiDiagram N where
  two_le := M.two_le
  genus := M.genus
  k := M.k
  d := M.d
  d_add_one := M.d_add_one
  d_pos := M.d_pos
  Surface := ConjSurface M.Surface
  isOfType := by
    obtain ⟨E, P, h₁, h₂, h₃, h₄, ⟨e⟩⟩ := M.isOfType
    exact ⟨E, P, h₁, h₂, h₃, h₄, ⟨(toConj M.Surface).symm.trans e⟩⟩
  curve a i := toConj M.Surface ∘ M.curve a i
  w := toConj M.Surface ∘ M.w
  curve_isSmoothEmbedding a i := isSmoothEmbedding_comp_surfaceDiffeomorph (conjDiffeo M.Surface)
    (M.curve_isSmoothEmbedding a i)
  curve_disjoint a i j hij := by
    simpa only [range_comp] using
      (disjoint_image_iff (toConj M.Surface).injective).2 (M.curve_disjoint a hij)
  transverse a b hab := (conjDiagram (M.pair b a hab.symm)).transverse
  no_triple_point a b c hab hbc hac i j k := by
    rw [range_comp, range_comp, range_comp, ← image_inter (toConj M.Surface).injective,
      ← image_inter (toConj M.Surface).injective, M.no_triple_point a b c hab hbc hac, image_empty]
  w_injective := (toConj M.Surface).injective.comp M.w_injective
  w_notMem m a h := M.w_notMem m a (by
    simpa only [range_comp, ← image_iUnion, comp_apply,
      (toConj M.Surface).injective.mem_set_image] using h)
  component a := by
    obtain ⟨b, hb⟩ : ∃ b, b ≠ a := ⟨if a = ⟨0, by have := M.two_le; omega⟩ then
      ⟨1, by have := M.two_le; omega⟩ else ⟨0, by have := M.two_le; omega⟩, by
        split_ifs with h
        · rw [h]; simp
        · exact fun h' => h h'.symm⟩
    exact (conjDiagram (M.pair b a hb)).lower_component

variable {M} (Δ : MultiAnalyticData M)

/-- The data of the multi-diagram on the conjugate surface. -/
def conjMultiData : MultiAnalyticData (conjMulti M) where
  marked := toConj M.Surface '' Δ.marked
  nearDiagonal := symHomeomorph (toConj M.Surface) M.d '' Δ.nearDiagonal
  metric := (conjMetric Δ.metric :)
  exists_isNearlySymmetric := by
    obtain ⟨J, hJ⟩ := Δ.exists_isNearlySymmetric
    exact ⟨conjField (isAntiBiholomorphic_toConj (S := M.Surface)) J, fun i j =>
      (isConjugateTriple_conj (M.curve j) (M.curve i) Δ.marked Δ.nearDiagonal
        Δ.metric).isNearlySymmetric_conjField (hJ j i)⟩
  meetsEveryRegion x hx := by
    obtain ⟨p, rfl⟩ := (toConj M.Surface).surjective x
    have hU : (⋃ i, ⋃ c, range ((conjMulti M).curve i c)) =
        toConj M.Surface '' ⋃ i, ⋃ c, range (M.curve i c) := by
      simp only [range_comp, ← image_iUnion]
    rw [hU] at hx ⊢
    have hp : p ∉ ⋃ i, ⋃ c, range (M.curve i c) := fun h => hx ⟨p, h, rfl⟩
    obtain ⟨z, hz, hzc⟩ := Δ.meetsEveryRegion p hp
    refine ⟨toConj M.Surface z, mem_image_of_mem _ hz, ?_⟩
    rw [← Set.image_compl_eq (toConj M.Surface).bijective,
      ← (toConj M.Surface).image_connectedComponentIn hp]
    exact mem_image_of_mem _ hzc
  w_mem m := mem_image_of_mem _ (Δ.w_mem m)
  disjoint_closure i := by
    rw [torus_toConj, ← (symHomeomorph (toConj M.Surface) M.d).image_closure]
    exact disjoint_image_of_injective (symHomeomorph (toConj M.Surface) M.d).injective
      (Δ.disjoint_closure i)

end Multi

end FurtherProofs.FloerNaturality
