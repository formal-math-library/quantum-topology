/-
Maps of tangential structures on the topological cobordism category.
-/
import Canon.AlgebraicTopology.Bordism.GMTW.Cobordism

/-!
# Maps of tangential structures

A map of the spaces of two tangential structures over `BO(d)` carries the objects, the morphisms and
the strings of morphisms of the topological cobordism category of one to those of the other, and a
family of maps does so continuously.

## Main definitions

* `FurtherTheorems.TangentialFibration.mapGraph g`: the values of a lift changed by `g`.
* `FurtherTheorems.TangentialFibration.mapChain g hg`: the string of morphisms with changed lift.
* `FurtherTheorems.TangentialFibration.nerveHom g hg`: the map of nerves.

## Main results

* `FurtherTheorems.TangentialFibration.continuous_mapChain`: families of maps.
-/

open GMTW Set Topology TopCat Manifold
open scoped ContDiff

noncomputable section

namespace FurtherTheorems.TangentialFibration

variable {d : ℕ} {X X' T : Type} [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace T]
  {θ : C(X, infiniteGrassmannian d)} {θ' : C(X', infiniteGrassmannian d)}

/-- The graph with the values changed by `g`. -/
def mapGraph (g : X → X') (Gr : Set ((ℕ →₀ ℝ) × X)) : Set ((ℕ →₀ ℝ) × X') :=
  Prod.map id g '' Gr

omit [TopologicalSpace X] [TopologicalSpace X'] in
/-- The part between two times of a graph with changed values. -/
theorem restrict_mapGraph (g : X → X') (Gr : Set ((ℕ →₀ ℝ) × X)) (a b : ℝ) :
    restrict (mapGraph g Gr) a b = mapGraph g (restrict Gr a b) :=
  (image_inter_preimage (Prod.map id g) Gr {p | time p.1 ∈ Icc a b}).symm

section Objects

variable {N : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin (d - 1))) M]
  [IsManifold (𝓡 (d - 1)) ∞ M]

/-- The parameters of an object with the lift changed by `g`. -/
def mapObjectParam (g : C(X, X')) (hg : ∀ x, θ' (g x) = θ x) (q : ObjectParam θ N M) :
    ObjectParam θ' N M :=
  ⟨(q.1.1, q.1.2.1, g.comp q.1.2.2), fun m ↦ (congrArg Subtype.val (hg _)).trans (q.2 m)⟩

/-- The graph of the changed parameters. -/
theorem graph_mapObjectParam (g : C(X, X')) (hg : ∀ x, θ' (g x) = θ x) (q : ObjectParam θ N M) :
    (mapObjectParam g hg q).graph = (q.graph.1, mapGraph g q.graph.2) :=
  congrArg (Prod.mk q.1.1) (range_comp (Prod.map id g)
    fun m ↦ (ambient N (q.1.2.1.1 m, q.1.1), q.1.2.2 m))

/-- An object depends continuously on its parameters. -/
theorem continuous_objectMk [CompactSpace M] :
    Continuous (Y := ↥(ObjectSpace θ)) fun q : ObjectParam θ N M ↦
      (⟨q.graph, N, M, ‹_›, ‹_›, ‹_›, ‹_›, q, rfl⟩ : ObjectSpace θ) :=
  continuous_iff_coinduced_le.2 (le_iSup_of_le N (le_iSup_of_le M (le_iSup_of_le ‹_›
    (le_iSup_of_le ‹_› (le_iSup_of_le ‹_› (le_iSup_of_le ‹_› le_rfl))))))

end Objects

section Morphisms

variable [NeZero d]

omit [TopologicalSpace X] [TopologicalSpace X'] in
/-- A graph that is a product near the ends stays so when the values are changed. -/
theorem isCollared_image {V : Type} {ε : ℝ} {Gr : Set ((V × ℝ) × X)} (h : IsCollared ε Gr)
    (g : X → X') : IsCollared ε (Prod.map id g '' Gr) := by
  have hmem : ∀ v s y, (((v, s), y) ∈ Prod.map id g '' Gr) ↔ ∃ x, ((v, s), x) ∈ Gr ∧ g x = y :=
    fun v s y ↦ ⟨fun ⟨⟨_, x⟩, hx, e⟩ ↦ ⟨x, by simp_all⟩, fun ⟨x, hx, e⟩ ↦ ⟨_, hx, by simp [e]⟩⟩
  intro v y s hs hε
  simp only [hmem, (h v _ s hs hε).1, (h v _ s hs hε).2, and_self]

variable {N : ℕ} {ε : ℝ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
  [IsManifold (𝓡∂ d) ∞ M]

/-- The parameters of a morphism with the lift changed by `g`. -/
def mapMorphismParam (g : C(X, X')) (hg : ∀ x, θ' (g x) = θ x) (q : MorphismParam θ N ε M) :
    MorphismParam θ' N ε M :=
  ⟨(q.1.1, q.1.2.1, g.comp q.1.2.2), q.2.1, q.2.2.1, q.2.2.2.1,
    range_comp (Prod.map id g) (fun m ↦ (q.1.2.1.1 m, q.1.2.2 m)) ▸ isCollared_image q.2.2.2.2.1 g,
    fun m ↦ (congrArg Subtype.val (hg _)).trans (q.2.2.2.2.2 m)⟩

/-- The graph of the changed parameters. -/
theorem graph_mapMorphismParam (g : C(X, X')) (hg : ∀ x, θ' (g x) = θ x)
    (q : MorphismParam θ N ε M) :
    (mapMorphismParam g hg q).graph = (q.graph.1, mapGraph g q.graph.2) :=
  congrArg (Prod.mk q.1.1) (range_comp (Prod.map id g) fun m ↦ (ambient N ((q.1.2.1.1 m).1,
    q.1.1.1 + (q.1.1.2 - q.1.1.1) * (q.1.2.1.1 m).2), q.1.2.2 m))

/-- A morphism depends continuously on its parameters. -/
theorem continuous_morphismMk [CompactSpace M] (hε : 0 < ε) :
    Continuous (Y := ↥(MorphismSpace θ)) fun q : MorphismParam θ N ε M ↦
      (⟨q.graph, N, ⟨ε, hε⟩, M, ‹_›, ‹_›, ‹_›, ‹_›, q, rfl⟩ : MorphismSpace θ) :=
  continuous_iff_coinduced_le.2 (le_iSup_of_le N (le_iSup_of_le ⟨ε, hε⟩ (le_iSup_of_le M
    (le_iSup_of_le ‹_› (le_iSup_of_le ‹_› (le_iSup_of_le ‹_› (le_iSup_of_le ‹_› le_rfl)))))))

end Morphisms

/-- The object with the lift changed by `g`. -/
def mapObject (g : C(X, X')) (hg : ∀ x, θ' (g x) = θ x) (o : ObjectSpace θ) : ObjectSpace θ' :=
  ⟨(o.1.1, mapGraph g o.1.2), by
    obtain ⟨_, N, M, _, _, _, _, q, rfl⟩ := o
    exact ⟨N, M, _, _, _, ‹_›, mapObjectParam g hg q, graph_mapObjectParam g hg q⟩⟩

/-- The morphism with the lift changed by `g`. -/
def mapMorphism [NeZero d] (g : C(X, X')) (hg : ∀ x, θ' (g x) = θ x) (f : MorphismSpace θ) :
    MorphismSpace θ' :=
  ⟨(f.1.1, mapGraph g f.1.2), by
    obtain ⟨_, N, ε, M, _, _, _, _, q, rfl⟩ := f
    exact ⟨N, ε, M, _, _, _, ‹_›, mapMorphismParam g hg q, graph_mapMorphismParam g hg q⟩⟩

section Families

variable (h : C(X × T, X')) (hh : ∀ x t, θ' (h (x, t)) = θ x)

/-- The member of a family of maps. -/
def member (t : T) : C(X, X') :=
  ⟨fun x ↦ h (x, t), by fun_prop⟩

/-- Families of maps act continuously on the objects. -/
theorem continuous_mapObject [LocallyCompactSpace T] : Continuous
    fun p : ObjectSpace θ × T ↦ mapObject (member h p.2) (fun x ↦ hh x p.2) p.1 := by
  have hq (N : ℕ) (M : Type) [TopologicalSpace M]
      [ChartedSpace (EuclideanSpace ℝ (Fin (d - 1))) M] [IsManifold (𝓡 (d - 1)) ∞ M]
      [CompactSpace M] : Continuous fun p : ObjectParam θ N M × T ↦ mapObject (member h p.2)
        (fun x ↦ hh x p.2) (⟨p.1.graph, N, M, ‹_›, ‹_›, ‹_›, ‹_›, p.1, rfl⟩ : ObjectSpace θ) := by
    have := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin (d - 1))) M
    have hp : Continuous fun p : ObjectParam θ N M × T ↦
        mapObjectParam (member h p.2) (fun x ↦ hh x p.2) p.1 := by
      have hg : Continuous fun p : ObjectParam θ N M × T ↦ (member h p.2).comp p.1.1.2.2 :=
        ContinuousMap.continuous_of_continuous_uncurry _ (by
          change Continuous fun x : (ObjectParam θ N M × T) × M ↦ h (x.1.1.1.2.2 x.2, x.1.2)
          fun_prop)
      exact Continuous.subtype_mk (by fun_prop) _
    exact (continuous_objectMk.comp hp).congr fun p ↦
      Subtype.ext (graph_mapObjectParam (member h p.2) (fun x ↦ hh x p.2) p.1)
  let c (o : ObjectSpace θ) : C(T, ObjectSpace θ') :=
    ⟨fun t ↦ mapObject (member h t) (fun x ↦ hh x t) o, by
      obtain ⟨_, N, M, _, _, _, _, q, rfl⟩ := o
      exact (hq N M).comp (Continuous.prodMk_right q)⟩
  have hc : Continuous c := by
    refine continuous_iSup_dom.2 fun N ↦ continuous_iSup_dom.2 fun M ↦ continuous_iSup_dom.2
      fun _ ↦ continuous_iSup_dom.2 fun _ ↦ continuous_iSup_dom.2 fun _ ↦
        continuous_iSup_dom.2 fun _ ↦ continuous_coinduced_dom.2 ?_
    exact (ContinuousMap.curry ⟨_, hq N M⟩).continuous
  exact continuous_eval.comp ((hc.comp continuous_fst).prodMk continuous_snd)

/-- Families of maps act continuously on the morphisms. -/
theorem continuous_mapMorphism [NeZero d] [LocallyCompactSpace T] : Continuous
    fun p : MorphismSpace θ × T ↦ mapMorphism (member h p.2) (fun x ↦ hh x p.2) p.1 := by
  have hq (N : ℕ) (ε : {ε : ℝ // 0 < ε}) (M : Type) [TopologicalSpace M]
      [ChartedSpace (EuclideanHalfSpace d) M] [IsManifold (𝓡∂ d) ∞ M] [CompactSpace M] :
      Continuous fun p : MorphismParam θ N ε.1 M × T ↦ mapMorphism (member h p.2)
        (fun x ↦ hh x p.2)
          (⟨p.1.graph, N, ε, M, ‹_›, ‹_›, ‹_›, ‹_›, p.1, rfl⟩ : MorphismSpace θ) := by
    have := Manifold.locallyCompact_of_finiteDimensional (M := M) (𝓡∂ d)
    have hp : Continuous fun p : MorphismParam θ N ε.1 M × T ↦
        mapMorphismParam (member h p.2) (fun x ↦ hh x p.2) p.1 := by
      have hg : Continuous fun p : MorphismParam θ N ε.1 M × T ↦ (member h p.2).comp p.1.1.2.2 :=
        ContinuousMap.continuous_of_continuous_uncurry _ (by
          change Continuous fun x : (MorphismParam θ N ε.1 M × T) × M ↦ h (x.1.1.1.2.2 x.2, x.1.2)
          fun_prop)
      exact Continuous.subtype_mk (by fun_prop) _
    exact ((continuous_morphismMk ε.2).comp hp).congr fun p ↦
      Subtype.ext (graph_mapMorphismParam (member h p.2) (fun x ↦ hh x p.2) p.1)
  let c (f : MorphismSpace θ) : C(T, MorphismSpace θ') :=
    ⟨fun t ↦ mapMorphism (member h t) (fun x ↦ hh x t) f, by
      obtain ⟨_, N, ε, M, _, _, _, _, q, rfl⟩ := f
      exact (hq N ε M).comp (Continuous.prodMk_right q)⟩
  have hc : Continuous c := by
    refine continuous_iSup_dom.2 fun N ↦ continuous_iSup_dom.2 fun ε ↦ continuous_iSup_dom.2
      fun M ↦ continuous_iSup_dom.2 fun _ ↦ continuous_iSup_dom.2 fun _ ↦ continuous_iSup_dom.2
        fun _ ↦ continuous_iSup_dom.2 fun _ ↦ continuous_coinduced_dom.2 ?_
    exact (ContinuousMap.curry ⟨_, hq N ε M⟩).continuous
  exact continuous_eval.comp ((hc.comp continuous_fst).prodMk continuous_snd)

end Families

variable [NeZero d]

/-- The string of morphisms with the lift changed by `g`. -/
def mapChain (g : C(X, X')) (hg : ∀ x, θ' (g x) = θ x) {k : ℕ} (x : Chain θ k) : Chain θ' k :=
  ⟨(x.1.1, mapGraph g x.1.2), x.2.1, image_subset_iff.2 x.2.2.1,
    fun i ↦ restrict_mapGraph g x.1.2 _ _ ▸ (mapObject g hg ⟨_, x.2.2.2.1 i⟩).2,
    fun i j hij ↦ restrict_mapGraph g x.1.2 _ _ ▸ (mapMorphism g hg ⟨_, x.2.2.2.2 i j hij⟩).2⟩

/-- **Families of maps act continuously on the strings of morphisms.** -/
theorem continuous_mapChain [LocallyCompactSpace T] (h : C(X × T, X'))
    (hh : ∀ x t, θ' (h (x, t)) = θ x) (k : ℕ) : Continuous
      fun p : Chain θ k × T ↦ mapChain (member h p.2) (fun x ↦ hh x p.2) p.1 := by
  have hp : Continuous (Chain.parts θ (k := k)) := continuous_induced_dom
  refine continuous_induced_rng.2 (Continuous.prodMk
    (continuous_pi (A := fun _ ↦ ↥(ObjectSpace θ')) fun i ↦ ?_)
    (continuous_pi (A := fun _ ↦ ↥(MorphismSpace θ')) fun ij ↦ ?_))
  · refine ((continuous_mapObject h hh).comp (((continuous_apply (A := fun _ ↦ ↥(ObjectSpace θ))
      i).comp (continuous_fst.comp (hp.comp continuous_fst))).prodMk continuous_snd)).congr ?_
    exact fun p ↦ Subtype.ext (congrArg (Prod.mk _) (restrict_mapGraph _ _ _ _).symm)
  · refine ((continuous_mapMorphism h hh).comp (((continuous_apply
      (A := fun _ ↦ ↥(MorphismSpace θ)) ij).comp (continuous_snd.comp
        (hp.comp continuous_fst))).prodMk continuous_snd)).congr ?_
    exact fun p ↦ Subtype.ext (congrArg (Prod.mk _) (restrict_mapGraph _ _ _ _).symm)

/-- The map of nerves that a map of tangential structures gives. -/
def nerveHom (g : C(X, X')) (hg : ∀ x, θ' (g x) = θ x) : nerve θ ⟶ nerve θ' where
  app k := TopCat.ofHom ⟨mapChain g hg, (continuous_mapChain (T := Unit) (g.comp .fst)
    (fun x _ ↦ hg x) _).comp (.prodMk_left ())⟩
  naturality _ _ _ := CategoryTheory.ConcreteCategory.hom_ext _ _ fun x ↦ by
    refine Subtype.ext ?_
    exact congrArg (Prod.mk _) (restrict_mapGraph g x.1.2 _ _).symm

end FurtherTheorems.TangentialFibration
