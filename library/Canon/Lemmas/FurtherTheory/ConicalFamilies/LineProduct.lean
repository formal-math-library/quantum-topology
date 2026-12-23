/-
The product of a singular manifold with the line.
-/
import Canon.Lemmas.Topology.Conical.Generation.LocallyBasic
import Canon.Lemmas.Topology.Conical.IdentityChart
import Canon.Lemmas.Topology.Conical.Atlas

/-!
# The product of a singular manifold with the line

The product `ℝ × X` of a singular manifold with the line is a singular manifold: the products of the
line with the charts of `X`, followed by conically smooth open embeddings of basics, satisfy the
conditions on an atlas, and lie in a maximal one.

## Main definitions

* `FurtherTheory.lineProduct X`: the product.

## Main results

* `FurtherTheory.mem_charts_lineProduct`: the product of the line with a chart of `X` is a chart.
-/

open Set Filter OpenPartialHomeomorph Topology Topology.ConicalLevel

noncomputable section

namespace FurtherTheory

/-- The first coordinate and the others of a vector. -/
def splitHead (n : ℕ) : EuclideanSpace ℝ (Fin (n + 1)) ≃L[ℝ] ℝ × EuclideanSpace ℝ (Fin n) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun z => (z 0, WithLp.toLp 2 fun i => z i.succ)
      invFun := fun p => WithLp.toLp 2 (Fin.cons p.1 fun i => p.2 i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun z => PiLp.ext fun i => by cases i using Fin.cases <;> simp
      right_inv := fun p => Prod.ext rfl (PiLp.ext fun i => by simp) }

theorem splitHead_apply (n : ℕ) (z : EuclideanSpace ℝ (Fin (n + 1))) :
    splitHead n z = (z 0, WithLp.toLp 2 fun i => z i.succ) :=
  rfl

theorem splitHead_symm_apply (n : ℕ) (p : ℝ × EuclideanSpace ℝ (Fin n)) :
    (splitHead n).symm p = WithLp.toLp 2 (Fin.cons p.1 fun i => p.2 i) :=
  rfl

variable (X : ConicallySmoothStratifiedSpace)

/-- The product with the line of a map of a basic. -/
def lineMap {Y : Type} {n : ℕ} {L : StratifiedSpace.{0}}
    (σ : EuclideanSpace ℝ (Fin n) × OpenCone L.carrier → Y)
    (z : EuclideanSpace ℝ (Fin (n + 1)) × OpenCone L.carrier) : ℝ × Y :=
  (z.1 0, σ (WithLp.toLp 2 fun i => z.1 i.succ, z.2))

theorem isOpenEmbedding_lineMap {Y : Type} [TopologicalSpace Y] {n : ℕ} {L : StratifiedSpace.{0}}
    {σ : EuclideanSpace ℝ (Fin n) × OpenCone L.carrier → Y} (h : IsOpenEmbedding σ) :
    IsOpenEmbedding (lineMap σ) :=
  (IsOpenEmbedding.id.prodMap h).comp ((Homeomorph.prodAssoc _ _ _).isOpenEmbedding.comp
    ((splitHead n).toHomeomorph.isOpenEmbedding.prodMap IsOpenEmbedding.id))

variable [ParacompactSpace (ℝ × X.carrier)]

/-- The stratified space `ℝ × X`: a point lies in the stratum of its second coordinate. -/
abbrev lineStratified : StratifiedSpace.{0} where
  carrier := ℝ × X.carrier
  poset := X.toStratifiedSpace.poset
  strat := X.toStratifiedSpace.strat.comp ⟨Prod.snd, continuous_snd⟩
  continuous_toUpperSet := X.toStratifiedSpace.continuous_toUpperSet.comp continuous_snd

variable {X} in
/-- The product with the line of a chart is an open embedding of stratified spaces. -/
theorem isStratifiedOpenEmbedding_lineMap
    {η : BasicChart ConicallySmoothStructure X.toStratifiedSpace} (hη : η ∈ X.charts) :
    IsStratifiedOpenEmbedding
      (StratifiedSpace.basicStrat (EuclideanSpace ℝ (Fin (η.dim + 1))) η.link)
      (lineStratified X).strat (lineMap η.map) := by
  obtain ⟨he, F, hF, hi⟩ := X.str.isStratifiedOpenEmbedding_map hη
  refine ⟨isOpenEmbedding_lineMap he, ⟨⟨_, (isOpenEmbedding_lineMap he).continuous⟩, F.base,
    fun z => ?_⟩, rfl, hi.mono ?_⟩
  · refine Eq.trans ?_ (F.comm (WithLp.toLp 2 fun i => z.1 i.succ, z.2))
    rw [hF]
    rfl
  · rintro _ ⟨z, rfl⟩
    exact ⟨(WithLp.toLp 2 fun i => z.1 i.succ, z.2), rfl⟩

/-- A map of a basic into the product is a *product chart* if it is a conically smooth open
embedding of basics followed by the product of the line with a chart. -/
def IsProductChart (n : ℕ) (L : StratifiedSpace.{0}) (a : ConicallySmoothStructure L)
    (σ : EuclideanSpace ℝ (Fin n) × OpenCone L.carrier → ℝ × X.carrier) : Prop :=
  CompactSpace L.carrier ∧ a.1 < X.str.1 ∧ ∃ η ∈ X.charts, ∃ e,
    conicallySmoothLevel.IsSmoothOpenEmbedding a η.str (EuclideanSpace ℝ (Fin n))
        (EuclideanSpace ℝ (Fin (η.dim + 1))) e ∧
      IsStratifiedOpenEmbedding (StratifiedSpace.basicStrat (EuclideanSpace ℝ (Fin n)) L)
        (StratifiedSpace.basicStrat (EuclideanSpace ℝ (Fin (η.dim + 1))) η.link) e ∧
        σ = lineMap η.map ∘ e

variable {X}

omit [ParacompactSpace (ℝ × X.carrier)] in
/-- The changes between products of the line with charts are conically smooth. -/
theorem smoothOn_lineTransition {η θ : BasicChart ConicallySmoothStructure X.toStratifiedSpace}
    (hη : η ∈ X.charts) (hθ : θ ∈ X.charts) (k U)
    (hk : EqOn (lineMap θ.map ∘ k) (lineMap η.map) U) :
    conicallySmoothLevel.SmoothOn η.str θ.str (EuclideanSpace ℝ (Fin (η.dim + 1)))
      (EuclideanSpace ℝ (Fin (θ.dim + 1))) U k := by
  have : Nonempty (EuclideanSpace ℝ (Fin θ.dim) × OpenCone θ.link.carrier) := ⟨(0, OpenCone.apex)⟩
  let k₀ := Function.invFun θ.map ∘ η.map
  have h₀ := smoothOn_transition X.str hη hθ k₀ (η.map ⁻¹' range θ.map)
    fun y hy => Function.invFun_eq hy
  refine ((h₀.lift (splitHead η.dim) (splitHead θ.dim)).mono fun z hz => ?_).congr fun z hz => ?_
  · exact ⟨_, congrArg Prod.snd (hk hz)⟩
  · refine (isOpenEmbedding_lineMap (X.str.isOpenEmbedding_map hθ)).injective ((hk hz).trans ?_)
    have h1 : θ.map (k₀ (WithLp.toLp 2 fun i => z.1 i.succ, z.2)) =
        η.map (WithLp.toLp 2 fun i => z.1 i.succ, z.2) :=
      Function.invFun_eq ⟨_, congrArg Prod.snd (hk hz)⟩
    refine Prod.ext ?_ ?_
    · simp [lineMap, ConicallyContDiffAlong.lift, splitHead_apply, splitHead_symm_apply]
    · refine h1.symm.trans (congrArg θ.map ?_)
      simp [ConicallyContDiffAlong.lift, splitHead_apply, splitHead_symm_apply]

namespace IsProductChart

variable {n m : ℕ} {L M : StratifiedSpace.{0}} {a : ConicallySmoothStructure L}
  {b : ConicallySmoothStructure M}
  {σ : EuclideanSpace ℝ (Fin n) × OpenCone L.carrier → ℝ × X.carrier}
  {τ : EuclideanSpace ℝ (Fin m) × OpenCone M.carrier → ℝ × X.carrier}

theorem isStratifiedOpenEmbedding (h : IsProductChart X n L a σ) :
    IsStratifiedOpenEmbedding (StratifiedSpace.basicStrat (EuclideanSpace ℝ (Fin n)) L)
      (lineStratified X).strat σ := by
  obtain ⟨-, -, η, hη, e, -, he, rfl⟩ := h
  exact (isStratifiedOpenEmbedding_lineMap hη).comp he

omit [ParacompactSpace (ℝ × X.carrier)] in
/-- The changes between product charts are conically smooth. -/
theorem smoothOn_transition (h : IsProductChart X n L a σ) (h' : IsProductChart X m M b τ) (k U)
    (hk : EqOn (τ ∘ k) σ U) : conicallySmoothLevel.SmoothOn a b (EuclideanSpace ℝ (Fin n))
      (EuclideanSpace ℝ (Fin m)) U k := by
  obtain ⟨-, -, η, hη, e, he, -, rfl⟩ := h
  obtain ⟨-, -, θ, hθ, d, hd, -, rfl⟩ := h'
  have : Nonempty (EuclideanSpace ℝ (Fin m) × OpenCone M.carrier) := ⟨(0, OpenCone.apex)⟩
  have : Nonempty (EuclideanSpace ℝ (Fin (θ.dim + 1)) × OpenCone θ.link.carrier) :=
    ⟨(0, OpenCone.apex)⟩
  have hinv := Function.leftInverse_invFun hd.1.injective
  have hθi := (isOpenEmbedding_lineMap (X.str.isOpenEmbedding_map hθ)).injective
  let K := Function.invFun (lineMap θ.map) ∘ lineMap η.map
  have hK := smoothOn_lineTransition hη hθ K (lineMap η.map ⁻¹' range (lineMap θ.map))
    fun y hy => Function.invFun_eq hy
  have hKe : ∀ x ∈ U, K (e x) = d (k x) := fun x hx =>
    hθi ((Function.invFun_eq ⟨d (k x), hk hx⟩).trans (hk hx).symm)
  refine (((hd.2.2 _ hinv).comp (hK.comp (he.2.1.mono (subset_univ U)) fun x hx =>
    ⟨d (k x), hk hx⟩) fun x hx => ⟨k x, (hKe x hx).symm⟩)).congr fun x hx => ?_
  exact ((congrArg _ (hKe x hx)).trans (hinv (k x))).symm

end IsProductChart

omit [ParacompactSpace (ℝ × X.carrier)] in
/-- Each point of the product lies in the images of arbitrarily small product charts. -/
theorem exists_productChart_subset (x : ℝ × X.carrier) {N : Set (ℝ × X.carrier)} (hN : N ∈ 𝓝 x) :
    ∃ (n : ℕ) (L : StratifiedSpace.{0}) (a : ConicallySmoothStructure L)
      (σ : EuclideanSpace ℝ (Fin n) × OpenCone L.carrier → ℝ × X.carrier),
      IsProductChart X n L a σ ∧ x ∈ range σ ∧ range σ ⊆ N := by
  obtain ⟨η, hη, p, hp⟩ := X.str.exists_locus_chart x.2
  have := X.str.compactSpace_link hη
  let q : EuclideanSpace ℝ (Fin (η.dim + 1)) := (splitHead η.dim).symm (x.1, p)
  have hq : lineMap η.map (q, OpenCone.apex) = x := Prod.ext (by
    simp [lineMap, q, splitHead_symm_apply]) (by
    simpa [lineMap, q, splitHead_symm_apply] using hp)
  have hc := (isOpenEmbedding_lineMap (X.str.isOpenEmbedding_map hη)).continuous
  obtain ⟨r, ε, hr, hε, hsub⟩ := Conical.exists_ball_shrink_subset q
    (hc.continuousAt.preimage_mem_nhds (hq.symm ▸ hN))
  obtain ⟨he, hes⟩ := η.str.isSmoothOpenEmbedding_ball_shrink q hr hε
  refine ⟨_, _, η.str, _, ⟨this, X.str.rank_lt_of_mem hη, η, hη, _, he, hes, rfl⟩,
    ⟨(0, OpenCone.apex), ?_⟩, ?_⟩
  · rw [Function.comp_apply, univBall_apply_zero, Conical.shrink_apex, hq]
  · rintro _ ⟨w, rfl⟩
    exact hsub w

variable (X)

/-- The product charts, with the links in the level of the structures of smaller rank. -/
def productAtlas : Set (BasicChart (upTo X.str.1).Str (lineStratified X)) :=
  {φ | IsProductChart X φ.dim φ.link (toStructure _ φ.str) φ.map}

theorem exists_productAtlas :
    ∃ A : (upTo X.str.1).Atlas X.str.1 (lineStratified X), productAtlas X ⊆ A.charts := by
  refine exists_atlas_superset (X := lineStratified X) X.str.2.hasRank ?_
    ⟨fun φ hφ => hφ.1, fun φ hφ => fst_toStructure _ φ.str ▸ hφ.2.1,
      fun φ hφ => IsProductChart.isStratifiedOpenEmbedding hφ, ?_, fun φ hφ ψ hψ g hg => ?_⟩
  · choose n L a σ hσ hmem _ using fun x : ℝ × X.carrier => exists_productChart_subset x univ_mem
    refine ConicallySmoothStructure.isCZeroStratified_of_basics (M := lineStratified X)
      (fun x => ⟨n x, L x, a x, σ x⟩) (fun x => (hσ x).1)
      (fun x => (hσ x).isStratifiedOpenEmbedding.1) hmem fun x w w' => ?_
    obtain ⟨-, F, hF, hi⟩ := (hσ x).isStratifiedOpenEmbedding
    have hval : ∀ w, (lineStratified X).strat (σ x w) = F.base ((L x).openConeStrat w.2) :=
      fun w => by rw [← hF]; exact F.comm w
    show (lineStratified X).strat (σ x w) = (lineStratified X).strat (σ x w') ↔ _
    rw [hval, hval]
    exact ⟨fun h => hi ⟨w, rfl⟩ ⟨w', rfl⟩ h, fun h => congrArg F.base h⟩
  · refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ fun x u hxu hu => ?_
    · rintro _ ⟨φ, hφ, rfl⟩
      exact (IsProductChart.isStratifiedOpenEmbedding hφ).1.isOpen_range
    · obtain ⟨n, L, a, σ, hσ, hx, hsub⟩ := exists_productChart_subset x (hu.mem_nhds hxu)
      obtain ⟨a', rfl⟩ := exists_toStructure_eq X.str.1 a hσ.2.1
      exact ⟨_, ⟨⟨n, L, a', σ⟩, hσ, rfl⟩, hx, hsub⟩
  · refine (isSmoothOpenEmbedding_toStructure _ _ _ _ _ _).1 ?_
    refine ⟨IsOpenEmbedding.of_comp g (IsProductChart.isStratifiedOpenEmbedding hψ).1
        (hg.symm ▸ (IsProductChart.isStratifiedOpenEmbedding hφ).1),
      hφ.smoothOn_transition hψ g univ fun x _ => congrFun hg x, fun h hh =>
        hψ.smoothOn_transition hφ h (range g) ?_⟩
    rintro _ ⟨x, rfl⟩
    rw [Function.comp_apply, hh x]
    exact (congrFun hg x).symm

/-- The product of a singular manifold with the line. -/
def lineProduct : ConicallySmoothStratifiedSpace :=
  ⟨lineStratified X, X.str.1, (exists_productAtlas X).choose⟩

variable {X}

/-- The product of the line with a chart is a chart of the product. -/
theorem mem_charts_lineProduct {η : BasicChart ConicallySmoothStructure X.toStratifiedSpace}
    (hη : η ∈ X.charts) :
    (⟨η.dim + 1, η.link, η.str, lineMap η.map⟩ :
      BasicChart ConicallySmoothStructure (lineProduct X).toStratifiedSpace) ∈
        (lineProduct X).charts := by
  have hr := X.str.rank_lt_of_mem hη
  obtain ⟨n, L, a, f⟩ := η
  obtain ⟨a', rfl⟩ := exists_toStructure_eq X.str.1 a hr
  refine ⟨⟨n + 1, L, a', lineMap f⟩, (exists_productAtlas X).choose_spec ?_, rfl⟩
  refine ⟨X.str.compactSpace_link hη, hr, _, hη, id, ⟨IsOpenEmbedding.id, smoothOn_id _ _ _,
    fun h hh => (smoothOn_id _ _ _).congr fun x _ => hh x⟩, ?_, rfl⟩
  exact ⟨IsOpenEmbedding.id, ⟨ContinuousMap.id _, ContinuousMap.id _, fun _ => rfl⟩, rfl,
    fun _ _ _ _ h => h⟩

end FurtherTheory
