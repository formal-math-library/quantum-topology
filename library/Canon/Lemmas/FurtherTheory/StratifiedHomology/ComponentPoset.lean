/-
Singular manifolds over other posets of strata.
-/
import Canon.Lemmas.Topology.Conical.BasicRange
import Canon.Lemmas.Topology.Conical.DisjointUnionFamily
import Canon.Lemmas.Topology.Conical.Locus

/-!
# Singular manifolds over other posets of strata

A map of a singular manifold to another poset which orders the points of each chart as their strata
are ordered stratifies it again, with the same charts.  So every singular manifold is isomorphic to
the one stratified over the sum of the posets of its components, and a family of open embeddings out
of that one lies over a map of the posets.

## Main results

* `FurtherTheory.StratifiedHomology.isOpenEmbeddingFamily_of_components`: an open embedding which
  carries charts to charts is a family of open embeddings.
* `FurtherTheory.StratifiedHomology.comp_mem_charts`: families carry charts to charts.
* `FurtherTheory.StratifiedHomology.exists_structure_relabelled`: the structure over another poset.
* `FurtherTheory.StratifiedHomology.exists_iso_orderHom`: the isomorphic singular manifold.
* `FurtherTheory.StratifiedHomology.dim_eq_of_apex`: the dimension of the stratum of a point.
-/

open Set Filter Topology Topology.ConicalLevel

noncomputable section

namespace FurtherTheory.StratifiedHomology

variable {X Y : ConicallySmoothStratifiedSpace}

/-- A map which near each point of `S` carries a chart to a chart is conically smooth on `S`, also
as a family constant in the parameter. -/
theorem isConicallySmoothFamilyOn_of_charts {S : Set X.carrier} {f : X.carrier → Y.carrier}
    (h : ∀ x ∈ S, ∃ (n : ℕ) (L : StratifiedSpace.{0}) (c : ConicallySmoothStructure L)
      (m : EuclideanSpace ℝ (Fin n) × OpenCone L.carrier → X.carrier)
      (m' : EuclideanSpace ℝ (Fin n) × OpenCone L.carrier → Y.carrier),
      (⟨n, L, c, m⟩ : BasicChart ConicallySmoothStructure X.toStratifiedSpace) ∈ X.charts ∧
        (⟨n, L, c, m'⟩ : BasicChart ConicallySmoothStructure Y.toStratifiedSpace) ∈ Y.charts ∧
          x ∈ range m ∧ ∀ w, f (m w) = m' w)
    (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    IsConicallySmoothFamilyOn E (Prod.snd ⁻¹' S) fun z : E × X.carrier => f z.2 := by
  intro φ hφ ψ hψ g hg
  have := X.str.compactSpace_link hφ
  have : Nonempty (EuclideanSpace ℝ (Fin ψ.dim) × OpenCone ψ.link.carrier) :=
    ⟨(0, OpenCone.apex)⟩
  let U := φ.map ⁻¹' (S ∩ f ⁻¹' range ψ.map)
  have hT : conicallySmoothLevel.SmoothOn φ.str ψ.str (EuclideanSpace ℝ (Fin φ.dim))
      (EuclideanSpace ℝ (Fin ψ.dim)) U (Function.invFun ψ.map ∘ f ∘ φ.map) := by
    refine ConicalLevel.SmoothOn.of_local fun y hy => ?_
    obtain ⟨n, L, c, m, m', hm, hm', hx, hmm⟩ := h _ hy.1
    have : Nonempty (EuclideanSpace ℝ (Fin n) × OpenCone L.carrier) := ⟨(0, OpenCone.apex)⟩
    refine ⟨φ.map ⁻¹' range m, (X.str.isOpenEmbedding_map hm).isOpen_range.preimage
      (X.str.isOpenEmbedding_map hφ).continuous, hx, ?_⟩
    have hinv : ∀ z ∈ φ.map ⁻¹' range m, m (Function.invFun m (φ.map z)) = φ.map z :=
      fun z hz => Function.invFun_eq hz
    have h₁ := smoothOn_transition X.str hφ hm (Function.invFun m ∘ φ.map)
      (U ∩ φ.map ⁻¹' range m) fun z hz => hinv z hz.2
    have h₂ := smoothOn_transition Y.str hm' hψ (Function.invFun ψ.map ∘ m')
      (m' ⁻¹' range ψ.map) fun z hz => Function.invFun_eq hz
    have hval : ∀ z ∈ U ∩ φ.map ⁻¹' range m,
        m' (Function.invFun m (φ.map z)) = f (φ.map z) := fun z hz => by
      rw [← hmm, hinv z hz.2]
    refine (h₂.comp h₁ fun z hz => ?_).congr fun z hz => ?_
    · show m' (Function.invFun m (φ.map z)) ∈ range ψ.map
      exact (hval z hz).symm ▸ hz.1.2
    · exact congrArg (Function.invFun ψ.map) (hval z hz).symm
  refine (hT.comp (Conical.smoothOn_base φ.str
    (U := φ.prodMap E ⁻¹' (Prod.snd ⁻¹' S ∩ (fun z => f z.2) ⁻¹' range ψ.map))
    (u := fun p : E × EuclideanSpace ℝ (Fin φ.dim) => p.2) isOpen_univ
    contDiff_snd.contDiffOn (mapsTo_univ _ _)) fun z hz => hz).congr fun z hz =>
      (Y.str.isOpenEmbedding_map hψ).injective ((hg hz).trans ?_)
  exact (Function.invFun_eq hz.2).symm

/-- An open embedding which carries a chart at each point to a chart, and on each component keeps
the order of the strata, is a family of open embeddings, constant in the parameter. -/
theorem isOpenEmbeddingFamily_of_components {f : X.carrier → Y.carrier} (hf : IsOpenEmbedding f)
    (hle : ∀ a, ∀ b ∈ connectedComponent a,
      (Y.toStratifiedSpace.strat (f a) ≤ Y.toStratifiedSpace.strat (f b) ↔
        X.toStratifiedSpace.strat a ≤ X.toStratifiedSpace.strat b))
    (h : ∀ x, ∃ φ ∈ X.charts, x ∈ range φ.map ∧
      (⟨φ.dim, φ.link, φ.str, f ∘ φ.map⟩ :
        BasicChart ConicallySmoothStructure Y.toStratifiedSpace) ∈ Y.charts)
    (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    IsOpenEmbeddingFamily E fun z : E × X.carrier => f z.2 := by
  refine Supplements.isOpenEmbeddingFamily_iff.2
    ⟨IsOpenEmbedding.id.prodMap hf, fun w w' hw =>
      hle _ _ (continuous_snd.mapsTo_connectedComponent w hw), ?_, fun k hk => ?_⟩
  · refine isConicallySmoothFamilyOn_of_charts (S := univ) (fun x _ => ?_) E
    obtain ⟨φ, hφ, hx, hφ'⟩ := h x
    exact ⟨φ.dim, φ.link, φ.str, φ.map, f ∘ φ.map, hφ, hφ', hx, fun _ => rfl⟩
  · rcases isEmpty_or_nonempty X.carrier with hX | hX
    · intro φ _ ψ _
      exact isEmptyElim (ψ.map (0, OpenCone.apex))
    have hinv := Function.leftInverse_invFun hf.injective
    refine ((isConicallySmoothFamilyOn_of_charts (X := Y) (Y := X) (S := range f)
      (f := Function.invFun f) ?_ E).mono ?_).congr ?_
    · rintro _ ⟨x, rfl⟩
      obtain ⟨φ, hφ, ⟨w, hw⟩, hφ'⟩ := h x
      exact ⟨φ.dim, φ.link, φ.str, f ∘ φ.map, φ.map, hφ', hφ, ⟨w, congrArg f hw⟩,
        fun w => hinv (φ.map w)⟩
    · rintro _ ⟨z, rfl⟩
      exact ⟨z.2, rfl⟩
    · rintro _ ⟨z, rfl⟩
      exact (hk z).trans (hinv z.2).symm

/-- In a chart the cone-locus lies in the lowest stratum. -/
theorem strat_apex_le {φ : BasicChart ConicallySmoothStructure X.toStratifiedSpace}
    (hφ : φ ∈ X.charts) (p : EuclideanSpace ℝ (Fin φ.dim))
    (z : EuclideanSpace ℝ (Fin φ.dim) × OpenCone φ.link.carrier) :
    X.toStratifiedSpace.strat (φ.map (p, OpenCone.apex)) ≤
      X.toStratifiedSpace.strat (φ.map z) := by
  obtain ⟨-, F, hF, -⟩ := X.str.isStratifiedOpenEmbedding_map hφ
  rw [← hF, F.comm, F.comm]
  exact monotone_of_continuous_withUpper F.base.continuous (show (⊥ : WithBot _) ≤ _ from bot_le)

/-! ### Other posets for the strata -/

section Relabel

variable {P : Type} [PartialOrder P] (X) {s : C(X.carrier, WithUpper P)}
  (hs : Continuous fun x => WithUpperSet.toUpperSet (WithUpper.ofUpper (s x)))

/-- The space `X` stratified over another poset. -/
abbrev relabelled : StratifiedSpace.{0} where
  carrier := X.carrier
  poset := P
  strat := s
  continuous_toUpperSet := hs

variable {X hs}

/-- The strata that a chart meets are finitely many. -/
theorem finite_image_range (a : ConicallySmoothStructure X.toStratifiedSpace)
    {φ : BasicChart ConicallySmoothStructure X.toStratifiedSpace} (hφ : φ ∈ a.charts) :
    (X.toStratifiedSpace.strat '' range φ.map).Finite := by
  have := a.compactSpace_link hφ
  obtain ⟨-, F, hF, -⟩ := a.isStratifiedOpenEmbedding_map hφ
  refine (((φ.str.finite_range_strat.image fun q => WithUpper.toUpper
    ((WithUpper.ofUpper q : φ.link.poset) : WithBot φ.link.poset)).insert
      (WithUpper.toUpper ⊥)).image F.base).subset ?_
  rintro _ ⟨_, ⟨z, rfl⟩, rfl⟩
  refine ⟨φ.link.openConeStrat z.2, ?_, hF ▸ (F.comm z).symm⟩
  rcases OpenCone.eq_apex_or_eq_mk z.2 with h | ⟨t, y, ht, h⟩ <;> rw [h]
  · exact .inl rfl
  · exact .inr ⟨_, mem_range_self y, (φ.link.openConeStrat_mk ht.ne' y).symm⟩

/-- A space stratified over another poset, with the same order of the strata in each chart, is a
`C⁰` stratified space. -/
theorem isCZeroStratified_relabelled
    (h : ∀ φ ∈ X.charts, ∀ x ∈ range φ.map, ∀ y ∈ range φ.map,
      (s x ≤ s y ↔ X.toStratifiedSpace.strat x ≤ X.toStratifiedSpace.strat y)) :
    IsCZeroStratified (relabelled X hs) := by
  choose φ hφ hmem using fun x : X.carrier => X.str.exists_mem_range_map x
  have hpar : ∀ x, ParacompactSpace (range (φ x).map) := fun x =>
    have := X.str.compactSpace_link (hφ x)
    ConicallySmoothStructure.paracompactSpace_range (X.str.isOpenEmbedding_map (hφ x))
  have hfin : ∀ x, Finite (X.restrictStratified (range (φ x).map)).metSet := fun x => by
    refine Finite.to_subtype (((finite_image_range X.str (hφ x)).image WithUpper.ofUpper).subset ?_)
    rintro _ ⟨_, ⟨z, rfl⟩, rfl⟩
    exact ⟨_, ⟨z.1, z.2, rfl⟩, rfl⟩
  have hq : ∀ (x : X.carrier) (q : (X.restrictStratified (range (φ x).map)).metSet),
      ∃ z : range (φ x).map, WithUpper.ofUpper (X.toStratifiedSpace.strat z.1) = q.1 := by
    rintro x ⟨_, _, ⟨z, rfl⟩, rfl⟩
    exact ⟨z, rfl⟩
  choose pt hpt using hq
  have hle : ∀ x, ∀ z z' : range (φ x).map, s z.1 ≤ s z'.1 ↔
      X.toStratifiedSpace.strat z.1 ≤ X.toStratifiedSpace.strat z'.1 := fun x z z' =>
    h _ (hφ x) _ z.2 _ z'.2
  let e : ∀ x, (X.restrictStratified (range (φ x).map)).metSet ↪o P := fun x =>
    OrderEmbedding.ofMapLEIff (fun q => WithUpper.ofUpper (s (pt x q).1)) fun q q' => by
      refine (hle x _ _).trans ?_
      rw [← Subtype.coe_le_coe, ← hpt, ← hpt]
      rfl
  refine .of_openCover (ι := X.carrier)
    (fun x => (X.restrictStratified (range (φ x).map)).metStrata)
    (fun x => ⟨⟨Subtype.val, continuous_subtype_val⟩,
      ⟨fun q => WithUpper.toUpper (e x (WithUpper.ofUpper q)),
        continuous_of_monotone_of_finite fun _ _ h => (e x).monotone h⟩, fun z => ?_⟩)
    e (fun x => ?_) (fun x => ?_) (fun _ _ => rfl) fun x => ⟨x, ⟨x, hmem x⟩, rfl⟩
  · have hz := hpt x ⟨_, mem_image_of_mem _ (mem_range_self z)⟩
    exact le_antisymm ((hle x _ _).2 hz.ge) ((hle x _ _).2 hz.le)
  · exact .of_isOpenEmbedding (X := X.toStratifiedSpace)
      ⟨⟨Subtype.val, continuous_subtype_val⟩,
        ⟨fun q => WithUpper.toUpper (WithUpper.ofUpper q).1,
          continuous_of_monotone_of_finite fun _ _ h => h⟩, fun _ => rfl⟩
      (OrderEmbedding.subtype _) X.str.2.isCZeroStratified
      (X.str.isOpenEmbedding_map (hφ x)).isOpen_range.isOpenEmbedding_subtypeVal fun _ => rfl
  · exact (X.str.isOpenEmbedding_map (hφ x)).isOpen_range.isOpenEmbedding_subtypeVal

/-- A conically smooth structure is one over another poset with the same order of the strata in
each chart, with the same charts as far as their links meet all their strata. -/
theorem exists_structure_relabelled {r : ℕ∞} (hr : (relabelled X hs).HasRank r)
    (h : ∀ φ ∈ X.charts, ∀ x ∈ range φ.map, ∀ y ∈ range φ.map,
      (s x ≤ s y ↔ X.toStratifiedSpace.strat x ≤ X.toStratifiedSpace.strat y)) :
    ∃ b : ConicallySmoothStructure (relabelled X hs), ∀ φ ∈ X.charts,
      Function.Surjective φ.link.strat →
        (⟨φ.dim, φ.link, φ.str, φ.map⟩ : BasicChart ConicallySmoothStructure (relabelled X hs)) ∈
          b.charts := by
  have hbase : ∀ η ∈ X.charts, Function.Surjective η.link.strat →
      ∃ G : StratifiedHom (StratifiedSpace.basicStrat (EuclideanSpace ℝ (Fin η.dim)) η.link) s,
        ⇑G.toContinuousMap = η.map ∧ Function.Injective G.base := by
    intro η hη hs
    obtain ⟨he, F, hF, hFi⟩ := X.str.isStratifiedOpenEmbedding_map hη
    have hFx : ∀ z, X.toStratifiedSpace.strat (η.map z) = F.base (η.link.openConeStrat z.2) :=
      fun z => hF ▸ F.comm z
    choose c hc using η.link.surjective_openConeStrat hs
    have hle : ∀ z z', s (η.map z) ≤ s (η.map z') ↔
        F.base (η.link.openConeStrat z.2) ≤ F.base (η.link.openConeStrat z'.2) := fun z z' => by
      rw [← hFx, ← hFx]
      exact h η hη _ (mem_range_self z) _ (mem_range_self z')
    have hmono : ∀ z z' : EuclideanSpace ℝ (Fin η.dim) × OpenCone η.link.carrier,
        η.link.openConeStrat z.2 ≤ η.link.openConeStrat z'.2 → s (η.map z) ≤ s (η.map z') :=
      fun z z' hz => (hle z z').2 (monotone_of_continuous_withUpper F.base.continuous hz)
    have : Finite η.link.poset := Set.finite_univ_iff.1 <| by
      have := X.str.compactSpace_link hη
      refine (η.str.finite_range_strat.image WithUpper.ofUpper).subset fun q _ => ?_
      obtain ⟨z, hz⟩ := hs (WithUpper.toUpper q)
      exact ⟨_, mem_range_self z, congrArg WithUpper.ofUpper hz⟩
    have : Finite (WithBot η.link.poset) := inferInstanceAs (Finite (Option η.link.poset))
    refine ⟨⟨⟨η.map, he.continuous⟩, ⟨fun w => s (η.map (0, c w)),
      continuous_of_monotone_of_finite fun u v huv => hmono _ _ (by rwa [hc, hc])⟩,
        fun z => ?_⟩, rfl, fun u v huv => ?_⟩
    · exact le_antisymm (hmono _ (0, c _) (hc _).ge) (hmono (0, c _) _ (hc _).le)
    · have h₁ := le_antisymm ((hle (0, c u) (0, c v)).1 (le_of_eq huv))
        ((hle (0, c v) (0, c u)).1 (ge_of_eq huv))
      rw [hc, hc] at h₁
      exact hFi ⟨(0, c u), hc u⟩ ⟨(0, c v), hc v⟩ h₁
  have hlt : ∀ η ∈ X.charts, Function.Surjective η.link.strat → η.str.1 < r := by
    intro η hη hs
    obtain ⟨G, -, hG⟩ := hbase η hη hs
    exact η.str.rank_lt_of_strictMono (ne_top_of_lt (X.str.rank_lt_of_mem hη)) hr (Monotone.strictMono_of_injective
      (f := fun w => WithUpper.ofUpper (G.base (WithUpper.toUpper w)))
      (fun u v h => monotone_of_continuous_withUpper G.base.continuous
        (show WithUpper.toUpper u ≤ WithUpper.toUpper v from h))
      fun u v h => WithUpper.toUpper.injective (hG (WithUpper.ofUpper.injective h)))
  let A₀ : Set (BasicChart (upTo r).Str (relabelled X hs)) :=
    {η | (⟨η.dim, η.link, toStructure r η.str, η.map⟩ :
      BasicChart ConicallySmoothStructure X.toStratifiedSpace) ∈ X.charts ∧
        Function.Surjective η.link.strat}
  have hmem : ∀ φ ∈ X.charts, Function.Surjective φ.link.strat → ∃ c,
      toStructure r c = φ.str ∧ (⟨φ.dim, φ.link, c, φ.map⟩ : BasicChart _ _) ∈ A₀ := by
    rintro ⟨n, L, c, m⟩ hφ hs
    obtain ⟨c', rfl⟩ := exists_toStructure_eq r c (hlt _ hφ hs)
    exact ⟨c', rfl, hφ, hs⟩
  have hpre : (upTo r).IsPreAtlas r (relabelled X hs) A₀ := by
    refine ⟨fun η hη => X.str.compactSpace_link hη.1, fun η _ => rank_lt_upTo r η.str,
      fun η hη => ?_, TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ fun x u hx hu => ?_,
      fun η hη ζ hζ g hg => (isSmoothOpenEmbedding_toStructure r _ _ _ _ g).1
        (X.str.transition hη.1 hζ.1 g hg)⟩
    · obtain ⟨G, hG, hGi⟩ := hbase _ hη.1 hη.2
      exact ⟨X.str.isOpenEmbedding_map hη.1, G, hG, hGi.injOn⟩
    · rintro _ ⟨η, hη, rfl⟩
      exact (X.str.isOpenEmbedding_map hη.1).isOpen_range
    · obtain ⟨_, ⟨η, hη, rfl⟩, hxη, hηu⟩ :=
        X.str.isConicallySmoothAtlas_charts.2.1.2.1.exists_subset_of_mem_open hx hu
      obtain ⟨η', hη', hs, hr'⟩ := X.str.exists_chart_surjective hη
      obtain ⟨c, -, hc⟩ := hmem η' hη' hs
      exact ⟨_, mem_image_of_mem _ hc, hr'.symm ▸ hxη, hr'.symm ▸ hηu⟩
  obtain ⟨A, hA⟩ := exists_atlas_superset hr (isCZeroStratified_relabelled h) hpre
  refine ⟨⟨r, A⟩, fun φ hφ hs => ?_⟩
  obtain ⟨c, hc, hcA⟩ := hmem φ hφ hs
  exact ⟨_, hA hcA, by rw [← hc]; rfl⟩

end Relabel

/-! ### Families in charts -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The members of a family carry charts to charts. -/
theorem comp_mem_charts {f : E × X.carrier → Y.carrier} (hf : IsOpenEmbeddingFamily E f) (t : E)
    {φ : BasicChart ConicallySmoothStructure X.toStratifiedSpace} (hφ : φ ∈ X.charts)
    (hs : Function.Surjective φ.link.strat) :
    (⟨φ.dim, φ.link, φ.str, fun z => f (t, φ.map z)⟩ :
      BasicChart ConicallySmoothStructure Y.toStratifiedSpace) ∈ Y.charts := by
  have := X.str.compactSpace_link hφ
  have hφe := X.str.isOpenEmbedding_map hφ
  have := ConicallySmoothStructure.paracompactSpace_range hφe
  have h := (hf.pullback (E' := Fin 0 → ℝ) (A := fun _ => t) contDiff_const).comp
    (isOpenEmbeddingFamily_of_components (X := X.openSubspace hφe.isOpen_range)
      hφe.isOpen_range.isOpenEmbedding_subtypeVal (fun _ _ _ => Iff.rfl) (fun x => by
        obtain ⟨η, hη, hx, -, hX⟩ :=
          X.exists_chart_openSubspace hφe.isOpen_range x isOpen_univ trivial
        exact ⟨η, hη, hx, hX⟩) _)
  exact h.comp_chart_mem (φ := ⟨φ.dim, φ.link, φ.str, rangeFactorization φ.map⟩)
    (X.mem_charts_openSubspace hφe.isOpen_range hφ) hs rangeFactorization_surjective.range_eq

/-! ### The sum of the posets of the components -/

variable (X) in
/-- The sum over the components of `X` of the posets of the strata that they meet. -/
abbrev ComponentStrata : Type :=
  range fun x : X.carrier => (⟨x, WithUpper.ofUpper (X.toStratifiedSpace.strat x)⟩ :
    Σ _ : ConnectedComponents X.carrier, X.toStratifiedSpace.poset)

/-- The stratum of a point in its component. -/
def componentStratum (x : X.carrier) : ComponentStrata X :=
  rangeFactorization _ x

theorem componentStratum_le_iff {x y : X.carrier} : componentStratum x ≤ componentStratum y ↔
    connectedComponent x = connectedComponent y ∧
      X.toStratifiedSpace.strat x ≤ X.toStratifiedSpace.strat y := by
  have key : ∀ p q : Σ _ : ConnectedComponents X.carrier, X.toStratifiedSpace.poset,
      p ≤ q ↔ p.1 = q.1 ∧ p.2 ≤ q.2 := by
    rintro ⟨i, p⟩ ⟨j, q⟩
    exact ⟨fun ⟨_, _, _, h⟩ => ⟨rfl, h⟩, fun ⟨(h : i = j), h'⟩ => h ▸ Sigma.LE.fiber _ _ _ h'⟩
  exact (key _ _).trans (and_congr_left' ConnectedComponents.coe_eq_coe)

variable (X) in
/-- The stratification of `X` over the sum of the posets of its components. -/
def componentStrat : C(X.carrier, WithUpper (ComponentStrata X)) :=
  ⟨fun x => WithUpper.toUpper (componentStratum x), by
    refine IsUpper.continuous_iff_Iic.2 fun w => ?_
    obtain ⟨⟨_, y, rfl⟩, rfl⟩ := WithUpper.toUpper.surjective w
    convert (isClosed_connectedComponent (x := y)).inter
      ((isClosed_Iic (a := X.toStratifiedSpace.strat y)).preimage
        X.toStratifiedSpace.strat.continuous) using 1
    ext x
    exact componentStratum_le_iff.trans (and_congr_left' (by
      rw [← ConnectedComponents.coe_eq_coe, ConnectedComponents.coe_eq_coe']))⟩

/-- Every singular manifold is isomorphic to the one, with the same points, stratified over the sum
of the posets of its components, and the families of open embeddings out of that one lie over maps
of the posets. -/
theorem exists_iso_orderHom (X : ConicallySmoothStratifiedSpace) :
    ∃ (X' : ConicallySmoothStratifiedSpace) (e : X'.carrier ≃ₜ X.carrier),
      ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E],
        IsOpenEmbeddingFamily E (fun z : E × X'.carrier => e z.2) ∧
        IsOpenEmbeddingFamily E (fun z : E × X.carrier => e.symm z.2) ∧
        ∀ (Y : ConicallySmoothStratifiedSpace) (f : E × X'.carrier → Y.carrier),
          IsOpenEmbeddingFamily E f →
            ∃ b : X'.toStratifiedSpace.poset →o Y.toStratifiedSpace.poset, ∀ z,
              WithUpper.ofUpper (Y.toStratifiedSpace.strat (f z)) =
                b (WithUpper.ofUpper (X'.toStratifiedSpace.strat z.2)) := by
  classical
  have hcc : ∀ {x y : X.carrier}, y ∈ connectedComponent x →
      (componentStratum x ≤ componentStratum y ↔
        X.toStratifiedSpace.strat x ≤ X.toStratifiedSpace.strat y) := fun h =>
    componentStratum_le_iff.trans (and_iff_right (connectedComponent_eq h))
  have hupper : Continuous fun x => WithUpperSet.toUpperSet
      (WithUpper.ofUpper (componentStrat X x)) :=
    WithUpperSet.continuous_toUpperSet_iff.2 fun x => by
      filter_upwards [X.toStratifiedSpace.eventually_strat_le x,
        isOpen_connectedComponent.mem_nhds mem_connectedComponent] with y hy hxy
      exact (hcc hxy).2 hy
  obtain ⟨r, hr⟩ := (relabelled X hupper).exists_hasRank
  obtain ⟨a, ha⟩ := exists_structure_relabelled hr fun φ hφ x hx y hy =>
    hcc ((ConicallySmoothStratifiedSpace.isPreconnected_range_chart
      hφ).subset_connectedComponent hx hy)
  let X' : ConicallySmoothStratifiedSpace := ⟨relabelled X hupper, a⟩
  have hchart : ∀ x : X.carrier, ∃ φ ∈ X.charts, x ∈ range φ.map ∧
      (⟨φ.dim, φ.link, φ.str, φ.map⟩ : BasicChart ConicallySmoothStructure X'.toStratifiedSpace) ∈
        X'.charts := fun x => by
    obtain ⟨φ, hφ, hx⟩ := X.str.exists_mem_range_map x
    obtain ⟨ψ, hψ, hs, hr⟩ := X.str.exists_chart_surjective hφ
    exact ⟨ψ, hψ, hr.symm ▸ hx, ha ψ hψ hs⟩
  refine ⟨X', Homeomorph.refl _, fun E _ _ => ⟨?_, ?_, fun Y f hf => ?_⟩⟩
  · refine isOpenEmbeddingFamily_of_components (X := X') (Y := X) IsOpenEmbedding.id
      (fun x y h => (hcc h).symm) (fun x => ?_) E
    obtain ⟨φ, hφ, hx, hφ'⟩ := hchart x
    exact ⟨_, hφ', hx, hφ⟩
  · refine isOpenEmbeddingFamily_of_components (X := X) (Y := X') IsOpenEmbedding.id
      (fun x y h => hcc h) (fun x => ?_) E
    obtain ⟨φ, hφ, hx, hφ'⟩ := hchart x
    exact ⟨_, hφ, hx, hφ'⟩
  · choose x hx using fun p : ComponentStrata X => p.2
    have hle : ∀ y z : X.carrier, componentStratum y ≤ componentStratum z →
        Y.toStratifiedSpace.strat (f (0, y)) ≤ Y.toStratifiedSpace.strat (f (0, z)) := fun y z h =>
      (hf.strat_le_iff 0 ((componentStratum_le_iff.1 h).1 ▸ mem_connectedComponent)).2 h
    have hxs : ∀ p, componentStratum (x p) = p := fun p => Subtype.ext (hx p)
    refine ⟨⟨fun p => WithUpper.ofUpper (Y.toStratifiedSpace.strat (f (0, x p))), fun p q h =>
      hle _ _ (by rwa [hxs, hxs])⟩, fun z => congrArg WithUpper.ofUpper ?_⟩
    refine (hf.strat_apply_eq ⟨fun r => (r, z.2), by fun_prop⟩ (fun _ _ => rfl) z.1 0).trans ?_
    exact le_antisymm (hle _ _ (hxs _).ge) (hle _ _ (hxs _).le)

/-! ### The dimension of a stratum -/

/-- Charts which put a point on their cone-loci have the same dimension: one inequality. -/
theorem dim_le_of_apex {φ ψ : BasicChart ConicallySmoothStructure X.toStratifiedSpace}
    (hφ : φ ∈ X.charts) (hψ : ψ ∈ X.charts) {p : EuclideanSpace ℝ (Fin φ.dim)}
    {q : EuclideanSpace ℝ (Fin ψ.dim)} (h : φ.map (p, OpenCone.apex) = ψ.map (q, OpenCone.apex)) :
    φ.dim ≤ ψ.dim := by
  obtain ⟨u, D, rfl, hue, hD⟩ := (isConicallySmoothMap_id (X := X)).exists_hasFDerivAt hφ hψ h
  obtain ⟨v, D', -, hve, hD'⟩ :=
    (isConicallySmoothMap_id (X := X)).exists_hasFDerivAt hψ hφ h.symm
  have hinj := injective_of_eventually_leftInverse hD hD' (by
    filter_upwards [hue, hD.continuousAt.eventually hve] with x hx hx'
    exact (congrArg Prod.fst ((X.str.isOpenEmbedding_map hφ).injective (hx.trans hx'))).symm)
  simpa using LinearMap.finrank_le_finrank_of_injective (f := D.toLinearMap) hinj

/-- Charts which put a point on their cone-loci have the same dimension, that of its stratum. -/
theorem dim_eq_of_apex {φ ψ : BasicChart ConicallySmoothStructure X.toStratifiedSpace}
    (hφ : φ ∈ X.charts) (hψ : ψ ∈ X.charts) {p : EuclideanSpace ℝ (Fin φ.dim)}
    {q : EuclideanSpace ℝ (Fin ψ.dim)} (h : φ.map (p, OpenCone.apex) = ψ.map (q, OpenCone.apex)) :
    φ.dim = ψ.dim :=
  (dim_le_of_apex hφ hψ h).antisymm (dim_le_of_apex hψ hφ h.symm)

/-- Every point lies on the cone-locus of a chart whose link meets all its strata. -/
theorem exists_surjective_locus_chart (x : X.carrier) :
    ∃ φ ∈ X.charts, Function.Surjective φ.link.strat ∧ ∃ p, φ.map (p, OpenCone.apex) = x := by
  obtain ⟨φ, hφ, p, rfl⟩ := X.str.exists_locus_chart x
  obtain ⟨ψ, hψ, hs, hr⟩ := X.str.exists_chart_surjective hφ
  obtain ⟨⟨q, c⟩, hq⟩ := hr.ge (mem_range_self (p, OpenCone.apex))
  obtain ⟨z, hz⟩ := hr.le (mem_range_self (q, OpenCone.apex))
  have hc : c = OpenCone.apex :=
    (X.str.isStratifiedOpenEmbedding_map hψ).snd_eq_apex (p := q) (z := (q, c))
      (le_antisymm (by rw [hq, ← hz]; exact strat_apex_le hφ p z) (strat_apex_le hψ q (q, c)))
  exact ⟨ψ, hψ, hs, q, hc ▸ hq⟩

end FurtherTheory.StratifiedHomology
