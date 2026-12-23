import Canon.AlgebraicTopology.Spectrum.SModule.LinearIsometries
import Canon.Lemmas.FoundationalLemmas.SAlgebra.ActionLaws
import Canon.Lemmas.FoundationalLemmas.SAlgebra.Slice
import Canon.Lemmas.FoundationalLemmas.SphereLSpectrum.Suspension
import Canon.Lemmas.FoundationalLemmas.ThomSectionSpectrum

/-!
# A left unital product, on unit points

For an `𝕃`-spectrum `R`, `g ∈ ℒ(2)` and `y ∈ R_{V₁}` the left unit law forces
`μ_g(η v, y) = (g ∘ i₂) y + g(v, 0)`. Over a compact family of `g` and `y` these values form a map
of the sphere prespectrum into a slice of the spectrum of sections.

## Main definitions

* `FoundationalLemmas.SAlgebra.leftValue`: the value.
* `FoundationalLemmas.SAlgebra.leftFamily`: the suspension map into the slice of sections.
-/

universe u

open CategoryTheory CoordinateFree OnePoint Topology
open CoordinateFree.IndexingSet (mapIsometry zeroLevel)
open FoundationalLemmas.SphereLSpectrum (allLevels)
open FoundationalLemmas.ThomBundle (Bundle imageSpan)
open WithLp (toLp)

noncomputable section

namespace FoundationalLemmas.SAlgebra

/-- A map on `X⁺ × K`, based on `∞ × K`, restricts along the graph of `π : X → K` to a based map
on `X⁺`. -/
theorem continuous_graph {X K Z : Type*} [TopologicalSpace X] [TopologicalSpace K]
    [CompactSpace K] [TopologicalSpace Z] (f : C(OnePoint X × K, Z)) (z₀ : Z)
    (hf : ∀ k, f (∞, k) = z₀) (π : C(X, K)) :
    Continuous fun q : OnePoint X => q.elim z₀ fun x => f (OnePoint.some x, π x) := by
  refine continuous_iff_continuousAt.2 fun q => ?_
  induction q using OnePoint.rec with
  | coe x =>
    rw [OnePoint.continuousAt_coe]
    exact (f.continuous.comp (OnePoint.continuous_coe.prodMk π.continuous)).continuousAt
  | infty =>
    intro O hO
    obtain ⟨O', hO', hoO, hzO⟩ := mem_nhds_iff.1 hO
    obtain ⟨N, M, hN, -, hNm, hM, hNM⟩ := generalized_tube_lemma
      (isCompact_singleton (x := (∞ : OnePoint X))) (isCompact_univ (X := K))
      (hoO.preimage f.continuous) (by
        rintro ⟨q, k⟩ ⟨rfl : q = ∞, -⟩
        show f (∞, k) ∈ O'
        rw [hf k]
        exact hzO)
    refine Filter.mem_map.2 (Filter.mem_of_superset (hN.mem_nhds (hNm rfl)) fun q hq => hO' ?_)
    induction q using OnePoint.rec with
    | infty => exact hzO
    | coe x => exact hNM (Set.mk_mem_prod hq (hM (Set.mem_univ (π x))))

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]

/-- The linear isometries into `U` form a Hausdorff space. -/
theorem t2Space_isometries {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    T2Space (LinearIsometrySpace E U) := by
  refine T2Space.of_injective_continuous (f := fun k : LinearIsometrySpace E U => fun u : E => k u)
    (fun f g h => ?_) (continuous_pi fun u => ?_)
  · obtain ⟨f⟩ := f
    obtain ⟨g⟩ := g
    exact congrArg LinearIsometrySpace.mk (LinearIsometry.ext (congrFun h))
  · exact ThomBundle.continuous_apply_vector (ContinuousMap.id _) u

/-- `g ↦ g ∘ i₂` is continuous. -/
theorem continuous_restrictSecond :
    Continuous (LinearIsometrySpace.restrictSecond : Iso2 U → LinearIsometrySpace U U) :=
  continuous_induced_rng.2 (((@ContinuousMap.continuous_precomp _ _ _
    (colimitTopology _) (colimitTopology _) (colimitTopology U)
    (LinearIsometrySpace.toContinuousMap ⟨secondSummandIsometry⟩)).comp
    (continuous_induced_dom (f := LinearIsometrySpace.toContinuousMap))).congr fun _ => rfl)

/-- The value of `g ∘ i₂`. -/
theorem restrictSecond_toLp (g : Iso2 U) (u : U) : g.restrictSecond u = g (toLp 2 ![0, u]) := by
  refine congrArg g.toLinearIsometry ?_
  ext i
  fin_cases i <;> rfl

/-- `g(V ⊕ V₁)` contains `(g ∘ i₂) V₁`. -/
theorem map_restrictSecond_le (g : Iso2 U) (V V₁ : allLevels U) :
    (mapIsometry g.restrictSecond.toLinearIsometry V₁).1 ≤
      (mapIsometry g.toLinearIsometry (pair V V₁)).1 := by
  rintro _ ⟨u, hu, rfl⟩
  exact ⟨_, mem_pair.2 ⟨zero_mem _, hu⟩, (restrictSecond_toLp g u).symm⟩

/-- `g(v, 0)` lies in `g(V ⊕ V₁) - (g ∘ i₂) V₁`. -/
theorem left_vector_mem (g : Iso2 U) {V V₁ : allLevels U} (v : V.1) :
    g (toLp 2 ![(v : U), 0]) ∈ (mapIsometry g.toLinearIsometry (pair V V₁)).1 ⊓
      (mapIsometry g.restrictSecond.toLinearIsometry V₁).1ᗮ := by
  refine ⟨⟨_, mem_pair.2 ⟨v.2, zero_mem _⟩, rfl⟩, ?_⟩
  rintro _ ⟨u, -, rfl⟩
  change inner ℝ (g.restrictSecond u) _ = (0 : ℝ)
  rw [restrictSecond_toLp]
  refine (g.toLinearIsometry.inner_map_map _ _).trans ?_
  simp [PiLp.inner_apply, Fin.sum_univ_two]

variable {𝕃 : LinearIsometriesMonad.{u, u} U} (R : LSpectrum 𝕃)

/-- `(g ∘ i₂) y + g(v, 0)`, the value of a left unital product at `(η v, y)`. -/
def leftValue (g : Iso2 U) {V₁ : allLevels U} (y : R.A.obj.space V₁) (V : allLevels U) (v : V.1) :
    R.A.obj.space (mapIsometry g.toLinearIsometry (pair V V₁)) :=
  R.A.obj.structureMap _ _ (map_restrictSecond_le g V V₁)
    (LSpectrum.act R g.restrictSecond V₁ y, OnePoint.some ⟨_, left_vector_mem g v⟩)

variable {K : Type u} [TopologicalSpace K] [CompactSpace K] [T2Space K] (ξ : C(K, Iso2 U))
  {V₁ : allLevels U} (y : C(K, R.A.obj.space V₁))

/-- The vector `w + ξ(k)(v, 0)` of the bundle over the second summand. -/
def shiftBundle (V : allLevels U) {W : allLevels U}
    (hW : ∀ k, (mapIsometry (ξ k).toLinearIsometry (pair V V₁)).1 ≤ W.1) :
    ↥V.1 × Bundle ξ (pair V V₁) W ≃ₜ Bundle ξ (pair zeroLevel V₁) W :=
  (((SphereLSpectrum.levelHomeomorph V.1).trans (pairLeftEquiv zeroLevel V V₁)).prodCongr
    (Homeomorph.refl _)).trans (ThomBundle.addImage ξ (pair_mono bot_le le_rfl) hW)

/-- The bundle over the second summand inside `ℒ(1) × W`, over the compact image of `K`. -/
def toRangeBundle (W : allLevels U) (z : Bundle ξ (pair zeroLevel V₁) W) :
    {p : LinearIsometrySpace U U × W.1 //
      p.1 ∈ Set.range (fun k => (ξ k).restrictSecond) ∧
        (p.2 : U) ∈ (mapIsometry p.1.toLinearIsometry V₁).1ᗮ} :=
  ⟨((ξ z.1.1).restrictSecond, z.1.2), ⟨z.1.1, rfl⟩, by
    rintro _ ⟨u, hu, rfl⟩
    refine z.2 _ ⟨toLp 2 ![0, u], mem_pair.2 ⟨zero_mem _, hu⟩, ?_⟩
    exact (restrictSecond_toLp (ξ z.1.1) u).symm⟩

/-- The passage to the image of `K` extends to the one-point compactifications. -/
theorem continuous_map_toRangeBundle (W : allLevels U) :
    Continuous (OnePoint.map (toRangeBundle ξ (V₁ := V₁) W)) := by
  have : T2Space (LinearIsometrySpace U U) := t2Space_isometries
  have hc : Continuous (toRangeBundle ξ (V₁ := V₁) W) :=
    (((continuous_restrictSecond.comp ξ.continuous).comp
      (continuous_fst.comp continuous_subtype_val)).prodMk
      (continuous_snd.comp continuous_subtype_val)).subtype_mk _
  refine OnePoint.continuous_map hc ?_
  rw [Filter.coclosedCompact_eq_cocompact, Filter.coclosedCompact_eq_cocompact]
  refine (Filter.hasBasis_cocompact.tendsto_iff Filter.hasBasis_cocompact).2 fun s hs => ?_
  have hbox : IsCompact ((Set.univ : Set K) ×ˢ ((fun p => p.1.2) '' s)) :=
    isCompact_univ.prod (hs.image (continuous_snd.comp continuous_subtype_val))
  have he := (ThomBundle.isClosed_bundle ξ (pair zeroLevel V₁) W).isClosedEmbedding_subtypeVal
  exact ⟨toRangeBundle ξ W ⁻¹' s, (he.isCompact_preimage hbox).of_isClosed_subset
    (hs.isClosed.preimage hc) fun z hz => ⟨Set.mem_univ _, _, hz, rfl⟩, fun z hz => hz⟩

omit [CompactSpace K] [T2Space K] in
/-- The span of the levels `(ξ(k) ∘ i₂) V₁` lies in every such bound. -/
theorem map_restrictSecond_le_bound {V : allLevels U} {W : allLevels U}
    (hW : ∀ k, (mapIsometry (ξ k).toLinearIsometry (pair V V₁)).1 ≤ W.1) (k : K) :
    (mapIsometry (ξ k).restrictSecond.toLinearIsometry V₁).1 ≤ W.1 :=
  (map_restrictSecond_le (ξ k) V V₁).trans (hW k)

/-- The forced values, spread over the Thom space: `((k, w), v) ↦ (ξ(k) ∘ i₂) y(k) + ξ(k)(v, 0) + w`
is continuous. -/
theorem continuous_leftValue (V : allLevels U) {W : allLevels U}
    (hW : ∀ k, (mapIsometry (ξ k).toLinearIsometry (pair V V₁)).1 ≤ W.1) :
    Continuous fun p : OnePoint ↥V.1 × OnePoint (Bundle ξ (pair V V₁) W) =>
      p.1.elim (R.A.obj.base W) fun v => p.2.elim (R.A.obj.base W) fun z =>
        R.A.obj.structureMap _ W (hW z.1.1)
          (leftValue R (ξ z.1.1) (y z.1.1) V v, OnePoint.some ⟨z.1.2, z.1.2.2, z.2⟩) := by
  have hK : IsCompact (Set.range fun k => (ξ k).restrictSecond) :=
    isCompact_range (continuous_restrictSecond.comp ξ.continuous)
  have hle : ∀ t ∈ Set.range (fun k => (ξ k).restrictSecond),
      (mapIsometry t.toLinearIsometry V₁).1 ≤ W.1 := by
    rintro _ ⟨k, rfl⟩
    exact map_restrictSecond_le_bound ξ hW k
  let f : C(OnePoint (Bundle ξ (pair zeroLevel V₁) W) × K, R.A.obj.space W) :=
    ⟨_, (continuous_thom_act R _ hK V₁ W hle).comp
      (((continuous_map_toRangeBundle ξ W).comp continuous_fst).prodMk
        (y.continuous.comp continuous_snd))⟩
  have hg := continuous_graph f (R.A.obj.base W) (fun _ => rfl)
    ⟨fun z => z.1.1, continuous_fst.comp continuous_subtype_val⟩
  refine (hg.comp (OnePoint.join (shiftBundle ξ V hW)).continuous).congr fun p => ?_
  obtain ⟨q, z⟩ := p
  induction q using OnePoint.rec with
  | infty => rfl
  | coe v =>
    induction z using OnePoint.rec with
    | infty => rfl
    | coe z =>
      refine Eq.trans ?_ (R.A.obj.structureMap_trans _ _ _ (map_restrictSecond_le (ξ z.1.1) V V₁)
        (hW z.1.1) _ _ _).symm
      exact congrArg (fun c => R.A.obj.structureMap _ _
        (map_restrictSecond_le_bound ξ hW z.1.1)
        (LSpectrum.act R (ξ z.1.1).restrictSecond V₁ (y z.1.1), OnePoint.some c))
        (Subtype.ext (add_comm _ _))

/-- The forced values as maps on the Thom space. -/
def leftSection (V : allLevels U) : C(OnePoint ↥V.1,
    C(OnePoint (Bundle ξ (pair V V₁) (imageSpan ξ (pair V V₁))),
      R.A.obj.space (imageSpan ξ (pair V V₁)))) :=
  ContinuousMap.curry ⟨_, continuous_leftValue R ξ y V
    (ThomBundle.map_le_imageSpan ξ (pair V V₁))⟩

/-- The forced maps on the Thom space are based. -/
theorem leftSection_infty (V : allLevels U) (q : OnePoint ↥V.1) :
    leftSection R ξ y V q ∞ = R.A.obj.base _ := by
  induction q using OnePoint.rec <;> rfl

/-- The forced values as sections over `K`. -/
def leftLevel (V : allLevels U) :
    C(OnePoint ↥V.1, ThomSection.Level ξ R.A (pair V V₁)) :=
  ⟨fun q => ⟨leftSection R ξ y V q, leftSection_infty R ξ y V q⟩,
    (leftSection R ξ y V).continuous.subtype_mk _⟩

/-- The section of the base point is the base point. -/
theorem leftLevel_infty (V : allLevels U) :
    leftLevel R ξ y V ∞ = (slice (ThomSection.sections ξ R.A) V₁).obj.base V :=
  Subtype.ext (ContinuousMap.ext fun _ => rfl)

/-- The value at `k` of a forced section. -/
theorem evalLevel_leftLevel (V : allLevels U) (v : V.1) (k : K) :
    ThomSection.evalLevel ξ R.A (pair V V₁) k (leftLevel R ξ y V (OnePoint.some v)) =
      leftValue R (ξ k) (y k) V v := by
  refine (R.A.property _ _ (ThomBundle.map_le_imageSpan ξ (pair V V₁) k)).injective
    (Subtype.ext (ContinuousMap.ext fun w => ?_))
  refine (ThomSection.structureMap_evalLevel ξ R.A (pair V V₁) k _ w).trans ?_
  induction w using OnePoint.rec with
  | infty => exact (R.A.obj.structureMap_infty _ _ _ _).symm
  | coe w => rfl

/-- The forced values commute with structure maps. -/
theorem leftValue_structureMap (g : Iso2 U) (z : R.A.obj.space V₁) {V W : allLevels U}
    (h : V.1 ≤ W.1) (v : V.1) (a : ↥(W.1 ⊓ V.1ᗮ)) :
    leftValue R g z W ⟨v + a, add_mem (h v.2) a.2.1⟩ =
      ((Spectrum.pullback g.toLinearIsometry).obj R.A).obj.structureMap _ _
        (pair_mono h le_rfl) (leftValue R g z V v,
          OnePoint.some ⟨toLp 2 ![(a : U), 0], left_mem V₁ a⟩) := by
  refine Eq.trans ?_ (R.A.obj.structureMap_trans _ _ _ (map_restrictSecond_le g V V₁)
    (Submodule.map_mono (pair_mono h le_rfl)) _ ⟨_, left_vector_mem g v⟩ _).symm
  refine congrArg (fun c => R.A.obj.structureMap _ _ _
    (LSpectrum.act R g.restrictSecond V₁ z, OnePoint.some c)) (Subtype.ext ?_)
  change g (toLp 2 ![(v : U) + a, 0]) =
    g (toLp 2 ![(v : U), 0]) + g (toLp 2 ![(a : U), 0])
  rw [← map_add g.toLinearIsometry]
  congr 1
  ext i
  fin_cases i
  · rfl
  · exact (add_zero (0 : U)).symm

/-- The forced values form a map of the sphere into the slice of sections. -/
def leftFamily : SuspensionHom (∞ : OnePoint (EuclideanSpace ℝ (Fin 0)))
    (slice (ThomSection.sections ξ R.A) V₁).obj where
  map V := (leftLevel R ξ y V).comp (SphereLSpectrum.levelUnit V)
  map_infty V x := by
    induction x using OnePoint.rec <;> exact leftLevel_infty R ξ y V
  map_base V _ := leftLevel_infty R ξ y V
  map_structureMap V W h v a x := by
    induction x using OnePoint.rec with
    | infty =>
      refine (leftLevel_infty R ξ y W).trans (Eq.trans ?_
        (congrArg (fun c => (slice (ThomSection.sections ξ R.A) V₁).obj.structureMap V W h
          (c, OnePoint.some a)) (leftLevel_infty R ξ y V).symm))
      exact ((slice (ThomSection.sections ξ R.A) V₁).obj.structureMap_base V W h _).symm
    | coe x =>
      refine ThomSection.level_ext ξ R.A fun k => ?_
      refine (evalLevel_leftLevel R ξ y W _ k).trans ?_
      refine (leftValue_structureMap R (ξ k) (y k) h v a).trans ?_
      refine Eq.trans ?_ ((ThomSection.eval ξ R.A k).map_structureMap _ _
        (pair_mono h le_rfl) _).symm
      exact congrArg (fun c => ((Spectrum.pullback (ξ k).toLinearIsometry).obj R.A).obj.structureMap
        _ _ (pair_mono h le_rfl) (c, OnePoint.some ⟨toLp 2 ![(a : U), 0], left_mem V₁ a⟩))
        (evalLevel_leftLevel R ξ y V v k).symm

end FoundationalLemmas.SAlgebra
