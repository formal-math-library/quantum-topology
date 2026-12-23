/-
Morphisms of negative degree from the nearby cycles of a holomorphic function to themselves.
-/
import Canon.Lemmas.FurtherNotions.PerverseDescent.ManifoldBound
import Canon.Lemmas.FurtherNotions.VanishingExt.ConeVanishing
import Canon.Lemmas.FurtherNotions.VanishingExt.FibreClasses
import Canon.Lemmas.FurtherNotions.VanishingExt.HessianVanishing
import Canon.Lemmas.FurtherNotions.VanishingExt.KernelConstant
import Canon.Lemmas.FurtherNotions.VanishingExt.NearbyTube
import Canon.Lemmas.TopManifold.NhdsChart

/-!
# Endomorphisms of negative degree of nearby cycles

The nearby cycles of a holomorphic function on its zeros have no endomorphisms of negative degree,
and neither has the cone of the constants in them.

## Main results

* `FurtherNotions.VanishingExt.isGE_coverImage`, `FurtherNotions.VanishingExt.isLE_coverImage`: the nearby
  cycles are bounded.
* `FurtherNotions.VanishingExt.hasNoHomBelow_zeroImage`: morphisms from nearby cycles vanish if those
  from the direct images of the fibres of tubes do.
* `FurtherNotions.VanishingExt.hasNoHomBelow_zeroImage_unit`: morphisms from nearby cycles to the
  constants.
* `FurtherNotions.VanishingExt.hasNoHomBelow_zeroImage_self`: endomorphisms of nearby cycles.
* `FurtherNotions.VanishingExt.hasNoHomBelow_zeroCone_self`: endomorphisms of the cone of the constants.
-/

universe w

open CategoryTheory Limits TopologicalSpace Topology Metric Module TopCat.SheafComplex
open TopCat.Sheaf.Microlocal FurtherTheory.LagrangianFloer FarTopology.CochainSheaf
open FurtherNotions.PerverseDescent

noncomputable section

namespace FurtherNotions.VanishingExt

/-! ### Nearby cycles are bounded

The cover by logarithms of a function on a manifold is a manifold of the same dimension.  So the
derived direct image of the constants from it has no cohomology above this dimension, up to one. -/

section Bounds

variable {k : Type} [CommRing k]

/-- The cochains of the fibres of a map from a manifold have no cohomology above its dimension. -/
theorem exactAt_directImage_cochainComplex {X Y : TopCat.{0}} (g : Y ⟶ X) [T2Space Y]
    (hY : ∀ V : Opens Y, ParacompactSpace V) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (h : ∀ y : Y, ∃ e : OpenPartialHomeomorph Y E, y ∈ e.source) {i : ℤ}
    (hi : (finrank ℝ E : ℤ) + 1 < i) :
    ((directImageFunctor k g).obj (cochainComplex k Y)).ExactAt i := by
  rw [HomologicalComplex.exactAt_iff, TopCat.Sheaf.exact_iff_stalkFunctor_map_exact]
  intro x
  refine (HomologicalComplex.exactAt_iff_isZero_homology (fibreGerms k g x) i).2 ?_
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ i)
  refine @ModuleCat.isZero_of_subsingleton k _ _ (subsingleton_of_forall_eq 0 fun a => ?_)
  obtain ⟨V, hV, c, rfl⟩ := exists_classGerm_eq hY a
  have := subsingleton_singularCohomologyB (X := (Opens.map g).obj V) (n := finrank ℝ E) (R := k)
    (A := k) (fun y => by
      obtain ⟨e, he⟩ := h y
      exact TopManifold.exists_isOpen_homeomorph_euclideanSpace_iff.2
        ⟨(e.subtypeRestr ⟨y⟩).transHomeomorph toEuclidean.toHomeomorph, by simpa using he⟩)
    (by omega : finrank ℝ E + 1 < n)
  rw [Subsingleton.elim c 0, map_zero]

variable [∀ X : TopCat.{0}, HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{0} k) X)]
  {U : TopCat.{0}} {f : U → ℂ} [T2Space (expCover f)]
  (hX : ∀ V : Opens (expCover f), ParacompactSpace V)
  (hc : ∀ (y : expCover f) (V : Opens (expCover f)), y ∈ V →
    ∃ W : Opens (expCover f), W ≤ V ∧ y ∈ W ∧ ContractibleSpace W)
include hX hc

/-- The direct image of the constants from the cover by logarithms is bounded below. -/
theorem isGE_coverImage : (DerivedCategory.Q.obj (coverImage k f)).IsGE 0 := by
  have : (coverCochains k f).IsStrictlyGE 0 := (CochainComplex.isStrictlyGE_iff _ _).2 fun i hi =>
    (TopCat.Sheaf.pushforward (ModuleCat.{0} k) (expProjection f)).map_isZero
      (isZero_cochainComplex_X k _ hi)
  let e : DerivedCategory.Q.obj (coverCochains k f) ≅ DerivedCategory.Q.obj (coverImage k f) :=
    coverImageIso (constantCycles k f hX hc)
  exact DerivedCategory.TStructure.t.isGE_of_iso e 0

/-- It is bounded above if the base has charts in a vector space. -/
theorem isLE_coverImage {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (h : ∀ y : expCover f, ∃ e : OpenPartialHomeomorph (expCover f) E,
      y ∈ e.source) : (DerivedCategory.Q.obj (coverImage k f)).IsLE (finrank ℝ E + 1) := by
  have : (coverCochains k f).IsLE (finrank ℝ E + 1) := (CochainComplex.isLE_iff _ _).2 fun i hi =>
    exactAt_directImage_cochainComplex (expProjection f) hX h hi
  let e : DerivedCategory.Q.obj (coverCochains k f) ≅ DerivedCategory.Q.obj (coverImage k f) :=
    coverImageIso (constantCycles k f hX hc)
  exact DerivedCategory.TStructure.t.isLE_of_iso e _

end Bounds

attribute [local instance] MicrolocalSheaf.pullback_preservesFiniteLimits
  MicrolocalSheaf.pullback_additive HasDerivedCategory.standard

/-! ### Morphisms from nearby cycles

On a small ball about a zero of a holomorphic function the nearby cycles on the zeros are the
derived direct image of the constant sheaf of the fibre of a tube.  So their morphisms of negative
degree vanish if those of the direct image do, near the centre of every tube. -/

section Link

variable (k : Type) [CommRing k] {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {f : E → ℂ} {U : Opens E} (hf : Continuous (X := TopCat.of U) fun u => f u.1)

/-- The nearby cycles of a function on its zeros, as an object on the whole space. -/
abbrev zeroImage : SheafDerived k (TopCat.of U) :=
  (derivedClosedCut k (zeroSet hf)).obj
    (DerivedCategory.Q.obj (coverImage k (U := TopCat.of U) fun u => f u.1))

namespace Tube

variable [CompleteSpace E] {x : E} {T : Tube f x} {η ρ : ℝ}

variable (T η ρ) in
/-- The direct image of the constant sheaf of the fibre. -/
abbrev fibreImage : DPlus k (TopCat.of (ball x ρ)) :=
  (directImagePlus k (T.collapse η ρ)).obj (constantPlus k (TopCat.of (T.fibre η ρ)))

/-- The inclusion of a ball in an open subset. -/
def ballIncl (h : ball x ρ ⊆ U) : TopCat.of (ball x ρ) ⟶ TopCat.of U :=
  TopCat.ofHom ⟨fun b => ⟨b.1, h b.2⟩, continuous_subtype_val.subtype_mk _⟩

/-- **Nearby cycles on a ball** are the direct image of the constant sheaf of a fibre. -/
theorem nonempty_zeroImage_iso (hη : 0 < η) (hρ : ρ + 2 * T.reach η ≤ T.r)
    (hd : ∀ b ∈ ball x T.r, f b ≠ 0 → AnalyticAt ℂ f b ∧ fderiv ℂ f b ≠ 0)
    (hU : ball x T.r ⊆ U) (h : ball x ρ ⊆ U) :
    Nonempty ((derivedPullback k (ballIncl h)).obj (zeroImage k hf) ≅
      DerivedCategory.Plus.ι.obj (T.fibreImage k η ρ)) := by
  let C : Closeds (TopCat.of (ball x ρ)) := zeroSet (hf.comp (ballIncl h).hom.continuous)
  refine nonempty_iso_of_closedIncl C
    ((hasStalksIn_derivedClosedCut (zeroSet hf) _).derivedPullback (ballIncl h))
    (hasStalksIn_directImagePlus (T.collapse η ρ) C (fun a => map_limit a.2.1) _) ?_
  let i : TopCat.of (C : Set (TopCat.of (ball x ρ))) ⟶ TopCat.of U := closedIncl C ≫ ballIncl h
  have : IsIso ((derivedPullback k i).map ((derivedClosedCutMap k (zeroSet hf)).app
      (DerivedCategory.Q.obj (coverImage k (U := TopCat.of U) fun u => f u.1)))) :=
    (isIso_derivedPullback_map_iff _).2 fun p =>
      isIso_stalk_derivedClosedCutMap (zeroSet hf) (x := i p) p.2 _
  exact (derivedPullbackCompIso (closedIncl C) (ballIncl h)).app _ ≪≫
    (asIso ((derivedPullback k i).map ((derivedClosedCutMap k (zeroSet hf)).app
      (DerivedCategory.Q.obj (coverImage k (U := TopCat.of U) fun u => f u.1))))).symm ≪≫
    (TopCat.Sheaf.pullback (ModuleCat.{0} k) i).mapDerivedCategoryFactors.app _ ≪≫
    T.nearbyFibreIso k hη hρ hd hU U.isOpen (continuousOn_iff_continuous_domRestrict.2 hf) i
      (closedIncl C) (fun p => rfl) (fun p => p.2)

omit [NormedSpace ℂ E] [CompleteSpace E] in
/-- The ball is an open subspace. -/
theorem isOpenEmbedding_ballIncl (h : ball x ρ ⊆ U) : IsOpenEmbedding (ballIncl h) :=
  .of_comp _ U.isOpen.isOpenEmbedding_subtypeVal isOpen_ball.isOpenEmbedding_subtypeVal

end Tube

/-- **Small tubes.** A holomorphic function has a tube about its zeros in every neighbourhood of a
zero, without critical points off the zeros. -/
theorem exists_tube_subset [FiniteDimensional ℂ E] {x : E} (hf : AnalyticAt ℂ f x) (h0 : f x = 0)
    {V : Set E} (hV : V ∈ 𝓝 x) : ∃ T : Tube f x, ball x T.r ⊆ V ∧
      ∀ b ∈ ball x T.r, f b ≠ 0 → AnalyticAt ℂ f b ∧ fderiv ℂ f b ≠ 0 := by
  obtain ⟨θ, -, -, h⟩ := VanishingCycles.exists_eventually_rpow_le hf h0
  obtain ⟨T, hT⟩ := exists_tube_of_analyticAt hf h0
    (Filter.inter_mem hV (hf.eventually_analyticAt.and h))
  refine ⟨T, fun b hb => (hT hb).1, fun b hb hfb => ⟨(hT hb).2.1, fun hd => ?_⟩⟩
  have := (hT hb).2.2
  rw [hd, norm_zero] at this
  exact this.not_gt (Real.rpow_pos_of_pos (norm_pos_iff.2 hfb) θ)

section Vanishing

variable [FiniteDimensional ℂ E]

/-- Nearby cycles on the zeros are bounded. -/
theorem isGE_and_isLE_zeroImage :
    (zeroImage k hf).IsGE 0 ∧ (zeroImage k hf).IsLE (Module.finrank ℝ E + 1) := by
  have : MetrizableSpace (expCover (U := TopCat.of U) fun u => f u.1) :=
    inferInstanceAs (MetrizableSpace {p : U × ℂ // Complex.exp p.2 = f p.1})
  have hU := exists_chart_expCover (E := E) hf fun b =>
    ⟨U.openPartialHomeomorphSubtypeCoe ⟨b⟩, trivial⟩
  have := isGE_coverImage (k := k) paracompactSpace_opens (exists_contractible_opens_le hU)
  have := isLE_coverImage (k := k) paracompactSpace_opens (exists_contractible_opens_le hU) hU
  exact ⟨isGE_derivedClosedCut _ _ _, isLE_derivedClosedCut _ _ _⟩

/-- **Morphisms of negative degree from nearby cycles** vanish over every open subset if the
morphisms from the direct image of the constant sheaf of a fibre vanish near the centre of each
tube. -/
theorem hasNoHomBelow_zeroImage (hfa : AnalyticOnNhd ℂ f U) {L : SheafDerived k (TopCat.of U)}
    (b : ℤ) [L.IsGE b]
    (H : ∀ (x : E) (T : Tube f x), ball x T.r ⊆ U →
      (∀ b ∈ ball x T.r, f b ≠ 0 → AnalyticAt ℂ f b ∧ fderiv ℂ f b ≠ 0) →
      ∃ (η ρ : ℝ) (h : ball x ρ ⊆ U) (M : DPlus k (TopCat.of (ball x ρ)))
        (W' : Opens (TopCat.of (ball x ρ))), 0 < η ∧ ρ + 2 * T.reach η ≤ T.r ∧
        x ∈ Subtype.val '' (W' : Set (ball x ρ)) ∧
        Nonempty ((derivedPullback k (Tube.ballIncl h)).obj L ≅ DerivedCategory.Plus.ι.obj M) ∧
        ∀ n : ℤ, n < 0 → Kills ((cutOpenPlusMap k W').app (T.fibreImage k η ρ)) (M⟦n⟧))
    (W : Opens (TopCat.of U)) :
    HasNoHomBelow 0 ((derivedCut k W).obj (zeroImage k hf)) L := by
  have := (isGE_and_isLE_zeroImage k hf).2
  refine hasNoHomBelow_of_openEmbedding (Module.finrank ℝ E + 1) b (fun V x hx => ?_) W
  by_cases h0 : f x.1 = 0
  · obtain ⟨T, hT, hd⟩ := exists_tube_subset (hfa x.1 x.2) h0
      ((U.isOpen.isOpenMap_subtype_val _ V.isOpen).mem_nhds ⟨x, hx, rfl⟩)
    have hTU : ball x.1 T.r ⊆ U := fun b hb => by
      obtain ⟨c, -, rfl⟩ := hT hb
      exact c.2
    obtain ⟨η, ρ, h, M, W', hη, hρ, ⟨y, hy, hyx⟩, ⟨e'⟩, hK⟩ := H x.1 T hTU hd
    obtain ⟨e⟩ := T.nonempty_zeroImage_iso k hf hη hρ hd hTU h
    refine ⟨_, Tube.ballIncl h, Tube.isOpenEmbedding_ballIncl h, W', ?_, ⟨y, hy, Subtype.ext hyx⟩,
      fun n hn t => derivedCutMap_comp_eq_zero e e' (hK n hn) t⟩
    rintro _ ⟨b, rfl⟩
    obtain ⟨c, hc, hcb⟩ := hT (ball_subset_ball (by linarith [T.reach_nonneg η hη]) b.2)
    exact (Subtype.ext hcb : c = Tube.ballIncl h b) ▸ hc
  · let V' : Opens (TopCat.of U) := V ⊓ ⟨{u | f u.1 ≠ 0}, isOpen_ne_fun hf continuous_const⟩
    have hz : IsZero ((derivedPullback k V'.inclusion').obj (zeroImage k hf)) :=
      (isZero_iff_derivedStalk _).2 fun b =>
        (hasStalksIn_derivedClosedCut (zeroSet hf) _).derivedPullback V'.inclusion' b b.2.2
    refine ⟨(Opens.toTopCat _).obj V', V'.inclusion', V'.isOpenEmbedding, ⊤, ?_,
      ⟨(⟨x, hx, h0⟩ : V'), trivial, rfl⟩, fun n _ t => ?_⟩
    · rintro _ ⟨b, rfl⟩
      exact b.2.1
    · exact (congrArg _ (hz.eq_of_src t 0)).trans comp_zero

end Vanishing

end Link

/-! ### Morphisms to the constants

The fibre of a tube has a product neighbourhood with a disc and its collapse is proper.  So there
are no morphisms of degree less than two from the direct image of its constant sheaf to the
constants, and none of degree less than one from the nearby cycles on the zeros to the constants. -/

namespace Tube

variable {E : Type} [NormedAddCommGroup E] {f : E → ℂ} {x : E} {T : Tube f x} {η ρ : ℝ}

/-- The fibre of a tube is the core of a product neighbourhood. -/
theorem exists_isOpenEmbedding_prod [CompleteSpace E] (hη : 0 < η) (hρ : ρ + T.reach η ≤ T.r) :
    ∃ e : ℂ × T.fibre η ρ → E, IsOpenEmbedding e ∧ ∀ a, e (0, a) = a := by
  obtain ⟨ε, hε, h⟩ := exists_isOpenEmbedding_point hη hρ
  let g := OpenPartialHomeomorph.univBall (0 : ℂ) ε
  have hg (w : ℂ) : g w ∈ ball (0 : ℂ) ε := by
    rw [← OpenPartialHomeomorph.univBall_target (0 : ℂ) hε]
    exact g.map_source (by simp [g])
  have hg' : IsOpenEmbedding fun w => (⟨g w, hg w⟩ : ball (0 : ℂ) ε) :=
    .of_comp _ isOpen_ball.isOpenEmbedding_subtypeVal (g.isOpenEmbedding (by simp [g]))
  refine ⟨_, h.comp (hg'.prodMap .id), fun a => ?_⟩
  simp [g, point, T.stretch_zero, T.turn_zero]

section Proper

variable [NormedSpace ℂ E] [FiniteDimensional ℂ E]

/-- The collapse of the fibre is a proper map to the ball. -/
theorem isProperMap_collapse (hη : 0 < η) (hρ : ρ + T.reach η ≤ T.r) :
    IsProperMap (T.collapse η ρ) := by
  have hρ' : ball x ρ ⊆ ball x T.r := ball_subset_ball (by linarith [T.reach_nonneg η hη])
  have hs : {b | b ∈ ball x ρ ∧ f b = 0} ⊆ ball x ρ := fun b hb => hb.1
  have hz : {b : ball x ρ | (b : E) ∈ {b | b ∈ ball x ρ ∧ f b = 0}} =
      (ball x ρ).domRestrict f ⁻¹' {0} := Set.ext fun b => and_iff_right b.2
  have hi : IsClosedEmbedding (Set.inclusion hs) := ⟨.inclusion hs, by
    rw [Set.range_inclusion, hz]
    exact isClosed_singleton.preimage (T.continuousOn.mono hρ').domRestrict⟩
  exact hi.isProperMap.comp (isProperMap_limit hη hρ)

variable (k : Type) [CommRing k]

/-- **Morphisms from the direct image of a fibre to the constants** vanish in degrees at most
one. -/
theorem hom_fibreImage_eq_zero (hη : 0 < η) (hρ : ρ + T.reach η ≤ T.r) {m : ℤ} (hm : m < 2)
    (φ : T.fibreImage k η ρ ⟶ (constantPlus k (TopCat.of (ball x ρ)))⟦m⟧) : φ = 0 := by
  obtain ⟨e, he, he0⟩ := exists_isOpenEmbedding_prod (T := T) hη hρ
  exact hom_directImage_constant_eq_zero (j := Subtype.val)
    isOpen_ball.isOpenEmbedding_subtypeVal he (isCompact_closedBall x T.r) (fun a => by
      rw [he0]
      exact ball_subset_closedBall (T.core_subset_ball a.2.1))
    (isProperMap_collapse hη hρ) (by simpa using hm) φ

end Proper

end Tube

section Unit

variable (k : Type) [CommRing k]

/-- The inverse image of the constants, in the derived category. -/
def pullbackUnitIso {X Y : TopCat.{0}} (g : Y ⟶ X) :
    (derivedPullback k g).obj (DerivedCategory.Q.obj (unitComplex k X)) ≅
      DerivedCategory.Plus.ι.obj (constantPlus k Y) :=
  (derivedPullback k g).mapIso
    ((DerivedCategory.singleFunctorIsoCompQ _ 0).app (unitSheaf k X)).symm ≪≫
      DerivedCategory.Plus.ι.mapIso (inverseImageConstantIso k g)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {f : E → ℂ} {U : Opens E} (hf : Continuous (X := TopCat.of U) fun u => f u.1)

/-- **Morphisms from nearby cycles on the zeros to the constants** vanish in degrees at most
zero. -/
theorem hasNoHomBelow_zeroImage_unit (hfa : AnalyticOnNhd ℂ f U) (W : Opens (TopCat.of U)) :
    HasNoHomBelow 1 ((derivedCut k W).obj (zeroImage k hf))
      (DerivedCategory.Q.obj (unitComplex k (TopCat.of U))) := by
  let L := DerivedCategory.Q.obj (unitComplex k (TopCat.of U))
  have : (L⟦(1 : ℤ)⟧).IsGE (-1) := DerivedCategory.TStructure.t.isGE_shift L 0 1 (-1)
  have h : HasNoHomBelow (1 + -1) ((derivedCut k W).obj (zeroImage k hf)) (L⟦(1 : ℤ)⟧) := by
    refine hasNoHomBelow_zeroImage k hf hfa (-1) (fun x T hT hd => ?_) W
    have hr := T.r_pos
    obtain ⟨η, hη, hηr⟩ := T.exists_reach_lt (show 0 < T.r / 4 by linarith)
    have h : ball x (T.r / 2) ⊆ U := (ball_subset_ball (by linarith)).trans hT
    let P := derivedPullback k (Tube.ballIncl h)
    refine ⟨η, T.r / 2, h, (constantPlus k _)⟦(1 : ℤ)⟧, ⊤, hη, by linarith,
      ⟨⟨x, mem_ball_self (by linarith)⟩, trivial, rfl⟩,
      ⟨(P.commShiftIso 1).app L ≪≫ (shiftFunctor _ 1).mapIso (pullbackUnitIso k _) ≪≫
        ((DerivedCategory.Plus.ι.commShiftIso (1 : ℤ)).app _).symm⟩, fun n hn φ => ?_⟩
    have h0 := T.hom_fibreImage_eq_zero k hη (by linarith [T.reach_nonneg η hη]) (by linarith)
      (φ ≫ (shiftFunctorAdd' _ 1 n (1 + n) rfl).inv.app
        (constantPlus k (TopCat.of (ball x (T.r / 2)))))
    rw [(Preadditive.IsIso.comp_right_eq_zero _ _).1 h0, comp_zero]
  exact h.shift_target.of_iso_target ((shiftFunctorCompIsoId _ (1 : ℤ) (-1) (by simp)).app L)

end Unit

/-! ### Endomorphisms

The endomorphisms of negative degree of the direct image of a fibre are classes on the product of
the fibre with itself, with support in the pairs of points with the same limit, and vanish. -/

variable (k : Type) [CommRing k] {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] {f : E → ℂ}

namespace Tube

variable {x : E} {T : Tube f x} {η ρ : ℝ}

/-- **Endomorphisms of negative degree of the direct image of a fibre** restrict to zero near every
point. -/
theorem exists_kills_fibreImage (hη : 0 < η) (hρ : ρ + T.reach η ≤ T.r)
    (hf : ∀ b ∈ ball x T.r, ContDiffAt ℂ 2 f b)
    (hdf : ∀ b ∈ ball x T.r, f b ≠ 0 → fderiv ℂ f b ≠ 0) (y : ball x ρ) :
    ∃ W : Opens (TopCat.of (ball x ρ)), y ∈ W ∧ ∀ m : ℤ, m < 0 →
      Kills ((cutOpenPlusMap k W).app (T.fibreImage k η ρ)) ((T.fibreImage k η ρ)⟦m⟧) := by
  let F := T.fibre η ρ
  let r := T.collapse η ρ
  -- a ball about `y` for a Hermitian norm, and the pairs of points whose limits lie in it
  let L : E ≃L[ℂ] EuclideanSpace ℂ (Fin (finrank ℂ E)) := .ofFinrankEq (by simp)
  obtain ⟨δ, hδ, hball⟩ : ∃ δ > 0, ∀ z, ‖L z - L y‖ ≤ δ → z ∈ ball x ρ := by
    obtain ⟨δ, hδ, h⟩ := nhds_basis_closedBall.mem_iff.1
      (L.symm.continuous.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds
        (show L.symm (L y) ∈ ball x ρ from (L.symm_apply_apply y.1).symm ▸ y.2)))
    exact ⟨δ, hδ, fun z hz => by simpa using h (mem_closedBall_iff_norm.2 hz)⟩
  have hr : Continuous fun a : F => T.limit a := continuous_subtype_val.comp r.hom.continuous
  have hLr : Continuous fun a : F => ‖L (T.limit a) - L y‖ :=
    ((L.continuous.comp hr).sub continuous_const).norm
  let W : Opens (TopCat.of (ball x ρ)) := ⟨{b | ‖L b - L y‖ < δ}, isOpen_lt
    ((L.continuous.comp continuous_subtype_val).sub continuous_const).norm continuous_const⟩
  let O : Opens (TopCat.of (F × F)) :=
    ⟨{p | ‖L (T.limit p.1) - L y‖ < δ ∧ ‖L (T.limit p.2) - L y‖ < δ},
      (isOpen_lt (hLr.comp continuous_fst) continuous_const).inter
        (isOpen_lt (hLr.comp continuous_snd) continuous_const)⟩
  -- the pairs of points with the same limit
  have hS : IsClosed {p : F × F | T.limit p.1 = T.limit p.2} :=
    isClosed_eq (hr.comp continuous_fst) (hr.comp continuous_snd)
  let S : Closeds (TopCat.of (F × F)) := ⟨_, hS⟩
  have hrS (z : F × F) : T.limit z.1 = T.limit z.2 ↔ r z.1 = r z.2 :=
    ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
  obtain ⟨e, he, he0⟩ := exists_isOpenEmbedding_prod (T := T) hη hρ
  refine ⟨W, by simpa [W] using hδ, fun m hm => kills_directImage_constant he
    (isCompact_closedBall x T.r) (fun a => ?_) (isProperMap_collapse hη hρ) m W (S := S) (O := O)
      hrS (fun z hz hz' => ⟨((hrS z).2 hz).symm ▸ hz', hz'⟩) fun φ => ?_⟩
  · rw [he0]
    exact ball_subset_closedBall (T.core_subset_ball a.2.1)
  let I := injectiveResolution (unitSheaf k (TopCat.of (F × F)))
  have := CochainComplex.isKInjective_of_injective I.cochainComplex 0
  refine hom_cut_constant_eq_zero (Ω := ⟨_, hS.isOpen_compl⟩) (fun _ => Iff.rfl) O I.ι'
    (fun c hc => ?_) φ
  obtain hE | hE := Nat.eq_zero_or_pos (finrank ℂ E)
  · have := finrank_zero_iff.1 hE
    have hF (a : F) : False := Complex.ofReal_ne_zero.2 hη.ne'
      (a.2.2.1.symm.trans ((congrArg f (Subsingleton.elim a.1 x)).trans T.map_center))
    exact ⟨0, map_zero _, eq_of_cover (Vs := fun a : Empty => a.elim) (fun a => a.elim)
      (fun (p : F × F) _ => (hF p.1).elim) fun a => a.elim⟩
  · have hfl (i : ℤ) : (I.cochainComplex.X i).IsFlasque := MicrolocalSheaf.isFlasque_of_injective _
    have hI (i : ℤ) (hi : i < 0) : IsZero (I.cochainComplex.X i) :=
      CochainComplex.isZero_of_isStrictlyGE _ 0 _ hi
    have hι : QuasiIso I.ι' := inferInstance
    refine isRelCoboundary_of_limit L (@hasConvexVanishing _ _ _ _ _ hfl hI (.of k k) I.ι' hι) hfl
      hI (Nat.sub_add_cancel hE) hf hdf hη hρ hδ hball (fun _ => Iff.rfl) (fun _ => Iff.rfl) ?_ hc
    rw [finrank_real_of_complex, finrank_real_of_complex, finrank_self]
    omega

end Tube

variable {U : Opens E} (hf : Continuous (X := TopCat.of U) fun u => f u.1)
  (hfa : AnalyticOnNhd ℂ f U) (W : Opens (TopCat.of U))
include hfa

/-- **The nearby cycles of a holomorphic function on its zeros have no endomorphisms of negative
degree**, over every open subset. -/
theorem hasNoHomBelow_zeroImage_self :
    HasNoHomBelow 0 ((derivedCut k W).obj (zeroImage k hf)) (zeroImage k hf) := by
  have := (isGE_and_isLE_zeroImage k hf).1
  refine hasNoHomBelow_zeroImage k hf hfa 0 (fun x T hT hd => ?_) W
  have hr := T.r_pos
  obtain ⟨η, hη, hηr⟩ := T.exists_reach_lt (show 0 < T.r / 4 by linarith)
  have h : ball x (T.r / 2) ⊆ U := (ball_subset_ball (by linarith)).trans hT
  obtain ⟨W', hx, hK⟩ := Tube.exists_kills_fibreImage k hη (ρ := T.r / 2)
    (by linarith [T.reach_nonneg η hη]) (fun b hb => (hfa b (hT hb)).contDiffAt)
    (fun b hb hb0 => (hd b hb hb0).2) ⟨x, mem_ball_self (by linarith)⟩
  exact ⟨η, T.r / 2, h, _, W', hη, by linarith, ⟨_, hx, rfl⟩,
    T.nonempty_zeroImage_iso k hf hη (by linarith) hd hT h, hK⟩

/-- **The cone of the constants in the nearby cycles of a holomorphic function has no endomorphisms
of negative degree on the zeros**, over every open subset. -/
theorem hasNoHomBelow_zeroCone_self :
    HasNoHomBelow 0 ((derivedCut k W).obj (zeroCone k hf)) (zeroCone k hf) :=
  hasNoHomBelow_zeroCone (U := TopCat.of U) (E := E) hf
    (fun x => ⟨U.openPartialHomeomorphSubtypeCoe ⟨x⟩, trivial⟩)
    (hasNoHomBelow_zeroImage_self k hf hfa W) (hasNoHomBelow_zeroImage_unit k hf hfa W)

end FurtherNotions.VanishingExt

end
