/-
Morphisms of negative degree between the vanishing cycles of families of charts.
-/
import Canon.FurtherTheory.LagrangianFloer.PerverseSheaf
import Canon.Lemmas.FurtherTheory.LagrangianFloer.TrivialCover
import Canon.Lemmas.FurtherNotions.VanishingExt.NearbyEndomorphisms

/-!
# Vanishing cycles of families of charts

The vanishing cycles of a family of charts live on the critical points of a function `f`, with
coefficients in the local system of a double cover.  Near a point the cover has a section, so that
the coefficients are constant, and the vanishing cycles are the restriction of the cone of a
holomorphic function on an open subset of a complex vector space.  So they have no endomorphisms of
negative degree, as the cone has none.

## Main results

* `FurtherNotions.VanishingExt.nonempty_pullback_vanishingCycles_iso`: the coefficients are locally
  constant.
* `FurtherNotions.VanishingExt.hasNoHomBelow_vanishingCycles`: the vanishing cycles of a family of
  charts have no endomorphisms of negative degree.
-/

open CategoryTheory Limits TopologicalSpace Topology TopCat.Sheaf.Microlocal
open FurtherTheory.LagrangianFloer FarTopology.CochainSheaf FurtherNotions.PerverseDescent

noncomputable section

namespace FurtherNotions.VanishingExt

attribute [local instance] MicrolocalSheaf.pullback_preservesFiniteLimits
  MicrolocalSheaf.pullback_additive HasDerivedCategory.standard

variable (k : Type) [CommRing k]

section Cover

variable {B Q U : Type} [TopologicalSpace B] [TopologicalSpace Q] [TopologicalSpace U] {p : Q → B}
  (hp : IsDoubleCovering p) {G : C(U, B)} {s : C(U, Q)} (hs : ∀ u, p (s u) = G u)

/-- A section of a double cover over a map as a map of the trivial double cover. -/
def trivialCoverMap (s : C(U, Q)) : C(U × Bool, Q) :=
  ⟨fun y => if y.2 then s y.1 else hp.sheetSwap (s y.1), continuous_prod_of_discrete_right.2
    (Bool.forall_bool.2 ⟨hp.sheetSwap.continuous.comp s.continuous, s.continuous⟩)⟩

include hs in
/-- The map of covers lies over the map of the bases. -/
theorem apply_trivialCoverMap (y : U × Bool) : p (trivialCoverMap hp s y) = G y.1 := by
  obtain ⟨u, _ | _⟩ := y
  exacts [(hp.apply_otherPoint _).trans (hs u), hs u]

include hs in
/-- **Vanishing cycles with coefficients in a local system are locally those with constant
coefficients**: along an open embedding over which the double cover has a section. -/
theorem nonempty_pullback_vanishingCycles_iso (hG : IsOpenEmbedding G) {f : B → ℂ} {f' : U → ℂ}
    (hf : ∀ u, f' u = f (G u)) {P P' : TopCat.{0}} {i : P ⟶ TopCat.of B} {i' : P' ⟶ TopCat.of U}
    {j : P' ⟶ P} (h : j ≫ i = i' ≫ TopCat.ofHom G) :
    Nonempty ((derivedPullback k j).obj (DerivedCategory.Q.obj
        ((vanishingCycleFunctor k (U := TopCat.of B) f i).obj (localSystem k hp))) ≅
      DerivedCategory.Q.obj ((vanishingCycleFunctor k (U := TopCat.of U) f' i').obj
        (unitComplex k (TopCat.of U)))) := by
  let m := trivialCoverMap hp s
  have hm' (y z : U × Bool) (e : y.1 = z.1) (h : m y = m z) : y = z := by
    obtain ⟨u, a⟩ := y
    obtain ⟨v, b⟩ := z
    obtain rfl : u = v := e
    cases a <;> cases b
    · rfl
    · exact (hp.otherPoint_ne _ h).elim
    · exact (hp.otherPoint_ne _ h.symm).elim
    · rfl
  let l := localSystemMap k hp (isDoubleCovering_fst U) G m (apply_trivialCoverMap hp hs) hm'
  let t := trivialLocalSystemIso k (isDoubleCovering_fst U) (s := ⟨fun u => (u, true), by fun_prop⟩)
    fun _ => rfl
  let c := l ≫ (directImageFunctor k (TopCat.ofHom G)).map t.inv
  have hl : IsIso (((imageAdjunction k (TopCat.ofHom G)).homEquiv _ _).symm l) :=
    isIso_adjunct_localSystemMap ..
  have hc : IsIso (((imageAdjunction k (TopCat.ofHom G)).homEquiv _ _).symm c) := by
    rw [Adjunction.homEquiv_naturality_right_symm]
    infer_instance
  have := quasiIso_vanishingCyclesMap hf h hG c inferInstance
  let e := asIso (DerivedCategory.Q.map (vanishingCyclesMap k h (exp_coverLog hf) c))
  exact ⟨(TopCat.Sheaf.pullback (ModuleCat.{0} k) j).mapDerivedCategoryFactors.app _ ≪≫ e⟩

include hs in
/-- **Vanishing of morphisms between vanishing cycles on a closed set `X`** near a point, from an
open embedding `G` over which the double cover has a section. -/
theorem exists_forall_hasNoHomBelow (hG : IsOpenEmbedding G) {f : B → ℂ} {X : Set B}
    (hX : IsClosed X) (h0 : ∀ x ∈ X, f x = 0) {f' : TopCat.of U → ℂ} (hf : ∀ u, f' u = f (G u))
    (hf' : Continuous f') (hz : ∀ u, f' u = 0 → G u ∉ X → IsZero ((derivedStalk k u).obj
      (DerivedCategory.Q.obj (coverCone k f')))) {a : ℤ}
    (H : ∀ W, HasNoHomBelow a ((derivedCut k W).obj (zeroCone k hf')) (zeroCone k hf')) {u : U}
    (hx : G u ∈ X) :
    let K : SheafDerived k (TopCat.of X) := DerivedCategory.Q.obj
      ((vanishingCycleFunctor k (U := TopCat.of B) f
        (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩)).obj (localSystem k hp))
    ∃ V : Opens (TopCat.of X), ⟨G u, hx⟩ ∈ V ∧
      ∀ W ≤ V, HasNoHomBelow a ((derivedCut k W).obj K) K := by
  intro K
  let C : Closeds (TopCat.of U) := ⟨G ⁻¹' X, hX.preimage G.continuous⟩
  let j : TopCat.of (C : Set (TopCat.of U)) ⟶ TopCat.of X :=
    restrictMap G (X' := G ⁻¹' X) (X := X) fun _ h => h
  have hj : IsOpenEmbedding j := hG.restrictPreimage X
  obtain ⟨e⟩ := nonempty_pullback_vanishingCycles_iso k hp hs hG hf
    (i := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩) (i' := closedIncl C) (j := j) rfl
  refine ⟨⟨Set.range j, hj.isOpen_range⟩, ⟨⟨u, hx⟩, rfl⟩, fun W' hW' m hm =>
    eq_zero_of_pullback hj hW' ?_⟩
  obtain ⟨t, ht, htW⟩ := isOpen_induced_iff.1 ((Opens.map j).obj W').isOpen
  have h := hasNoHomBelow_vanishingCycleFunctor (C := C) (fun u hu => (hf u).trans (h0 _ hu)) hz
    (H ⟨t, ht⟩)
  rw [show (Opens.map (closedIncl C)).obj ⟨t, ht⟩ = (Opens.map j).obj W' from Opens.ext htW] at h
  exact ((h.of_iso_target e.symm).of_iso_source ((derivedCut k _).mapIso e.symm)) m hm

end Cover

/-- The cone has no stalks at regular zeros. -/
theorem isZero_stalk_coverCone_of_fderiv_ne_zero {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] {U : Opens E} {f : E → ℂ} (hf : AnalyticOnNhd ℂ f U)
    (x : TopCat.of U) (h0 : f x.1 = 0) (hx : fderiv ℂ f x.1 ≠ 0) : IsZero ((derivedStalk k x).obj
      (DerivedCategory.Q.obj (coverCone k (U := TopCat.of U) fun u => f u.1))) := by
  let := NormedSpace.restrictScalars ℝ ℂ E
  have hs := (hf x.1 x.2).hasStrictFDerivAt
  let ψ := hs.implicitToOpenPartialHomeomorph _ _ (LinearMap.range_eq_top.2
    (LinearMap.surjective fun h => hx (ContinuousLinearMap.ext fun v => LinearMap.congr_fun h v)))
  let φ := U.openPartialHomeomorphSubtypeCoe ⟨x⟩
  exact isZero_stalk_coverCone k (U := TopCat.of U) hf.continuousOn.domRestrict
    (fun x => ⟨U.openPartialHomeomorphSubtypeCoe ⟨x⟩, trivial⟩)
    (exists_contractible_logarithms (e := φ.trans ψ)
      ⟨trivial, hs.mem_implicitToOpenPartialHomeomorph_source _⟩ h0 fun u hu => rfl)

section Family

variable {n d : ℕ} {L : LagrangianPair n} (F : LZeroChartFamily L d)

/-- The vanishing of negative morphisms near a critical point. -/
theorem exists_hasNoHomBelow_vanishingCycles (z : TopCat.of F.critical) :
    let K : SheafDerived k (TopCat.of F.critical) := DerivedCategory.Q.obj
      (vanishingCycles k F.potentialMap F.isDoubleCovering F.potentialMap_eq_zero)
    ∃ O : Opens (TopCat.of F.critical), z ∈ O ∧
      ∀ W ≤ O, HasNoHomBelow 0 ((derivedCut k W).obj K) K := by
  obtain ⟨V, s, hz, hs⟩ := exists_localSection F.isDoubleCovering z.1
  let U : Opens (Coord d × Coord n) :=
    ⟨Subtype.val '' (V : Set F.base), F.base.isOpen.isOpenMap_subtype_val _ V.isOpen⟩
  have hU (u : U) : ∃ h : u.1 ∈ F.base, (⟨u, h⟩ : F.base) ∈ V := by
    obtain ⟨_, x, hx, rfl⟩ := u
    exact ⟨x.2, hx⟩
  let G : C(U, F.base) := ⟨fun u => ⟨u, (hU u).1⟩, continuous_subtype_val.subtype_mk _⟩
  have hG : IsOpenEmbedding G :=
    .of_comp _ F.base.isOpen.isOpenEmbedding_subtypeVal U.isOpen.isOpenEmbedding_subtypeVal
  have hf : AnalyticOnNhd ℂ F.potential U := fun x hx => F.analyticOn_potential x (hU ⟨x, hx⟩).1
  have hX : IsClosed F.critical :=
    isClosed_singleton.preimage F.continuousOn_differential.domRestrict
  refine exists_forall_hasNoHomBelow k F.isDoubleCovering
    (s := ⟨fun u => (s ⟨G u, (hU u).2⟩).1, continuous_subtype_val.comp
      (s.continuous.comp (G.continuous.subtype_mk _))⟩) (fun u => congrArg Subtype.val (hs _))
    hG hX F.potentialMap_eq_zero (fun _ => rfl) hf.continuousOn.domRestrict (fun u h0 hu => ?_)
    (hasNoHomBelow_zeroCone_self k _ hf) (u := ⟨z.1.1, z.1, hz, rfl⟩) z.2
  refine isZero_stalk_coverCone_of_fderiv_ne_zero k hf u h0 fun h => hu (funext fun i => ?_)
  rw [F.differential_potential (G u).2]
  exact congr($h (0, Pi.single i 1))

/-- **The vanishing cycles of a family of charts have no endomorphisms of negative degree**, over
every open subset. -/
theorem hasNoHomBelow_vanishingCycles (W : Opens (TopCat.of F.critical)) :
    HasNoHomBelow 0 ((derivedCut k W).obj (DerivedCategory.Q.obj (F.vanishingCycles k)))
      (DerivedCategory.Q.obj (F.vanishingCycles k)) := by
  let K : SheafDerived k (TopCat.of F.critical) := DerivedCategory.Q.obj
    (vanishingCycles k F.potentialMap F.isDoubleCovering F.potentialMap_eq_zero)
  have : SecondCountableTopology (TopCat.of F.critical) :=
    inferInstanceAs (SecondCountableTopology F.critical)
  have hK : HasNoHomBelow 0 ((derivedCut k W).obj K) K := fun m hm =>
    eq_zero_of_forall_neg (fun z _ => exists_hasNoHomBelow_vanishingCycles k F z) hm
  let c : DerivedCategory.Q.obj (F.vanishingCycles k) ≅ K⟦(n : ℤ) - 1⟧ :=
    (DerivedCategory.Q.commShiftIso _).app _
  have h : HasNoHomBelow 0 (((derivedCut k W).obj K)⟦(n : ℤ) - 1⟧) (K⟦(n : ℤ) - 1⟧) :=
    .shift_source (.shift_target (hK.mono (by lia)))
  exact (h.of_iso_target c.symm).of_iso_source
    ((((derivedCut k W).commShiftIso _).app K).symm ≪≫ (derivedCut k W).mapIso c.symm)

end Family

end FurtherNotions.VanishingExt

end
