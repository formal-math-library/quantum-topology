/-
Lemmas only: the highest absolute degree of the homology of torsion generators for both basepoints.
-/
import Canon.Lemmas.ComparisonTheorems.HatHomology.Proofs.ReadDiagrams
import Canon.Lemmas.FurtherNotions.KnotFloer.NonVanishing
import Canon.Lemmas.FurtherNotions.KnotFloer.SourceGradings.Proofs.TopDegree

/-!
# The highest degree of torsion generators for both basepoints

A link with `m + 1` components in the three-sphere becomes a knot in the connected sum of `m` copies
of `S² × S¹`.  On an admissible diagram of this knot with basepoints `w` and `z` the generators in
the torsion structure have hat homology of highest absolute degree `m / 2` for either basepoint.

## Main results

* `FurtherNotions.KnotFloer.hasHat_iff_nontrivial`: the homology of a set of torsion generators.
* `FurtherNotions.KnotFloer.holdsForGenericPath_isGreatest_torsion`: the highest degrees.
-/

open Set Function HeegaardFloer FloerAnalysis FloerAnalysis.MOV FloerTheory.AbsoluteGrading
  FloerAnalysis.FlavourLevels FurtherTheory.FloerNaturality ComparisonTheorems.HatHomology
  FurtherNotions.LinkKnotFloer FurtherProofs.FloerNaturality FloerTheory.TorsionNonvanishing
open FloerAnalysis.AnalyticBridge (pointed)
open Finsupp (supported supportedPart supportedHomology)
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherNotions.KnotFloer

/-- **The hat homology of a set of torsion generators** in one degree, read at one regular path. -/
theorem hasHat_iff_nontrivial {δ : PointedDegree} (hδ : IsMoveDegree δ) {E : PointedDiagram}
    (hk : E.k = 1) (hE : E.IsAdmissible) {S : Set E.Generator} (hS : IsClassClosed E S)
    (ht : ∀ x ∈ S, IsTorsionAt E x) {A : AnalyticData E} {J : PlusPath E} (hJ : IsPlusRegular A J)
    {r : ℚ} : HasHat δ E S r ↔ Nontrivial (supportedHomology (E.hatDifferential J)
      (S ∩ {x | δ E x = r}) (S ∩ {x | δ E x = r + 1})) := by
  let m : Fin E.k := ⟨0, by omega⟩
  have : Subsingleton (Fin E.k) := by rw [hk]; infer_instance
  have := E.finite_generator
  have : Finite S := Subtype.finite
  have hSS : RespectsBlock (fun x y n => DiscLevels.count E.lower E.upper (E.w m) J x y n) S S :=
    fun x y n h => hS x y (nonempty_cls_of_count_ne_zero h)
  have hneg := fun x y n hn => DiscLevels.count_of_neg (α := E.lower) (β := E.upper) (z := E.w m)
    (J := J) x y (n := n) hn
  have hd := fun x y => MinusTriangle.levelCount_zero (a := range ∘ E.lower) (b := range ∘ E.upper)
    E.w m J x y
  have hmem : ∀ (v : S × Flavour.hat.levels →₀ ZMod 2) (r : ℚ),
      hatPart S v ∈ supported (ZMod 2) (ZMod 2) (S ∩ {x | δ E x = r}) ↔
        v ∈ supported (ZMod 2) (ZMod 2) {p | δ E p.1.1 = r} := fun v r => by
    simp only [Finsupp.mem_supported']
    refine ⟨fun h ⟨x, i, hi⟩ hx => ?_, fun h x hx => ?_⟩
    · obtain rfl : i = 0 := hi
      exact (hatPart_apply x).symm.trans (h x fun h => hx h.2)
    · by_cases hxS : x ∈ S
      · exact (hatPart_apply ⟨x, hxS⟩).trans (h (⟨x, hxS⟩, ⟨0, rfl⟩) fun h => hx ⟨hxS, h⟩)
      · exact hatPart_of_notMem hxS
  have hpart : ∀ v, supportedPart {p : S × Flavour.hat.levels | δ E p.1.1 = r}
      (levelDifferential (setCount E m J S) Flavour.hat.levels v) =
        levelDifferential (setCount E m J S) Flavour.hat.levels
          (supportedPart {p | δ E p.1.1 = r + 1} v) := fun v => by
    simpa using SignedKnotFloer.supportedPart_of_homogeneous
      (N := fun p : S × Flavour.hat.levels => δ E p.1.1) (N' := fun p : S × Flavour.hat.levels => δ E p.1.1) (c := -1)
      (by simpa [sub_eq_add_neg] using levelDifferential_mem_supported hδ hk ht m J) (r + 1) v
  constructor
  · intro h
    obtain ⟨v, hv, hv0, hvr⟩ := h A J hJ m
    refine ⟨⟨Submodule.Quotient.mk ⟨hatPart S v, LinearMap.mem_ker.2 ?_, (hmem v r).2 hv⟩, 0,
      fun h => hvr ?_⟩⟩
    · exact (map_hatPart hSS hneg hd v).trans ((congrArg _ hv0).trans (map_zero _))
    · obtain ⟨u, -, hu⟩ := (Finsupp.supportedHomology_mk_eq_zero _).1 h
      exact (hatPart_mem_range_iff hSS hneg hd).1 ⟨u, hu⟩
  · intro h
    obtain ⟨q, hq⟩ := exists_ne (0 : supportedHomology (E.hatDifferential J)
      (S ∩ {x | δ E x = r}) (S ∩ {x | δ E x = r + 1}))
    obtain ⟨⟨z, hz0, hz⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    obtain ⟨v, rfl⟩ := exists_hatPart_eq (S := S) (t := z) fun x hx =>
      ((Finsupp.mem_supported _ _).1 hz hx).1
    refine hasHat_of_hasCycle hδ hk ht hE hS hJ (m := m) ⟨v, (hmem v r).1 hz, ?_, ?_⟩
    · exact hatPart_injective ((map_hatPart hSS hneg hd v).symm.trans
        ((LinearMap.mem_ker.1 hz0).trans (map_zero _).symm))
    · rintro ⟨u, hu⟩
      have h₁ := (hmem _ (r + 1)).2 (Finsupp.supportedPart_mem {p | δ E p.1.1 = r + 1} u)
      refine hq ((Finsupp.supportedHomology_mk_eq_zero _).2 ⟨_, h₁, ?_⟩)
      refine (map_hatPart hSS hneg hd _).trans (congrArg _ ((hpart u).symm.trans ?_))
      rw [hu]
      exact Finsupp.supportedPart_eq_self ((hmem v r).1 hz)

section Pointed

variable {P : PointedDiagram} (hk : P.k = 1) {z : P.Surface}
  (hz : z ∈ offCurves (range ∘ P.lower) (range ∘ P.upper))

/-- When generators have one relative degree, they have one for a second basepoint that filters the
hat complex. -/
theorem isGradedSet_atPoint {S : Set P.Generator} (hF : BP.IsFiltered ⟨P, {z}⟩)
    (hg : IsGradedSet P S) : IsGradedSet (P.atPoint hk hz) S := by
  refine isGradedSet_of_joined (fun x hx k ⟨φ, μ, nz, hμ, hn, hk'⟩ => ?_) fun x hx y hy => ?_
  · obtain ⟨f, hf⟩ := exists_isDomain φ
    have : Subsingleton (Fin P.k) := by rw [hk]; infer_instance
    let m : Fin P.k := ⟨0, by omega⟩
    have h0 := hF.2 _ (P.isPeriodicDomain_sub_const hf (c := f (P.w m)) fun i =>
      congrArg (fun j => f (P.w j)) (Subsingleton.elim i m))
    rw [Finset.sum_singleton, sub_eq_zero, ← (hf _ hz _).1 (hn m)] at h0
    refine (hg.isTorsionAt hx) k ⟨φ, μ, nz, hμ, fun i => (hf _ (P.w_notMem i) _).2 ?_, hk'⟩
    rw [Subsingleton.elim i m, h0]
  · obtain ⟨_, ⟨φ, μ, _, hμ, _⟩, _⟩ := hg x hx y hy
    obtain ⟨f, hf⟩ := exists_isDomain φ
    exact ⟨_, φ, μ, fun _ => f z, hμ, fun _ => (hf _ hz _).2 rfl, rfl⟩

/-- The absolute degree of a generator depends only on the region of the basepoint. -/
theorem degree_atPoint_eq {δ : PointedDegree} (hδ : IsMoveDegree δ) {p : P.Surface}
    (hp : p ∈ offCurves (range ∘ P.lower) (range ∘ P.upper))
    (h : p ∈ connectedComponentIn (offCurves (range ∘ P.lower) (range ∘ P.upper)) z)
    (x : P.Generator) (ht : IsTorsionAt (P.atPoint hk hz) x) :
    δ (P.atPoint hk hp) x = δ (P.atPoint hk hz) x := by
  have : LocallyConnectedSpace P.Surface := ChartedSpace.locallyConnectedSpace ℂ P.Surface
  have hc := BP.PairData.isClosed_circleSet P
  have : Nonempty (Fin P.k) := ⟨⟨0, by omega⟩⟩
  obtain ⟨φ, hφ, hφW, -, hφi⟩ := Manifold.exists_diffeomorph_apply_eq_of_isPreconnected
    (I := 𝓘(ℝ, ℂ)) (hc.1.union hc.2).isOpen_compl.connectedComponentIn
    isPreconnected_connectedComponentIn (fun _ _ => BoundarylessManifold.isInteriorPoint)
    (mem_connectedComponentIn hz) h
  have hfix : ∀ x ∈ Manifold3.circleSet P.lower ∪ Manifold3.circleSet P.upper, φ x = x :=
    fun x hx => hφW x fun h' => connectedComponentIn_subset _ _ h' hx
  have he : (P.atPoint hk hz).IsPointedDiffeomorphism (P.atPoint hk hp) φ := by
    obtain ⟨Ψ, hΨ, h0, h1⟩ := hφi.exists_family
    refine ⟨?_, congrArg range (funext fun i => congrArg range (funext fun t => ?_)),
      congrArg range (funext fun i => congrArg range (funext fun t => ?_)), ?_⟩
    · have h := FarFloer.Signs.isOrientationPreservingOn_of_diffeotopy Ψ hΨ h0 1
      rwa [show (⇑(Ψ 1) : P.Surface → P.Surface) = φ from funext h1] at h
    · exact hfix _ (Or.inl (mem_iUnion.2 ⟨i, t, rfl⟩))
    · exact hfix _ (Or.inr (mem_iUnion.2 ⟨i, t, rfl⟩))
    · rw [range_const, range_const, image_singleton, hφ]
  obtain ⟨q, hq, hqx⟩ := x.2.2
  exact hδ.diffeomorphism (P.atPoint hk hz) (P.atPoint hk hp) φ hk he rfl x x q hqx.symm
    (hqx.symm.trans (congrArg _ (funext fun i =>
      (hfix _ (Or.inr (mem_iUnion.2 ⟨i, hq i⟩))).symm))) ht

end Pointed

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y} {m : ℕ} {K : Knot.Link (𝓡 3) Y 1}
  {L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (m + 1)}
  {δ : PointedDegree}

/-- **The highest degree on a stage.**  On every admissible stage the greatest absolute degree of
the hat homology of the generators of a torsion structure is `m / 2`. -/
theorem isGreatest_hasHat_of_isGradedSet (hδ : IsMoveDegree δ)
    (hK : IsKnotification o K (Manifold.sphereOrientation 3) L)
    {A : Stage ({ carrier := Y, orientation := o.toOther } : Canon.ClosedOrientedManifold 3)}
    (hs : IsSide A.side) (hA : A.diagram.IsAdmissible) {S : Set A.diagram.Generator}
    (hS : IsClassClosed A.diagram S) (hg : IsGradedSet A.diagram S) (hne : S.Nonempty) :
    IsGreatest {r | HasHat δ A.diagram S r} (m / 2) := by
  obtain ⟨t, ht, htop⟩ := exists_isGreatest_hasHat hδ hK
  obtain ⟨D, hD⟩ := exists_isDiagramOverStage A hs
  have hd : 0 < D.genus + 1 - 1 := by
    have := hD.genus_pos
    omega
  obtain ⟨φ, hφ, -⟩ := hD.exists_pointedDiffeomorphism hs hd
  have he := isPointedDiffeomorphism_symm hφ
  obtain ⟨x, hx⟩ := hne
  have hpart : S = part A.diagram x := Set.ext fun y =>
    ⟨fun hy => (hg x hx y hy).imp fun _ h => h.1, fun hy =>
      (hS x y ((mem_part_iff A.k_eq_one).1 hy)).1 hx⟩
  obtain ⟨G, hG, hGq⟩ := exists_generatorMap he (d_eq_of_equiv φ.toHomeomorph hφ.2.2.2)
  obtain ⟨q, hq⟩ := SymmetricProductSpace.mk_surjective x.1
  have := D.isDiagram.isPointed.isHeegaardSplitting.connectedSpace
  obtain ⟨s, hs, -⟩ := SpinClass.existsUnique_mem_spinGenerators D (G x)
  have himg := isImageSet_part A.k_eq_one _ he hq.symm (hGq x q hq.symm) hs
  rw [← hpart] at himg
  obtain rfl := (ht s).1 (Checks.TorsionGenerator.hasTorsionChernClass_of_isTorsionAt D hd hs
    fun k hk => hg.isTorsionAt hx k ((hG x x k).1 hk))
  have hP := INV.isAdmissible_of_areDiffeomorphic (z := ∅) (z' := ∅) ⟨_, he, image_empty _⟩ hA
  have key : ∀ r, HasHat δ A.diagram S r ↔ HasHat δ (pointed D hd) (D.spinGenerators s) r :=
    fun r => hasHat_iff_of_areDegreeKeptEquivalentOn hδ A.k_eq_one rfl
      (fun _ => hg.isTorsionAt) (fun _ => (hg.of_isPointedDiffeomorphism he himg).isTorsionAt)
      (areDegreeKeptEquivalentOn_of_isPointedDiffeomorphism hδ A.k_eq_one _ he hS
        (isClassClosed_spinGenerators hd s) (hasDomainAntichain_of_isAdmissible hA _)
        (hasDomainAntichain_of_isAdmissible hP _) himg hg)
  exact (ext key : {r | HasHat δ A.diagram S r} = _) ▸ htop D hd hP

/-- **The highest degrees of the torsion generators.**  On an admissible diagram of the knot of a
link with `m + 1` components the homologies modulo two of the torsion generators for the two
basepoints have greatest absolute degree `m / 2`, for generic paths. -/
theorem holdsForGenericPath_isGreatest_torsion {D : AnalyticDiagram o} (hd : 0 < D.genus + 1 - 1)
    (hδ : IsMoveDegree δ) (hK : IsKnotification o K (Manifold.sphereOrientation 3) L)
    (hA : D.IsAdmissible) {z : D.Surface}
    (hD : Manifold3.IsKnotDiagram D.genus 1 D.lowerBody D.upperBody
      (fun i => D.inclusion ∘ D.lower i) (fun i => D.inclusion ∘ D.upper i)
      (fun _ => D.inclusion D.basepoint) (fun _ => D.inclusion z) K)
    {t : Manifold.VectorFieldClass (𝓡 3) Y} (ht : HasTorsionChernClass o t) :
    D.HoldsForGenericPath fun J =>
      IsGreatest {r : ℚ | Nontrivial (supportedHomology (hatAt D J D.basepoint)
        (D.spinGenerators t ∩ {x | δ (pointed D hd) x = r})
        (D.spinGenerators t ∩ {x | δ (pointed D hd) x = r + 1}))} (m / 2) ∧
      IsGreatest {r : ℚ | Nontrivial (supportedHomology (hatAt D J z)
        (D.spinGenerators t ∩ {x | δ ((pointed D hd).atPoint rfl
          (mem_offCurves_of_isKnotDiagram hD)) x = r})
        (D.spinGenerators t ∩ {x | δ ((pointed D hd).atPoint rfl
          (mem_offCurves_of_isKnotDiagram hD)) x = r + 1}))} (m / 2) := by
  have hP := AnalyticBridge.isAdmissible_pointed D hd hA
  have hz := mem_offCurves_of_isKnotDiagram hD
  have hF := isFiltered_pointed hd hD hK hP
  let P := pointed D hd
  let 𝒜 := AnalyticBridge.data D hd
  let S : Set P.Generator := D.spinGenerators t
  have hS : IsClassClosed P S := isClassClosed_spinGenerators hd t
  have hg : IsGradedSet P S := isGradedSet_spinGenerators ht D hd
  have htop : IsGreatest {r | HasHat δ P S r} (m / 2) := by
    obtain ⟨s, hs, htop⟩ := exists_isGreatest_hasHat hδ hK
    obtain rfl := (hs t).1 ht
    exact htop D hd hP
  -- the second basepoint moved to a marked point of its region
  let E₀ := P.atPoint rfl hz
  obtain ⟨w, hw, hwz⟩ := Grid.exists_marked_mem_region E₀
    ⟨𝒜.marked, 𝒜.nearDiagonal, 𝒜.metric, 𝒜.isData, 𝒜.meetsEveryRegion⟩
  obtain ⟨p, rfl⟩ : ∃ p, w = fun _ => p :=
    ⟨w (0 : Fin 1), funext fun i => congrArg w (Subsingleton.elim (α := Fin 1) i 0)⟩
  have hpm : p ∈ 𝒜.marked := hw (0 : Fin 1)
  have hpo := 𝒜.mem_offCurves_of_mem_marked hpm
  let E := P.atPoint rfl hpo
  have hE : E.IsAdmissible :=
    (Grid.isAdmissible_moveBasepoints E₀ _ hwz).2 (isAdmissible_atPoint rfl hz hF)
  have hdeg := Grid.hasDegreeDifference_moveBasepoints E₀ _ hwz
  have hg₀ : IsGradedSet E₀ S := isGradedSet_atPoint rfl hz hF hg
  have hgE : IsGradedSet E S := fun x hx y hy => by
    obtain ⟨k, hk, hu⟩ := hg₀ x hx y hy
    exact ⟨k, hdeg ▸ hk, fun k' hk' => hu k' (hdeg ▸ hk')⟩
  have htopE : IsGreatest {r | HasHat δ E S r} (m / 2) := by
    let N : Canon.ClosedOrientedManifold 3 := { carrier := Y, orientation := o.toOther }
    have : ConnectedSpace N.carrier := D.isDiagram.isPointed.isHeegaardSplitting.connectedSpace
    let C : Stage N := Stage.ofDiagram (D := P) (ι := D.inclusion) rfl D.isDiagram
    exact isGreatest_hasHat_of_isGradedSet (A := { C with
        diagram := E
        map := D.inclusion
        placed := { C.placed with } }) hδ hK
      (Stage.isSide_ofDiagram (M := N) (D := P) (ι := D.inclusion) rfl D.isDiagram) hE hS hgE
      ((htop.1.exists_eq rfl).imp fun _ h => h.1)
  have hset : ∀ r : ℚ, S ∩ {x | δ E x = r} = S ∩ {x | δ E₀ x = r} := fun r =>
    Set.ext fun x => and_congr_right fun hx => by
      simp only [mem_ofPred_eq]
      rw [degree_atPoint_eq rfl hz hδ hpo (hwz (0 : Fin 1)) x (hg₀.isTorsionAt hx)]
  obtain ⟨U, hU, hUd, hUP⟩ := holdsForGenericPath_isPlusRegular 𝒜
  refine AnalyticBridge.holdsForGenericPath_of_data D hd ⟨U, hU, hUd, fun J hJ => ⟨?_, ?_⟩⟩
  · rw [← hatDifferential_pointed (J := J.1) hd]
    exact (ext fun r => hasHat_iff_nontrivial hδ rfl hP hS (fun _ => hg.isTorsionAt)
      (hUP J hJ) : {r | HasHat δ P S r} = _) ▸ htop
  · have hEJ : E.hatDifferential J.1 = hatAt D J.1 z :=
      (Grid.hatDifferential_moveBasepoints E₀ _ hwz J.1).trans
        (hatDifferential_atPoint D hd hz J.1)
    have key : {r | HasHat δ E S r} = {r : ℚ | Nontrivial (supportedHomology (hatAt D J.1 z)
        (S ∩ {x | δ E₀ x = r}) (S ∩ {x | δ E₀ x = r + 1}))} := ext fun r => by
      rw [mem_ofPred_eq, mem_ofPred_eq, ← hset, ← hset, ← hEJ]
      exact hasHat_iff_nontrivial (A := 𝒜.atPoint rfl hpm) hδ rfl hE hS
        (fun _ => hgE.isTorsionAt) (hUP J hJ)
    exact key ▸ htopE

end FurtherNotions.KnotFloer

end
