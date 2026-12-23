/-
Top generators exist at all regular paths.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.TopClass.Proofs.BandTop
import Canon.Lemmas.FurtherTheory.FloerNaturality.TopClass.Proofs.MoveChain
import Canon.Lemmas.FurtherTheory.FloerNaturality.TopClass.TorsionBlock
import Canon.Lemmas.FloerAnalysis.MINUS.Proofs.Parity.SystemInputs
import Canon.Lemmas.FurtherProofs.LightFloer.Proofs.FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.Degree.Models
import Canon.Lemmas.FurtherProofs.LightFloer.Proofs.FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.Degree.MoveDegree

/-!
# Top generators exist

Let the two families of circles of an admissible diagram with one basepoint be joined by isotopies
and handleslides.  At every regular path some chain represents the top generator.  For a system of
circles and a small translate the hat differential vanishes at some regular path, and one generator
has the highest degree.  The chain of moves from this pair keeps the degrees, and the levels
`i ≤ 0` have the highest class of the level zero.

## Main results

* `FurtherTheory.FloerNaturality.exists_isTopGenerator`: the existence.
-/

open FurtherProofs.DInvariant
open Set Function HeegaardFloer FloerAnalysis FloerAnalysis.FlavourLevels FloerAnalysis.Isotopy
  FloerAnalysis.GradedTower FloerTheory.AbsoluteGrading
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FurtherTheory.FloerNaturality

variable {D : PointedDiagram} {S : Set D.Generator} {J : PlusPath D}

/-- The counts on a set of generators are graded by a function that gives the relative degrees. -/
theorem isGradedBy_setCount (hk : D.k = 1) (m : Fin D.k) {M : S → ℤ}
    (hM : ∀ (x y : S) d, D.HasDegreeDifference x.1 y.1 d → M x - M y = d) :
    IsGradedBy (setCount D m J S) M := by
  refine ⟨setCount_of_neg m J S, fun x y n hne => ?_⟩
  simp only [levelCount] at hne
  split_ifs at hne with hn
  · exact absurd rfl hne
  obtain ⟨φ, hμ, ⟨-, hk'⟩, -⟩ := HatDifferential.exists_class_of_diskCount_ne_zero hne
  have := hM x y _ (hasDegreeDifference_of_class hk m φ hμ ((hk' n).2 rfl))
  omega

/-- **The differential of the levels `i ≤ 0` squares to zero** at every regular path, on a graded
set closed under classes. -/
theorem levelDifferential_setCount_sq (hk : D.k = 1) (hD : D.IsAdmissible) (hS : IsClassClosed D S)
    {A : AnalyticData D} (hJ : IsPlusRegular A J) (m : Fin D.k) {M : S → ℤ}
    (H : IsGradedBy (setCount D m J S) M) (v : S × Iic (0 : ℤ) →₀ ZMod 2) :
    levelDifferential (setCount D m J S) (Iic 0) (levelDifferential (setCount D m J S) (Iic 0) v) =
      0 := by
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  have := D.finite_generator
  have : Finite S := Subtype.finite
  have hp : (3 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  obtain ⟨l, w, hw⟩ := A.exists_range_eq_marked
  have hu := A.levelInputs_univ (by norm_num) hp hJ.1 hJ.2 hk m hw hD
    fun x => MinusParity.parity_eq_zero MinusParity.systemInputs D hk A hJ.1 hJ.2 x
  have h : DiscLevels.Inputs D.lower D.upper (D.w m) J S :=
    { off := hu.off
      finite := fun x _ y _ n => hu.finite x trivial y trivial n
      nonneg := hu.nonneg
      even := hu.even
      parity_eq_zero := fun x _ => hu.parity_eq_zero x trivial
      closed := fun x y hx hc => (hS x y hc).1 hx }
  have h0 : convolve (setCount D m J S) (setCount D m J S) = 0 := funext₃ fun x y n =>
    h.convolve_eq_zero D.isCurveFamily_lower D.isCurveFamily_upper D.crosses x y n
  have hfin := isSummable_of_finite H.finite (Iic (0 : ℤ))
  have hz : levelMap (0 : S → S → ℤ → ZMod 2) (Iic (0 : ℤ)) = 0 :=
    Finsupp.lhom_ext fun p r => by simp [levelMap]
  have := LinearMap.congr_fun (levelMap_comp H.eq_zero_of_neg H.eq_zero_of_neg hfin hfin
    (isSummable_of_finite (fun x y => by simp [h0]) _)) v
  rwa [h0, hz] at this

/-- **The highest class passes along equivalences that keep the degree**: if a hat chain of the
first diagram has the highest class, there are a lift `M` of the relative degrees of the second one
and a cycle of its levels `i ≤ 0` with the highest class. -/
theorem exists_isTopCycle_of_shift {δ : PointedDegree} (hδ : IsMoveDegree δ) (hk : D.k = 1)
    {E : PointedDiagram} (hkE : E.k = 1) {T : Set E.Generator} {K : PlusPath E}
    (hT : IsGradedSet E T) (hgr : IsGradedSet D S) (hS : IsClassClosed D S) (hD : D.IsAdmissible)
    {A : AnalyticData D} (hJ : IsPlusRegular A J) (l : Fin E.k) (m : Fin D.k)
    {f : T → S → ℤ → ZMod 2} (hf : IsEquivUpTo 0 (setCount E l K T) (setCount D m J S) f)
    (hfd : ShiftsDegrees (setPotential δ E T) (setPotential δ D S) f) {N : T → ℤ}
    (hN : ∀ x y : T, E.HasDegreeDifference x.1 y.1 (N x - N y)) {e : ℤ}
    {θ : T × Flavour.hat.levels →₀ ZMod 2}
    (hθ : IsTopCycle (setCount E l K T) N Flavour.hat.levels e θ) :
    ∃ M : S → ℤ, (∀ (x y : S) d, D.HasDegreeDifference x.1 y.1 d → M x - M y = d) ∧
      (∀ x y, f x y 0 ≠ 0 → M y = N x) ∧
      ∃ u, IsTopCycle (setCount D m J S) M (Iic 0) e u ∧
        levelShift (ZMod 2) S 0 (Iic 0) Flavour.hat.levels u = levelMap f Flavour.hat.levels θ := by
  have := D.finite_generator
  have := E.finite_generator
  have : Finite S := Subtype.finite
  have : Finite T := Subtype.finite
  -- the degrees differ from the potential by one constant
  obtain ⟨x₀, y₀, h₀⟩ : ∃ x₀ y₀, f x₀ y₀ 0 ≠ 0 := by
    by_contra hall
    push Not at hall
    refine hθ.notMem_range (hf.isHatBijective.1 θ hθ.differential_eq_zero ⟨0, ?_⟩)
    rw [map_zero, levelMap_hat_congr (b := 0) hall]
    refine (LinearMap.congr_fun (?_ : levelMap (0 : T → S → ℤ → ZMod 2) _ = 0) θ).symm
    exact Finsupp.lhom_ext fun p r => by simp [levelMap]
  have hE : ∀ x y : T, setPotential δ E T x - setPotential δ E T y = N x - N y := fun x y => by
    exact_mod_cast hδ.sub_eq hkE hT x y _ (hN x y)
  have hex : ∀ y : S, ∃ n : ℤ, D.HasDegreeDifference y.1 y₀.1 n := fun y =>
    (hgr y.1 y.2 y₀.1 y₀.2).exists
  choose n hn using hex
  have hM : ∀ y, setPotential δ D S y - setPotential δ D S y₀ = n y := fun y =>
    hδ.sub_eq hk hgr y y₀ _ (hn y)
  have hdiff : ∀ (x y : S) d, D.HasDegreeDifference x.1 y.1 d →
      (n x + N x₀) - (n y + N x₀) = d := fun x y d hd => by
    have h₁ := hδ.sub_eq hk hgr x y d hd
    have : ((n x - n y : ℤ) : ℚ) = d := by
      push_cast
      linarith [hM x, hM y]
    have : n x - n y = d := by exact_mod_cast this
    omega
  have hdeg : ∀ x y, f x y 0 ≠ 0 → n y + N x₀ = N x := fun x y hne => by
    have h₁ := hfd x y 0 hne
    have h₂ := hfd x₀ y₀ 0 h₀
    have : ((n y + N x₀ : ℤ) : ℚ) = N x := by
      push_cast
      push_cast at h₁ h₂
      linarith [hM y, hE x x₀]
    exact_mod_cast this
  have H := isGradedBy_setCount hk m (J := J) hdiff
  have HE := isGradedBy_setCount hkE l (J := K) (M := N) fun x y d hd =>
    (hT x.1 x.2 y.1 y.2).unique (hN x y) hd
  obtain ⟨u, hu, htop⟩ := exists_isTopCycle_nonPositive H
    (levelDifferential_setCount_sq hk hD hS hJ m H) (hθ.map HE H hf hdeg)
  exact ⟨fun y => n y + N x₀, hdiff, hdeg, u, htop, hu⟩

/-- The torsion generators of joined families as a label. -/
theorem preimage_torsionLabel (hk : D.k = 1) (m : Fin D.k)
    (hspan : windingSpan (range (range ∘ D.lower)) = windingSpan (range (range ∘ D.upper))) :
    Subtype.val ⁻¹' torsionLabel D D.lower D.upper =
      {x : D.Generator | IsTorsionGenerator (range ∘ D.lower) (range ∘ D.upper) (D.w m) x} := by
  ext x
  refine (mem_torsionLabel (isDiagramFamily_lower D) (isDiagramFamily_upper D) D.crosses x).trans ?_
  rw [and_iff_right hspan]
  exact isTorsionAt_iff_isTorsionGenerator hk m x

/-- **Top generators exist** at every regular path of an admissible diagram with one basepoint whose
families of circles are joined by isotopies and handleslides. -/
theorem exists_isTopGenerator {P : PointedDiagram} (hk : P.k = 1) (hP : P.IsAdmissible)
    (m : Fin P.k) (h : AreEquivalentFamilies (P.w m) P.lower P.upper) {A : AnalyticData P}
    {J : PlusPath P} (hJ : IsPlusRegular A J) :
    ∃ θ, IsTopGenerator (range ∘ P.lower) (range ∘ P.upper) (P.w m) J θ := by
  have : Subsingleton (Fin P.k) := by rw [hk]; infer_instance
  have hw : range P.w = {P.w m} := by
    ext x
    simp only [mem_range, mem_singleton_iff]
    exact ⟨fun ⟨j, hj⟩ => hj ▸ congrArg P.w (Subsingleton.elim j m), fun h => ⟨m, h.symm⟩⟩
  obtain ⟨Ms, hMs⟩ := exists_isGradingFamily'
  have hδ := isMoveDegree_modelDegree' hMs
  have hl := isDiagramFamily_lower P
  have hu := isDiagramFamily_upper P
  -- bands round the upper circles
  obtain ⟨G, hG, h0⟩ := exists_bands hu
  have hv0 : |(0 : ℝ × ℝ).1| + |(0 : ℝ × ℝ).2| < 1 := by simp
  have hv1 : |((1 / 4 : ℝ), (0 : ℝ)).1| + |((1 / 4 : ℝ), (0 : ℝ)).2| < 1 := by norm_num
  have hvne : (0 : ℝ × ℝ) ≠ ((1 / 4 : ℝ), (0 : ℝ)) := fun h => by
    have := congrArg Prod.fst h
    norm_num at this
  have hb := isDiagramFamily_bandCurve hG hv0 hu h0
  have hb' := isDiagramFamily_bandCurve hG hv1 hu h0
  have hx : CurveFamily.Crosses (bandCurve G 0) (bandCurve G ((1 / 4 : ℝ), (0 : ℝ))) :=
    fun i j s t hst => (hG.isTransverse_waveGraph hv0 hv1 hvne).velocity_circleDescent
      (hG.isCircleSystem_waveGraph hv0) (hG.isCircleSystem_waveGraph hv1) i j s t hst
  obtain ⟨hE, gr, θ, -, hgr, hmax, hreg⟩ := exists_top_of_waves hk hG hv0 hv1 hvne hb hb' hx
  obtain ⟨B⟩ := Diag.nonempty_analyticData (withCircles hb hb' hx)
  obtain ⟨K, hK, hK0⟩ := hreg B
  -- the systems are joined
  have hs := fun {a : Fin P.d → Circle → P.Surface} (ha : IsDiagramFamily P a) =>
    (isDiagramFamily_iff_isSystem hk).1 ha
  have hj : MOV.SystemsJoined (range P.w) P.lower P.upper := by
    obtain ⟨γ, hγu, hγ, hj⟩ := exists_systemsJoined (hw ▸ hs hl) h
    rw [← hw] at hγ hj
    exact hj.tail ⟨hγ, hs hu, .inl (hγ.isSmoothCircleIsotopy hγu.symm)⟩
  have hj₀ : MOV.SystemsJoined (range P.w) (bandCurve G 0) P.upper :=
    .single ⟨hs hb, hs hu, .inl ((hs hb).isSmoothCircleIsotopy (congrArg range (funext h0)).symm)⟩
  have hj₁ : MOV.SystemsJoined (range P.w) (bandCurve G ((1 / 4 : ℝ), (0 : ℝ))) P.upper :=
    .head ⟨hs hb', hs hb, .inl (hG.isSmoothCircleIsotopy_bandCurve hv1 hv0)⟩ hj₀
  have hspan := FloerTheory.TriangleEdges.windingSpan_eq_of_areEquivalentFamilies h
  have e : AreDegreeKeptEquivalentOn (modelDegree Ms) (withCircles hb hb' hx)
      (Subtype.val ⁻¹' torsionLabel P (bandCurve G 0) (bandCurve G ((1 / 4 : ℝ), (0 : ℝ)))) P
      {x : P.Generator | IsTorsionGenerator (range ∘ P.lower) (range ∘ P.upper) (P.w m) x} :=
    preimage_torsionLabel hk m hspan ▸ areDegreeKeptEquivalentOn_of_systemsJoined hδ hk hb hb' hx hE
      hl hu P.crosses hP (hj₀.trans hj.symm) hj₁
  obtain ⟨⟨f, hf, hfd⟩, -⟩ := e B A K J hK hJ m m 0
  -- the top generator of the translate
  have hspan₀ := FloerTheory.TriangleEdges.windingSpan_le_of_isotopy
    (hG.isSmoothCircleIsotopy_bandCurve hv0 hv1)
  have hspan₁ := FloerTheory.TriangleEdges.windingSpan_le_of_isotopy
    (hG.isSmoothCircleIsotopy_bandCurve hv1 hv0)
  have hθ : θ.1 ∈ torsionLabel P (bandCurve G 0) (bandCurve G ((1 / 4 : ℝ), (0 : ℝ))) :=
    (mem_torsionLabel hb hb' hx θ).2 ⟨hspan₀.antisymm hspan₁, fun k hk => by
      have := (hgr _ _ _).1 hk
      omega⟩
  have hhat : levelDifferential (setCount (withCircles hb hb' hx) m K
      (Subtype.val ⁻¹' torsionLabel P (bandCurve G 0) (bandCurve G ((1 / 4 : ℝ), (0 : ℝ)))))
      Flavour.hat.levels = 0 := by
    have := (withCircles hb hb' hx).finite_generator
    refine (levelMap_hat_congr (b := 0) fun x y => ?_).trans
      (Finsupp.lhom_ext fun p r => by simp [levelMap])
    refine (MinusTriangle.levelCount_zero P.w m K x.1 y.1).symm.trans ?_
    exact DFunLike.congr_fun (LinearMap.congr_fun hK0 (Finsupp.single x.1 1)) y.1
  have htop := isTopCycle_single (M := fun x => gr x.1) hhat (x := ⟨θ, hθ⟩)
    fun y hy => hmax y.1 fun h => hy (Subtype.ext h)
  have hclosed : IsClassClosed P
      {x : P.Generator | IsTorsionGenerator (range ∘ P.lower) (range ∘ P.upper) (P.w m) x} :=
    preimage_torsionLabel hk m hspan ▸ isClassClosed_torsionLabel hl hu hk P.crosses
  have hgraded : IsGradedSet P
      {x : P.Generator | IsTorsionGenerator (range ∘ P.lower) (range ∘ P.upper) (P.w m) x} :=
    preimage_torsionLabel hk m hspan ▸ isGradedLabel_torsionLabel hk hl hu P.crosses
  obtain ⟨M, hM, -, u, hu', -⟩ := exists_isTopCycle_of_shift hδ hk (E := withCircles hb hb' hx) hk
    (isGradedLabel_torsionLabel hk hb hb' hx) hgraded hclosed hP hJ m m hf hfd
    (fun x y => (hgr x.1 y.1 _).2 rfl) htop
  classical
  have hblock : RespectsBlock (fun x y : P.Generator => levelCount SymmetricProductSpace.mk
      (range ∘ P.lower) (range ∘ P.upper) (P.w m) J (x : SymmetricProductSpace P.Surface P.d) y)
      {x | IsTorsionGenerator (range ∘ P.lower) (range ∘ P.upper) (P.w m) x}
      {x | IsTorsionGenerator (range ∘ P.lower) (range ∘ P.upper) (P.w m) x} :=
    fun x y _ hne => hclosed x y (nonempty_cls_of_count_ne_zero hne)
  obtain ⟨M', hM'⟩ : ∃ M' : P.Generator → ℤ, ∀ y : {x : P.Generator |
      IsTorsionGenerator (range ∘ P.lower) (range ∘ P.upper) (P.w m) x}, M' y.1 = M y :=
    ⟨fun y => if h : _ then M ⟨y, h⟩ else 0, fun y => dif_pos y.2⟩
  refine ⟨_, (isTopGenerator_iff hblock).2 ⟨fun y y' hy hy' => ?_, M', gr θ, u,
    fun y y' hy hy' φ μ n hμ hn => ?_, (funext hM' : (fun y => M' y.1) = M) ▸ hu', rfl⟩⟩
  · obtain ⟨_, φ, μ, n, hμ, hn, -⟩ := (hgraded y hy y' hy').exists
    exact ⟨φ, μ, n m, hμ, hn m⟩
  · have := hM ⟨y, hy⟩ ⟨y', hy'⟩ _ (hasDegreeDifference_of_class hk m φ hμ hn)
    rwa [← hM', ← hM'] at this

end FurtherTheory.FloerNaturality

end
