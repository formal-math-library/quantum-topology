/-
The chains of the highest absolute degree as marked chains.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.TopClass.Proofs.TopExists
import Canon.Lemmas.FurtherTheory.FloerNaturality.TopProduct.Proofs.TriangleDegree
import Canon.Lemmas.FloerTheory.AbsoluteGrading.TwoHandles.Proofs.TopValue
import Canon.Lemmas.FurtherProofs.FloerNaturality.TopConstant.Proofs.NearTranslates
import Canon.Lemmas.FurtherProofs.LightFloer.Proofs.FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.TwoHandles.StepLaw

/-!
# The highest absolute degree

For an absolute degree that the moves keep and that has the law of products, mark in every diagram
the chains of torsion generators whose degree is half the number of circles.  For joined families
the marked cycles that are no boundaries form one class, products of marked chains are marked, and
for a family of circles and a small translate only the top is marked.

## Main definitions

* `FurtherProofs.FloerNaturality.topChains δ`: the chains of the highest degree.

## Main results

* `FurtherProofs.FloerNaturality.isTopChoice_topChains`: their properties.
-/

open FurtherProofs.DInvariant
open Set Function HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
  FloerTheory.AbsoluteGrading FloerAnalysis.FlavourLevels
open FloerAnalysis.Isotopy (IsBandFamily IsDiagramFamily bandCurve topPoint withCircles
  isDiagramFamily_lower isDiagramFamily_upper)
open scoped Manifold ENNReal TensorProduct

noncomputable section

namespace FurtherProofs.FloerNaturality

/-- The chains of torsion generators whose degree is half the number of circles. -/
def topChains (δ : PointedDegree) (E : PointedDiagram) :
    Submodule (ZMod 2) (E.Generator →₀ ZMod 2) :=
  Finsupp.supported (ZMod 2) (ZMod 2) {x | IsTorsionAt E x ∧ δ E x = (E.d : ℚ) / 2}

variable {δ : PointedDegree} (hδ : IsMoveDegree δ) {E : PointedDiagram}

include hδ in
/-- **The degree of the top** of two waves is half the number of circles. -/
theorem degree_top_of_waves {G : Fin E.d → ℝ × ℝ → E.Surface} {v v' : ℝ × ℝ} (hk : E.k = 1)
    (hG : IsBandFamily (range E.w) G) (hv : |v.1| + |v.2| < 1) (hv' : |v'.1| + |v'.2| < 1)
    (hne : v ≠ v') (hl : E.lower = bandCurve G v) (hu : E.upper = bandCurve G v') {θ : E.Generator}
    (hθ : θ.1 = SymmetricProductSpace.mk (topPoint G v v')) : δ E θ = (E.d : ℚ) / 2 := by
  classical
  let m : Fin E.k := ⟨0, by omega⟩
  obtain ⟨gr, -, -, hgr, -⟩ := exists_top_of_lower_upper hk hG hv hv' hne hl hu
  have ht : IsTorsionAt E θ := fun k hd => by
    have := (hgr _ _ _).1 hd
    omega
  have htop := isTopIntersectionPoint_of_waves' m hG hv hv' hne (fun i => by rw [hl])
    fun i => by rw [hu]
  obtain ⟨G', hG', -⟩ := Isotopy.exists_isBandPair_wave hG hv hv' hne (fun i => by rw [hl])
    fun i => by rw [hu]
  have hlens : ∀ s, |Isotopy.lensHeight s| < 1 := fun s =>
    (Isotopy.abs_lensHeight_lt s).trans (by norm_num)
  have h := two_mul_eq_top hδ.classes hδ.diffeomorphism hδ.dual hk (Equiv.refl _) ∅
    (fun i j hij => ?_) (fun i hi => absurd hi (Finset.notMem_empty i)) (fun i _ => ⟨G' i,
      hG'.bands.isBand i, fun p hp h => ?_, hG'.lower i, hG'.upper i⟩) (hθ ▸ htop) ht
  · rw [Finset.card_empty, Nat.cast_zero, sub_zero] at h
    linarith
  · rw [disjoint_left, hG'.lower, hG'.upper]
    rintro _ ⟨s, rfl⟩ ⟨t, e⟩
    exact hij (hG'.bands.eq_of_apply_eq j i _ _ (hlens t) (by simp) e)
  · rcases h with h | h | h
    · exact hG'.bands.notMem i p hp h
    · simp only [otherCircles, empty_union, mem_iUnion] at h
      obtain ⟨j, hj, hm⟩ := h
      rw [hG'.lower] at hm
      obtain ⟨s, e⟩ := hm
      exact hj (hG'.bands.eq_of_apply_eq j i _ _ (by simp) hp e)
    · simp only [otherCircles, empty_union, mem_iUnion] at h
      obtain ⟨j, hj, hm⟩ := h
      rw [hG'.upper] at hm
      obtain ⟨s, e⟩ := hm
      exact hj (hG'.bands.eq_of_apply_eq j i _ _ (hlens s) hp e)

omit hδ in
/-- Joined systems span the same windings. -/
theorem windingSpan_eq_of_systemsJoined {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [T2Space S] {K : Set S} {n : ℕ} {a b : Fin n → Circle → S} (h : MOV.SystemsJoined K a b) :
    windingSpan (range (range ∘ a)) = windingSpan (range (range ∘ b)) := by
  induction h with
  | refl => rfl
  | tail _ hs ih =>
    refine ih.trans ?_
    rcases hs.2.2 with h | h
    · exact (FloerTheory.TriangleEdges.windingSpan_le_of_isotopy h).antisymm
        (FloerTheory.TriangleEdges.windingSpan_le_of_isotopy (MOV.isSmoothCircleIsotopy_symm h))
    · exact (FloerTheory.TriangleEdges.windingSpan_le_of_handleslide h).antisymm
        (FloerTheory.TriangleEdges.windingSpan_le_of_handleslide (MOV.isSmoothHandleslide_symm h))

section HatPart

variable {G : Type*} {S : Set G} {M : S → ℤ} {e : ℤ} {v w : S × Flavour.hat.levels →₀ ZMod 2}

variable (S) in
/-- A chain of the level zero on a set of generators as a chain on all generators. -/
def hatPart : (S × Flavour.hat.levels →₀ ZMod 2) →ₗ[ZMod 2] (G →₀ ZMod 2) :=
  (hatLevelEquiv (ZMod 2) (Equiv.refl G)).symm.toLinearMap ∘ₗ ofBlock S Flavour.hat.levels

/-- The coefficients at generators of the set. -/
theorem hatPart_apply (x : S) : hatPart S v x = v (x, ⟨0, rfl⟩) :=
  Finsupp.mapDomain_apply (Subtype.val_injective.prodMap Function.injective_id) v
    (x, (⟨0, rfl⟩ : Flavour.hat.levels))

/-- The coefficients at the other generators vanish. -/
theorem hatPart_of_notMem {x : G} (hx : x ∉ S) : hatPart S v x = 0 :=
  Finsupp.mapDomain_of_notMem_range _ _ fun ⟨q, hq⟩ =>
    hx ((show q.1.1 = x from congrArg Prod.fst hq) ▸ q.1.2)

/-- No other chain gives the same one. -/
theorem hatPart_injective : Injective (hatPart S) :=
  (hatLevelEquiv (ZMod 2) (Equiv.refl G)).symm.injective.comp ofBlock_injective

/-- Every chain on the set is such a chain. -/
theorem exists_hatPart_eq {t : G →₀ ZMod 2} (ht : ∀ x ∈ t.support, x ∈ S) :
    ∃ v, hatPart S v = t := by
  refine ⟨toBlock S _ (hatLevelEquiv (ZMod 2) (Equiv.refl G) t), Finsupp.ext fun x => ?_⟩
  by_cases hx : x ∈ S
  · exact hatPart_apply (⟨x, hx⟩ : S)
  · rw [hatPart_of_notMem hx]
    exact (Finsupp.notMem_support_iff.1 fun h => hx (ht x h)).symm

/-- The degree, read at the generators. -/
theorem hatPart_mem_supported_iff :
    hatPart S v ∈ Finsupp.supported (ZMod 2) (ZMod 2) {x | ∃ hx : x ∈ S, M ⟨x, hx⟩ = e} ↔
      v ∈ degreeChains (ZMod 2) Flavour.hat.levels M e := by
  constructor
  · refine fun h => (Finsupp.mem_supported' _ _).2 fun ⟨x, i, hi⟩ hp => ?_
    obtain rfl : i = 0 := hi
    rw [← show hatPart S v x = v (x, ⟨0, rfl⟩) from hatPart_apply x]
    refine (Finsupp.mem_supported' _ _).1 h x fun ⟨_, hM⟩ => hp ?_
    simpa [levelDegree] using hM
  · refine fun h => (Finsupp.mem_supported' _ _).2 fun x hx => ?_
    by_cases hxS : x ∈ S
    · refine (hatPart_apply (⟨x, hxS⟩ : S)).trans ((Finsupp.mem_supported' _ _).1 h _ fun hM =>
        hx ⟨hxS, ?_⟩)
      simpa [levelDegree] using hM
    · exact hatPart_of_notMem hxS

variable [Finite G] {c : G → G → ℤ → ZMod 2} (hS : RespectsBlock c S S)
  (hneg : ∀ x y n, n < 0 → c x y n = 0) {d : (G →₀ ZMod 2) →ₗ[ZMod 2] (G →₀ ZMod 2)}
  (hd : ∀ x y, d (Finsupp.single x 1) y = c x y 0)

include hS hneg hd

/-- The differential of such a chain. -/
theorem map_hatPart (v : S × Flavour.hat.levels →₀ ZMod 2) :
    d (hatPart S v) = hatPart S (levelDifferential (restrictCoeff c S S) Flavour.hat.levels v) := by
  refine (hatLevelEquiv (ZMod 2) (Equiv.refl G)).injective ?_
  refine (levelMap_hatLevelEquiv hneg (Equiv.refl G) (Equiv.refl G) hd _).symm.trans ?_
  simp only [hatPart, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
  exact levelDifferential_ofBlock hS v

/-- Such a chain bounds exactly when it bounds on the set. -/
theorem hatPart_mem_range_iff : hatPart S v ∈ LinearMap.range d ↔
    v ∈ LinearMap.range (levelDifferential (restrictCoeff c S S) Flavour.hat.levels) := by
  rw [← ofBlock_mem_range_iff hS]
  constructor
  · rintro ⟨u, hu⟩
    refine ⟨hatLevelEquiv (ZMod 2) (Equiv.refl G) u, ?_⟩
    refine (levelMap_hatLevelEquiv hneg (Equiv.refl G) (Equiv.refl G) hd u).trans ?_
    simp only [hu, hatPart, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
  · intro h
    obtain ⟨u, hu⟩ := (ofBlock_mem_range_iff hS v).1 h
    exact ⟨hatPart S u, by rw [map_hatPart hS hneg hd, hu]⟩

/-- **A highest class** of a block of generators on the level zero. -/
theorem isTopIn_hatPart
    (h : IsTopCycle (restrictCoeff c S S) M Flavour.hat.levels e w) :
    IsTopIn d (Finsupp.supported (ZMod 2) (ZMod 2) {x | ∃ hx : x ∈ S, M ⟨x, hx⟩ = e})
      (hatPart S w) :=
  ⟨hatPart_mem_supported_iff.2 h.mem_degreeChains, by
    rw [map_hatPart hS hneg hd, h.differential_eq_zero, map_zero], fun hr =>
      h.notMem_range ((hatPart_mem_range_iff hS hneg hd).1 hr)⟩

/-- **The marked cycles that are no boundaries** differ from the highest class by boundaries. -/
theorem sub_mem_range_of_isTopIn
    (h : IsTopCycle (restrictCoeff c S S) M Flavour.hat.levels e w)
    (hv : IsTopIn d (Finsupp.supported (ZMod 2) (ZMod 2) {x | ∃ hx : x ∈ S, M ⟨x, hx⟩ = e})
      (hatPart S v)) :
    v - w ∈ LinearMap.range (levelDifferential (restrictCoeff c S S) Flavour.hat.levels) := by
  obtain ⟨r, hr⟩ := h.exists_sub_mem_range v (hatPart_mem_supported_iff.1 hv.mem)
    (hatPart_injective (((map_hatPart hS hneg hd v).symm.trans hv.map_eq_zero).trans
      (map_zero _).symm))
  rcases (by decide : ∀ r : ZMod 2, r = 0 ∨ r = 1) r with rfl | rfl
  · exact absurd ((hatPart_mem_range_iff hS hneg hd).2 (by simpa using hr)) hv.notMem_range
  · simpa using hr

/-- The highest class of a block of generators on the level zero is the one class of the chains of
its degree. -/
theorem hasOneTop_of_isTopCycle
    (h : IsTopCycle (restrictCoeff c S S) M Flavour.hat.levels e w) :
    HasOneTop d (Finsupp.supported (ZMod 2) (ZMod 2) {x | ∃ hx : x ∈ S, M ⟨x, hx⟩ = e}) := by
  refine ⟨⟨_, isTopIn_hatPart hS hneg hd h⟩, fun s t hs ht => ?_⟩
  obtain ⟨v, rfl⟩ := exists_hatPart_eq (S := S) fun x hx =>
    ((Finsupp.mem_supported _ _).1 hs.mem hx).1
  obtain ⟨u, rfl⟩ := exists_hatPart_eq (S := S) fun x hx =>
    ((Finsupp.mem_supported _ _).1 ht.mem hx).1
  rw [← map_sub, hatPart_mem_range_iff hS hneg hd]
  simpa using sub_mem (sub_mem_range_of_isTopIn hS hneg hd h hs)
    (sub_mem_range_of_isTopIn hS hneg hd h ht)

end HatPart

/-- The torsion generators of a diagram with one basepoint. -/
abbrev torsionSet (E : PointedDiagram) (m : Fin E.k) : Set E.Generator :=
  {x | IsTorsionGenerator (range ∘ E.lower) (range ∘ E.upper) (E.w m) x}

include hδ in
/-- **The highest class of joined families** has half the number of circles as absolute degree. -/
theorem exists_isTopCycle_half (hk : E.k = 1) (hE : E.IsAdmissible)
    (hj : MOV.SystemsJoined (range E.w) E.lower E.upper) {A : AnalyticData E} {J : PlusPath E}
    (hJ : IsPlusRegular A J) (m : Fin E.k) :
    ∃ (M : torsionSet E m → ℤ) (e : ℤ) (u : _ →₀ ZMod 2),
      (∀ (x y : torsionSet E m) d, E.HasDegreeDifference x.1 y.1 d → M x - M y = d) ∧
        (∀ x, δ E x.1 - (E.d : ℚ) / 2 = (M x - e : ℤ)) ∧
          IsTopCycle (setCount E m J (torsionSet E m)) M (Iic 0) e u := by
  have : Subsingleton (Fin E.k) := by rw [hk]; infer_instance
  have := E.finite_generator
  have hl := isDiagramFamily_lower E
  have hu := isDiagramFamily_upper E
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
  obtain ⟨hF, gr, θ, hθ, hgr, hmax, hreg⟩ := exists_top_of_waves hk hG hv0 hv1 hvne hb hb' hx
  obtain ⟨B⟩ := Diag.nonempty_analyticData (withCircles hb hb' hx)
  obtain ⟨K, hK, hK0⟩ := hreg B
  -- the systems are joined
  have hs := fun {a : Fin E.d → Circle → E.Surface} (ha : IsDiagramFamily E a) =>
    (isDiagramFamily_iff_isSystem hk).1 ha
  have hj₀ : MOV.SystemsJoined (range E.w) (bandCurve G 0) E.upper :=
    .single ⟨hs hb, hs hu, .inl ((hs hb).isSmoothCircleIsotopy (congrArg range (funext h0)).symm)⟩
  have hj₁ : MOV.SystemsJoined (range E.w) (bandCurve G ((1 / 4 : ℝ), (0 : ℝ))) E.upper :=
    .head ⟨hs hb', hs hb, .inl (hG.isSmoothCircleIsotopy_bandCurve hv1 hv0)⟩ hj₀
  have hS : Subtype.val ⁻¹' torsionLabel E E.lower E.upper = torsionSet E m :=
    preimage_torsionLabel hk m (windingSpan_eq_of_systemsJoined hj)
  have e : AreDegreeKeptEquivalentOn δ (withCircles hb hb' hx)
      (Subtype.val ⁻¹' torsionLabel E (bandCurve G 0) (bandCurve G ((1 / 4 : ℝ), (0 : ℝ)))) E
        (torsionSet E m) :=
    hS ▸ areDegreeKeptEquivalentOn_of_systemsJoined hδ hk hb hb' hx hF hl hu E.crosses hE
      (hj₀.trans hj.symm) hj₁
  obtain ⟨⟨f, hf, hfd⟩, -⟩ := e B A K J hK hJ m m 0
  -- the top of the translate
  have hθS : θ.1 ∈ torsionLabel E (bandCurve G 0) (bandCurve G ((1 / 4 : ℝ), (0 : ℝ))) :=
    (mem_torsionLabel hb hb' hx θ).2 ⟨windingSpan_eq_of_systemsJoined (hj₀.trans hj₁.symm),
      fun k hk => by
        have := (hgr _ _ _).1 hk
        omega⟩
  have hhat : levelDifferential (setCount (withCircles hb hb' hx) m K
      (Subtype.val ⁻¹' torsionLabel E (bandCurve G 0) (bandCurve G ((1 / 4 : ℝ), (0 : ℝ)))))
      Flavour.hat.levels = 0 := by
    have := (withCircles hb hb' hx).finite_generator
    refine (levelMap_hat_congr (b := 0) fun x y => ?_).trans
      (Finsupp.lhom_ext fun p r => by simp [levelMap])
    refine (MinusTriangle.levelCount_zero E.w m K x.1 y.1).symm.trans ?_
    exact DFunLike.congr_fun (LinearMap.congr_fun hK0 (Finsupp.single x.1 1)) y.1
  have htop := isTopCycle_single (M := fun x => gr x.1) hhat (x := ⟨θ, hθS⟩)
    fun y hy => hmax y.1 fun h => hy (Subtype.ext h)
  have hgraded : IsGradedSet E (torsionSet E m) :=
    hS ▸ isGradedLabel_torsionLabel hk hl hu E.crosses
  obtain ⟨M, hM, hdeg, u, hu', huf⟩ := exists_isTopCycle_of_shift hδ hk (E := withCircles hb hb' hx)
    hk (isGradedLabel_torsionLabel hk hb hb' hx) hgraded
    (hS ▸ isClassClosed_torsionLabel hl hu hk E.crosses) hE hJ m m hf hfd
    (fun x y => (hgr x.1 y.1 _).2 rfl) htop
  refine ⟨M, gr θ, u, hM, fun x => ?_, hu'⟩
  -- its degree is half the number of circles
  obtain ⟨y₀, hy₀⟩ : ∃ y₀, f ⟨θ, hθS⟩ y₀ 0 ≠ 0 := by
    by_contra hall
    push Not at hall
    have H := isGradedBy_setCount hk m (J := J) hM
    have hhatE := (isTopCycle_hat_iff H (levelDifferential_setCount_sq hk hE
      (hS ▸ isClassClosed_torsionLabel hl hu hk E.crosses) hJ m H)
      hu'.mem_degreeChains hu'.differential_eq_zero).2 hu'
    refine hhatE.notMem_range ((huf.trans (Finsupp.ext fun p => ?_)).symm ▸ zero_mem _)
    have hp : (p.2 : ℤ) = 0 := p.2.2
    rw [levelMap_single_apply (isSummable_hat_plus hf.eq_zero_of_neg).1]
    simp [hp, hall]
  have h₁ := hfd _ _ _ hy₀
  have h₂ : δ (withCircles hb hb' hx) θ = (E.d : ℚ) / 2 :=
    degree_top_of_waves hδ (E := withCircles hb hb' hx) hk hG hv0 hv1 hvne rfl rfl hθ
  simp only [setPotential, Int.cast_zero, mul_zero, add_zero] at h₁
  obtain ⟨n, hn, -⟩ := hgraded x x.2 y₀ y₀.2
  have h₃ := hδ.sub_eq hk hgraded x y₀ n hn
  simp only [setPotential] at h₃
  rw [← h₂, ← h₁, h₃, ← hM x y₀ n hn, hdeg _ _ hy₀]

omit hδ in
/-- The chains of the highest degree, read at a lift of the relative degree. -/
theorem topChains_eq (hk : E.k = 1) {m : Fin E.k} {M : torsionSet E m → ℤ} {e : ℤ}
    (hM : ∀ x, δ E x.1 - (E.d : ℚ) / 2 = (M x - e : ℤ)) : topChains δ E =
      Finsupp.supported (ZMod 2) (ZMod 2) {x | ∃ hx : x ∈ torsionSet E m, M ⟨x, hx⟩ = e} := by
  refine congrArg _ (Set.ext fun x => ?_)
  have hiff : ∀ hx : x ∈ torsionSet E m, M ⟨x, hx⟩ = e ↔ δ E x = (E.d : ℚ) / 2 := fun hx => by
    rw [← sub_eq_zero, ← sub_eq_zero (b := (E.d : ℚ) / 2), hM ⟨x, hx⟩, Int.cast_eq_zero]
  rw [mem_ofPred_eq, isTorsionAt_iff_isTorsionGenerator hk m x]
  exact ⟨fun ⟨ht, hd⟩ => ⟨ht, (hiff ht).2 hd⟩, fun ⟨ht, hd⟩ => ⟨ht, (hiff ht).1 hd⟩⟩

include hδ in
/-- **One class of the highest degree** in the hat complex of joined families. -/
theorem hasOneTop_topChains (hk : E.k = 1) (hE : E.IsAdmissible)
    (hj : MOV.SystemsJoined (range E.w) E.lower E.upper) {A : AnalyticData E} {J : PlusPath E}
    (hJ : IsPlusRegular A J) : HasOneTop (E.hatDifferential J) (topChains δ E) := by
  let m : Fin E.k := ⟨0, by omega⟩
  have : Subsingleton (Fin E.k) := by rw [hk]; infer_instance
  have := E.finite_generator
  obtain ⟨M, e, u, hM, hδM, hu⟩ := exists_isTopCycle_half hδ hk hE hj hJ m
  have hclosed : IsClassClosed E (torsionSet E m) :=
    FurtherTheory.TriangleEdges.isClassClosed_torsion E m
  have H := isGradedBy_setCount hk m (J := J) hM
  have hhat := (isTopCycle_hat_iff H (levelDifferential_setCount_sq hk hE hclosed hJ m H)
    hu.mem_degreeChains hu.differential_eq_zero).2 hu
  have hone := hasOneTop_of_isTopCycle (c := fun x y n => DiscLevels.count E.lower E.upper (E.w m) J
    x y n) (S := torsionSet E m) (fun x y _ hne => hclosed x y (nonempty_cls_of_count_ne_zero hne))
    (fun x y n hn => DiscLevels.count_of_neg x y hn) (d := E.hatDifferential J)
    (fun x y => MinusTriangle.levelCount_zero E.w m J x y) hhat
  exact topChains_eq hk hδM ▸ hone

/-- The families of a multi-diagram are families of circles of the diagram of any two of them. -/
theorem isDiagramFamily_curve {N : ℕ} (D : MultiDiagram N) {i j : Fin N} (hij : i ≠ j) (l : Fin N) :
    IsDiagramFamily (D.pair i j hij) (D.curve l) :=
  ⟨D.curve_isSmoothEmbedding l, D.curve_disjoint l, fun k => D.w_notMem k l, D.component l⟩

/-- **Products of chains of the highest degree** have the highest degree. -/
theorem triangleMap_mem_topChains (hp : HasProductDegree δ) {D : MultiDiagram 3} (K : D.FamilyOn)
    (hD : IsBlock D) {s : D.Generator 0 1 →₀ ZMod 2} {t : D.Generator 1 2 →₀ ZMod 2}
    (hs : s ∈ topChains δ (D.pair 0 1 (by decide)))
    (ht : t ∈ topChains δ (D.pair 1 2 (by decide))) :
    triangleMap (range ∘ D.curve 0) (range ∘ D.curve 1) (range ∘ D.curve 2) D.w K (s ⊗ₜ t) ∈
      topChains δ (D.pair 0 2 (by decide)) := by
  have := (D.pair 0 2 (by decide)).finite_generator
  rw [topChains, Finsupp.supported_eq_span_single] at hs ht
  induction hs using Submodule.span_induction with
  | zero => simp
  | add _ _ _ _ h h' => rw [TensorProduct.add_tmul, map_add]; exact add_mem h h'
  | smul c _ _ h => rw [← TensorProduct.smul_tmul', map_smul]; exact Submodule.smul_mem _ _ h
  | mem _ hx =>
    obtain ⟨x, ⟨hx, hxd⟩, rfl⟩ := hx
    induction ht using Submodule.span_induction with
    | zero => simp
    | add _ _ _ _ h h' => rw [TensorProduct.tmul_add, map_add]; exact add_mem h h'
    | smul c _ _ h => rw [TensorProduct.tmul_smul, map_smul]; exact Submodule.smul_mem _ _ h
    | mem _ hy =>
      obtain ⟨y, ⟨hy, hyd⟩, rfl⟩ := hy
      refine (Finsupp.mem_supported _ _).2 fun v hv => ?_
      have hne : (rigidTriangles (range ∘ D.curve 0) (range ∘ D.curve 1) (range ∘ D.curve 2) D.w K
          x.1 y.1 v.1).ncard ≠ 0 := fun h0 => Finsupp.mem_support_iff.1 hv (by
        rw [triangleMap_single_tmul_single_apply, h0, Nat.cast_zero])
      obtain ⟨u, ψ, hw, hμ, -⟩ := nonempty_of_ncard_ne_zero hne
      have h01 : (0 : Fin 3) ≠ 1 := by decide
      obtain ⟨hvt, hvd⟩ := hp (D.pair 0 1 h01) (isDiagramFamily_curve D h01 0)
        (isDiagramFamily_curve D h01 1) (isDiagramFamily_curve D h01 2) (D.transverse 0 1 h01)
        (D.transverse 1 2 (by decide)) (D.transverse 0 2 (by decide))
        (⟨0, by rw [hD.k_eq]; exact one_pos⟩ : Fin D.k) x y v ψ 0 0 hD.k_eq
        (D.no_triple_point 0 1 2 (by decide) (by decide) (by decide))
        (windingSpan_eq_of_systemsJoined (hD.joined 1 2)) hx hy ((hμ 0).2 rfl) ((hw _ 0).2 rfl)
      refine ⟨hvt, ?_⟩
      have e₀ : δ (D.pair 0 1 h01) x = (D.d : ℚ) / 2 := hxd
      have e₁ : δ (D.pair 1 2 (by decide)) y = (D.d : ℚ) / 2 := hyd
      have e₂ : δ (D.pair 0 2 (by decide)) v - δ (D.pair 0 1 h01) x =
          δ (D.pair 1 2 (by decide)) y - (D.d : ℚ) / 2 - ((0 - 2 * 0 : ℤ) : ℚ) := hvd
      show δ (D.pair 0 2 (by decide)) v = (D.d : ℚ) / 2
      rw [e₀, e₁] at e₂
      push_cast at e₂
      linarith

/-- **The chains of the highest degree** are marked chains. -/
theorem isTopChoice_topChains [Fact (1 ≤ (3 : ℝ≥0∞))] (hδ : IsMoveDegree δ)
    (hp : HasProductDegree δ) : IsTopChoice (topChains δ) where
  hasOneTop A P hk hE hj hP hr := hasOneTop_topChains hδ hk hE hj (A := A) ⟨hP, hr⟩
  triangleMap_mem K s t hD hs ht := triangleMap_mem_topChains hp K hD hs ht
  waves {E G v v'} hk hG hv hv' hne hl hu := by
    obtain ⟨gr, θ, hθ, hgr, hmax⟩ := exists_top_of_lower_upper hk hG hv hv' hne hl hu
    have hdθ := degree_top_of_waves hδ hk hG hv hv' hne hl hu hθ
    refine Finsupp.supported_mono fun x ⟨hx, hxd⟩ => ?_
    by_contra hne'
    have hlt := hmax x fun h => hne' (h ▸ hθ)
    have h := hδ.classes E hk x θ _ hx ((hgr x θ _).2 rfl)
    rw [hxd, hdθ, sub_self] at h
    have : gr x - gr θ = 0 := by exact_mod_cast h.symm
    omega

end FurtherProofs.FloerNaturality

end
