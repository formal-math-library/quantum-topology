/-
The number of the discs of a long neck.
-/
import Canon.Lemmas.FurtherProofs.NeckTriangles.Count.Proofs.PathDiscs

/-!
# The number of discs of a long neck

Let the discs of index at most one of the paths of a long neck on a triple be pairs of a disc of the
surface and one of the torus.  Then they have index one and are regular, between corners of the
torus of index at least zero.  Between generators with one crossing of the torus they are counted by
the discs of the triple, and between different crossings they cancel.

## Main definitions

* `FurtherProofs.NeckTriangles.HasSplitDiscs`: the low discs are pairs.

## Main results

* `FurtherProofs.NeckTriangles.IsNeckTriple.index_eq_one`: the low discs.
* `FurtherProofs.NeckTriangles.IsNeckTriple.one_le_index`: the index is positive.
* `FurtherProofs.NeckTriangles.IsNeckTriple.count_eq`,
  `FurtherProofs.NeckTriangles.IsNeckTriple.count_eq_zero`: their number.
* `FurtherProofs.NeckTriangles.IsNeckTriple.count_eq_of_mem`,
  `FurtherProofs.NeckTriangles.IsNeckTriple.count_eq_zero_of_mem`: the number of discs of one
  multiplicity that are pairs.
-/

open Set Metric Topology Filter SymmetricProductSpace HeegaardFloer

open scoped Manifold ContDiff ENNReal NNReal

noncomputable section

namespace FurtherProofs.NeckTriangles

open FloerAnalysis FloerAnalysis.Stab

variable {D : MultiDiagram 3} {Δ : MultiAnalyticData D} {J : Fin 3 → Fin 3 → D.PathOn}
  {K : D.FamilyOn} {V : ∀ i j, Set (D.Generator i j)} {T : MarkedCircles}
  {c : BoundaryCoordinates D.Surface 1}

/-- The pairs of a low disc of a path of the triple and a crossing of the torus are in the domain of
`Θ`, and the low discs of the paths of the model in its image. -/
structure HasSplitDiscs (S : TripleSetup Δ J K V T) (hc : (c.coord 0).target = ball 0 4)
    (hdis : Disjoint (c.coord 0).source (circleUnion D ∪ range D.w))
    (J' : Fin 3 → Fin 3 → (modelMultiDiagram D c hc hdis T.isTorusSystem).PathOn)
    (Θ : OpenPartialHomeomorph (SymmetricProductSpace (D.Surface ⊕ AngleTorus) (D.d + 1))
      (SymmetricProductSpace (ModelSurface c) (D.d + 1))) : Prop where
  /-- The pairs are in the domain. -/
  mem_source : ∀ i j, i < j → ∀ u, IsLowDisc (J i j) (V i j) (V i j) 1 u → ∀ p ∈ range (T.circle i),
    p ∈ range (T.circle j) → ∀ z, sumTuple (u z) p ∈ Θ.source
  /-- The low discs are in the image. -/
  mem_target : ∀ i j, i < j → ∀ p q, ∀ n ≤ 1, n ≤ 1 + T.discIndex i j p q → ∀ u,
    IsLowDisc (J' i j) (generatorsOver V c hc hdis T.isTorusSystem p i j)
      (generatorsOver V c hc hdis T.isTorusSystem q i j) n u → ∀ z, u z ∈ Θ.target

variable {S : TripleSetup Δ J K V T} {B : ℝ} {C : ℝ≥0}
  {O : Set (SymmetricProductSpace D.Surface D.d)} {ρ t : ℝ} {χ : AngleTorus → ℝ}
  {hc : (c.coord 0).target = ball 0 4}
  {hdis : Disjoint (c.coord 0).source (circleUnion D ∪ range D.w)} {β : ℂ → ℝ}
  {Δ' : MultiAnalyticData (modelMultiDiagram D c hc hdis T.isTorusSystem)}
  {J' : Fin 3 → Fin 3 → (modelMultiDiagram D c hc hdis T.isTorusSystem).PathOn}
  {K' : (modelMultiDiagram D c hc hdis T.isTorusSystem).FamilyOn}
  {Θ : OpenPartialHomeomorph (SymmetricProductSpace (D.Surface ⊕ AngleTorus) (D.d + 1))
    (SymmetricProductSpace (ModelSurface c) (D.d + 1))}
  (h : IsNeckTriple S B C O ρ t χ c hc hdis β Δ' J' K' Θ) (hs : HasSplitDiscs S hc hdis J' Θ)
  (hT : T.HasSimpleDiscs) {b : ℕ → ℕ} (hold : T.HasOldDiscs b) (hk : D.k = 1)
  (hρ : ρ ≤ 2 * T.radius) {i j : Fin 3} (hij : i < j) {x y : D.Generator i j} {p q : AngleTorus}
  {x' y' : (modelMultiDiagram D c hc hdis T.isTorusSystem).Generator i j}
  (hx : x'.1 = gluePoint (oldMap c) (x.1, newMap c p))
  (hy : y'.1 = gluePoint (oldMap c) (y.1, newMap c q)) (hxV : x ∈ V i j) (hyV : y ∈ V i j)

include h in
/-- Maps into the image of `Θ` are pairs. -/
theorem IsNeckTriple.exists_isPairDisc_of_mem
    {u' : C(closedBall (0 : ℂ) 1, SymmetricProductSpace (ModelSurface c) (D.d + 1))}
    (hu' : ∀ z, u' z ∈ Θ.target) : ∃ u e, IsPairDisc Θ u e u' :=
  exists_isPairDisc (fun y hy => (h.source_subset y hy).imp fun _ ⟨e, _, he⟩ => ⟨e, he⟩) hu'

include h hs hT hold hk hρ hij hx hy hxV hyV

/-- **The discs of the model of index at most one** that are not constant, between corners of the
torus of index at least zero, have index one and are regular.  They are the pairs of a disc of index
one of the triple with a crossing of the torus, and those of a generator of the triple with a disc
of the torus that is not constant. -/
theorem IsNeckTriple.index_eq_one (hpq : 0 ≤ T.discIndex i j p q)
    {φ' : (modelMultiDiagram D c hc hdis T.isTorusSystem).DiscClass x' y'} {μ' : ℤ}
    (hμ' : IsMaslovIndex (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve i)
      (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve j) φ' μ') (hμ1 : μ' ≤ 1)
    {u' : C(closedBall (0 : ℂ) 1, SymmetricProductSpace (ModelSurface c) (D.d + 1))}
    (hφ' : u' ∈ moduliSpace 𝓘(ℝ, Fin (modelMultiDiagram D c hc hdis T.isTorusSystem).d → ℂ)
      (J' i j) (torus (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve i))
      (torus (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve j)) x'.1 y'.1 φ')
    (hne : ∃ z z', u' z ≠ u' z') :
    haveI : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
    (μ' = 1 ∧ TR.IsRegularDisc 3 (J' i j)
      (torus (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve i))
      (torus (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve j)) x'.1 y'.1 u') ∧
    ∃ u e, IsPairDisc Θ u e u' ∧ ((p = q ∧ (∀ z, e z = p) ∧ ∃ φ : D.DiscClass x y,
        IsMaslovIndex (range ∘ D.curve i) (range ∘ D.curve j) φ 1 ∧
        u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) (J i j) (torus (range ∘ D.curve i))
          (torus (range ∘ D.curve j)) x.1 y.1 φ) ∨
      x = y ∧ (∀ z, u z = x.1) ∧ e ∈ T.discs i j p q ∧ Function.Injective e) := by
  obtain ⟨u, e, hu⟩ := h.exists_isPairDisc_of_mem (hs.mem_target i j hij p q 1 le_rfl (by omega) u'
    ⟨hne, x', ⟨x, hxV, hx⟩, y', ⟨y, hyV, hy⟩, φ', μ', hμ', hμ1, hφ'⟩)
  obtain ⟨h1, h2⟩ := h.index_eq_one_of_pair hT hij hx hy hu hold hk hρ hpq hμ' hμ1 hφ' hne
  exact ⟨h1, u, e, hu, h2⟩

/-- **The index is positive** at discs that are not constant, between corners of the torus of index
at least `-1`. -/
theorem IsNeckTriple.one_le_index (hpq : -1 ≤ T.discIndex i j p q)
    {φ' : (modelMultiDiagram D c hc hdis T.isTorusSystem).DiscClass x' y'} {μ' : ℤ}
    (hμ' : IsMaslovIndex (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve i)
      (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve j) φ' μ')
    {u' : C(closedBall (0 : ℂ) 1, SymmetricProductSpace (ModelSurface c) (D.d + 1))}
    (hφ' : u' ∈ moduliSpace 𝓘(ℝ, Fin (modelMultiDiagram D c hc hdis T.isTorusSystem).d → ℂ)
      (J' i j) (torus (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve i))
      (torus (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve j)) x'.1 y'.1 φ')
    (hne : ∃ z z', u' z ≠ u' z') : 1 ≤ μ' := by
  by_contra! hlt
  rcases hpq.eq_or_lt with hpq | hpq
  · obtain ⟨u, e, hu⟩ := h.exists_isPairDisc_of_mem (hs.mem_target i j hij p q 0 zero_le_one
      (by omega) u' ⟨hne, x', ⟨x, hxV, hx⟩, y', ⟨y, hyV, hy⟩, φ', μ', hμ', by omega, hφ'⟩)
    have he := ((h.exists_mem_moduliSpace_iff hT hij hx hy hu hρ).1 ⟨_, hφ'⟩).2
    rcases hT.constant_or_injective i j hij p q e he with h' | h' <;> omega
  · have := (h.index_eq_one hs hT hold hk hρ hij hx hy hxV hyV (by omega) hμ' (by omega) hφ'
      hne).1.1
    omega

omit h hs hT hold hk hρ hx hy hxV hyV in
/-- A disc of index one is not constant. -/
theorem exists_ne_of_index_eq_one {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    {P : D.PathOn} {φ : D.DiscClass x y}
    (hμ : IsMaslovIndex (range ∘ D.curve i) (range ∘ D.curve j) φ 1)
    (hu : u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) P (torus (range ∘ D.curve i))
      (torus (range ∘ D.curve j)) x.1 y.1 φ) : ∃ z z', u z ≠ u z' := by
  by_contra! hc
  exact one_ne_zero ((DiagramClasses.existsUnique_hasClassMaslovIndex (D.isCurveFamily_curve i)
    (D.isCurveFamily_curve j) (D.transverse i j hij.ne) φ).unique hμ
      (class_of_const hij hu hc).2.2.1)

omit h hs hT hold hk hρ hij hx hy hxV hyV in
/-- The translates of a disc of given multiplicity. -/
theorem comp_mem_levelDiscs {a : D.Surface} {P : D.PathOn} {n : ℤ}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : u ∈ levelDiscs P a x y n) {τ : ℝ} (hτ : |τ| < 1) :
    u.comp (diskTranslation τ hτ) ∈ levelDiscs P a x y n := by
  obtain ⟨φ, hφ, hu⟩ := hu
  obtain ⟨r, hr⟩ := GLUB.exists_translate_eq (isTranslate_comp_diskTranslation u hτ)
  exact ⟨φ, hφ, hr ▸ translate_mem_moduliSpace hu r⟩

variable {a : D.Surface} (ha : a ∉ (S.coord.coord 0).symm '' closedBall 0 2)
  (hac : a ∉ circleUnion D) {n : ℤ}
include ha hac

omit hs hxV hyV in
/-- **The discs between generators with one crossing of the torus** are those of the triple when
they are pairs, for the multiplicities at any old point away from the neck. -/
theorem IsNeckTriple.count_eq_of_mem (hpq : p = q)
    (hsrc : ∀ u ∈ levelDiscs (J i j) a x y n, ∀ z, sumTuple (u z) p ∈ Θ.source)
    (htgt : ∀ u ∈ levelDiscs (J' i j) (oldMap c a) x' y' n, ∀ z, u z ∈ Θ.target)
    (hfin : (orbits (levelDiscs (J i j) a x y n)).Finite) :
    DiscLevels.count ((modelMultiDiagram D c hc hdis T.isTorusSystem).curve i)
        ((modelMultiDiagram D c hc hdis T.isTorusSystem).curve j) (oldMap c a) (J' i j) x' y' n =
      DiscLevels.count (D.curve i) (D.curve j) a (J i j) x y n := by
  subst hpq
  rcases lt_or_ge n 0 with hn | hn
  · exact (DiscLevels.count_of_neg _ _ hn).trans (DiscLevels.count_of_neg _ _ hn).symm
  obtain ⟨hpi, hpj, -, -⟩ := h.corner_eq hT hij hx
  obtain ⟨hconst, -⟩ := hT.crossing_mem hij hpi hpj
  have h0 : T.discIndex i j p p = 0 :=
    ((hT.constant_or_injective i j hij p p _ hconst).resolve_right fun hc => by
      simpa using congrArg Subtype.val (@hc.1 ⟨1, by simp⟩ ⟨0, by simp⟩ rfl)).2
  have hpair : ∀ u ∈ levelDiscs (J i j) a x y n, ∃ u', IsPairDisc Θ u (.const _ p) u' :=
    fun u hu => exists_isPairDisc_image (hsrc u hu)
  have : Nonempty C(closedBall (0 : ℂ) 1, SymmetricProductSpace (ModelSurface c) (D.d + 1)) :=
    ⟨.const _ x'.1⟩
  choose! F hF using hpair
  have hbij : BijOn F (levelDiscs (J i j) a x y n) (levelDiscs (J' i j) (oldMap c a) x' y' n) := by
    refine ⟨fun u hu => ?_, fun u hu v hv huv => ?_, fun u' hmem' => ?_⟩
    · have hp := hF u hu
      obtain ⟨φ, ⟨hμ, hφn⟩, hφ⟩ := hu
      obtain ⟨φ', hφ'⟩ := (h.exists_mem_moduliSpace_iff hT hij hx hy hp hρ).2 ⟨⟨φ, hφ⟩, hconst⟩
      obtain ⟨h1, h2⟩ := h.class_iff hij hx hy hp hold hk hφ hφ'
      have h3 := (h1 1).1 hμ
      rw [h0, add_zero] at h3
      exact ⟨φ', ⟨h3, (h2 a ha hac n).1 hφn⟩, hφ'⟩
    · exact ((hF u hu).eq_of_isPairDisc (huv ▸ hF v hv)).1
    · obtain ⟨u, e, hp⟩ := h.exists_isPairDisc_of_mem (htgt u' hmem')
      obtain ⟨φ', ⟨hμ', hn'⟩, hu'⟩ := hmem'
      obtain ⟨-, ⟨-, he, φ, hμ, hu⟩ | ⟨-, -, he, hinj⟩⟩ := h.index_eq_one_of_pair hT hij hx hy hp
        hold hk hρ h0.ge hμ' le_rfl hu' (exists_ne_of_index_eq_one hij hμ' hu')
      · have hmem : u ∈ levelDiscs (J i j) a x y n :=
          ⟨φ, ⟨hμ, ((h.class_iff hij hx hy hp hold hk hu hu').2 a ha hac n).2 hn'⟩, hu⟩
        refine ⟨u, hmem, ContinuousMap.ext fun z => ?_⟩
        rw [(hF u hmem).apply, hp.apply, he]
        rfl
      · have := congrArg (fun z : closedBall (0 : ℂ) 1 => (z : ℂ).im) (hinj
          ((he.1.1 ⟨-Complex.I, by simp⟩ rfl).trans (he.1.2.1 ⟨Complex.I, by simp⟩ rfl).symm))
        norm_num at this
  have horb := bijOn_orbits hbij fun u hu τ hτ => ?_
  · rw [count_eq_ncard_orbits hij.ne (D.notMem_circle hac) hn hfin, horb.ncard_eq]
    exact count_eq_ncard_orbits hij.ne ((modelMultiDiagram D c hc hdis
      T.isTorusSystem).notMem_circle (oldMap_notMem_circleUnion T.isTorusSystem
        (h.mem_oldMap_source ha) hac)) hn (horb.finite_iff_finite.1 hfin)
  · have hmem := comp_mem_levelDiscs hu hτ
    refine ⟨hmem, ContinuousMap.ext fun z => ?_⟩
    rw [(hF _ hmem).apply, ContinuousMap.comp_apply, ContinuousMap.comp_apply, (hF u hu).apply]
    rfl

/-- The discs between generators with one crossing of the torus are those of the triple when the low
discs are pairs. -/
theorem IsNeckTriple.count_eq (hpq : p = q) (hfin : (orbits (levelDiscs (J i j) a x y n)).Finite) :
    DiscLevels.count ((modelMultiDiagram D c hc hdis T.isTorusSystem).curve i)
        ((modelMultiDiagram D c hc hdis T.isTorusSystem).curve j) (oldMap c a) (J' i j) x' y' n =
      DiscLevels.count (D.curve i) (D.curve j) a (J i j) x y n := by
  obtain ⟨hpi, hpj, -, -⟩ := h.corner_eq hT hij hx
  have h0 : T.discIndex i j p q = 0 := by
    subst hpq
    exact ((hT.constant_or_injective i j hij p p _ (hT.crossing_mem hij hpi hpj).1).resolve_right
      fun hc => by simpa using congrArg Subtype.val (@hc.1 ⟨1, by simp⟩ ⟨0, by simp⟩ rfl)).2
  exact h.count_eq_of_mem hT hold hk hρ hij hx hy ha hac hpq
    (fun u ⟨φ, ⟨hμ, _⟩, hu⟩ => hs.mem_source i j hij u
      ⟨exists_ne_of_index_eq_one hij hμ hu, x, hxV, y, hyV, φ, 1, hμ, le_rfl, hu⟩ p hpi hpj)
    (fun u' ⟨φ', ⟨hμ', _⟩, hu'⟩ => hs.mem_target i j hij p q 1 le_rfl (by omega) u'
      ⟨exists_ne_of_index_eq_one hij hμ' hu', x', ⟨x, hxV, hx⟩, y', ⟨y, hyV, hy⟩, φ', 1, hμ',
        le_rfl, hu'⟩) hfin

omit hs hxV hyV in
/-- **The discs between generators with different crossings of the torus** cancel when they are
pairs. -/
theorem IsNeckTriple.count_eq_zero_of_mem (hpq : p ≠ q)
    (htgt : ∀ u ∈ levelDiscs (J' i j) (oldMap c a) x' y' n, ∀ z, u z ∈ Θ.target) :
    DiscLevels.count ((modelMultiDiagram D c hc hdis T.isTorusSystem).curve i)
      ((modelMultiDiagram D c hc hdis T.isTorusSystem).curve j) (oldMap c a) (J' i j) x' y' n =
      0 := by
  rcases lt_or_ge n 0 with hn | hn
  · exact DiscLevels.count_of_neg _ _ hn
  -- a disc is the pair of a generator and a disc of the torus
  have hcase : ∀ u' ∈ levelDiscs (J' i j) (oldMap c a) x' y' n, x = y ∧ ∃ e ∈ T.discs i j p q,
        (∃ z w, e z ≠ e w) ∧ IsPairDisc Θ (.const _ x.1) e u' := fun u' hmem' => by
    obtain ⟨u, e, hp⟩ := h.exists_isPairDisc_of_mem (htgt u' hmem')
    obtain ⟨φ', ⟨hμ', hn'⟩, hu'⟩ := hmem'
    have hd := hT.constant_or_injective i j hij p q e
      ((h.exists_mem_moduliSpace_iff hT hij hx hy hp hρ).1 ⟨_, hu'⟩).2
    obtain ⟨-, ⟨hpq', -⟩ | ⟨hxy, hux, he, hinj⟩⟩ := h.index_eq_one_of_pair hT hij hx hy hp hold hk
      hρ (by omega) hμ' le_rfl hu' (exists_ne_of_index_eq_one hij hμ' hu')
    · exact absurd hpq' hpq
    · obtain rfl : u = .const _ x.1 := ContinuousMap.ext hux
      exact ⟨hxy, e, he, ⟨⟨1, by simp⟩, ⟨0, by simp⟩, fun h => by
        simpa using congrArg Subtype.val (hinj h)⟩, hp⟩
  suffices key : (orbits (levelDiscs (J' i j) (oldMap c a) x' y' n)).Finite ∧
      Even (orbits (levelDiscs (J' i j) (oldMap c a) x' y' n)).ncard by
    exact (count_eq_ncard_orbits hij.ne ((modelMultiDiagram D c hc hdis
      T.isTorusSystem).notMem_circle (oldMap_notMem_circleUnion T.isTorusSystem
        (h.mem_oldMap_source ha) hac)) hn key.1).trans ((ZMod.natCast_eq_zero_iff_even).2 key.2)
  rcases (levelDiscs (J' i j) (oldMap c a) x' y' n).eq_empty_or_nonempty with hem | ⟨u₀, hu₀⟩
  · rw [hem, orbits, image_empty, ncard_empty]
    exact ⟨finite_empty, by simp⟩
  obtain ⟨rfl, e₀, -, -, hp₀⟩ := hcase u₀ hu₀
  obtain ⟨φ₀, ⟨-, hn₀⟩, hφ₀⟩ := hu₀
  obtain ⟨⟨φ, hφ⟩, -⟩ := (h.exists_mem_moduliSpace_iff hT hij hx hy hp₀ hρ).1 ⟨φ₀, hφ₀⟩
  have hφn := ((h.class_iff hij hx hy hp₀ hold hk hφ hφ₀).2 a ha hac n).2 hn₀
  have hφ0 := (class_of_const hij hφ fun _ _ => rfl).2.2.1
  have : Nonempty C(closedBall (0 : ℂ) 1, SymmetricProductSpace (ModelSurface c) (D.d + 1)) :=
    ⟨.const _ x'.1⟩
  have hpair : ∀ e ∈ T.discs i j p q, ∃ u', IsPairDisc Θ (.const _ x.1) e u' := fun e he =>
    exists_isPairDisc_image fun z =>
      (h.apply_of_mem_torus x.2.1 (hT.mem_crossNbhd i j hij p q e he z)).1
  choose! F hF using hpair
  have hbij : BijOn F {e ∈ T.discs i j p q | ∃ z w, e z ≠ e w}
      (levelDiscs (J' i j) (oldMap c a) x' y' n) := by
    refine ⟨fun e ⟨he, z, w, hzw⟩ => ?_, fun e he f hf hef => ?_, fun u' hu' => ?_⟩
    · obtain ⟨φ', hφ'⟩ := (h.exists_mem_moduliSpace_iff hT hij hx hy (hF e he) hρ).2 ⟨⟨φ, hφ⟩, he⟩
      obtain ⟨h1, h2⟩ := h.class_iff hij hx hy (hF e he) hold hk hφ hφ'
      have h3 := (h1 0).1 hφ0
      rw [((hT.constant_or_injective i j hij p q e he).resolve_left fun hc => hzw (hc.1 z w)).2,
        zero_add] at h3
      exact ⟨φ', ⟨h3, (h2 a ha hac n).1 hφn⟩, hφ'⟩
    · exact ((hF e he.1).eq_of_isPairDisc (hef ▸ hF f hf.1)).2
    · obtain ⟨-, e, he, hne, hp⟩ := hcase u' hu'
      refine ⟨e, ⟨he, hne⟩, ContinuousMap.ext fun z => ?_⟩
      rw [(hF e he).apply, hp.apply]
  have horb := bijOn_orbits hbij fun e ⟨he, z, w, hzw⟩ τ hτ => ?_
  · exact ⟨horb.finite_iff_finite.1 (hT.finite i j hij p q), horb.ncard_eq ▸ hT.even i j hij p q⟩
  · have hmem := MarkedCircles.comp_mem_discs he hτ
    have hinj := (corners_of_isTranslate (isTranslate_comp_diskTranslation e hτ)).2
      ((hT.constant_or_injective i j hij p q e he).resolve_left fun hc => hzw (hc.1 z w)).1
    refine ⟨⟨hmem, ⟨1, by simp⟩, ⟨0, by simp⟩, fun h => by
      simpa using congrArg Subtype.val (hinj h)⟩, ContinuousMap.ext fun z => ?_⟩
    rw [(hF _ hmem).apply, ContinuousMap.comp_apply, ContinuousMap.comp_apply, (hF e he).apply]
    rfl

/-- The discs between generators with different crossings of the torus cancel when the low discs are
pairs. -/
theorem IsNeckTriple.count_eq_zero (hpq : p ≠ q) (h0 : 0 ≤ T.discIndex i j p q) (n : ℤ) :
    DiscLevels.count ((modelMultiDiagram D c hc hdis T.isTorusSystem).curve i)
      ((modelMultiDiagram D c hc hdis T.isTorusSystem).curve j) (oldMap c a) (J' i j) x' y' n =
      0 :=
  h.count_eq_zero_of_mem hT hold hk hρ hij hx hy ha hac hpq fun u' ⟨φ', ⟨hμ', _⟩, hu'⟩ =>
    hs.mem_target i j hij p q 1 le_rfl (by omega) u' ⟨exists_ne_of_index_eq_one hij hμ' hu', x',
      ⟨x, hxV, hx⟩, y', ⟨y, hyV, hy⟩, φ', 1, hμ', le_rfl, hu'⟩

end FurtherProofs.NeckTriangles

end
