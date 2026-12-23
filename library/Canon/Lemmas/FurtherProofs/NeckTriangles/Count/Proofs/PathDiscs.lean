/-
The discs of a long neck of index at most one.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.Triangle.Proofs.ClassParity
import Canon.Lemmas.FurtherProofs.NeckTriangles.Count.Proofs.PathClasses
import Canon.Lemmas.FurtherProofs.NeckTriangles.Count.Proofs.PathRegular
import Canon.Lemmas.FurtherProofs.NeckTriangles.Count.Proofs.ThinDiscs
import Canon.Lemmas.FurtherProofs.NeckTriangles.ModelCorners

/-!
# The discs of a long neck

A disc of a path of a long neck on a triple that is a pair of a disc of the surface and one of the
torus is a disc of the path exactly when its parts are discs of the path of the triple and of the
torus.  When the discs of the torus are simple and its corners have index at least zero, such a disc
of index at most one that is not constant has index one and is regular, and one of its parts is
constant.

## Main results

* `FurtherProofs.NeckTriangles.IsNeckTriple.exists_mem_moduliSpace_iff`: the discs of a path.
* `FurtherProofs.NeckTriangles.IsNeckTriple.class_iff`: their indices and multiplicities.
* `FurtherProofs.NeckTriangles.IsNeckTriple.index_eq_one_of_pair`: those of index at most one.
-/

open Set Metric Topology Filter SymmetricProductSpace HeegaardFloer

open scoped Manifold ContDiff ENNReal NNReal

noncomputable section

namespace FurtherProofs.NeckTriangles

open FloerAnalysis FloerAnalysis.Stab

variable {D : MultiDiagram 3} {Δ : MultiAnalyticData D} {J : Fin 3 → Fin 3 → D.PathOn}
  {K : D.FamilyOn} {V : ∀ i j, Set (D.Generator i j)} {T : MarkedCircles}
  {S : TripleSetup Δ J K V T} {B : ℝ} {C : ℝ≥0} {O : Set (SymmetricProductSpace D.Surface D.d)}
  {ρ t : ℝ} {χ : AngleTorus → ℝ} {c : BoundaryCoordinates D.Surface 1}
  {hc : (c.coord 0).target = ball 0 4}
  {hdis : Disjoint (c.coord 0).source (circleUnion D ∪ range D.w)} {β : ℂ → ℝ}
  {Δ' : MultiAnalyticData (modelMultiDiagram D c hc hdis T.isTorusSystem)}
  {J' : Fin 3 → Fin 3 → (modelMultiDiagram D c hc hdis T.isTorusSystem).PathOn}
  {K' : (modelMultiDiagram D c hc hdis T.isTorusSystem).FamilyOn}
  {Θ : OpenPartialHomeomorph (SymmetricProductSpace (D.Surface ⊕ AngleTorus) (D.d + 1))
    (SymmetricProductSpace (ModelSurface c) (D.d + 1))}
  (h : IsNeckTriple S B C O ρ t χ c hc hdis β Δ' J' K' Θ) (hT : T.HasSimpleDiscs)
  {i j : Fin 3} (hij : i < j) {x y : D.Generator i j} {p q : AngleTorus}
  {x' y' : (modelMultiDiagram D c hc hdis T.isTorusSystem).Generator i j}
  (hx : x'.1 = gluePoint (oldMap c) (x.1, newMap c p))
  (hy : y'.1 = gluePoint (oldMap c) (y.1, newMap c q))

/-- A crossing of two of the circles is near the cross. -/
theorem MarkedCircles.HasSimpleDiscs.crossing_mem (hT : T.HasSimpleDiscs) (hij : i < j)
    (hi : p ∈ range (T.circle i)) (hj : p ∈ range (T.circle j)) :
    .const _ p ∈ T.discs i j p p ∧ p ∈ crossNbhd 1 := by
  have h : ContinuousMap.const _ p ∈ T.discs i j p p := by
    refine ⟨⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => hi, fun _ _ _ => hj⟩, fun z _ => ?_⟩
    have he : diskExtension (ContinuousMap.const (closedBall (0 : ℂ) 1) p) = fun _ => p :=
      funext fun z => by
        rw [diskExtension]
        split_ifs <;> rfl
    exact he ▸ mdifferentiableAt_const
  exact ⟨h, hT.mem_crossNbhd i j hij p p _ h ⟨0, by simp⟩⟩

include h hT hij hx in
/-- **A corner of the model** is the image of the pair of its parts. -/
theorem IsNeckTriple.corner_eq : p ∈ range (T.circle i) ∧ p ∈ range (T.circle j) ∧
    sumTuple x.1 p ∈ Θ.source ∧ Θ (sumTuple x.1 p) = x'.1 := by
  have hi := mem_range_of_gluePoint_mem_torus (hc := hc) (hdis := hdis) T.isTorusSystem x.2.1
    (hx ▸ x'.2.1)
  have hj := mem_range_of_gluePoint_mem_torus (hc := hc) (hdis := hdis) T.isTorusSystem x.2.1
    (hx ▸ x'.2.2)
  have := h.apply_of_mem_torus x.2.1 (hT.crossing_mem hij hi hj).2
  exact ⟨hi, hj, this.1, this.2.trans hx.symm⟩

variable {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
  {e : C(closedBall (0 : ℂ) 1, AngleTorus)}
  {u' : C(closedBall (0 : ℂ) 1, SymmetricProductSpace (ModelSurface c) (D.d + 1))}
  (hu : IsPairDisc Θ u e u')
include h hT hij hx hy hu

/-- **The discs of a path of the model** that are pairs are the pairs of a disc of the path of the
triple and a disc of the torus. -/
theorem IsNeckTriple.exists_mem_moduliSpace_iff (hρ : ρ ≤ 2 * T.radius) :
    (∃ φ', u' ∈ moduliSpace 𝓘(ℝ, Fin (modelMultiDiagram D c hc hdis T.isTorusSystem).d → ℂ) (J' i j)
      (torus (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve i))
      (torus (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve j)) x'.1 y'.1 φ') ↔
      (∃ φ, u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) (J i j) (torus (range ∘ D.curve i))
        (torus (range ∘ D.curve j)) x.1 y.1 φ) ∧ e ∈ T.discs i j p q := by
  obtain ⟨-, -, hxs, hxv⟩ := h.corner_eq hT hij hx
  obtain ⟨-, -, hys, hyv⟩ := h.corner_eq hT hij hy
  have hJ : (Δ.pairData i j hij.ne).IsPath (J i j) :=
    haveI : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
    (S.regular_path i j hij).path
  have hW := h.isWhitneyDisk_iff hu hxs hys i j
  rw [hxv, hyv] at hW
  constructor
  · rintro ⟨_, -, hW', rfl, hol⟩
    obtain ⟨hWu, hWe⟩ := hW.1 hW'
    have he : e ∈ T.discs i j p q := ⟨hWe, ((h.isHolomorphicDisk_iff hu hij).1 hol).2⟩
    refine ⟨⟨_, hJ.1, hWu, rfl, (h.isHolomorphicDisk_iff_of_isDisc hu hρ hij ⟨⟨p, q, ?_, hWe⟩,
      he.2⟩).1 hol⟩, he⟩
    rcases hT.constant_or_injective i j hij p q e he with h' | h' <;> omega
  · rintro ⟨⟨_, -, hWu, rfl, hol⟩, he⟩
    refine ⟨_, (h.path i j hij).1, hW.2 ⟨hWu, he.1⟩, rfl, (h.isHolomorphicDisk_iff_of_isDisc hu hρ
      hij ⟨⟨p, q, ?_, he.1⟩, he.2⟩).2 hol⟩
    rcases hT.constant_or_injective i j hij p q e he with h' | h' <;> omega

omit hT in
/-- **The classes of a pair**: the multiplicity at an old point away from the neck is that of the
first part, and the index is the sum of its index and that of the corners in the torus. -/
theorem IsNeckTriple.class_iff {b : ℕ → ℕ} (hold : T.HasOldDiscs b) (hk : D.k = 1)
    {φ : D.DiscClass x y} {φ' : (modelMultiDiagram D c hc hdis T.isTorusSystem).DiscClass x' y'}
    (hφ : u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) (J i j) (torus (range ∘ D.curve i))
      (torus (range ∘ D.curve j)) x.1 y.1 φ)
    (hφ' : u' ∈ moduliSpace 𝓘(ℝ, Fin (modelMultiDiagram D c hc hdis T.isTorusSystem).d → ℂ)
      (J' i j) (torus (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve i))
      (torus (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve j)) x'.1 y'.1 φ') :
    (∀ μ, IsMaslovIndex (range ∘ D.curve i) (range ∘ D.curve j) φ μ ↔
      IsMaslovIndex (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve i)
        (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve j) φ'
        (μ + T.discIndex i j p q)) ∧
    ∀ a ∉ (S.coord.coord 0).symm '' closedBall 0 2, a ∉ circleUnion D → ∀ n,
      IsClassMultiplicity (range ∘ D.curve i) (range ∘ D.curve j) a φ n ↔
        IsClassMultiplicity (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve i)
          (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve j) (oldMap c a) φ' n := by
  obtain ⟨-, hW, rfl, -⟩ := hφ
  obtain ⟨-, hW', rfl, -⟩ := hφ'
  obtain ⟨f, hf⟩ := exists_isDomain (Quot.mk _ ⟨u, hW⟩ : D.DiscClass x y)
  obtain ⟨g, hg⟩ := exists_isDomain (Quot.mk _ ⟨u', hW'⟩ :
    (modelMultiDiagram D c hc hdis T.isTorusSystem).DiscClass x' y')
  obtain ⟨μ₀, hμ₀, h₀⟩ := DiagramClasses.existsUnique_hasClassMaslovIndex
    (D.isCurveFamily_curve i) (D.isCurveFamily_curve j) (D.transverse i j hij.ne)
    (Quot.mk _ ⟨u, hW⟩ : D.DiscClass x y)
  obtain ⟨μ₁, hμ₁, h₁⟩ := DiagramClasses.existsUnique_hasClassMaslovIndex
    ((modelMultiDiagram D c hc hdis T.isTorusSystem).isCurveFamily_curve i)
    ((modelMultiDiagram D c hc hdis T.isTorusSystem).isCurveFamily_curve j)
    ((modelMultiDiagram D c hc hdis T.isTorusSystem).transverse i j hij.ne)
    (Quot.mk _ ⟨u', hW'⟩ : (modelMultiDiagram D c hc hdis T.isTorusSystem).DiscClass x' y')
  obtain ⟨rfl, hgf⟩ := h.discIndex_eq_of_pair hu hold hk hij hx hy hW hW' hf hg hμ₀ hμ₁
  refine ⟨fun μ => ⟨fun h' => h₀ μ h' ▸ hμ₁, fun h' => ?_⟩, fun a ha hac n => ?_⟩
  · rw [add_right_cancel (h₁ _ h')]
    exact hμ₀
  · rw [hf _ (mem_offCurves_of_notMem_circleUnion hac),
      hg _ (mem_offCurves_of_notMem_circleUnion
        (oldMap_notMem_circleUnion T.isTorusSystem (h.mem_oldMap_source ha) hac))]
    exact Eq.congr_right (hgf _ ha hac).symm

omit h hT hx hy hu in
/-- The class of a constant disc has index zero and no multiplicities. -/
theorem class_of_const {φ : D.DiscClass x y} {P : D.PathOn}
    (hφ : u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) P (torus (range ∘ D.curve i))
      (torus (range ∘ D.curve j)) x.1 y.1 φ) (hcon : ∀ z z', u z = u z') :
    x = y ∧ (∀ z, u z = x.1) ∧ IsMaslovIndex (range ∘ D.curve i) (range ∘ D.curve j) φ 0 ∧
      ∀ a ∉ circleUnion D,
        IsClassMultiplicity (range ∘ D.curve i) (range ∘ D.curve j) a φ 0 := by
  obtain ⟨-, hW, rfl, -⟩ := hφ
  have hux : ∀ z, u z = x.1 := fun z => (hcon z ⟨-Complex.I, by simp⟩).trans (hW.1 _ rfl)
  obtain rfl : x = y := Subtype.ext ((hux ⟨Complex.I, by simp⟩).symm.trans (hW.2.1 _ rfl))
  obtain rfl : u = ContinuousMap.const _ x.1 := ContinuousMap.ext hux
  refine ⟨rfl, fun _ => rfl, ?_, fun a ha => ?_⟩
  · rw [show (Quot.mk _ ⟨_, hW⟩ : D.DiscClass x x) =
      (WhitneyPath.classEquiv x.2 x.2).symm (Path.Homotopic.Quotient.refl _) from
        ((Equiv.symm_apply_eq _).2 rfl).symm]
    exact MaslovSplice.maslovIndex_refl (D.isCurveFamily_curve i) (D.isCurveFamily_curve j)
      (D.transverse i j hij.ne) x.2
  · exact hasClassMultiplicity_zero_of_notMem_points hW fun _ =>
      FloerAnalysis.notMem_points_of_mem_torus (D.notMem_circle ha i) x.2.1

/-- **The discs of the model of index at most one** that are pairs and not constant, between corners
of the torus of index at least zero, have index one and are regular.  They are the pairs of a disc
of index one of the triple with a crossing of the torus, and those of a generator of the triple with
a disc of the torus that is not constant. -/
theorem IsNeckTriple.index_eq_one_of_pair {b : ℕ → ℕ} (hold : T.HasOldDiscs b) (hk : D.k = 1)
    (hρ : ρ ≤ 2 * T.radius) (hpq : 0 ≤ T.discIndex i j p q)
    {φ' : (modelMultiDiagram D c hc hdis T.isTorusSystem).DiscClass x' y'} {μ' : ℤ}
    (hμ' : IsMaslovIndex (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve i)
      (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve j) φ' μ') (hμ1 : μ' ≤ 1)
    (hφ' : u' ∈ moduliSpace 𝓘(ℝ, Fin (modelMultiDiagram D c hc hdis T.isTorusSystem).d → ℂ)
      (J' i j) (torus (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve i))
      (torus (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve j)) x'.1 y'.1 φ')
    (hne : ∃ z z', u' z ≠ u' z') :
    haveI : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
    (μ' = 1 ∧ TR.IsRegularDisc 3 (J' i j)
      (torus (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve i))
      (torus (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve j)) x'.1 y'.1 u') ∧
    ((p = q ∧ (∀ z, e z = p) ∧ ∃ φ : D.DiscClass x y,
        IsMaslovIndex (range ∘ D.curve i) (range ∘ D.curve j) φ 1 ∧
        u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) (J i j) (torus (range ∘ D.curve i))
          (torus (range ∘ D.curve j)) x.1 y.1 φ) ∨
      x = y ∧ (∀ z, u z = x.1) ∧ e ∈ T.discs i j p q ∧ Function.Injective e) := by
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  have h2 : (2 : ℝ≥0∞) < 3 := by norm_num
  have h3 : (3 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  obtain ⟨hpi, hpj, hxs, hxv⟩ := h.corner_eq hT hij hx
  obtain ⟨-, -, hys, hyv⟩ := h.corner_eq hT hij hy
  obtain ⟨⟨φ, hφ⟩, he⟩ := (h.exists_mem_moduliSpace_iff hT hij hx hy hu hρ).1 ⟨_, hφ'⟩
  have hcl := (h.class_iff hij hx hy hu hold hk hφ hφ').1
  obtain ⟨-, hW, -, -⟩ := id hφ
  have huniq : ∀ μ, IsMaslovIndex (range ∘ D.curve i) (range ∘ D.curve j) φ μ →
      μ' = μ + T.discIndex i j p q := fun μ hμ => (DiagramClasses.existsUnique_hasClassMaslovIndex
    ((modelMultiDiagram D c hc hdis T.isTorusSystem).isCurveFamily_curve i)
    ((modelMultiDiagram D c hc hdis T.isTorusSystem).isCurveFamily_curve j)
    ((modelMultiDiagram D c hc hdis T.isTorusSystem).transverse i j hij.ne) φ').unique hμ'
      ((hcl μ).1 hμ)
  have hsimple := hT.constant_or_injective i j hij p q e he
  by_cases hcon : ∀ z z', u z = u z'
  · obtain ⟨rfl, hux, h0, -⟩ := class_of_const hij hφ hcon
    obtain ⟨hinj, hd⟩ := hsimple.resolve_left fun hc => by
      obtain ⟨z, z', hz⟩ := hne
      exact hz (by rw [hu.apply, hu.apply, hcon z z', hc.1 z z'])
    have hreg := h.isRegularDisc_of_const_surface hu hij hρ h2 h3 x hux ⟨⟨p, q, hd.le, he.1⟩, he.2⟩
      hinj he.1
    rw [hxv, hyv] at hreg
    exact ⟨⟨by rw [huniq 0 h0, hd, zero_add], hreg⟩, Or.inr ⟨rfl, hux, he, hinj⟩⟩
  · push Not at hcon
    have hr := S.regular_path i j hij
    obtain ⟨μ, hμ, -⟩ := DiagramClasses.existsUnique_hasClassMaslovIndex
      (D.isCurveFamily_curve i) (D.isCurveFamily_curve j) (D.transverse i j hij.ne) φ
    have h1 := hr.hasPositiveIndex h2 h3 x y φ u hφ hcon μ hμ
    have h4 := huniq μ hμ
    obtain ⟨hec, -⟩ := hsimple.resolve_right fun hc => by omega
    have hep : ∀ z, e z = p := fun z => (hec z ⟨-Complex.I, by simp⟩).trans (he.1.1 _ rfl)
    obtain rfl : p = q := (hep ⟨Complex.I, by simp⟩).symm.trans (he.1.2.1 _ rfl)
    have hreg := h.isRegularDisc_of_const_torus hu hij hρ h2 h3 hpi hpj hep hW
      (hr.isMinusRegular x y φ u hφ (by
        by_contra! hc
        obtain ⟨z, z', hz⟩ := hcon
        exact hz ((hc z).trans (hc z').symm)))
    rw [hxv, hyv] at hreg
    obtain rfl : μ = 1 := by omega
    exact ⟨⟨by omega, hreg⟩, Or.inl ⟨rfl, hep, φ, hμ, hφ⟩⟩

end FurtherProofs.NeckTriangles

end
