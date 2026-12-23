/-
Triples of a family and a small translate are unital near the complex structure.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.TopClass.Proofs.BandTop
import Canon.Lemmas.FurtherTheory.FloerNaturality.Translate.Proofs.WaveTranslate
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Invariant.Proofs.Relation
import Canon.Lemmas.FurtherTheory.Naturality.Proofs.StepChainMap
import Canon.Lemmas.FloerAnalysis.Flavours.HatLevel
import Canon.Lemmas.FloerAnalysis.MINUS.Triangle.LevelEquivalence
import Canon.Lemmas.FurtherProofs.FloerNaturality.TopConstant.Proofs.Triples

/-!
# Small translates near the complex structure

For a family of circles, another family and a small translate of the second one, the triangles at
the top of the translate are an isomorphism of hat complexes at regular paths near the complex
structure.  So the triple is unital there.

## Main results

* `FurtherProofs.FloerNaturality.IsBlock.exists_nhds_forall_hasUnit`: the triple.
-/

open Set Function Filter Topology HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
  FloerTheory.AbsoluteGrading FloerAnalysis.FlavourLevels
open FloerAnalysis.Isotopy (IsBandFamily IsDiagramFamily bandCurve topPoint withCircles)
open scoped Manifold ENNReal TensorProduct

noncomputable section

namespace FurtherProofs.FloerNaturality

/-- The top of a family of circles and a small translate of it: the relative degrees have their
largest value there alone. -/
theorem exists_top_of_lower_upper {E : PointedDiagram} {G : Fin E.d → ℝ × ℝ → E.Surface}
    {v v' : ℝ × ℝ} (hk : E.k = 1) (hG : IsBandFamily (range E.w) G) (hv : |v.1| + |v.2| < 1)
    (hv' : |v'.1| + |v'.2| < 1) (hne : v ≠ v') (hl : E.lower = bandCurve G v)
    (hu : E.upper = bandCurve G v') :
    ∃ (gr : E.Generator → ℤ) (θ : E.Generator), θ.1 = SymmetricProductSpace.mk (topPoint G v v') ∧
      (∀ x y m, E.HasDegreeDifference x y m ↔ m = gr x - gr y) ∧ ∀ y, y ≠ θ → gr y < gr θ := by
  have key : ∀ (a c : Fin E.d → Circle → E.Surface) (ha : IsDiagramFamily E a)
      (hc : IsDiagramFamily E c) (hx : CurveFamily.Crosses a c), a = bandCurve G v →
      c = bandCurve G v' → ∃ (gr : (withCircles ha hc hx).Generator → ℤ)
        (θ : (withCircles ha hc hx).Generator), θ.1 = SymmetricProductSpace.mk (topPoint G v v') ∧
        (∀ x y m, (withCircles ha hc hx).HasDegreeDifference x y m ↔ m = gr x - gr y) ∧
          ∀ y, y ≠ θ → gr y < gr θ := by
    rintro _ _ ha hc hx rfl rfl
    obtain ⟨-, gr, θ, hθ, hgr, hmax, -⟩ := exists_top_of_waves hk hG hv hv' hne ha hc hx
    exact ⟨gr, θ, hθ, hgr, hmax⟩
  exact key _ _ (Isotopy.isDiagramFamily_lower E) (Isotopy.isDiagramFamily_upper E) E.transverse hl
    hu

variable [Fact (1 ≤ (3 : ℝ≥0∞))] {N : ℕ}
  {T : ∀ E : PointedDiagram, Submodule (ZMod 2) (E.Generator →₀ ZMod 2)} {D : MultiDiagram N}
  (h : IsBlock D) (hT : IsTopChoice T) (Δ : MultiAnalyticData D) {i j l : Fin N} (hij : i ≠ j)
  (hjl : j ≠ l) (hil : i ≠ l) {G : Fin D.d → ℝ × ℝ → D.Surface} {v v' : ℝ × ℝ}
  (hw : IsWaveTranslate D G v v' i j l)

include h hT hjl hw in
/-- **The top of a small translate** is a top cycle at all regular paths, in all multiplicities. -/
theorem IsBlock.exists_isTopIn_single {Q : D.PathOn} (hQ : Δ.IsRegularPath 3 j l hjl Q)
    (m : Fin D.k) :
    ∃ θ : D.Generator j l, θ.1 = SymmetricProductSpace.mk (topPoint G v v') ∧
      IsTopIn ((D.pair j l hjl).hatDifferential Q) (T (D.pair j l hjl)) (Finsupp.single θ 1) ∧
      ∀ y k, DiscLevels.count (D.curve j) (D.curve l) (D.w m) Q θ y k = 0 := by
  obtain ⟨B, -, hwB, hG, -⟩ := hw.marks
  have hG' : IsBandFamily (range D.w) G :=
    ⟨hG.isBand, hG.eq_of_apply_eq, fun i p hp hp' => hG.notMem i p hp (hwB hp')⟩
  obtain ⟨gr, θ, hθ, hgr, hmax⟩ := exists_top_of_lower_upper (E := D.pair j l hjl) h.k_eq hG'
    hw.lt_one hw.lt_one' hw.ne hw.curve_eq hw.curve_eq'
  have : Subsingleton (Fin D.k) := by rw [h.k_eq]; infer_instance
  have : Finite (D.Generator j l) := (D.pair j l hjl).finite_generator
  -- the top cycle is the top
  obtain ⟨t, ht⟩ := (h.hasOneTop hT Δ hjl hQ).exists_isTopIn
  have hsupp := (Finsupp.mem_supported _ _).1 (hT.waves h.k_eq hG' hw.lt_one hw.lt_one' hw.ne
    hw.curve_eq hw.curve_eq' ht.mem)
  have htθ : t = Finsupp.single θ (t θ) := Finsupp.ext fun y => by
    classical
    rw [Finsupp.single_apply]
    split_ifs with e
    · rw [e]
    · by_contra hne
      exact e (Subtype.ext (hθ.trans (hsupp (Finsupp.mem_support_iff.2 hne)).symm))
  have hone : t θ = 1 := by
    rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) (t θ) with e | e
    · rw [e, Finsupp.single_zero] at htθ
      exact absurd (htθ ▸ zero_mem _) ht.notMem_range
    · exact e
  rw [hone] at htθ
  refine ⟨θ, hθ, htθ ▸ ht, fun y k => ?_⟩
  -- the degrees leave no disc
  by_contra hne
  have hne' := hne
  simp only [levelCount] at hne'
  split_ifs at hne' with hn
  · exact absurd rfl hne'
  obtain ⟨φ, hμ, ⟨-, hk'⟩, -⟩ := HatDifferential.exists_class_of_diskCount_ne_zero hne'
  have hd := (hgr _ _ _).1 (hasDegreeDifference_of_class (D := D.pair j l hjl) h.k_eq m φ hμ
    ((hk' k).2 rfl))
  have hy : y ≠ θ := fun e => by subst e; omega
  have := hmax y hy
  obtain rfl : k = 0 := by omega
  refine hne ((MinusTriangle.levelCount_zero D.w m Q θ y).symm.trans ?_)
  exact DFunLike.congr_fun (htθ ▸ ht.map_eq_zero) y

omit [Fact (1 ≤ (3 : ℝ≥0∞))] in
/-- One function on pairs has three given values. -/
theorem exists_paths_eq {i j l : Fin N} (hij : i ≠ j) (hjl : j ≠ l) (P Q R : D.PathOn) :
    ∃ L : Fin N → Fin N → D.PathOn, L i j = P ∧ L j l = Q ∧ L i l = R := by
  refine ⟨fun a b => if a = j then Q else if b = j then P else R, ?_, ?_, ?_⟩
  · simp [hij]
  · simp
  · simp [hij, hjl.symm]

include h hT hw in
/-- **A small translate makes a unital triple** at regular paths near the complex structure. -/
theorem IsBlock.exists_nhds_forall_hasUnit :
    ∃ O ∈ 𝓝 (complexStructurePath (d := D.d) (SymmetricProductSpace D.Surface D.d)),
      ∀ P Q R : D.PathOn, P ∈ O → Q ∈ O → R ∈ O → Δ.IsRegularPath 3 i j hij P →
        Δ.IsRegularPath 3 j l hjl Q → Δ.IsRegularPath 3 i l hil R →
          HasUnit T Δ hij hjl hil P Q R := by
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  have hp' : (3 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  have : Subsingleton (Fin D.k) := by rw [h.k_eq]; infer_instance
  have := (D.pair i j hij).finite_generator
  have := (D.pair i l hil).finite_generator
  let m : Fin D.k := ⟨0, by rw [h.k_eq]; exact one_pos⟩
  obtain ⟨Q₀, -, -, hQ₀⟩ := (Δ.pairData j l hjl).exists_generic_near_complexStructure
    (Δ.holdsForGenericPath_isRegularPath hp hp' hjl) univ_mem
  obtain ⟨θ, hθ, -⟩ := h.exists_isTopIn_single hT Δ hjl hw hQ₀ m
  obtain ⟨O, hO, key⟩ := hw.exists_nhds_forall_bijective hij hjl hil hθ Δ h.k_eq m
    (F := Flavour.hat) (S := univ) (S' := univ) (fun _ _ _ => Iff.rfl)
    (fun _ _ _ => iff_of_true trivial trivial)
    (.inl ⟨⟨0, fun i hi => (show i = 0 from hi).ge⟩,
      hasDomainAntichain_of_isAdmissible (h.isAdmissible.pair hij) _⟩)
  refine ⟨O, hO, fun P Q R hPO hQO hRO hP hQ hR => ?_⟩
  obtain ⟨θ', hθ', htop, hcount⟩ := h.exists_isTopIn_single hT Δ hjl hw hQ m
  obtain rfl : θ' = θ := Subtype.ext (hθ'.trans hθ.symm)
  obtain ⟨L, rfl, rfl, rfl⟩ := exists_paths_eq hij hjl P Q R
  obtain ⟨K, -, hK, -, hbij, -⟩ := key L hPO hQO hRO hP hQ hR hcount _ fun S hS =>
    Δ.holdsForGenericTriangleFamily_hasRegularTriangles hij hjl hil hP.path hQ.path hR.path hp hp'
      (fun S _ => Δ.hasTriangleCoefficients hij hjl _ _ _ S)
      (fun S _ => Δ.hasTriangleFredholm hij hjl hil hP.path hQ.path hR.path hp hp' S) S hS
  refine ⟨K, hK, (h.isTopProduct hT Δ hij hjl hil hP hQ hR hK).isUnital_of_bijective
    (h.hasOneTop hT Δ hij hP) (h.hasOneTop hT Δ hjl hQ) htop ?_⟩
  obtain ⟨-, S, -, hfam⟩ := id hK
  have hlevel := levelMap_hatLevelEquiv (R := ZMod 2)
    (fun (x : (univ : Set (D.Generator i j))) (v : (univ : Set (D.Generator i l))) n hn =>
      FurtherTheory.TriangleEdges.triangleLevelCount_of_neg Δ m hfam x.1 θ' v.1 hn)
    (Equiv.Set.univ _) (Equiv.Set.univ _)
    (f := HS.slot
      (triangleMap (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) D.w K) θ')
    fun x v => MinusTriangle.triangleLevelCount_zero D.w m K x.1 θ' v.1
  have hcomp := (hatLevelEquiv (ZMod 2) (Equiv.Set.univ (D.Generator i l))).symm.bijective.comp
    (hbij.comp (hatLevelEquiv (ZMod 2) (Equiv.Set.univ (D.Generator i j))).bijective)
  convert hcomp using 1
  exact funext fun s => ((LinearEquiv.symm_apply_eq _).2 (hlevel s)).symm

end FurtherProofs.FloerNaturality

end
