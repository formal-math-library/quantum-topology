/-
Lemmas only: the count of triangles of a step with the top generator in a corner is a chain map.
-/
import Canon.Lemmas.FurtherTheory.Naturality.DiagramImage
import Canon.Lemmas.FurtherTheory.Naturality.Proofs.StepPaths
import Canon.Lemmas.FurtherTheory.TriangleLevels.Proofs.LevelParity
import Canon.Lemmas.FurtherTheory.TriangleLevels.Proofs.MiddleAntichain
import Canon.Lemmas.FurtherTheory.TriangleLevels.Proofs.StepAntichain
import Canon.Lemmas.FurtherTheory.TriangleLevels.Proofs.StepSupport
import Canon.Lemmas.FloerTheory.TriangleEdges.CornerCycle
import Canon.Lemmas.FloerTheory.TriangleEdges.CycleRows
import Canon.Lemmas.FloerTheory.TriangleEdges.LevelCommute
import Canon.Lemmas.FloerAnalysis.BDC.Proofs.BandMaps
import Canon.Lemmas.FloerAnalysis.Flavours.Proofs.IndexPairing
import Canon.Lemmas.FloerAnalysis.Flavours.Proofs.StrongContinuation
import Canon.Lemmas.FloerAnalysis.Flavours.Proofs.StronglyAdmissible
import Canon.Lemmas.FloerAnalysis.Flavours.Proofs.WeaklyAdmissible
import Canon.Lemmas.FloerAnalysis.Naturality.PushVertex
import Canon.Lemmas.FurtherProofs.LightFloer.Proofs.HeegaardFloer.Invariance.SpinGeneratorsClosed

/-!
# The chain maps of a triangle step

Between the generators of the structure and the torsion generators the discs and triangles of each
multiplicity are finitely many, so the Leibniz rule holds modulo two; against a cycle of torsion
generators the count is a chain map that commutes with `U`, in every flavour for which the step is
admissible (Ozsváth and Szabó, *Holomorphic disks and topological invariants for closed
three-manifolds*, Theorem 8.12 and the proof of Theorem 9.5).

## Main results

* `FurtherTheory.TriangleEdges.chainMap_upper`: a change of the upper circles.
-/

open Set Function HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis FloerTheory FurtherTheory
open FloerTheory.TriangleEdges
open FloerAnalysis.FlavourLevels (HasDomainAntichain IsClassClosed)
open scoped Manifold ContDiff ENNReal Polynomial

noncomputable section

namespace FurtherTheory.TriangleEdges

variable {X : BasedThreeManifold} {fl : Flavour} {s : Manifold.VectorFieldClass (𝓡 3) X.carrier}
  {D : AnalyticDiagram X.orientation} {J : D.StructurePath}
  {D' : AnalyticDiagram X.orientation} {J' : D'.StructurePath}

/-- The generators of an admissible structure have an antichain of domains. -/
theorem hasDomainAntichain_spinGenerators {E : AnalyticDiagram X.orientation}
    (hd : 0 < E.genus + 1 - 1) (hadm : E.IsAdmissibleFor fl s) :
    HasDomainAntichain (AnalyticBridge.pointed E hd) (E.spinGenerators s) := by
  have hμ := AnalyticBridge.hasIndexPairing E (subset_refl (E.spinGenerators s))
  by_cases h : (-1 : ℤ) ∈ fl.levels
  · exact (AnalyticBridge.hasStrongDomainAntichain_of_isStronglyAdmissible
      (hadm.1 h) hμ).hasDomainAntichain
  · exact AnalyticBridge.hasDomainAntichain_of_isWeaklyAdmissible (hadm.2 h) hμ

/-- The torsion generators are closed under classes of discs. -/
theorem isClassClosed_torsion (P : PointedDiagram) (m : Fin P.k) :
    IsClassClosed P {q | IsTorsionGenerator (range ∘ P.lower) (range ∘ P.upper) (P.w m) q} := by
  have hl := P.isCurveFamily_lower
  have hu := P.isCurveFamily_upper
  have key : ∀ {x y : P.Generator}, Nonempty (Degeneration.Cls P.lower P.upper x y) →
      IsTorsionGenerator (range ∘ P.lower) (range ∘ P.upper) (P.w m) x →
      IsTorsionGenerator (range ∘ P.lower) (range ∘ P.upper) (P.w m) y := by
    rintro x y ⟨φ⟩ hx
    obtain ⟨μ, hμ, -⟩ := DiagramClasses.existsUnique_hasClassMaslovIndex hl hu P.crosses φ
    have hz : (∀ k, P.w m ∉ range (P.lower k)) ∧ ∀ k, P.w m ∉ range (P.upper k) := by
      simpa [offCurves, curveUnion] using P.w_notMem m
    obtain ⟨n, hn⟩ := CLS.exists_hasClassMultiplicity (a := range ∘ P.lower) (b := range ∘ P.upper)
      hz.1 hz.2 φ
    exact TopGenerator.isTorsionGenerator_of_areInOneSpinClass hl hu P.crosses (P.w_notMem m) hx
      ⟨φ, μ, n, hμ, hn⟩
  rintro x y ⟨φ⟩
  obtain ⟨ψ, -⟩ := exists_inverse_class hl hu P.crosses x.2 y.2 φ
  exact ⟨key ⟨φ⟩, key ⟨ψ⟩⟩

variable [Fact (1 ≤ (3 : ℝ≥0∞))] {hd : 0 < D.genus + 1 - 1}

omit [Fact (1 ≤ (3 : ℝ≥0∞))] in
/-- The counts of triangles of a family vanish for negative multiplicities. -/
theorem triangleLevelCount_of_neg {N : ℕ} {T : MultiDiagram N} (Δ : MultiAnalyticData T)
    {i j l : Fin N} (m : Fin T.k) {Ji Jj Jl : T.PathOn} {K : T.FamilyOn} {R : ℝ}
    (hfam : IsTriangleFamily (range ∘ T.curve i) (range ∘ T.curve j) (range ∘ T.curve l) Δ.marked
      Δ.nearDiagonal Δ.metric Ji Jj Jl R K) (x : T.Generator i j) (y : T.Generator j l)
    (v : T.Generator i l) {n : ℤ} (hn : n < 0) :
    triangleLevelCount (range ∘ T.curve i) (range ∘ T.curve j) (range ∘ T.curve l) (T.w m) K
      x.1 y.1 v.1 n = 0 := by
  refine (congrArg (fun A : Set _ => ((A.ncard : ℕ) : ZMod 2))
    (eq_empty_iff_forall_notMem.2 ?_)).trans (by simp)
  rintro u ⟨ψ, -, hm, hu⟩
  exact absurd (Δ.multiplicity_nonneg_of_triangle hfam hu
    (Δ.marked_finite_and_off.2 _ (Δ.w_mem m)) ((hm n).2 rfl)).1 hn.not_ge

variable (σ : UpperTriangleStep fl s D J D' J')

/-- **The Leibniz rule at a torsion corner** of a change of the upper circles. -/
theorem leibniz_upper (hadm : D.IsAdmissibleFor fl s)
    (hadm' : (upperOutput hd σ).IsAdmissibleFor fl s)
    (hJab : (tripleData σ.toTripleData hd).IsRegularPath 3 0 1 (by decide) J)
    {J₂ : (triple σ.toTripleData hd).PathOn}
    (hJ₂ : (tripleData σ.toTripleData hd).IsRegularPath 3 1 2 (by decide) J₂)
    (hJac : (tripleData σ.toTripleData hd).IsRegularPath 3 0 2 (by decide) σ.output)
    {K : (triple σ.toTripleData hd).FamilyOn}
    (hreg : HasRegularTriangles (range ∘ D.lower) (range ∘ D.upper) (range ∘ σ.third) 3 K)
    {T : ℝ} (hT : 1 ≤ T)
    (hfam : IsTriangleFamily (range ∘ D.lower) (range ∘ D.upper) (range ∘ σ.third) σ.marked
      σ.nearDiagonal σ.metric J J₂ σ.output T K)
    (e : (upperOutput hd σ).spinGenerators s ≃ D'.spinGenerators s)
    (he : ∀ v, Carries σ.surfaceEquiv v.1.1 (e v).1.1)
    (x : D.spinGenerators s) (v : (upperOutput hd σ).spinGenerators s)
    {q : (triple σ.toTripleData hd).Generator 1 2}
    (hq : IsTorsionGenerator (range ∘ D.upper) (range ∘ σ.third) D.basepoint q) (m : ℤ) :
    let c := fun (x : D.Generator) (q : (triple σ.toTripleData hd).Generator 1 2)
        (v : (upperOutput hd σ).Generator) =>
      triangleLevelCount (range ∘ D.lower) (range ∘ D.upper) (range ∘ σ.third) D.basepoint K
        x.1 q.1 v.1
    FlavourLevels.convolve (fun a b : D.spinGenerators s =>
        DiscLevels.count D.lower D.upper D.basepoint J a.1 b.1)
        (fun (a : D.spinGenerators s) (b : (upperOutput hd σ).spinGenerators s) => c a.1 q b.1)
        x v m +
      FlavourLevels.convolve (DiscLevels.count D.upper σ.third D.basepoint J₂)
        (fun q' (b : (upperOutput hd σ).spinGenerators s) => c x.1 q' b.1) q v m =
      FlavourLevels.convolve
        (fun (a : D.spinGenerators s) (b : (upperOutput hd σ).spinGenerators s) => c a.1 q b.1)
        (fun a b : (upperOutput hd σ).spinGenerators s =>
          DiscLevels.count D.lower σ.third D.basepoint σ.output a.1 b.1) x v m := by
  intro c
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  have hp' : (3 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  let Jf : Fin 3 → Fin 3 → (triple σ.toTripleData hd).PathOn :=
    ![![J, J, σ.output], ![J₂, J₂, J₂], ![J₂, J₂, J₂]]
  have hK : (tripleData σ.toTripleData hd).IsRegularFamily 3 Jf 0 1 2 K :=
    ⟨hreg, T, hT, hfam⟩
  have hab' : IsClassClosed ((triple σ.toTripleData hd).pair 0 1 (by decide))
      (D.spinGenerators s) := HeegaardFloer.isClassClosed_spinGenerators' hd s
  have hac' : IsClassClosed ((triple σ.toTripleData hd).pair 0 2 (by decide))
      ((upperOutput hd σ).spinGenerators s) :=
    HeegaardFloer.isClassClosed_spinGenerators' (D := upperOutput hd σ) hd s
  have hat := TriangleLevels.levelEndsAt_of_antichain (tripleData σ.toTripleData hd)
    (i := 0) (j := 1) (l := 2)
    (by decide) (by decide) (by decide) hp hp' (J := Jf) hJab hJ₂ hJac hK rfl 0
    (Gab := D.spinGenerators s)
    (Gbc := {q | IsTorsionGenerator (range ∘ D.upper) (range ∘ σ.third) D.basepoint q})
    (Gac := (upperOutput hd σ).spinGenerators s)
    (hasDomainAntichain_spinGenerators hd hadm) hab'
    (hasDomainAntichain_middle_upper σ x v _)
    (isClassClosed_torsion ((triple σ.toTripleData hd).pair 1 2 (by decide)) 0)
    (hasDomainAntichain_spinGenerators (E := upperOutput hd σ) hd hadm') hac'
    (fun x' hx' q' hq' v' hv' =>
      hasTriangleAntichain_upper σ hd ⟨x', hx'⟩ hq' (he ⟨v', hv'⟩))
    (x := x.1) (y := q) (v := v.1) x.2 hq v.2
  have h := convolve_triangleLevelCount (tripleData σ.toTripleData hd) (i := 0) (j := 1) (l := 2)
    (by decide) (by decide) (by decide) hp hp' (J := Jf) hJab hJ₂ hJac hK rfl 0 hat m
  refine Eq.trans (congrArg₂ (· + ·) ?_ rfl) (h.trans ?_)
  · refine (convolve_subtype (G := D.spinGenerators s)
      (a := fun (a : D.spinGenerators s) => DiscLevels.count D.lower D.upper D.basepoint J a.1)
      (b := fun x' (b : (upperOutput hd σ).spinGenerators s) => c x' q b.1)
      x v (fun b hb => Or.inl fun k => ?_) m).symm
    by_contra hne
    exact hb ((hab' x.1 b (FlavourLevels.nonempty_cls_of_count_ne_zero
      (D := (triple σ.toTripleData hd).pair 0 1 (by decide)) hne)).1 x.2)
  · refine convolve_subtype (G := (upperOutput hd σ).spinGenerators s)
      (a := fun (a : D.spinGenerators s) v' => c a.1 q v')
      (b := fun v' (b : (upperOutput hd σ).spinGenerators s) =>
        DiscLevels.count D.lower σ.third D.basepoint σ.output v' b.1)
      x v (fun b hb => Or.inr fun k => ?_) m
    by_contra hne
    exact hb ((hac' b v.1 (FlavourLevels.nonempty_cls_of_count_ne_zero
      (D := (triple σ.toTripleData hd).pair 0 2 (by decide)) hne)).2 v.2)

omit [Fact (1 ≤ (3 : ℝ≥0∞))] in
/-- **The triangles at a torsion corner have finitely many multiplicities** for a flavour with a
negative level. -/
theorem finite_support_upper (hm : (-1 : ℤ) ∈ fl.levels) {J₂ : (triple σ.toTripleData hd).PathOn}
    {K : (triple σ.toTripleData hd).FamilyOn} {T : ℝ}
    (hfam : IsTriangleFamily (range ∘ D.lower) (range ∘ D.upper) (range ∘ σ.third) σ.marked
      σ.nearDiagonal σ.metric J J₂ σ.output T K)
    (x : D.spinGenerators s) {q : (triple σ.toTripleData hd).Generator 1 2}
    (hq : IsTorsionGenerator (range ∘ D.upper) (range ∘ σ.third) D.basepoint q)
    {v : (upperOutput hd σ).Generator} {y : D'.spinGenerators s}
    (hy : Carries σ.surfaceEquiv v.1 y.1.1) :
    {n | triangleLevelCount (range ∘ D.lower) (range ∘ D.upper) (range ∘ σ.third) D.basepoint K
      x.1.1 q.1 v.1 n ≠ 0}.Finite := by
  refine finite_setOf_triangleLevelCount_ne_zero (tripleData σ.toTripleData hd)
    (i := 0) (j := 1) (l := 2) (by decide) (by decide) (by decide) hfam 0
    (x := x.1) (y := q) (v := v) fun ψ ψ' k k' hμ hμ' hk hk' hle => ?_
  obtain ⟨f, hf⟩ := HS.exists_isTriangleMultiplicities (a := D.lower) (b := D.upper)
    (c := σ.third) ψ
  obtain ⟨f', hf'⟩ := HS.exists_isTriangleMultiplicities (a := D.lower) (b := D.upper)
    (c := σ.third) ψ'
  have hset : ∀ {w : D.Surface},
      w ∉ Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper ∪
        Manifold3.circleSet σ.third →
      w ∉ ⋃ a, familySet (triple σ.toTripleData hd).curve a := by
    intro w hw
    simp [familySet, Manifold3.circleSet, Fin.forall_fin_succ] at hw ⊢
    tauto
  have hz : D.basepoint ∉ Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper ∪
      Manifold3.circleSet σ.third := by
    have := (triple σ.toTripleData hd).w_notMem_familySet 0
    simp [familySet, Manifold3.circleSet, Fin.forall_fin_succ] at this ⊢
    tauto
  obtain ⟨z₁, z₂, z₃⟩ := notMem_range_of_notMem hz
  rw [(existsUnique_isTriangleMultiplicity z₁ z₂ z₃ ψ).unique hk (hf _ z₁ z₂ z₃),
    (existsUnique_isTriangleMultiplicity z₁ z₂ z₃ ψ').unique hk' (hf' _ z₁ z₂ z₃)]
  refine eq_of_le_upper σ hd x hq hy hμ hμ' hf hf' (Or.inr hm) (fun w hw => ?_) _ hz
  obtain ⟨w₁, w₂, w₃⟩ := notMem_range_of_notMem hw
  exact hle w (hset hw) _ _ (hf w w₁ w₂ w₃) (hf' w w₁ w₂ w₃)

variable (hd) in
/-- **The count of a change of the upper circles is a chain map commuting with `U`.** -/
theorem chainMap_upper (hadm : D.IsAdmissibleFor fl s) (hadm' : D'.IsAdmissibleFor fl s)
    (hJ : J ∈ FloerAnalysis.GenericPaths D) (hJ' : J' ∈ FloerAnalysis.GenericPaths D')
    {J₂ : D.StructurePath}
    (hJ₂ : (tripleData σ.toTripleData hd).IsRegularPath 3 1 2 (by decide) J₂)
    {θ : ↥(torus (range ∘ D.upper) ∩ torus (range ∘ σ.third)) × ↥(Iic (0 : ℤ)) →₀ ZMod 2}
    (hθ : IsTopGenerator (range ∘ D.upper) (range ∘ σ.third) D.basepoint J₂ θ)
    {K : (triple σ.toTripleData hd).FamilyOn}
    (hreg : HasRegularTriangles (range ∘ D.lower) (range ∘ D.upper) (range ∘ σ.third) 3 K)
    {T : ℝ} (hT : 1 ≤ T)
    (hfam : IsTriangleFamily (range ∘ D.lower) (range ∘ D.upper) (range ∘ σ.third) σ.marked
      σ.nearDiagonal σ.metric J J₂ σ.output T K) :
    levelMap (σ.coefficient K θ) fl.levels ∘ₗ
          levelDifferential (fun x y : D.spinGenerators s => levelCount SymmetricProductSpace.mk
            (range ∘ D.lower) (range ∘ D.upper) D.basepoint J x.1.1 y.1.1) fl.levels =
        levelDifferential (fun x y : D'.spinGenerators s => levelCount SymmetricProductSpace.mk
            (range ∘ D'.lower) (range ∘ D'.upper) D'.basepoint J' x.1.1 y.1.1) fl.levels ∘ₗ
          levelMap (σ.coefficient K θ) fl.levels ∧
      levelMap (σ.coefficient K θ) fl.levels ∘ₗ
          lowerLevel (ZMod 2) (D.spinGenerators s) fl.levels =
        lowerLevel (ZMod 2) (D'.spinGenerators s) fl.levels ∘ₗ
          levelMap (σ.coefficient K θ) fl.levels := by
  classical
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  have hp' : (3 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  obtain ⟨hJab, hJac⟩ := isRegularPath_upper σ hd hJ hJ'
  obtain ⟨-, M, e₀, hM, hhom, hcyc, -⟩ := id hθ
  have ht := isTransport_upperOutput hd σ
  have hpush := BasedDiffeomorphism.pushesForward_id s
  obtain ⟨e, he⟩ := Naturality.exists_equiv_spinGenerators hpush ht.1 ht.2.1
  have hadm₂ : (upperOutput hd σ).IsAdmissibleFor fl s :=
    (isImageDiagram_id_symm ht.1).isAdmissibleFor hpush hadm'
  have : Finite D.Generator :=
    ((triple σ.toTripleData hd).pair 0 1 (by decide)).finite_generator
  have : Finite (upperOutput hd σ).Generator :=
    ((triple σ.toTripleData hd).pair 0 2 (by decide)).finite_generator
  have : Finite ↥(torus (range ∘ D.upper) ∩ torus (range ∘ σ.third)) :=
    ((triple σ.toTripleData hd).pair 1 2 (by decide)).finite_generator
  have : Finite (D'.spinGenerators s) := Finite.of_equiv _ e
  let c : D.spinGenerators s → ↥(torus (range ∘ D.upper) ∩ torus (range ∘ σ.third)) →
      (upperOutput hd σ).spinGenerators s → ℤ → ZMod 2 :=
    fun x q v => triangleLevelCount (range ∘ D.lower) (range ∘ D.upper) (range ∘ σ.third)
      D.basepoint K x.1.1 q.1 v.1.1
  have hc : ∀ x q v n, n < 0 → c x q v n = 0 := fun x q v n hn =>
    triangleLevelCount_of_neg (tripleData σ.toTripleData hd) (i := 0) (j := 1) (l := 2) 0 hfam
      x.1 q v.1 hn
  have hz : D.basepoint ∈ offCurves (range ∘ D.upper) (range ∘ σ.third) :=
    ((triple σ.toTripleData hd).pair 1 2 (by decide)).w_notMem 0
  have hrow := sum_count_eq_zero (α := D.upper) (β := σ.third)
    ((triple σ.toTripleData hd).isCurveFamily_curve 1)
    ((triple σ.toTripleData hd).isCurveFamily_curve 2)
    ((triple σ.toTripleData hd).transverse 1 2 (by decide)) hz hM (fun p hp => (hhom p hp).1) hcyc
  have hconv := convolve_cornerSum hc θ (fun q q' n hn => DiscLevels.count_of_neg q q' hn) hrow
    (dab := fun a b : D.spinGenerators s =>
      DiscLevels.count D.lower D.upper D.basepoint J a.1 b.1)
    (dac := fun a b : (upperOutput hd σ).spinGenerators s =>
      DiscLevels.count D.lower σ.third D.basepoint σ.output a.1 b.1)
    fun x v q hq m =>
      leibniz_upper σ hadm hadm₂ hJab hJ₂ hJac hreg hT hfam e he x v (hhom q hq).1 m
  let F : D.spinGenerators s → D'.spinGenerators s → ℤ → ZMod 2 :=
    fun x y => cornerSum c θ x (e.symm y)
  have hy : ∀ y, Carries σ.surfaceEquiv (e.symm y).1.1 y.1.1 := fun y => by
    simpa using he (e.symm y)
  have hcoef : σ.coefficient K θ = F := by
    funext x y n
    refine (finsum_eq_single _ (e.symm y).1 fun v hv => if_neg fun hvy => hv ?_).trans
      (if_pos (hy y))
    exact Subtype.ext (hvy.symm.unique (hy y).symm)
  let b : D'.spinGenerators s → D'.spinGenerators s → ℤ → ZMod 2 := fun x y =>
    levelCount SymmetricProductSpace.mk (range ∘ D'.lower) (range ∘ D'.upper) D'.basepoint J'
      x.1.1 y.1.1
  have hb : ∀ v w n, b (e v) (e w) n =
      DiscLevels.count D.lower σ.third D.basepoint σ.output v.1 w.1 n := fun v w n =>
    Naturality.levelCount_eq ht σ.isNearlySymmetric.2.1 hJ'.1.1 (he v) (he w) n
  rw [hcoef]
  refine levelMap_commute (F := F) (b := b) fl
    (fun x y n hn => DiscLevels.count_of_neg x.1 y.1 hn)
    (fun x y n hn => cornerSum_of_neg hc θ x _ hn) (fun x y n hn => if_pos hn) (fun hm => ?_) ?_
  · have h₁ : FlavourLevels.HasFiniteSupport (FlavourLevels.setCount
        ((triple σ.toTripleData hd).pair 0 1 (by decide)) (0 : Fin 1) J (D.spinGenerators s)) :=
      ((tripleData σ.toTripleData hd).pairData 0 1 (by decide)).hasFiniteSupport_setCount
        hp hp' rfl (0 : Fin 1) (AnalyticBridge.hasStrongDomainAntichain_of_isStronglyAdmissible
          (hd := hd) (hadm.1 hm) (AnalyticBridge.hasIndexPairing D (subset_refl _)))
        hJab.path hJab.isMinusRegular
    have h₂ : FlavourLevels.HasFiniteSupport (FlavourLevels.setCount
        ((triple σ.toTripleData hd).pair 0 2 (by decide)) (0 : Fin 1) σ.output
        ((upperOutput hd σ).spinGenerators s)) :=
      ((tripleData σ.toTripleData hd).pairData 0 2 (by decide)).hasFiniteSupport_setCount
        hp hp' rfl (0 : Fin 1) (AnalyticBridge.hasStrongDomainAntichain_of_isStronglyAdmissible
          (hd := hd) (D := upperOutput hd σ) (hadm₂.1 hm)
          (AnalyticBridge.hasIndexPairing (upperOutput hd σ) (subset_refl _)))
        hJac.path hJac.isMinusRegular
    refine ⟨h₁, ⟨fun x y n hn => cornerSum_of_neg hc θ x _ hn, fun x y => ?_⟩,
      ⟨fun x y n hn => if_pos hn, fun v w => ?_⟩⟩
    · refine ((θ.support.finite_toSet.biUnion fun q hq =>
        (finite_support_upper σ hm hfam x (hhom q hq).1 (hy y)).image
          fun k : ℤ => k - (q.2 : ℤ))).subset fun n hn => ?_
      obtain ⟨q, hq, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
      exact mem_biUnion hq ⟨n + (q.2 : ℤ), fun h0 => hne (mul_eq_zero_of_right _ h0), by simp⟩
    · refine (h₂.finite (e.symm v) (e.symm w)).subset fun n hn => ?_
      have h := hb (e.symm v) (e.symm w) n
      rw [e.apply_symm_apply, e.apply_symm_apply] at h
      exact fun h0 => hn (h.trans h0)
  · funext x y n
    refine Eq.trans (congrFun (congrFun (congrFun hconv x) (e.symm y)) n) ?_
    refine Eq.trans ?_ (finsum_comp_equiv e)
    refine finsum_congr fun v => Finset.sum_congr rfl fun k _ => ?_
    show _ = cornerSum c θ x (e.symm (e v)) k * b (e v) y (n - k)
    rw [e.symm_apply_apply]
    exact congrArg _ ((hb v (e.symm y) (n - k)).symm.trans (by rw [e.apply_symm_apply]))

end FurtherTheory.TriangleEdges

end
