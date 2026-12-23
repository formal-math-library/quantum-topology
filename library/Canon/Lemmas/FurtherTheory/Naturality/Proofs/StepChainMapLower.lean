/-
Lemmas only: the count of triangles of a change of the lower circles is a chain map.
-/
import Canon.Lemmas.FurtherTheory.Naturality.Proofs.StepChainMap
import Canon.Lemmas.FurtherProofs.LightFloer.Proofs.HeegaardFloer.Invariance.SpinGeneratorsClosed

/-!
# The chain map of a change of the lower circles

As for the upper circles, with the cycle of torsion generators in the first corner (Ozsváth and
Szabó, *Holomorphic disks and topological invariants for closed three-manifolds*, Theorem 8.12
and the proof of Theorem 9.5).

## Main results

* `FurtherTheory.TriangleEdges.chainMap_lower`: a change of the lower circles.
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
  [Fact (1 ≤ (3 : ℝ≥0∞))] {hd : 0 < D.genus + 1 - 1}

variable (σ : LowerTriangleStep fl s D J D' J')

/-- **The Leibniz rule at a torsion corner** of a change of the lower circles. -/
theorem leibniz_lower (hadm : D.IsAdmissibleFor fl s)
    (hadm' : (lowerOutput hd σ).IsAdmissibleFor fl s)
    (hJab : (tripleData σ.toTripleData hd).IsRegularPath 3 0 1 (by decide) J)
    {J₂ : (triple σ.toTripleData hd).PathOn}
    (hJ₂ : (tripleData σ.toTripleData hd).IsRegularPath 3 2 0 (by decide) J₂)
    (hJac : (tripleData σ.toTripleData hd).IsRegularPath 3 2 1 (by decide) σ.output)
    {K : (triple σ.toTripleData hd).FamilyOn}
    (hreg : HasRegularTriangles (range ∘ σ.third) (range ∘ D.lower) (range ∘ D.upper) 3 K)
    {T : ℝ} (hT : 1 ≤ T)
    (hfam : IsTriangleFamily (range ∘ σ.third) (range ∘ D.lower) (range ∘ D.upper) σ.marked
      σ.nearDiagonal σ.metric J₂ J σ.output T K)
    (e : (lowerOutput hd σ).spinGenerators s ≃ D'.spinGenerators s)
    (he : ∀ v, Carries σ.surfaceEquiv v.1.1 (e v).1.1)
    (x : D.spinGenerators s) (v : (lowerOutput hd σ).spinGenerators s)
    {q : (triple σ.toTripleData hd).Generator 2 0}
    (hq : IsTorsionGenerator (range ∘ σ.third) (range ∘ D.lower) D.basepoint q) (m : ℤ) :
    let c := fun (x : D.Generator) (q : (triple σ.toTripleData hd).Generator 2 0)
        (v : (lowerOutput hd σ).Generator) =>
      triangleLevelCount (range ∘ σ.third) (range ∘ D.lower) (range ∘ D.upper) D.basepoint K
        q.1 x.1 v.1
    FlavourLevels.convolve (fun a b : D.spinGenerators s =>
        DiscLevels.count D.lower D.upper D.basepoint J a.1 b.1)
        (fun (a : D.spinGenerators s) (b : (lowerOutput hd σ).spinGenerators s) => c a.1 q b.1)
        x v m +
      FlavourLevels.convolve (DiscLevels.count σ.third D.lower D.basepoint J₂)
        (fun q' (b : (lowerOutput hd σ).spinGenerators s) => c x.1 q' b.1) q v m =
      FlavourLevels.convolve
        (fun (a : D.spinGenerators s) (b : (lowerOutput hd σ).spinGenerators s) => c a.1 q b.1)
        (fun a b : (lowerOutput hd σ).spinGenerators s =>
          DiscLevels.count σ.third D.upper D.basepoint σ.output a.1 b.1) x v m := by
  intro c
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  have hp' : (3 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  let Jf : Fin 3 → Fin 3 → (triple σ.toTripleData hd).PathOn :=
    ![![J, J, J], ![J, J, J], ![J₂, σ.output, J]]
  have hK : (tripleData σ.toTripleData hd).IsRegularFamily 3 Jf 2 0 1 K :=
    ⟨hreg, T, hT, hfam⟩
  have hab' : IsClassClosed ((triple σ.toTripleData hd).pair 0 1 (by decide))
      (D.spinGenerators s) := HeegaardFloer.isClassClosed_spinGenerators' hd s
  have hac' : IsClassClosed ((triple σ.toTripleData hd).pair 2 1 (by decide))
      ((lowerOutput hd σ).spinGenerators s) :=
    HeegaardFloer.isClassClosed_spinGenerators' (D := lowerOutput hd σ) hd s
  have hat := TriangleLevels.levelEndsAt_of_antichain (tripleData σ.toTripleData hd)
    (i := 2) (j := 0) (l := 1)
    (by decide) (by decide) (by decide) hp hp' (J := Jf) hJ₂ hJab hJac hK rfl 0
    (Gab := {q | IsTorsionGenerator (range ∘ σ.third) (range ∘ D.lower) D.basepoint q})
    (Gbc := D.spinGenerators s)
    (Gac := (lowerOutput hd σ).spinGenerators s)
    (hasDomainAntichain_middle_lower σ x v _)
    (isClassClosed_torsion ((triple σ.toTripleData hd).pair 2 0 (by decide)) 0)
    (hasDomainAntichain_spinGenerators hd hadm) hab'
    (hasDomainAntichain_spinGenerators (E := lowerOutput hd σ) hd hadm') hac'
    (fun q' hq' x' hx' v' hv' =>
      hasTriangleAntichain_lower σ hd ⟨x', hx'⟩ hq' (he ⟨v', hv'⟩))
    (x := q) (y := x.1) (v := v.1) hq x.2 v.2
  have h := convolve_triangleLevelCount (tripleData σ.toTripleData hd) (i := 2) (j := 0) (l := 1)
    (by decide) (by decide) (by decide) hp hp' (J := Jf) hJ₂ hJab hJac hK rfl 0 hat m
  refine (add_comm _ _).trans (Eq.trans (congrArg₂ (· + ·) rfl ?_) (h.trans ?_))
  · refine (convolve_subtype (G := D.spinGenerators s)
      (a := fun (a : D.spinGenerators s) => DiscLevels.count D.lower D.upper D.basepoint J a.1)
      (b := fun x' (b : (lowerOutput hd σ).spinGenerators s) => c x' q b.1)
      x v (fun b hb => Or.inl fun k => ?_) m).symm
    by_contra hne
    exact hb ((hab' x.1 b (FlavourLevels.nonempty_cls_of_count_ne_zero
      (D := (triple σ.toTripleData hd).pair 0 1 (by decide)) hne)).1 x.2)
  · refine convolve_subtype (G := (lowerOutput hd σ).spinGenerators s)
      (a := fun (a : D.spinGenerators s) v' => c a.1 q v')
      (b := fun v' (b : (lowerOutput hd σ).spinGenerators s) =>
        DiscLevels.count σ.third D.upper D.basepoint σ.output v' b.1)
      x v (fun b hb => Or.inr fun k => ?_) m
    by_contra hne
    exact hb ((hac' b v.1 (FlavourLevels.nonempty_cls_of_count_ne_zero
      (D := (triple σ.toTripleData hd).pair 2 1 (by decide)) hne)).2 v.2)

omit [Fact (1 ≤ (3 : ℝ≥0∞))] in
/-- **The triangles at a torsion corner have finitely many multiplicities** for a flavour with a
negative level. -/
theorem finite_support_lower (hm : (-1 : ℤ) ∈ fl.levels) {J₂ : (triple σ.toTripleData hd).PathOn}
    {K : (triple σ.toTripleData hd).FamilyOn} {T : ℝ}
    (hfam : IsTriangleFamily (range ∘ σ.third) (range ∘ D.lower) (range ∘ D.upper) σ.marked
      σ.nearDiagonal σ.metric J₂ J σ.output T K)
    (x : D.spinGenerators s) {q : (triple σ.toTripleData hd).Generator 2 0}
    (hq : IsTorsionGenerator (range ∘ σ.third) (range ∘ D.lower) D.basepoint q)
    {v : (lowerOutput hd σ).Generator} {y : D'.spinGenerators s}
    (hy : Carries σ.surfaceEquiv v.1 y.1.1) :
    {n | triangleLevelCount (range ∘ σ.third) (range ∘ D.lower) (range ∘ D.upper) D.basepoint K
      q.1 x.1.1 v.1 n ≠ 0}.Finite := by
  refine finite_setOf_triangleLevelCount_ne_zero (tripleData σ.toTripleData hd)
    (i := 2) (j := 0) (l := 1) (by decide) (by decide) (by decide) hfam 0
    (x := q) (y := x.1) (v := v) fun ψ ψ' k k' hμ hμ' hk hk' hle => ?_
  obtain ⟨f, hf⟩ := HS.exists_isTriangleMultiplicities (a := σ.third) (b := D.lower)
    (c := D.upper) ψ
  obtain ⟨f', hf'⟩ := HS.exists_isTriangleMultiplicities (a := σ.third) (b := D.lower)
    (c := D.upper) ψ'
  have hset : ∀ {w : D.Surface},
      w ∉ Manifold3.circleSet σ.third ∪ Manifold3.circleSet D.lower ∪
        Manifold3.circleSet D.upper →
      w ∉ ⋃ a, familySet (triple σ.toTripleData hd).curve a := by
    intro w hw
    simp [familySet, Manifold3.circleSet, Fin.forall_fin_succ] at hw ⊢
    tauto
  have hz : D.basepoint ∉ Manifold3.circleSet σ.third ∪ Manifold3.circleSet D.lower ∪
      Manifold3.circleSet D.upper := by
    have := (triple σ.toTripleData hd).w_notMem_familySet 0
    simp [familySet, Manifold3.circleSet, Fin.forall_fin_succ] at this ⊢
    tauto
  obtain ⟨z₁, z₂, z₃⟩ := notMem_range_of_notMem hz
  rw [(existsUnique_isTriangleMultiplicity z₁ z₂ z₃ ψ).unique hk (hf _ z₁ z₂ z₃),
    (existsUnique_isTriangleMultiplicity z₁ z₂ z₃ ψ').unique hk' (hf' _ z₁ z₂ z₃)]
  refine eq_of_le_lower σ hd x hq hy hμ hμ' hf hf' (Or.inr hm) (fun w hw => ?_) _ hz
  obtain ⟨w₁, w₂, w₃⟩ := notMem_range_of_notMem hw
  exact hle w (hset hw) _ _ (hf w w₁ w₂ w₃) (hf' w w₁ w₂ w₃)

variable (hd) in
/-- **The count of a change of the lower circles is a chain map commuting with `U`.** -/
theorem chainMap_lower (hadm : D.IsAdmissibleFor fl s) (hadm' : D'.IsAdmissibleFor fl s)
    (hJ : J ∈ FloerAnalysis.GenericPaths D) (hJ' : J' ∈ FloerAnalysis.GenericPaths D')
    {J₂ : D.StructurePath}
    (hJ₂ : (tripleData σ.toTripleData hd).IsRegularPath 3 2 0 (by decide) J₂)
    {θ : ↥(torus (range ∘ σ.third) ∩ torus (range ∘ D.lower)) × ↥(Iic (0 : ℤ)) →₀ ZMod 2}
    (hθ : IsTopGenerator (range ∘ σ.third) (range ∘ D.lower) D.basepoint J₂ θ)
    {K : (triple σ.toTripleData hd).FamilyOn}
    (hreg : HasRegularTriangles (range ∘ σ.third) (range ∘ D.lower) (range ∘ D.upper) 3 K)
    {T : ℝ} (hT : 1 ≤ T)
    (hfam : IsTriangleFamily (range ∘ σ.third) (range ∘ D.lower) (range ∘ D.upper) σ.marked
      σ.nearDiagonal σ.metric J₂ J σ.output T K) :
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
  obtain ⟨hJab, hJac⟩ := isRegularPath_lower σ hd hJ hJ'
  obtain ⟨-, M, e₀, hM, hhom, hcyc, -⟩ := id hθ
  have ht := isTransport_lowerOutput hd σ
  have hpush := BasedDiffeomorphism.pushesForward_id s
  obtain ⟨e, he⟩ := Naturality.exists_equiv_spinGenerators hpush ht.1 ht.2.1
  have hadm₂ : (lowerOutput hd σ).IsAdmissibleFor fl s :=
    (isImageDiagram_id_symm ht.1).isAdmissibleFor hpush hadm'
  have : Finite D.Generator :=
    ((triple σ.toTripleData hd).pair 0 1 (by decide)).finite_generator
  have : Finite (lowerOutput hd σ).Generator :=
    ((triple σ.toTripleData hd).pair 2 1 (by decide)).finite_generator
  have : Finite ↥(torus (range ∘ σ.third) ∩ torus (range ∘ D.lower)) :=
    ((triple σ.toTripleData hd).pair 2 0 (by decide)).finite_generator
  have : Finite (D'.spinGenerators s) := Finite.of_equiv _ e
  let c : D.spinGenerators s → ↥(torus (range ∘ σ.third) ∩ torus (range ∘ D.lower)) →
      (lowerOutput hd σ).spinGenerators s → ℤ → ZMod 2 :=
    fun x q v => triangleLevelCount (range ∘ σ.third) (range ∘ D.lower) (range ∘ D.upper)
      D.basepoint K q.1 x.1.1 v.1.1
  have hc : ∀ x q v n, n < 0 → c x q v n = 0 := fun x q v n hn =>
    triangleLevelCount_of_neg (tripleData σ.toTripleData hd) (i := 2) (j := 0) (l := 1) 0 hfam
      q x.1 v.1 hn
  have hz : D.basepoint ∈ offCurves (range ∘ σ.third) (range ∘ D.lower) :=
    ((triple σ.toTripleData hd).pair 2 0 (by decide)).w_notMem 0
  have hrow := sum_count_eq_zero (α := σ.third) (β := D.lower)
    ((triple σ.toTripleData hd).isCurveFamily_curve 2)
    ((triple σ.toTripleData hd).isCurveFamily_curve 0)
    ((triple σ.toTripleData hd).transverse 2 0 (by decide)) hz hM (fun p hp => (hhom p hp).1) hcyc
  have hconv := convolve_cornerSum hc θ (fun q q' n hn => DiscLevels.count_of_neg q q' hn) hrow
    (dab := fun a b : D.spinGenerators s =>
      DiscLevels.count D.lower D.upper D.basepoint J a.1 b.1)
    (dac := fun a b : (lowerOutput hd σ).spinGenerators s =>
      DiscLevels.count σ.third D.upper D.basepoint σ.output a.1 b.1)
    fun x v q hq m =>
      leibniz_lower σ hadm hadm₂ hJab hJ₂ hJac hreg hT hfam e he x v (hhom q hq).1 m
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
      DiscLevels.count σ.third D.upper D.basepoint σ.output v.1 w.1 n := fun v w n =>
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
        ((triple σ.toTripleData hd).pair 2 1 (by decide)) (0 : Fin 1) σ.output
        ((lowerOutput hd σ).spinGenerators s)) :=
      ((tripleData σ.toTripleData hd).pairData 2 1 (by decide)).hasFiniteSupport_setCount
        hp hp' rfl (0 : Fin 1) (AnalyticBridge.hasStrongDomainAntichain_of_isStronglyAdmissible
          (hd := hd) (D := lowerOutput hd σ) (hadm₂.1 hm)
          (AnalyticBridge.hasIndexPairing (lowerOutput hd σ) (subset_refl _)))
        hJac.path hJac.isMinusRegular
    refine ⟨h₁, ⟨fun x y n hn => cornerSum_of_neg hc θ x _ hn, fun x y => ?_⟩,
      ⟨fun x y n hn => if_pos hn, fun v w => ?_⟩⟩
    · refine ((θ.support.finite_toSet.biUnion fun q hq =>
        (finite_support_lower σ hm hfam x (hhom q hq).1 (hy y)).image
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
