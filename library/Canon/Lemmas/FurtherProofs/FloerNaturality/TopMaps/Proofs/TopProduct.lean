/-
Products of top generators are top generators.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.References.PeriodicSplitting
import Canon.Lemmas.FurtherProofs.FloerNaturality.TopConstant.Proofs.UnitalBlocks
import Canon.Lemmas.FurtherProofs.FloerNaturality.TopMaps.Proofs.Composition

/-!
# Products of top generators

For three families of circles related by isotopies and handleslides the product of two top
generators is a top generator.  It has the highest degree and is a cycle, and its part of level zero
is the product of two highest hat classes, which is the highest one, as all triples of related
families are unital.

## Main definitions

* `FurtherProofs.FloerNaturality.zeroPart`: the part of level zero of a chain.

## Main results

* `FurtherProofs.FloerNaturality.isTopGenerator_ofBlock_iff`: top generators and hat classes.
* `FurtherProofs.FloerNaturality.IsSide.isTopGenerator_levelMap`,
  `FurtherProofs.FloerNaturality.IsSide.hasTopProduct`: products of top generators.
-/

open Set HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality Manifold3
open FurtherTheory.FloerNaturality.Associativity (HasFlavour discs triangles rightProduct
  triangles_of_neg)
open FloerTheory.AbsoluteGrading (PointedDegree IsMoveDegree hasDegreeDifference_of_class)
open FloerTheory.TriangleEdges (cornerSum)
open FloerAnalysis.FlavourLevels (restrictCoeff ofBlock toBlock_ofBlock RespectsBlock
  isSummable_of_finite)
open scoped ENNReal TensorProduct

noncomputable section

namespace FurtherProofs.FloerNaturality

/-- **Composites** on the levels `i ≤ 0`. -/
theorem levelMap_comp_nonPositive {R G₁ G₂ G₃ : Type*} [CommRing R] [Finite G₂] [Finite G₃]
    {c : G₁ → G₂ → ℤ → R} {d : G₂ → G₃ → ℤ → R} (hc : HasFlavour .minus c)
    (hd : HasFlavour .minus d) : levelMap d (Iic (0 : ℤ)) ∘ₗ levelMap c (Iic 0) =
      levelMap (FlavourLevels.convolve c d) (Iic 0) :=
  have hm : (-1 : ℤ) ∈ Flavour.minus.levels := by simp [Flavour.minus]
  FlavourLevels.levelMap_comp hc.neg hd.neg (isSummable_of_finite (hc.finite hm) _)
    (isSummable_of_finite (hd.finite hm) _) (isSummable_of_finite ((hc.convolve hd).finite hm) _)

/-- Cycles with the highest class have one degree. -/
theorem IsTopCycle.degree_eq {R G : Type*} [CommRing R] {c : G → G → ℤ → R} {M : G → ℤ} {L : Set ℤ}
    {e e' : ℤ} {θ θ' : G × L →₀ R} (h : IsTopCycle c M L e θ) (h' : IsTopCycle c M L e' θ') :
    e = e' := by
  rcases lt_trichotomy e e' with hlt | rfl | hlt
  · exact absurd (h.mem_range_of_lt _ hlt _ h'.mem_degreeChains h'.differential_eq_zero)
      h'.notMem_range
  · rfl
  · exact absurd (h'.mem_range_of_lt _ hlt _ h.mem_degreeChains h.differential_eq_zero)
      h.notMem_range

/-- A cycle that differs from one with the highest class by a boundary has the highest class. -/
theorem IsTopCycle.of_sub_mem_range {R G : Type*} [CommRing R] {c : G → G → ℤ → R} {M : G → ℤ}
    {L : Set ℤ} {e : ℤ} {θ v : G × L →₀ R} (h : IsTopCycle c M L e θ)
    (hv : v ∈ degreeChains R L M e) (h0 : levelDifferential c L v = 0)
    (hr : v - θ ∈ LinearMap.range (levelDifferential c L)) : IsTopCycle c M L e v := by
  refine ⟨hv, h0, fun h' => h.notMem_range (by simpa using sub_mem h' hr), fun w hw hw0 => ?_,
    h.mem_range_of_lt⟩
  obtain ⟨r, hw'⟩ := h.exists_sub_mem_range w hw hw0
  refine ⟨r, ?_⟩
  have e : w - r • v = w - r • θ - r • (v - θ) := by rw [smul_sub]; abel
  exact e ▸ sub_mem hw' (Submodule.smul_mem _ r hr)

open Classical in
/-- A coordinate of a shifted chain. -/
private theorem levelShift_apply {R G : Type*} [CommRing R] {L L' : Set ℤ} (e : ℤ)
    (v : G × L →₀ R) (x : G) (k : L') :
    FurtherTheory.FloerNaturality.levelShift R G e L L' v (x, k) =
      if h : (k : ℤ) - e ∈ L then v (x, ⟨(k : ℤ) - e, h⟩) else 0 := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, Finsupp.add_apply, ha, hb]; split_ifs <;> simp
  | single p r =>
    obtain ⟨u, i, hi⟩ := p
    obtain ⟨k, hk⟩ := k
    simp only [FurtherTheory.FloerNaturality.levelShift, Finsupp.linearCombination_single]
    by_cases he : i + e = k
    · subst he
      have hk' : i + e - e ∈ L := by rwa [add_sub_cancel_right]
      have hs : (⟨i + e - e, hk'⟩ : L) = ⟨i, hi⟩ := Subtype.ext (add_sub_cancel_right _ _)
      rw [dif_pos hk, dif_pos hk', hs]
      by_cases hux : u = x
      · subst hux
        simp
      · simp [Finsupp.single_apply, hux, Ne.symm hux]
    · have he' : i ≠ k - e := by omega
      split_ifs <;> simp [Finsupp.single_apply, he, Ne.symm he, he', he'.symm]

variable {N : ℕ} {D : MultiDiagram N} {m : Fin D.k} {T : Set (Fin N)} {a b i j l : Fin N}

section Side

variable (h : IsSide D m T) (hk : D.k = 1)
include h hk

/-- Related families are joined. -/
theorem IsSide.systemsJoined (hab : a ≠ b) (ha : a ∈ T) (hb : b ∈ T) :
    MOV.SystemsJoined (range D.w) (D.curve a) (D.curve b) := by
  have : Subsingleton (Fin D.k) := by rw [hk]; infer_instance
  have hw : range D.w = {D.w m} := by
    ext x
    simp only [mem_range, mem_singleton_iff]
    exact ⟨fun ⟨j, hj⟩ => hj ▸ congrArg D.w (Subsingleton.elim j m), fun h => ⟨m, h.symm⟩⟩
  have hs := fun c => (isDiagramFamily_iff_isSystem (D := D.pair a b hab) hk).1
    (isDiagramFamily_curve D hab c)
  obtain ⟨γ, hγu, hγ, hj⟩ := exists_systemsJoined (hw ▸ hs a) (h.joined a ha b hb)
  rw [← hw] at hγ hj
  exact hj.tail ⟨hγ, hs b, .inl (hγ.isSmoothCircleIsotopy hγu.symm)⟩

/-- **Three related families are a block.** -/
theorem IsSide.isBlock_face (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l) (hi : i ∈ T) (hj : j ∈ T)
    (hl : l ∈ T) (y : D.Generator j l) :
    IsBlock (D.face _ (injective_vec₃ hij hjl hil) (by norm_num)) := by
  have hT : ∀ a : Fin 3, ![i, j, l] a ∈ T := fun a => by fin_cases a; exacts [hi, hj, hl]
  have he := injective_vec₃ hij hjl hil
  refine ⟨hk, isAdmissible_of_nonneg fun φ hφ hpos p hp => ?_, fun a b => ?_⟩
  · have : LocallyConnectedSpace D.Surface := ChartedSpace.locallyConnectedSpace ℂ D.Surface
    obtain ⟨P, P', hP, hP', hadd⟩ := exists_add_of_isMultiPeriodicDomain
      (D := D.face _ he (by norm_num)) hk (i := 0) (j := 1) (l := 2) (by decide) (by decide)
      (by decide) (by decide) (h.isBlock j hj l hl) y hφ
    have hsub : (⋃ a, circleSet ((D.face _ he (by norm_num)).curve a)) ⊆
        ⋃ a, circleSet (D.curve a) :=
      iUnion_subset fun a => subset_iUnion (fun a => circleSet (D.curve a)) (![i, j, l] a)
    have key := h.eq_zero (P + P') (add_mem (AddSubgroup.subset_closure ⟨i, hi, j, hj, hij, hP⟩)
      (AddSubgroup.subset_closure ⟨j, hj, l, hl, hjl, hP'⟩)) fun q hq =>
        (hpos q fun hm => hq (hsub hm)).trans_eq (hadd q fun hm => hq (hsub hm))
    have hC : IsClosed (⋃ a, circleSet ((D.face _ he (by norm_num)).curve a)) :=
      isClosed_iUnion_of_finite fun a =>
        isClosed_familySet (D.face _ he (by norm_num)).isCurveFamily_curve a
    have hφc : ContinuousOn φ (⋃ a, circleSet ((D.face _ he (by norm_num)).curve a))ᶜ :=
      (hφ.isSplit 0).continuousOn.mono (compl_subset_compl.2 (union_subset
        (subset_iUnion (fun a => circleSet ((D.face _ he (by norm_num)).curve a)) 0)
        (iUnion₂_subset fun a _ =>
          subset_iUnion (fun a => circleSet ((D.face _ he (by norm_num)).curve a)) a)))
    obtain ⟨q, hqD, hq, hqC⟩ := D.dense_compl_curves.inter_nhds_nonempty
      ((Surgery.eventually_eq_of_continuousOn hC.isOpen_compl hφc hp).and
        (hC.isOpen_compl.mem_nhds hp))
    rw [← hq, hadd q hqC]
    exact key q hqD
  · by_cases hab : a = b
    · exact hab ▸ .refl _ _
    · exact h.systemsJoined hk (he.ne hab) (hT a) (hT b)

end Side

/-- The part of level zero of a chain of torsion generators. -/
def zeroPart (m : Fin D.k) : (torsionGenerators D m a b × ↥(Iic (0 : ℤ)) →₀ ZMod 2) →ₗ[ZMod 2]
    (D.Generator a b →₀ ZMod 2) :=
  hatPart _ ∘ₗ FurtherTheory.FloerNaturality.levelShift (ZMod 2) _ 0 (Iic 0) Flavour.hat.levels

/-- The coefficients of the part of level zero. -/
theorem zeroPart_apply (v : torsionGenerators D m a b × ↥(Iic (0 : ℤ)) →₀ ZMod 2)
    (x : torsionGenerators D m a b) : zeroPart m v x = v (x, ⟨0, mem_Iic.2 le_rfl⟩) := by
  rw [zeroPart, LinearMap.comp_apply, hatPart_apply, levelShift_apply,
    dif_pos (by simp)]
  rfl

/-- The part of level zero of a generator. -/
theorem zeroPart_single (p : torsionGenerators D m a b × ↥(Iic (0 : ℤ))) (r : ZMod 2) :
    zeroPart m (Finsupp.single p r) = if (p.2 : ℤ) = 0 then Finsupp.single p.1.1 r else 0 := by
  obtain ⟨x, n, hn⟩ := p
  refine Finsupp.ext fun y => ?_
  by_cases hy : y ∈ torsionGenerators D m a b
  · rw [show y = (⟨y, hy⟩ : torsionGenerators D m a b).1 from rfl, zeroPart_apply]
    by_cases h0 : n = 0
    · subst h0
      rw [if_pos rfl]
      by_cases hxy : x = ⟨y, hy⟩
      · subst hxy
        simp
      · rw [Finsupp.single_eq_of_ne fun h => hxy (congrArg Prod.fst h).symm,
          Finsupp.single_eq_of_ne fun h => hxy (Subtype.ext h).symm]
    · rw [if_neg h0, Finsupp.single_eq_of_ne fun h => h0 (congrArg (fun q => (q.2 : ℤ)) h).symm]
      rfl
  · rw [zeroPart, LinearMap.comp_apply, hatPart_of_notMem hy]
    split_ifs
    · exact (Finsupp.single_eq_of_ne fun h : y = x.1 => hy (h ▸ x.2)).symm
    · rfl

/-- **The hat product of parts of level zero.** -/
theorem triangleMap_zeroPart_apply (hk : D.k = 1) (hil : i ≠ l) {K : D.FamilyOn}
    (hneg : ∀ (x : D.Generator i j) (y : D.Generator j l) (v : D.Generator i l) n, n < 0 →
      triangles m K x y v n = 0)
    (t : torsionGenerators D m i j × ↥(Iic (0 : ℤ)) →₀ ZMod 2)
    (u : torsionGenerators D m j l × ↥(Iic (0 : ℤ)) →₀ ZMod 2) (v : D.Generator i l) :
    triangleMap (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) D.w K
        (zeroPart m t ⊗ₜ zeroPart m u) v =
      t.sum fun p r => r * u.sum fun q r' =>
        r' * triangles m K p.1.1 q.1.1 v ((p.2 : ℤ) + (q.2 : ℤ)) := by
  induction t using Finsupp.induction_linear with
  | zero => simp
  | add t t' h h' =>
    rw [map_add, TensorProduct.add_tmul, map_add, Finsupp.add_apply, h, h',
      Finsupp.sum_add_index' (fun _ => zero_mul _) fun _ _ _ => add_mul _ _ _]
  | single p r =>
    rw [Finsupp.sum_single_index (zero_mul _)]
    induction u using Finsupp.induction_linear with
    | zero => simp
    | add u u' h h' =>
      rw [map_add, TensorProduct.tmul_add, map_add, Finsupp.add_apply, h, h',
        Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _), mul_add]
    | single q r' =>
      have hp := mem_Iic.1 p.2.2
      have hq := mem_Iic.1 q.2.2
      rw [Finsupp.sum_single_index (zero_mul _), zeroPart_single, zeroPart_single]
      by_cases h : (p.2 : ℤ) = 0 ∧ (q.2 : ℤ) = 0
      · rw [if_pos h.1, if_pos h.2, h.1, h.2, add_zero, ← triangleMap_single_apply hk m hil K]
        rcases (by decide : ∀ r : ZMod 2, r = 0 ∨ r = 1) r with rfl | rfl <;>
          rcases (by decide : ∀ r : ZMod 2, r = 0 ∨ r = 1) r' with rfl | rfl <;> simp
      · rw [hneg _ _ _ _ (by omega), mul_zero, mul_zero]
        rcases not_and_or.1 h with h | h <;> simp [if_neg h]

variable [Fact (1 ≤ (3 : ℝ≥0∞))] {Δ : MultiAnalyticData D} {δ : PointedDegree} (hδ : IsMoveDegree δ)
  (h : IsSide D m T) (hk : D.k = 1)
include hδ h hk

section Pair

variable (hab : a ≠ b) (ha : a ∈ T) (hb : b ∈ T) {Q : D.PathOn} (hQ : Δ.IsRegularPath 3 a b hab Q)
include ha hb hQ

/-- **The degree of a top generator** is half the number of circles. -/
theorem exists_degree_of_isTopGenerator {θ : D.Generator a b × ↥(Iic (0 : ℤ)) →₀ ZMod 2}
    (hθ : IsTopGenerator (range ∘ D.curve a) (range ∘ D.curve b) (D.w m) Q θ) :
    ∃ (M : D.Generator a b → ℤ) (e : ℤ),
      IsTorsionDegree (range ∘ D.curve a) (range ∘ D.curve b) (D.w m) M ∧
      (∀ (x y : torsionGenerators D m a b) d, (D.pair a b hab).HasDegreeDifference x.1 y.1 d →
        M x.1 - M y.1 = d) ∧
      (∀ x : torsionGenerators D m a b,
        δ (D.pair a b hab) x.1 - (D.d : ℚ) / 2 = (M x.1 - e : ℤ)) ∧
      IsTopCycle (restrictCoeff (discs m Q) (torsionGenerators D m a b) (torsionGenerators D m a b))
        (fun x => M x.1) (Iic 0) e (torsionPart m θ) := by
  obtain ⟨-, M, e, hM, hu⟩ := exists_isTopCycle_torsionPart hab hθ
  obtain ⟨M', e', w, hM', hδM, hw⟩ := exists_isTopCycle_half hδ (E := D.pair a b hab) hk
    (h.isAdmissible_pair hab ha hb) (h.systemsJoined hk hab ha hb) (A := Δ.pairData a b hab)
    ⟨hQ.path, hQ.isMinusRegular⟩ m
  have key : ∀ x y : torsionGenerators D m a b, M' y = M y.1 + (M' x - M x.1) := fun x y => by
    obtain ⟨φ, μ, n, hμ, hn⟩ := hθ.1 y.1 x.1 y.2 x.2
    have h₁ := hM y.1 x.1 y.2 x.2 φ μ n hμ hn
    have h₂ := hM' y x _ (hasDegreeDifference_of_class (D := D.pair a b hab) hk m φ hμ hn)
    omega
  refine ⟨M, e, hM, fun x y d hd => ?_, fun x => ?_, hu⟩
  · have := hM' x y d hd
    have := key x y
    omega
  · have := IsTopCycle.degree_eq (IsTopCycle.shift hu (key x)) hw
    exact (hδM x).trans (congrArg _ (by omega))

/-- **Top generators and highest hat classes.**  A cycle of torsion generators whose degree is half
the number of circles is a top generator exactly when its part of level zero is a highest class. -/
theorem isTopGenerator_ofBlock_iff {v : torsionGenerators D m a b × ↥(Iic (0 : ℤ)) →₀ ZMod 2}
    (hv : ∀ p ∈ v.support, δ (D.pair a b hab) p.1.1 + 2 * ((p.2 : ℤ) : ℚ) = (D.d : ℚ) / 2)
    (h0 : levelDifferential (restrictCoeff (discs m Q) (torsionGenerators D m a b)
      (torsionGenerators D m a b)) (Iic 0) v = 0) :
    IsTopGenerator (range ∘ D.curve a) (range ∘ D.curve b) (D.w m) Q (ofBlock _ _ v) ↔
      IsTopIn ((D.pair a b hab).hatDifferential Q) (topChains δ (D.pair a b hab))
        (zeroPart m v) := by
  have := (D.pair a b hab).finite_generator
  have : Subsingleton (Fin D.k) := by rw [hk]; infer_instance
  obtain ⟨θ, hθ⟩ := h.exists_isTopGenerator hk hab ha hb hQ
  obtain ⟨M, e, hM, hMd, hδM, hθ'⟩ := exists_degree_of_isTopGenerator hδ h hk hab ha hb hQ hθ
  have hclosed := isClassClosed_torsionGenerators m hab
  have hS := respectsBlock_discs hab hclosed m Q
  have H := isGradedBy_setCount (D := D.pair a b hab) hk m (J := Q)
    (M := fun x : torsionGenerators D m a b => M x.1) hMd
  have hsq := levelDifferential_setCount_sq (D := D.pair a b hab) hk
    (h.isAdmissible_pair hab ha hb) hclosed (A := Δ.pairData a b hab)
    ⟨hQ.path, hQ.isMinusRegular⟩ m H
  have hvM : v ∈ degreeChains (ZMod 2) (Iic 0) (fun x : torsionGenerators D m a b => M x.1) e :=
    (Finsupp.mem_supported _ _).2 fun p hp => by
      have h₁ := hv p hp
      have h₂ := hδM p.1
      have : ((M p.1.1 + 2 * (p.2 : ℤ) : ℤ) : ℚ) = e := by
        push_cast at h₂ ⊢
        linarith
      exact_mod_cast this
  have hneg := fun x y n hn => DiscLevels.count_of_neg (α := D.curve a) (β := D.curve b)
    (z := D.w m) (J := Q) x y (n := n) hn
  have hd := fun x y => MinusTriangle.levelCount_zero (a := range ∘ D.curve a)
    (b := range ∘ D.curve b) D.w m Q x y
  have hT : topChains δ (D.pair a b hab) = _ := topChains_eq (E := D.pair a b hab) hk hδM
  have key : IsTopCycle (restrictCoeff (discs m Q) (torsionGenerators D m a b)
      (torsionGenerators D m a b)) (fun x => M x.1) (Iic 0) e v ↔
        IsTopIn ((D.pair a b hab).hatDifferential Q) (topChains δ (D.pair a b hab))
          (zeroPart m v) := by
    rw [hT]
    have hθhat := (isTopCycle_hat_iff H hsq hθ'.mem_degreeChains hθ'.differential_eq_zero).2 hθ'
    refine (isTopCycle_hat_iff H hsq hvM h0).symm.trans
      ⟨isTopIn_hatPart hS hneg hd, fun hin => ?_⟩
    exact IsTopCycle.of_sub_mem_range hθhat (by simpa using levelShift_mem_degreeChains 0 hvM)
      (by rw [← (levelShift_nonPositive H v).1, h0, map_zero])
      (sub_mem_range_of_isTopIn hS hneg hd hθhat hin)
  refine ⟨fun ht => key.1 ?_, fun hin =>
    (isTopGenerator_iff hS).2 ⟨hθ.1, M, e, v, hM, key.2 hin, rfl⟩⟩
  obtain ⟨M', e', -, -, hδM', hv'⟩ := exists_degree_of_isTopGenerator hδ h hk hab ha hb hQ ht
  have e₁ : torsionPart m (ofBlock _ _ v) = v := toBlock_ofBlock _ v
  rw [e₁] at hv'
  have := IsTopCycle.shift (M' := fun x => M x.1) (a := e - e') hv' fun x => by
    have : M x.1 - e = M' x.1 - e' := by exact_mod_cast (hδM x).symm.trans (hδM' x)
    omega
  rwa [add_sub_cancel] at this

/-- The degree of a top generator, read at its generators. -/
theorem degree_of_isTopGenerator {θ : D.Generator a b × ↥(Iic (0 : ℤ)) →₀ ZMod 2}
    (hθ : IsTopGenerator (range ∘ D.curve a) (range ∘ D.curve b) (D.w m) Q θ) :
    ∀ p ∈ (torsionPart m θ).support,
      δ (D.pair a b hab) p.1.1 + 2 * ((p.2 : ℤ) : ℚ) = (D.d : ℚ) / 2 := fun p hp => by
  obtain ⟨M, e, -, -, hδM, hθ'⟩ := exists_degree_of_isTopGenerator hδ h hk hab ha hb hQ hθ
  have h₁ : M p.1.1 + 2 * (p.2 : ℤ) = e := (Finsupp.mem_supported _ _).1 hθ'.mem_degreeChains hp
  have h₂ := hδM p.1
  rw [← h₁] at h₂
  push_cast at h₂
  linarith

end Pair

omit hδ

section Product

variable (hi : i ∈ T) (hj : j ∈ T) (hl : l ∈ T) {hij : i ≠ j} {hjl : j ≠ l} {hil : i ≠ l}
  {J : Fin N → Fin N → D.PathOn} (hP : Δ.IsRegularPath 3 i j hij (J i j))
  (hQ : Δ.IsRegularPath 3 j l hjl (J j l)) (hR : Δ.IsRegularPath 3 i l hil (J i l)) {K : D.FamilyOn}
  (hK : Δ.IsRegularFamily 3 J i j l K) {t : D.Generator i j × ↥(Iic (0 : ℤ)) →₀ ZMod 2}
  {u : D.Generator j l × ↥(Iic (0 : ℤ)) →₀ ZMod 2}
  (ht : IsTopGenerator (range ∘ D.curve i) (range ∘ D.curve j) (D.w m) (J i j) t)
  (hu : IsTopGenerator (range ∘ D.curve j) (range ∘ D.curve l) (D.w m) (J j l) u)
include hi hj hl hP hQ hR hK ht hu

/-- **Products of top generators are top generators.** -/
theorem IsSide.isTopGenerator_levelMap :
    IsTopGenerator (range ∘ D.curve i) (range ∘ D.curve l) (D.w m) (J i l)
      (levelMap (rightProduct m K u) (Iic 0) t) := by
  have := (D.pair i j hij).finite_generator
  have := (D.pair j l hjl).finite_generator
  have := (D.pair i l hil).finite_generator
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  have hp' : (3 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  obtain ⟨δ, hδ, hδ'⟩ := exists_hasProductDegree
  have hneg := fun (x : D.Generator i j) (y : D.Generator j l) (v : D.Generator i l) n hn =>
    triangles_of_neg hK m x y v (n := n) hn
  -- triangles between torsion generators
  have H : IsProductSetting D m .minus .minus .minus (torsionGenerators D m i j)
      (torsionGenerators D m j l) (torsionGenerators D m i l) :=
    isProductSetting_upper Δ hk hij hjl hil h.isBlock (isClassClosed_torsionGenerators m hil)
      (h.hasBlockGuard hk hil hi hl _) (fun _ => h.hasBlockGuard hk hil hi hl _) hj hl
      (isClassClosed_torsionGenerators m hij) (h.hasBlockGuard hk hij hi hj _)
      (fun _ => h.hasBlockGuard hk hij hi hj _) (h.hasBlockGuard hk hjl hj hl _)
  have hc : IsTriangleCount Δ 3 m J (torsionGenerators D m i j) (torsionGenerators D m j l)
    (torsionGenerators D m i l) (triangles m K) := fun _ => ⟨K, hK, fun _ _ _ _ _ _ _ _ => rfl⟩
  set c : torsionGenerators D m i j → torsionGenerators D m i l → ℤ → ZMod 2 :=
    cornerSum (fun x (y : torsionGenerators D m j l) v => triangles m K x.1 y.1 v.1)
      (torsionPart m u) with hcdef
  have hcf : HasFlavour .minus c := (hc.hasProductFlavour H).cornerSum (torsionPart m u)
  have hminus : (-1 : ℤ) ∈ Flavour.minus.levels := by simp [Flavour.minus]
  -- the product as a chain of torsion generators
  have hmem : ∀ {x : D.Generator i j} {v : D.Generator i l} {n}, rightProduct m K u x v n ≠ 0 →
      (x ∈ torsionGenerators D m i j ↔ v ∈ torsionGenerators D m i l) := fun {x v n} hne => by
    obtain ⟨y, hy, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    obtain ⟨ψ, -⟩ := MinusTriangle.exists_class_of_triangleLevelCount_ne_zero
      (right_ne_zero_of_mul hne)
    exact mem_torsionGenerators_iff hk m hij hjl hil h.isBlock hj hl
      (mem_torsionGenerators_of_isTopGenerator hu y hy) ψ
  have hprod : levelMap (rightProduct m K u) (Iic 0) t =
      ofBlock _ _ (levelMap c (Iic 0) (torsionPart m t)) := by
    classical
    let f : D.Generator i j → D.Generator i l → ℤ → ZMod 2 := fun x =>
      if x ∈ torsionGenerators D m i j then rightProduct m K u x else 0
    have hf : ∀ x ∈ torsionGenerators D m i j, f x = rightProduct m K u x := fun x hx => if_pos hx
    have hx : ∀ {x v n}, f x v n ≠ 0 → x ∈ torsionGenerators D m i j := fun {x v n} hne => by
      by_contra hx
      exact hne (congrFun₂ (if_neg hx : f x = 0) v n)
    have hfb : RespectsBlock f (torsionGenerators D m i j) (torsionGenerators D m i l) :=
      fun x v n hne => hmem (hf x (hx hne) ▸ hne)
    have hfc : restrictCoeff f (torsionGenerators D m i j) (torsionGenerators D m i l) = c := by
      rw [hcdef, ← restrictCoeff_rightProduct hjl hu K]
      exact funext₂ fun x v => congrFun (hf x x.2) v
    have hfs : FlavourLevels.IsSummable f (Iic 0) := isSummable_of_finite (fun x v => by
      by_cases h : x ∈ torsionGenerators D m i j ∧ v ∈ torsionGenerators D m i l
      · exact (hfc ▸ hcf.finite hminus : ∀ x v, {n | restrictCoeff f _ _ x v n ≠ 0}.Finite)
          ⟨x, h.1⟩ ⟨v, h.2⟩
      · exact finite_empty.subset fun n hne => h ⟨hx hne, (hfb x v n hne).1 (hx hne)⟩) _
    rw [← hfc, ← FlavourLevels.levelMap_ofBlock hfb hfs, ofBlock_torsionPart hij ht]
    exact levelMap_congr fun p hp =>
      (hf p.1 (mem_torsionGenerators_of_isTopGenerator ht p hp)).symm
  have h0 : levelDifferential (restrictCoeff (discs m (J i l)) (torsionGenerators D m i l)
      (torsionGenerators D m i l)) (Iic 0) (levelMap c (Iic 0) (torsionPart m t)) = 0 := by
    have comm := convolve_cornerSum_comm (H.snd.hasFlavour_discs hp hp' hk hQ)
      (hc.hasProductFlavour H) (hc.productBoundary_eq_zero H hp hp' hP hQ hR)
      (levelDifferential_torsionPart hjl hu)
    have hdP := H.fst.hasFlavour_discs (m := m) hp hp' hk hP
    have hdR := H.top.hasFlavour_discs (m := m) hp hp' hk hR
    have e := (levelMap_comp_nonPositive hcf hdR).trans ((congrArg (levelMap · (Iic 0))
      comm.symm).trans (levelMap_comp_nonPositive hdP hcf).symm)
    exact (LinearMap.congr_fun e (torsionPart m t)).trans ((congrArg (levelMap c (Iic 0))
      (levelDifferential_torsionPart hij ht)).trans (map_zero _))
  have hdeg : ∀ p ∈ (levelMap c (Iic 0) (torsionPart m t)).support,
      δ (D.pair i l hil) p.1.1 + 2 * ((p.2 : ℤ) : ℚ) = (D.d : ℚ) / 2 := by
    rintro ⟨v, n⟩ hv
    have hne := Finsupp.mem_support_iff.1 hv
    rw [FlavourLevels.levelMap_apply (isSummable_of_finite (hcf.finite hminus) _)] at hne
    obtain ⟨x, hx, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    obtain ⟨y, hy, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul hne)
    obtain ⟨ψ, hμ, hn⟩ := MinusTriangle.exists_class_of_triangleLevelCount_ne_zero
      (right_ne_zero_of_mul hne)
    have e : δ (D.pair i l hil) v.1 - δ (D.pair i j hij) x.1.1 = δ (D.pair j l hjl) y.1.1 -
        (D.d : ℚ) / 2 - ((0 - 2 * ((x.2 : ℤ) - n + y.2) : ℤ) : ℚ) :=
      (hδ' (D.pair i j hij) (isDiagramFamily_curve D hij i) (isDiagramFamily_curve D hij j)
        (isDiagramFamily_curve D hij l) (D.transverse i j hij) (D.transverse j l hjl)
        (D.transverse i l hil) m x.1.1 y.1.1 v.1 ψ 0 _ hk (D.no_triple_point i j l hij hjl hil)
        (h.isBlock j hj l hl)
        ((isTorsionAt_iff_isTorsionGenerator (E := D.pair i j hij) hk m x.1.1).2 x.1.2)
        ((isTorsionAt_iff_isTorsionGenerator (E := D.pair j l hjl) hk m y.1.1).2 y.1.2) hμ hn).2
    have e₁ := degree_of_isTopGenerator hδ h hk hij hi hj hP ht x hx
    have e₂ := degree_of_isTopGenerator hδ h hk hjl hj hl hQ hu y hy
    push_cast at e ⊢
    linarith
  -- the parts of level zero
  have hzt := (isTopGenerator_ofBlock_iff hδ h hk hij hi hj hP
    (degree_of_isTopGenerator hδ h hk hij hi hj hP ht) (levelDifferential_torsionPart hij ht)).1
    (by rwa [ofBlock_torsionPart hij ht])
  have hzu := (isTopGenerator_ofBlock_iff hδ h hk hjl hj hl hQ
    (degree_of_isTopGenerator hδ h hk hjl hj hl hQ hu) (levelDifferential_torsionPart hjl hu)).1
    (by rwa [ofBlock_torsionPart hjl hu])
  have hz : zeroPart m (levelMap c (Iic 0) (torsionPart m t)) = triangleMap (range ∘ D.curve i)
      (range ∘ D.curve j) (range ∘ D.curve l) D.w K
        (zeroPart m (torsionPart m t) ⊗ₜ zeroPart m (torsionPart m u)) := by
    refine Finsupp.ext fun v => ?_
    rw [triangleMap_zeroPart_apply hk hil hneg]
    by_cases hv : v ∈ torsionGenerators D m i l
    · refine (zeroPart_apply _ ⟨v, hv⟩).trans ((FlavourLevels.levelMap_apply
        (isSummable_of_finite (hcf.finite hminus) _) _ _ _).trans (Finsupp.sum_congr fun p _ => ?_))
      simp only [sub_zero, hcdef, cornerSum]
    · rw [zeroPart, LinearMap.comp_apply, hatPart_of_notMem hv]
      refine (Finset.sum_eq_zero fun p _ => mul_eq_zero_of_right _ (Finset.sum_eq_zero fun q _ =>
        mul_eq_zero_of_right _ (by_contra fun hne => hv ?_))).symm
      obtain ⟨ψ, -⟩ := MinusTriangle.exists_class_of_triangleLevelCount_ne_zero hne
      exact (mem_torsionGenerators_iff hk m hij hjl hil h.isBlock hj hl q.1.2 ψ).1 p.1.2
  rw [hprod, isTopGenerator_ofBlock_iff hδ h hk hil hi hl hR hdeg h0, hz]
  -- triples of related families are unital
  obtain ⟨y⟩ : Nonempty (D.Generator j l) := by
    by_contra hemp
    have := not_nonempty_iff.1 hemp
    exact hzu.notMem_range (Subsingleton.elim 0 (zeroPart m (torsionPart m u)) ▸ zero_mem _)
  have he := injective_vec₃ hij hjl hil
  have hB := h.isBlock_face hk hij hjl hil hi hj hl y
  have hP' := (isRegularPath_face he (by norm_num) (a := 0) (b := 1) (by decide)).2 hP
  have hQ' := (isRegularPath_face he (by norm_num) (a := 1) (b := 2) (by decide)).2 hQ
  have hR' := (isRegularPath_face he (by norm_num) (a := 0) (b := 2) (by decide)).2 hR
  exact (hB.isUnitalFamily_iff_hasUnit (isTopChoice_topChains hδ hδ') (Δ.face _ he (by norm_num))
    (i := 0) (j := 1) (l := 2) (by decide) (by decide) (by decide) hP' hQ' hR' hK).2
    (hB.hasUnit hδ hδ' _ _ _ _ hP' hQ' hR') _ _ hzt hzu

end Product

/-- **Three related families** have top generators whose product is one. -/
theorem IsSide.hasTopProduct (Δ : MultiAnalyticData D) (hi : i ∈ T) (hj : j ∈ T) (hl : l ∈ T)
    (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l) : HasTopProduct Δ m hij hjl hil := by
  obtain ⟨P, hP⟩ := exists_regularPath Δ hij
  obtain ⟨Q, hQ⟩ := exists_regularPath Δ hjl
  obtain ⟨R, hR⟩ := exists_regularPath Δ hil
  obtain ⟨K, hK⟩ := exists_trianglePaths hP hQ hR
  obtain ⟨t, ht⟩ := h.exists_isTopGenerator hk hij hi hj hP
  obtain ⟨u, hu⟩ := h.exists_isTopGenerator hk hjl hj hl hQ
  have e₁ := trianglePaths_fst (i := i) (l := l) P Q R hjl
  have e₂ := trianglePaths_snd (i := i) (l := l) P Q R hij
  have e₃ := trianglePaths_top (i := i) (l := l) P Q R
  exact ⟨P, Q, R, K, t, u, hP, hQ, hR, hK, ht, hu, e₃ ▸ h.isTopGenerator_levelMap hk hi hj hl
    (e₁.symm ▸ hP) (e₂.symm ▸ hQ) (e₃.symm ▸ hR) hK (e₁.symm ▸ ht) (e₂.symm ▸ hu)⟩

end FurtherProofs.FloerNaturality
