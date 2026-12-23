/-
The gauges between two ends on a leg and a fused end.
-/
import Canon.Lemmas.FusionTheory.WalkerWang.BondGauges
import Canon.Lemmas.FusionTheory.WalkerWang.SplittingFusing
import Canon.Lemmas.FusionTheory.WalkerWang.SplittingShared

/-!
# Two ends on a leg in channels

The coefficients of two ends on one leg in fused ends are the gauge of fusion of the edge, along
it on the root at the start of a visit and on the two other legs at its end. The fused end is
carried into the word of two points by a fixed unitary.

## Main definitions

* `FusionTheory.SplittingVertex.fusingStart`, `fusingEnd`: the fused end as two points, at the
  start and at the end of a visit.

## Main results

* `FusionTheory.SplittingVertex.doubleVec_eq_sum_fusedVec_start`,
  `doubleVec_eq_sum_fusedVec_end`: the expansions.
* `FusionTheory.SplittingVertex.fusedVec_fusingEnd_comp_adjointHom`: the inner products at the end.
* `FusionTheory.SplittingVertex.labels_bondGauge_start`, `labels_bondGauge_end`: the labels.
-/

open CategoryTheory MonoidalCategory BraidSlide

-- the sums over states and junctions need a larger search for instances
set_option synthInstance.maxSize 1024

universe u

namespace FusionTheory

variable {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M} (B : T.Braiding)

open BondPair

/-- The gauge of fusion where the loop runs along, at the junctions of a pair. -/
theorem bondGauge_true_apply {s t D U : M} (h : Bool) (r : Pairs T s t D U)
    (l : Fusions T t s D U) :
    bondGauge B s t true h (⟨s, r.1, U, r.2.1⟩, ⟨t, D, r.1, r.2.2⟩)
      (⟨l.1, l.2.1⟩, ⟨l.1, D, U, l.2.2⟩) = gaugeAlong B h s t D U r l :=
  liftBlocks_apply pairJunctions_injective fusionJunction_injective (D, U) r l

/-- The gauge of fusion where the loop runs against, at the junctions of a pair. -/
theorem bondGauge_false_apply {s t D U : M} (h : Bool) (r : Pairs T t s D U)
    (l : Fusions T t s D U) :
    bondGauge B s t false h (⟨s, D, r.1, r.2.2⟩, ⟨t, r.1, U, r.2.1⟩)
      (⟨l.1, l.2.1⟩, ⟨l.1, D, U, l.2.2⟩) = gaugeAgainst T t s D U r l :=
  liftBlocks_apply (Prod.swap_injective.comp pairJunctions_injective) fusionJunction_injective
    (D, U) r l

namespace SplittingVertex

/-! ### The fused end as two points -/

/-- A fused end as the two points at the start of a visit, the standing one with label `s`. -/
noncomputable def fusingStart (h : Bool) (s t : M) (F : Frame M) : ∀ d : Leg,
    insWord (simpleObj T t ⊗ simpleObj T s) [simpleObj T (F .fst), simpleObj T (F .snd)]
        (gap (d, true)) ≅ standWord T s t F (standSlot d (gap (d, true))) :=
  letI := B.braidedCategory
  fun d => match d with
  | .root => insMapIso (crossing (!h) (simpleObj T t) (simpleObj T s)) _ 0 ≪≫
      blockSplit (simpleObj T s) (simpleObj T t) 0 _
  | .fst => blockSplit (simpleObj T t) (simpleObj T s) 0 _ ≪≫
      swapAdj (simpleObj T s) (simpleObj T t) 0 _
  | .snd => blockSplit (simpleObj T t) (simpleObj T s) 1 _ ≪≫
      swapAdj (simpleObj T s) (simpleObj T t) 1 _

/-- A fused end as the two points at the end of a visit, the standing one with label `t`. -/
noncomputable def fusingEnd (h : Bool) (s t : M) (F : Frame M) : ∀ d : Leg,
    insWord (simpleObj T t ⊗ simpleObj T s) [simpleObj T (F .fst), simpleObj T (F .snd)]
        (gap (d, true)) ≅ standWord T t s F (standSlot d (gap (d, true))) :=
  letI := B.braidedCategory
  fun d => match d with
  | .root => blockSplit (simpleObj T t) (simpleObj T s) 0 _
  | .fst => insMapIso (crossing (!h) (simpleObj T t) (simpleObj T s)) _ 0 ≪≫
      blockSplit (simpleObj T s) (simpleObj T t) 0 _ ≪≫
        swapAdj (simpleObj T t) (simpleObj T s) 0 _
  | .snd => insMapIso (crossing (!h) (simpleObj T t) (simpleObj T s)) _ 1 ≪≫
      blockSplit (simpleObj T s) (simpleObj T t) 1 _ ≪≫
        swapAdj (simpleObj T t) (simpleObj T s) 1 _

/-- The adjoint of an inserted morphism is the inserted adjoint. -/
theorem adjointHom_insMap {S S' : T.Obj} (g : S ⟶ S') : ∀ (l : List T.Obj) (i : ℕ),
    adjointHom (insMap g l i) = insMap (adjointHom g) l i
  | [], _ => adjointHom_whiskerRight g _
  | _ :: _, 0 => adjointHom_whiskerRight g _
  | X :: l, i + 1 => (adjointHom_whiskerLeft X _).trans
      (congrArg (X ◁ ·) (adjointHom_insMap g l i))

/-- Inserting a unitary isomorphism gives a unitary isomorphism. -/
theorem isUnitaryIso_insMapIso {S S' : T.Obj} {g : S ≅ S'} (hg : IsUnitaryIso g)
    (l : List T.Obj) (i : ℕ) : IsUnitaryIso (insMapIso g l i) :=
  (adjointHom_insMap g.hom l i).trans (congrArg (insMap · l i) hg)

/-- The splitting of a block of two strings is unitary. -/
theorem isUnitaryIso_blockSplit (S S' : T.Obj) :
    ∀ (i : ℕ) (l : List T.Obj), IsUnitaryIso (blockSplit S S' i l)
  | 0, [] => isUnitaryIso_associator _ _ _
  | 0, _ :: _ => isUnitaryIso_associator _ _ _
  | i + 1, [] => isUnitaryIso_blockSplit S S' i []
  | i + 1, X :: l => (isUnitaryIso_blockSplit S S' i l).whiskerLeft X

/-- The exchange of two adjacent strings is unitary. -/
theorem isUnitaryIso_swapAdj (S S' : T.Obj) :
    ∀ (i : ℕ) (l : List T.Obj), IsUnitaryIso (swapAdj S S' i l)
  | 0, _ => adjointHom_id _
  | i + 1, [] => isUnitaryIso_swapAdj S S' i []
  | i + 1, X :: l => (isUnitaryIso_swapAdj S S' i l).whiskerLeft X

/-- The isomorphism of a fused end at the end of a visit is unitary. -/
theorem isUnitaryIso_fusingEnd (h : Bool) (s t : M) (F : Frame M) :
    ∀ d, IsUnitaryIso (fusingEnd B h s t F d)
  | .root => isUnitaryIso_blockSplit _ _ _ _
  | .fst => (isUnitaryIso_insMapIso (B.isUnitaryIso_crossing _ _ _) _ _).trans
      ((isUnitaryIso_blockSplit _ _ _ _).trans (isUnitaryIso_swapAdj _ _ _ _))
  | .snd => (isUnitaryIso_insMapIso (B.isUnitaryIso_crossing _ _ _) _ _).trans
      ((isUnitaryIso_blockSplit _ _ _ _).trans (isUnitaryIso_swapAdj _ _ _ _))

/-- Inserting the zero morphism gives zero. -/
theorem insMap_zero (S S' : T.Obj) : ∀ (l : List T.Obj) (i : ℕ), insMap (0 : S ⟶ S') l i = 0
  | [], _ => MonoidalPreadditive.zero_whiskerRight
  | _ :: _, 0 => MonoidalPreadditive.zero_whiskerRight
  | X :: l, i + 1 => (congrArg (X ◁ ·) (insMap_zero S S' l i)).trans
      MonoidalPreadditive.whiskerLeft_zero

/-- Fused ends carried on by a unitary are orthonormal. -/
theorem fusedVec_comp_adjointHom {t s : M} {d : Leg} {F : Frame M} {X : T.Obj}
    {e : insWord (simpleObj T t ⊗ simpleObj T s) [simpleObj T (F .fst), simpleObj T (F .snd)]
      (gap (d, true)) ≅ X} (he : IsUnitaryIso e) (l l' : Fused T t s d F) :
    fusedVec e.hom l ≫ adjointHom (fusedVec e.hom l') =
      (if l = l' then (1 : ℂ) else 0) • 𝟙 (simpleObj T (F .root)) := by
  obtain ⟨w, al, x⟩ := l
  obtain ⟨w', al', x'⟩ := l'
  simp only [fusedVec, adjointHom_comp, Category.assoc, adjointHom_insMap]
  rw [← Category.assoc e.hom, he.hom_comp_adjoint, Category.id_comp,
    insMap_comp_assoc (splitting al) (adjointHom (splitting al'))]
  by_cases hw : w = w'
  · subst hw
    rw [splitting_comp_adjointHom]
    by_cases ha : al = al'
    · subst ha
      rw [if_pos rfl, one_smul, insMap_id, Category.id_comp, vec_comp_adjointHom]
      by_cases hx : x = x' <;> simp [hx]
    · rw [if_neg ha, zero_smul, if_neg fun h => ha (by cases h; rfl),
        zero_smul, insMap_zero, Limits.zero_comp, Limits.comp_zero]
  · rw [hom_simpleObj_eq_zero hw (splitting al ≫ adjointHom (splitting al')), insMap_zero,
      Limits.zero_comp, Limits.comp_zero, if_neg fun h => hw (congrArg Sigma.fst h), zero_smul]

/-! ### The expansions -/

/-- The fused ends with one state are the channels of a pair on the leg. -/
theorem sum_smul_fusedVec_eq {t s D U : M} {d : Leg} {F : Frame M} {X : T.Obj} (along h : Bool)
    (jk : (Σ a b c, T.V a b c) × (Σ a b c, T.V a b c)) (y : Σ a b c, T.V a b c)
    (ψ : insWord (simpleObj T t ⊗ simpleObj T s) [simpleObj T (F .fst), simpleObj T (F .snd)]
      (gap (d, true)) ⟶ X)
    (emb : Fusions T t s D U → Fused T t s d F) (hemb : Function.Injective emb)
    (hy : ∀ l, (emb l).2.2.state = y) (hsur : ∀ l, l.2.2.state = y → l ∈ Set.range emb)
    (c : Fusions T t s D U → ℂ)
    (hc : ∀ l, bondGauge B s t along h jk (⟨(emb l).1, (emb l).2.1⟩, (emb l).2.2.junction) = c l) :
    ∑ l, (if l.2.2.state = y then
        bondGauge B s t along h jk (⟨l.1, l.2.1⟩, l.2.2.junction) else 0) • fusedVec ψ l =
      ∑ l, c l • fusedVec ψ (emb l) := by
  refine (Fintype.sum_of_injective emb hemb _ _ (fun l hl => ?_) fun l => ?_).symm
  · rw [if_neg fun e => hl (hsur l e), zero_smul]
  · rw [if_pos (hy l), hc]

/-- Two ends on a leg at the start of a visit, in fused ends. -/
theorem doubleVec_eq_sum_fusedVec_start (h : Bool) {s t : M} {F : Frame M} :
    ∀ {d : Leg} (D : Double T s t d d F),
      doubleVec D = ∑ l : Fused T t s d F,
        (if l.2.2.state = D.2.2.state then
          bondGauge B s t (decide (d = .root)) h (D.2.1.toSigma, D.2.2.junction)
            (⟨l.1, l.2.1⟩, l.2.2.junction) else 0) • fusedVec (fusingStart B h s t F d).hom l
  | .root, ⟨e, j, dd, jt, i⟩ => by
    let _ := B.braidedCategory
    refine Eq.trans ?_ (sum_smul_fusedVec_eq B true h _ _ _
      (fun l : Fusions T t s dd (F .root) => (⟨l.1, l.2.1, dd, l.2.2, i⟩ : Fused T t s .root F))
      (by rintro ⟨w, al, g⟩ ⟨w', al', g'⟩ e; cases e; rfl) (fun l => rfl) ?_
      (gaugeAlong B h s t dd (F .root) ⟨e, j, jt⟩)
      fun l => bondGauge_true_apply B h ⟨e, j, jt⟩ l).symm
    · refine (stand_root_fusion B h j jt i).trans (Finset.sum_congr rfl fun l _ => ?_)
      exact congrArg (_ • ·) (congrArg (_ ≫ ·)
        ((congrArg (· ≫ _) (insMap_comp _ _ _ _).symm).trans (Category.assoc _ _ _)))
    · rintro ⟨w, al, d', g, i'⟩ hst
      simp only [Tree.state] at hst
      cases hst
      exact ⟨⟨w, al, g⟩, rfl⟩
  | .fst, ⟨e, j, dd, jt, i⟩ => by
    refine Eq.trans ?_ (sum_smul_fusedVec_eq B false h _ _ _
      (fun l : Fusions T t s (F .fst) dd => (⟨l.1, l.2.1, dd, l.2.2, i⟩ : Fused T t s .fst F))
      (by rintro ⟨w, al, g⟩ ⟨w', al', g'⟩ e; cases e; rfl) (fun l => rfl) ?_
      (gaugeAgainst T t s (F .fst) dd ⟨e, jt, j⟩)
      fun l => bondGauge_false_apply B h ⟨e, jt, j⟩ l).symm
    · refine (stand_fst_fusion j jt i).trans (Finset.sum_congr rfl fun l _ => ?_)
      rfl
    · rintro ⟨w, al, d', g, i'⟩ hst
      simp only [Tree.state] at hst
      cases hst
      exact ⟨⟨w, al, g⟩, rfl⟩
  | .snd, ⟨e, j, dd, jt, i⟩ => by
    refine Eq.trans ?_ (sum_smul_fusedVec_eq B false h _ _ _
      (fun l : Fusions T t s (F .snd) dd => (⟨l.1, l.2.1, dd, l.2.2, i⟩ : Fused T t s .snd F))
      (by rintro ⟨w, al, g⟩ ⟨w', al', g'⟩ e; cases e; rfl) (fun l => rfl) ?_
      (gaugeAgainst T t s (F .snd) dd ⟨e, jt, j⟩)
      fun l => bondGauge_false_apply B h ⟨e, jt, j⟩ l).symm
    · refine (stand_snd_fusion j jt i).trans (Finset.sum_congr rfl fun l _ => ?_)
      rfl
    · rintro ⟨w, al, d', g, i'⟩ hst
      simp only [Tree.state] at hst
      cases hst
      exact ⟨⟨w, al, g⟩, rfl⟩

/-- Two ends on a leg at the end of a visit, in fused ends. -/
theorem doubleVec_eq_sum_fusedVec_end (h : Bool) {s t : M} {F : Frame M} :
    ∀ {d : Leg} (D : Double T t s d d F),
      doubleVec D = ∑ l : Fused T t s d F,
        (if l.2.2.state = D.2.2.state then
          bondGauge B s t (decide (d ≠ .root)) h (D.2.2.junction, D.2.1.toSigma)
            (⟨l.1, l.2.1⟩, l.2.2.junction) else 0) • fusedVec (fusingEnd B h s t F d).hom l
  | .root, ⟨e, j, dd, js, i⟩ => by
    refine Eq.trans ?_ (sum_smul_fusedVec_eq B false h _ _ _
      (fun l : Fusions T t s dd (F .root) => (⟨l.1, l.2.1, dd, l.2.2, i⟩ : Fused T t s .root F))
      (by rintro ⟨w, al, g⟩ ⟨w', al', g'⟩ e; cases e; rfl) (fun l => rfl) ?_
      (gaugeAgainst T t s dd (F .root) ⟨e, j, js⟩)
      fun l => bondGauge_false_apply B h ⟨e, j, js⟩ l).symm
    · refine (stand_root_fusion_against j js i).trans (Finset.sum_congr rfl fun l _ => ?_)
      rfl
    · rintro ⟨w, al, d', g, i'⟩ hst
      simp only [Tree.state] at hst
      cases hst
      exact ⟨⟨w, al, g⟩, rfl⟩
  | .fst, ⟨e, j, dd, js, i⟩ => by
    let _ := B.braidedCategory
    refine Eq.trans ?_ (sum_smul_fusedVec_eq B true h _ _ _
      (fun l : Fusions T t s (F .fst) dd => (⟨l.1, l.2.1, dd, l.2.2, i⟩ : Fused T t s .fst F))
      (by rintro ⟨w, al, g⟩ ⟨w', al', g'⟩ e; cases e; rfl) (fun l => rfl) ?_
      (gaugeAlong B h s t (F .fst) dd ⟨e, js, j⟩)
      fun l => bondGauge_true_apply B h ⟨e, js, j⟩ l).symm
    · refine (stand_fst_fusion_along B h j js i).trans (Finset.sum_congr rfl fun l _ => ?_)
      exact congrArg (_ • ·) (congrArg (_ ≫ ·)
        ((congrArg (· ≫ _) (insMap_comp _ _ _ _).symm).trans (Category.assoc _ _ _)))
    · rintro ⟨w, al, d', g, i'⟩ hst
      simp only [Tree.state] at hst
      cases hst
      exact ⟨⟨w, al, g⟩, rfl⟩
  | .snd, ⟨e, j, dd, js, i⟩ => by
    let _ := B.braidedCategory
    refine Eq.trans ?_ (sum_smul_fusedVec_eq B true h _ _ _
      (fun l : Fusions T t s (F .snd) dd => (⟨l.1, l.2.1, dd, l.2.2, i⟩ : Fused T t s .snd F))
      (by rintro ⟨w, al, g⟩ ⟨w', al', g'⟩ e; cases e; rfl) (fun l => rfl) ?_
      (gaugeAlong B h s t (F .snd) dd ⟨e, js, j⟩)
      fun l => bondGauge_true_apply B h ⟨e, js, j⟩ l).symm
    · refine (stand_snd_fusion_along B h j js i).trans (Finset.sum_congr rfl fun l _ => ?_)
      exact congrArg (_ • ·) (congrArg (_ ≫ ·)
        ((congrArg (· ≫ _) (insMap_comp _ _ _ _).symm).trans (Category.assoc _ _ _)))
    · rintro ⟨w, al, d', g, i'⟩ hst
      simp only [Tree.state] at hst
      cases hst
      exact ⟨⟨w, al, g⟩, rfl⟩

/-- The inner products of fused ends and two ends at the end of a visit. -/
theorem fusedVec_fusingEnd_comp_adjointHom (h : Bool) {s t : M} {F : Frame M} {d : Leg}
    (D : Double T t s d d F) (l' : Fused T t s d F) :
    fusedVec (fusingEnd B h s t F d).hom l' ≫ adjointHom (doubleVec D) =
      star (if l'.2.2.state = D.2.2.state then
          bondGauge B s t (decide (d ≠ .root)) h (D.2.2.junction, D.2.1.toSigma)
            (⟨l'.1, l'.2.1⟩, l'.2.2.junction) else 0) • 𝟙 (simpleObj T (F .root)) := by
  rw [doubleVec_eq_sum_fusedVec_end B h D, adjointHom_sum, Preadditive.comp_sum]
  simp only [adjointHom_smul, Linear.comp_smul,
    fusedVec_comp_adjointHom (isUnitaryIso_fusingEnd B h s t F d), smul_smul, mul_ite, mul_one,
    mul_zero, ← Finset.sum_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true]

/-- The labels of the gauge at the start of a visit. -/
theorem labels_bondGauge_start {s t : M} (d : Leg) (h : Bool)
    {jk : (Σ a b c, T.V a b c) × (Σ a b c, T.V a b c)}
    {il : (Σ w, T.V t s w) × (Σ a b c, T.V a b c)}
    (hne : bondGauge B s t (decide (d = .root)) h jk il ≠ 0) :
    jk.1.1 = s ∧ jk.2.1 = t ∧ innerOf d jk.1 = outerOf d jk.2 ∧
      outerOf d il.2 = outerOf d jk.1 ∧ innerOf d il.2 = innerOf d jk.2 := by
  obtain ⟨h1, h2, -, h4, h5, h6⟩ := labels_bondGauge B hne
  cases d <;> exact ⟨h1, h2, h4, h5, h6⟩

/-- The labels of the gauge at the end of a visit. -/
theorem labels_bondGauge_end {s t : M} (d : Leg) (h : Bool)
    {jk : (Σ a b c, T.V a b c) × (Σ a b c, T.V a b c)}
    {il : (Σ w, T.V t s w) × (Σ a b c, T.V a b c)}
    (hne : bondGauge B s t (decide (d ≠ .root)) h jk il ≠ 0) :
    jk.1.1 = s ∧ jk.2.1 = t ∧ innerOf d jk.2 = outerOf d jk.1 ∧
      outerOf d il.2 = outerOf d jk.2 ∧ innerOf d il.2 = innerOf d jk.1 := by
  obtain ⟨h1, h2, -, h4, h5, h6⟩ := labels_bondGauge B hne
  cases d <;> exact ⟨h1, h2, h4.symm, h6, h5⟩

end SplittingVertex

end FusionTheory
