/-
Near split paths the chord-free pairs are split quotients by the counts of the capped pieces.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Cap.MatchedGenerators
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Ends.Proofs.LeftCounts
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Quotient.LeftPiece
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Quotient.Proofs.HatMatrix
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.Proofs.PairCounts
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.Proofs.PairDiscs
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.Proofs.PairRegular
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.Proofs.Stability
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Finger.Proofs.Entries
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Upper.SplitCounts

/-!
# Split counts

Near a scaled split path with a small switch the counted classes into a pair with a chord-free
left part vanish at the neck, so their discs are those of the split path, where one factor is
constant.  So the pairs are a split quotient, by the hat matrix of the capped left piece, which is
the chord-free matrix, and by those of the capped pieces at the right path.

## Main results

* `FloerTheory.BorderedUniqueness.IsShielded.multiplicity_neckMarks`: classes into the pairs.
* `FloerTheory.BorderedUniqueness.hasSplitCounts_of_shielded`: split counts.
* `FloerTheory.BorderedUniqueness.IsLeftPiece.hasSplitCounts`: those of a left piece.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric Filter HeegaardFloer FloerAnalysis BorderedFloer BorderedFloer.Gluing
open FarFloer.Based FloerTheory.BorderedUniqueness.Cap FloerTheory.BorderedPairing
open Manifold3 (circleSet)
open SymmetricProductSpace (points)

noncomputable section

namespace FloerTheory.BorderedUniqueness

section Pairs

variable {W : PointedMatchedCircle 1} {L : AnalyticBorderedDiagram W.reverse}
  {H : AnalyticBorderedDiagram W}

local instance : Nonempty (GluedSurface L H) := ⟨gluedBasepoint L H⟩

/-- The two parts of a glued pair are determined by it. -/
theorem IsGluedPair.parts_eq {z : (gluedBased L H).Generator} {x x' : L.Generator}
    {y y' : H.Generator} (h : IsGluedPair L H z x y) (h' : IsGluedPair L H z x' y') :
    x = x' ∧ y = y' := by
  have hd : 0 < L.genus + H.genus := by simp only [AnalyticBorderedDiagram.genus]; omega
  refine ⟨Subtype.ext (Set.ext fun p => ?_), Subtype.ext (Set.ext fun p => ?_)⟩
  · by_cases hp : p ∈ L.alphaSet ∩ L.betaSet
    · exact (left_mem_points_iff L H hd z h hp).symm.trans (left_mem_points_iff L H hd z h' hp)
    · exact iff_of_false (fun hm => hp (mem_crossings_iff.1 (generator_subset L x hm)))
        fun hm => hp (mem_crossings_iff.1 (generator_subset L x' hm))
  · by_cases hp : p ∈ H.alphaSet ∩ H.betaSet
    · exact (right_mem_points_iff L H hd z h hp).symm.trans (right_mem_points_iff L H hd z h' hp)
    · exact iff_of_false (fun hm => hp (mem_crossings_iff.1 (generator_subset H y hm)))
        fun hm => hp (mem_crossings_iff.1 (generator_subset H y' hm))

/-- A pair of generators of the two capped pieces of an arc is a glued pair. -/
theorem isGluedPair_of_eq_appendTuple {i : Fin 2} {z : (gluedBased L H).Generator}
    {a : (leftBased L H i).Generator} {b : (cappedBased L H i).Generator}
    (hz : z.1 = Stab.appendTuple (a.1, b.1)) {x : L.Generator} {y : H.Generator}
    (ha : ∀ t, SymmetricProductSpace.mk t = a.1 → range t = left L H '' x.1)
    (hb : ∀ t, SymmetricProductSpace.mk t = b.1 → range t = right L H '' y.1) :
    IsGluedPair L H z x y := by
  intro t ht
  obtain ⟨p, hp⟩ := SymmetricProductSpace.mk_surjective a.1
  obtain ⟨q, hq⟩ := SymmetricProductSpace.mk_surjective b.1
  rw [← ha p hp, ← hb q hq]
  refine Set.ext fun r => ?_
  refine SymmetricProductSpace.mem_points_mk.symm.trans ?_
  rw [ht, hz, ← hp, ← hq]
  exact (Iff.of_eq (congrArg (r ∈ ·) (Stab.points_appendTuple _))).trans
    (Multiset.mem_add.trans (or_congr SymmetricProductSpace.mem_points_mk
      SymmetricProductSpace.mem_points_mk))

/-- **A glued pair is a pair of generators of the capped pieces** of the arc of its right part. -/
theorem IsGluedPair.exists_appendTuple {z : (gluedBased L H).Generator} {x : L.Generator}
    {y : H.Generator} (h : IsGluedPair L H z x y) :
    ∃ (i : Fin 2) (a : (leftBased L H i).Generator) (b : (cappedBased L H i).Generator),
      i ∈ H.occupied y ∧ z.1 = Stab.appendTuple (a.1, b.1) ∧
      (∀ t, SymmetricProductSpace.mk t = a.1 → range t = left L H '' x.1) ∧
      ∀ t, SymmetricProductSpace.mk t = b.1 → range t = right L H '' y.1 := by
  obtain ⟨i, a, b, hz, -, -⟩ := exists_eq_appendTuple L H z
  obtain ⟨eA, heA⟩ := exists_leftGenerator_equiv L H i
  obtain ⟨eC, heC⟩ := exists_cappedGenerator_equiv L H i
  obtain ⟨rfl, rfl⟩ :=
    h.parts_eq (isGluedPair_of_eq_appendTuple hz (heA a) (heC b))
  exact ⟨i, a, b, (eC b).2, hz, heA a, heC b⟩

/-- Two generators with the same points are equal. -/
theorem generator_eq_of_range_eq {D : BasedDiagram} {z z' : D.Generator} {X : Set D.Surface}
    (h : ∀ t, SymmetricProductSpace.mk t = z.1 → range t = X)
    (h' : ∀ t, SymmetricProductSpace.mk t = z'.1 → range t = X) : z = z' := by
  obtain ⟨e, he⟩ := nonempty_torus_equiv D.lower_disjoint D.upper_disjoint
  obtain ⟨t, -, ht⟩ := z.2.1
  obtain ⟨t', -, ht'⟩ := z'.2.1
  exact e.injective (Subtype.ext ((he z t ht).trans
    ((h t ht).trans ((h' t' ht').symm.trans (he z' t' ht').symm))))

/-- An arc determines a right generator that occupies it alone. -/
theorem eq_of_mem_occupied {y : H.Generator} {i j : Fin 2} (hi : i ∈ H.occupied y)
    (hj : j ∈ H.occupied y) : i = j := by
  obtain ⟨l, hl⟩ := Finset.card_eq_one.1 (CurveArcs.card_occupied y)
  rw [hl, Finset.mem_singleton] at hi hj
  rw [hi, hj]

variable {A : Type} {eL : A → L.Generator}

/-- **Classes into a shielded pair** that avoid the basepoint and have a disc of a path of the
data vanish at the neck marks. -/
theorem IsShielded.multiplicity_neckMarks (hsh : IsShielded L eL)
    (D : AnalyticData (gluedBased L H))
    {J : EndomorphismPath 𝓘(ℝ, Fin (gluedBased L H).d → ℂ)
      (SymmetricProductSpace (gluedBased L H).Surface (gluedBased L H).d)} (hJ : D.IsPath J)
    {z w : (gluedBased L H).Generator} {a : A} {y : H.Generator}
    (hw : IsGluedPair L H w (eL a) y)
    {φ : WhitneyClass (torus (range ∘ (gluedBased L H).lower))
      (torus (range ∘ (gluedBased L H).upper)) z.1 w.1}
    (hfree : IsWFree (range ∘ (gluedBased L H).lower) (range ∘ (gluedBased L H).upper)
      (gluedBased L H).w φ)
    (hne : (moduliSpace 𝓘(ℝ, Fin (gluedBased L H).d → ℂ) J
      (torus (range ∘ (gluedBased L H).lower)) (torus (range ∘ (gluedBased L H).upper))
      z.1 w.1 φ).Nonempty) :
    ∀ m ∈ neckMarks L H, IsClassMultiplicity (range ∘ (gluedBased L H).lower)
      (range ∘ (gluedBased L H).upper) m φ 0 := by
  obtain ⟨u, hu⟩ := hne
  obtain ⟨G, hG⟩ := exists_metric_forall_domain_nonneg_and_energy_le (gluedBased L H)
  obtain ⟨f, hf, hpos, -⟩ := (hG D J hJ z w φ).1 u hu
  have hbp : f (gluedBasepoint L H) = 0 :=
    (hf.isWFree_iff fun m => (gluedBased L H).w_notMem m).1 hfree (0 : Fin 1)
  obtain ⟨_, _, -, -, -, -, -, -, hneck⟩ := hsh.exists_pieces hf (fun p hp => hpos p hp) hbp hw
  intro m hm
  obtain ⟨θ, rfl, hoff⟩ := exists_of_mem_neckMarks L H hm
  have hoff' := offCurves_gluedBased L H ▸ hoff
  obtain ⟨θ₀, hθ₀, he⟩ := exists_neck_angle L H (1 / 4) θ
  rw [← he] at hoff hoff' ⊢
  obtain ⟨j, hj⟩ := exists_inSector (neckAngle_strictAnti L H (1 / 4))
    (Ioc_subset_Icc_self hθ₀) fun q hq => hoff (.inl (mem_iUnion.2
      ⟨.inr (W.reverse.matching q), (range_gluedArcCircle L H _).symm ▸
        (mem_gluedArc_iff L H _ _).2
          (.inr (.inr ⟨q, rfl, 1 / 4, ⟨by norm_num, by norm_num⟩, hq ▸ rfl⟩))⟩))
  exact (hf _ hoff' 0).2 (hneck _ ⟨by norm_num, by norm_num⟩ _ j hj).symm

variable [Fintype A] [DecidableEq A] {dA : Matrix A A (ZMod 2)}

/-- **Split counts.**  For a nice admissible left piece with shielded different chord-free
generators whose hat matrix is `dA`, and admissible glued diagram and capped pieces. -/
theorem hasSplitCounts_of_shielded (hL : IsNiceBordered L) (hLa : L.IsAdmissible)
    (hG : (gluedBased L H).IsAdmissible) (hC : ∀ i, (cappedBased L H i).IsAdmissible)
    (hsh : IsShielded L eL) (hinj : Function.Injective eL)
    (hdA : ∀ i : Fin 2, (∃ y : H.Generator, i ∈ H.occupied y) →
      ∀ (z z' : (leftBased L H i).Generator) (a a' : A),
        (∀ t, SymmetricProductSpace.mk t = z.1 → range t = left L H '' (eL a).1) →
        (∀ t, SymmetricProductSpace.mk t = z'.1 → range t = left L H '' (eL a').1) →
        hatMatrix (leftBased L H i)
            (complexStructurePath (SymmetricProductSpace (gluedBased L H).Surface L.genus)) z z' =
          dA a' a) :
    HasSplitCounts L H eL dA := by
  classical
  intro _ _ _ e he
  have : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
  refine ⟨∅, isClosed_empty, interior_empty, notMem_empty _, fun X _ _ =>
    ⟨∅, finite_empty, empty_disjoint _, empty_subset _, fun M D₁ _ _ hD₁ => ?_⟩⟩
  obtain ⟨N, hN, hNreg⟩ := exists_nhds_forall_isRegularDisc_left_pair L H
  refine ⟨N, hN, fun J₁ hJN hJ₁ => ?_⟩
  by_cases hdata : ∃ A₀ : AnalyticData (gluedBased L H), A₀.marked = M
  swap
  · exact ⟨univ, isOpen_univ, subset_univ _,
      fun U P D _ _ _ hD => absurd ⟨D, hD⟩ hdata⟩
  obtain ⟨A₀, hA₀⟩ := hdata
  obtain ⟨V, hV, hMV, hVg, hpair⟩ := exists_switch_forall_pair hL hLa hC A₀ hA₀ hJ₁
  refine ⟨V, hV, hMV, fun U P D hU _ hUV hD hP hS => ?_⟩
  have hgU : ∀ i, ∀ g : (leftBased L H i).Generator, g.1 ∉ closure U := fun i g h =>
    hVg i g (closure_mono hUV h)
  -- regularity at the split path for the classes that vanish at the neck
  obtain ⟨k, w, -, hw⟩ :=
    ((finite_range fun q : Fin 3 => neckAt L H (1 / 4)
      ((neckAngle L H q.castSucc (1 / 4) + neckAngle L H q.succ (1 / 4)) / 2)).insert
        (gluedBasepoint L H)).fin_param
  replace hw : range w = neckMarks L H := hw
  have hwoff : ∀ m, w m ∈ offCurves (range ∘ (gluedBased L H).lower)
      (range ∘ (gluedBased L H).upper) := fun m =>
    (isSplitPiece_cappedBased L H 0).neck_subset (hw ▸ mem_range_self m)
  have hstab := eventually_forall_finite_and_ncard_eq (D := gluedBased L H) D (p := 4)
    (by norm_num) (by norm_num) hG hP (w := w) hwoff
    (range_subset_iff.2 fun _ => hw.symm ▸ mem_insert _ _)
    fun x z φ μ hμ1 hfree hμ u hu hne => ?_
  swap
  · have h0 : ∀ m ∈ neckMarks L H, IsClassMultiplicity (range ∘ (gluedBased L H).lower)
        (range ∘ (gluedBased L H).upper) m φ 0 := fun m hm => by
      obtain ⟨j, rfl⟩ := hw.symm ▸ hm
      exact (hfree j 0).2 rfl
    obtain ⟨i, a, b, hx, -, -⟩ := exists_eq_appendTuple L H x
    rcases hpair U P D hUV hP hS i x z a b φ μ hx h0 hμ hμ1 u hu with
      ⟨a', v, ψ, hz, hv, hvf, hvμ, hvp, huv⟩ | ⟨b', v, ψ, hz, hv, hvf, hvμ, hvp, huv⟩
    · obtain ⟨eC, -⟩ := exists_cappedGenerator_equiv L H i
      refine hNreg J₁ hJN D₁ hJ₁ U P D hP hS i x z a a' b v ?_ hvp hx hz u huv
      exact isFreeRegular_leftBased L H i hL ⟨_, (eC b).2⟩ a a' ψ μ hμ1 hvf hvμ v hv
        (hne.imp fun q => Exists.imp fun q' hq he => hq ((huv q).trans
          ((congrArg (fun t => Stab.appendTuple (t, b.1)) he).trans (huv q').symm)))
    · exact isRegularDisc_right_pair hJ₁ hP hS (hgU i a) ((hJ₁.2 i).2 b b' ψ μ hμ1 hvf hvμ v hv
        (hne.imp fun q => Exists.imp fun q' hq he => hq ((huv q).trans
          ((congrArg (fun t => Stab.appendTuple (a.1, t)) he).trans (huv q').symm)))) hvp hx hz huv
  obtain ⟨O, hO, hPO, hOs⟩ := mem_nhdsWithin.1 hstab
  refine ⟨O, hO, hPO, fun J hJO hJ _ => ?_⟩
  have hcount := hOs ⟨hJO, hJ⟩
  -- the classes into the pairs count at `J` as at the split path
  have hsame : ∀ z q, hatMatrix (gluedBased L H) J z (e q) =
      hatMatrix (gluedBased L H) P z (e q) := fun z q => by
    rw [Finger.hatMatrix_apply J, Finger.hatMatrix_apply P]
    unfold diskCount
    refine finsum_congr fun φ => ?_
    split_ifs with hφ
    · have hfree : IsWFree (range ∘ (gluedBased L H).lower) (range ∘ (gluedBased L H).upper)
          (gluedBased L H).w φ := hφ.2.2
      by_cases hw0 : IsWFree (range ∘ (gluedBased L H).lower) (range ∘ (gluedBased L H).upper) w φ
      · exact congrArg (fun n : ℕ => (n : ZMod 2)) (hcount z (e q) φ hw0 hφ.1).2
      · have hno : ∀ K : EndomorphismPath 𝓘(ℝ, Fin (gluedBased L H).d → ℂ)
            (SymmetricProductSpace (gluedBased L H).Surface (gluedBased L H).d), D.IsPath K →
            unparametrizedModuli 𝓘(ℝ, Fin (gluedBased L H).d → ℂ) K
              (torus (range ∘ (gluedBased L H).lower)) (torus (range ∘ (gluedBased L H).upper))
              z.1 (e q).1 φ = ∅ := fun K hK => by
          refine eq_empty_iff_forall_notMem.2 fun _ ⟨u, hu, _⟩ => hw0 fun j n => ?_
          have h0 := hsh.multiplicity_neckMarks D hK (he q) hfree ⟨u, hu⟩ (w j)
            (hw ▸ mem_range_self j)
          exact ⟨fun hn => DiagramClasses.hasClassMultiplicity_unique
            (fun c hc => hwoff j (.inl (mem_iUnion.2 ⟨c, hc⟩)))
            (fun c hc => hwoff j (.inr (mem_iUnion.2 ⟨c, hc⟩))) hn h0, fun hn => hn ▸ h0⟩
        exact (congrArg (fun s => ((ncard s : ℕ) : ZMod 2)) (hno J hJ)).trans
          (congrArg (fun s => ((ncard s : ℕ) : ZMod 2)) (hno P hP)).symm
    · rfl
  -- the pairs as generators of the capped pieces
  choose ι gA gC hι hz hgA hgC using fun p => (he p).exists_appendTuple
  have hneck : ∀ p q φ, IsWFree (range ∘ (gluedBased L H).lower)
      (range ∘ (gluedBased L H).upper) (gluedBased L H).w φ →
      (moduliSpace 𝓘(ℝ, Fin (gluedBased L H).d → ℂ) P (torus (range ∘ (gluedBased L H).lower))
        (torus (range ∘ (gluedBased L H).upper)) (e p).1 (e q).1 φ).Nonempty →
      ∀ m ∈ neckMarks L H, IsClassMultiplicity (range ∘ (gluedBased L H).lower)
        (range ∘ (gluedBased L H).upper) m φ 0 := fun p q φ hf hne =>
    hsh.multiplicity_neckMarks D hP (he q) hf hne
  -- no arrows between pairs of different arcs
  have harc : ∀ p q, hatMatrix (gluedBased L H) P (e p) (e q) ≠ 0 →
      ι p ∈ H.occupied q.1.2.1 := fun p q hne => by
    obtain ⟨φ, hμ, hφ, O', hO'⟩ := HatDifferential.exists_class_of_diskCount_ne_zero
      ((Finger.hatMatrix_apply P).symm.trans_ne hne)
    obtain ⟨u, hu, -⟩ := id hO'
    obtain ⟨eA, heA⟩ := exists_leftGenerator_equiv L H (ι p)
    obtain ⟨eC, heC⟩ := exists_cappedGenerator_equiv L H (ι p)
    rcases hpair U P D hUV hP hS (ι p) (e p) (e q) (gA p) (gC p) φ 1 (hz p)
        (hneck p q φ hφ.2 ⟨u, hu⟩) hμ le_rfl u hu with
      ⟨a', _, _, hy, -⟩ | ⟨b', _, _, hy, -⟩
    · exact ((he q).parts_eq (isGluedPair_of_eq_appendTuple hy (heA a') (heC (gC p)))).2 ▸
        (eC (gC p)).2
    · exact ((he q).parts_eq (isGluedPair_of_eq_appendTuple hy (heA (gA p)) (heC b'))).2 ▸
        (eC b').2
  -- the matrix of the capped pieces
  have heq : ∀ i : Fin 2, ∀ y : H.Generator, i ∈ H.occupied y →
      ∃ z : (cappedBased L H i).Generator,
        ∀ t, SymmetricProductSpace.mk t = z.1 → range t = right L H '' y.1 := fun i y hy => by
    obtain ⟨eC, heC⟩ := exists_cappedGenerator_equiv L H i
    exact ⟨eC.symm ⟨y, hy⟩, by simpa using heC (eC.symm ⟨y, hy⟩)⟩
  choose rz hrz using heq
  set κ : MatchedGenerator L H eL → Fin 2 := fun y =>
    (Finset.card_eq_one.1 (CurveArcs.card_occupied y.1)).choose
  have hκ : ∀ y : MatchedGenerator L H eL, κ y ∈ H.occupied y.1 := fun y => by
    rw [(Finset.card_eq_one.1 (CurveArcs.card_occupied y.1)).choose_spec]
    exact Finset.mem_singleton_self _
  set dR : Matrix (MatchedGenerator L H eL) (MatchedGenerator L H eL) (ZMod 2) := fun y y' =>
    if h : κ y ∈ H.occupied y'.1 then
      hatMatrix (cappedBased L H (κ y)) J₁ (rz _ _ (hκ y)) (rz _ _ h) else 0 with hdR
  have hread : ∀ (i : Fin 2) y y' (z z' : (cappedBased L H i).Generator),
      i ∈ H.occupied y.1 → i ∈ H.occupied y'.1 →
      (∀ t, SymmetricProductSpace.mk t = z.1 → range t = right L H '' y.1.1) →
      (∀ t, SymmetricProductSpace.mk t = z'.1 → range t = right L H '' y'.1.1) →
      dR y y' = hatMatrix (cappedBased L H i) J₁ z z' := by
    intro i y y' z z' hi hi' hzy hzy'
    obtain rfl := eq_of_mem_occupied hi (hκ y)
    rw [hdR, show z = rz _ _ (hκ y) from generator_eq_of_range_eq hzy (hrz _ _ _),
      show z' = rz _ _ hi' from generator_eq_of_range_eq hzy' (hrz _ _ _)]
    exact dif_pos hi'
  refine ⟨dR, fun y y' hne => dif_neg fun h => hne ?_, ⟨fun p q hpq => ?_, fun z hzr q => ?_,
    fun p q => ?_⟩, hread⟩
  · exact ((Cap.rightIdem_eq_iff y.1 (κ y)).2 (hκ y)).trans
      ((Cap.rightIdem_eq_iff y'.1 (κ y)).2 h).symm
  · obtain ⟨hx, hy⟩ := (he p).parts_eq (hpq ▸ he q)
    exact Subtype.ext (Prod.ext (hinj hx) (Subtype.ext hy))
  · exact hsh.hatMatrix_eq_zero he D hJ hzr q
  rw [hsame]
  by_cases hsame' : ι p ∈ H.occupied q.1.2.1
  swap
  · have hne : ¬ p.1.2 = q.1.2 := fun h => hsame' (h ▸ hι p)
    rw [show hatMatrix (gluedBased L H) P (e p) (e q) = 0 from
      by_contra fun h => hsame' (harc p q h), if_neg hne]
    split_ifs
    · rw [hdR, add_comm, add_zero]
      beta_reduce
      rw [dif_neg fun h => hsame' (eq_of_mem_occupied (hκ p.1.2) (hι p) ▸ h)]
    · simp
  obtain ⟨a', b', hy, ha', hb'⟩ :
      ∃ (a' : (leftBased L H (ι p)).Generator) (b' : (cappedBased L H (ι p)).Generator),
        (e q).1 = Stab.appendTuple (a'.1, b'.1) ∧
        (∀ t, SymmetricProductSpace.mk t = a'.1 → range t = left L H '' (eL q.1.1).1) ∧
        ∀ t, SymmetricProductSpace.mk t = b'.1 → range t = right L H '' q.1.2.1.1 := by
    have key : ∀ i, i = ι p → i ∈ H.occupied q.1.2.1 → ι q = i := fun i _ hi =>
      eq_of_mem_occupied (hι q) hi
    obtain h := key _ rfl hsame'
    exact h ▸ ⟨gA q, gC q, hz q, hgA q, hgC q⟩
  rw [hatMatrix_appendTuple_eq hL hLa hC hJ₁ hP hS (fun h => hgU (ι p) (gA p) (subset_closure h))
    (hz p) hy (hneck p q) fun φ μ h0 hμ hμ1 u hu =>
      hpair U P D hUV hP hS (ι p) (e p) (e q) (gA p) (gC p) φ μ (hz p) h0 hμ hμ1 u hu]
  congr 1
  · have hiff : gC p = b' ↔ p.1.2 = q.1.2 := by
      refine ⟨fun h => Subtype.ext (Subtype.ext ?_), fun h =>
        generator_eq_of_range_eq (hgC p) (h ▸ hb')⟩
      obtain ⟨eC, heC⟩ := exists_cappedGenerator_equiv L H (ι p)
      exact ((right L H).injOn.image_eq_image_iff (fun r hr => mem_piece' L H (notMem_disc H
          (crossings_notMem H (generator_subset H _ hr)) (ball_subset_ball (by norm_num))))
        (fun r hr => mem_piece' L H (notMem_disc H
          (crossings_notMem H (generator_subset H _ hr)) (ball_subset_ball (by norm_num))))).1
        (by
          obtain ⟨t, ht⟩ := SymmetricProductSpace.mk_surjective b'.1
          exact (hgC p t (ht.trans (congrArg Subtype.val h).symm)).symm.trans (hb' t ht))
    rw [hdA (ι p) ⟨_, hι p⟩ (gA p) a' p.1.1 q.1.1 (hgA p) ha']
    exact if_congr hiff rfl rfl
  · have hiff : gA p = a' ↔ p.1.1 = q.1.1 := by
      refine ⟨fun h => hinj (Subtype.ext ?_), fun h =>
        generator_eq_of_range_eq (hgA p) (h ▸ ha')⟩
      exact ((left L H).injOn.image_eq_image_iff (fun r hr => mem_piece L H (notMem_disc L
          (crossings_notMem L (generator_subset L _ hr)) (ball_subset_ball (by norm_num))))
        (fun r hr => mem_piece L H (notMem_disc L
          (crossings_notMem L (generator_subset L _ hr)) (ball_subset_ball (by norm_num))))).1
        (by
          obtain ⟨t, ht⟩ := SymmetricProductSpace.mk_surjective a'.1
          exact (hgA p t (ht.trans (congrArg Subtype.val h).symm)).symm.trans (ha' t ht))
    rw [← hread (ι p) p.1.2 q.1.2 (gC p) b' (hι p) hsame' (hgC p) hb']
    exact if_congr hiff rfl rfl

end Pairs

open BorderedFloer.CodeGluing BorderedFloer.LoopExchange FloerTheory.DiagonalPiece
open BorderedFloer.AnalyticDiagramTest (torusCircle)

/-- **The split counts of a left piece.** -/
theorem IsLeftPiece.hasSplitCounts {m g : ℕ} {p₀ : Fin m}
    {edge : Fin m × ZMod 4 → Fin m × ZMod 4} {low : Fin m → Fin g ⊕ Fin 2}
    {up : Fin m → Fin (g + 1)} {P : Finset (Fin m × ZMod 4)}
    {N : TypeD (BorderedGenerators p₀ low up)} {hi : ∀ x, N.idem x = generatorIdem low x.1}
    {L : AnalyticBorderedDiagram torusCircle.reverse}
    {eL : BorderedGenerators p₀ low up → L.Generator} (h₀ : IsLoopCode p₀ edge low P)
    (hup : ∀ d, ¬IsAlphaEnd p₀ d → up (edge d).1 = up d.1)
    (hδ : N.δ = typeDMatrix p₀ edge low up P) (hL : IsLeftPiece L N hi edge P eL)
    {H : AnalyticBorderedDiagram torusCircle} (hG : (gluedBased L H).IsAdmissible)
    (hC : ∀ i, (cappedBased L H i).IsAdmissible) :
    HasSplitCounts L H eL (unitMatrix N.idem N.δ) :=
  hasSplitCounts_of_shielded hL.nice hL.admissible hG hC hL.isShielded hL.injective
    fun i hcap z z' a a' => hatMatrix_leftBased_eq_unitMatrix h₀ hup hδ hL H i hcap z z' a a'

end FloerTheory.BorderedUniqueness

end
