/-
The hat matrix of a glued diagram at the pairs of a split path.
-/
import Canon.Lemmas.FloerApplications.Based.CONT.Proofs.HatRegular
import Canon.Lemmas.FloerApplications.Based.CPT.FiniteModuli
import Canon.Lemmas.FloerAnalysis.GLUB.ModuliQuotient
import Canon.Lemmas.FloerAnalysis.HAT.Differential
import Canon.Lemmas.FloerAnalysis.HS.NiceCounts
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Cap.Generators
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Cap.LeftGenerators
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Ends.Proofs.LeftRegular
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.PairTori
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.Proofs.PairClasses
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.Proofs.PairRegular
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.Proofs.Stability
import Canon.Lemmas.FloerTheory.BorderedUniqueness.UnitCycle

/-!
# The counts of pairs at a split path

At a split path let the free discs of index one between two pairs of generators that vanish at
the neck be a disc of one piece with a constant generator of the other.  Then an orbit of the glued
diagram is the orbit of one of the capped left piece with a constant right generator or of one of
the capped piece with a constant left generator, and not both, so the coefficient of the hat
differential is the sum of the two coefficients of the pieces.

## Main results

* `FloerTheory.BorderedUniqueness.hatMatrix_appendTuple_eq`: the coefficient.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric Filter HeegaardFloer FloerAnalysis BorderedFloer BorderedFloer.Gluing
open FarFloer.Based FloerTheory.BorderedUniqueness.Cap
open SymmetricProductSpace (points)

noncomputable section

namespace FloerTheory.BorderedUniqueness

section Orbits

variable (D : BasedDiagram)

/-- The orbits of discs that the hat differential counts from `x` to `y`. -/
def countedOrbits (J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))
    (x y : D.Generator) :
    Set (Set C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)) :=
  ⋃ φ ∈ {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 |
      IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w φ ∧
        IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1},
    unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
      x.1 y.1 φ

variable {D} {J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {x y : D.Generator}

/-- The hat matrix counts these orbits. -/
theorem hatMatrix_eq_ncard (hfin : (countedOrbits D J x y).Finite) :
    hatMatrix D J x y = ((countedOrbits D J x y).ncard : ZMod 2) := by
  have := D.finite_generator
  have : Finite ↥(torus.model SymmetricProductSpace.mk (range ∘ D.lower) ∩
      torus.model SymmetricProductSpace.mk (range ∘ D.upper)) := D.finite_generator
  let G := Σ φ : {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 //
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1 ∧
        ((∀ μ, IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ → μ = 1) ∧
          IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w φ)},
    ↥(unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) x.1 y.1 φ.1)
  let e : G → countedOrbits D J x y := fun t =>
    ⟨t.2.1, mem_iUnion₂.2 ⟨t.1.1, ⟨t.1.2.2.2, t.1.2.1⟩, t.2.2⟩⟩
  have he : Function.Bijective e := by
    refine ⟨?_, fun O => ?_⟩
    · rintro ⟨⟨φ, hφ⟩, O, hO⟩ ⟨⟨φ', hφ'⟩, O', hO'⟩ h
      obtain rfl : O = O' := congrArg Subtype.val h
      obtain rfl := eq_of_mem_unparametrizedModuli hO hO'
      rfl
    · obtain ⟨φ, ⟨hf, hμ⟩, hO⟩ := mem_iUnion₂.1 O.2
      exact ⟨⟨⟨φ, hμ, fun _ h => (DiagramClasses.existsUnique_hasClassMaslovIndex
        D.isCurveFamily_lower D.isCurveFamily_upper D.crosses φ).unique h hμ, hf⟩, O.1, hO⟩, rfl⟩
  have := hfin.to_subtype
  have hG : Finite G := Finite.of_injective e he.1
  show hatFloerDifferential SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper)
    D.w D.w J (Finsupp.single x 1) y = _
  refine (HatDifferential.single_apply x y).trans
    ((HatDifferential.diskCount_eq_natCard hG).trans ?_)
  rw [← Nat.card_coe_set_eq]
  exact congrArg Nat.cast (Nat.card_eq_of_bijective e he)

/-- At a free regular path of an admissible diagram they are finitely many. -/
theorem finite_countedOrbits (A : AnalyticData D) (hD : D.IsAdmissible) (hJ : A.IsPath J)
    (hr : IsFreeRegular D J) : (countedOrbits D J x y).Finite := by
  have : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
  have hev := eventually_forall_finite_and_ncard_eq (p := 4) A (by norm_num) (by norm_num) hD hJ
    (fun m => D.w_notMem m) subset_rfl hr
  have h1 := hev.self_of_nhdsWithin hJ
  refine ((A.finite_classes_of_isPath hJ hD x y 1).biUnion fun φ hφ =>
    (h1 x y φ hφ.1 hφ.2.1).1).subset fun O hO => ?_
  obtain ⟨φ, hφ, hOφ⟩ := mem_iUnion₂.1 hO
  exact mem_iUnion₂.2 ⟨φ, ⟨hφ.1, hφ.2, O, hOφ⟩, hOφ⟩

/-- A disc of index one takes two values. -/
theorem exists_ne_of_isMaslovIndex_one {u : C(closedBall (0 : ℂ) 1,
      SymmetricProductSpace D.Surface D.d)}
    {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1}
    (hu : u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) x.1 y.1 φ)
    (hμ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1) : ∃ z z', u z ≠ u z' := by
  obtain ⟨-, hW, hφ, -⟩ := hu
  exact FarFloer.Based.CPT.not_forall_eq_of_isMaslovIndex_one (fun _ h =>
    (DiagramClasses.existsUnique_hasClassMaslovIndex D.isCurveFamily_lower D.isCurveFamily_upper
      D.crosses φ).unique h hμ) hW hφ

end Orbits

/-- The orbit of a composite is the image of the orbit. -/
theorem setOf_isTranslate_comp_eq {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (g : C(X, Y)) (v : C(closedBall (0 : ℂ) 1, X)) :
    {u | IsTranslate (g.comp v) u} = g.comp '' {v' | IsTranslate v v'} := by
  ext u
  constructor
  · intro h
    obtain ⟨τ, rfl⟩ := GLUB.exists_translate_eq h
    exact ⟨translate τ v, GLUB.isTranslate_translate τ v, rfl⟩
  · rintro ⟨v', hv', rfl⟩
    obtain ⟨τ, rfl⟩ := GLUB.exists_translate_eq hv'
    exact GLUB.isTranslate_translate τ (g.comp v)

section Tuples

variable {S : Type*} [TopologicalSpace S] {m n : ℕ}

/-- The union with a fixed tuple on the right. -/
def appendRight (q : SymmetricProductSpace S n) :
    C(SymmetricProductSpace S m, SymmetricProductSpace S (m + n)) :=
  ⟨fun p => Stab.appendTuple (p, q),
    Stab.continuous_appendTuple.comp (continuous_id.prodMk continuous_const)⟩

/-- The union with a fixed tuple on the left. -/
def appendLeft (p : SymmetricProductSpace S m) :
    C(SymmetricProductSpace S n, SymmetricProductSpace S (m + n)) :=
  ⟨fun q => Stab.appendTuple (p, q),
    Stab.continuous_appendTuple.comp (continuous_const.prodMk continuous_id)⟩

/-- The union with a fixed tuple on the right is injective. -/
theorem appendRight_injective (q : SymmetricProductSpace S n) :
    Function.Injective (appendRight (m := m) q) := fun p p' h => by
  have h' := congrArg points h
  simp only [appendRight, ContinuousMap.coe_mk, Stab.points_appendTuple] at h'
  exact Sym.coe_injective (add_right_cancel h')

/-- The union with a fixed tuple on the left is injective. -/
theorem appendLeft_injective (p : SymmetricProductSpace S m) :
    Function.Injective (appendLeft (n := n) p) := fun q q' h => by
  have h' := congrArg points h
  simp only [appendLeft, ContinuousMap.coe_mk, Stab.points_appendTuple] at h'
  exact Sym.coe_injective (add_left_cancel h')

/-- Two unions with fixed tuples in disjoint sets agree only at the fixed tuples. -/
theorem eq_of_appendTuple_eq {O₁ O₂ : Set S} (hd : Disjoint O₁ O₂)
    {p p' : SymmetricProductSpace S m} {q q' : SymmetricProductSpace S n}
    (hp' : ∀ r ∈ points p', r ∈ O₁) (hq : ∀ r ∈ points q, r ∈ O₂)
    (h : Stab.appendTuple (p, q) = Stab.appendTuple (p', q')) : p = p' ∧ q = q' := by
  classical
  have h' : points p + points q = points p' + points q' := by
    simpa [Stab.points_appendTuple] using congrArg points h
  have hf := congrArg (Multiset.filter (· ∈ O₂)) h'
  rw [Multiset.filter_add, Multiset.filter_add, Multiset.filter_eq_self.2 hq,
    Multiset.filter_eq_nil.2 fun r hr hr' => disjoint_left.1 hd (hp' r hr) hr', zero_add] at hf
  have hq' : points q' = Multiset.filter (· ∈ O₂) (points q') := by
    refine (Multiset.eq_of_le_of_card_le (Multiset.filter_le _ _) ?_).symm
    rw [SymmetricProductSpace.card_points, ← hf, Multiset.card_add,
      SymmetricProductSpace.card_points]
    exact Nat.le_add_left _ _
  have hz : Multiset.filter (· ∈ O₂) (points p) = 0 := by
    refine Multiset.card_eq_zero.1 ?_
    have := congrArg Multiset.card hf
    rw [← hq', Multiset.card_add, SymmetricProductSpace.card_points,
      SymmetricProductSpace.card_points] at this
    omega
  rw [hz, zero_add, ← hq'] at hf
  rw [hf] at h'
  exact ⟨Sym.coe_injective (add_right_cancel h'), Sym.coe_injective hf⟩

end Tuples

variable {W : PointedMatchedCircle 1} {L : AnalyticBorderedDiagram W.reverse}
  {H : AnalyticBorderedDiagram W}

local instance : Nonempty (GluedSurface L H) := ⟨gluedBasepoint L H⟩

open Classical in
/-- **The counts at a split path.**  Between two pairs of generators the hat matrix of the glued
diagram is the sum of the one of the capped left piece and the one of the capped piece, each
where the other generator does not move. -/
theorem hatMatrix_appendTuple_eq (hL : IsNiceBordered L) (hLa : L.IsAdmissible)
    (hC : ∀ i, (cappedBased L H i).IsAdmissible)
    {D₁ : (i : Fin 2) → AnalyticData (cappedBased L H i)}
    {J₁ : EndomorphismPath 𝓘(ℝ, Fin H.genus → ℂ)
      (SymmetricProductSpace (gluedBased L H).Surface H.genus)}
    (hJ₁ : IsGoodRight L H D₁ J₁)
    {U : Set (SymmetricProductSpace (gluedBased L H).Surface L.genus)}
    {P : EndomorphismPath 𝓘(ℝ, Fin (gluedBased L H).d → ℂ)
      (SymmetricProductSpace (gluedBased L H).Surface (gluedBased L H).d)}
    {D : AnalyticData (gluedBased L H)} (hP : D.IsPath P)
    (hS : IsScaledSplit (S := (gluedBased L H).Surface) (leftCore L H) (rightCore L H) J₁ U P)
    {i : Fin 2} {x y : (gluedBased L H).Generator} {a a' : (leftBased L H i).Generator}
    {b b' : (cappedBased L H i).Generator} (ha : a.1 ∉ U)
    (hx : x.1 = Stab.appendTuple (a.1, b.1)) (hy : y.1 = Stab.appendTuple (a'.1, b'.1))
    (hneck : ∀ φ : WhitneyClass (torus (range ∘ (gluedBased L H).lower))
        (torus (range ∘ (gluedBased L H).upper)) x.1 y.1,
      IsWFree (range ∘ (gluedBased L H).lower) (range ∘ (gluedBased L H).upper)
        (gluedBased L H).w φ →
      (moduliSpace 𝓘(ℝ, Fin (gluedBased L H).d → ℂ) P
        (torus (range ∘ (gluedBased L H).lower)) (torus (range ∘ (gluedBased L H).upper))
        x.1 y.1 φ).Nonempty →
      ∀ m ∈ neckMarks L H, IsClassMultiplicity (range ∘ (gluedBased L H).lower)
        (range ∘ (gluedBased L H).upper) m φ 0)
    (hpair : ∀ (φ : WhitneyClass (torus (range ∘ (gluedBased L H).lower))
          (torus (range ∘ (gluedBased L H).upper)) x.1 y.1) (μ : ℤ),
        (∀ m ∈ neckMarks L H, IsClassMultiplicity (range ∘ (gluedBased L H).lower)
          (range ∘ (gluedBased L H).upper) m φ 0) →
        IsMaslovIndex (range ∘ (gluedBased L H).lower) (range ∘ (gluedBased L H).upper) φ μ →
        μ ≤ 1 →
        ∀ u ∈ moduliSpace 𝓘(ℝ, Fin (gluedBased L H).d → ℂ) P
          (torus (range ∘ (gluedBased L H).lower)) (torus (range ∘ (gluedBased L H).upper))
          x.1 y.1 φ,
        (∃ (a' : (leftBased L H i).Generator)
            (v : C(closedBall (0 : ℂ) 1, SymmetricProductSpace (gluedBased L H).Surface L.genus))
            (ψ : WhitneyClass (torus (range ∘ (leftBased L H i).lower))
              (torus (range ∘ (leftBased L H i).upper)) a.1 a'.1),
            y.1 = Stab.appendTuple (a'.1, b.1) ∧
            v ∈ moduliSpace 𝓘(ℝ, Fin L.genus → ℂ)
              (complexStructurePath (SymmetricProductSpace (gluedBased L H).Surface L.genus))
              (torus (range ∘ (leftBased L H i).lower)) (torus (range ∘ (leftBased L H i).upper))
              a.1 a'.1 ψ ∧
            IsWFree (range ∘ (leftBased L H i).lower) (range ∘ (leftBased L H i).upper)
              (leftBased L H i).w ψ ∧
            IsMaslovIndex (range ∘ (leftBased L H i).lower) (range ∘ (leftBased L H i).upper)
              ψ μ ∧
            (∀ z, ∀ r ∈ points (v z), r ∈ leftPart L H) ∧
            ∀ z, u z = Stab.appendTuple (v z, b.1)) ∨
          ∃ (b' : (cappedBased L H i).Generator)
            (w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace (gluedBased L H).Surface H.genus))
            (ψ : WhitneyClass (torus (range ∘ (cappedBased L H i).lower))
              (torus (range ∘ (cappedBased L H i).upper)) b.1 b'.1),
            y.1 = Stab.appendTuple (a.1, b'.1) ∧
            w ∈ moduliSpace 𝓘(ℝ, Fin H.genus → ℂ) J₁
              (torus (range ∘ (cappedBased L H i).lower))
              (torus (range ∘ (cappedBased L H i).upper)) b.1 b'.1 ψ ∧
            IsWFree (range ∘ (cappedBased L H i).lower) (range ∘ (cappedBased L H i).upper)
              (cappedBased L H i).w ψ ∧
            IsMaslovIndex (range ∘ (cappedBased L H i).lower) (range ∘ (cappedBased L H i).upper)
              ψ μ ∧
            (∀ z, ∀ r ∈ points (w z), r ∈ rightPart L H) ∧
            ∀ z, u z = Stab.appendTuple (a.1, w z)) :
    hatMatrix (gluedBased L H) P x y =
      (if b = b' then hatMatrix (leftBased L H i)
        (complexStructurePath (SymmetricProductSpace (gluedBased L H).Surface L.genus)) a a'
        else 0) +
      (if a = a' then hatMatrix (cappedBased L H i) J₁ b b' else 0) := by
  obtain ⟨eC, -⟩ := exists_cappedGenerator_equiv L H i
  obtain ⟨A⟩ := nonempty_analyticData (leftBased L H i)
  have hfinL : ∀ a₁ a₂, (countedOrbits (leftBased L H i)
      (complexStructurePath (SymmetricProductSpace (gluedBased L H).Surface L.genus))
      a₁ a₂).Finite :=
    fun _ _ => finite_countedOrbits A (isAdmissible_leftBased L H i hLa)
      A.isPath_complexStructurePath (isFreeRegular_leftBased L H i hL ⟨_, (eC b).2⟩)
  have hfinR : ∀ b₁ b₂, (countedOrbits (cappedBased L H i) J₁ b₁ b₂).Finite := fun _ _ =>
    finite_countedOrbits (D₁ i) (hC i) (hJ₁.2 i).1 (hJ₁.2 i).2
  have hdis := disjoint_leftPart_rightPart L H
  have hleft := fun (c : (leftBased L H i).Generator) r hr => (points_leftGenerator i c r hr).1
  have hright := fun (c : (cappedBased L H i).Generator) r hr => (points_rightGenerator i c r hr).1
  have hfree : ∀ {φ : WhitneyClass (torus (range ∘ (gluedBased L H).lower))
      (torus (range ∘ (gluedBased L H).upper)) x.1 y.1},
      (∀ m ∈ neckMarks L H, IsClassMultiplicity (range ∘ (gluedBased L H).lower)
        (range ∘ (gluedBased L H).upper) m φ 0) →
      IsWFree (range ∘ (gluedBased L H).lower) (range ∘ (gluedBased L H).upper)
        (gluedBased L H).w φ := by
    intro φ h0 k n
    refine ⟨fun hn => DiagramClasses.hasClassMultiplicity_unique
      (fun j hj => (gluedBased L H).w_notMem k (.inl (mem_iUnion.2 ⟨j, hj⟩)))
      (fun j hj => (gluedBased L H).w_notMem k (.inr (mem_iUnion.2 ⟨j, hj⟩)))
      hn (h0 _ (mem_insert _ _)), fun hn => hn ▸ h0 _ (mem_insert _ _)⟩
  set SL : Set (Set C(closedBall (0 : ℂ) 1,
      SymmetricProductSpace (gluedBased L H).Surface (gluedBased L H).d)) :=
    if b = b' then image (image (appendRight b.1).comp) (countedOrbits (leftBased L H i)
      (complexStructurePath (SymmetricProductSpace (gluedBased L H).Surface L.genus)) a a')
    else ∅ with hSL
  set SR : Set (Set C(closedBall (0 : ℂ) 1,
      SymmetricProductSpace (gluedBased L H).Surface (gluedBased L H).d)) :=
    if a = a' then image (image (appendLeft a.1).comp) (countedOrbits (cappedBased L H i) J₁ b b')
    else ∅ with hSR
  have hsplit : countedOrbits (gluedBased L H) P x y = SL ∪ SR := by
    apply subset_antisymm
    · intro O hO
      obtain ⟨φ, ⟨hf, hμ⟩, u, hu, rfl⟩ := mem_iUnion₂.1 hO
      rcases hpair φ 1 (hneck φ hf ⟨u, hu⟩) hμ le_rfl u hu with
        ⟨a₁, v, ψ, hy₁, hv, hψf, hψμ, -, huv⟩ | ⟨b₁, w, ψ, hy₁, hv, hψf, hψμ, -, huv⟩
      · obtain ⟨rfl, rfl⟩ : a₁ = a' ∧ b = b' := by
          obtain ⟨h1, h2⟩ := eq_of_appendTuple_eq hdis (hleft a') (hright b)
            (hy₁.symm.trans hy)
          exact ⟨Subtype.ext h1, Subtype.ext h2⟩
        refine .inl ?_
        rw [hSL, if_pos rfl]
        refine ⟨_, mem_iUnion₂.2 ⟨ψ, ⟨hψf, hψμ⟩, v, hv, rfl⟩,
          (setOf_isTranslate_comp_eq _ _).symm.trans ?_⟩
        rw [show (appendRight b.1).comp v = u from
          ContinuousMap.ext fun z => (huv z).symm]
        rfl
      · obtain ⟨rfl, rfl⟩ : b₁ = b' ∧ a = a' := by
          obtain ⟨h1, h2⟩ := eq_of_appendTuple_eq hdis (hleft a') (hright b₁)
            (hy₁.symm.trans hy)
          exact ⟨Subtype.ext h2, Subtype.ext h1⟩
        refine .inr ?_
        rw [hSR, if_pos rfl]
        refine ⟨_, mem_iUnion₂.2 ⟨ψ, ⟨hψf, hψμ⟩, w, hv, rfl⟩,
          (setOf_isTranslate_comp_eq _ _).symm.trans ?_⟩
        rw [show (appendLeft a.1).comp w = u from
          ContinuousMap.ext fun z => (huv z).symm]
        rfl
    · rintro O (hO | hO)
      · by_cases hb : b = b'
        swap
        · rw [hSL, if_neg hb] at hO
          exact hO.elim
        subst hb
        rw [hSL, if_pos rfl] at hO
        obtain ⟨O', hO', rfl⟩ := hO
        obtain ⟨ψ, ⟨hψf, hψμ⟩, v, hv, rfl⟩ := mem_iUnion₂.1 hO'
        obtain ⟨φ, hu, hμ, h0⟩ := exists_class_left_pair hJ₁ hP hS hv hψf hψμ hx hy
          (u := (appendRight b.1).comp v) fun _ => rfl
        exact mem_iUnion₂.2 ⟨φ, ⟨hfree h0, hμ⟩, _, hu, (setOf_isTranslate_comp_eq _ _).symm⟩
      · by_cases hab : a = a'
        swap
        · rw [hSR, if_neg hab] at hO
          exact hO.elim
        subst hab
        rw [hSR, if_pos rfl] at hO
        obtain ⟨O', hO', rfl⟩ := hO
        obtain ⟨ψ, ⟨hψf, hψμ⟩, w, hv, rfl⟩ := mem_iUnion₂.1 hO'
        obtain ⟨φ, hu, hμ, h0⟩ := exists_class_right_pair hJ₁ hP hS ha hv hψf hψμ hx hy
          (u := (appendLeft a.1).comp w) fun _ => rfl
        exact mem_iUnion₂.2 ⟨φ, ⟨hfree h0, hμ⟩, _, hu, (setOf_isTranslate_comp_eq _ _).symm⟩
  have hdisj : Disjoint SL SR := by
    rw [disjoint_left]
    intro O hO hO'
    by_cases hb : b = b'
    swap
    · rw [hSL, if_neg hb] at hO
      exact hO
    by_cases hab : a = a'
    swap
    · rw [hSR, if_neg hab] at hO'
      exact hO'
    subst hb hab
    rw [hSL, if_pos rfl] at hO
    rw [hSR, if_pos rfl] at hO'
    obtain ⟨O₁, hO₁, rfl⟩ := hO
    obtain ⟨O₂, hO₂, heq⟩ := hO'
    obtain ⟨ψ, ⟨-, hψμ⟩, v, hv, rfl⟩ := mem_iUnion₂.1 hO₁
    obtain ⟨w, -, hw'⟩ := heq ▸ mem_image_of_mem (appendRight b.1).comp
      (IsTranslate.refl v : v ∈ {v' | IsTranslate v v'})
    have hconst : ∀ z, v z = a.1 := fun z => by
      have h := DFunLike.congr_fun hw' z
      exact (eq_of_appendTuple_eq hdis (hleft a) (hright b) h.symm).1
    obtain ⟨z, z', hne⟩ := exists_ne_of_isMaslovIndex_one hv hψμ
    exact hne ((hconst z).trans (hconst z').symm)
  have hfin₁ : SL.Finite := by
    rw [hSL]; split_ifs
    exacts [(hfinL _ _).image _, finite_empty]
  have hfin₂ : SR.Finite := by
    rw [hSR]; split_ifs
    exacts [(hfinR _ _).image _, finite_empty]
  have hn₁ : (SL.ncard : ZMod 2) = if b = b' then hatMatrix (leftBased L H i)
      (complexStructurePath (SymmetricProductSpace (gluedBased L H).Surface L.genus)) a a'
      else 0 := by
    rw [hSL]; split_ifs
    · rw [hatMatrix_eq_ncard (hfinL _ _)]
      refine congrArg Nat.cast (ncard_image_of_injective _ (image_injective.2 ?_))
      exact fun v v' h => ContinuousMap.ext fun z => appendRight_injective b.1
        (DFunLike.congr_fun h z)
    · simp
  have hn₂ : (SR.ncard : ZMod 2) = if a = a' then hatMatrix (cappedBased L H i) J₁ b b' else 0 := by
    rw [hSR]; split_ifs
    · rw [hatMatrix_eq_ncard (hfinR _ _)]
      refine congrArg Nat.cast (ncard_image_of_injective _ (image_injective.2 ?_))
      exact fun v v' h => ContinuousMap.ext fun z => appendLeft_injective a.1
        (DFunLike.congr_fun h z)
    · simp
  rw [hatMatrix_eq_ncard (hsplit ▸ hfin₁.union hfin₂), hsplit,
    ncard_union_eq hdisj hfin₁ hfin₂, Nat.cast_add, hn₁, hn₂]

end FloerTheory.BorderedUniqueness

end
