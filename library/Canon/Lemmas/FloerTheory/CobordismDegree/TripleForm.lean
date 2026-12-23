/-
The signature and the Chern square of a two-handle triple from closed one-cochains of its surface.
-/
import Canon.Lemmas.FurtherTheory.PositiveFraming.ChernSquare
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Periodic.TripleRelations
import Canon.Lemmas.FloerTheory.CobordismDegree.RelationForm
import Canon.Lemmas.FloerTheory.CobordismDegree.SurfacePeriods
import Canon.Lemmas.FurtherNotions.TriangleChern.ChernPairing

/-!
# Two-handle triples and closed one-cochains

In a Heegaard triple subordinate to a framed link, the circles of `a` and the circles of `b` other
than meridians bound discs in the exterior of the link.  The closed one-cochains of the surface
with the value zero on them are, up to coboundaries, those that extend over the exterior.  The
intersection form of the trace of the surgery is the form `-∑ i, ∑ j, (b i · c j) φ (b i) φ' (c j)`
in their values on the meridians and framings, so its signature is that of the triple, and the
square of the first Chern class is the value of the form on the cochain dual to this class.

## Main definitions

* `FloerTheory.CobordismDegree.period`: the value of a closed cochain on a closed curve.
* `FloerTheory.CobordismDegree.IsExteriorCocycle`: the cochains that extend over the exterior.
* `FloerTheory.CobordismDegree.exteriorPeriods`: their values on the circles `b` and `c`.

## Main results

* `FloerTheory.CobordismDegree.isTripleSignature_iff_sig`: the signature.
* `FloerTheory.CobordismDegree.hasTriangleChernSquare_iff_partnerForm`: the Chern square.
-/

open scoped Manifold ContDiff
open Set Function Module Bruschlinsky SingularCochain SingularSimplex FundamentalGroup HeegaardFloer
  HeegaardFloer.CurveFamily FloerAnalysis FloerTheory.AbsoluteGrading

noncomputable section

namespace FloerTheory.CobordismDegree

/-- The value of a closed one-cochain on the loop around a closed curve. -/
abbrev period {X : Type*} [TopologicalSpace X] {A : Type*} [AddCommGroup A] (φ : oneCocycles X A)
    (γ : C(Circle, X)) : A :=
  φ.1 (ofPath (circleLoop γ))

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d n : ℕ}
  {a b c : Fin d → Circle → S} {z : S} {K : Type*} [Field K]

/-- The closed one-cochain `φ` of the surface of a triple has the value zero on the circles of `a`
and on each circle of `b` that has intersection number zero with all circles of `c`. -/
structure IsExteriorCocycle (hT : IsPointedTriple a b c z) (φ : oneCocycles S K) : Prop where
  left : ∀ i, period φ (circleMap (hT.2.1.1 i)) = 0
  right : ∀ i, (∀ j, algebraicIntersection (b i) (c j) = 0) →
    period φ (circleMap (hT.2.2.1.1 i)) = 0

/-- The values of a closed one-cochain on the circles of `b` and of `c`. -/
def circlePeriods (hT : IsPointedTriple a b c z) (φ : oneCocycles S K) :
    (Fin d → K) × (Fin d → K) :=
  (fun i => period φ (circleMap (hT.2.2.1.1 i)), fun i => period φ (circleMap (hT.2.2.2.1.1 i)))

variable (K) in
/-- The values on the circles of `b` and `c` of the closed one-cochains that vanish on the circles
of `a` and on each circle of `b` that has intersection number zero with all circles of `c`. -/
def exteriorPeriods (hT : IsPointedTriple a b c z) : Submodule K ((Fin d → K) × (Fin d → K)) where
  carrier := {p | ∃ φ : oneCocycles S K, IsExteriorCocycle hT φ ∧ circlePeriods hT φ = p}
  zero_mem' := ⟨0, ⟨fun _ => rfl, fun _ _ => rfl⟩, rfl⟩
  add_mem' := by
    rintro _ _ ⟨φ, hφ, rfl⟩ ⟨φ', hφ', rfl⟩
    exact ⟨φ + φ', ⟨fun i => (congrArg₂ (· + ·) (hφ.left i) (hφ'.left i)).trans (add_zero 0),
      fun i hi => (congrArg₂ (· + ·) (hφ.right i hi) (hφ'.right i hi)).trans (add_zero 0)⟩, rfl⟩
  smul_mem' := by
    rintro r _ ⟨φ, hφ, rfl⟩
    refine ⟨⟨fun e => r * φ.1 e, fun s => ?_⟩, ⟨fun i => ?_, fun i hi => ?_⟩, rfl⟩
    · rw [← mul_sub, ← mul_add, φ.2 s, mul_zero]
    · exact (congrArg (r * ·) (hφ.left i)).trans (mul_zero r)
    · exact (congrArg (r * ·) (hφ.right i hi)).trans (mul_zero r)

variable (K) in
/-- The intersection numbers of the circles of `b` with those of `c` in the field `K`. -/
abbrev crossingMatrix (b c : Fin d → Circle → S) (i j : Fin d) : K :=
  (algebraicIntersection (b i) (c j) : K)

/-- A closed curve that runs along an embedded circle has a multiple of its class. -/
theorem exists_circleClass_eq_smul {X : Type} [TopologicalSpace X] {γ δ : C(Circle, X)}
    (hγ : Topology.IsEmbedding γ) (h : range δ ⊆ range γ) :
    ∃ k : ℤ, circleClass K δ = (k : K) • circleClass K γ := by
  let f : C(Circle, Circle) := ⟨fun u => hγ.toHomeomorph.symm ⟨δ u, h (mem_range_self u)⟩,
    hγ.toHomeomorph.symm.continuous.comp (δ.continuous.subtype_mk _)⟩
  have hf : δ = γ.comp f := by
    ext u
    exact (congrArg Subtype.val (hγ.toHomeomorph.apply_symm_apply
      ⟨δ u, h (mem_range_self u)⟩)).symm
  refine ⟨Circle.degree f, LinearMap.ext fun u => ?_⟩
  obtain ⟨w, rfl⟩ := cls_surjective u
  rw [LinearMap.smul_apply, circleClass_apply, circleClass_apply, degree_cls, degree_cls, hf,
    ← ContinuousMap.comp_assoc, Circle.degree_comp, Int.cast_mul, smul_eq_mul, mul_comm]

/-- **The circles of a two-handle triple are partners**: a meridian crosses its framing once, and
the intersection number of any other circle with its partner is zero. -/
theorem exists_isPartnerPair [CompactSpace S] [CharZero K] (hT : IsTwoHandleTriple a b c z n)
    {Q : LinearMap.BilinForm K (H1 S →ₗ[ℤ] K)} (hQ : IsIntersectionForm K Q) (halt : Q.IsAlt) :
    ∃ σ, IsPartnerPair Q (fun i => circleClass K (circleMap (hT.1.2.2.1.1 i)))
      (fun i => circleClass K (circleMap (hT.1.2.2.2.1.1 i))) σ := by
  obtain ⟨⟨-, -, hb, hc, -, -, hbc, -⟩, σ, L, -, hoff, hL, hL'⟩ := id hT
  have hval : ∀ i j, Q (circleClass K (circleMap (hb.1 i))) (circleClass K (circleMap (hc.1 j))) =
      (algebraicIntersection (b i) (c j) : K) := fun i j =>
    hQ.apply_eq_algebraicIntersection (hb.1 i) (hc.1 j) (hbc i j)
  refine ⟨σ, fun i j hj => ?_, fun i => ?_⟩
  · rw [hval, algebraicIntersection_eq_zero_of_disjoint (hoff i j hj), Int.cast_zero]
  · by_cases hi : i ∈ L
    · obtain ⟨p, hp⟩ := Set.ncard_eq_one.1 (hL i hi)
      have h1 := algebraicIntersection_mul_self_of_meet_once (hb.isCurveFamily.injective i)
        (hc.isCurveFamily.injective (σ i)) hp (hbc i (σ i))
      rw [hval, pow_succ, pow_two, ← Int.cast_mul, h1, Int.cast_one, one_mul]
    · obtain ⟨-, F, hF, h0, -, h1, -⟩ := hL' i hi
      let δ : C(Circle, S) := ⟨fun u => F (1, u), hF.comp (by fun_prop)⟩
      have hδ : (circleMap (hb.1 i)).Homotopic δ :=
        ⟨⟨⟨F, hF⟩, h0, fun u => rfl⟩⟩
      obtain ⟨k, hk⟩ := exists_circleClass_eq_smul (K := K) (γ := circleMap (hc.1 (σ i))) (δ := δ)
        (hc.1 (σ i)).isEmbedding h1.le
      have e : circleClass K (circleMap (hb.1 i)) = circleClass K δ := LinearMap.ext fun u => by
        rw [circleClass_apply, circleClass_apply, degree_eq_of_homotopic hδ]
      rw [e, hk, map_smul, LinearMap.smul_apply, halt, smul_zero, zero_pow three_ne_zero]

/-- The values of these cochains are those of functionals on the classes of curves. -/
theorem mem_exteriorPeriods_iff [CharZero K] (hT : IsPointedTriple a b c z)
    {p : (Fin d → K) × (Fin d → K)} : p ∈ exteriorPeriods K hT ↔
      ∃ Φ : Dual K (H1 S →ₗ[ℤ] K), (∀ i, Φ (circleClass K (circleMap (hT.2.1.1 i))) = 0) ∧
        (∀ i, (∀ j, crossingMatrix K b c i j = 0) →
          Φ (circleClass K (circleMap (hT.2.2.1.1 i))) = 0) ∧
        p = (fun i => Φ (circleClass K (circleMap (hT.2.2.1.1 i))),
          fun i => Φ (circleClass K (circleMap (hT.2.2.2.1.1 i)))) := by
  constructor
  · rintro ⟨φ, hφ, rfl⟩
    obtain ⟨Φ, hΦ⟩ := exists_functional hT.1 φ
    exact ⟨Φ, fun i => (hΦ _).symm.trans (hφ.left i), fun i hi => (hΦ _).symm.trans (hφ.right i
      fun j => Int.cast_eq_zero.1 (hi j)), Prod.ext (funext fun i => hΦ _) (funext fun i => hΦ _)⟩
  · rintro ⟨Φ, h1, h2, rfl⟩
    obtain ⟨φ, hφ⟩ := exists_oneCocycle hT.1 Φ
    exact ⟨φ, ⟨fun i => (hφ _).trans (h1 i), fun i hi => (hφ _).trans (h2 i fun j =>
      Int.cast_eq_zero.2 (hi j))⟩, Prod.ext (funext fun i => hφ _) (funext fun i => hφ _)⟩

/-- **The signature of a two-handle triple** is that of the form in the values on the meridians and
framings of the closed one-cochains that extend over the exterior. -/
theorem isTripleSignature_iff_sig (hT : IsTwoHandleTriple a b c z n) {σ : ℤ} :
    IsTripleSignature a b c z σ ↔ σ = Goeritz.sig ((LinearMap.BilinMap.toQuadraticMap
      (partnerForm (crossingMatrix ℝ b c))).restrict (exteriorPeriods ℝ hT.1)) := by
  have := hT.1.1.compactSpace
  obtain ⟨hS, ha, hb, hc, -, -, hbc, -⟩ := id hT.1
  obtain ⟨Q, hQ, halt, hn, hfin, hdim⟩ := exists_intersectionForm_of_system ℝ hS ha
  obtain ⟨τ, hτ⟩ := exists_isPartnerPair hT hQ halt
  have hM : crossingMatrix ℝ b c = fun i j => Q (circleClass ℝ (circleMap (hb.1 i)))
      (circleClass ℝ (circleMap (hc.1 j))) := funext fun i => funext fun j =>
    (hQ.apply_eq_algebraicIntersection (hb.1 i) (hc.1 j) (hbc i j)).symm
  have hmem := fun p => mem_exteriorPeriods_iff (K := ℝ) hT.1 (p := p)
  rw [hM] at hmem ⊢
  rw [sig_partnerForm hn halt (hQ.orthogonal_systemSpan hn hdim ha)
    (hQ.orthogonal_systemSpan hn hdim hb) (hQ.orthogonal_systemSpan hn hdim hc) hτ hmem,
    isTripleSignature_iff_eq_neg_maslovIndexB_systemSpan hQ halt hT.1]
  rfl

variable [Nonempty S] {x y v : SymmetricProductSpace S d}

/-- **The Chern square from a relation among the circles.**  Let classes in the spans of the three
systems have the sum zero.  If the Chern value of each triply periodic domain is the intersection
number of the second class with the part in `c` of the boundary of the domain, the Chern square is
the intersection number of the second class with the third. -/
theorem hasTriangleChernSquare_of_relation (hT : IsPointedTriple a b c z)
    (ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y v)
    {Q : LinearMap.BilinForm ℚ (H1 S →ₗ[ℤ] ℚ)} (hQ : IsIntersectionForm ℚ Q)
    {A B C : H1 S →ₗ[ℤ] ℚ} (hA : A ∈ systemSpan ℚ hT.2.1) (hB : B ∈ systemSpan ℚ hT.2.2.1)
    (hC : C ∈ systemSpan ℚ hT.2.2.2.1) (e : A + B + C = 0)
    (hψ : ∀ P ja jb jc l, HasPeriodicBoundary a b c z P ja jb jc → HasTriangleChernPairing z ψ P l →
      (l : ℚ) = Q B (∑ j, (jc j : ℚ) • circleClass ℚ (circleMap (hT.2.2.2.1.1 j)))) :
    HasTriangleChernSquare z ψ (Q B C) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have h0 : HasPeriodicBoundary a b c z 0 0 0 0 :=
      ⟨fun _ _ _ _ => rfl, rfl, finZeroElim, finZeroElim, finZeroElim⟩
    have hB0 : B = 0 := by simpa [systemSpan] using hB
    refine ⟨0, 1, 0, one_pos, ⟨_, _, _, _, _, _, h0, h0, by simp⟩, ?_, by simp [hB0]⟩
    rintro P ⟨ja, jb, jc, hP⟩
    obtain ⟨l, hl⟩ := FurtherNotions.TriangleChern.exists_hasTriangleChernPairing hT ψ hP
    exact ⟨l, hl, _, _, _, _, _, _, h0, hP, by simpa using hψ P ja jb jc l hP hl⟩
  have := hT.1.compactSpace
  obtain ⟨-, -, hb, hc, -, -, hbc, -⟩ := id hT
  obtain ⟨m, ja, jb, jc, R, hm, -, hmB, hmC, hR, -⟩ :=
    exists_periodicBoundary_of_sum_eq_zero hT hd ψ hA hB hC e
  have hpart : ∀ kc : Fin d → ℤ, ((∑ i, ∑ j, (m * jb i) * kc j * algebraicIntersection (b i) (c j)
      : ℤ) : ℚ) = m * m * Q B (∑ j, (kc j : ℚ) • circleClass ℚ (circleMap (hc.1 j))) := fun kc => by
    rw [← hQ.sum_apply hb hc hbc (fun i => m * jb i) kc]
    have h1 : ∑ i, ((m * jb i : ℤ) : ℚ) • circleClass ℚ (circleMap (hb.1 i)) = (m * m : ℚ) • B := by
      rw [mul_smul, hmB, Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [smul_smul, Int.cast_mul]
    rw [h1, map_smul, LinearMap.smul_apply, smul_eq_mul]
  have hR' : HasPeriodicBoundary a b c z (fun p => ∑ _i : Fin 1, m * R p) (fun i => m * ja i)
      (fun i => m * jb i) fun i => m * jc i := by
    simpa using HasPeriodicBoundary.sum (fun _ : Fin 1 => m) fun _ => hR
  refine ⟨_, m * m, _, mul_self_pos.2 hm, ⟨_, _, _, _, _, _, hR', hR', rfl⟩, ?_, ?_⟩
  · rintro P ⟨ka, kb, kc, hP'⟩
    obtain ⟨l, hl⟩ := FurtherNotions.TriangleChern.exists_hasTriangleChernPairing hT ψ hP'
    refine ⟨l, hl, _, _, _, _, _, _, hR', hP', ?_⟩
    have h1 := hpart kc
    rw [← hψ P ka kb kc _ hP' hl] at h1
    exact_mod_cast h1.symm
  · have hm0 : (m : ℚ) ≠ 0 := Int.cast_ne_zero.2 hm
    have h2 : ∑ i, ((m * jc i : ℤ) : ℚ) • circleClass ℚ (circleMap (hc.1 i)) = (m * m : ℚ) • C := by
      rw [mul_smul, hmC, Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [smul_smul, Int.cast_mul]
    have h1 := hpart fun i => m * jc i
    rw [h2, map_smul, smul_eq_mul] at h1
    rw [h1]
    push_cast
    field_simp

/-- **The Chern square of a two-handle triple.**  If the closed cochain `φ` extends over the
exterior and its value on the part in `c` of the boundary of each triply periodic domain is the
Chern value of the domain, the form takes on `φ` the square of the first Chern class. -/
theorem hasTriangleChernSquare_iff_partnerForm (hT : IsTwoHandleTriple a b c z n)
    (ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y v)
    {φ : oneCocycles S ℚ} (hφ : IsExteriorCocycle hT.1 φ)
    (hψ : ∀ P ja jb jc l, HasPeriodicBoundary a b c z P ja jb jc → HasTriangleChernPairing z ψ P l →
      (l : ℚ) = ∑ j, jc j * (circlePeriods hT.1 φ).2 j) (q : ℚ) :
    HasTriangleChernSquare z ψ q ↔ q = partnerForm (crossingMatrix ℚ b c) (circlePeriods hT.1 φ)
      (circlePeriods hT.1 φ) := by
  suffices h : HasTriangleChernSquare z ψ (partnerForm (crossingMatrix ℚ b c)
      (circlePeriods hT.1 φ) (circlePeriods hT.1 φ)) from
    ⟨fun h' => h'.unique hT.1 h, fun e => e ▸ h⟩
  have := hT.1.1.compactSpace
  obtain ⟨hS, ha, hb, hc, -, -, hbc, -⟩ := id hT.1
  obtain ⟨Q, hQ, halt, hn, hfin, hdim⟩ := exists_intersectionForm_of_system ℚ hS ha
  obtain ⟨τ, hτ⟩ := exists_isPartnerPair hT hQ halt
  have hM : crossingMatrix ℚ b c = fun i j => Q (circleClass ℚ (circleMap (hb.1 i)))
      (circleClass ℚ (circleMap (hc.1 j))) := funext fun i => funext fun j =>
    (hQ.apply_eq_algebraicIntersection (hb.1 i) (hc.1 j) (hbc i j)).symm
  obtain ⟨Φ, hΦ⟩ := exists_functional hS φ
  obtain ⟨A, hA, B, hB, C, hC, e, hΦA⟩ := exists_relation hn halt
    (hQ.orthogonal_systemSpan hn hdim ha).le (hQ.orthogonal_systemSpan hn hdim hb).le hτ
    (Φ := Φ) (fun i => (hΦ _).symm.trans (hφ.left i)) fun i hi => (hΦ _).symm.trans (hφ.right i
      fun j => Int.cast_eq_zero.1 ((congrFun (congrFun hM i) j).trans (hi j)))
  have hiso : ∀ {g : Fin d → Circle → S} (hg : IsAttachingFamily g z),
      ∀ u ∈ systemSpan ℚ hg, ∀ w ∈ systemSpan ℚ hg, Q u w = 0 := fun hg =>
    hQ.systemSpan_isotropic hg
  have hcp : circlePeriods hT.1 φ = (fun i => Q (circleClass ℚ (circleMap (hb.1 i))) A,
      fun i => Q (circleClass ℚ (circleMap (hc.1 i))) A) :=
    Prod.ext (funext fun i => (hΦ _).trans (hΦA _)) (funext fun i => (hΦ _).trans (hΦA _))
  rw [show partnerForm (crossingMatrix ℚ b c) (circlePeriods hT.1 φ) (circlePeriods hT.1 φ) =
      Q B C by
    rw [hcp, hM]
    exact partnerForm_relation halt
      (fun i j => hiso hb _ (Submodule.subset_span ⟨i, rfl⟩) _ (Submodule.subset_span ⟨j, rfl⟩))
      (fun i j => hiso hc _ (Submodule.subset_span ⟨i, rfl⟩) _ (Submodule.subset_span ⟨j, rfl⟩))
      hτ hB hC e hB hC e]
  refine hasTriangleChernSquare_of_relation hT.1 ψ hQ hA hB hC e fun P ja jb jc l hP hl => ?_
  have hk : ∑ j, (jc j : ℚ) • circleClass ℚ (circleMap (hc.1 j)) ∈ systemSpan ℚ hc :=
    Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have h1 : ∑ j, jc j * (circlePeriods hT.1 φ).2 j =
      Φ (∑ j, (jc j : ℚ) • circleClass ℚ (circleMap (hc.1 j))) := by
    simp only [map_sum, map_smul, smul_eq_mul]
    exact Finset.sum_congr rfl fun j _ => congrArg _ (hΦ _)
  rw [hψ P ja jb jc l hP hl, h1, hΦA, show A = -B - C by rw [← sub_eq_zero, ← e]; abel, map_sub,
    map_neg, hiso hc _ hk _ hC, sub_zero, LinearMap.IsAlt.neg halt]

end FloerTheory.CobordismDegree
