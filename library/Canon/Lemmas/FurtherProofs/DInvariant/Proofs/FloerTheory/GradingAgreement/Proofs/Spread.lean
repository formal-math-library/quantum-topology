import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.GradingAgreement.AdmissiblePair
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.GradingAgreement.Proofs.Intersection
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.GradingAgreement.Twist
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.GradingAgreement.Proofs.SystemChain

/-!
# Spreading along dual moves

Two pairs of systems on a pointed surface with non-singular intersection matrices are joined by
moves of one system of a pair to a dual system, all three being in general position and both
matrices non-singular.  A dual system twisted often enough along the given one has non-singular
intersection numbers with any finitely many systems, as those numbers and those of the given one
form Lagrangian pairs.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.GradingAgreement.exists_dual_partner`: a dual system in
  general position with non-singular intersection numbers with finitely many given systems.
* `FurtherProofs.DInvariant.FloerTheory.GradingAgreement.exists_chain_generalPosition`: a chain of
  dual systems in general position.
* `FurtherProofs.DInvariant.FloerTheory.GradingAgreement.iff_of_steps`: a property kept by the moves
  spreads. -/

open scoped Manifold ContDiff

open Set Function HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis FloerAnalysis.GenusDetection
  FurtherProofs.DInvariant.FloerAnalysis.GenusDetection Manifold3 Matrix

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.GradingAgreement

open _root_.FloerTheory.GradingAgreement

open FurtherProofs.DInvariant

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}

/-- Renumbering both systems keeps a dual pair. -/
theorem IsDualPair.reindex {b c : Fin g → Circle → S} (h : IsDualPair b c)
    (σ : Equiv.Perm (Fin g)) : IsDualPair (fun i => b (σ i)) (fun i => c (σ i)) where
  disjoint _ _ hij := h.disjoint _ _ (σ.injective.ne hij)
  meet_once i := h.meet_once (σ i)
  transverse i j := h.transverse (σ i) (σ j)

/-- A dual pair up to numbering read in the other order. -/
theorem exists_isDualPair_symm {b c : Fin g → Circle → S}
    (h : ∃ σ : Equiv.Perm (Fin g), IsDualPair b fun i => c (σ i)) :
    ∃ σ : Equiv.Perm (Fin g), IsDualPair c fun i => b (σ i) := by
  obtain ⟨σ, h⟩ := h
  exact ⟨σ⁻¹, by simpa using (h.reindex σ⁻¹).symm⟩

variable [RiemannSurface S] [CompactSpace S] {z : S}

omit [CompactSpace S] in
/-- Two transverse attaching systems have finitely many common points. -/
theorem finite_circleSet_inter {a b : Fin g → Circle → S} {v w : S}
    (ha : IsAttachingFamily a v) (hb : IsAttachingFamily b w) (h : IsTransversePair a b) :
    (circleSet a ∩ circleSet b).Finite :=
  finite_curves_inter ha.isCurveFamily hb.isCurveFamily h.crosses

/-- **A dual partner.**  A system of attaching circles has a dual one which avoids a given finite
set and is admissible with each of finitely many given systems transverse to the first. -/
theorem exists_dual_partner (hS : _root_.Surface.IsOfType S g 0 0) {K : Type*} [Finite K]
    {p : Fin g → Circle → S} (hp : IsAttachingFamily p z) {F : K → Fin g → Circle → S}
    (hF : ∀ k, IsAttachingFamily (F k) z) (hpF : ∀ k, IsTransversePair p (F k)) {P : Set S}
    (hP : P.Finite) :
    ∃ c, IsAttachingFamily c z ∧ IsDualPair p c ∧ Disjoint P (circleSet c) ∧
      ∀ k, IsAdmissiblePair c (F k) z := by
  classical
  have hFe : ∀ k i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (F k i) := fun k => (hF k).1
  obtain ⟨δ₀, hδ₀, hpδ₀⟩ := GradingAgreement.exists_dual_system hS hp
  obtain ⟨δ, hδ, hFδ, -, hδp, -⟩ := exists_generalPosition hδ₀ z hFe finite_empty
    (x := fun _ : Unit => p) (fun _ => hp.1) fun _ => hpδ₀.symm
  choose η hη hFη using fun k => GradingAgreement.exists_dual_system hS (hF k)
  have hpd : IsDualPair p δ := (hδp ()).symm
  set ε : Fin g → ℤ := fun i => algebraicIntersection (p i) (δ i) with hε
  have hL : ∀ k, IsLagrangianPair (Matrix.diagonal ε * intersectionMatrix p (F k))
      (intersectionMatrix δ (F k)) := fun k => hpd.isLagrangianPair hS hp hδ (hF k) (hpF k)
    (isTransversePair_comm (hFδ k)) (hFη k) (hη k)
  obtain ⟨M, hM⟩ :=
    (Set.finite_iUnion fun k => (hL k).symm.finite_setOf_det_eq_zero).exists_notMem
  simp only [mem_iUnion, not_exists] at hM
  obtain ⟨d₀, hd₀, hpd₀, hdeg₀⟩ := exists_twisted_system hp hδ hpd fun i => M * ε i
  obtain ⟨c, hc, hFc, hPc, hcp, hdeg⟩ := exists_generalPosition hd₀ z hFe hP
    (x := fun _ : Unit => p) (fun _ => hp.1) fun _ => hpd₀.symm
  refine ⟨c, hc, (hcp ()).symm, hPc, fun k => ⟨hc, hF k, isTransversePair_comm (hFc k), ?_⟩⟩
  have e : intersectionMatrix c (F k) = intersectionMatrix δ (F k) +
      M • (Matrix.diagonal ε * intersectionMatrix p (F k)) := by
    ext i j
    obtain ⟨u, hu⟩ := exists_isDualMap ((hF k).1 j)
    have hval : ∀ {x : Fin g → Circle → S} (hx : IsAttachingFamily x z),
        IsTransversePair (F k) x →
        Circle.degree (u.comp ⟨x i, (hx.1 i).isEmbedding.continuous⟩) =
          -algebraicIntersection (x i) (F k j) := fun hx hFx => by
      rw [degree_eq_algebraicIntersection ((hF k).1 j) (hx.1 i) (hFx j i) hu,
        algebraicIntersection_swap]
    have h := (hdeg i u).trans (hdeg₀ i u)
    rw [hval hc (hFc k), hval hδ (hFδ k), hval hp (isTransversePair_comm (hpF k))] at h
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_mul,
      intersectionMatrix_apply, smul_eq_mul]
    linear_combination -h
  exact e ▸ hM k

/-- **A chain in general position.**  Two attaching systems are joined by a chain of systems, each
dual to the next up to numbering, that are transverse to finitely many given systems. -/
theorem exists_chain_generalPosition (hS : _root_.Surface.IsOfType S g 0 0) {K : Type*} [Finite K]
    {F : K → Fin g → Circle → S} (hF : ∀ k, IsAttachingFamily (F k) z)
    {b b' : Fin g → Circle → S} (hb : IsAttachingFamily b z) (hb' : IsAttachingFamily b' z)
    (hFb : ∀ k, IsTransversePair (F k) b) (hFb' : ∀ k, IsTransversePair (F k) b') :
    ∃ (n : ℕ) (e : ℕ → Fin g → Circle → S), e 0 = b ∧ e n = b' ∧
      (∀ j, IsAttachingFamily (e j) z) ∧ (∀ j k, IsTransversePair (F k) (e j)) ∧
      ∀ j < n, ∃ σ : Equiv.Perm (Fin g), IsDualPair (e j) fun i => e (j + 1) (σ i) := by
  have hFe : ∀ k i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (F k i) := fun k => (hF k).1
  set R := fun x y : Fin g → Circle → S => ∃ σ : Equiv.Perm (Fin g),
    IsDualPair x (fun i => y (σ i)) ∧ ∃ w, IsAttachingFamily y w
  have key : ∀ y, Relation.ReflTransGen R b y → ∀ c, IsAttachingFamily c z →
      (∀ k, IsTransversePair (F k) c) → (∃ σ : Equiv.Perm (Fin g), IsDualPair y fun i => c (σ i)) →
      ∃ (n : ℕ) (e : ℕ → Fin g → Circle → S), e 0 = b ∧ e n = c ∧
        (∀ j, IsAttachingFamily (e j) z) ∧ (∀ j k, IsTransversePair (F k) (e j)) ∧
        ∀ j < n, ∃ σ : Equiv.Perm (Fin g), IsDualPair (e j) fun i => e (j + 1) (σ i) := by
    intro y hy
    induction hy with
    | refl =>
      intro c hc hFc hbc
      refine ⟨1, fun j => if j = 0 then b else c, if_pos rfl, if_neg one_ne_zero, fun j => ?_,
        fun j k => ?_, fun j hj => ?_⟩
      · dsimp only; split_ifs <;> assumption
      · dsimp only; split_ifs
        exacts [hFb k, hFc k]
      · obtain rfl : j = 0 := by omega
        simpa using hbc
    | @tail y y' hy hyy' ih =>
      intro c hc hFc ⟨τ, hτ⟩
      obtain ⟨σ, hσ, w, hy'⟩ := hyy'
      obtain ⟨v, hyw⟩ : ∃ v, IsAttachingFamily y v := by
        rcases hy.cases_tail with rfl | ⟨_, -, _, -, hv⟩
        exacts [⟨z, hb⟩, hv]
      have hsy : IsDualPair y' fun i => y (σ⁻¹ i) := by simpa using (hσ.reindex σ⁻¹).symm
      obtain ⟨m, hm, hFm, -, hdual, -⟩ := exists_generalPosition hy' z hFe finite_empty
        (x := fun l : Bool => cond l (fun i => y (σ⁻¹ i)) fun i => c (τ i))
        (fun l => by cases l <;> intro i <;> [exact hc.1 _; exact hyw.1 _])
        fun l => by cases l <;> [exact hτ; exact hsy]
      obtain ⟨n, e, h0, hn, hatt, htr, hstep⟩ :=
        ih m hm hFm (exists_isDualPair_symm ⟨σ⁻¹, hdual true⟩)
      refine ⟨n + 1, fun j => if j ≤ n then e j else c, by simpa using h0, by simp,
        fun j => ?_, fun j k => ?_, fun j hj => ?_⟩
      · dsimp only; split_ifs
        exacts [hatt j, hc]
      · dsimp only; split_ifs
        exacts [htr j k, hFc k]
      · rcases Nat.lt_or_ge j n with h | h
        · simpa [h.le, Nat.succ_le_iff.2 h] using hstep j h
        · obtain rfl : j = n := by omega
          simpa [hn] using ⟨τ, hdual false⟩
  rcases (GradingAgreement.exists_dualChain hS hb hb').cases_tail with rfl | ⟨y, hy, σ, hσ, -⟩
  · exact ⟨0, fun _ => b', rfl, rfl, fun _ => hb', fun _ => hFb', fun j hj => absurd hj (by omega)⟩
  · exact key y hy b' hb' hFb' ⟨σ, hσ⟩

variable {V : (Fin g → Circle → S) → (Fin g → Circle → S) → Prop}

omit [CompactSpace S] in
/-- A property kept by moves of the second system to a dual one holds at a pair exactly when it
does at the moved pair. -/
theorem iff_of_stepRight
    (stepRight : ∀ a b c, IsAdmissiblePair a b z → IsAdmissiblePair a c z →
      (∃ σ : Equiv.Perm (Fin g), IsDualPair b fun i => c (σ i)) →
      circleSet a ∩ circleSet b ∩ circleSet c = ∅ → V a b → V a c)
    {a b c : Fin g → Circle → S} (hb : IsAdmissiblePair a b z) (hc : IsAdmissiblePair a c z)
    (h : ∃ σ : Equiv.Perm (Fin g), IsDualPair b fun i => c (σ i))
    (hT : circleSet a ∩ circleSet b ∩ circleSet c = ∅) : V a b ↔ V a c :=
  ⟨stepRight a b c hb hc h hT,
    stepRight a c b hc hb (exists_isDualPair_symm h) (by rwa [inter_right_comm])⟩

/-- **Any two second systems.**  A property kept by the moves holds at one admissible pair with a
given first system exactly when it does at any other. -/
theorem iff_of_common_first (hS : _root_.Surface.IsOfType S g 0 0)
    (stepRight : ∀ a b c, IsAdmissiblePair a b z → IsAdmissiblePair a c z →
      (∃ σ : Equiv.Perm (Fin g), IsDualPair b fun i => c (σ i)) →
      circleSet a ∩ circleSet b ∩ circleSet c = ∅ → V a b → V a c)
    (stepLeft : ∀ a a' b, IsAdmissiblePair a b z → IsAdmissiblePair a' b z →
      (∃ σ : Equiv.Perm (Fin g), IsDualPair a fun i => a' (σ i)) →
      circleSet a ∩ circleSet a' ∩ circleSet b = ∅ → V a b → V a' b)
    {a b b' : Fin g → Circle → S} (hb : IsAdmissiblePair a b z) (hb' : IsAdmissiblePair a b' z) :
    V a b ↔ V a b' := by
  obtain ⟨n, e, rfl, rfl, hatt, htr, hstep⟩ := exists_chain_generalPosition hS
    (F := fun _ : Unit => a) (fun _ => hb.lower) hb.upper hb'.upper (fun _ => hb.transverse)
    fun _ => hb'.transverse
  set P : Set S := (circleSet a ∩ circleSet (e 0)) ∪ (circleSet a ∩ circleSet (e n)) ∪
    ⋃ j : Fin n, circleSet (e j) ∩ circleSet (e (j + 1))
  have hP : P.Finite :=
    ((finite_circleSet_inter hb.lower hb.upper hb.transverse).union
      (finite_circleSet_inter hb.lower hb'.upper hb'.transverse)).union
      (Set.finite_iUnion fun j => by
        obtain ⟨σ, hσ⟩ := hstep j j.2
        exact finite_circleSet_inter (hatt j) (hatt (j + 1))
          fun i k => by simpa using hσ.transverse i (σ⁻¹ k))
  obtain ⟨d, hd, had, hPd, hadm⟩ := exists_dual_partner hS hb.lower
    (F := fun j : Fin (n + 1) => e j) (fun j => hatt j) (fun j => htr j ()) hP
  have hadm' : ∀ j ≤ n, IsAdmissiblePair d (e j) z := fun j hj => hadm ⟨j, by omega⟩
  have hempty : ∀ {A B : Set S}, A ∩ B ⊆ P → A ∩ B ∩ circleSet d = ∅ := fun h =>
    disjoint_iff_inter_eq_empty.1 (hPd.mono_left h)
  have left : ∀ j ≤ n, IsAdmissiblePair a (e j) z → circleSet a ∩ circleSet (e j) ⊆ P →
      (V a (e j) ↔ V d (e j)) := fun j hj h hsub =>
    have had' : ∃ σ : Equiv.Perm (Fin g), IsDualPair a fun i => d (σ i) := ⟨1, by simpa using had⟩
    ⟨stepLeft a d _ h (hadm' j hj) had' (by rw [inter_right_comm]; exact hempty hsub),
      stepLeft d a _ (hadm' j hj) h (exists_isDualPair_symm had')
        (by rw [inter_assoc, inter_comm]; exact hempty hsub)⟩
  have path : ∀ j ≤ n, (V d (e 0) ↔ V d (e j)) := by
    intro j
    induction j with
    | zero => exact fun _ => Iff.rfl
    | succ j ih =>
      intro hj
      refine (ih (by omega)).trans (iff_of_stepRight stepRight (hadm' j (by omega))
        (hadm' (j + 1) hj) (hstep j (by omega)) ?_)
      rw [inter_assoc, inter_comm]
      exact hempty fun x hx => Or.inr (mem_iUnion.2 ⟨⟨j, by omega⟩, hx⟩)
  exact (left 0 n.zero_le hb (subset_union_left.trans subset_union_left)).trans
    ((path n le_rfl).trans (left n le_rfl hb'
      (subset_union_right.trans subset_union_left)).symm)

/-- **Spreading.**  A property of pairs of systems on a pointed surface which is kept by the moves
of either system of an admissible pair to a dual one holds at all admissible pairs if at one. -/
theorem iff_of_steps (hS : _root_.Surface.IsOfType S g 0 0)
    (stepRight : ∀ a b c, IsAdmissiblePair a b z → IsAdmissiblePair a c z →
      (∃ σ : Equiv.Perm (Fin g), IsDualPair b fun i => c (σ i)) →
      circleSet a ∩ circleSet b ∩ circleSet c = ∅ → V a b → V a c)
    (stepLeft : ∀ a a' b, IsAdmissiblePair a b z → IsAdmissiblePair a' b z →
      (∃ σ : Equiv.Perm (Fin g), IsDualPair a fun i => a' (σ i)) →
      circleSet a ∩ circleSet a' ∩ circleSet b = ∅ → V a b → V a' b)
    {a b a' b' : Fin g → Circle → S} (h : IsAdmissiblePair a b z)
    (h' : IsAdmissiblePair a' b' z) : V a b ↔ V a' b' := by
  -- a system admissible with both first systems
  obtain ⟨p, hp, hpF, -, -, -⟩ := exists_generalPosition h.upper z
    (F := fun l : Bool => cond l a a') (fun l => by cases l <;> [exact h'.lower.1; exact h.lower.1])
    finite_empty (x := fun l : Empty => l.elim) (fun l => l.elim) fun l => l.elim
  obtain ⟨c, -, -, -, hc⟩ := exists_dual_partner hS hp (F := fun l : Bool => cond l a a')
    (fun l => by cases l <;> [exact h'.lower; exact h.lower])
    (fun l => isTransversePair_comm (hpF l)) finite_empty
  refine (iff_of_common_first hS stepRight stepLeft h (hc true).symm).trans
    ((?_ : V a c ↔ V a' c).trans (iff_of_common_first hS stepRight stepLeft (hc false).symm h'))
  exact iff_of_common_first (V := fun x y => V y x) hS
    (fun x y y' hy hy' hd hT => stepLeft y y' x hy.symm hy'.symm hd
      (by rwa [inter_comm, ← inter_assoc]))
    (fun x x' y hx hx' hd hT => stepRight y x x' hx.symm hx'.symm hd
      (by rwa [inter_comm, ← inter_assoc] at hT))
    (hc true) (hc false)

end FurtherProofs.DInvariant.FloerTheory.GradingAgreement

end
