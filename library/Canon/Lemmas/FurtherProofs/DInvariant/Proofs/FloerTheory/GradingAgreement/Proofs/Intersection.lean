import Canon.Lemmas.FloerTheory.GradingAgreement.DualSpan
import Canon.Lemmas.FloerTheory.GradingAgreement.Lattice
import Canon.Lemmas.HeegaardFloer.SmallTranslateTriple.Triple
import Canon.Lemmas.NegativeDefiniteFilling.SpinC.CrossingTurns
import Canon.Lemmas.NegativeDefiniteFilling.SpinC.IntersectionSymmetry
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.KnotFloer.GenusDetection.Proofs.CircleSwap

/-!
# Intersection numbers with a dual pair

A map to the circle that is dual to a circle has along a transverse circle the degree that is their
intersection number.  So, as the winding functional of every circle of a system `b` is a combination
of those of a dual pair `a`, `δ`, the coefficients are the intersection numbers of `b` with `δ`
and `a` up to the signs `a i · δ i`.  Read at the dual maps of `b` this says that the rows of these
signs times `a · b` and the rows `δ · b` form a Lagrangian pair.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.GradingAgreement.degree_eq_algebraicIntersection`: degrees
  of dual maps.
* `FurtherProofs.DInvariant.FloerTheory.GradingAgreement.IsDualPair.isLagrangianPair`: the
  Lagrangian pair. -/

open scoped Manifold ContDiff Topology ComplexConjugate Matrix

open Set Function Filter Bruschlinsky Matrix HeegaardFloer HeegaardFloer.CurveFamily
  HeegaardFloer.ClassMaslov FloerAnalysis FloerAnalysis.GenusDetection
  FurtherProofs.DInvariant.FloerAnalysis.GenusDetection

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.GradingAgreement

open _root_.FloerTheory.GradingAgreement

open FurtherProofs.DInvariant

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ}

/-- An entry of the matrix of intersection numbers. -/
theorem intersectionMatrix_apply (a b : Fin d → Circle → S) (i j : Fin d) :
    intersectionMatrix a b i j = algebraicIntersection (a i) (b j) :=
  rfl

/-- Disjoint circles have intersection number zero. -/
theorem algebraicIntersection_of_disjoint {γ γ' : Circle → S}
    (h : Disjoint (range γ) (range γ')) : algebraicIntersection γ γ' = 0 :=
  finsum_mem_of_eqOn_zero fun p (hp : γ p.1 = γ' p.2) =>
    absurd ⟨p.2, hp.symm⟩ (disjoint_left.1 h (mem_range_self p.1))

/-- Transversality of two systems does not depend on their order. -/
theorem isTransversePair_comm {a b : Fin d → Circle → S} (h : IsTransversePair a b) :
    IsTransversePair b a := fun i j s t e => by
  have h' := h j i t s e.symm
  rw [Reflection.crossingSign_swap]
  simpa using h'

/-- A crossing that has a sign is transverse. -/
theorem im_ne_zero_of_crossingSign {γ γ' : Circle → S} {s t : Circle}
    (h : crossingSign γ γ' s t ≠ 0) : (conj (velocity γ s) * velocity γ' t).im ≠ 0 := fun h0 =>
  h (by simp [crossingSign, h0])

/-- The sign of a transverse crossing is the sign of the two lines. -/
theorem crossingSign_eq_lineSign {γ γ' : Circle → S} {s t : Circle}
    (h : (conj (velocity γ s) * velocity γ' t).im ≠ 0) :
    crossingSign γ γ' s t = (lineSign (velocity γ s) (velocity γ' t) : ℤ) := by
  rw [lineSign_eq, crossingSign]
  rcases lt_or_gt_of_ne h with h' | h'
  · rw [sign_neg h', if_neg (not_lt.2 h'.le)]
    rfl
  · rw [sign_pos h', if_pos h']
    rfl

/-- The intersection number of partners in a dual pair squares to one. -/
theorem IsDualPair.algebraicIntersection_mul_self {a δ : Fin d → Circle → S}
    (h : IsDualPair a δ) (ha : ∀ i, Injective (a i)) (hδ : ∀ i, Injective (δ i)) (i : Fin d) :
    algebraicIntersection (a i) (δ i) * algebraicIntersection (a i) (δ i) = 1 := by
  obtain ⟨p, hp⟩ := h.meet_once i
  obtain ⟨⟨s₀, hs⟩, ⟨t₀, ht⟩⟩ : p ∈ range (a i) ∩ range (δ i) := hp.symm.subset rfl
  have hset : {q : Circle × Circle | a i q.1 = δ i q.2} = {(s₀, t₀)} := by
    ext ⟨s, t⟩
    simp only [mem_ofPred_eq, mem_singleton_iff, Prod.mk.injEq]
    refine ⟨fun e => ?_, fun ⟨e₁, e₂⟩ => by rw [e₁, e₂, hs, ht]⟩
    have hmem : a i s ∈ ({p} : Set S) := hp ▸ ⟨mem_range_self s, ⟨t, e.symm⟩⟩
    rw [mem_singleton_iff] at hmem
    exact ⟨ha i (hmem.trans hs.symm), hδ i (e.symm.trans (hmem.trans ht.symm))⟩
  have him := im_ne_zero_of_crossingSign (h.transverse i i s₀ t₀ (hs.trans ht.symm))
  rw [algebraicIntersection, hset, finsum_mem_singleton, crossingSign_eq_lineSign him,
    ← Units.val_mul, Int.units_mul_self, Units.val_one]

variable [RiemannSurface S]

/-- **Degrees of dual maps.**  A map dual to a circle has along a transverse circle their
intersection number as degree. -/
theorem degree_eq_algebraicIntersection {c γ : Circle → S}
    (hc : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c)
    (hγ : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ γ)
    (hx : ∀ s t, c s = γ t → crossingSign c γ s t ≠ 0) {u : C(S, Circle)} (hu : IsDualMap c u) :
    Circle.degree (u.comp ⟨γ, hγ.isEmbedding.continuous⟩) = algebraicIntersection c γ := by
  classical
  have hf : ∀ {e : Circle → S}, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ e →
      IsCurveFamily fun _ : Fin 1 => e := fun he =>
    Diag.isCurveFamily_of_isSmoothEmbedding (fun _ => he)
      fun i j hij => absurd (Subsingleton.elim i j) hij
  have hci := hc.isEmbedding.injective
  have hfin : {q : Circle × Circle | c q.1 = γ q.2}.Finite :=
    FloerAnalysis.finite_crossings (hf hc) (hf hγ)
      (fun _ _ s t h => im_ne_zero_of_crossingSign (hx s t h)) (0 : Fin 1) (0 : Fin 1)
  set P : Finset Circle := hfin.toFinset.image Prod.snd with hP
  have hmem : ∀ v, γ v ∈ range c ↔ v ∈ P := fun v => by
    simp [hP, eq_comm]
  have hσ : ∀ v ∈ P, c (invFun c (γ v)) = γ v := fun v hv => invFun_eq ((hmem v).2 hv)
  rw [hu.degree_eq ⟨γ, hγ.isEmbedding.continuous⟩ ((hf hγ).contMDiff 0) P
      (fun v => invFun c (γ v)) hmem fun v hv =>
      ⟨hσ v hv, im_ne_zero_of_crossingSign (hx _ _ (hσ v hv))⟩,
    algebraicIntersection, finsum_mem_eq_finite_toFinset_sum _ hfin, hP, Finset.sum_image
      fun p hp q hq e => Prod.ext (hci ((hfin.mem_toFinset.1 hp).trans
        ((congrArg γ e).trans (hfin.mem_toFinset.1 hq).symm))) e]
  refine Finset.sum_congr rfl fun q hq => ?_
  have e : c q.1 = γ q.2 := hfin.mem_toFinset.1 hq
  rw [← e, leftInverse_invFun hci q.1]
  exact (crossingSign_eq_lineSign (im_ne_zero_of_crossingSign (hx _ _ e))).symm

/-- The dual map of a circle of a system has degree zero along every circle of the system. -/
theorem degree_eq_zero_of_isAttachingFamily {a : Fin d → Circle → S} {z : S}
    (ha : IsAttachingFamily a z) {i : Fin d} {u : C(S, Circle)} (hu : IsDualMap (a i) u)
    (k : Fin d) : Circle.degree (u.comp ⟨a k, (ha.1 k).isEmbedding.continuous⟩) = 0 := by
  rcases eq_or_ne k i with rfl | hne
  · exact hu.degree_self _
  · exact hu.degree_of_disjoint _ (ha.2.1 hne)

variable [CompactSpace S]

/-- **The Lagrangian pair.**  The intersection numbers of a system with the first system of a dual
pair, times the signs of the pair, and those with the second form a Lagrangian pair. -/
theorem IsDualPair.isLagrangianPair {a δ b η : Fin d → Circle → S} {z w : S}
    (hS : _root_.Surface.IsOfType S d 0 0) (h : IsDualPair a δ) (ha : IsAttachingFamily a z)
    (hδ : IsAttachingFamily δ z) (hb : IsAttachingFamily b w) (hab : IsTransversePair a b)
    (hδb : IsTransversePair δ b) (hη : IsDualPair b η) (hη' : IsAttachingFamily η w) :
    IsLagrangianPair
      (Matrix.diagonal (fun i => algebraicIntersection (a i) (δ i)) * intersectionMatrix a b)
      (intersectionMatrix δ b) := by
  classical
  set ε : Fin d → ℤ := fun i => algebraicIntersection (a i) (δ i) with hε
  have hε2 : ∀ i, ε i * ε i = 1 := fun i => h.algebraicIntersection_mul_self
    (fun k => (ha.1 k).isEmbedding.injective) (fun k => (hδ.1 k).isEmbedding.injective) i
  choose ua hua using fun i => exists_isDualMap (ha.1 i)
  choose ud hud using fun i => exists_isDualMap (hδ.1 i)
  choose ub hub using fun i => exists_isDualMap (hb.1 i)
  choose n m hnm using fun j => h.exists_degree_eq_sum hS ha hδ
    ⟨b j, (hb.1 j).isEmbedding.continuous⟩
  have hua' : ∀ l k, Circle.degree ((ua l).comp ⟨δ k, (hδ.1 k).isEmbedding.continuous⟩) =
      if k = l then ε l else 0 := fun l k => by
    rw [degree_eq_algebraicIntersection (ha.1 l) (hδ.1 k) (h.transverse l k) (hua l)]
    split_ifs with e
    · rw [e]
    · exact algebraicIntersection_of_disjoint (h.disjoint l k (Ne.symm e))
  have hud' : ∀ l k, Circle.degree ((ud l).comp ⟨a k, (ha.1 k).isEmbedding.continuous⟩) =
      if k = l then -ε l else 0 := fun l k => by
    rw [degree_eq_algebraicIntersection (hδ.1 l) (ha.1 k) (h.symm.transverse l k) (hud l),
      algebraicIntersection_swap (a k) (δ l)]
    split_ifs with e
    · rw [e]
    · rw [algebraicIntersection_of_disjoint (h.disjoint k l e), neg_zero]
  -- the coefficients are intersection numbers
  have hm : ∀ j l, m j l = ε l * intersectionMatrix a b l j := fun j l => by
    have e := hnm j (ua l)
    simp only [degree_eq_zero_of_isAttachingFamily ha (hua l), hua', mul_zero, mul_ite,
      Finset.sum_const_zero, zero_add, Finset.sum_ite_eq', Finset.mem_univ, if_true] at e
    rw [intersectionMatrix_apply,
      ← degree_eq_algebraicIntersection (ha.1 l) (hb.1 j) (hab l j) (hua l), e]
    linear_combination -(m j l) * hε2 l
  have hn : ∀ j l, n j l = -(ε l * intersectionMatrix δ b l j) := fun j l => by
    have e := hnm j (ud l)
    simp only [degree_eq_zero_of_isAttachingFamily hδ (hud l), hud', mul_zero, mul_ite,
      Finset.sum_const_zero, add_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true] at e
    rw [intersectionMatrix_apply,
      ← degree_eq_algebraicIntersection (hδ.1 l) (hb.1 j) (hδb l j) (hud l), e]
    linear_combination -(n j l) * hε2 l
  refine ⟨Matrix.IsSymm.ext fun i j => ?_, fun v hP hQ => funext fun l => ?_⟩
  · have e := hnm i (ub j)
    simp only [degree_eq_zero_of_isAttachingFamily hb (hub j),
      degree_eq_algebraicIntersection (hb.1 j) (ha.1 _) (isTransversePair_comm hab j _) (hub j),
      degree_eq_algebraicIntersection (hb.1 j) (hδ.1 _) (isTransversePair_comm hδb j _) (hub j),
      algebraicIntersection_swap (a _) (b j), algebraicIntersection_swap (δ _) (b j),
      ← intersectionMatrix_apply, hm, hn] at e
    rw [Matrix.mul_apply, Matrix.mul_apply]
    simp only [Matrix.transpose_apply, Matrix.diagonal_mul]
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib, e, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  · obtain ⟨x, hx, -⟩ := hη.exists_dual_classes hb hη'
    obtain ⟨u, hu⟩ := cls_surjective (x l)
    have hb' : ∀ j, Circle.degree (u.comp ⟨b j, (hb.1 j).isEmbedding.continuous⟩) =
        if j = l then 1 else 0 := fun j => by rw [← hx j l, ← hu, degree_cls]
    have hPv : ∀ k, ∑ j, ε k * intersectionMatrix a b k j * v j = 0 := fun k => by
      have := congrFun hP k
      simpa [Matrix.mulVec, dotProduct, Matrix.diagonal_mul] using this
    have hQv : ∀ k, ∑ j, intersectionMatrix δ b k j * v j = 0 := fun k => by
      have := congrFun hQ k
      simpa [Matrix.mulVec, dotProduct] using this
    calc v l = ∑ j, v j * Circle.degree (u.comp ⟨b j, (hb.1 j).isEmbedding.continuous⟩) := by
          simp [hb']
      _ = ∑ k, -ε k * (∑ j, intersectionMatrix δ b k j * v j) *
            Circle.degree (u.comp ⟨a k, (ha.1 k).isEmbedding.continuous⟩) +
          ∑ k, (∑ j, ε k * intersectionMatrix a b k j * v j) *
            Circle.degree (u.comp ⟨δ k, (hδ.1 k).isEmbedding.continuous⟩) := by
          simp only [hnm _ u, hm, hn, mul_add, Finset.sum_add_distrib, Finset.mul_sum,
            Finset.sum_mul]
          rw [Finset.sum_comm]
          congr 1
          · exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring
          · rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring
      _ = 0 := by
          simp only [hPv, hQv, mul_zero, zero_mul, Finset.sum_const_zero, add_zero]

end FurtherProofs.DInvariant.FloerTheory.GradingAgreement

end
