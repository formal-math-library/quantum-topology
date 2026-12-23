import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Unimodular
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Winding.Proofs.ReadingShift
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.GradingAgreement.Proofs.Intersection
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.TorsionNonvanishing.Proofs.SlideCircle

/-!
# Changes of basis of a system by slides

The slide of one attaching circle over another adds the second winding functional to the first
with either sign, and reversing a circle changes its sign.  These generate the unimodular
matrices, so every unimodular change of the winding functionals of a system is made by isotopies
and slides off the basepoint.  In particular the intersection matrix with a second system can be
given a kernel spanned by some coordinate vectors, with these columns zero (Ozsváth and Szabó,
*Holomorphic disks and three-manifold invariants: properties and applications*, Section 10).

## Main results

* `FurtherProofs.DInvariant.FloerTheory.TorsionNonvanishing.exists_reverse`: the reversal of one
  circle.
* `FurtherProofs.DInvariant.FloerTheory.TorsionNonvanishing.exists_unimodular_family`: the change of
  basis.
* `FurtherProofs.DInvariant.FloerTheory.TorsionNonvanishing.exists_adaptedSystem`: the adapted
  system. -/

open Set Function Matrix

open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.TorsionNonvanishing

open _root_.FloerTheory.TorsionNonvanishing

open HeegaardFloer HeegaardFloer.CurveFamily _root_.FloerAnalysis
  _root_.FloerAnalysis.GenusDetection FurtherProofs.DInvariant.FloerAnalysis.GenusDetection
  _root_.FloerTheory.GradingAgreement FurtherProofs.DInvariant.FloerTheory.GradingAgreement

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {g : ℕ}
  {b : Fin g → Circle → S} {z : S}

/-- An attaching family off `z` is a system off `z`. -/
theorem isSystem_of_isAttachingFamily (hb : IsAttachingFamily b z) : MOV.IsSystem {z} b :=
  ⟨hb.1, hb.2.1, fun i => disjoint_singleton_right.2 fun hi =>
    hb.2.2.2 (mem_iUnion.2 ⟨i, hi⟩), hb.2.2.1⟩

/-- **Reversal.**  A circle of a system run backwards is joined to it and has the opposite
winding functional. -/
theorem exists_reverse (hb : IsAttachingFamily b z) (m : Fin g) :
    ∃ (c : Circle → S) (hc : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c),
      IsAttachingFamily (update b m c) z ∧ MOV.SystemsJoined {z} b (update b m c) ∧
      ∀ u : C(S, Circle), Circle.degree (u.comp ⟨c, hc.isEmbedding.continuous⟩) =
        -Circle.degree (u.comp ⟨b m, (hb.1 m).isEmbedding.continuous⟩) := by
  let φ := AbsoluteGrading.circleReversal
  have hc := (hb.1 m).comp_diffeomorph φ
  refine ⟨b m ∘ φ, hc, ?_⟩
  have hr : ∀ i, range (update b m (b m ∘ φ) i) = range (b i) := fun i => by
    rcases eq_or_ne i m with rfl | h
    · rw [update_self, (show Surjective φ from φ.surjective).range_comp]
    · rw [update_of_ne h]
  have hset : Manifold3.circleSet (update b m (b m ∘ φ)) = Manifold3.circleSet b :=
    iUnion_congr hr
  have hb' : IsAttachingFamily (update b m (b m ∘ φ)) z := by
    refine ⟨fun i => ?_, fun i j hij => ?_, hset ▸ hb.2.2.1, hset ▸ hb.2.2.2⟩
    · rcases eq_or_ne i m with rfl | h
      · rwa [update_self]
      · rw [update_of_ne h]; exact hb.1 i
    · simp only [Function.onFun, Function.comp_apply, hr]
      exact hb.2.1 hij
  refine ⟨hb', .single ⟨isSystem_of_isAttachingFamily hb, isSystem_of_isAttachingFamily hb',
    .inl ((isSystem_of_isAttachingFamily hb).isSmoothCircleIsotopy
      (congrArg range (funext hr)))⟩, fun u => ?_⟩
  rw [show u.comp ⟨b m ∘ φ, hc.isEmbedding.continuous⟩ =
      (u.comp ⟨b m, (hb.1 m).isEmbedding.continuous⟩).comp ⟨fun w : Circle => w⁻¹,
        continuous_inv⟩ from ContinuousMap.ext fun _ => rfl,
    Circle.degree_comp, show Circle.degree (⟨fun w : Circle => w⁻¹, continuous_inv⟩ :
      C(Circle, Circle)) = -1 from ?_]
  · ring
  · rw [← Circle.degree_zpow (-1)]
    exact congrArg Circle.degree (ContinuousMap.ext fun w => (zpow_neg_one w).symm)

variable [CompactSpace S]

/-- **Change of basis.**  For a unimodular matrix `U` a system is joined by isotopies and slides
off the basepoint to one whose winding functionals are `U` applied to those of the system. -/
theorem exists_unimodular_family (hS : _root_.Surface.IsOfType S g 0 0)
    (hb : IsAttachingFamily b z) {U : Matrix (Fin g) (Fin g) ℤ} (hU : IsUnit U.det) :
    ∃ (b' : Fin g → Circle → S) (hb' : IsAttachingFamily b' z), MOV.SystemsJoined {z} b b' ∧
      ∀ i (u : C(S, Circle)),
        Circle.degree (u.comp ⟨b' i, (hb'.1 i).isEmbedding.continuous⟩) =
          ∑ j, U i j * Circle.degree (u.comp ⟨b j, (hb.1 j).isEmbedding.continuous⟩) := by
  classical
  let G : Submonoid (Matrix (Fin g) (Fin g) ℤ) :=
    { carrier := {U | ∀ (b : Fin g → Circle → S) (hb : IsAttachingFamily b z),
        ∃ (b' : Fin g → Circle → S) (hb' : IsAttachingFamily b' z),
          MOV.SystemsJoined {z} b b' ∧ ∀ i (u : C(S, Circle)),
            Circle.degree (u.comp ⟨b' i, (hb'.1 i).isEmbedding.continuous⟩) =
              ∑ j, U i j * Circle.degree (u.comp ⟨b j, (hb.1 j).isEmbedding.continuous⟩)}
      one_mem' := fun b hb => ⟨b, hb, .refl _ _, fun i u => by simp [Matrix.one_apply]⟩
      mul_mem' := fun {U V} hU hV b hb => by
        obtain ⟨b', hb', hj, hd⟩ := hV b hb
        obtain ⟨b'', hb'', hj', hd'⟩ := hU b' hb'
        refine ⟨b'', hb'', hj.trans hj', fun i u => ?_⟩
        simp only [hd', hd, Finset.mul_sum, Matrix.mul_apply, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring }
  have hupd : ∀ (b : Fin g → Circle → S) (hb : IsAttachingFamily b z) (m : Fin g)
      (V : Matrix (Fin g) (Fin g) ℤ) (c : Circle → S)
      (hc : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c),
      IsAttachingFamily (update b m c) z → MOV.SystemsJoined {z} b (update b m c) →
      (∀ i, i ≠ m → ∀ j, V i j = if i = j then 1 else 0) →
      (∀ u : C(S, Circle), Circle.degree (u.comp ⟨c, hc.isEmbedding.continuous⟩) =
        ∑ j, V m j * Circle.degree (u.comp ⟨b j, (hb.1 j).isEmbedding.continuous⟩)) →
      ∃ (b' : Fin g → Circle → S) (hb' : IsAttachingFamily b' z),
        MOV.SystemsJoined {z} b b' ∧ ∀ i (u : C(S, Circle)),
          Circle.degree (u.comp ⟨b' i, (hb'.1 i).isEmbedding.continuous⟩) =
            ∑ j, V i j * Circle.degree (u.comp ⟨b j, (hb.1 j).isEmbedding.continuous⟩) := by
    intro b hb m V c hc h hj hV hd
    refine ⟨_, h, hj, fun i u => ?_⟩
    rcases eq_or_ne i m with rfl | hi
    · simp only [update_self]
      exact hd u
    · simp [update_of_ne hi, hV i hi]
  have hsign : ∀ m : Fin g, signChange m ∈ G := fun m b hb => by
    obtain ⟨c, hc, h, hj, hd⟩ := exists_reverse hb m
    refine hupd b hb m _ c hc h hj (fun i hi j => ?_) fun u => ?_
    · simp [signChange, Matrix.diagonal_apply, hi]
    · simp [signChange, Matrix.diagonal_apply, hd]
  have hone : ∀ m o : Fin g, m ≠ o → ∀ s : ℤ, s * s = 1 → transvection m o s ∈ G := by
    intro m o hmo s hs b hb
    obtain ⟨c, hc, t, ht, h, hstep, hd⟩ := exists_slide hS hb hmo hs
    have hrow : ∀ u : C(S, Circle), ∑ j, transvection m o s m j *
        Circle.degree (u.comp ⟨b j, (hb.1 j).isEmbedding.continuous⟩) =
          Circle.degree (u.comp ⟨b m, (hb.1 m).isEmbedding.continuous⟩) +
            s * Circle.degree (u.comp ⟨b o, (hb.1 o).isEmbedding.continuous⟩) := fun u => by
      simp [transvection, Matrix.one_apply, Matrix.single_apply, add_mul, Finset.sum_add_distrib]
    have hoff : ∀ i, i ≠ m → ∀ j, transvection m o s i j = if i = j then 1 else 0 :=
      fun i hi j => by simp [transvection, Matrix.one_apply, hi.symm]
    rcases mul_self_eq_one_iff.1 ht with rfl | rfl
    · refine hupd b hb m _ c hc h (.single hstep) hoff fun u => ?_
      rw [hrow, hd, one_mul]
    · obtain ⟨c', hc', h', hj', hd'⟩ := exists_reverse h m
      rw [update_idem] at h' hj'
      refine hupd b hb m _ c' hc' h'
        ((MOV.SystemsJoined.trans (.single hstep) hj')) hoff fun u => ?_
      rw [hrow, hd']
      simp only [update_self, hd]
      ring
  have htrans : ∀ m o : Fin g, m ≠ o → ∀ c : ℤ, transvection m o c ∈ G := by
    intro m o hmo c
    induction c using Int.induction_on with
    | zero => simp
    | succ n ih =>
      rw [← transvection_mul_transvection_same _ _ hmo (n : ℤ) 1]
      exact G.mul_mem ih (hone m o hmo 1 rfl)
    | pred n ih =>
      rw [show -(n : ℤ) - 1 = -(n : ℤ) + -1 by ring,
        ← transvection_mul_transvection_same _ _ hmo]
      exact G.mul_mem ih (hone m o hmo (-1) rfl)
  exact mem_of_isUnit_det htrans hsign hU b hb

/-- **The adapted system.**  A system is joined off the basepoint to a system transverse to a
given one whose matrix of intersection numbers with it has zero columns at some `k` circles and
a kernel spanned by these coordinates. -/
theorem exists_adaptedSystem (hS : _root_.Surface.IsOfType S g 0 0) {a : Fin g → Circle → S}
    (ha : IsAttachingFamily a z) (hb : IsAttachingFamily b z) :
    ∃ (k : ℕ) (idx : Fin k ↪ Fin g) (b' : Fin g → Circle → S), IsAttachingFamily b' z ∧
      MOV.SystemsJoined {z} b b' ∧ IsTransversePair a b' ∧
      (∀ i p, intersectionMatrix a b' i (idx p) = 0) ∧
      ∀ v, intersectionMatrix a b' *ᵥ v = 0 → ∀ j, j ∉ range idx → v j = 0 := by
  classical
  have := hS.connectedSpace
  choose u hu using fun i => exists_isDualMap (ha.1 i)
  set M : Matrix (Fin g) (Fin g) ℤ := Matrix.of fun i j =>
    Circle.degree ((u i).comp ⟨b j, (hb.1 j).isEmbedding.continuous⟩) with hM
  obtain ⟨U, k, hU, hk, hcol, hker⟩ := exists_adapted M
  obtain ⟨b₁, hb₁, hj, hd⟩ := exists_unimodular_family hS hb hU
  obtain ⟨b', e, hemb, hdis, hoff, hiso, htr, hec, he0, -, he1⟩ :=
    MOV.exists_transverse_translate hb₁.1 hb₁.2.1 (K := {z}) isClosed_singleton
      (fun i => disjoint_singleton_right.2 fun hi => hb₁.2.2.2 (mem_iUnion.2 ⟨i, hi⟩))
      (b := a) fun i => (ha.1 i).contMDiff
  have hset : e 1 '' Manifold3.circleSet b₁ = Manifold3.circleSet b' := by
    simp only [Manifold3.circleSet, image_iUnion, he1]
  have hb' : IsAttachingFamily b' z := by
    refine ⟨hemb, hdis, ?_, fun h => ?_⟩
    · rw [← hset, ← (e 1).image_compl]
      exact hb₁.2.2.1.image _ (e 1).continuous.continuousOn
    · obtain ⟨i, hi⟩ := mem_iUnion.1 h
      exact disjoint_singleton_right.1 (hoff i) hi
  have hab : IsTransversePair a b' := fun i j s t h => by
    have h1 := htr j i t s h.symm
    intro h0
    refine h1 ?_
    rw [FloerAnalysis.crossingSign] at h0
    rcases lt_trichotomy ((starRingEnd ℂ) (velocity (a i) s) * velocity (b' j) t).im 0 with
      hlt | heq | hgt
    · exact absurd h0 (by rw [sign_neg hlt]; decide)
    · simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im] at heq ⊢
      linarith
    · exact absurd h0 (by rw [sign_pos hgt]; decide)
  have hs : ∀ j, ∃ s : ℤ, s * s = 1 ∧ ∀ w : C(S, Circle),
      Circle.degree (w.comp ⟨b' j, (hemb j).isEmbedding.continuous⟩) =
        s * Circle.degree (w.comp ⟨b₁ j, (hb₁.1 j).isEmbedding.continuous⟩) := fun j => by
    let γ : C(Circle, S) := ⟨b₁ j, (hb₁.1 j).isEmbedding.continuous⟩
    let δ : C(Circle, S) := (e 1 : C(S, S)).comp γ
    obtain ⟨s, hs, h⟩ := exists_sign_degree_comp (γ := δ)
      (δ := ⟨b' j, (hemb j).isEmbedding.continuous⟩)
      ((e 1).injective.comp (hb₁.1 j).isEmbedding.injective) (hemb j).isEmbedding.injective
      ((he1 j).symm.trans (range_comp _ _).symm)
    refine ⟨s, hs, fun w => (h w).trans (congrArg (s * ·) (Circle.degree_eq_of_homotopic ?_))⟩
    exact ContinuousMap.Homotopic.comp (.refl w) ⟨ContinuousMap.Homotopy.symm
      ⟨⟨fun p => e p.1 (γ p.2),
          hec.comp (continuous_fst.prodMk (γ.continuous.comp continuous_snd))⟩,
        fun v => he0 _, fun v => rfl⟩⟩
  choose s hs hsd using hs
  have hmat : ∀ i j, intersectionMatrix a b' i j = (M * Uᵀ) i j * s j := fun i j => by
    rw [intersectionMatrix_apply,
      ← degree_eq_algebraicIntersection (ha.1 i) (hemb j) (hab i j) (hu i), hsd, hd,
      Matrix.mul_apply, mul_comm]
    exact congrArg (· * s j) (Finset.sum_congr rfl fun l _ => by simp [hM, mul_comm])
  refine ⟨k, Fin.castLEEmb hk, b', hb', hj.tail ⟨isSystem_of_isAttachingFamily hb₁,
    isSystem_of_isAttachingFamily hb', .inl hiso⟩, hab, fun i p => ?_, fun v hv j hjk => ?_⟩
  · rw [hmat, hcol i _ p.isLt, zero_mul]
  · have h0 : (M * Uᵀ) *ᵥ (fun l => s l * v l) = 0 := funext fun i => by
      have h := congrFun hv i
      simp only [Matrix.mulVec, dotProduct, hmat, mul_assoc] at h ⊢
      exact h
    have hj' : k ≤ (j : ℕ) := not_lt.1 fun h => hjk ⟨⟨j, h⟩, Fin.ext rfl⟩
    have h := hker _ h0 j hj'
    calc v j = s j * (s j * v j) := by rw [← mul_assoc, hs, one_mul]
      _ = 0 := by rw [h, mul_zero]

end FurtherProofs.DInvariant.FloerTheory.TorsionNonvanishing
