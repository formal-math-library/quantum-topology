/-
Any change of basis of a system by slides, and the adapted system.
-/
import Canon.Lemmas.FloerTheory.GradingAgreement.Proofs.Intersection
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Proofs.SlideCircle
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Unimodular
import Canon.Lemmas.FloerAnalysis.HS.PairData
import Canon.Lemmas.FloerAnalysis.MOV.GeneralPosition
import Canon.Lemmas.Manifold.ConnectedSum.BallChart

/-!
# Changes of basis of a system by slides

The slide of one attaching circle over another adds the second winding functional to the first
with either sign, up to the sign of the new circle.  These generate the unimodular matrices up to
signs, so every unimodular change of the winding functionals of a system is made by isotopies
and slides off the basepoint.  In particular the intersection matrix with a second system can be
given a kernel spanned by some coordinate vectors, with these columns zero (Ozsváth and Szabó,
*Holomorphic disks and three-manifold invariants: properties and applications*, Section 10).

Some circles of the system may be kept, and the others slid off a closed set that does not separate
the surface cut along the system.

## Main definitions

* `FloerTheory.TorsionNonvanishing.IsSlid`: some circles of a system are slid off a set.

## Main results

* `FloerTheory.TorsionNonvanishing.exists_isSlid`: the change of basis.
* `FloerTheory.TorsionNonvanishing.exists_isSlid_transverse`: the same in general position.
* `FloerTheory.TorsionNonvanishing.exists_transverse_unimodular`: the same for all circles.
* `FloerTheory.TorsionNonvanishing.exists_adaptedSystem`: the adapted system.
-/

open Set Function Matrix
open scoped Manifold ContDiff

noncomputable section

namespace FloerTheory.TorsionNonvanishing

open HeegaardFloer FloerAnalysis FloerAnalysis.GenusDetection
  FloerTheory.GradingAgreement
open Manifold3 (circleSet)

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {g n : ℕ}
  {b c c' : Fin g → Circle → S} {z : S} {e : Fin n ↪ Fin g} {T : Set S}

/-- The system `c` is *slid* from `b` off `T`: the circles numbered by `e` are joined to those of
`b` by isotopies and slides off `T`, and the others are the same. -/
structure IsSlid (T : Set S) (z : S) (e : Fin n ↪ Fin g) (b c : Fin g → Circle → S) : Prop where
  /-- It is a system. -/
  isAttachingFamily : IsAttachingFamily c z
  /-- The circles that move are off the set. -/
  disjoint : ∀ i, Disjoint (range (c (e i))) T
  /-- The other circles are the same. -/
  eq : ∀ j ∉ range e, c j = b j
  /-- The systems are joined off the basepoint. -/
  joined : MOV.SystemsJoined {z} b c
  /-- The circles that move are joined off the set. -/
  joined_comp : MOV.SystemsJoined T (b ∘ e) (c ∘ e)

/-- Some circles of an attaching family, off a set, are a system off the set. -/
theorem isSystem_comp (hb : IsAttachingFamily b z) (hT : ∀ i, Disjoint (range (b (e i))) T) :
    MOV.IsSystem T (b ∘ e) := by
  refine ⟨fun i => hb.1 _, fun i j hij => hb.2.1 (e.injective.ne hij), hT, ?_⟩
  have hd := dense_compl_iUnion_range (Diag.isCurveFamily_of_isSmoothEmbedding hb.1 hb.2.1)
  exact hb.2.2.1.subset_closure (compl_subset_compl.2 (iUnion_subset fun i =>
    subset_iUnion (fun j => range (b j)) (e i))) fun x _ => hd x

/-- One more isotopy or slide. -/
theorem IsSlid.tail (h : IsSlid T z e b c) (hc' : IsAttachingFamily c' z)
    (hT : ∀ i, Disjoint (range (c' (e i))) T) (he : ∀ j ∉ range e, c' j = c j)
    (h₁ : IsSmoothCircleIsotopy {z} c c' ∨ IsSmoothHandleslide {z} c c')
    (h₂ : IsSmoothCircleIsotopy T (c ∘ e) (c' ∘ e) ∨ IsSmoothHandleslide T (c ∘ e) (c' ∘ e)) :
    IsSlid T z e b c' where
  isAttachingFamily := hc'
  disjoint := hT
  eq j hj := (he j hj).trans (h.eq j hj)
  joined :=
    have hs {d : Fin g → Circle → S} (hd : IsAttachingFamily d z) : MOV.IsSystem {z} d :=
      isSystem_comp (e := .refl _) hd fun i => disjoint_singleton_right.2 fun hi =>
        hd.2.2.2 (mem_iUnion.2 ⟨i, hi⟩)
    h.joined.tail ⟨hs h.1, hs hc', h₁⟩
  joined_comp := h.joined_comp.tail ⟨isSystem_comp h.1 h.2, isSystem_comp hc' hT, h₂⟩

variable [CompactSpace S]

/-- **Change of basis.**  For a unimodular matrix `U` some circles of a system are slid off a closed
set, which does not separate the surface cut along such systems, to circles whose winding
functionals are, up to signs, `U` applied to the old ones. -/
theorem exists_isSlid (hS : _root_.Surface.IsOfType S g 0 0) (hb : IsAttachingFamily b z)
    (hT : IsClosed T) (hzT : z ∈ T) (hbT : ∀ i, Disjoint (range (b (e i))) T)
    (hTc : ∀ c, IsSlid T z e b c → IsPreconnected (circleSet c ∪ T)ᶜ)
    {U : Matrix (Fin n) (Fin n) ℤ} (hU : IsUnit U.det) :
    ∃ (c : Fin g → Circle → S) (hc : IsSlid T z e b c) (s : Fin n → ℤ), (∀ i, s i * s i = 1) ∧
      ∀ i (u : C(S, Circle)),
        Circle.degree (u.comp ⟨c (e i), (hc.1.1 _).isEmbedding.continuous⟩) =
          s i * ∑ j, U i j * Circle.degree (u.comp ⟨b (e j), (hb.1 _).isEmbedding.continuous⟩) := by
  classical
  let P (U : Matrix (Fin n) (Fin n) ℤ) : Prop :=
    ∃ (c : Fin g → Circle → S) (hc : IsSlid T z e b c) (s : Fin n → ℤ), (∀ i, s i * s i = 1) ∧
      ∀ i (u : C(S, Circle)),
        Circle.degree (u.comp ⟨c (e i), (hc.1.1 _).isEmbedding.continuous⟩) =
          s i * ∑ j, U i j * Circle.degree (u.comp ⟨b (e j), (hb.1 _).isEmbedding.continuous⟩)
  let G : Submonoid (Matrix (Fin n) (Fin n) ℤ) :=
    { carrier := {U | ∀ W, P W → P (U * W)}
      one_mem' := fun W hW => by rwa [one_mul]
      mul_mem' := fun hU hV W hW => by rw [mul_assoc]; exact hU _ (hV _ hW) }
  have hsign (m : Fin n) : signChange m ∈ G := by
    rintro W ⟨c, hc, s, hs, hd⟩
    refine ⟨c, hc, update s m (-s m), fun i => ?_, fun i u => ?_⟩
    · rcases eq_or_ne i m with rfl | h <;> simp [*]
    · rw [hd]
      rcases eq_or_ne i m with rfl | h <;> simp [signChange_mul_apply, *]
  have hone (m o : Fin n) (hmo : m ≠ o) (σ : ℤ) (hσ : σ * σ = 1) : transvection m o σ ∈ G := by
    rintro W ⟨c, hc, s, hs, hd⟩
    obtain ⟨c₁, hc₁, t, ht, h, hdT, hstep, hd₁⟩ := exists_slide hS hc.1 (e.injective.ne hmo)
      (s := σ * s m * s o) (by
        calc σ * s m * s o * (σ * s m * s o) = σ * σ * (s m * s m) * (s o * s o) := by ring
          _ = 1 := by rw [hσ, hs, hs, one_mul, one_mul]) hT hzT (hc.2 m) (hc.2 o) (hTc c hc)
    have hne {i : Fin n} (hi : i ≠ m) : update c (e m) c₁ (e i) = c (e i) :=
      update_of_ne (e.injective.ne hi) _ _
    refine ⟨_, hc.tail h (fun i => ?_) (fun j hj => update_of_ne (fun h => hj ⟨m, h.symm⟩) _ _)
      (.inr ?_) (.inr (hstep n e ⟨m, rfl⟩ ⟨o, rfl⟩)), update s m (t * s m), fun i => ?_,
      fun i u => ?_⟩
    · rcases eq_or_ne i m with rfl | hi
      · rwa [update_self]
      · rw [hne hi]; exact hc.2 i
    · obtain ⟨σ, i, j, hij, hσ, V, Q, hV, hQV, hQi, hQc, hQd, hQT, hQ⟩ :=
        hstep g (.refl _) ⟨_, rfl⟩ ⟨_, rfl⟩
      exact ⟨σ, i, j, hij, hσ, V, Q, hV, hQV, hQi, hQc, hQd,
        hQT.mono_right (singleton_subset_iff.2 hzT), hQ⟩
    · rcases eq_or_ne i m with rfl | hi
      · rw [update_self, mul_mul_mul_comm, ht, hs, one_mul]
      · rw [update_of_ne hi, hs]
    · rcases eq_or_ne i m with rfl | hi
      · simp only [update_self, hd₁, hd, transvection_mul_apply_same, add_mul,
          Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
        linear_combination t * σ * s i *
          (∑ j, W o j * Circle.degree (u.comp ⟨b (e j), (hb.1 _).isEmbedding.continuous⟩)) * hs o
      · simp only [hne hi, update_of_ne hi, hd, transvection_mul_apply_of_ne _ _ _ _ hi]
  have htrans (m o : Fin n) (hmo : m ≠ o) (k : ℤ) : transvection m o k ∈ G := by
    induction k using Int.induction_on with
    | zero => simp
    | succ k ih =>
      rw [← transvection_mul_transvection_same _ _ hmo (k : ℤ) 1]
      exact G.mul_mem ih (hone m o hmo 1 rfl)
    | pred k ih =>
      rw [show -(k : ℤ) - 1 = -(k : ℤ) + -1 by ring,
        ← transvection_mul_transvection_same _ _ hmo]
      exact G.mul_mem ih (hone m o hmo (-1) rfl)
  have h1 : P 1 := ⟨b, ⟨hb, hbT, fun _ _ => rfl, .refl _ _, .refl _ _⟩, 1, by simp, by
    simp [Matrix.one_apply]⟩
  exact (mul_one U).subst (mem_of_isUnit_det htrans hsign hU 1 h1)

/-- **Change of basis in general position.**  The circles which are slid may be taken transverse to
given circles. -/
theorem exists_isSlid_transverse (hS : _root_.Surface.IsOfType S g 0 0) {a : Fin g → Circle → S}
    (ha : ∀ i, ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (a i)) (hb : IsAttachingFamily b z)
    (hab : ∀ i, ∀ j ∉ range e, ∀ s t, a i s = b j t → crossingSign (a i) (b j) s t ≠ 0)
    (hT : IsClosed T) (hzT : z ∈ T) (hbT : ∀ i, Disjoint (range (b (e i))) T)
    (hTc : ∀ c, IsSlid T z e b c → IsPreconnected (circleSet c ∪ T)ᶜ)
    {U : Matrix (Fin n) (Fin n) ℤ} (hU : IsUnit U.det) :
    ∃ (c : Fin g → Circle → S) (hc : IsSlid T z e b c) (s : Fin n → ℤ), IsTransversePair a c ∧
      (∀ i, s i * s i = 1) ∧ ∀ i (u : C(S, Circle)),
        Circle.degree (u.comp ⟨c (e i), (hc.1.1 _).isEmbedding.continuous⟩) =
          s i * ∑ j, U i j * Circle.degree (u.comp ⟨b (e j), (hb.1 _).isEmbedding.continuous⟩) := by
  obtain ⟨b₁, h₁, s₁, hs₁, hd₁⟩ := exists_isSlid hS hb hT hzT hbT hTc hU
  set K : Set S := T ∪ ⋃ j : ((range e)ᶜ : Set (Fin g)), range (b₁ j) with hK
  have hKc : IsClosed K := hT.union (isClosed_iUnion_of_finite fun j =>
    (isCompact_range (h₁.1.1 _).isEmbedding.continuous).isClosed)
  obtain ⟨d, f, hemb, hdis, hoff, ⟨F, hF, hF0, hF1, hFt⟩, htr, hfc, hf0, hfK, hf1⟩ :=
    MOV.exists_transverse_translate (c := b₁ ∘ e) (fun i => h₁.1.1 _)
      (fun i j hij => h₁.1.2.1 (e.injective.ne hij)) hKc (fun i => disjoint_union_right.2
        ⟨h₁.2 i, disjoint_iUnion_right.2 fun j => h₁.1.2.1 fun h => j.2 ⟨i, h⟩⟩) ha
  set c : Fin g → Circle → S := extend e d b₁ with hcdef
  have hce (i : Fin n) : c (e i) = d i := e.injective.extend_apply _ _ i
  have hcn {j : Fin g} (hj : j ∉ range e) : c j = b₁ j := extend_apply' _ _ _ hj
  have hcase (j : Fin g) : (∃ i, e i = j) ∨ j ∉ range e := em _
  have hjK {j : Fin g} (hj : j ∉ range e) : range (b₁ j) ⊆ K := fun x hx =>
    .inr (mem_iUnion.2 ⟨⟨j, hj⟩, hx⟩)
  have hr (j : Fin g) : f 1 '' range (b₁ j) = range (c j) := by
    obtain ⟨i, rfl⟩ | hj := hcase j
    · rw [hce]; exact hf1 i
    · rw [hcn hj]
      exact (image_congr fun x hx => hfK 1 x (hjK hj hx)).trans (image_id' _)
  have hset : f 1 '' circleSet b₁ = circleSet c := by
    simp only [circleSet, image_iUnion, hr]
  have hc : IsAttachingFamily c z := by
    refine ⟨fun j => ?_, fun i j hij => ?_, ?_, ?_⟩
    · obtain ⟨i, rfl⟩ | hj := hcase j
      · rw [hce]; exact hemb i
      · rw [hcn hj]; exact h₁.1.1 j
    · simp only [Function.onFun, Function.comp_apply, ← hr]
      exact (disjoint_image_iff (f 1).injective).2 (h₁.1.2.1 hij)
    · rw [← hset, ← (f 1).image_compl]
      exact h₁.1.2.2.1.image _ (f 1).continuous.continuousOn
    · rw [← hset, ← hfK 1 z (.inl hzT), (f 1).injective.mem_set_image]
      exact h₁.1.2.2.2
  -- the isotopy of all circles, which keeps the others
  let F' : Fin g → ℝ × Circle → S := extend e F fun j p => b₁ j p.2
  have hFe (i : Fin n) : F' (e i) = F i := e.injective.extend_apply _ _ i
  have hFn {j : Fin g} (hj : j ∉ range e) : F' j = fun p => b₁ j p.2 := extend_apply' _ _ _ hj
  have hends (t : ℝ) : (range fun j => range fun u => F' j (t, u)) =
      (range fun i => range fun u => F i (t, u)) ∪ (range ∘ b₁) '' (range e)ᶜ := by
    rw [← range_extend e.injective]
    congr 1
    exact funext fun j => apply_extend (fun h : ℝ × Circle → S => range fun u => h (t, u)) _ _ j
  have hiso : IsSmoothCircleIsotopy {z} b₁ c := by
    refine ⟨F', fun j => ?_, ?_, ?_, fun t ht => ⟨fun j => ?_, fun i j hij => ?_⟩⟩
    · obtain ⟨i, rfl⟩ | hj := hcase j
      · rw [hFe]; exact hF i
      · rw [hFn hj]; exact (h₁.1.1 j).contMDiff.comp contMDiff_snd
    · rw [hends, hF0, ← Function.comp_assoc, range_comp _ e, ← image_union, union_compl_self,
        image_univ]
    · rw [hends, hF1, ← range_extend e.injective]
      congr 1
      exact funext fun j => (apply_extend (range (α := S)) _ _ j).symm
    · obtain ⟨i, rfl⟩ | hj := hcase j
      · rw [hFe]
        exact ⟨((hFt t ht).1 i).1, ((hFt t ht).1 i).2.mono_right
          (singleton_subset_iff.2 (.inl hzT))⟩
      · rw [hFn hj]
        exact ⟨h₁.1.1 j, disjoint_singleton_right.2 fun h => h₁.1.2.2.2 (mem_iUnion.2 ⟨j, h⟩)⟩
    · obtain ⟨i, rfl⟩ | hi := hcase i <;> obtain ⟨j, rfl⟩ | hj := hcase j
      · rw [hFe, hFe]; exact (hFt t ht).2 fun h => hij (h ▸ rfl)
      · rw [hFe, hFn hj]; exact ((hFt t ht).1 i).2.mono_right (hjK hj)
      · rw [hFe, hFn hi]; exact (((hFt t ht).1 j).2.mono_right (hjK hi)).symm
      · rw [hFn hi, hFn hj]; exact h₁.1.2.1 hij
  have hced : c ∘ e = d := funext hce
  have hslid : IsSlid T z e b c := h₁.tail hc
    (fun i => hce i ▸ (hoff i).mono_right subset_union_left) (fun j hj => hcn hj) (.inl hiso)
    (.inl (hced ▸ ⟨F, hF, hF0, hF1, fun t ht => ⟨fun i => ⟨((hFt t ht).1 i).1,
      ((hFt t ht).1 i).2.mono_right subset_union_left⟩, (hFt t ht).2⟩⟩))
  have hac : IsTransversePair a c := fun i j s t h => by
    obtain ⟨l, rfl⟩ | hj := hcase j
    · have h1 := htr l i t s ((hce l ▸ h).symm)
      rw [hce]
      intro h0
      refine h1 ?_
      rw [FloerAnalysis.crossingSign] at h0
      rcases lt_trichotomy ((starRingEnd ℂ) (velocity (a i) s) * velocity (d l) t).im 0 with
        hlt | heq | hgt
      · exact absurd h0 (by rw [sign_neg hlt]; decide)
      · simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im] at heq ⊢
        linarith
      · exact absurd h0 (by rw [sign_pos hgt]; decide)
    · rw [hcn hj, h₁.eq j hj] at h ⊢
      exact hab i j hj s t h
  have hs (i : Fin n) : ∃ s : ℤ, s * s = 1 ∧ ∀ w : C(S, Circle),
      Circle.degree (w.comp ⟨c (e i), (hc.1 _).isEmbedding.continuous⟩) =
        s * Circle.degree (w.comp ⟨b₁ (e i), (h₁.1.1 _).isEmbedding.continuous⟩) := by
    let γ : C(Circle, S) := ⟨b₁ (e i), (h₁.1.1 _).isEmbedding.continuous⟩
    let δ : C(Circle, S) := (f 1 : C(S, S)).comp γ
    obtain ⟨s, hs, h⟩ := exists_sign_degree_comp (γ := δ)
      (δ := ⟨c (e i), (hc.1 _).isEmbedding.continuous⟩)
      ((f 1).injective.comp (h₁.1.1 _).isEmbedding.injective) (hc.1 _).isEmbedding.injective
      ((hr _).symm.trans (range_comp _ _).symm)
    refine ⟨s, hs, fun w => (h w).trans (congrArg (s * ·) (Circle.degree_eq_of_homotopic ?_))⟩
    exact ContinuousMap.Homotopic.comp (.refl w) ⟨ContinuousMap.Homotopy.symm
      ⟨⟨fun p => f p.1 (γ p.2),
          hfc.comp (continuous_fst.prodMk (γ.continuous.comp continuous_snd))⟩,
        fun v => hf0 _, fun v => rfl⟩⟩
  choose s hs hsd using hs
  exact ⟨c, hslid, fun i => s i * s₁ i, hac,
    fun i => by rw [mul_mul_mul_comm, hs, hs₁, one_mul], fun i u => by rw [hsd, hd₁, mul_assoc]⟩

/-- **Change of basis of a system.**  For a unimodular matrix `U` a system is joined off the
basepoint to one transverse to given circles, whose winding functionals are, up to signs, `U`
applied to those of the system. -/
theorem exists_transverse_unimodular (hS : _root_.Surface.IsOfType S g 0 0) {a : Fin g → Circle → S}
    (ha : ∀ i, ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (a i)) (hb : IsAttachingFamily b z)
    {U : Matrix (Fin g) (Fin g) ℤ} (hU : IsUnit U.det) :
    ∃ (b' : Fin g → Circle → S) (hb' : IsAttachingFamily b' z) (s : Fin g → ℤ),
      MOV.SystemsJoined {z} b b' ∧ IsTransversePair a b' ∧ (∀ j, s j * s j = 1) ∧
      ∀ j (u : C(S, Circle)),
        Circle.degree (u.comp ⟨b' j, (hb'.1 j).isEmbedding.continuous⟩) =
          s j * ∑ l, U j l * Circle.degree (u.comp ⟨b l, (hb.1 l).isEmbedding.continuous⟩) := by
  have hTc (c) (hc : IsSlid {z} z (.refl _) b c) : IsPreconnected (circleSet c ∪ {z})ᶜ := by
    rw [compl_union, ← sdiff_eq]
    exact Manifold.isPreconnected_diff_finite (I := 𝓘(ℝ, ℂ)) (by simp)
      (isClosed_iUnion_of_finite fun j =>
        (isCompact_range (hc.1.1 j).isEmbedding.continuous).isClosed).isOpen_compl hc.1.2.2.1
      (fun x _ => BoundarylessManifold.isInteriorPoint) (finite_singleton z)
  obtain ⟨c, hc, s, hac, hs, hd⟩ := exists_isSlid_transverse hS ha hb
    (fun i j hj => absurd ⟨j, rfl⟩ hj) isClosed_singleton rfl
    (fun i => disjoint_singleton_right.2 fun hi => hb.2.2.2 (mem_iUnion.2 ⟨i, hi⟩)) hTc hU
  exact ⟨c, hc.1, s, hc.joined, hac, hs, hd⟩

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
  obtain ⟨b', hb', s, hj, hab, hs, hd⟩ :=
    exists_transverse_unimodular hS (fun i => (ha.1 i).contMDiff) hb hU
  have hmat : ∀ i j, intersectionMatrix a b' i j = (M * Uᵀ) i j * s j := fun i j => by
    rw [intersectionMatrix_apply,
      ← degree_eq_algebraicIntersection (ha.1 i) (hb'.1 j) (hab i j) (hu i), hd,
      Matrix.mul_apply, mul_comm]
    exact congrArg (· * s j) (Finset.sum_congr rfl fun l _ => by simp [hM, mul_comm])
  refine ⟨k, Fin.castLEEmb hk, b', hb', hj, hab, fun i p => ?_, fun v hv j hjk => ?_⟩
  · rw [hmat, hcol i _ p.isLt, zero_mul]
  · have h0 : (M * Uᵀ) *ᵥ (fun l => s l * v l) = 0 := funext fun i => by
      have h := congrFun hv i
      simp only [Matrix.mulVec, dotProduct, hmat, mul_assoc] at h ⊢
      exact h
    have hj' : k ≤ (j : ℕ) := not_lt.1 fun h => hjk ⟨⟨j, h⟩, Fin.ext rfl⟩
    have h := hker _ h0 j hj'
    calc v j = s j * (s j * v j) := by rw [← mul_assoc, hs, one_mul]
      _ = 0 := by rw [h, mul_zero]

end FloerTheory.TorsionNonvanishing
