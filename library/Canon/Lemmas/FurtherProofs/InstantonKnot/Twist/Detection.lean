/-
Cylinder functions whose loops avoid a thin solid torus.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Span.ParallelUnit
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.GaugeLimit
import Canon.Lemmas.Manifold.Orientation.OpensMap
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.ReglueJoined
import Canon.Lemmas.FurtherProofs.InstantonKnot.Existence.FormDetection
import Canon.Lemmas.FurtherProofs.InstantonKnot.Existence.SmallerLift
import Canon.Lemmas.FurtherProofs.InstantonKnot.Twist.Complement
import Canon.Lemmas.FurtherProofs.InstantonKnot.Twist.CutSection

/-!
# Loops off a thin solid torus

A connection without parallel sections has two loops off the core of a solid torus whose holonomies
do not commute.  They avoid a thin solid torus `K` about the core, so the connection is irreducible
off `K`, and the cylinder functions whose loops avoid `K` see all one-forms which are not exact on
some closed set off `K`.

## Main results

* `FurtherProofs.InstantonKnot.isIrreducible_of_not_commute`: irreducibility from two loops.
* `FurtherProofs.InstantonKnot.exists_isCompact_forall_exists_isZeroForm`: loops off a set.
* `FurtherProofs.InstantonKnot.exists_avoids_tube_deriv_eval_ne_zero`: loops off a solid torus.
-/

open scoped Manifold ContDiff Topology Quaternion RealInnerProductSpace
open Set TopologicalSpace InstantonWeb GaugeAnalysis
open InstantonFloer.Admissible (IsTransverseCurve)
open InstantonFloer.Closed (OrientedFrame Form IsIrreducible)
open FarTopology.Excision (ParallelFrame.unit_mul_star)
open FarTopology.InstantonClosed

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- A quaternion that commutes with two which do not commute is real. -/
private theorem eq_coe_re_of_commute {q u v : ℍ[ℝ]} (hu : Commute u q) (hv : Commute v q)
    (h : ¬ Commute u v) : q = (q.re : ℍ[ℝ]) := by
  by_contra hq
  set n : ℍ[ℝ] := ‖q - (q.re : ℍ[ℝ])‖⁻¹ • (q - (q.re : ℍ[ℝ])) with hn
  have hn1 : ‖n‖ = 1 := norm_smul_inv_norm (sub_ne_zero.2 hq)
  have hc : ∀ {u : ℍ[ℝ]}, Commute u q → ∃ a b : ℝ, u = a + b • n := fun {u} hu =>
    ⟨_, _, eq_coe_re_add_inner_smul_of_commute (by simp [hn]) hn1
      ((hu.sub_right (Quaternion.coe_commute _ u).symm).smul_right _)⟩
  obtain ⟨a, b, rfl⟩ := hc hu
  obtain ⟨a', b', rfl⟩ := hc hv
  exact h ((Quaternion.coe_commute _ _).add_left
    ((Quaternion.coe_commute _ _).symm.add_right (((Commute.refl n).smul_left b).smul_right b')))

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} (e : OrientedFrame o)

/-- **A connection is irreducible if the transports round two loops at a point do not commute.** -/
theorem isIrreducible_of_not_commute [PreconnectedSpace M] {A : Form M}
    (hA : InstantonFloer.Closed.IsConnection A) {c c' : ℝ → M} (hc : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ c)
    (hc' : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ c') {s : ℝ} (hs : c s = c 0) (hs' : c' s = c' 0)
    (h0 : c' 0 = c 0) (hne : ¬ Commute (curveTransport e A c s) (curveTransport e A c' s)) :
    IsIrreducible e A := by
  intro h hh heq
  have hd : ∀ a u, e.deriv a h u = h u * A a u - A a u * h u := fun a u => by
    rw [deriv_eq_of_gaugeTransform hh A, heq]
  have hreal := eq_coe_re_of_commute (hs ▸ (parallel_mul_curveTransport e hA hh.1 hd hc s).symm)
    (h0 ▸ hs' ▸ (parallel_mul_curveTransport e hA hh.1 hd hc' s).symm) hne
  have hall : ∀ x, h x = ((h (c 0)).re : ℍ[ℝ]) := fun x => by
    obtain ⟨γ, hγ⟩ := exists_isFlatPath e (c 0) x
    have h1 := parallel_mul_curveTransport e hA hh.1 hd hγ.1 1
    rw [hγ.2.2 1 (by norm_num), hγ.2.1 0 (by norm_num), hreal, ← Quaternion.coe_commutes] at h1
    exact mul_right_cancel₀ (norm_ne_zero_iff.1
      (by rw [norm_curveTransport e hγ.1 hA]; exact one_ne_zero)) h1
  have h1 : |(h (c 0)).re| = 1 := by rw [← Real.norm_eq_abs, ← Quaternion.norm_coe, ← hreal, hh.2]
  rcases (abs_eq zero_le_one).1 h1 with h1 | h1
  · exact Or.inl (funext fun x => by rw [hall, h1]; rfl)
  · exact Or.inr (funext fun x => by rw [hall, h1]; simp)

variable {θ : M → ℂ} {w : Set M} {A : BifoldAtlas 3 (𝓡 3) M (∅ : Set M)} {P : BifoldBundle A}
  {B : FrameOneForm A}

/-- **Irreducibility over a smaller set**: it is enough that two loops in this set at one point have
holonomies which do not commute. -/
theorem isIrreducible_form_restrictLift {U U' : Opens M} [PreconnectedSpace U']
    (hU : (U' : Set M) ⊆ U) {L : SpinLift P U} (σ : LiftFrame L)
    (σ' : LiftFrame (restrictLift L U'.2 hU)) (hB : P.IsConnection B) {c c' : ℝ → U}
    (hc : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ c) (hc' : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ c')
    (hs : c (2 * Real.pi) = c 0) (hs' : c' (2 * Real.pi) = c' 0) (h0 : c' 0 = c 0)
    (hcU : ∀ t, (c t : M) ∈ U') (hcU' : ∀ t, (c' t : M) ∈ U')
    (hne : ¬ Commute (curveTransport (openFrame e U) (σ.form e B) c (2 * Real.pi))
      (curveTransport (openFrame e U) (σ.form e B) c' (2 * Real.pi))) :
    IsIrreducible (openFrame e U') (σ'.form e B) := by
  obtain ⟨p, hp, x, hx, hpx⟩ := (restrictLift L U'.2 hU).exists_piece _ (hcU 0)
  obtain ⟨q, hq, hqp, hqx, hqL⟩ : ∃ q, q = originalPiece U' L p ∧ q.1 = p.1 ∧ x ∈ q.2 ∧
      q ∈ L.pieces := by
    obtain ⟨V, hpV, hV, hpV'⟩ := originalPiece_spec hp
    exact ⟨_, hpV.symm, rfl, (hpV' ▸ hx).1, hV⟩
  have hσ := ParallelFrame.unit_mul_star (σ.norm_eq_one q hqL x hqx)
  have hval : ∀ {u v : U}, u = v → (u : M) = v := congrArg Subtype.val
  -- the transports in the two frames are conjugate
  set a := star (σ.toFun q x) * σ'.toFun p x with ha
  have key : ∀ {c : ℝ → U}, ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ c → c (2 * Real.pi) = c 0 →
      A.chart p.1 x = c 0 → ∀ hcU : ∀ t, (c t : M) ∈ U',
      ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ (fun t => (⟨c t, hcU t⟩ : U')) ∧
        curveTransport (openFrame e U) (σ.form e B) c (2 * Real.pi) =
          a * curveTransport (openFrame e U') (σ'.form e B) (fun t => ⟨c t, hcU t⟩)
            (2 * Real.pi) * star a := fun {c} hc hs h0 hcU => by
    have hcM : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ fun t => (c t : M) := contMDiff_subtype_val.comp hc
    have hc₁ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ (fun t => (⟨c t, hcU t⟩ : U')) :=
      Manifold.contMDiff_opens_iff.2 hcM
    refine ⟨hc₁, ?_⟩
    have h2 := (isSpinHolonomy_iff e σ' hc₁ (Subtype.ext (hval hs)) hp hx h0 hB _).1
      (isSpinHolonomy_restrictLift (by
        rw [← hq]
        exact (isSpinHolonomy_iff e σ hc hs hqL hqx (hqp ▸ h0) hB _).2 rfl))
    calc _ = star (σ.toFun q x) * (σ.toFun q x * curveTransport (openFrame e U)
          (σ.form e B) c (2 * Real.pi) * star (σ.toFun q x)) * σ.toFun q x := by
          simp only [← mul_assoc, hσ.2, one_mul]
          rw [mul_assoc, hσ.2, mul_one]
      _ = _ := by
        rw [h2, ha, star_mul, star_star]
        noncomm_ring
  have ha1 : star a * a = 1 := by
    rw [ha, star_mul, star_star, mul_assoc, ← mul_assoc (σ.toFun q x), hσ.1, one_mul,
      (ParallelFrame.unit_mul_star (σ'.norm_eq_one p hp x hx)).2]
  have hm : ∀ x y : ℍ[ℝ], a * x * star a * (a * y * star a) = a * (x * y) * star a := fun x y => by
    simp only [mul_assoc]
    rw [← mul_assoc (star a) a, ha1, one_mul]
  obtain ⟨h1, h2⟩ := key hc hs hpx hcU
  obtain ⟨h1', h2'⟩ := key hc' hs' (h0 ▸ hpx) hcU'
  refine isIrreducible_of_not_commute (openFrame e U') (isConnection_form e σ' hB) h1 h1'
    (Subtype.ext (hval hs)) (Subtype.ext (hval hs')) (Subtype.ext (hval h0)) fun h => hne ?_
  rw [h2, h2', Commute, SemiconjBy, hm, hm, h.eq]

variable [T2Space M]

/-- Off a curve, a connection without parallel sections has two loops at a point with holonomies
which do not commute. -/
theorem exists_loops_not_commute [ConnectedSpace M] (hw : IsClosed w)
    (hwθ : IsTransverseCurve (𝓡 3) θ w) {L : SpinLift P (offCurve hw)} (σ : LiftFrame L)
    (hB : P.IsConnection B) (hpar : HasNoParallel P B) : ∃ c c' : ℝ → offCurve hw,
      ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ c ∧ ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ c' ∧
      Function.Periodic c (2 * Real.pi) ∧ Function.Periodic c' (2 * Real.pi) ∧ c' 0 = c 0 ∧
      ¬ Commute (curveTransport (openFrame e _) (σ.form e B) c (2 * Real.pi))
        (curveTransport (openFrame e _) (σ.form e B) c' (2 * Real.pi)) := by
  have := preconnectedSpace_offCurve hw hwθ
  obtain ⟨m, hm⟩ := (Official.dense_compl (isClosed_and_isLocallyStraight hwθ).2).nonempty
  have hA := isConnection_form e σ hB
  obtain ⟨c, c', hc, hc', hne⟩ := exists_not_commute (openFrame e (offCurve hw)) hA
    (isIrreducible_form e hw σ hwθ hB hpar) ⟨m, (mem_offCurve hw).2 hm⟩
  obtain ⟨γ, h1, h2, h3, h4⟩ := exists_periodic_eq_flatLoop (openFrame e (offCurve hw)) hc
  obtain ⟨γ', h1', h2', h3', h4'⟩ := exists_periodic_eq_flatLoop (openFrame e (offCurve hw)) hc'
  refine ⟨γ, γ', h1, h1', h2, h2', (h3' 0 (by simp)).trans (h3 0 (by simp)).symm, fun h => hne ?_⟩
  rw [← (h4 _ _ hA hA).1, ← (h4' _ _ hA hA).1]
  exact h.eq

omit [IsManifold (𝓡 3) ∞ M] in
/-- The core of a tube is a closed curve. -/
theorem IsTube.isTransverseCurve_core {τ : Circle × ℂ → M} (hτ : IsTube τ) :
    IsTransverseCurve (𝓡 3) (fun _ => -1) (range fun a : Circle => τ (a, 0)) := by
  have hsm : ContMDiff (𝓡 1) (𝓡 3) ∞ fun a : Circle => τ (a, 0) :=
    hτ.isLocalDiffeomorph.contMDiff.comp (contMDiff_id.prodMk contMDiff_const)
  refine ⟨1, fun _ => ⟨_, hsm⟩, fun _ => (hsm.continuous.isClosedEmbedding fun a a' h =>
    congrArg Prod.fst (hτ.injective h)).isEmbedding, fun k l h => absurd (Subsingleton.elim k l) h,
    (iUnion_const _).symm, fun _ t => ⟨fun h => ?_, fun h => absurd h (by norm_num)⟩⟩
  have hexp : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp t :=
    (contMDiff_circleExp (m := 1)).mdifferentiableAt one_ne_zero
  have h1 := mfderiv_comp t (hτ.isLocalDiffeomorph.contMDiff.mdifferentiableAt (by simp))
    (hexp.prodMk (mdifferentiableAt_const (c := (0 : ℂ))))
  have h2 := ((hτ.isLocalDiffeomorph _).bijective_mfderiv (by simp)).injective
    ((DFunLike.congr_fun h1 (1 : ℝ)).symm.trans (h.trans (map_zero _).symm))
  rw [mfderiv_prodMk hexp mdifferentiableAt_const] at h2
  have h3 : Function.Injective (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp t) :=
    ((Manifold.isLocalDiffeomorph_circleExp (n := ∞) t).bijective_mfderiv (by simp)).injective
  exact one_ne_zero (α := ℝ) (h3 ((congrArg Prod.fst h2).trans (map_zero _).symm))

variable [CompactSpace M] [ConnectedSpace M]

include e in
/-- **Loops off a set see all forms which are not exact** on a closed set off it, if the set does
not meet a certain compact set off a curve. -/
theorem exists_isCompact_forall_exists_isZeroForm {C : Set M}
    (hC : IsTransverseCurve (𝓡 3) θ (w ∪ C)) (L : SpinLift P (univ \ (∅ ∪ w)))
    (hB : P.IsConnection B) (hpar : HasNoParallel P B) : ∃ S, IsCompact S ∧ Disjoint S (w ∪ C) ∧
      ∀ K, IsClosed (w ∪ C ∪ K) → Disjoint S K → IsPreconnected (w ∪ C ∪ K)ᶜ →
        ∀ u, P.IsOneForm u → (∀ D : CylinderDatum A univ w, Avoids D K →
          deriv (fun s : ℝ => D.eval L (B + s • u)) 0 = 0) →
        ∀ K', IsClosed K' → Disjoint K' (w ∪ C ∪ K) → ∃ γ, P.IsZeroForm γ ∧
          ∀ i, ∀ x ∈ A.domain i, A.chart i x ∈ K' → ∀ μ, covDeriv B γ i x μ = u i x μ := by
  have hV := (isClosed_and_isLocallyStraight hC).1
  have hVo : IsOpen (univ \ (∅ ∪ (w ∪ C))) := (offCurve hV).2
  obtain ⟨σ⟩ := nonempty_liftFrame (U := offCurve hV) (smallerLift L hVo)
  obtain ⟨c, c', hc, hc', hs, hs', h0, hne⟩ := exists_loops_not_commute e hV hC σ hB hpar
  have hcM : Continuous fun t => (c t : M) := continuous_subtype_val.comp hc.continuous
  have hcM' : Continuous fun t => (c' t : M) := continuous_subtype_val.comp hc'.continuous
  refine ⟨range (fun t => (c t : M)) ∪ range fun t => (c' t : M),
    ((hs.comp fun m : offCurve hV => (m : M)).compact_of_continuous (by positivity) hcM).union
      ((hs'.comp fun m : offCurve hV => (m : M)).compact_of_continuous (by positivity) hcM'),
    disjoint_left.2 ?_, fun K hU hK hpre u hu hD K' hK' hd => ?_⟩
  · rintro x (⟨t, rfl⟩ | ⟨t, rfl⟩)
    exacts [(mem_offCurve hV).1 (c t).2, (mem_offCurve hV).1 (c' t).2]
  have hUo : IsOpen (univ \ (∅ ∪ (w ∪ C ∪ K))) := (offCurve hU).2
  obtain ⟨σ'⟩ := nonempty_liftFrame (U := offCurve hU) (smallerLift (smallerLift L hVo) hUo)
  have : PreconnectedSpace (offCurve hU) := isPreconnected_iff_preconnectedSpace.1 (by
    rwa [show ((offCurve hU : Opens M) : Set M) = (w ∪ C ∪ K)ᶜ from
      Set.ext fun x => mem_offCurve hU])
  have hmem : ∀ m : offCurve hV, (m : M) ∉ K → (m : M) ∈ offCurve hU := fun m hm =>
    (mem_offCurve hU).2 fun h => h.elim ((mem_offCurve hV).1 m.2) hm
  have hirr := isIrreducible_form_restrictLift e (U := offCurve hV) (U' := offCurve hU) _ σ σ' hB hc
    hc' (by simpa using hs 0) (by simpa using hs' 0) h0
    (fun t => hmem _ (disjoint_left.1 hK (.inl ⟨t, rfl⟩)))
    (fun t => hmem _ (disjoint_left.1 hK (.inr ⟨t, rfl⟩))) hne
  obtain ⟨ξ, hξ, -, hξu⟩ := exists_covDeriv_eq_of_deriv_eval e hU σ' hB hirr hu fun D hDm =>
    (congrArg (deriv · 0) (funext fun s => by
      have h1 := isConnection_line hB hu s
      rw [eval_forgetCurve hVo (forgetCurve D) h1, eval_forgetCurve hUo D h1])).trans
        (hD (forgetCurve (forgetCurve D)) (avoids_forgetCurve hDm))
  exact LiftFrame.exists_isZeroForm e (U := offCurve hU) σ' hB hu hξ hξu hK' fun x hx =>
    (mem_offCurve hU).2 (disjoint_left.1 hd hx)

include e in
/-- **Loops off a thin solid torus see all forms which are not exact on a shell about it.** -/
theorem exists_avoids_tube_deriv_eval_ne_zero {τ : Circle × ℂ → M} {r : ℝ}
    (hw : IsTransverseCurve (𝓡 3) θ w) (hτ : IsTube τ) (hr : 0 < r)
    (hτw : ∀ p, ‖p.2‖ ≤ r → τ p ∉ w) (L : SpinLift P (univ \ (∅ ∪ w))) (hB : P.IsConnection B)
    (hpar : HasNoParallel P B) : ∃ r₀ > 0, ∀ r, 0 < r → r ≤ r₀ → ∀ u, P.IsOneForm u →
      (∀ γ, P.IsZeroForm γ → ∃ i, ∃ x ∈ A.domain i, ∃ p : Circle × ℂ, 2 * r ≤ ‖p.2‖ ∧
        ‖p.2‖ ≤ 3 * r ∧ τ p = A.chart i x ∧ covDeriv B γ i x ≠ u i x) →
      ∃ D : CylinderDatum A univ w, Avoids D (τ '' {p | ‖p.2‖ ≤ r}) ∧
        deriv (fun s : ℝ => D.eval L (B + s • u)) 0 ≠ 0 := by
  have hτc : Continuous τ := hτ.isLocalDiffeomorph.contMDiff.continuous
  have hC := isTransverseCurve_union (isTransverseCurve_neg_one hw) hτ.isTransverseCurve_core
    (disjoint_left.2 fun x hx ⟨a, ha⟩ => hτw (a, 0) (by simpa using hr.le) (by
      rw [show τ (a, 0) = x from ha]
      exact hx))
  obtain ⟨S, hS, hSC, h⟩ := exists_isCompact_forall_exists_isZeroForm e hC L hB hpar
  -- thin solid tori do not meet the compact set
  obtain ⟨r₁, hr₁, hSτ⟩ : ∃ r₁ > 0, ∀ p, ‖p.2‖ < r₁ → τ p ∉ S := by
    obtain ⟨U, V, -, hV, hU, h0, hUV⟩ := generalized_tube_lemma (isCompact_univ (X := Circle))
      (isCompact_singleton (x := (0 : ℂ))) (hS.isClosed.isOpen_compl.preimage hτc) (by
        rintro ⟨a, z⟩ ⟨-, rfl : z = 0⟩
        exact fun h => disjoint_left.1 hSC h (.inr ⟨a, rfl⟩))
    obtain ⟨r₁, hr₁, hr₁V⟩ := Metric.isOpen_iff.1 hV 0 (h0 rfl)
    exact ⟨r₁, hr₁, fun p hp => hUV ⟨hU trivial, hr₁V (by simpa using hp)⟩⟩
  refine ⟨min (r / 3) (r₁ / 2), by positivity, fun r' hr' hr'r u hu hnot => ?_⟩
  by_contra! hD
  have hr'3 : 3 * r' ≤ r := by linarith [hr'r.trans (min_le_left _ _)]
  have hr'1 : r' < r₁ := by linarith [hr'r.trans (min_le_right _ _)]
  have hball : ∀ ρ : ℝ, IsCompact {p : Circle × ℂ | ‖p.2‖ ≤ ρ} := fun ρ => by
    convert (isCompact_univ (X := Circle)).prod (isCompact_closedBall (0 : ℂ) ρ) using 1
    ext p
    simp
  have hCK : w ∪ (range fun a : Circle => τ (a, 0)) ∪ τ '' {p | ‖p.2‖ ≤ r'} =
      w ∪ τ '' {p | ‖p.2‖ ≤ r'} := by
    have h1 : (range fun a : Circle => τ (a, 0)) ⊆ τ '' {p | ‖p.2‖ ≤ r'} := by
      rintro _ ⟨a, rfl⟩
      exact ⟨(a, 0), by simpa using hr'.le, rfl⟩
    rw [union_assoc, union_eq_right.2 h1]
  obtain ⟨γ, hγ, hγu⟩ := h (τ '' {p | ‖p.2‖ ≤ r'}) (hCK ▸ (isClosed_and_isLocallyStraight
    hw).1.union ((hball r').image hτc).isClosed) (disjoint_right.2 (by
      rintro _ ⟨p, hp, rfl⟩
      exact hSτ p (lt_of_le_of_lt hp hr'1)))
    (hCK ▸ isPreconnected_compl_union_tube hw hτ hr' fun p hp => hτw p (by linarith)) u hu hD
    (τ '' {p | 2 * r' ≤ ‖p.2‖ ∧ ‖p.2‖ ≤ 3 * r'})
    (((hball _).inter_left (isClosed_le continuous_const continuous_snd.norm)).image hτc).isClosed
    (hCK ▸ disjoint_left.2 (by
      rintro _ ⟨p, hp, rfl⟩ (h | ⟨q, hq, h⟩)
      · exact hτw p (hp.2.trans hr'3) h
      · rw [hτ.injective h] at hq
        linarith [hp.1, show ‖p.2‖ ≤ r' from hq]))
  obtain ⟨i, x, hx, p, h1, h2, h3, h4⟩ := hnot γ hγ
  exact h4 (funext (hγu i x hx ⟨p, ⟨h1, h2⟩, h3⟩))

end FurtherProofs.InstantonKnot
