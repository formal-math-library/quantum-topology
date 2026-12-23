/-
Dots on the discs in the cables of the great circle.
-/
import Canon.Lemmas.Lasagna.DiagramRenamed
import Canon.Lemmas.FurtherNotions.Models.CabledUnknot.CableKernel
import Canon.Lemmas.FurtherNotions.Models.CabledUnknot.CollarDots
import Canon.Lemmas.FurtherNotions.Models.CabledUnknot.DiscCollar
import Canon.Lemmas.FurtherNotions.Models.CabledUnknot.DottedNest
import Canon.Lemmas.FurtherNotions.Models.Twist.Neck.Composite
import Canon.Models.StatementNotions.Shapes.StrandDot

/-!
# Dots on discs

The product of the maps of dots on the strands of a cable of the great circle does not kill the
value of the discs that the strands bound.

## Main results

* `FurtherNotions.exists_dottedDiscs`: the discs with dots on the strands of a set.
* `FurtherNotions.exists_discs`: their class is not killed by all dots.
-/

open scoped Manifold ContDiff Topology DirectSum
open Metric Set Filter
open Lasagna
open Knot.SphereTube (tube)

noncomputable section

namespace Lasagna

attribute [local instance] optionOrder

/-- The map of a dot on a strand is that of a dotted cylinder. -/
theorem Theory.exists_strandDot_eq_dotMap {R : Type} [CommRing R] {N m : ℕ} (A : Theory.{0} R N)
    {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m} (T : Knot.Tube L)
    {k : (Fin m → ℕ) × (Fin m → ℕ)} (a : Strand k) {p : ℤ × ℤ} (x : A.space roundUnknot p) :
    ∃ (C : Diagram (fun _ : Unit => cable T k) (cable T k))
      (F : Diagram (fun b : Option Unit => b.elim roundUnknot fun _ => cable T k) (cable T k)),
      (∀ y, (C.ball ()).toFun y = (1 / 2 : ℝ) • y) ∧
      C.surface.carrier = (cable T k).cone (1 / 2) ∧ C.IsDottedOn F ∧
      (∃ s t : ℝ, 0 < s ∧
        (F.ball none).toFun 0 = s • (T a.1 (t, a.point) : EuclideanSpace ℝ (Fin 4))) ∧
      A.strandDot T a x = A.dotMap F x := by
  obtain ⟨C, hb, hS, h, ⟨s, hs, t, h0⟩, -⟩ := (Shape.exists_strandDotting T a).choose_spec
  refine ⟨C, _, hb, ?_, h, ⟨s, t, by linarith [hs.1], h0⟩, rfl⟩
  rw [hS.carrier_eq, Shape.carrier_strands]
  ext y
  constructor
  · rintro ⟨b, t, s, hs, rfl⟩
    have hd : b.direction * (b.direction * t) = t := by
      rcases b.direction_eq with h | h <;> rw [h] <;> ring
    refine ⟨T b.1 (t, b.point), (mem_cable_carrier_iff _ _).2 ⟨b, b.direction * t, ?_⟩, s, hs, rfl⟩
    rw [strandCurve, hd]
  · rintro ⟨q, hq, s, hs, rfl⟩
    obtain ⟨b, t, rfl⟩ := (mem_cable_carrier_iff _ _).1 hq
    exact ⟨b, b.direction * t, s, hs, rfl⟩

end Lasagna

namespace FurtherNotions

attribute [local instance] optionOrder

variable {k : Type} [Field k] {A : Theory.{0} k 2}
  {x : A.space roundUnknot (0, ((2 : ℕ) : ℤ) - 1)} {c : (Fin 1 → ℕ) × (Fin 1 → ℕ)}

/-- **Dotted discs**, whose dots lie on the strands of a finite set, and the rest of the spheres. -/
theorem exists_dottedDiscs (hI : A.IgnoresFraming (cable (tube 0) c))
    {W : Diagram (fun e : Empty => e.elim) (cable (tube 0) c)}
    {O : Diagram (fun i : Option Empty => i.elim (cable (tube 0) c) fun e => e.elim)
      emptySphereLink}
    {N : Diagram (Sum.elim (fun e : Empty => e.elim) fun e : Empty => e.elim) emptySphereLink}
    (hins : IsInsertion W O.ball O.surface N.ball N.surface) {r : Strand c → ℝ}
    (hr : ∀ a, 0 < r a)
    (hO : ∀ a z, (O.ball none).toFun (discMap (z, Strand.point a)) ∈ roundSphere (r a))
    (hW : W.surface.carrier = discSet c) (hWn : W.surface.normal = discNormal c)
    {P : Finset (Strand c) → Module.End k (⨁ d, A.space (cable (tube 0) c) d)} (hP0 : P ∅ = 1)
    (hP : ∀ a s, a ∉ s → P (insert a s) = A.strandDot (tube 0) a x * P s) (s : Finset (Strand c)) :
    ∃ (ι : Type) (_ : Fintype ι) (_ : LinearOrder ι) (L : ι → SphereLink) (d : ι → ℤ × ℤ)
      (v : ∀ i, A.space (L i) (d i)) (e : ι → Strand c) (D : Diagram L (cable (tube 0) c))
      (G : Diagram (Sum.elim L fun e : Empty => e.elim) emptySphereLink),
      (∀ i, L i = roundUnknot ∧ d i = (0, ((2 : ℕ) : ℤ) - 1) ∧ HEq (v i) x) ∧
      Function.Injective e ∧ range e = s ∧
      IsInsertion D O.ball O.surface G.ball G.surface ∧
      D.surface.carrier = discSet c \ ⋃ i, (D.ball i).toFun '' Metric.ball 0 1 ∧
      D.surface.normal =
        {v ∈ discNormal c | v.proj ∉ ⋃ i, (D.ball i).toFun '' Metric.ball 0 1} ∧
      (∀ i, (D.ball i).image ∩ discSet c = (D.ball i).toFun '' flatDisc) ∧
      (∀ i, ∀ y ∈ (D.ball i).image, 2 / 3 * r (e i) < ‖(O.ball none).toFun y‖ ∧
        ‖(O.ball none).toFun y‖ < 2 * r (e i)) ∧
      DirectSum.of (fun q => A.space (cable (tube 0) c) q) (D.surface.degree 2 d)
          (A.evaluate D d v) =
        P s (DirectSum.of (fun q => A.space (cable (tube 0) c) q)
          (W.surface.degree 2 fun e : Empty => e.elim)
          (A.evaluate W (fun e : Empty => e.elim) fun e => e.elim)) := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨Empty, inferInstance, inferInstance, fun e => e.elim, fun e => e.elim, fun e => e.elim,
      fun e => e.elim, W, N, fun e => e.elim, fun e => e.elim,
      by rw [Finset.coe_empty]; exact range_eq_empty _, hins, by simp [hW], by simp [hWn],
      fun e => e.elim, fun e => e.elim, by rw [hP0, Module.End.one_apply]⟩
  | insert a s ha ih =>
    obtain ⟨ι, _, _, L, d, v, e, D, G, hL, he, hes, hG, hD, hDn, hDi, hDb, hval⟩ := ih
    -- the free collar
    obtain ⟨ρ', hρ', hbρ'⟩ := exists_lt_subset_ball
      (isClosed_iUnion_of_finite fun i => (D.ball i).isCompact_image.isClosed)
      (iUnion_subset fun i => D.image_subset' i)
    obtain ⟨ρ, hρ2, hρ1, hρb⟩ : ∃ ρ : ℝ, 1 / 2 ≤ ρ ∧ ρ < 1 ∧
        ∀ i, (D.ball i).image ⊆ Metric.ball 0 ρ :=
      ⟨max ρ' (1 / 2), le_max_right _ _, max_lt hρ' (by norm_num), fun i =>
        (subset_iUnion _ i).trans (hbρ'.trans (ball_subset_ball (le_max_left _ _)))⟩
    have hfree : ∀ y : EuclideanSpace ℝ (Fin 4), ρ ≤ ‖y‖ →
        y ∉ ⋃ i, (D.ball i).toFun '' Metric.ball 0 1 := fun y hy h => by
      obtain ⟨i, hi⟩ := mem_iUnion.1 h
      exact hy.not_gt (mem_ball_zero_iff.1 (hρb i (image_mono ball_subset_closedBall hi)))
    have hnorm : ∀ (p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) {t : ℝ}, ρ ≤ t →
        ‖t • (p : EuclideanSpace ℝ (Fin 4))‖ = t := fun p t ht => by
      rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg (by linarith)]
    obtain ⟨C, F₀, hCb, hCc, hF₀, ⟨σ, θ, hσ, h0⟩, hdot⟩ :=
      A.exists_strandDot_eq_dotMap (tube 0) a x
    have hpa := norm_point_lt_one a
    have hpos := hr a
    have hopen : IsOpen (Metric.ball (0 : EuclideanSpace ℝ (Fin 4)) 1 ∩ (O.ball none).toFun ⁻¹'
        {y | 2 / 3 * r a < ‖y‖ ∧ ‖y‖ < 2 * r a}) :=
      ContinuousOn.isOpen_inter_preimage (fun y hy => ((O.ball none).mdifferentiableAt_toFun
        (ball_subset_closedBall hy)).continuousAt.continuousWithinAt) isOpen_ball
        ((isOpen_lt continuous_const continuous_norm).inter
          (isOpen_lt continuous_norm continuous_const))
    obtain ⟨F, hF, hFO, hFval⟩ := StatementNotions.exists_collarDot hI (D := D) (ρ := ρ)
      ⟨by linarith, hρ1⟩ hρb (fun p t ht => by
        rw [hD, Set.mem_sdiff, smul_mem_discSet_iff ⟨hρ2.trans ht.1, ht.2⟩,
          and_iff_left (hfree _ (by rw [hnorm p ht.1]; exact ht.1))])
      (fun v hv => by
        rw [hDn]
        exact ⟨smul_mem_discNormal ⟨hρ2, hρ1.le⟩ hv, hfree _ (by rw [hnorm _ le_rfl])⟩)
      (s := 1 / 2) ⟨by norm_num, by norm_num⟩ (fun p _ => hCb p) hCc hF₀
      (q := tube 0 a.1 (θ, a.point)) ((mem_cable_carrier_iff _ _).2 ⟨a, a.direction * θ, by
        rw [strandCurve, ← mul_assoc, Shape.direction_mul_self, one_mul]⟩) ⟨σ, hσ, h0⟩
      (t := (1 + ρ) / 2) ⟨by linarith, by linarith⟩ hopen ⟨mem_ball_zero_iff.2 (by
        rw [hnorm _ (by linarith)]
        linarith), by
          have h := hO a ((((1 + ρ) / 2 : ℝ) : ℂ) * Complex.exp (θ * Complex.I))
          rw [discMap_polar hpa.le (by linarith)] at h
          have h' : ‖(O.ball none).toFun (((1 + ρ) / 2 : ℝ) • (tube 0 a.1 (θ, a.point) :
            EuclideanSpace ℝ (Fin 4)))‖ = r a := h.1
          constructor <;> linarith⟩
    have hFi : ∀ i, (F.ball (some i)).toFun '' Metric.ball 0 1 =
        (D.ball i).toFun '' Metric.ball 0 1 := fun i =>
      image_congr fun y hy => hF.ball_eq i (ball_subset_closedBall hy)
    have hFim : ∀ i, (F.ball (some i)).image = (D.ball i).image := fun i =>
      image_congr fun y hy => hF.ball_eq i hy
    have hFfl : ∀ i, (F.ball (some i)).toFun '' flatDisc = (D.ball i).toFun '' flatDisc :=
      fun i => image_congr fun y hy => hF.ball_eq i (mem_closedBall_zero_iff.2 hy.1)
    have hFu : (⋃ b, (F.ball b).toFun '' Metric.ball 0 1) =
        (F.ball none).toFun '' Metric.ball 0 1 ∪ ⋃ i, (D.ball i).toFun '' Metric.ball 0 1 := by
      rw [iUnion_option]
      simp only [hFi]
    obtain ⟨-, G', -, -, -, -, hG'⟩ := Diagram.exists_insertion_dotted_inner hG hF
    refine ⟨Option ι, inferInstance, optionOrder ι, _, fun b => b.elim (0, ((2 : ℕ) : ℤ) - 1) d,
      fun b => match b with
        | none => x
        | some i => v i, fun b => b.elim a e, F, G', ?_, ?_, ?_, hG', ?_, ?_, ?_, ?_, ?_⟩
    · rintro (_ | i)
      exacts [⟨rfl, rfl, HEq.rfl⟩, hL i]
    · have hne : ∀ i, e i ≠ a := fun i h => ha (Finset.mem_coe.1 (hes ▸ ⟨i, h⟩))
      rintro (_ | i) (_ | j) h
      exacts [rfl, (hne j h.symm).elim, (hne i h).elim, congrArg some (he h)]
    · rw [Finset.coe_insert, ← hes]
      ext b
      simp [Option.exists, eq_comm]
    · rw [hF.carrier, hD, hFu, Set.sdiff_sdiff, union_comm]
    · rw [hF.normal, hDn, hFu]
      ext v
      simp only [mem_ofPred_eq, mem_union, not_or]
      tauto
    · rintro (_ | i)
      · rw [← hF.inter, hD]
        refine subset_antisymm (fun y hy => ⟨hy.1, hy.2, fun h => ?_⟩) fun y hy => ⟨hy.1, hy.2.1⟩
        obtain ⟨i, hi⟩ := mem_iUnion.1 h
        exact disjoint_left.1 (F.disjoint' (Option.some_ne_none i).symm) hy.1
          (hFim i ▸ image_mono ball_subset_closedBall hi)
      · rw [hFim, hFfl]
        exact hDi i
    · rintro (_ | i) y hy
      · exact (hFO hy).2
      · exact hDb i y (hFim i ▸ hy)
    · rw [hP a s ha, Module.End.mul_apply, ← hval, hdot]
      exact hFval Even.zero x d v

/-- **The discs are not killed by all dots.** -/
theorem exists_discs (hA : A.HasUnlinkValues) (hx : A.IsDot x)
    (c : (Fin 1 → ℕ) × (Fin 1 → ℕ)) :
    ∃ W : Diagram (fun e : Empty => e.elim) (cable (tube 0) c),
      W.surface.carrier = discSet c ∧ W.surface.normal = discNormal c ∧
      ∀ P : Finset (Strand c) → Module.End k (⨁ d, A.space (cable (tube 0) c) d), P ∅ = 1 →
        (∀ a s, a ∉ s → P (insert a s) = A.strandDot (tube 0) a x * P s) →
        P Finset.univ (DirectSum.of (fun q => A.space (cable (tube 0) c) q)
          (W.surface.degree 2 fun e : Empty => e.elim)
          (A.evaluate W (fun e : Empty => e.elim) fun e => e.elim)) ≠ 0 := by
  obtain ⟨r, W, O, N, hins, hr, hsep, hN, hO, hW, hWn⟩ := exists_discCut c
  refine ⟨W, hW, hWn, fun P hP0 hP h => ?_⟩
  obtain ⟨ι, _, _, L, d, v, e, D, G, hL, he, hes, hG, hD, hDn, hDi, hDb, hval⟩ :=
    exists_dottedDiscs (ignoresFraming_cable hA c rfl) hins (fun a => (hr a).1) hO hW hWn hP0 hP
      Finset.univ
  let := sumOrder ι Empty
  obtain ⟨G', hGb, hGS, hGv⟩ := A.exists_renamed G (Equiv.sumEmpty ι Empty).symm
    (L' := fun _ => roundUnknot) fun i => (hL i).1.symm
  have h1 := A.feed_value D O G hG d (fun e : Empty => e.elim) fun i => match i with
    | .inl i => v i
    | .inr e => e.elim
  rw [hval, h, map_zero] at h1
  have h2 := hGv (Sum.elim d fun e : Empty => e.elim) (fun i => match i with
    | .inl i => v i
    | .inr e => e.elim) (fun _ => (0, ((2 : ℕ) : ℤ) - 1)) (fun _ => x) (fun i => (hL i).2.1.symm)
    (fun i => (hL i).2.2.symm) fun i j _ _ => by simp
  have hball : ∀ i, ∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1,
      (G'.ball i).toFun p = (O.ball none).toFun ((D.ball i).toFun p) := fun i p hp => by
    rw [hGb]
    exact hG.1 i p hp
  have hinj := (O.ball none).injOn_closedBall_euclidean
  have hDim : ∀ i, (D.ball i).image ⊆ Metric.ball 0 1 := D.image_subset'
  have hOb : ∀ z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 4)) 1,
      (O.ball none).toFun z ∉ O.surface.carrier := fun z hz h => by
    obtain ⟨p, -, hp⟩ := (O.inter_image' none).subset
      ⟨h, mem_image_of_mem _ (ball_subset_closedBall hz)⟩
    have e : (p : EuclideanSpace ℝ (Fin 4)) = z :=
      hinj (sphere_subset_closedBall p.2) (ball_subset_closedBall hz) hp
    rw [← e, mem_ball_zero_iff, norm_eq_of_mem_sphere] at hz
    exact lt_irrefl _ hz
  have hsph : ∀ z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 4)) 1, ∀ a,
      (O.ball none).toFun z ∈ roundSphere (r a) → z ∈ discSet c := fun z hz a h => by
    have h' : (O.ball none).toFun z ∈ N.surface.carrier := hN ▸ mem_iUnion.2 ⟨a, h⟩
    rw [hins.2.2.1] at h'
    obtain ⟨w, hw, e⟩ := h'.resolve_left (hOb z hz)
    rw [hinj (W.carrier_subset' hw) (ball_subset_closedBall hz) e, hW] at hw
    exact hw
  refine hA.unitClass_ne_zero ?_
  rw [← evaluate_dottedNest hx G' (r := fun i => r (e i)) (fun i => hr _) (fun i j h =>
    (hsep _ _ h).imp_left fun h => he h) ?_ ?_ ?_, h2, h1]
  · rintro i _ ⟨p, hp, rfl⟩
    rw [hball i p hp]
    exact hDb i _ (mem_image_of_mem _ hp)
  · intro i
    apply subset_antisymm
    · rintro _ ⟨⟨p, hp, rfl⟩, h⟩
      rw [hball i p hp] at h
      obtain ⟨q, hq, e⟩ := (hDi i).subset ⟨mem_image_of_mem _ hp, hsph _ (hDim i
        (mem_image_of_mem _ hp)) _ h⟩
      exact ⟨q, hq, by rw [hball i p hp, hball i q (mem_closedBall_zero_iff.2 hq.1), e]⟩
    · rintro _ ⟨p, hp, rfl⟩
      have hp' := mem_closedBall_zero_iff.2 hp.1
      refine ⟨mem_image_of_mem _ hp', ?_⟩
      obtain ⟨a, z, -, hz⟩ := ((hDi i).superset (mem_image_of_mem _ hp)).2
      have h := hDb i _ (mem_image_of_mem _ hp')
      have ha := hO a z
      rw [hz, ha.1] at h
      obtain rfl : a = e i := by
        have h0 := (hr a).1
        have h0' := (hr (e i)).1
        rcases le_total (r a) (r (e i)) with h' | h'
        · exact (hsep _ _ h').resolve_right fun h3 => by linarith
        · exact ((hsep _ _ h').resolve_right fun h3 => by linarith).symm
      rw [hball i p hp', hz]
      exact ha
  · have hbb : ∀ i, (G'.ball i).toFun '' Metric.ball 0 1 =
        (O.ball none).toFun '' ((D.ball i).toFun '' Metric.ball 0 1) := fun i => by
      rw [image_image]
      exact image_congr fun p hp => hball i p (ball_subset_closedBall hp)
    have hsur : Function.Surjective e := fun a => by
      rw [← mem_range, hes]
      exact Finset.mem_univ a
    simp only [hbb]
    rw [hGS, hG.2.2.1, hsur.iUnion_comp fun a => roundSphere (r a), ← hN, hins.2.2.1, hD, hW,
      ← image_iUnion, Set.union_sdiff_distrib]
    have hsub : (⋃ i, (D.ball i).toFun '' Metric.ball 0 1) ⊆ Metric.ball 0 1 :=
      iUnion_subset fun i => (image_mono ball_subset_closedBall).trans (hDim i)
    ext y
    constructor
    · rintro (h | ⟨z, ⟨hz, hzt⟩, rfl⟩)
      · refine .inl ⟨h, ?_⟩
        rintro ⟨z, hz, rfl⟩
        exact hOb z (hsub hz) h
      · refine .inr ⟨mem_image_of_mem _ hz, ?_⟩
        rintro ⟨w, hw, e⟩
        exact hzt (hinj (ball_subset_closedBall (hsub hw)) (W.carrier_subset' (hW ▸ hz)) e ▸ hw)
    · rintro (h | ⟨⟨z, hz, rfl⟩, h⟩)
      exacts [.inl h.1, .inr ⟨z, ⟨hz, fun hzt => h (mem_image_of_mem _ hzt)⟩, rfl⟩]

end FurtherNotions

end
