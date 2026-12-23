/-
Events of families of links as positive moves.
-/
import Canon.Bridge.Proofs.Knot.Movie.Exist.TrackEvents
import Canon.Lemmas.FloerLinks.MovieDictionary.CyclicThird.Positive
import Canon.Lemmas.FurtherProofs.LasagnaBraid.Proofs.RadialTriangle

/-!
# Events as positive moves

Near an event time of a family of links whose triple points are positive, the track of the family
is, up to isotopy relative to the ends, a positive move in a round disc followed by a family in
general position.  The construction is that of `Knot.IsMovieClosed.exists_holds_track_event`; here
it is stated without a property of cobordisms and keeps the signs of the triangle, whose disc can be
taken as small as one likes.

## Main definitions

* `FloerLinks.CyclicThird.IsMoveFamily`: a family that is one positive move in a disc.
* `FloerLinks.CyclicThird.IsDiscFamily`, `FloerLinks.CyclicThird.IsSmallMove`,
  `FloerLinks.CyclicThird.IsPositiveSlide`: its parts, for a given disc.
* `FloerLinks.CyclicThird.IsCleanAt`: no cusps and no tangencies.

## Main results

* `FloerLinks.CyclicThird.exists_positiveMove`: the move in the round disc of an event.
* `FloerLinks.CyclicThird.exists_track_event`: the track near an event.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter Real
open Knot
open Diagram (PlaneDiagram planeDet SameParam freeze vertProj IsTripleTime)

namespace FloerLinks.CyclicThird

variable {n : ℕ}

/-- The family is one move of the first or second kind, or a positive third move, in a round
disc: it changes the first diagram into the second there, has one singular time, and either
changes the number of crossings or follows every double point. -/
def IsMoveFamily (Φ : ℝ → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (D H : PlaneDiagram n) : Prop :=
  ∃ (c : EuclideanSpace ℝ (Fin 2)) (r t₀ : ℝ), 0 < t₀ ∧ t₀ < 1 ∧
    (∀ t ∈ Icc (0 : ℝ) 1, (∃ E : PlaneDiagram n, E.IsProjectionOf (Φ t)) ↔ t ≠ t₀) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, ∀ i θ,
      (Φ 0 i θ ∉ vertCylinder (Metric.closedBall c r) → Φ t i θ = Φ 0 i θ) ∧
        (Φ 0 i θ ∈ vertCylinder (Metric.closedBall c r) →
          Φ t i θ ∈ vertCylinder (Metric.closedBall c r))) ∧
    ((∃ i a b u v, D.AddsKink H c r i a b u v ∨ H.AddsKink D c r i a b u v) ∨
      (∃ i j a b a' b' p q, D.AddsBigon H c r i j a b a' b' p q ∨
        H.AddsBigon D c r i j a b a' b' p q) ∨
      ∃ i j k a b a' b' a'' b'' x y z x' y' z',
        D.SlidesTriangle H c r i j k a b a' b' a'' b'' x y z x' y' z' ∧
          IsPositiveTriangle D i j k x y z) ∧
    (D.crossingNumber ≠ H.crossingNumber ∨ HasDoublePointPaths Φ)

/-- The family rests off the round disc of radius `r` about `c`. -/
def IsRestingOff (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ)
    (Φ : ℝ → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) : Prop :=
  ∀ t ∈ Icc (0 : ℝ) 1, ∀ i θ,
    (Φ 0 i θ ∉ vertCylinder (Metric.closedBall c r) → Φ t i θ = Φ 0 i θ) ∧
      (Φ 0 i θ ∈ vertCylinder (Metric.closedBall c r) →
        Φ t i θ ∈ vertCylinder (Metric.closedBall c r))

/-- The family changes the first diagram into the second in the round disc of radius `r` about `c`:
it rests elsewhere, has one singular time, and either changes the number of crossings or follows
every double point. -/
def IsDiscFamily (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ)
    (Φ : ℝ → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (D H : PlaneDiagram n) : Prop :=
  (∃ t₀ : ℝ, 0 < t₀ ∧ t₀ < 1 ∧
    ∀ t ∈ Icc (0 : ℝ) 1, (∃ E : PlaneDiagram n, E.IsProjectionOf (Φ t)) ↔ t ≠ t₀) ∧
    IsRestingOff c r Φ ∧ (D.crossingNumber ≠ H.crossingNumber ∨ HasDoublePointPaths Φ)

/-- The diagrams differ by a kink or by a bigon in the disc. -/
def IsSmallMove (D H : PlaneDiagram n) (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ) : Prop :=
  (∃ i a b u v, D.AddsKink H c r i a b u v ∨ H.AddsKink D c r i a b u v) ∨
    ∃ i j a b a' b' p q, D.AddsBigon H c r i j a b a' b' p q ∨ H.AddsBigon D c r i j a b a' b' p q

/-- The diagrams differ by the slide of a positive triangle in the disc. -/
def IsPositiveSlide (D H : PlaneDiagram n) (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ) : Prop :=
  ∃ i j k a b a' b' a'' b'' x y z x' y' z',
    D.SlidesTriangle H c r i j k a b a' b' a'' b'' x y z x' y' z' ∧
      IsPositiveTriangle D i j k x y z

/-- A family in a disc that makes such a move is a move family. -/
theorem IsDiscFamily.isMoveFamily {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ}
    {Φ : ℝ → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    {D H : PlaneDiagram n} (h : IsDiscFamily c r Φ D H)
    (hkind : IsSmallMove D H c r ∨ IsPositiveSlide D H c r) : IsMoveFamily Φ D H :=
  have ⟨⟨t₀, h0, h1, hgen⟩, hdisc, hclean⟩ := h
  ⟨c, r, t₀, h0, h1, hgen, hdisc, or_assoc.1 hkind, hclean⟩

/-- At the time `e` the projections are immersed and all double points are transversal. -/
def IsCleanAt (G : ℝ → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (e : ℝ) : Prop :=
  (∀ l τ, deriv (fun τ => vertProj (G e l τ)) τ ≠ 0) ∧
    ∀ l m τ σ, vertProj (G e l τ) = vertProj (G e m σ) → ¬ SameParam l m τ σ →
      planeDet (deriv (fun τ => vertProj (G e l τ)) τ)
        (deriv (fun τ => vertProj (G e m τ)) σ) ≠ 0

/-- The positive signs of every triple point over `x` of the family at the time `e`, its
branches being taken from the top to the bottom. -/
def IsPositiveAt (G : ℝ → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (e : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∀ i j k s t r, IsTripleTime (fun u i τ => vertProj (G u i τ)) e i j k s t r →
    vertProj (G e i s) = x → G e j t 2 < G e i s 2 → G e k r 2 < G e j t 2 →
    IsPositiveSigns
      (planeDet (deriv (fun τ => vertProj (G e i τ)) s) (deriv (fun τ => vertProj (G e j τ)) t))
      (planeDet (deriv (fun τ => vertProj (G e i τ)) s) (deriv (fun τ => vertProj (G e k τ)) r))
      (planeDet (deriv (fun τ => vertProj (G e j τ)) t) (deriv (fun τ => vertProj (G e k τ)) r))

/-- At an event time whose triple point is positive the diagrams of `F s` and of the hybrid link
differ by a kink, a bigon or the slide of a positive triangle in a round disc; the disc of the
triangle lies in a given one. -/
theorem exists_positiveMove
    (F : ℝ → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (hF : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => F p.1 i p.2) {e : ℝ}
    {x : EuclideanSpace ℝ (Fin 2)}
    (he : Diagram.IsEventTimeAt (fun u i t => vertProj (F u i t)) e x)
    (hpos : IsPositiveAt F e x) {R₁ : ℝ} (hR₁ : 0 < R₁) :
    ∃ ρ₀ > 0, ∀ ρ, 0 < ρ → ρ ≤ ρ₀ → ∀ χ, Diagram.IsBumpAt χ x ρ → ∃ δ > 0, ∀ s t,
      e - δ < s → s < e → e < t → t < e + δ →
      ∀ (G : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
        (D H : PlaneDiagram n),
        (∀ l τ, G l τ = F (s + (t - s) * χ (vertProj (F e l τ))) l τ) →
        D.IsProjectionOf (F s) → H.IsProjectionOf G →
        (∀ l τ, vertProj (F e l τ) ∉ Metric.ball x ρ → (H.IsOver l τ ↔ D.IsOver l τ)) →
        ∃ R, 2 * ρ ≤ R ∧
          (IsSmallMove D H x R ∨ IsCleanAt F e ∧ IsPositiveSlide D H x R ∧ R ≤ R₁) := by
  rcases he with ⟨i, t₀, hc, rfl⟩ | ⟨i, j, s₀, t₀, ht, rfl⟩ | ⟨i, j, k, s₀, t₀, r₀, ht, rfl⟩
  · obtain ⟨ρ₀, hρ₀, h⟩ := hc.exists_addsKink F hF
    refine ⟨ρ₀, hρ₀, fun ρ hρ hρ' χ hχ => ?_⟩
    obtain ⟨δ, hδ, h⟩ := h ρ hρ hρ' χ hχ
    refine ⟨δ, hδ, fun s t h1 h2 h3 h4 G D H hG hD hH hover => ?_⟩
    obtain ⟨R, a, b, u, v, hR, hk⟩ := h s t h1 h2 h3 h4 G D H hG hD hH hover
    exact ⟨R, hR, Or.inl (Or.inl ⟨i, a, b, u, v, hk⟩)⟩
  · -- name the upper branch first
    have hne : F e i s₀ 2 ≠ F e j t₀ 2 := fun heq =>
      ht.not_sameParam ((F e).injective (Diagram.eq_of_vertProj_eq_of_apply_two_eq ht.eq heq))
    obtain ⟨i', j', s', t', ht', hlt, hx⟩ : ∃ i' j' s' t',
        Diagram.IsTangencyTime (fun u i t => vertProj (F u i t)) e i' j' s' t' ∧
          F e j' t' 2 < F e i' s' 2 ∧ vertProj (F e i' s') = vertProj (F e i s₀) := by
      rcases lt_or_gt_of_ne hne with h | h
      exacts [⟨j, i, t₀, s₀, ht.symm, h, ht.eq.symm⟩, ⟨i, j, s₀, t₀, ht, h, rfl⟩]
    obtain ⟨ρ₀, hρ₀, h⟩ := ht'.exists_addsBigon F hF hlt
    rw [hx] at h
    refine ⟨ρ₀, hρ₀, fun ρ hρ hρ' χ hχ => ?_⟩
    obtain ⟨δ, hδ, h⟩ := h ρ hρ hρ' χ hχ
    refine ⟨δ, hδ, fun s t h1 h2 h3 h4 G D H hG hD hH hover => ?_⟩
    obtain ⟨R, a, b, a', b', p, q, hR, hk⟩ := h s t h1 h2 h3 h4 G D H hG hD hH hover
    exact ⟨R, hR, Or.inl (Or.inr ⟨i', j', a, b, a', b', p, q, hk⟩)⟩
  · obtain ⟨i', j', k', s', t', r', ht', h12, h23, hx⟩ := ht.exists_height_lt
    obtain ⟨ρ₀, hρ₀, h⟩ := FurtherProofs.LasagnaBraid.exists_radialTriangle hF ht' h12 h23 hR₁
      one_pos
    have hsigns := hpos i' j' k' s' t' r' ht' hx h12 h23
    rw [hx] at h
    refine ⟨ρ₀, hρ₀, fun ρ hρ hρ' χ hχ => ?_⟩
    obtain ⟨δ, hδ, h⟩ := h ρ hρ hρ' χ hχ
    refine ⟨δ, hδ, fun s t h1 h2 h3 h4 G D H hG hD hH hover => ?_⟩
    obtain ⟨R, a, b, a', b', a'', b'', y, z, w, y', z', w', hR, hRR₁, -, hk, -, g₁, g₂, g₃⟩ :=
      h s t h1 h2 h3 h4 G D H hG hD hH hover
    refine ⟨R, hR, Or.inr ⟨⟨ht.deriv_ne_zero, ht.transversal⟩,
      ⟨i', j', k', a, b, a', b', a'', b'', y, z, w, y', z', w', hk, ?_⟩, hRR₁⟩⟩
    simp only [IsPositiveTriangle, IsPositiveSigns] at hsigns ⊢
    rw [← g₁, ← g₂, ← g₃]
    exact hsigns

/-- Near a positive event time the track of a family of links is a positive move followed by
a family in general position; the disc of a third move lies in a given one. -/
theorem exists_track_event
    (G : ℝ → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (hG : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => G p.1 i p.2) {e : ℝ}
    {x : EuclideanSpace ℝ (Fin 2)}
    (he : Diagram.IsEventTimeAt (fun u i τ => vertProj (G u i τ)) e x)
    (hpos : IsPositiveAt G e x) {R₁ : ℝ} (hR₁ : 0 < R₁) :
    ∃ δ > 0, ∀ s t, e - δ < s → s < e → e < t → t < e + δ →
      (∀ u ∈ Icc s t, u ≠ e → ∃ D : PlaneDiagram n, D.IsProjectionOf (G u)) →
      ∀ h : IsIsotopyPath (G s) (G t) fun w => G (s + (t - s) * smoothStep (1 / 3) (2 / 3) w),
        ∃ (M : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
          (Ψ₁ Ψ₂ : ℝ → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
          (h₁ : IsIsotopyPath (G s) M Ψ₁) (h₂ : IsIsotopyPath M (G t) Ψ₂) (D H : PlaneDiagram n)
          (r : ℝ), D.IsProjectionOf (G s) ∧ H.IsProjectionOf M ∧ IsDiscFamily x r Ψ₁ D H ∧
            (IsSmallMove D H x r ∨ IsCleanAt G e ∧ IsPositiveSlide D H x r ∧ r ≤ R₁) ∧
            (∀ w, ∃ E : PlaneDiagram n, E.IsProjectionOf (Ψ₂ w)) ∧
            (LinkCobordism.track _ h).IsotopicB
              ((LinkCobordism.track Ψ₁ h₁).stack (LinkCobordism.track Ψ₂ h₂)) := by
  set c : ℝ → Fin n → ℝ → EuclideanSpace ℝ (Fin 2) := fun u i τ => vertProj (G u i τ)
  have hper : ∀ u i, Function.Periodic (G u i) (2 * π) := fun u i => (G u).periodic i
  have hcper : ∀ i, Function.Periodic (c e i) (2 * π) := fun i τ =>
    congrArg vertProj (hper e i τ)
  have hcont : ∀ i, Continuous (G e i) := fun i => ((G e).contDiff i).continuous
  obtain ⟨ρ₁, hρ₁, hmove⟩ := exists_positiveMove G hG he hpos hR₁
  obtain ⟨ρ₂, hρ₂, hhyb⟩ := Diagram.exists_hybrid_numberedIsotopic G hG he
  have hρ : 0 < min ρ₁ ρ₂ := lt_min hρ₁ hρ₂
  set ρ := min ρ₁ ρ₂
  obtain ⟨χ, hχ⟩ := Diagram.exists_isBumpAt x hρ
  obtain ⟨δ₁, hδ₁, hmove⟩ := hmove ρ hρ (min_le_left _ _) χ hχ
  obtain ⟨δ₂, hδ₂, hhyb⟩ := hhyb ρ hρ (min_le_right _ _) χ hχ
  have hχ1 : ∀ y ∈ Metric.ball x (ρ / 2), χ y = 1 := fun y hy =>
    hχ.eq_one y (Metric.ball_subset_closedBall hy)
  have hfam := (Diagram.eventually_freeze_injective (F := fun u i => G u i) (e := e) hG hper
    hχ.contDiff (fun i τ => (G e).deriv_ne_zero i τ) fun i j σ τ h => (G e).injective h).and
    (Diagram.eventually_freeze (F := fun u i => G u i) (e := e) hG hper (half_pos hρ)
      hχ.contDiff hχ1 (he.isGenericOn hcper))
  have hclose : ∀ᶠ u in 𝓝 e, ∀ i τ, dist (c u i τ) (c e i τ) < ρ :=
    eventually_all.2 fun i => Reidemeister.eventually_forall_dist_lt two_pi_pos
      (h := fun z : ℝ × ℝ => c z.1 i z.2)
      ((Diagram.vertProjL.contDiff.comp (hG i)).continuous)
      (fun u τ => congrArg vertProj (hper u i τ)) e hρ
  obtain ⟨δ₃, hδ₃, hfam⟩ := Metric.eventually_nhds_iff.1 hfam
  obtain ⟨δ₄, hδ₄, hclose⟩ := Metric.eventually_nhds_iff.1 hclose
  set cf : Fin n → (ℝ × ℝ × ℝ) × ℝ → EuclideanSpace ℝ (Fin 2) := fun i z =>
    vertProj (freeze (fun u i => G u i) e χ i z)
  obtain ⟨δ₅, hδ₅, hdouble⟩ : ∃ δ₅ > 0, ((∀ l τ, deriv (c e l) τ ≠ 0) ∧
      ∀ l m τ σ, c e l τ = c e m σ → ¬ Diagram.SameParam l m τ σ →
        Diagram.planeDet (deriv (c e l) τ) (deriv (c e m) σ) ≠ 0) →
      ∀ a ∈ Metric.ball ((e, e, 0) : ℝ × ℝ × ℝ) δ₅, ∀ i j σ τ, cf i (a, σ) = cf j (a, τ) →
        ¬ Diagram.SameParam i j σ τ → ∃ U V : ℝ × ℝ × ℝ → ℝ,
          ContinuousOn U (Metric.ball (e, e, 0) δ₅) ∧ ContinuousOn V (Metric.ball (e, e, 0) δ₅) ∧
            U a = σ ∧ V a = τ ∧ ∀ a' ∈ Metric.ball ((e, e, 0) : ℝ × ℝ × ℝ) δ₅,
              cf i (a', U a') = cf j (a', V a') ∧ ¬ Diagram.SameParam i j (U a') (V a') := by
    by_cases hcl : (∀ l τ, deriv (c e l) τ ≠ 0) ∧
      ∀ l m τ σ, c e l τ = c e m σ → ¬ Diagram.SameParam l m τ σ →
        Diagram.planeDet (deriv (c e l) τ) (deriv (c e m) σ) ≠ 0
    swap
    · exact ⟨1, one_pos, fun h => absurd h hcl⟩
    have hbase : ∀ i, (fun z => cf i ((e, e, 0), z)) = c e i := fun i => funext fun z =>
      congrArg vertProj (Diagram.freeze_diag i 0 z)
    obtain ⟨N, hN, hpath⟩ := Reidemeister.exists_nhds_forall_doublePoint_path (h := cf)
      (a₀ := (e, e, 0)) two_pi_pos
      (fun i => (Diagram.vertProjL.contDiff.comp (Diagram.contDiff_freeze hG hχ.contDiff i)).of_le
        (by simp))
      (fun i a τ => congrArg vertProj (Diagram.periodic_freeze hper i a τ))
      (fun i τ => by rw [hbase]; exact hcl.1 i τ)
      (fun i j σ τ he hne => by
        rw [hbase, hbase]
        exact hcl.2 i j σ τ ((congrFun (hbase i) σ).symm.trans (he.trans (congrFun (hbase j) τ)))
          hne)
    obtain ⟨δ₅, hδ₅, hsub⟩ := Metric.mem_nhds_iff.1 hN
    refine ⟨δ₅, hδ₅, fun _ a ha i j σ τ he hne => ?_⟩
    obtain ⟨U, V, hU, hV, hUa, hVa, huv⟩ := hpath a (hsub ha) i j σ τ he hne
    exact ⟨U, V, hU.mono hsub, hV.mono hsub, hUa, hVa, fun a' ha' => huv a' (hsub ha')⟩
  obtain ⟨δ, hδ, hd₁, hd₂, hd₃, hd₄, hd₅⟩ :
      ∃ δ > 0, δ ≤ δ₁ ∧ δ ≤ δ₂ ∧ δ ≤ δ₃ ∧ δ ≤ δ₄ ∧ δ ≤ δ₅ :=
    ⟨min (min (min δ₁ δ₂) (min δ₃ δ₄)) δ₅, by positivity,
      (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _)),
      (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _)),
      (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)),
      (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)), min_le_right _ _⟩
  refine ⟨δ, hδ, fun s t hs hse het ht hgen h => ?_⟩
  set β : ℝ → ℝ := smoothStep (1 / 3) (2 / 3)
  have hβ : ContDiff ℝ ∞ β := contDiff_smoothStep _ _
  have hβI : ∀ w, β w ∈ Icc (0 : ℝ) 1 := fun w =>
    ⟨smoothStep_nonneg _ _ w, smoothStep_le_one _ _ w⟩
  have hβ0 : ∀ w ≤ 1 / 3, β w = 0 := fun w hw => smoothStep_of_le (by norm_num) hw
  have hβ1 : ∀ w, 2 / 3 ≤ w → β w = 1 := fun w hw => smoothStep_of_ge (by norm_num) hw
  have hts : 0 ≤ t - s := by linarith
  have hmem : ∀ A ∈ Icc (0 : ℝ) 1, s + (t - s) * A ∈ Icc s t := fun A hA =>
    ⟨by nlinarith [hA.1], by nlinarith [hA.2]⟩
  have hnear : ∀ u ∈ Icc s t, dist u e < δ := fun u hu => by
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hu.1, hu.2]
  have hpair : ∀ u ∈ Icc s t, dist ((s, u) : ℝ × ℝ) (e, e) < δ₃ := fun u hu => by
    rw [Prod.dist_eq]
    exact (max_lt (hnear s ⟨le_rfl, by linarith⟩) (hnear u hu)).trans_le hd₃
  -- the frozen links
  have hLk : ∀ u ∈ Icc s t, ∀ V ∈ Icc (0 : ℝ) 1,
      ∃ L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n,
        ∀ i τ, L i τ = freeze (fun u i => G u i) e χ i ((s, u, V), τ) := fun u hu V hV =>
    let h := (hfam (hpair u hu)).1 V hV
    ⟨Link.ofContDiff (fun i τ => freeze (fun u i => G u i) e χ i ((s, u, V), τ))
      (fun i => (Diagram.contDiff_freeze hG hχ.contDiff i).comp
        (contDiff_const.prodMk contDiff_id))
      (fun i => Diagram.periodic_freeze hper i _) h.1 h.2, fun _ _ => rfl⟩
  have : Nonempty (Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) := ⟨G e⟩
  choose! Lk hLk using hLk
  -- a moving pair of the time and the freezing gives a smooth moving link
  have hsmooth : ∀ (A V : ℝ × ℝ → ℝ),
      ContDiff ℝ ∞ A → ContDiff ℝ ∞ V → (∀ w, A w ∈ Icc (0 : ℝ) 1) →
      (∀ w, V w ∈ Icc (0 : ℝ) 1) → ∀ i, ContDiff ℝ ∞ fun p : (ℝ × ℝ) × ℝ =>
        Lk (s + (t - s) * A p.1) (V p.1) i p.2 := fun A V hA hV hAI hVI i => by
    have e : (fun p : (ℝ × ℝ) × ℝ => Lk (s + (t - s) * A p.1) (V p.1) i p.2) =
        fun p => freeze (fun u i => G u i) e χ i ((s, s + (t - s) * A p.1, V p.1), p.2) :=
      funext fun p => hLk _ (hmem _ (hAI _)) _ (hVI _) i p.2
    rw [e]
    exact (Diagram.contDiff_freeze hG hχ.contDiff i).comp ((contDiff_const.prodMk
      ((contDiff_const.add (contDiff_const.mul (hA.comp contDiff_fst))).prodMk
        (hV.comp contDiff_fst))).prodMk contDiff_snd)
  have hLk1 : ∀ u ∈ Icc s t, Lk u 1 = G u := fun u hu => Link.ext fun i τ => by
    rw [hLk u hu 1 ⟨zero_le_one, le_rfl⟩, Diagram.freeze_one]
  have hLks : ∀ V ∈ Icc (0 : ℝ) 1, Lk s V = G s := fun V hV => Link.ext fun i τ => by
    rw [hLk s ⟨le_rfl, by linarith⟩ V hV]
    simp [freeze]
  -- the hybrid and its diagram
  obtain ⟨Gh, hGh, hGD⟩ := hhyb s t (by linarith) hse het (by linarith)
  obtain ⟨D, hD⟩ := hgen s ⟨le_rfl, by linarith⟩ hse.ne
  obtain ⟨D', hD'⟩ := hgen t ⟨by linarith, le_rfl⟩ het.ne'
  obtain ⟨H, hH, -, hover⟩ := hGD D D' hD hD'
  obtain ⟨R, hR, hkind⟩ := hmove s t (by linarith) hse het (by linarith) Gh D H hGh hD hH hover
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hLk0 : Lk t 0 = Gh := Link.ext fun i τ => by
    rw [hLk t ⟨by linarith, le_rfl⟩ 0 h0, Diagram.freeze_zero, hGh]
  -- in general position
  have hfrgen : ∀ u ∈ Icc s t, u ≠ e → ∀ V ∈ Icc (0 : ℝ) 1,
      ∃ E : PlaneDiagram n, E.IsProjectionOf (Lk u V) := fun u hu hue V hV => by
    obtain ⟨Du, hDu⟩ := hgen u hu hue
    obtain ⟨L, E, hL, hE⟩ := Diagram.exists_isProjectionOf_of_isGenericOn
      (fun i => (Diagram.contDiff_freeze hG hχ.contDiff i).comp
        (contDiff_const.prodMk contDiff_id))
      (fun i => Diagram.periodic_freeze hper i _) ((hfam (hpair u hu)).1 V hV).1
      ((hfam (hpair u hu)).1 V hV).2
      ((hfam (hpair u hu)).2 (Diagram.isGenericOn_of_isProjectionOf hDu fun _ _ => rfl) V hV)
    exact ⟨E, (Link.ext fun i τ => (hL i τ).trans (hLk u hu V hV i τ).symm : L = Lk u V) ▸ hE⟩
  -- the two parts
  let Ψ₁ := fun w => Lk (s + (t - s) * β w) 0
  let Ψ₂ := fun w => Lk (s + (t - s) * 1) (β w)
  have ht' : s + (t - s) * 1 = t := by ring
  have hp₁ : IsIsotopyPath (G s) Gh Ψ₁ :=
    ⟨fun i => (hsmooth (fun q => β q.1) (fun _ => 0) (hβ.comp contDiff_fst) contDiff_const
      (fun _ => hβI _) (fun _ => h0) i).comp (f := fun p : ℝ × ℝ => ((p.1, 0), p.2))
        ((contDiff_fst.prodMk contDiff_const).prodMk contDiff_snd), 1 / 3, by norm_num,
      fun w hw => by simp only [Ψ₁, hβ0 w hw.le, mul_zero, add_zero, hLks 0 h0],
      fun w hw => by simp only [Ψ₁, hβ1 w (by linarith), ht', hLk0]⟩
  have hp₂ : IsIsotopyPath Gh (G t) Ψ₂ :=
    ⟨fun i => (hsmooth (fun _ => 1) (fun q => β q.1) contDiff_const (hβ.comp contDiff_fst)
      (fun _ => h1) (fun _ => hβI _) i).comp (f := fun p : ℝ × ℝ => ((p.1, 0), p.2))
        ((contDiff_fst.prodMk contDiff_const).prodMk contDiff_snd), 1 / 3, by norm_num,
      fun w hw => by simp only [Ψ₂, hβ0 w hw.le, ht', hLk0],
      fun w hw => by simp only [Ψ₂, hβ1 w (by linarith), ht', hLk1 t ⟨by linarith, le_rfl⟩]⟩
  have hk₂ : ∀ w, ∃ E : PlaneDiagram n, E.IsProjectionOf (Ψ₂ w) := fun w =>
    hfrgen _ (hmem 1 h1) (by rw [ht']; exact het.ne') _ (hβI w)
  have hk₁ : IsDiscFamily x R Ψ₁ D H := by
    obtain ⟨t₀, ht₀, ht₀', hiff⟩ := exists_smoothStep_third_eq_iff
      (κ₀ := (e - s) / (t - s)) (div_pos (by linarith) (by linarith))
      ((div_lt_one (by linarith)).2 (by linarith))
    have hue : ∀ w, s + (t - s) * β w = e ↔ w = t₀ := fun w => by
      rw [← hiff w, eq_div_iff (by linarith : t - s ≠ 0)]
      constructor <;> intro h <;> linarith
    have hfix : ∀ w i θ, vertProj (G e i θ) ∉ Metric.ball x ρ → Ψ₁ w i θ = G s i θ :=
      fun w i θ hθ =>
        (hLk _ (hmem _ (hβI w)) 0 h0 i θ).trans
          (Diagram.freeze_zero_of_eq_zero (F := fun u i => G u i) (hχ.eq_zero _ hθ) _ _)
    have hin : ∀ u ∈ Icc s t, ∀ i θ, vertProj (G e i θ) ∈ Metric.ball x ρ →
        G u i θ ∈ vertCylinder (Metric.closedBall x R) := fun u hu i θ hθ => by
      show dist (vertProj (G u i θ)) x ≤ R
      linarith [dist_triangle (vertProj (G u i θ)) (vertProj (G e i θ)) x,
        hclose ((hnear u hu).trans_le hd₄) i θ, Metric.mem_ball.1 hθ]
    refine ⟨⟨t₀, ht₀, ht₀', ?_⟩, ?_, ?_⟩
    rotate_left 2
    · rcases hkind with (⟨_, _, _, _, _, hk | hk⟩ | ⟨_, _, _, _, _, _, _, _, hk | hk⟩) | ⟨hcl, -⟩
      rotate_right
      · have hamem : ∀ w, ((s, s + (t - s) * β w, 0) : ℝ × ℝ × ℝ) ∈
            Metric.ball (e, e, 0) δ₅ := fun w => by
          rw [Metric.mem_ball, Prod.dist_eq, Prod.dist_eq, dist_self]
          exact max_lt ((hnear s ⟨le_rfl, by linarith⟩).trans_le hd₅)
            (max_lt ((hnear _ (hmem _ (hβI w))).trans_le hd₅) hδ₅)
        have hcf : ∀ w i τ, vertProj (Ψ₁ w i τ) = cf i ((s, s + (t - s) * β w, 0), τ) :=
          fun w i τ => congrArg vertProj (hLk _ (hmem _ (hβI w)) 0 h0 i τ)
        refine Or.inr fun i j σ τ heq hne => ?_
        rw [hcf, hcf] at heq
        obtain ⟨U, V, hU, hV, hU₀, hV₀, huv⟩ := hdouble hcl _ (hamem 0) i j σ τ heq hne
        have hA : Continuous fun w => ((s, s + (t - s) * β w, 0) : ℝ × ℝ × ℝ) :=
          continuous_const.prodMk ((continuous_const.add
            (continuous_const.mul hβ.continuous)).prodMk continuous_const)
        refine ⟨fun w => U (s, s + (t - s) * β w, 0), fun w => V (s, s + (t - s) * β w, 0),
          hU.comp hA.continuousOn fun w _ => hamem w, hV.comp hA.continuousOn fun w _ => hamem w,
          hU₀, hV₀, fun w _ => ?_⟩
        rw [hcf, hcf]
        exact huv _ (hamem w)
      all_goals have := hk.crossingNumber_eq; exact Or.inl (by omega)
    · refine fun w _ => ⟨?_, fun hw => hfrgen _ (hmem _ (hβI w)) (mt (hue w).1 hw) 0 h0⟩
      rintro ⟨E, hE⟩ rfl
      refine he.not_isGenericOn (fun i τ hiτ => ?_)
        (Diagram.isGenericOn_of_isProjectionOf hE (hLk _ (hmem _ (hβI w)) 0 h0))
      rw [(hue w).2 rfl]
      exact (Diagram.freeze_eventuallyEq (F := fun u i => G u i) (e := e) (hcont i) hχ1
        (show c e i τ ∈ Metric.ball x (ρ / 2) by
          rw [hiτ]; exact Metric.mem_ball_self (half_pos hρ)) s e 0).fun_comp vertProj
    · intro w _ i θ
      have hΨ0 : Ψ₁ 0 = G s := by simp only [Ψ₁, hβ0 0 (by norm_num), mul_zero, add_zero, hLks 0 h0]
      rw [hΨ0]
      by_cases hθ : vertProj (G e i θ) ∈ Metric.ball x ρ
      · refine ⟨fun hne => absurd (hin s ⟨le_rfl, by linarith⟩ i θ hθ) hne, fun _ => ?_⟩
        simp only [Ψ₁]
        rw [hLk _ (hmem _ (hβI w)) 0 h0, Diagram.freeze_zero]
        have hm := hmem _ (hβI w)
        obtain ⟨χ0, χ1⟩ := hχ.mem_Icc (vertProj (G e i θ))
        exact hin _ ⟨by nlinarith [hm.1], by nlinarith [hm.2]⟩ i θ hθ
      · exact ⟨fun _ => hfix w i θ hθ, fun hmem => by rwa [hfix w i θ hθ]⟩
  -- the track is their stack
  let Hm : ℝ → ℝ → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n := fun r w =>
    Lk (s + (t - s) * ((1 - smoothTransition r) * β w + smoothTransition r * β (2 * w)))
      ((1 - smoothTransition r) + smoothTransition r * β (2 * w - 1))
  let A : ℝ × ℝ → ℝ := fun q =>
    (1 - smoothTransition q.1) * β q.2 + smoothTransition q.1 * β (2 * q.2)
  let V : ℝ × ℝ → ℝ := fun q =>
    (1 - smoothTransition q.1) + smoothTransition q.1 * β (2 * q.2 - 1)
  have hr : ContDiff ℝ ∞ fun q : ℝ × ℝ => smoothTransition q.1 :=
    smoothTransition.contDiff.comp contDiff_fst
  have hA : ContDiff ℝ ∞ A := ((contDiff_const.sub hr).mul (hβ.comp contDiff_snd)).add
    (hr.mul (hβ.comp (contDiff_const.mul contDiff_snd)))
  have hV : ContDiff ℝ ∞ V := (contDiff_const.sub hr).add
    (hr.mul (hβ.comp ((contDiff_const.mul contDiff_snd).sub contDiff_const)))
  have hI : ∀ r a b : ℝ, a ∈ Icc (0 : ℝ) 1 → b ∈ Icc (0 : ℝ) 1 →
      (1 - smoothTransition r) * a + smoothTransition r * b ∈ Icc (0 : ℝ) 1 := fun r a b ha hb => by
    have := smoothTransition.nonneg r
    have := smoothTransition.le_one r
    constructor <;> nlinarith [ha.1, ha.2, hb.1, hb.2]
  have hVI : ∀ q, V q ∈ Icc (0 : ℝ) 1 := fun q => by
    simpa [V] using hI q.1 1 _ h1 (hβI (2 * q.2 - 1))
  have hAI : ∀ q, A q ∈ Icc (0 : ℝ) 1 := fun q => hI q.1 _ _ (hβI _) (hβI _)
  have hHm : ∀ i, ContDiff ℝ ∞ fun q : (ℝ × ℝ) × ℝ => Hm q.1.1 q.1.2 i q.2 :=
    fun i => hsmooth A V hA hV hAI hVI i
  have hlo : ∀ r w, w < 1 / 6 → Hm r w = G s := fun r w hw => by
    simp only [Hm, hβ0 w (by linarith), hβ0 (2 * w) (by linarith), mul_zero, add_zero]
    exact hLks _ (hVI (r, w))
  have hhi : ∀ r w, 1 - 1 / 6 < w → Hm r w = G t := fun r w hw => by
    simp only [Hm, hβ1 w (by linarith), hβ1 (2 * w) (by linarith), hβ1 (2 * w - 1) (by linarith),
      mul_one, sub_add_cancel, add_sub_cancel, hLk1 t ⟨by linarith, le_rfl⟩]
  have hp : ∀ r, IsIsotopyPath (G s) (G t) (Hm r) := fun r =>
    ⟨fun i => (hHm i).comp (f := fun p : ℝ × ℝ => ((r, p.1), p.2))
      ((contDiff_const.prodMk contDiff_fst).prodMk contDiff_snd), 1 / 6, by norm_num,
      hlo r, hhi r⟩
  have e₀ : Hm 0 = fun w => G (s + (t - s) * β w) := funext fun w => by
    simp only [Hm, smoothTransition.zero, sub_zero, one_mul, zero_mul, add_zero]
    exact hLk1 _ (hmem _ (hβI w))
  have e₁ : Hm 1 = IsotopyPath.comp Ψ₁ Ψ₂ := funext fun w => by
    simp only [Hm, IsotopyPath.comp, smoothTransition.one, sub_self, zero_mul, zero_add, one_mul]
    split_ifs with hw
    · rw [hβ0 (2 * w - 1) (by linarith)]
    · rw [hβ1 (2 * w) (by linarith [not_le.1 hw])]
  have key := LinkCobordism.isotopic_track_of_homotopic hHm (by norm_num : (0 : ℝ) < 1 / 6)
    (fun r r' w hw => by
      rcases hw with hw | hw
      · rw [hlo r w hw, hlo r' w hw]
      · rw [hhi r w hw, hhi r' w hw]) 0 1 (hp 0) (hp 1)
  simp only [e₀, e₁] at key
  refine ⟨Gh, Ψ₁, Ψ₂, hp₁, hp₂, D, H, R, hD, hH, hk₁, hkind, hk₂, ?_⟩
  rw [LinkCobordism.stack_track]
  exact key

end FloerLinks.CyclicThird

end
