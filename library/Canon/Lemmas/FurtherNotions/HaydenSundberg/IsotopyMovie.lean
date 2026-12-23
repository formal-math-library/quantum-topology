/-
Isotopic links are joined by movies of isotopies of the plane and Reidemeister moves.
-/
import Canon.Lemmas.Diagram.EventMove
import Canon.Lemmas.Knot.Beside.Union
import Canon.Lemmas.Knot.Cobordism.PathTrack
import Canon.Lemmas.Knot.Cobordism.StepReverse
import Canon.Lemmas.Knot.Cobordism.StepTime
import Canon.Lemmas.FurtherProofs.DiscPair.CappingMovies

/-!
# Movies between isotopic links

An isotopy between two links with diagrams is made generic.  Between two events its track is an
isotopy of the plane, and near an event it is a Reidemeister move in a round disc, made by the
hybrid links, followed by an isotopy of the plane.  So any two frames on the two links are joined by
a movie without births, deaths and saddles.

## Main definitions

* `FurtherNotions.HaydenSundberg.IsJoined`: one isotopy of the plane or one Reidemeister move.

## Main results

* `FurtherNotions.HaydenSundberg.exists_isCappingMovie_of_isotopicB`.
-/

noncomputable section

open Diagram Knot Knot.HaydenSundberg Set Filter Real
open FurtherProofs.DiscPair (isCappingMovie_single)
open scoped Manifold ContDiff Topology

namespace FurtherNotions.HaydenSundberg

variable {n : ℕ} {X Y : Σ P : PD, P.Orientation} {a b : Σ X : Σ P : PD, P.Orientation, Frame X}

/-- The second frame comes from the first one by an isotopy of the plane or by one Reidemeister
move. -/
def IsJoined (a b : Σ X : Σ P : PD, P.Orientation, Frame X) : Prop :=
  ∃ (s : MovieStep a.1 b.1) (E : LinkCobordism a.2.link b.2.link), s.IsRealizedBy a.2 b.2 E ∧
    (s.kind = .isotopy ∨ s.kind = .reidemeister)

/-- Isotopies of the plane and Reidemeister moves can be read backwards. -/
theorem IsJoined.symm (h : IsJoined a b) : IsJoined b a := by
  obtain ⟨s, E, h, hk⟩ := h
  refine ⟨s.reverse, E.reverse, h.reverse, ?_⟩
  rw [s.kind_reverse]
  exact hk.imp (fun h => by rw [h]; rfl) fun h => by rw [h]; rfl

/-- A trace through links in general position joins its ends. -/
theorem IsJoined.of_isTrace {F : Frame X} {G : Frame Y} {E : LinkCobordism F.link G.link}
    {Φ : ℝ → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) F.n}
    {e : Fin F.n ≃ Fin G.n} (h : IsTrace F G E Φ e)
    (hD : ∀ t ∈ Icc (0 : ℝ) 1, ∃ D : PlaneDiagram F.n, D.IsProjectionOf (Φ t)) :
    IsJoined ⟨X, F⟩ ⟨Y, G⟩ :=
  ⟨(MoveKind.isotopy, CarriesDart F G Φ e, fun j j' => (G.loop j' : Fin G.n) = e (F.loop j),
      fun j d' => G.comp d' = e (F.loop j), fun d j' => (G.loop j' : Fin G.n) = e (F.comp d)), E,
    (⟨Φ, e, h, hD, fun _ _ => Iff.rfl, fun _ _ => Iff.rfl, fun _ _ => Iff.rfl,
      fun _ _ => Iff.rfl⟩ : IsIsotopyStep F G E _), .inl rfl⟩

/-- A frame is joined to itself. -/
theorem IsJoined.refl (a : Σ X : Σ P : PD, P.Orientation, Frame X) : IsJoined a a := by
  obtain ⟨I, -, Φ, e, h, hD, -⟩ := a.2.exists_isPlanarIsotopy_of_link_eq a.2 (Equiv.refl _)
    (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl) fun _ => rfl
  exact .of_isTrace h hD

/-- A frame that is joined to another one shows the step, between still pictures. -/
theorem IsJoined.exists_isShownBy (h : IsJoined a b) :
    ∃ (s : MovieStep a.1 b.1) (E : LinkCobordism a.2.link b.2.link), s.IsShownBy a.2 b.2 E ∧
      (s.kind = .isotopy ∨ s.kind = .reidemeister ∨ s.kind = .death) := by
  obtain ⟨s, E, h, hk⟩ := h
  obtain ⟨I, -, hI⟩ := a.2.exists_isPlanarIsotopy_of_link_eq a.2 (Equiv.refl _) (fun _ _ => rfl)
    (fun _ => rfl) (fun _ => rfl) fun _ => rfl
  obtain ⟨I', -, hI'⟩ := b.2.exists_isPlanarIsotopy_of_link_eq b.2 (Equiv.refl _) (fun _ _ => rfl)
    (fun _ => rfl) (fun _ => rfl) fun _ => rfl
  exact ⟨s, _, ⟨_, _, I, E, I', hI, h, hI', FurtherTheory.isotopicB_self _⟩, hk.imp_right .inl⟩

/-- Frames joined by a chain of isotopies of the plane and Reidemeister moves are joined by a
movie. -/
theorem exists_represents_of_transGen (h : Relation.TransGen IsJoined a b) :
    ∃ (J : List (Σ Y : Σ P : PD, P.Orientation, Frame Y)) (m : Knot.Movie a.1 b.1)
      (S : LinkCobordism a.2.link b.2.link), IsCappingMovie m ∧ m.Represents a.2 J b.2 S := by
  suffices H : ∃ (J : List (Σ Y : Σ P : PD, P.Orientation, Frame Y)) (Y : Σ P : PD, P.Orientation)
      (m : Knot.Movie a.1 Y) (s : MovieStep Y b.1) (S : LinkCobordism a.2.link b.2.link),
      IsCappingMovie (m.snoc s) ∧ (m.snoc s).Represents a.2 J b.2 S from
    let ⟨J, _, m, s, S, hS⟩ := H
    ⟨J, m.snoc s, S, hS⟩
  induction h with
  | single h =>
    obtain ⟨s, E, hs, hk⟩ := h.exists_isShownBy
    exact ⟨[], _, Movie.nil _, s, E, isCappingMovie_single hk,
      (Movie.represents_single _ _ _ _ _).2 ⟨rfl, hs⟩⟩
  | tail _ h ih =>
    obtain ⟨J, Y, m, s', S, hm, hr⟩ := ih
    obtain ⟨s, E, hs, hk⟩ := h.exists_isShownBy
    exact ⟨J ++ [⟨_, _⟩], _, m.snoc s', s, S.stack E,
      by rw [Movie.snoc, IsCappingMovie]; exact ⟨hm, hk⟩,
      (Movie.represents_snoc_snoc _ _ _ _ _ _ _).2
        ⟨J, _, S, E, rfl, hr, hs, FurtherTheory.isotopicB_self _⟩⟩

/-- The frame shows the link. -/
def Shows (a : Σ X : Σ P : PD, P.Orientation, Frame X)
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) : Prop :=
  (⟨a.2.n, a.2.link⟩ : Σ k, Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k) =
    ⟨n, L⟩

/-- A frame that shows a link consists of a diagram of the link and of a placement of the code. -/
theorem Shows.exists_eq {L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (h : Shows a L) :
    ∃ (X : Σ P : PD, P.Orientation) (D : PlaneDiagram n) (hD : D.IsProjectionOf L)
      (comp : X.1.Dart → Fin n) (par : X.1.Dart → ℝ) (hm : X.1.IsMarking X.2 D comp par)
      (l : Fin X.1.loops ≃ {i : Fin n // ∀ θ, D i θ ∉ D.crossings}),
      a = ⟨X, n, L, D, hD, comp, par, hm, l⟩ := by
  obtain ⟨X, m, L', D, hD, comp, par, hm, l⟩ := a
  cases h
  exact ⟨X, D, hD, comp, par, hm, l, rfl⟩

/-- A link with a diagram is shown by a frame. -/
theorem exists_shows {L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    {D : PlaneDiagram n} (hD : D.IsProjectionOf L) :
    ∃ a : Σ X : Σ P : PD, P.Orientation, Frame X, Shows a L := by
  obtain ⟨P, o, comp, par, hm⟩ := PD.exists_presents D
  exact ⟨⟨⟨P, o⟩, n, L, D, hD, comp, par, hm,
    (Finite.equivFinOfCardEq hm.2.2.2.2.2.2.symm).symm⟩, rfl⟩

/-- Frames on the ends of an isotopy through links in general position are joined. -/
theorem Shows.isJoined {L₀ L₁ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (ha : Shows a L₀) (hb : Shows b L₁)
    {Φ : ℝ → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (h : IsIsotopyPath L₀ L₁ Φ)
    (hD : ∀ t ∈ Icc (0 : ℝ) 1, ∃ D : PlaneDiagram n, D.IsProjectionOf (Φ t)) : IsJoined a b := by
  obtain ⟨X, m, L, D₀, h₀, comp₀, par₀, m₀, l₀⟩ := a
  obtain ⟨Y, m', L', D₁, h₁, comp₁, par₁, m₁, l₁⟩ := b
  cases ha
  cases hb
  obtain ⟨hs, η, hη, h0, h1⟩ := id h
  exact .of_isTrace (E := LinkCobordism.track Φ h) (e := Equiv.refl _) ⟨hs, h0 0 hη, fun i θ => by
    rw [h1 1 (by linarith)]; rfl, fun _ _ _ => Iff.rfl⟩ hD

/-- Frames on the ends of an isotopy that is one Reidemeister move in a round disc are joined. -/
theorem Shows.isJoined_of_move
    {L₀ L₁ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (ha : Shows a L₀) (hb : Shows b L₁)
    {Φ : ℝ → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (h : IsIsotopyPath L₀ L₁ Φ) {D H : PlaneDiagram n} (hD : D.IsProjectionOf L₀)
    (hH : H.IsProjectionOf L₁) {c : EuclideanSpace ℝ (Fin 2)} {r t₀ : ℝ} (ht₀ : 0 < t₀)
    (ht₁ : t₀ < 1)
    (hgen : ∀ t ∈ Icc (0 : ℝ) 1, (∃ E : PlaneDiagram n, E.IsProjectionOf (Φ t)) ↔ t ≠ t₀)
    (hdisc : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i θ,
      (L₀ i θ ∉ vertCylinder (Metric.closedBall c r) → Φ t i θ = L₀ i θ) ∧
        (L₀ i θ ∈ vertCylinder (Metric.closedBall c r) →
          Φ t i θ ∈ vertCylinder (Metric.closedBall c r)))
    (hkind : (∃ i a b u v, D.AddsKink H c r i a b u v ∨ H.AddsKink D c r i a b u v) ∨
      (∃ i j a b a' b' p q, D.AddsBigon H c r i j a b a' b' p q ∨
        H.AddsBigon D c r i j a b a' b' p q) ∨
      ∃ i j k a b a' b' a'' b'' x y z x' y' z',
        D.SlidesTriangle H c r i j k a b a' b' a'' b'' x y z x' y' z') : IsJoined a b := by
  obtain ⟨X, D', hD', comp, par, hm, l, rfl⟩ := ha.exists_eq
  obtain ⟨Y, H', hH', comp', par', hm', l', rfl⟩ := hb.exists_eq
  obtain rfl := hD.diagram_eq hD'
  obtain rfl := hH.diagram_eq hH'
  obtain ⟨hs, η, hη, h0, h1⟩ := id h
  have e1 : Φ 1 = L₁ := h1 1 (by linarith)
  let F : Frame X := ⟨n, L₀, D, hD, comp, par, hm, l⟩
  let G : Frame Y := ⟨n, L₁, H, hH, comp', par', hm', l'⟩
  let s : MovieStep X Y := (MoveKind.reidemeister, CarriesDart F G Φ (Equiv.refl _),
    fun j j' => (G.loop j' : Fin G.n) = F.loop j, fun j d' => G.comp d' = F.loop j,
    fun d j' => (G.loop j' : Fin G.n) = F.comp d)
  have hstep : IsReidemeisterStep F G (LinkCobordism.track Φ h) s :=
    ⟨Φ, Equiv.refl _, H, c, r, t₀, ⟨hs, h0 0 hη, fun i θ => by rw [e1]; rfl, fun _ _ _ => Iff.rfl⟩,
      by rwa [e1], ht₀, ht₁, hgen, hdisc, hkind, fun _ _ => Iff.rfl, fun _ _ => Iff.rfl,
      fun _ _ => Iff.rfl, fun _ _ => Iff.rfl⟩
  exact ⟨s, _, hstep, .inr rfl⟩

/-- Near an event time, frames before and after it are joined: a Reidemeister move leads to the
hybrid link, which an isotopy of the plane carries to the later link. -/
theorem exists_forall_transGen
    (G : ℝ → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (hG : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => G p.1 i p.2) {e : ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} (he : IsEventTimeAt (fun u i τ => vertProj (G u i τ)) e x) :
    ∃ δ > 0, ∀ s t, e - δ < s → s < e → e < t → t < e + δ →
      (∀ u ∈ Icc s t, u ≠ e → ∃ D : PlaneDiagram n, D.IsProjectionOf (G u)) →
      ∀ a b, Shows a (G s) → Shows b (G t) → Relation.TransGen IsJoined a b := by
  have hper : ∀ u i, Function.Periodic (G u i) (2 * π) := fun u i => (G u).periodic i
  obtain ⟨ρ₁, hρ₁, hmove⟩ := he.exists_moveInRoundDisc G hG
  obtain ⟨ρ₂, hρ₂, hhyb⟩ := exists_hybrid_numberedIsotopic G hG he
  have hρ : 0 < min ρ₁ ρ₂ := lt_min hρ₁ hρ₂
  set ρ := min ρ₁ ρ₂
  obtain ⟨χ, hχ⟩ := exists_isBumpAt x hρ
  obtain ⟨δ₁, hδ₁, hmove⟩ := hmove ρ hρ (min_le_left _ _) χ hχ
  obtain ⟨δ₂, hδ₂, hhyb⟩ := hhyb ρ hρ (min_le_right _ _) χ hχ
  have hχ1 : ∀ y ∈ Metric.ball x (ρ / 2), χ y = 1 := fun y hy =>
    hχ.eq_one y (Metric.ball_subset_closedBall hy)
  set fr : Fin n → (ℝ × ℝ × ℝ) × ℝ → EuclideanSpace ℝ (Fin 3) := freeze (fun u i => G u i) e χ
  obtain ⟨δ₃, hδ₃, hfam⟩ := Metric.eventually_nhds_iff.1 ((eventually_freeze_injective
    (F := fun u i => G u i) (e := e) hG hper hχ.contDiff (fun i τ => (G e).deriv_ne_zero i τ)
    fun i j σ τ h => (G e).injective h).and (eventually_freeze (F := fun u i => G u i) (e := e) hG
      hper (half_pos hρ) hχ.contDiff hχ1
      (he.isGenericOn fun i τ => congrArg vertProj (hper e i τ))))
  obtain ⟨δ₄, hδ₄, hclose⟩ := Metric.eventually_nhds_iff.1 (eventually_all.2 fun i =>
    Reidemeister.eventually_forall_dist_lt two_pi_pos
      (h := fun z : ℝ × ℝ => vertProj (G z.1 i z.2)) ((vertProjL.contDiff.comp (hG i)).continuous)
      (fun u τ => congrArg vertProj (hper u i τ)) e hρ)
  refine ⟨min (min δ₁ δ₂) (min δ₃ δ₄), by positivity, fun s t hs hse het ht hgen a b ha hb => ?_⟩
  have hs' : e - s < min (min δ₁ δ₂) (min δ₃ δ₄) := by linarith
  have ht' : t - e < min (min δ₁ δ₂) (min δ₃ δ₄) := by linarith
  simp only [lt_min_iff] at hs' ht'
  obtain ⟨⟨s₁, s₂⟩, s₃, s₄⟩ := hs'
  obtain ⟨⟨t₁, t₂⟩, t₃, t₄⟩ := ht'
  have hnear : ∀ u ∈ Icc s t, ∀ d, e - s < d → t - e < d → dist u e < d := fun u hu d h h' => by
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hu.1, hu.2]
  have hss : s ∈ Icc s t := ⟨le_rfl, by linarith⟩
  have htt : t ∈ Icc s t := ⟨by linarith, le_rfl⟩
  have hpair : ∀ u ∈ Icc s t, dist ((s, u) : ℝ × ℝ) (e, e) < δ₃ := fun u hu =>
    max_lt (hnear s hss _ s₃ t₃) (hnear u hu _ s₃ t₃)
  -- a moving pair of the time and of the freezing gives a moving link
  have hmoving : ∀ u V : ℝ → ℝ, ContDiff ℝ ∞ u → ContDiff ℝ ∞ V → (∀ w, u w ∈ Icc s t) →
      (∀ w, V w ∈ Icc (0 : ℝ) 1) →
      ∃ Ψ : ℝ → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n,
        (∀ w i τ, Ψ w i τ = fr i ((s, u w, V w), τ)) ∧
        (∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => Ψ p.1 i p.2) ∧
        ∀ w, u w ≠ e → ∃ E : PlaneDiagram n, E.IsProjectionOf (Ψ w) := by
    intro u V hu hV hus hVI
    have hc : ∀ i, ContDiff ℝ ∞ (fr i) := contDiff_freeze hG hχ.contDiff
    have h := fun w => (hfam (hpair _ (hus w))).1 _ (hVI w)
    let Ψ : ℝ → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n := fun w =>
      Link.ofContDiff (fun i τ => fr i ((s, u w, V w), τ))
        (fun i => (hc i).comp (contDiff_const.prodMk contDiff_id))
        (fun i => periodic_freeze hper i _) (h w).1 (h w).2
    refine ⟨Ψ, fun _ _ _ => rfl, fun i => (hc i).comp ((contDiff_const.prodMk
      ((hu.comp contDiff_fst).prodMk (hV.comp contDiff_fst))).prodMk contDiff_snd), fun w hw => ?_⟩
    obtain ⟨D, hD⟩ := hgen _ (hus w) hw
    obtain ⟨L, E, hL, hE⟩ := exists_isProjectionOf_of_isGenericOn
      (fun i => (hc i).comp (contDiff_const.prodMk contDiff_id))
      (fun i => periodic_freeze hper i _) (h w).1 (h w).2
      ((hfam (hpair _ (hus w))).2 (isGenericOn_of_isProjectionOf hD fun _ _ => rfl) _ (hVI w))
    exact ⟨E, (Link.ext hL : L = Ψ w) ▸ hE⟩
  set β : ℝ → ℝ := smoothStep (1 / 3) (2 / 3)
  have hβ : ContDiff ℝ ∞ β := contDiff_smoothStep _ _
  have hβI : ∀ w, β w ∈ Icc (0 : ℝ) 1 := fun w =>
    ⟨smoothStep_nonneg _ _ w, smoothStep_le_one _ _ w⟩
  have hβ0 : ∀ w ≤ 1 / 3, β w = 0 := fun w hw => smoothStep_of_le (by norm_num) hw
  have hβ1 : ∀ w, 2 / 3 ≤ w → β w = 1 := fun w hw => smoothStep_of_ge (by norm_num) hw
  have hmem : ∀ w, s + (t - s) * β w ∈ Icc s t := fun w =>
    ⟨by nlinarith [(hβI w).1], by nlinarith [(hβI w).2]⟩
  obtain ⟨Ψ₁, hΨ₁, hs₁, hg₁⟩ := hmoving (fun w => s + (t - s) * β w) (fun _ => 0)
    (contDiff_const.add (contDiff_const.mul hβ)) contDiff_const hmem fun _ => ⟨le_rfl, zero_le_one⟩
  obtain ⟨Ψ₂, hΨ₂, hs₂, hg₂⟩ := hmoving (fun _ => t) β contDiff_const hβ (fun _ => htt) hβI
  -- the hybrid link and its frame
  obtain ⟨D, hD⟩ := hgen s hss hse.ne
  obtain ⟨K, hK, hKD⟩ := hhyb s t (by linarith) hse het (by linarith)
  obtain ⟨D', hD'⟩ := hgen t htt het.ne'
  obtain ⟨H, hH, -, hover⟩ := hKD D D' hD hD'
  obtain ⟨R, hR, hkind⟩ := hmove s t (by linarith) hse het (by linarith) K D H hK hD hH hover
  have hp₁ : IsIsotopyPath (G s) K Ψ₁ := ⟨hs₁, 1 / 3, by norm_num,
    fun w hw => Link.ext fun i τ => by rw [hΨ₁, hβ0 w hw.le]; simp [fr, freeze],
    fun w hw => Link.ext fun i τ => by
      rw [hΨ₁, hβ1 w (by linarith), hK]; simp [fr, freeze]⟩
  have hp₂ : IsIsotopyPath K (G t) Ψ₂ := ⟨hs₂, 1 / 3, by norm_num,
    fun w hw => Link.ext fun i τ => by rw [hΨ₂, hβ0 w hw.le, hK]; simp [fr, freeze],
    fun w hw => Link.ext fun i τ => by
      rw [hΨ₂, hβ1 w (by linarith)]; simp [fr, freeze]⟩
  obtain ⟨c, hc⟩ := exists_shows hH
  refine .head (b := c) ?_ (.single (hc.isJoined hb hp₂ fun w _ => hg₂ w het.ne'))
  -- the move takes place at one time
  obtain ⟨t₀, ht₀, ht₁, hiff⟩ := exists_smoothStep_third_eq_iff
    (κ₀ := (e - s) / (t - s)) (div_pos (by linarith) (by linarith))
    ((div_lt_one (by linarith)).2 (by linarith))
  have hue : ∀ w, s + (t - s) * β w = e ↔ w = t₀ := fun w => by
    rw [← hiff w, eq_div_iff (by linarith : t - s ≠ 0)]
    constructor <;> intro h <;> linarith
  have hin : ∀ u ∈ Icc s t, ∀ i θ, vertProj (G e i θ) ∈ Metric.ball x ρ →
      G u i θ ∈ vertCylinder (Metric.closedBall x R) := fun u hu i θ hθ => by
    show dist (vertProj (G u i θ)) x ≤ R
    linarith [dist_triangle (vertProj (G u i θ)) (vertProj (G e i θ)) x,
      hclose (hnear u hu _ s₄ t₄) i θ, Metric.mem_ball.1 hθ]
  refine ha.isJoined_of_move hc hp₁ hD hH ht₀ ht₁ (fun w _ => ⟨?_, fun hw => hg₁ w
    (mt (hue w).1 hw)⟩) (fun w _ i θ => ?_) (hkind.imp_right (Or.imp_right And.right))
  · rintro ⟨E, hE⟩ rfl
    refine he.not_isGenericOn (fun i τ hiτ => ?_) (isGenericOn_of_isProjectionOf hE (hΨ₁ _))
    rw [(hue w).2 rfl]
    exact (freeze_eventuallyEq (F := fun u i => G u i) (e := e) ((G e).contDiff i).continuous hχ1
      (by rw [hiτ]; exact Metric.mem_ball_self (half_pos hρ)) s e 0).fun_comp vertProj
  · by_cases hθ : vertProj (G e i θ) ∈ Metric.ball x ρ
    · refine ⟨fun hne => absurd (hin s hss i θ hθ) hne, fun _ => ?_⟩
      rw [(hΨ₁ w i θ).trans (freeze_zero _ _ _ _)]
      obtain ⟨χ0, χ1⟩ := hχ.mem_Icc (vertProj (G e i θ))
      exact hin _ ⟨by nlinarith [(hmem w).1], by nlinarith [(hmem w).2]⟩ i θ hθ
    · have hfix : Ψ₁ w i θ = G s i θ := (hΨ₁ w i θ).trans
        (freeze_zero_of_eq_zero (F := fun u i => G u i) (hχ.eq_zero _ hθ) _ _)
      exact ⟨fun _ => hfix, fun h => by rwa [hfix]⟩

/-- Frames on the ends of an isotopy are joined by a chain of isotopies of the plane and
Reidemeister moves. -/
theorem Shows.transGen {L₀ L₁ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (ha : Shows a L₀) (hb : Shows b L₁) (h : L₀.IsotopicB L₁) :
    Relation.TransGen IsJoined a b := by
  obtain ⟨Φ, hs, η, hη, h0, h1⟩ := h.exists_isIsotopyPath
  have e0 : Φ 0 = L₀ := h0 0 hη
  have e1 : Φ 1 = L₁ := h1 1 (by linarith)
  obtain ⟨-, D₀, hD₀, -⟩ := ha.exists_eq
  obtain ⟨-, D₁, hD₁, -⟩ := hb.exists_eq
  obtain ⟨G, hG, hG0, hG1, -, T, hT, hTsub, hgen, hev⟩ := exists_generic_isotopy Φ hs
    (by rw [e0]; exact Reidemeister.isGeneric_of_isProjectionOf hD₀)
    (by rw [e1]; exact Reidemeister.isGeneric_of_isProjectionOf hD₁) one_pos
  have hex : ∀ u ∈ Icc (0 : ℝ) 1, u ∉ T → ∃ D : PlaneDiagram n, D.IsProjectionOf (G u) :=
    fun u hu hu' => exists_isProjectionOf_of_isGeneric _ (hgen u hu hu')
  have hsymm : Std.Symm IsJoined := ⟨fun _ _ => .symm⟩
  refine Reidemeister.rel_of_finite_events (r := Relation.TransGen IsJoined)
    ⟨fun a => .single (.refl a), fun h => symm h, .trans⟩ (fun t a => Shows a (G t)) hT
    (fun t h0 h1 ht => (hex t ⟨h0, h1⟩ ht).elim fun _ => exists_shows)
    (fun s t h0 hst h1 hfree a b ha hb => ?_) (fun e he h0 h1 => ?_) zero_le_one
    (fun h => lt_irrefl _ (hTsub h).1) (fun h => lt_irrefl _ (hTsub h).2) a b (by rwa [hG0, e0])
    (by rwa [hG1, e1])
  · set β : ℝ → ℝ := smoothStep (1 / 3) (2 / 3)
    have hmem : ∀ w, s ≤ s + (t - s) * β w ∧ s + (t - s) * β w ≤ t := fun w => by
      have h0 := smoothStep_nonneg (1 / 3) (2 / 3) w
      have h1 := smoothStep_le_one (1 / 3) (2 / 3) w
      constructor <;> nlinarith
    refine .single (ha.isJoined hb (Φ := fun w => G (s + (t - s) * β w)) ⟨fun i => (hG i).comp
      (((contDiff_const.add (contDiff_const.mul (contDiff_smoothStep _ _))).comp
        contDiff_fst).prodMk contDiff_snd), 1 / 3, by norm_num, fun w hw => ?_, fun w hw => ?_⟩
      fun w _ => hex _ ⟨h0.trans (hmem w).1, (hmem w).2.trans h1⟩ (hfree _ (hmem w).1 (hmem w).2))
    · simp [show β w = 0 from smoothStep_of_le (by norm_num) hw.le]
    · simp [show β w = 1 from smoothStep_of_ge (by norm_num) (by linarith)]
  · obtain ⟨x, hx⟩ := hev e he
    obtain ⟨δ, hδ, h⟩ := exists_forall_transGen G hG hx
    obtain ⟨δ', hδ', hfree⟩ := Metric.isOpen_iff.1
      ((hT.sdiff (t := {e})).isClosed.isOpen_compl.inter isOpen_Ioo) e ⟨by simp, h0, h1⟩
    refine ⟨min δ δ', lt_min hδ hδ', fun s t h1 h2 h3 h4 a b ha hb => h s t ?_ h2 h3 ?_
      (fun u hu hne => ?_) a b ha hb⟩
    · linarith [min_le_left δ δ']
    · linarith [min_le_left δ δ']
    · have hu' := hfree (show u ∈ Metric.ball e δ' by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        constructor <;> linarith [hu.1, hu.2, min_le_right δ δ'])
      exact hex u (Ioo_subset_Icc_self hu'.2) fun h => hu'.1 ⟨h, hne⟩

/-- Other numbers of the components change neither the points nor the velocities of a link. -/
theorem sublink_equiv {m : ℕ} (e : Fin m ≃ Fin n)
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) :
    (L.sublink e.toEmbedding).carrier = L.carrier ∧
      ∀ x, (L.sublink e.toEmbedding).velocityAt x = L.velocityAt x := by
  obtain rfl : m = n := Fin.equiv_iff_eq.1 ⟨e⟩
  exact ⟨L.carrier_reindex e, L.velocityAt_reindex e⟩

/-- **Movies of isotopies**: frames on isotopic links are joined by a movie without births and
saddles, whatever the numbers of the components are. -/
theorem exists_isCappingMovie_of_isotopicB (F : Frame X) (G : Frame Y)
    {L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) F.n}
    (hL : F.link.IsotopicB L) (e : Fin F.n ≃ Fin G.n) (he : ∀ i θ, G.link (e i) θ = L i θ) :
    ∃ (J : List (Σ Y : Σ P : PD, P.Orientation, Frame Y)) (m : Knot.Movie X Y)
      (S : LinkCobordism F.link G.link), IsCappingMovie m ∧ m.Represents F J G S := by
  obtain ⟨D, hD⟩ := exists_isProjectionOf_sublink e G.isProjectionOf
  obtain rfl : L = G.link.sublink e.toEmbedding := Link.ext fun i θ => (he i θ).symm
  obtain ⟨H, hH⟩ := exists_shows hD
  have h : Relation.TransGen IsJoined ⟨X, F⟩ H := Shows.transGen (a := ⟨X, F⟩) rfl hH hL
  refine exists_represents_of_transGen (b := ⟨Y, G⟩) (h.tail ?_)
  obtain ⟨Z, D', hD', comp, par, hm, l, rfl⟩ := hH.exists_eq
  obtain ⟨hcar, hvel⟩ := sublink_equiv e G.link
  exact .of_isTrace (E := LinkCobordism.cylinderTo _ _ hcar hvel) (e := e)
    (Φ := fun _ => G.link.sublink e.toEmbedding)
    ⟨fun i => ((G.link.sublink e.toEmbedding).contDiff i).comp contDiff_snd, rfl, fun _ _ => rfl,
      fun _ _ _ => Iff.rfl⟩ fun _ _ => ⟨D, hD⟩

end FurtherNotions.HaydenSundberg

end
