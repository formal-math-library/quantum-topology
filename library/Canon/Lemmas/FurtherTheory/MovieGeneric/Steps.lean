import Canon.Knot.Movie
import Canon.Lemmas.Knot.Cobordism.GenericBirth
import Canon.Lemmas.Knot.Cobordism.HandleSteps
import Canon.Lemmas.Knot.Cobordism.TimeChange
import Canon.Lemmas.Diagram.PresentsAddLoop

/-!
# The elementary cobordisms of a movie are in generic position

A link cobordism is generic when at all but finitely many times its slice is a link drawn by a
link diagram.  The elementary cobordism of an isotopy of the plane has no exceptional time, that
of a Reidemeister move, of a birth or of a death has one; stacks of generic cobordisms are
generic.  So a cobordism that shows a step of one of these kinds is isotopic, relative to the
boundary, to a generic one.

## Main results

* `FurtherTheory.MovieGeneric.isGeneric_of_isRealizedBy`: elementary cobordisms other than
  saddles are generic.
* `FurtherTheory.MovieGeneric.exists_isGeneric_of_isShownBy`: a cobordism that shows such a step
  is moved into generic position by an isotopy relative to the boundary.
-/

open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.MovieGeneric

open Knot

variable {X Y : Σ P : Diagram.PD, P.Orientation} {F : Frame X} {G : Frame Y}
  {E : LinkCobordism F.link G.link}

/-- At the height `0` a link cobordism is its first link. -/
theorem mem_carrier_zero {m n : ℕ}
    {L₀ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
    {L₁ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (S : LinkCobordism L₀ L₁) (x : EuclideanSpace ℝ (Fin 3)) :
    (x, (0 : ℝ)) ∈ S.carrier ↔ x ∈ L₀.carrier := by
  obtain ⟨ε, hε, h⟩ := S.bottom'
  exact (h 0 hε).1 x

/-- At the height `1` a link cobordism is its last link. -/
theorem mem_carrier_one {m n : ℕ}
    {L₀ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
    {L₁ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (S : LinkCobordism L₀ L₁) (x : EuclideanSpace ℝ (Fin 3)) :
    (x, (1 : ℝ)) ∈ S.carrier ↔ x ∈ L₁.carrier := by
  obtain ⟨ε, hε, h⟩ := S.top'
  exact (h 1 (by linarith)).1 x

/-- A link cobordism is isotopic to itself. -/
theorem isotopicB_refl {m n : ℕ}
    {L₀ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
    {L₁ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (S : LinkCobordism L₀ L₁) : S.IsotopicB S :=
  ⟨fun _ => Diffeomorph.refl _ _ _, contDiff_snd, fun _ => rfl, fun _ _ _ => rfl, Set.image_id _,
    fun _ _ hφ => hφ⟩

/-- Isotopy of link cobordisms is transitive. -/
theorem isotopicB_trans {m n : ℕ}
    {L₀ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
    {L₁ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    {S S' S'' : LinkCobordism L₀ L₁} (h : S.IsotopicB S') (h' : S'.IsotopicB S'') :
    S.IsotopicB S'' := by
  obtain ⟨ψ, hψ, h0, hfix, him, hch⟩ := h
  obtain ⟨χ, hχ, h0', hfix', him', hch'⟩ := h'
  refine ⟨fun u => (ψ u).trans (χ u), hχ.comp (contDiff_fst.prodMk hψ), fun p => ?_,
    fun u p hp => ?_, ?_, fun V φ hφ => hch' V _ (hch V φ hφ)⟩
  · show χ 0 (ψ 0 p) = p
    rw [h0, h0']
  · show χ u (ψ u p) = p
    rw [hfix u p hp, hfix' u p hp]
  · show (fun p => χ 1 (ψ 1 p)) '' S.carrier = S''.carrier
    rw [← him', ← him, Set.image_image]

/-- A link in general position whose projection misses a closed round disc, together with a
horizontal circle over the inside of the disc about its centre, is a link in general position. -/
theorem exists_union_circle {k : ℕ}
    {L₀ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k}
    {D₀ : Diagram.PlaneDiagram k} (hD : D₀.IsProjectionOf L₀) (c : EuclideanSpace ℝ (Fin 2))
    (h : ℝ) {b r : ℝ} (hb : 0 < b) (hbr : b ≤ r)
    (hout : ∀ x ∈ L₀.carrier, x ∉ vertCylinder (Metric.closedBall c r)) :
    ∃ (n : ℕ) (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
      (D : Diagram.PlaneDiagram n), D.IsProjectionOf L ∧
        L.carrier = L₀.carrier ∪ {x | x 2 = h ∧ ‖Diagram.vertProj x - c‖ = b} := by
  set c₃ : EuclideanSpace ℝ (Fin 3) := !₂[c 0, c 1, h] with hc₃
  have hcurve : ∀ θ, c₃ + b • unknotCurve θ =
      (!₂[c 0 + b * Real.cos θ, c 1 + b * Real.sin θ, h] : EuclideanSpace ℝ (Fin 3)) := fun θ => by
    ext i
    fin_cases i <;> simp [hc₃, unknotCurve]
  have hrange : (Set.range fun θ : ℝ => c₃ + b • unknotCurve θ) =
      {x | x 2 = h ∧ ‖Diagram.vertProj x - c‖ = b} := by
    rw [show (fun θ : ℝ => c₃ + b • unknotCurve θ) = _ from funext hcurve]
    exact range_horizontalCircle c h hb.le
  have hsh : ∀ i s t,
      Diagram.vertProj (L₀ i s) ≠ Diagram.vertProj (c₃ + b • unknotCurve t) := by
    intro i s t he
    refine hout (L₀ i s) (Set.mem_iUnion.2 ⟨i, s, rfl⟩) ?_
    show Diagram.vertProj (L₀ i s) ∈ Metric.closedBall c r
    have hx : c₃ + b • unknotCurve t ∈
        {x : EuclideanSpace ℝ (Fin 3) | x 2 = h ∧ ‖Diagram.vertProj x - c‖ = b} :=
      hrange ▸ Set.mem_range_self t
    rw [he, Metric.mem_closedBall, dist_eq_norm]
    exact hx.2.le.trans hbr
  have hne : ∀ i s t, L₀ i s ≠ c₃ + b • unknotCurve t := fun i s t he =>
    hsh i s t (congrArg Diagram.vertProj he)
  set L := L₀.snocCircle c₃ b hb.ne' hne with hL
  have hlast : ∀ t, L (Fin.last k) t = c₃ + b • unknotCurve t := fun t =>
    congrFun (Link.snocCircle_last L₀ c₃ b hb.ne' hne) t
  have hcast : ∀ i t, L i.castSucc t = L₀ i t := fun i t =>
    congrFun (Link.snocCircle_castSucc L₀ c₃ b hb.ne' hne i) t
  obtain ⟨D, hDL, -⟩ := Diagram.PlaneDiagram.exists_isProjectionOf_snocCircle hD hb.ne'
    hcast hlast hsh
  refine ⟨k + 1, L, D, hDL, ?_⟩
  rw [← hrange]
  ext x
  constructor
  · intro hx
    obtain ⟨i, t, rfl⟩ := Set.mem_iUnion.1 hx
    induction i using Fin.lastCases with
    | last => exact Or.inr ⟨t, (hlast t).symm⟩
    | cast i => exact Or.inl (Set.mem_iUnion.2 ⟨i, t, (hcast i t).symm⟩)
  · rintro (hx | ⟨t, rfl⟩)
    · obtain ⟨i, t, rfl⟩ := Set.mem_iUnion.1 hx
      exact Set.mem_iUnion.2 ⟨i.castSucc, t, hcast i t⟩
    · exact Set.mem_iUnion.2 ⟨Fin.last k, t, hlast t⟩

/-- A surface that agrees with a fixed link in general position outside the cylinder over a disc,
and inside it is at each time empty or a circle about the centre, but at one time, is generic. -/
theorem isGeneric_of_disc {k : ℕ}
    {L₀ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k}
    {D₀ : Diagram.PlaneDiagram k} (hD : D₀.IsProjectionOf L₀) {m n : ℕ}
    {A : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
    {B : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (S : LinkCobordism A B) (c : EuclideanSpace ℝ (Fin 2)) (h : ℝ) {r : ℝ} (hr : 0 < r)
    (ρ : ℝ → ℝ) (τ : ℝ) (hfar : ∀ x ∈ L₀.carrier, x ∉ vertCylinder (Metric.closedBall c r))
    (hout : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x, x ∉ vertCylinder (Metric.closedBall c r) →
      ((x, t) ∈ S.carrier ↔ x ∈ L₀.carrier))
    (hin : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x, x ∈ vertCylinder (Metric.closedBall c r) →
      ((x, t) ∈ S.carrier ↔ x 2 = h ∧ ‖Diagram.vertProj x - c‖ ^ 2 = ρ t))
    (hρ : ∀ t ∈ Set.Icc (0 : ℝ) 1, t ≠ τ → ρ t < 0 ∨ 0 < ρ t ∧ ρ t < r ^ 2) :
    S.IsGeneric := by
  refine (Set.finite_singleton τ).subset ?_
  rintro t ⟨ht, hbad⟩
  by_contra hne
  rcases hρ t ht hne with hneg | ⟨hpos, hlt⟩
  · refine hbad ⟨k, L₀, D₀, hD, Set.ext fun x => ?_⟩
    by_cases hx : x ∈ vertCylinder (Metric.closedBall c r)
    · refine iff_of_false (fun h' => hfar x h' hx) fun h' => ?_
      have h2 := ((hin t ht x hx).1 h').2
      nlinarith [sq_nonneg ‖Diagram.vertProj x - c‖]
    · exact (hout t ht x hx).symm
  · obtain ⟨N, L, D, hDL, hL⟩ := exists_union_circle hD c h (Real.sqrt_pos.2 hpos)
      ((Real.sqrt_le_left hr.le).2 hlt.le) hfar
    refine hbad ⟨N, L, D, hDL, ?_⟩
    rw [hL]
    ext x
    have hiff : ‖Diagram.vertProj x - c‖ ^ 2 = ρ t ↔
        ‖Diagram.vertProj x - c‖ = Real.sqrt (ρ t) := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _), Real.sq_sqrt hpos.le]
    by_cases hx : x ∈ vertCylinder (Metric.closedBall c r)
    · simp only [Set.mem_union, Set.mem_ofPred_eq, hin t ht x hx, hiff]
      exact ⟨fun h' => h'.resolve_left fun h'' => hfar x h'' hx, Or.inr⟩
    · simp only [Set.mem_union, Set.mem_ofPred_eq, hout t ht x hx]
      refine ⟨fun h' => h'.resolve_right fun h'' => hx ?_, Or.inl⟩
      show Diagram.vertProj x ∈ Metric.closedBall c r
      rw [Metric.mem_closedBall, dist_eq_norm, h''.2]
      exact (Real.sqrt_le_left hr.le).2 hlt.le

/-- The elementary cobordism of the birth of a circle is generic. -/
theorem isGeneric_of_isBirthStep {s : MovieStep X Y} (hE : IsBirthStep F G E s) :
    E.IsGeneric := by
  obtain ⟨c, r, h, τ, ρ, hr, hτ0, hτ1, hout, hin, hρ, -⟩ := hE
  refine isGeneric_of_disc F.isProjectionOf E c h hr ρ τ (fun x hx hx' => ?_) hout hin
    fun t ht hne => ?_
  · have h0 := ((hin 0 ⟨le_rfl, zero_le_one⟩ x hx').1 ((mem_carrier_zero E x).2 hx)).2
    nlinarith [(hρ 0 ⟨le_rfl, zero_le_one⟩).1 hτ0, sq_nonneg ‖Diagram.vertProj x - c‖]
  · exact (lt_or_gt_of_ne hne).imp (hρ t ht).1 (hρ t ht).2

/-- The elementary cobordism of the death of a circle is generic. -/
theorem isGeneric_of_isDeathStep {s : MovieStep X Y} (hE : IsDeathStep F G E s) :
    E.IsGeneric := by
  obtain ⟨c, r, h, τ, ρ, hr, hτ0, hτ1, hout, hin, hρ, -⟩ := hE
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  refine isGeneric_of_disc G.isProjectionOf E c h hr ρ τ (fun x hx hx' => ?_)
    (fun t ht x hx => ?_) hin fun t ht hne => ?_
  · have h0 := ((hin 1 h1 x hx').1 ((mem_carrier_one E x).2 hx)).2
    nlinarith [(hρ 1 h1).2 hτ1, sq_nonneg ‖Diagram.vertProj x - c‖]
  · rw [hout t ht x hx, ← hout 1 h1 x hx, mem_carrier_one]
  · exact (lt_or_gt_of_ne hne).symm.imp (hρ t ht).2 (hρ t ht).1

/-- The trace of a family of links that are in general position at all but one time is
generic. -/
theorem isGeneric_of_isTrace
    {Φ : ℝ → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) F.n}
    {e : Fin F.n ≃ Fin G.n} (hΦ : IsTrace F G E Φ e) (t₀ : ℝ)
    (hgen : ∀ t ∈ Set.Icc (0 : ℝ) 1, t ≠ t₀ →
      ∃ D : Diagram.PlaneDiagram F.n, D.IsProjectionOf (Φ t)) :
    E.IsGeneric := by
  refine (Set.finite_singleton t₀).subset ?_
  rintro t ⟨ht, hbad⟩
  by_contra hne
  obtain ⟨D, hD⟩ := hgen t ht hne
  exact hbad ⟨F.n, Φ t, D, hD, Set.ext fun x => (hΦ.2.2.2 t ht x).symm⟩

/-- The elementary cobordism of an isotopy of the plane is generic: no time is exceptional. -/
theorem isGeneric_of_isIsotopyStep {s : MovieStep X Y} (hE : IsIsotopyStep F G E s) :
    E.IsGeneric := by
  obtain ⟨Φ, e, hΦ, hgen, -⟩ := hE
  exact isGeneric_of_isTrace hΦ 0 fun t ht _ => hgen t ht

/-- The elementary cobordism of one Reidemeister move is generic, the time of the move being the
only exception. -/
theorem isGeneric_of_isReidemeisterStep {s : MovieStep X Y}
    (hE : IsReidemeisterStep F G E s) : E.IsGeneric := by
  obtain ⟨Φ, e, D, c, r, t₀, hΦ, -, -, -, hgen, -⟩ := hE
  exact isGeneric_of_isTrace hΦ t₀ fun t ht hne => (hgen t ht).2 hne

/-- A planar isotopy between two frames is generic. -/
theorem isGeneric_of_isPlanarIsotopy {F F' : Frame X} {I : LinkCobordism F.link F'.link}
    (h : IsPlanarIsotopy F F' I) : I.IsGeneric :=
  isGeneric_of_isIsotopyStep h

/-- The elementary cobordism of a step that is not a saddle is generic. -/
theorem isGeneric_of_isRealizedBy {s : MovieStep X Y} (hk : s.kind ≠ MoveKind.saddle)
    (hE : s.IsRealizedBy F G E) : E.IsGeneric := by
  unfold MovieStep.IsRealizedBy at hE
  match hs : s.kind with
  | .isotopy => rw [hs] at hE; exact isGeneric_of_isIsotopyStep hE
  | .reidemeister => rw [hs] at hE; exact isGeneric_of_isReidemeisterStep hE
  | .birth => rw [hs] at hE; exact isGeneric_of_isBirthStep hE
  | .death => rw [hs] at hE; exact isGeneric_of_isDeathStep hE
  | .saddle => exact absurd hs hk

/-- A cobordism that shows a step other than a saddle is moved into generic position by an
isotopy relative to the boundary, onto a cobordism that shows the step too. -/
theorem exists_isGeneric_of_isShownBy {s : MovieStep X Y} (hk : s.kind ≠ MoveKind.saddle)
    (hE : s.IsShownBy F G E) :
    ∃ E' : LinkCobordism F.link G.link, E.IsotopicB E' ∧ E'.IsGeneric ∧ s.IsShownBy F G E' := by
  obtain ⟨F', G', I, E₀, I', hI, hE₀, hI', hiso⟩ := hE
  exact ⟨_, hiso,
    ((isGeneric_of_isPlanarIsotopy hI).stack (isGeneric_of_isRealizedBy hk hE₀)).stack
      (isGeneric_of_isPlanarIsotopy hI'),
    F', G', I, E₀, I', hI, hE₀, hI', isotopicB_refl _⟩

/-- None of the steps of the movie is a saddle. -/
def HasNoSaddle : {X Z : Σ P : Diagram.PD, P.Orientation} → Movie X Z → Prop
  | _, _, @Quiver.Path.nil _ movieQuiver _ => True
  | _, _, @Quiver.Path.cons _ movieQuiver _ _ _ m s => HasNoSaddle m ∧ s.kind ≠ MoveKind.saddle

/-- **Generic position.**  A cobordism that a movie without saddles presents is moved by an
isotopy relative to the boundary onto a cobordism in general position, whose slices are links
with diagrams at all but finitely many times, and which the movie presents with the same
frames. -/
theorem exists_isGeneric_of_represents {m : Movie X Y} (hm : HasNoSaddle m)
    {J : List (Σ Z : Σ P : Diagram.PD, P.Orientation, Frame Z)} {S : LinkCobordism F.link G.link}
    (h : m.Represents F J G S) :
    ∃ S' : LinkCobordism F.link G.link,
      S.IsotopicB S' ∧ S'.IsGeneric ∧ m.Represents F J G S' := by
  induction m generalizing J with
  | nil =>
    obtain ⟨hJ, rfl, hS⟩ := (Movie.represents_nil F G J S).1 h
    exact ⟨_, hS, LinkCobordism.isGeneric_cylinder F.isProjectionOf,
      (Movie.represents_nil F F J _).2 ⟨hJ, rfl, isotopicB_refl _⟩⟩
  | cons m s ih =>
    unfold HasNoSaddle at hm
    obtain ⟨hm, hk⟩ := hm
    cases m with
    | nil =>
      obtain ⟨hJ, hs⟩ := (Movie.represents_single s F J G S).1 h
      obtain ⟨S', hiso, hgen, hs'⟩ := exists_isGeneric_of_isShownBy hk hs
      exact ⟨S', hiso, hgen, (Movie.represents_single s F J G S').2 ⟨hJ, hs'⟩⟩
    | cons m s' =>
      obtain ⟨J', H, S₁, E, hJ, h₁, hs, hS⟩ := (Movie.represents_snoc_snoc m s' s F J G S).1 h
      obtain ⟨S₁', hiso₁, hgen₁, h₁'⟩ := ih hm h₁
      obtain ⟨E', hisoE, hgenE, hs'⟩ := exists_isGeneric_of_isShownBy hk hs
      exact ⟨S₁'.stack E', isotopicB_trans hS (isotopicB_trans (hiso₁.stack_left E)
          (hisoE.stack_right S₁')), hgen₁.stack hgenE,
        (Movie.represents_snoc_snoc m s' s F J G _).2
          ⟨J', H, S₁', E', hJ, h₁', hs', isotopicB_refl _⟩⟩

end FurtherTheory.MovieGeneric
