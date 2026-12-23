/-
The elementary cobordisms of the steps of a movie, seen backwards in time.
-/
import Canon.Knot.Movie
import Canon.Lemmas.Knot.Cobordism.Reverse
import Canon.Lemmas.Diagram.PlaneProjectionEq
import Canon.Lemmas.Diagram.PlaneReindex

/-!
# Steps of a movie seen backwards in time

Every clip of a movie is reversible.  If the link cobordism `E` from the frame `F` to the frame
`G` is the elementary cobordism of a step `s`, then `E` seen backwards in time,
`Knot.LinkCobordism.reverse`, is the elementary cobordism of the step `s` seen backwards,
`Knot.MovieStep.reverse`, from `G` to `F`: an isotopy of the plane and a Reidemeister move are
run backwards, the reverse of a birth is a death, the reverse of a death is a birth, and the
reverse of a saddle is a saddle.

## Main definitions

* `Knot.MoveKind.reverse`: the kind of a change seen backwards.
* `Knot.MovieStep.reverse`: a step seen backwards: the reversed kind and the transposed
  relations.
* `Knot.Movie.reverse`: a movie read backwards.

## Main results

* `Knot.MovieStep.IsRealizedBy.reverse`: the reverse of an elementary cobordism of a step is an
  elementary cobordism of the reversed step.
-/

open scoped Manifold ContDiff

namespace Knot

variable {X Y : Σ P : Diagram.PD, P.Orientation}

/-- The kind of a change seen backwards in time: the reverse of a birth is a death, the reverse
of a death is a birth, and the three other kinds are their own reverses. -/
def MoveKind.reverse : MoveKind → MoveKind
  | .isotopy => .isotopy
  | .reidemeister => .reidemeister
  | .birth => .death
  | .death => .birth
  | .saddle => .saddle

/-- A step of a movie seen backwards in time: the reversed kind, and the four relations read
from the second code to the first one. -/
def MovieStep.reverse (s : MovieStep X Y) : MovieStep Y X :=
  (s.kind.reverse, fun d' d => s.dart d d', fun j' j => s.loop j j', fun j' d => s.dartLoop d j',
    fun d' j => s.loopDart j d')

/-- The kind of a reversed step. -/
theorem MovieStep.kind_reverse (s : MovieStep X Y) : s.reverse.kind = s.kind.reverse := rfl

/-- A step seen backwards twice is the step. -/
theorem MovieStep.reverse_reverse (s : MovieStep X Y) : s.reverse.reverse = s := by
  obtain ⟨k, r⟩ := s
  cases k <;> rfl

/-- At the time `1` the points of a link cobordism are those of its last link. -/
theorem LinkCobordism.mem_carrier_one {n₀ n₁ : ℕ}
    {L₀ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₀}
    {L₁ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₁}
    (E : LinkCobordism L₀ L₁) (x : EuclideanSpace ℝ (Fin 3)) :
    (x, (1 : ℝ)) ∈ E.carrier ↔ x ∈ L₁.carrier := by
  obtain ⟨ε, hε, h⟩ := E.top'
  exact (h 1 (by linarith)).1 x

/-- At the time `0` the points of a link cobordism are those of its first link. -/
theorem LinkCobordism.mem_carrier_zero {n₀ n₁ : ℕ}
    {L₀ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₀}
    {L₁ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₁}
    (E : LinkCobordism L₀ L₁) (x : EuclideanSpace ℝ (Fin 3)) :
    (x, (0 : ℝ)) ∈ E.carrier ↔ x ∈ L₀.carrier := by
  obtain ⟨ε, hε, h⟩ := E.bottom'
  exact (h 0 hε).1 x

/-- The reflection `t ↦ 1 - t` maps the unit interval to itself. -/
theorem one_sub_mem_Icc {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : 1 - t ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨by linarith [ht.2], by linarith [ht.1]⟩

section Static

variable {F : Frame X} {G : Frame Y} {E : LinkCobordism F.link G.link} {s : MovieStep X Y}

/-- A step that keeps what two frames have in common does so when it is seen backwards. -/
theorem TracksStatic.reverse (h : TracksStatic F G s) : TracksStatic G F s.reverse := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨fun d' d => ?_, fun j' j => ?_, fun j' d => ?_, fun d' j => ?_⟩
  · show s.dart d d' ↔ _
    rw [h1]
    exact ⟨fun h => ⟨h.1.symm, h.2.symm⟩, fun h => ⟨h.1.symm, h.2.symm⟩⟩
  · show s.loop j j' ↔ _
    rw [h2]
    exact eq_comm
  · show s.dartLoop d j' ↔ _
    rw [h4, Set.inter_comm]
  · show s.loopDart j d' ↔ _
    rw [h3, Set.inter_comm]

/-- The reverse of the birth of a circle is the death of that circle. -/
theorem IsBirthStep.reverse (hs : IsBirthStep F G E s) : IsDeathStep G F E.reverse s.reverse := by
  obtain ⟨c, r, h, τ, ρ, hr, hτ0, hτ1, hout, hin, hprof, htr⟩ := hs
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  refine ⟨c, r, h, 1 - τ, fun t => ρ (1 - t), hr, by linarith, by linarith,
    fun t ht x hx => ?_, fun t ht x hx => hin (1 - t) (one_sub_mem_Icc ht) x hx,
    fun t ht => ⟨fun h' => ((hprof (1 - t) (one_sub_mem_Icc ht)).2 (by linarith)),
      fun h' => (hprof (1 - t) (one_sub_mem_Icc ht)).1 (by linarith)⟩, htr.reverse⟩
  rw [LinkCobordism.mem_reverse_carrier, hout (1 - t) (one_sub_mem_Icc ht) x hx,
    ← hout 1 h1 x hx, E.mem_carrier_one]

/-- The reverse of the death of a circle is the birth of that circle. -/
theorem IsDeathStep.reverse (hs : IsDeathStep F G E s) : IsBirthStep G F E.reverse s.reverse := by
  obtain ⟨c, r, h, τ, ρ, hr, hτ0, hτ1, hout, hin, hprof, htr⟩ := hs
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  refine ⟨c, r, h, 1 - τ, fun t => ρ (1 - t), hr, by linarith, by linarith,
    fun t ht x hx => ?_, fun t ht x hx => hin (1 - t) (one_sub_mem_Icc ht) x hx,
    fun t ht => ⟨fun h' => ((hprof (1 - t) (one_sub_mem_Icc ht)).2 (by linarith)),
      fun h' => (hprof (1 - t) (one_sub_mem_Icc ht)).1 (by linarith)⟩, htr.reverse⟩
  rw [LinkCobordism.mem_reverse_carrier, hout (1 - t) (one_sub_mem_Icc ht) x hx,
    ← hout 1 h1 x hx, E.mem_carrier_one]

/-- The reverse of a saddle is a saddle. -/
theorem IsSaddleStep.reverse (hs : IsSaddleStep F G E s) :
    IsSaddleStep G F E.reverse s.reverse := by
  obtain ⟨e, h, τ, γ, hτ0, hτ1, hout, hin, hlt, hshape, htr⟩ := hs
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  refine ⟨e, h, 1 - τ, fun q t => γ q (1 - t), by linarith, by linarith,
    fun t ht x hx => ?_, fun t ht x hx => hin (1 - t) (one_sub_mem_Icc ht) x hx,
    fun t ht q hq => hlt (1 - t) (one_sub_mem_Icc ht) q hq, ?_, htr.reverse⟩
  · rw [LinkCobordism.mem_reverse_carrier, hout (1 - t) (one_sub_mem_Icc ht) x hx,
      ← hout 1 h1 x hx, E.mem_carrier_one]
  · rcases hshape with hsh | hsh
    · exact Or.inr fun t ht => ⟨fun h' => (hsh (1 - t) (one_sub_mem_Icc ht)).2 (by linarith),
        fun h' => (hsh (1 - t) (one_sub_mem_Icc ht)).1 (by linarith)⟩
    · exact Or.inl fun t ht => ⟨fun h' => (hsh (1 - t) (one_sub_mem_Icc ht)).2 (by linarith),
        fun h' => (hsh (1 - t) (one_sub_mem_Icc ht)).1 (by linarith)⟩

end Static

section Family

variable {F : Frame X} {G : Frame Y}
  {Φ : ℝ → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) F.n}
  {Φ' : ℝ → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) G.n}
  {e : Fin F.n ≃ Fin G.n}

/-- A family of links run backwards carries a dart to a dart whenever the family carries the
second to the first. -/
theorem CarriesDart.reverse {d : X.1.Dart} {d' : Y.1.Dart} (h : CarriesDart F G Φ e d d')
    (hΦ : ∀ t i θ, Φ' t i θ = Φ (1 - t) (e.symm i) θ) :
    CarriesDart G F Φ' e.symm d' d := by
  obtain ⟨h1, h2, h3, u, v, hu, hv, hu0, hv0, hu1, hv1, hall⟩ := h
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 hu1
  obtain ⟨l, hl⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 hv1
  have hc1 : e.symm (G.comp d') = F.comp d := by rw [h1, Equiv.symm_apply_apply]
  have hc2 : e.symm (G.comp (Y.1.rot d')) = F.comp (X.1.rot d) := by
    rw [h2, Equiv.symm_apply_apply]
  have hsub : ContinuousOn (fun t : ℝ => 1 - t) (Set.Icc (0 : ℝ) 1) :=
    (continuous_const.sub continuous_id).continuousOn
  have hmaps : Set.MapsTo (fun t : ℝ => 1 - t) (Set.Icc (0 : ℝ) 1) (Set.Icc (0 : ℝ) 1) :=
    fun t ht => one_sub_mem_Icc ht
  refine ⟨hc1.symm, hc2.symm, h3.symm, fun t => u (1 - t) - k * (2 * Real.pi),
    fun t => v (1 - t) - l * (2 * Real.pi), (hu.comp hsub hmaps).sub continuousOn_const,
    (hv.comp hsub hmaps).sub continuousOn_const, ?_, ?_, ?_, ?_, fun t ht => ⟨?_, ?_⟩⟩
  · show u (1 - 0) - k * (2 * Real.pi) = G.par d'
    rw [sub_zero]
    linarith
  · show v (1 - 0) - l * (2 * Real.pi) = G.par (Y.1.rot d')
    rw [sub_zero]
    linarith
  · show ((u (1 - 1) - k * (2 * Real.pi) : ℝ) : Real.Angle) = (F.par d : ℝ)
    rw [sub_self, hu0]
    exact Real.Angle.angle_eq_iff_two_pi_dvd_sub.2 ⟨-k, by push_cast; ring⟩
  · show ((v (1 - 1) - l * (2 * Real.pi) : ℝ) : Real.Angle) = (F.par (X.1.rot d) : ℝ)
    rw [sub_self, hv0]
    exact Real.Angle.angle_eq_iff_two_pi_dvd_sub.2 ⟨-l, by push_cast; ring⟩
  · show Diagram.vertProj (Φ' t (G.comp d') (u (1 - t) - k * (2 * Real.pi))) =
      Diagram.vertProj (Φ' t (G.comp (Y.1.rot d')) (v (1 - t) - l * (2 * Real.pi)))
    rw [hΦ, hΦ, hc1, hc2, ((Φ (1 - t)).periodic _).sub_int_mul_eq,
      ((Φ (1 - t)).periodic _).sub_int_mul_eq]
    exact (hall (1 - t) (one_sub_mem_Icc ht)).1
  · rintro ⟨hcomp, j, hj⟩
    refine (hall (1 - t) (one_sub_mem_Icc ht)).2 ⟨?_, j + k - l, ?_⟩
    · rw [← hc1, ← hc2, hcomp]
    · have hj' : u (1 - t) - k * (2 * Real.pi) - (v (1 - t) - l * (2 * Real.pi)) =
          j * (2 * Real.pi) := hj
      push_cast
      linarith

/-- The family `Φ` is the family `Φ'` run backwards, if `Φ'` is `Φ` run backwards. -/
theorem apply_eq_of_reverse (hΦ : ∀ t i θ, Φ' t i θ = Φ (1 - t) (e.symm i) θ) (t : ℝ)
    (i : Fin F.n) (θ : ℝ) : Φ t i θ = Φ' (1 - t) (e i) θ := by
  rw [hΦ, sub_sub_cancel, Equiv.symm_apply_apply]

/-- A family of links run backwards carries a dart to a dart exactly when the family carries the
second to the first. -/
theorem carriesDart_reverse_iff (hΦ : ∀ t i θ, Φ' t i θ = Φ (1 - t) (e.symm i) θ)
    (d : X.1.Dart) (d' : Y.1.Dart) :
    CarriesDart G F Φ' e.symm d' d ↔ CarriesDart F G Φ e d d' :=
  ⟨fun h => h.reverse (e := e.symm) (apply_eq_of_reverse hΦ), fun h => h.reverse hΦ⟩

/-- A step that follows a family of links follows, seen backwards, the family run backwards. -/
theorem TracksFamily.reverse {s : MovieStep X Y} (h : TracksFamily F G Φ e s)
    (hΦ : ∀ t i θ, Φ' t i θ = Φ (1 - t) (e.symm i) θ) :
    TracksFamily G F Φ' e.symm s.reverse := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨fun d' d => ?_, fun j' j => ?_, fun j' d => ?_, fun d' j => ?_⟩
  · show s.dart d d' ↔ _
    rw [h1, carriesDart_reverse_iff hΦ]
  · show s.loop j j' ↔ _
    rw [h2, Equiv.eq_symm_apply]
    exact eq_comm
  · show s.dartLoop d j' ↔ _
    rw [h4, Equiv.eq_symm_apply]
    exact eq_comm
  · show s.loopDart j d' ↔ _
    rw [h3, Equiv.eq_symm_apply]
    exact eq_comm

/-- The points of a link of the family run backwards. -/
theorem carrier_eq_of_reverse (hΦ : ∀ t i θ, Φ' t i θ = Φ (1 - t) (e.symm i) θ) (t : ℝ) :
    (Φ' t).carrier = (Φ (1 - t)).carrier := by
  ext x
  constructor
  · intro hx
    obtain ⟨i, θ, rfl⟩ := Set.mem_iUnion.1 hx
    rw [hΦ]
    exact Set.mem_iUnion.2 ⟨_, θ, rfl⟩
  · intro hx
    obtain ⟨i, θ, rfl⟩ := Set.mem_iUnion.1 hx
    refine Set.mem_iUnion.2 ⟨e i, θ, ?_⟩
    show Φ' t (e i) θ = _
    rw [hΦ, Equiv.symm_apply_apply]

/-- The reverse of the trace of a family of links is the trace of the family run backwards. -/
theorem IsTrace.reverse {E : LinkCobordism F.link G.link} (h : IsTrace F G E Φ e)
    (hΦ : ∀ t i θ, Φ' t i θ = Φ (1 - t) (e.symm i) θ) :
    IsTrace G F E.reverse Φ' e.symm := by
  obtain ⟨hsm, h0, h1, hlev⟩ := h
  refine ⟨fun i => ?_, ?_, fun i θ => ?_, fun t ht x => ?_⟩
  · have he : (fun p : ℝ × ℝ => Φ' p.1 i p.2) =
        (fun p : ℝ × ℝ => Φ p.1 (e.symm i) p.2) ∘ fun p : ℝ × ℝ => (1 - p.1, p.2) := by
      funext p
      exact hΦ p.1 i p.2
    rw [he]
    exact (hsm _).comp ((contDiff_const.sub contDiff_fst).prodMk contDiff_snd)
  · refine Link.ext fun i θ => ?_
    rw [hΦ, sub_zero, h1, Equiv.apply_symm_apply]
  · rw [hΦ, sub_self, h0]
  · rw [LinkCobordism.mem_reverse_carrier, hlev (1 - t) (one_sub_mem_Icc ht) x,
      carrier_eq_of_reverse hΦ]

end Family

/-- The third Reidemeister move is its own reverse: if a strand is moved across a crossing from
`D` to `D'`, it is moved back across it from `D'` to `D`. -/
theorem _root_.Diagram.PlaneDiagram.SlidesTriangle.symm {n : ℕ} {D D' : Diagram.PlaneDiagram n}
    {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ} {i j k : Fin n} {a b a' b' a'' b'' : ℝ}
    {x y z x' y' z' : ℝ × ℝ}
    (h : D.SlidesTriangle D' c r i j k a b a' b' a'' b'' x y z x' y' z') :
    D'.SlidesTriangle D c r i j k a b a' b' a'' b'' x' y' z' x y z := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨fun l u hi hj hk => ⟨(h1 l u hi hj hk).1.symm, (h1 l u hi hj hk).2.symm⟩, h3, h2,
    ?_, ?_, ?_⟩
  · rcases h4 with h | h
    · exact Or.inr ⟨h.2, h.1⟩
    · exact Or.inl ⟨h.2, h.1⟩
  · rcases h5 with h | h
    · exact Or.inr ⟨h.2, h.1⟩
    · exact Or.inl ⟨h.2, h.1⟩
  · rcases h6 with h | h
    · exact Or.inr ⟨h.2, h.1⟩
    · exact Or.inl ⟨h.2, h.1⟩

/-- A link in general position is still so when its components are numbered otherwise, along a
bijection of their numbers. -/
theorem exists_isProjectionOf_sublink {n m : ℕ} (e : Fin m ≃ Fin n)
    {L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    {D : Diagram.PlaneDiagram n} (hD : D.IsProjectionOf L) :
    ∃ D' : Diagram.PlaneDiagram m, D'.IsProjectionOf (L.sublink e.toEmbedding) := by
  obtain rfl : m = n := Fin.equiv_iff_eq.1 ⟨e⟩
  exact ⟨D.reindex e, hD.reindex e⟩

section Steps

variable {F : Frame X} {G : Frame Y} {E : LinkCobordism F.link G.link} {s : MovieStep X Y}

/-- The reverse of an isotopy of the plane is an isotopy of the plane. -/
theorem IsIsotopyStep.reverse (hs : IsIsotopyStep F G E s) :
    IsIsotopyStep G F E.reverse s.reverse := by
  obtain ⟨Φ, e, hT, hgen, htr⟩ := hs
  refine ⟨fun t => (Φ (1 - t)).sublink e.symm.toEmbedding, e.symm,
    hT.reverse fun _ _ _ => rfl, fun t ht => ?_, htr.reverse fun _ _ _ => rfl⟩
  obtain ⟨D, hD⟩ := hgen (1 - t) (one_sub_mem_Icc ht)
  exact exists_isProjectionOf_sublink e.symm hD

/-- The reverse of a Reidemeister move is a Reidemeister move: a kink that was added is
removed, a strand that was pushed over another is pulled back, and a strand that was moved
across a crossing is moved back. -/
theorem IsReidemeisterStep.reverse (hs : IsReidemeisterStep F G E s) :
    IsReidemeisterStep G F E.reverse s.reverse := by
  obtain ⟨Φ, e, D₁, c, r, t₀, hT, hD₁, ht₀, ht₁, hreg, hcyl, hmove, htr⟩ := hs
  have h1 := hT.2.2.1
  have h0 := hT.2.1
  have hT' := hT.reverse (Φ' := fun t => (Φ (1 - t)).sublink e.symm.toEmbedding)
    fun _ _ _ => rfl
  have htr' := htr.reverse (Φ' := fun t => (Φ (1 - t)).sublink e.symm.toEmbedding)
    fun _ _ _ => rfl
  rcases F with ⟨n, L, D, hD, comp, par, hm, loop⟩
  rcases G with ⟨m, L', D', hD', comp', par', hm', loop'⟩
  dsimp only at e h0 h1 hreg hcyl hmove hD₁ Φ D₁
  obtain rfl : n = m := Fin.equiv_iff_eq.1 ⟨e⟩
  have hL' : Φ 1 = L'.reindex e := Link.ext fun i θ => h1 i θ
  rw [hL'] at hD₁
  have hDD : D₁ = D'.reindex e := hD₁.diagram_eq (hD'.reindex e)
  subst hDD
  have hback : (D'.reindex e).reindex e.symm = D' := by
    rw [Diagram.PlaneDiagram.reindex_reindex]
    have : e * e.symm = 1 := by
      ext i
      simp
    rw [this, Diagram.PlaneDiagram.reindex_one]
  have h1I : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  refine ⟨fun t => (Φ (1 - t)).sublink e.symm.toEmbedding, e.symm, D.reindex e.symm, c, r,
    1 - t₀, hT', ?_, by linarith, by linarith, fun t ht => ?_, fun t ht i θ => ?_, ?_, htr'⟩
  · show (D.reindex e.symm).IsProjectionOf ((Φ (1 - 1)).reindex e.symm)
    rw [sub_self, h0]
    exact hD.reindex e.symm
  · have hΦ : ((Φ (1 - t)).sublink e.symm.toEmbedding).reindex e = Φ (1 - t) :=
      Link.ext fun i θ => by
        show Φ (1 - t) (e.symm (e i)) θ = _
        rw [Equiv.symm_apply_apply]
    have hiff : (∃ D₂ : Diagram.PlaneDiagram n,
        D₂.IsProjectionOf ((Φ (1 - t)).sublink e.symm.toEmbedding)) ↔
        ∃ D₂ : Diagram.PlaneDiagram n, D₂.IsProjectionOf (Φ (1 - t)) := by
      constructor
      · rintro ⟨D₂, hD₂⟩
        have h := hD₂.reindex e
        rw [hΦ] at h
        exact ⟨_, h⟩
      · rintro ⟨D₂, hD₂⟩
        exact ⟨D₂.reindex e.symm, hD₂.reindex e.symm⟩
    refine hiff.trans ((hreg (1 - t) (one_sub_mem_Icc ht)).trans (not_congr ?_))
    constructor <;> intro h <;> linarith
  · have hc1 := hcyl 1 h1I (e.symm i) θ
    have hct := hcyl (1 - t) (one_sub_mem_Icc ht) (e.symm i) θ
    have e1 : Φ 1 (e.symm i) θ = L' i θ := by rw [h1, Equiv.apply_symm_apply]
    show (L' i θ ∉ vertCylinder (Metric.closedBall c r) →
        Φ (1 - t) (e.symm i) θ = L' i θ) ∧
      (L' i θ ∈ vertCylinder (Metric.closedBall c r) →
        Φ (1 - t) (e.symm i) θ ∈ vertCylinder (Metric.closedBall c r))
    by_cases hin : L (e.symm i) θ ∈ vertCylinder (Metric.closedBall c r)
    · have h2 := hc1.2 hin
      rw [e1] at h2
      exact ⟨fun h => absurd h2 h, fun _ => hct.2 hin⟩
    · have e2 : L' i θ = L (e.symm i) θ := by rw [← e1, hc1.1 hin]
      rw [e2]
      exact ⟨fun _ => hct.1 hin, fun h => absurd h hin⟩
  · show (∃ i a b u v, D'.AddsKink (D.reindex e.symm) c r i a b u v ∨
        (D.reindex e.symm).AddsKink D' c r i a b u v) ∨
      (∃ i j a b a' b' p q, D'.AddsBigon (D.reindex e.symm) c r i j a b a' b' p q ∨
        (D.reindex e.symm).AddsBigon D' c r i j a b a' b' p q) ∨
      ∃ i j k a b a' b' a'' b'' x y z x' y' z',
        D'.SlidesTriangle (D.reindex e.symm) c r i j k a b a' b' a'' b'' x y z x' y' z'
    rcases hmove with ⟨i, a, b, u, v, h | h⟩ | ⟨i, j, a, b, a', b', p, q, h | h⟩ |
      ⟨i, j, k, a, b, a', b', a'', b'', x, y, z, x', y', z', h⟩
    · have h' := h.reindex e.symm
      rw [hback] at h'
      exact Or.inl ⟨_, a, b, u, v, Or.inr h'⟩
    · have h' := h.reindex e.symm
      rw [hback] at h'
      exact Or.inl ⟨_, a, b, u, v, Or.inl h'⟩
    · have h' := h.reindex e.symm
      rw [hback] at h'
      exact Or.inr (Or.inl ⟨_, _, a, b, a', b', p, q, Or.inr h'⟩)
    · have h' := h.reindex e.symm
      rw [hback] at h'
      exact Or.inr (Or.inl ⟨_, _, a, b, a', b', p, q, Or.inl h'⟩)
    · have h' := h.symm.reindex e.symm
      rw [hback] at h'
      exact Or.inr (Or.inr ⟨_, _, _, a, b, a', b', a'', b'', x', y', z', x, y, z, h'⟩)

/-- Every clip is reversible: the reverse of an elementary cobordism of a step, from the frame
`F` to the frame `G`, is an elementary cobordism of the reversed step, from `G` to `F`. -/
theorem MovieStep.IsRealizedBy.reverse (h : s.IsRealizedBy F G E) :
    s.reverse.IsRealizedBy G F E.reverse := by
  obtain ⟨k, rel⟩ := s
  cases k
  · exact IsIsotopyStep.reverse (s := (MoveKind.isotopy, rel)) h
  · exact IsReidemeisterStep.reverse (s := (MoveKind.reidemeister, rel)) h
  · exact IsBirthStep.reverse (s := (MoveKind.birth, rel)) h
  · exact IsDeathStep.reverse (s := (MoveKind.death, rel)) h
  · exact IsSaddleStep.reverse (s := (MoveKind.saddle, rel)) h

end Steps

/-- A movie read backwards: its frames in the opposite order, with every step seen backwards. -/
def Movie.reverse : {X Y : Σ P : Diagram.PD, P.Orientation} → Movie X Y → Movie Y X
  | _, _, @Quiver.Path.nil _ movieQuiver _ => Movie.nil _
  | _, _, @Quiver.Path.cons _ movieQuiver _ _ _ m s =>
    @Quiver.Path.comp _ movieQuiver _ _ _ ((Movie.nil _).snoc s.reverse) (Movie.reverse m)

/-- The movie without a step, read backwards, is the movie without a step. -/
theorem Movie.reverse_nil (X : Σ P : Diagram.PD, P.Orientation) :
    (Movie.nil X).reverse = Movie.nil X := by
  rw [Movie.reverse]

/-- A movie followed by a step, read backwards, is the reversed step followed by the movie read
backwards. -/
theorem Movie.reverse_snoc {X Y Z : Σ P : Diagram.PD, P.Orientation} (m : Movie X Y)
    (s : MovieStep Y Z) :
    (m.snoc s).reverse =
      @Quiver.Path.comp _ movieQuiver _ _ _ ((Movie.nil _).snoc s.reverse) m.reverse := by
  rw [Movie.reverse]

end Knot
