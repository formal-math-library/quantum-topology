import Canon.Lemmas.Diagram.PlaneReindex
import Canon.Lemmas.Knot.Concordance.Death
import Canon.Lemmas.Links.Proofs.Diagram.PlaneBirth
import Canon.Lemmas.Links.Proofs.Diagram.PlaneSaddle

/-!
# Movies of plane diagrams, in two forms

A movie `Published.LinkMovie.PlaneMovie` is a path of elementary steps
`Published.LinkMovie.IsElementaryStep`, each of them an isotopy of the plane, a Reidemeister move, a
birth, a death or a saddle; the numbers of the curves play no role. A movie `Diagram.PlaneMovie` has
longer steps `Diagram.PlaneStep`, each of them a chain of isotopies and Reidemeister moves with at
most one birth, death or saddle in between, and its isotopies keep the numbers of the curves.

Both kinds of steps and of movies lead from a diagram to the same diagrams, up to a renumbering of
the last one, with the same births, deaths and saddles in the same order, and the Euler
characteristics of the surfaces agree.

## Main definitions

* `Published.Links.PlaneMovie.morseMoves`: the births, deaths and saddles of a movie
  `Published.LinkMovie.PlaneMovie`.
* `Published.Links.PlaneMovie.stepMoves`, `Published.Links.PlaneMovie.movieMoves`: those of a step
  `Diagram.PlaneStep` and of a movie `Diagram.PlaneMovie`.

## Main results

* `Published.Links.PlaneMovie.exists_planeStep_iff`: the steps agree.
* `Published.Links.PlaneMovie.exists_planeMovie_iff`: the movies agree.
* `Published.Links.PlaneMovie.planeStep_euler_eq`, `Published.Links.PlaneMovie.planeMovie_euler_eq`:
  the Euler characteristics agree.
-/

open Set Metric Diagram Diagram.PlaneDiagram Knot

namespace Published.Links.PlaneMovie

variable {n m : ℕ}

/-! ### Renumbering -/

section Reindex

variable {D D' : PlaneDiagram n} {E : PlaneDiagram m} {x : EuclideanSpace ℝ (Fin 2)} {r : ℝ}

/-- A diagram with its curves in another order is the same picture. -/
theorem isRenumbered_reindex (D : PlaneDiagram n) (σ : Equiv.Perm (Fin n)) :
    PlanePicture.IsRenumbered D (D.reindex σ) :=
  ⟨σ, fun _ => id, fun _ => isCircleReparam_id, fun _ _ => ⟨rfl, Iff.rfl⟩⟩

/-- Two diagrams that are the same picture differ by an isotopy of the plane that keeps the numbers
of the curves, after a renumbering of the first. -/
theorem exists_numberedIsotopic (h : PlanePicture.IsRenumbered D D') :
    ∃ σ : Equiv.Perm (Fin n), (D.reindex σ).NumberedIsotopic D' := by
  obtain ⟨σ, φ, hφ, hD⟩ := h
  exact ⟨σ, φ, hφ, ⟨inferInstance, inferInstance, fun _ => Diffeomorph.refl _ _ _, contMDiff_snd,
    rfl, funext fun x => (hD x.1 x.2).1.symm⟩, fun i t => (hD i t).2⟩

/-- The renumbering can be moved to the second diagram. -/
theorem numberedIsotopic_reindex_inv {σ : Equiv.Perm (Fin n)}
    (h : (D.reindex σ).NumberedIsotopic D') : D.NumberedIsotopic (D'.reindex σ⁻¹) := by
  have h1 := h.reindex σ⁻¹
  rwa [reindex_reindex, mul_inv_cancel, reindex_one] at h1

/-- Two diagrams that differ by a Reidemeister move do so when both are renumbered in the same
way. -/
theorem isReidemeisterMove_reindex (h : D.IsReidemeisterMove D') (σ : Equiv.Perm (Fin n)) :
    (D.reindex σ).IsReidemeisterMove (D'.reindex σ) := by
  rcases h with (⟨c, r, i, a, b, s, t, h⟩ | ⟨c, r, i, a, b, s, t, h⟩) |
    (⟨c, r, i, j, a, b, a', b', p, q, h⟩ | ⟨c, r, i, j, a, b, a', b', p, q, h⟩) |
    ⟨c, r, i, j, k, a, b, a', b', a'', b'', x, y, z, x', y', z', h⟩
  · exact Or.inl (Or.inl ⟨c, r, _, a, b, s, t, h.reindex σ⟩)
  · exact Or.inl (Or.inr ⟨c, r, _, a, b, s, t, h.reindex σ⟩)
  · exact Or.inr (Or.inl (Or.inl ⟨c, r, _, _, a, b, a', b', p, q, h.reindex σ⟩))
  · exact Or.inr (Or.inl (Or.inr ⟨c, r, _, _, a, b, a', b', p, q, h.reindex σ⟩))
  · exact Or.inr (Or.inr ⟨c, r, _, _, _, a, b, a', b', a'', b'', x, y, z, x', y', z',
      h.reindex σ⟩)

/-- Every Reidemeister move is a move of some oriented form, so a chain that keeps the numbers. -/
theorem numberedEquivalentWithin_of_isReidemeisterMove (h : D.IsReidemeisterMove D') :
    D.NumberedEquivalentWithin univ D' := by
  rcases h with h | h | ⟨c, r, i, j, k, a, b, a', b', a'', b'', x, y, z, x', y', z', h⟩
  · exact h.numberedEquivalentWithin fun _ => mem_univ _
  · exact h.numberedEquivalentWithin fun _ => mem_univ _
  · classical
    have hf : IsForwardMove (.inr (.inr (decide (0 < planeDet (deriv (D i) x.1) (deriv (D j) x.2)),
        decide (0 < planeDet (deriv (D i) y.1) (deriv (D k) y.2)),
        decide (0 < planeDet (deriv (D j) z.1) (deriv (D k) z.2))))) D D' :=
      ⟨c, r, i, j, k, a, b, a', b', a'', b'', x, y, z, x', y', z', h, decide_eq_true_iff,
        decide_eq_true_iff, decide_eq_true_iff⟩
    exact hf.numberedEquivalentWithin (mem_univ _)

/-- A birth stays a birth when the curves of the first diagram are renumbered. -/
theorem isBirthIn_reindex (h : LinkMovie.IsBirthIn x r D E) (σ : Equiv.Perm (Fin n)) :
    LinkMovie.IsBirthIn x r (D.reindex σ) E := by
  obtain ⟨hoff, hi, hag, hag'⟩ := h
  obtain ⟨hr, hr'⟩ := PlanePicture.agreeOutside_zero_iff (c := x).2 (isRenumbered_reindex D σ)
  exact ⟨fun i t => hoff (σ i) t, hi,
    PlaneBirth.runsAlongOutside_trans (PlaneBirth.runsAlongOutside_of_zero hr') hag,
    PlaneBirth.runsAlongOutside_trans hag' (PlaneBirth.runsAlongOutside_of_zero hr)⟩

/-- A saddle stays a saddle when the curves of the first diagram are renumbered. -/
theorem isSaddleIn_reindex (h : LinkMovie.IsSaddleIn x r D E) (σ : Equiv.Perm (Fin n)) :
    LinkMovie.IsSaddleIn x r (D.reindex σ) E := by
  obtain ⟨hdis, ⟨i₁, i₂, a₁, b₁, a₂, b₂, j₁, j₂, s₁, t₁, s₂, t₂, ⟨g1, g2, g3, g4, g5, g6⟩, hD', h1,
    h2, h3, h4⟩, hag, hag'⟩ := h
  obtain ⟨hr, hr'⟩ := PlanePicture.agreeOutside_zero_iff (c := x).2 (isRenumbered_reindex D σ)
  refine ⟨by rwa [crossings_reindex], ⟨σ.symm i₁, σ.symm i₂, a₁, b₁, a₂, b₂, j₁, j₂, s₁, t₁, s₂, t₂,
    ⟨g1, g2, g3, g4, fun l u => ?_, ?_⟩, hD', ?_, ?_, ?_, ?_⟩,
    PlaneBirth.runsAlongOutside_trans (PlaneBirth.runsAlongOutside_of_zero hr') hag,
    PlaneBirth.runsAlongOutside_trans hag' (PlaneBirth.runsAlongOutside_of_zero hr)⟩
  · rw [onArc_symm_apply, onArc_symm_apply]
    exact g5 (σ l) u
  · simp only [onArc_symm_apply, inArc_symm_apply]
    exact g6.reindex σ
  all_goals rwa [reindex_symm_apply]

end Reindex

/-! ### The Morse moves -/

/-- The list of the births, deaths and saddles of one elementary step. -/
def morse : MoveKind → List MoveKind
  | .isotopy => []
  | .reidemeister => []
  | .birth => [.birth]
  | .death => [.death]
  | .saddle => [.saddle]

/-- The births, deaths and saddles of a movie in the form of `Published.LinkMovie.PlaneMovie`, in
their order. -/
def morseMoves {X : Σ n, PlaneDiagram n} :
    ∀ {Y : Σ n, PlaneDiagram n}, LinkMovie.PlaneMovie X Y → List MoveKind
  | _, @Quiver.Path.nil _ LinkMovie.planeMovieQuiver _ => []
  | _, @Quiver.Path.cons _ LinkMovie.planeMovieQuiver _ _ _ p s => morseMoves p ++ morse s.1

/-- The birth, death or saddle of a step in the form of `Diagram.PlaneStep`, if there is one. -/
def stepMoves : {X Y : PlaneLevel} → PlaneStep X Y → List MoveKind
  | _, _, .chain _ => []
  | _, _, .birth _ _ _ _ _ _ => [.birth]
  | _, _, .death _ _ _ _ _ _ => [.death]
  | _, _, .saddle _ _ _ _ _ => [.saddle]

/-- The births, deaths and saddles of a movie in the form of `Diagram.PlaneMovie`, in their
order. -/
def movieMoves (M : Diagram.PlaneMovie) : List MoveKind :=
  (List.ofFn fun i => stepMoves (M.step i)).flatten

/-! ### From elementary steps to steps -/

/-- An elementary step, after any renumbering of its first diagram, is a step in the form of
`Diagram.PlaneStep` to a renumbering of its second diagram. -/
theorem exists_planeStep {k : MoveKind} {X Y : Σ n, PlaneDiagram n}
    (h : LinkMovie.IsElementaryStep k X Y) (σ : Equiv.Perm (Fin X.1)) :
    ∃ (τ : Equiv.Perm (Fin Y.1)) (s : PlaneStep ⟨X.1, X.2.reindex σ⟩ ⟨Y.1, Y.2.reindex τ⟩),
      stepMoves s = morse k := by
  cases h with
  | isotopy h =>
    obtain ⟨τ, h'⟩ := (planeIsotopic_reindex _ σ).symm.trans h
    exact ⟨τ⁻¹, .chain (numberedIsotopic_reindex_inv h').numberedEquivalentWithin, rfl⟩
  | reidemeister h =>
    exact ⟨σ, .chain (numberedEquivalentWithin_of_isReidemeisterMove
      (isReidemeisterMove_reindex h σ)), rfl⟩
  | @birth n m D D' c r h =>
    obtain ⟨E, j₀, hE, hED⟩ := PlaneBirth.isBirthIn_iff.1 (isBirthIn_reindex h σ)
    obtain rfl : m = n + 1 := by
      obtain ⟨e, -⟩ := hED
      simpa using Fintype.card_congr e
    obtain ⟨τ, hτ⟩ := exists_numberedIsotopic hED
    exact ⟨τ⁻¹, .birth j₀ c r (.refl _ _) hE
      (numberedIsotopic_reindex_inv hτ).numberedEquivalentWithin, rfl⟩
  | @death n m D D' c r h =>
    obtain ⟨E, j₀, hE, hED⟩ := PlaneBirth.isBirthIn_iff.1
      (PlaneBirth.isBirthIn_of_isRenumbered h (isRenumbered_reindex D σ))
    obtain rfl : n = m + 1 := by
      obtain ⟨e, -⟩ := hED
      simpa using Fintype.card_congr e
    obtain ⟨τ, hτ⟩ := exists_numberedIsotopic hED
    obtain ⟨π, -, hπ⟩ := hE.reindex τ
    exact ⟨π, .death (τ.symm j₀) c r hτ.symm.numberedEquivalentWithin hπ (.refl _ _), rfl⟩
  | @saddle n m D D' c r h =>
    have h1 : D'.NumberedEquivalentWithin univ (D'.reindex 1) := by
      rw [reindex_one]
      exact .refl _ _
    exact ⟨1, .saddle c r (.refl _ _) (PlaneSaddle.isSaddleIn_iff.1 (isSaddleIn_reindex h σ)) h1,
      rfl⟩

/-! ### From steps to elementary steps -/

/-- The Morse moves of two movies played one after the other. -/
theorem morseMoves_comp {X Y Z : Σ n, PlaneDiagram n} (p : LinkMovie.PlaneMovie X Y)
    (q : LinkMovie.PlaneMovie Y Z) :
    morseMoves (@Quiver.Path.comp _ LinkMovie.planeMovieQuiver _ _ _ p q) =
      morseMoves p ++ morseMoves q := by
  induction q with
  | nil => exact (List.append_nil _).symm
  | cons q s ih => exact (congrArg (· ++ morse s.1) ih).trans (List.append_assoc _ _ _)

/-- The movie of one elementary step. -/
def single {k : MoveKind} {X Y : Σ n, PlaneDiagram n} (h : LinkMovie.IsElementaryStep k X Y) :
    LinkMovie.PlaneMovie X Y :=
  @Quiver.Path.cons _ LinkMovie.planeMovieQuiver _ _ _
    (@Quiver.Path.nil _ LinkMovie.planeMovieQuiver _) ⟨k, h⟩

/-- A chain of isotopies and Reidemeister moves is a movie without births, deaths and saddles. -/
theorem exists_path_of_numberedEquivalentWithin {D D' : PlaneDiagram n}
    (h : D.NumberedEquivalentWithin univ D') :
    ∃ p : LinkMovie.PlaneMovie ⟨n, D⟩ ⟨n, D'⟩, morseMoves p = [] := by
  have h1 := reidemeisterEquivalent_iff_reflTransGen.1
    h.orientedReidemeisterEquivalent.toReidemeisterEquivalent
  clear h
  induction h1 with
  | refl => exact ⟨@Quiver.Path.nil _ LinkMovie.planeMovieQuiver _, rfl⟩
  | tail _ hstep ih =>
    obtain ⟨p, hp⟩ := ih
    rcases hstep with h2 | h2
    · refine ⟨@Quiver.Path.comp _ LinkMovie.planeMovieQuiver _ _ _ p (single (.isotopy h2)), ?_⟩
      rw [morseMoves_comp, hp]
      rfl
    · refine ⟨@Quiver.Path.comp _ LinkMovie.planeMovieQuiver _ _ _ p
        (single (.reidemeister h2)), ?_⟩
      rw [morseMoves_comp, hp]
      rfl

/-- A step in the form of `Diagram.PlaneStep` is a movie of elementary steps with the same births,
deaths and saddles. -/
theorem exists_path {X Y : PlaneLevel} (s : PlaneStep X Y) :
    ∃ p : LinkMovie.PlaneMovie X Y, morseMoves p = stepMoves s := by
  -- a chain, one elementary step and a chain
  have key : ∀ {n m : ℕ} {D₀ D : PlaneDiagram n} {D' D₁ : PlaneDiagram m} {k : MoveKind},
      D₀.NumberedEquivalentWithin univ D → LinkMovie.IsElementaryStep k ⟨n, D⟩ ⟨m, D'⟩ →
      D'.NumberedEquivalentWithin univ D₁ →
      ∃ p : LinkMovie.PlaneMovie ⟨n, D₀⟩ ⟨m, D₁⟩, morseMoves p = morse k := by
    intro n m D₀ D D' D₁ k h₀ h h₁
    obtain ⟨p, hp⟩ := exists_path_of_numberedEquivalentWithin h₀
    obtain ⟨q, hq⟩ := exists_path_of_numberedEquivalentWithin h₁
    refine ⟨@Quiver.Path.comp _ LinkMovie.planeMovieQuiver _ _ _
      (@Quiver.Path.comp _ LinkMovie.planeMovieQuiver _ _ _ p (single h)) q, ?_⟩
    rw [morseMoves_comp, morseMoves_comp, hp, hq, List.append_nil, List.nil_append]
    rfl
  cases s with
  | chain h => exact exists_path_of_numberedEquivalentWithin h
  | birth j₀ x r h₀ h h₁ => exact key h₀ (.birth (PlaneBirth.isBirthIn_of_isBirthIn h)) h₁
  | death j₀ x r h₀ h h₁ => exact key h₀ (.death (PlaneBirth.isBirthIn_of_isBirthIn h)) h₁
  | saddle x r h₀ h h₁ => exact key h₀ (.saddle (PlaneSaddle.isSaddleIn_iff.2 h)) h₁

/-- A renumbering is a movie without births, deaths and saddles. -/
theorem exists_path_reindex (Y : Σ n, PlaneDiagram n) (σ : Equiv.Perm (Fin Y.1)) :
    ∃ p : LinkMovie.PlaneMovie ⟨Y.1, Y.2.reindex σ⟩ Y, morseMoves p = [] :=
  ⟨single (.isotopy (planeIsotopic_reindex Y.2 σ).symm), rfl⟩

/-! ### Steps -/

/-- Two steps of which one is a chain make one step. -/
theorem exists_comp {X Y Z : PlaneLevel} (s : PlaneStep X Y) (t : PlaneStep Y Z)
    (hlen : (stepMoves s ++ stepMoves t).length ≤ 1) :
    ∃ u : PlaneStep X Z, stepMoves u = stepMoves s ++ stepMoves t := by
  cases s with
  | chain h' =>
    cases t with
    | chain h₁ => exact ⟨.chain (h'.trans h₁), rfl⟩
    | birth j₀ x r h₀ h h₁ => exact ⟨.birth j₀ x r (h'.trans h₀) h h₁, rfl⟩
    | death j₀ x r h₀ h h₁ => exact ⟨.death j₀ x r (h'.trans h₀) h h₁, rfl⟩
    | saddle x r h₀ h h₁ => exact ⟨.saddle x r (h'.trans h₀) h h₁, rfl⟩
  | birth j₀ x r h₀ h h₁ =>
    cases t with
    | chain h' => exact ⟨.birth j₀ x r h₀ h (h₁.trans h'), rfl⟩
    | _ => exact absurd hlen (by simp [stepMoves])
  | death j₀ x r h₀ h h₁ =>
    cases t with
    | chain h' => exact ⟨.death j₀ x r h₀ h (h₁.trans h'), rfl⟩
    | _ => exact absurd hlen (by simp [stepMoves])
  | saddle x r h₀ h h₁ =>
    cases t with
    | chain h' => exact ⟨.saddle x r h₀ h (h₁.trans h'), rfl⟩
    | _ => exact absurd hlen (by simp [stepMoves])

/-- **The steps of movies.**  From `X` to a renumbering of `Y` there is a step
`Diagram.PlaneStep` exactly if elementary steps `Published.LinkMovie.IsElementaryStep` lead from `X`
to `Y` of which at most one is a birth, a death or a saddle, and it is then the same one. -/
theorem exists_planeStep_iff {X Y : Σ n, PlaneDiagram n} {κ : List MoveKind} (hκ : κ.length ≤ 1) :
    (∃ (σ : Equiv.Perm (Fin Y.1)) (s : PlaneStep X ⟨Y.1, Y.2.reindex σ⟩), stepMoves s = κ) ↔
      ∃ p : LinkMovie.PlaneMovie X Y, morseMoves p = κ := by
  constructor
  · rintro ⟨σ, s, rfl⟩
    obtain ⟨p, hp⟩ := exists_path s
    obtain ⟨q, hq⟩ := exists_path_reindex Y σ
    exact ⟨@Quiver.Path.comp _ LinkMovie.planeMovieQuiver _ _ _ p q, by
      rw [morseMoves_comp, hp, hq, List.append_nil]⟩
  · rintro ⟨p, rfl⟩
    induction p with
    | nil =>
      have h1 : X.2.NumberedEquivalentWithin univ (X.2.reindex 1) := by
        rw [reindex_one]
        exact .refl _ _
      exact ⟨1, .chain h1, rfl⟩
    | cons p s ih =>
      have hκ' : (morseMoves p ++ morse s.1).length ≤ 1 := hκ
      obtain ⟨σ, t, ht⟩ := ih (by
        rw [List.length_append] at hκ'
        omega)
      obtain ⟨τ, t', ht'⟩ := exists_planeStep s.2 σ
      obtain ⟨u, hu⟩ := exists_comp t t' (by rwa [ht, ht'])
      exact ⟨τ, u, hu.trans (by rw [ht, ht']; rfl)⟩

/-! ### Movies -/

/-- The step `s` with other names for its levels. -/
def castStep {X X' Y Y' : PlaneLevel} (hX : X = X') (hY : Y = Y') (s : PlaneStep X Y) :
    PlaneStep X' Y' :=
  hX ▸ hY ▸ s

/-- Other names for the levels do not change the birth, death or saddle. -/
theorem stepMoves_castStep {X X' Y Y' : PlaneLevel} (hX : X = X') (hY : Y = Y')
    (s : PlaneStep X Y) : stepMoves (castStep hX hY s) = stepMoves s := by
  subst hX hY
  rfl

/-- A movie can be continued by a step. -/
theorem exists_snoc (M : Diagram.PlaneMovie) {Y : PlaneLevel}
    (s : PlaneStep (M.level (Fin.last M.length)) Y) :
    ∃ M' : Diagram.PlaneMovie, M'.level 0 = M.level 0 ∧ M'.level (Fin.last M'.length) = Y ∧
      movieMoves M' = movieMoves M ++ stepMoves s := by
  set L : Fin (M.length + 1 + 1) → PlaneLevel := Fin.snoc (α := fun _ => PlaneLevel) M.level Y
    with hL
  have h1 : ∀ i, L (Fin.castSucc i) = M.level i := fun i =>
    Fin.snoc_castSucc (α := fun _ => PlaneLevel) Y M.level i
  have h2 : L (Fin.last _) = Y := Fin.snoc_last (α := fun _ => PlaneLevel) Y M.level
  refine ⟨⟨M.length + 1, L, Fin.lastCases
    (castStep (h1 _).symm h2.symm s)
    fun i => castStep (h1 i.castSucc).symm (h1 i.succ).symm (M.step i)⟩, h1 0, h2, ?_⟩
  rw [movieMoves, List.ofFn_succ', List.concat_eq_append, List.flatten_append]
  simp only [Fin.lastCases_castSucc, Fin.lastCases_last, stepMoves_castStep]
  simp [movieMoves]

/-- A movie in the form of `Diagram.PlaneMovie` is a movie of elementary steps with the same births,
deaths and saddles. -/
theorem exists_path_of_planeMovie (M : Diagram.PlaneMovie) :
    ∃ p : LinkMovie.PlaneMovie (M.level 0) (M.level (Fin.last M.length)),
      morseMoves p = movieMoves M := by
  obtain ⟨N, L, s⟩ := M
  induction N with
  | zero => exact ⟨@Quiver.Path.nil _ LinkMovie.planeMovieQuiver _, rfl⟩
  | succ N ih =>
    obtain ⟨p, hp⟩ : ∃ p : LinkMovie.PlaneMovie (L 0) (L (Fin.last N).castSucc), morseMoves p =
        movieMoves ⟨N, fun i => L i.castSucc, fun i => s i.castSucc⟩ :=
      ih (fun i => L i.castSucc) fun i => s i.castSucc
    obtain ⟨q, hq⟩ := exists_path (s (Fin.last N))
    refine ⟨@Quiver.Path.comp _ LinkMovie.planeMovieQuiver _ _ _ p q,
      (morseMoves_comp p q).trans ?_⟩
    rw [hp, hq, movieMoves, movieMoves, List.ofFn_succ', List.concat_eq_append, List.flatten_append]
    simp

/-- **The movies of plane diagrams.**  Between `X` and `Y` there is a movie
`Published.LinkMovie.PlaneMovie` with given births, deaths and saddles, in a given order, exactly if
there is a movie `Diagram.PlaneMovie` with these births, deaths and saddles that begins with `X` and
ends with `Y`, up to the numbering of the curves of `Y`. -/
theorem exists_planeMovie_iff {X Y : Σ n, PlaneDiagram n} {κ : List MoveKind} :
    (∃ (M : Diagram.PlaneMovie) (σ : Equiv.Perm (Fin Y.1)), M.level 0 = X ∧
        M.level (Fin.last M.length) = ⟨Y.1, Y.2.reindex σ⟩ ∧ movieMoves M = κ) ↔
      ∃ p : LinkMovie.PlaneMovie X Y, morseMoves p = κ := by
  constructor
  · rintro ⟨M, σ, rfl, hY, rfl⟩
    obtain ⟨p, hp⟩ := exists_path_of_planeMovie M
    obtain ⟨q, hq⟩ : ∃ q : LinkMovie.PlaneMovie (M.level (Fin.last M.length)) Y,
        morseMoves q = [] := hY ▸ exists_path_reindex Y σ
    exact ⟨@Quiver.Path.comp _ LinkMovie.planeMovieQuiver _ _ _ p q, by
      rw [morseMoves_comp, hp, hq, List.append_nil]⟩
  · rintro ⟨p, rfl⟩
    induction p with
    | nil =>
      refine ⟨⟨0, fun _ => X, fun i => i.elim0⟩, 1, rfl, ?_, rfl⟩
      rw [reindex_one]
    | cons p s ih =>
      obtain ⟨M, σ, h0, hY, hM⟩ := ih
      obtain ⟨τ, t, ht⟩ := exists_planeStep s.2 σ
      obtain ⟨M', h0', hY', hM'⟩ := exists_snoc M (castStep hY.symm rfl t)
      refine ⟨M', τ, h0'.trans h0, hY', ?_⟩
      rw [hM', hM, stepMoves_castStep, ht]
      rfl

/-! ### The Euler characteristic -/

/-- The Euler characteristic of a step is that of its birth, death or saddle. -/
theorem euler_eq_sum {X Y : PlaneLevel} (s : PlaneStep X Y) :
    s.euler = ((stepMoves s).map LinkMovie.moveEuler).sum := by
  cases s <;> rfl

/-- The Euler characteristic of a movie of elementary steps is the sum over its births, deaths and
saddles. -/
theorem path_euler_eq_sum {X Y : Σ n, PlaneDiagram n} (p : LinkMovie.PlaneMovie X Y) :
    LinkMovie.PlaneMovie.euler p = ((morseMoves p).map LinkMovie.moveEuler).sum := by
  induction p with
  | nil => rfl
  | cons p s ih =>
    have h : LinkMovie.moveEuler s.1 = ((morse s.1).map LinkMovie.moveEuler).sum := by
      cases s.1 <;> rfl
    show LinkMovie.PlaneMovie.euler p + LinkMovie.moveEuler s.1 =
      ((morseMoves p ++ morse s.1).map LinkMovie.moveEuler).sum
    rw [ih, h, List.map_append, List.sum_append]

/-- **The Euler characteristic of a step.**  The number `Diagram.PlaneStep.euler` of a step is the
number `Published.LinkMovie.PlaneMovie.euler`, the sum of the values of
`Published.LinkMovie.moveEuler`, of every movie of elementary steps with the same birth, death or
saddle. -/
theorem planeStep_euler_eq {X Y X' Y' : Σ n, PlaneDiagram n} (s : PlaneStep X Y)
    (p : LinkMovie.PlaneMovie X' Y') (h : stepMoves s = morseMoves p) :
    s.euler = LinkMovie.PlaneMovie.euler p := by
  rw [euler_eq_sum, path_euler_eq_sum, h]

/-- **The Euler characteristic of a movie.**  The number `Diagram.PlaneMovie.euler` of a movie is
the number `Published.LinkMovie.PlaneMovie.euler` of every movie of elementary steps with the same
births, deaths and saddles. -/
theorem planeMovie_euler_eq {X Y : Σ n, PlaneDiagram n} (M : Diagram.PlaneMovie)
    (p : LinkMovie.PlaneMovie X Y) (h : movieMoves M = morseMoves p) :
    M.euler = LinkMovie.PlaneMovie.euler p := by
  rw [path_euler_eq_sum, ← h, movieMoves, Diagram.PlaneMovie.euler]
  simp only [euler_eq_sum]
  rw [List.map_flatten, List.sum_flatten, List.map_map, List.map_ofFn, List.sum_ofFn]
  rfl

end Published.Links.PlaneMovie
