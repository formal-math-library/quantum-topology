/-
Movies of link diagrams in which circles are born and die, with their cobordisms.
-/
import Canon.Lemmas.BarNatan.PlaneFrames
import Canon.Lemmas.FurtherNotions.SurfaceMovie
import Canon.Lemmas.FurtherNotions.TangleMovieIsotopy.GrownAssembly
import Canon.Lemmas.FurtherNotions.TangleMovieIsotopy.GrownNames
import Canon.Lemmas.FurtherNotions.TangleMovieIsotopy.GrownRoom
import Canon.Lemmas.FurtherNotions.TangleMovieIsotopy.GrownStep
import Canon.Lemmas.FurtherNotions.TangleMovieIsotopy.SphereLevels

/-!
# Movies in which circles are born and die

Circles are born inside a link diagram and die again.  Such a movie, with its relabellings, is the
movie of a link cobordism, a stack of births beside the link and of births backwards.

## Main definitions and results

* `FurtherNotions.isBirthStep_frame`, `FurtherNotions.isDeathStep_frame`: the birth and the death, between
  frames with other names.
* `FurtherNotions.ShowsLevels`: a movie is that of a cobordism that shows a link and two caps.
* `FurtherNotions.ShowsLevels.birth`, `FurtherNotions.ShowsLevels.death`: a birth and a death are added.
-/

open BarNatan Diagram Knot Set
open scoped Manifold ContDiff

namespace FurtherNotions

/-! ### Births and deaths around a point -/

theorem isLevel_sub_flat_iff {a : ℝ} {x : EuclideanSpace ℝ (Fin 3)}
    {c : EuclideanSpace ℝ (Fin 2)} :
    IsLevel a (x - toR3 c) ↔ x 2 = 0 ∧ ‖vertProj x - c‖ ^ 2 = a := by
  rw [← vertProj_sub_flat, norm_vertProj_sq, IsLevel]
  simp [toR3]

theorem IsLevel.mem_vertCylinder_at {a : ℝ} (ha : a ≤ 2) {x : EuclideanSpace ℝ (Fin 3)}
    {c : EuclideanSpace ℝ (Fin 2)} (h : IsLevel a (x - toR3 c)) :
    x ∈ vertCylinder (Metric.closedBall c 2) := by
  show vertProj x ∈ Metric.closedBall c 2
  rw [mem_closedBall_iff_norm, ← vertProj_sub_flat]
  exact mem_closedBall_zero_iff.1 (h.mem_vertCylinder ha)

/-- If the levels of a cobordism are a link and those of a cap, a circle is born. -/
theorem isBirthStep_of_levels {X Y : Σ P : PD, P.Orientation} {F : Frame X} {G : Frame Y}
    {E : LinkCobordism F.link G.link} {s : Knot.MovieStep X Y} {c : EuclideanSpace ℝ (Fin 2)}
    (hE : ∀ x t, (x, t) ∈ E.carrier ↔
      x ∈ F.link.carrier ∨ IsLevel (capProfile t) (x - toR3 c))
    (hF : ∀ x ∈ F.link.carrier, x ∉ vertCylinder (Metric.closedBall c 2))
    (hs : TracksStatic F G s) : IsBirthStep F G E s := by
  refine ⟨c, 2, 0, 1 / 2, capProfile, two_pos, by norm_num, by norm_num, fun t _ x hx => ?_,
    fun t _ x hx => ?_, fun t _ => ⟨capProfile_neg, fun h => ⟨capProfile_pos h, ?_⟩⟩, hs⟩
  · exact (hE x t).trans (or_iff_left fun h => hx (h.mem_vertCylinder_at (capProfile_le _)))
  · exact ((hE x t).trans (or_iff_right fun h => hF x h hx)).trans isLevel_sub_flat_iff
  · linarith [capProfile_le t]

/-! ### Births and deaths between frames with other names -/

section Event

variable {b : Bool} {P Q A B : OrientedTangleDiagram []} {r₀ : Fin P.regions} {G : Grown b P Q r₀}
  {Z : Frame P.toCode} {K : Frame (OrientedTangleDiagram.circles 1 fun _ => b).toCode}
  {hap : K.diagram.Apart Z.diagram} {S : LinkCobordism Z.link (K.beside G.codeUnion Z hap).link}
  {p : EuclideanSpace ℝ (Fin 2)}

/-- The step from the record `P` to the record `Q`, in which the circle of `G` is born. -/
private def bornStep (G : Grown b P Q r₀) : Knot.MovieStep P.toCode Q.toCode :=
  (.birth, fun x y => y = G.dart x, fun l l' => l' = G.loop (.inr l), fun _ _ => False,
    fun _ _ => False)

private theorem tracksStatic_bornStep :
    TracksStatic Z (K.beside G.codeUnion Z hap) (bornStep G) :=
  tracksStatic_beside G hap (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl) (fun _ _ => id) fun _ _ => id

/-- The circle is born between two frames with other names. -/
theorem isBirthStep_frame {r₁ : Fin A.regions} {G₁ : Grown b A B r₁} {e r π}
    {h : P.IsRelabelling A e r π} {e' r' π'} {h' : B.IsRelabelling Q e' r' π'}
    (hd : ∀ x, h'.mapDart (G₁.dart (h.mapDart x)) = G.dart x)
    (hl : ∀ l, π' (G₁.loop (.inr (π l))) = G.loop (.inr l)) {s : Knot.MovieStep A.toCode B.toCode}
    (hs : (∀ x y, s.dart x y ↔ y = G₁.dart x) ∧ (∀ l l', s.loop l l' ↔ l' = G₁.loop (.inr l)) ∧
      (∀ l y, ¬ s.loopDart l y) ∧ ∀ x l', ¬ s.dartLoop x l')
    (hS : ∀ x t, (x, t) ∈ S.carrier ↔
      x ∈ Z.link.carrier ∨ IsLevel (capProfile t) (x - toR3 p))
    (hZ : ∀ x ∈ Z.link.carrier, x ∉ vertCylinder (Metric.closedBall p 2)) :
    IsBirthStep (h.frame Z) (h'.symm.frame (K.beside G.codeUnion Z hap)) S s := by
  refine isBirthStep_of_levels hS hZ (tracksStatic_frame h h'.symm tracksStatic_bornStep s
    (fun x y => ?_) (fun l l' => ?_) (fun _ _ => iff_of_false (hs.2.2.1 _ _) id)
    fun _ _ => iff_of_false (hs.2.2.2 _ _) id)
  · obtain ⟨y, rfl⟩ := h'.mapDart_surjective y
    rw [hs.1, h'.mapDart_symm]
    constructor
    · rintro rfl
      exact hd x
    · intro e
      have := congrArg h'.symm.mapDart (e.trans (hd x).symm)
      rwa [h'.mapDart_symm, h'.mapDart_symm] at this
  · exact (hs.2.1 _ _).trans (π'.symm_apply_eq.trans (Iff.of_eq (congrArg (l' = ·) (hl l))))

/-- The circle dies between two frames with other names. -/
theorem isDeathStep_frame {r₁ : Fin B.regions} {G₁ : Grown b B A r₁} {e r π}
    {h : Q.IsRelabelling A e r π} {e' r' π'} {h' : B.IsRelabelling P e' r' π'}
    (hd : ∀ x, h.mapDart (G.dart (h'.mapDart x)) = G₁.dart x)
    (hl : ∀ l, π (G.loop (.inr (π' l))) = G₁.loop (.inr l)) {s : Knot.MovieStep A.toCode B.toCode}
    (hs : (∀ x y, s.dart y x ↔ y = G₁.dart x) ∧ (∀ l l', s.loop l' l ↔ l' = G₁.loop (.inr l)) ∧
      (∀ l y, ¬ s.loopDart l y) ∧ ∀ x l', ¬ s.dartLoop x l')
    (hS : ∀ x t, (x, t) ∈ S.carrier ↔
      x ∈ Z.link.carrier ∨ IsLevel (capProfile t) (x - toR3 p))
    (hZ : ∀ x ∈ Z.link.carrier, x ∉ vertCylinder (Metric.closedBall p 2)) :
    IsDeathStep (h.frame (K.beside G.codeUnion Z hap)) (h'.symm.frame Z) S.reverse s := by
  rw [← s.reverse_reverse]
  refine (isBirthStep_of_levels (F := h'.symm.frame Z)
    (G := h.frame (K.beside G.codeUnion Z hap)) hS hZ (tracksStatic_frame h'.symm h
    tracksStatic_bornStep s.reverse (fun x y => ?_) (fun l l' => ?_)
    (fun _ _ => iff_of_false (hs.2.2.2 _ _) id) fun _ _ => iff_of_false (hs.2.2.1 _ _) id)).reverse
  · obtain ⟨x, rfl⟩ := h'.mapDart_surjective x
    refine (hs.1 _ _).trans ?_
    rw [h'.mapDart_symm, ← hd]
    refine ⟨fun e => ?_, fun e => congrArg h.mapDart e⟩
    have := congrArg h.symm.mapDart e
    rwa [h.mapDart_symm, h.mapDart_symm] at this
  · obtain ⟨l, rfl⟩ := π'.surjective l
    refine (hs.2.1 _ _).trans ((Iff.of_eq (congrArg (π l' = ·) ?_)).trans π.injective.eq_iff)
    exact (congrArg (fun l => G₁.loop (.inr l)) (π'.symm_apply_apply l)).trans (hl l).symm

end Event

/-! ### Movies and the levels of their cobordisms -/

/-- A longer movie is the movie of a longer cobordism. -/
theorem exists_isMovieOf_snoc {W X Y Y' : OrientedTangleDiagram []} {N : BarNatan.Movie W X}
    {σ' : BarNatan.MovieStep X Y} {σ : BarNatan.MovieStep Y Y'} {F₀ : Frame W.toCode}
    {F : Frame Y.toCode} {F₁ : Frame Y'.toCode} {S : LinkCobordism F₀.link F.link}
    {E : LinkCobordism F.link F₁.link}
    (h : ∃ J, IsMovieOf (N.snoc σ').toKnot F₀ J F S ∧ (N.snoc σ').HasPlaneFrames J)
    (hF : Y.IsPlaneRecord F) (hσ : σ.toKnot.IsRealizedBy F F₁ E) :
    ∃ J, IsMovieOf ((N.snoc σ').snoc σ).toKnot F₀ J F₁ (S.stack (still E)) ∧
      ((N.snoc σ').snoc σ).HasPlaneFrames J := by
  obtain ⟨J, h1, h2⟩ := h
  exact ⟨J ++ [⟨_, F⟩], (isMovieOf_snoc_snoc _ σ'.toKnot σ.toKnot _ _ _ _).2
    ⟨J, F, S, _, rfl, h1, isPiece_still hσ, rfl⟩,
    (Movie.hasPlaneFrames_snoc_snoc _ σ' σ).2 ⟨J, F, rfl, hF, h2⟩⟩

variable {n : ℕ} {L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {c : EuclideanSpace ℝ (Fin 2)} {f g : ℝ → ℝ} {X Y Y' : OrientedTangleDiagram []}

/-- The movie `M`, with the frames `F₀` and `F` at its ends, is a movie of a cobordism that shows
the link `L` and the levels of two caps.  The frames between them are plane. -/
def ShowsLevels (M : TangleMovie X Y) (F₀ : Frame X.toCode) (F : Frame Y.toCode)
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (c : EuclideanSpace ℝ (Fin 2)) (f g : ℝ → ℝ) : Prop :=
  ∃ (W : OrientedTangleDiagram []) (N : BarNatan.Movie X W) (σ : BarNatan.MovieStep W Y)
    (J : List (Σ Z : Σ P : PD, P.Orientation, Frame Z)) (S : LinkCobordism F₀.link F.link),
    (N.snoc σ).toTangle = M ∧ IsMovieOf (N.snoc σ).toKnot F₀ J F S ∧ (N.snoc σ).HasPlaneFrames J ∧
      HasTwoLevels L S c f g

theorem ShowsLevels.snoc {M : TangleMovie X Y} {F₀ : Frame X.toCode} {F : Frame Y.toCode}
    (h : ShowsLevels M F₀ F L c f g) (hF : Y.IsPlaneRecord F) {σ : BarNatan.MovieStep Y Y'}
    {F₁ : Frame Y'.toCode} {E : LinkCobordism F.link F₁.link} (hσ : σ.toKnot.IsRealizedBy F F₁ E)
    {f' g' : ℝ → ℝ} (hE : HasTwoLevels L E c f' g') :
    ShowsLevels (M.snoc σ.toTangle) F₀ F₁ L c
      (inTurn f (inTurn (inTurn (fun _ => f' 0) f') fun _ => f' 1))
      (inTurn g (inTurn (inTurn (fun _ => g' 0) g') fun _ => g' 1)) := by
  obtain ⟨W, N, σ', J, S, rfl, h1, h2, h3⟩ := h
  obtain ⟨J', h4, h5⟩ := exists_isMovieOf_snoc ⟨J, h1, h2⟩ hF hσ
  exact ⟨Y, N.snoc σ', σ, J', _, rfl, h4, h5, h3.stack hE.still⟩

/-- A movie begins with a relabelling. -/
theorem showsLevels_single {F₀ : Frame X.toCode} {e r π} (h : X.IsRelabelling Y e r π) {a b : ℝ}
    (hF : ∀ x, x ∈ F₀.link.carrier ↔
      x ∈ L.carrier ∨ IsLevel (capProfile a) x ∨ IsLevel (capProfile b) (x - toR3 c)) :
    ShowsLevels ((TangleMovie.nil X).snoc (.relabel e r π h)) F₀ (h.frame F₀) L c (fun _ => a)
      fun _ => b := by
  have h0 := (hasTwoLevels_cylinder hF).still
  simp only [inTurn_const] at h0
  exact ⟨X, BarNatan.Movie.nil X, .relabel e r π h, [], _, rfl,
    (isMovieOf_single _ _ _ _ _).2 ⟨rfl, isPiece_still (isRealizedBy_frame h F₀)⟩,
    (Movie.hasPlaneFrames_single _).2 rfl, h0⟩

/-- A relabelling is added. -/
theorem ShowsLevels.relabel {M : TangleMovie X Y} {F₀ : Frame X.toCode} {F : Frame Y.toCode}
    (h : ShowsLevels M F₀ F L c f g) (hF : Y.IsPlaneRecord F) {e r π}
    (hY : Y.IsRelabelling Y' e r π) {a b : ℝ} (hL : ∀ x, x ∈ F.link.carrier ↔
      x ∈ L.carrier ∨ IsLevel (capProfile a) x ∨ IsLevel (capProfile b) (x - toR3 c)) :
    ShowsLevels (M.snoc (.relabel e r π hY)) F₀ (hY.frame F) L c (inTurn f fun _ => a)
      (inTurn g fun _ => b) := by
  have h0 := h.snoc hF (isRealizedBy_frame hY F) (hasTwoLevels_cylinder hL)
  simp only [inTurn_const] at h0
  exact h0

section Events

variable {b : Bool} {P Q A B : OrientedTangleDiagram []} {r₀ : Fin P.regions} (G : Grown b P Q r₀)
  {F₀ : Frame X.toCode} {Z : Frame P.toCode}
  {K : Frame (OrientedTangleDiagram.circles 1 fun _ => b).toCode} {hap : K.diagram.Apart Z.diagram}
  {S : LinkCobordism Z.link (K.beside G.codeUnion Z hap).link} {p : EuclideanSpace ℝ (Fin 2)}
  {C : Fin P.regions → Set (EuclideanSpace ℝ (Fin 2))}
  {C' : Fin Q.regions → Set (EuclideanSpace ℝ (Fin 2))} (hC : ShowsRegions P Z C)
  (hr : Metric.closedBall p 2 ⊆ C r₀) (hC' : ShowsRegions Q (K.beside G.codeUnion Z hap) C')
  (hS : ∀ x t, (x, t) ∈ S.carrier ↔ x ∈ Z.link.carrier ∨ IsLevel (capProfile t) (x - toR3 p))

include hC hr hC' hS in
/-- **A birth is added**, between two relabellings. -/
theorem ShowsLevels.birth {M : TangleMovie X P} {e r π} {h : P.IsRelabelling A e r π}
    {τ : TangleStep A B} {ρ' : TangleStep B Q} (hτ : τ.interaction = some ⟨[], _, _, .birth b⟩)
    (hρ' : ρ'.interaction = none)
    (hK : ∀ u u', (∃ v v', (TangleStep.relabel e r π h).Keeps u v ∧ τ.Keeps v v' ∧
      ρ'.Keeps v' u') ↔ G.strand (P.curve u) = Q.curve u')
    (h0 : ShowsLevels (M.snoc (.relabel e r π h)) F₀ (h.frame Z) L c f g) {f' g' : ℝ → ℝ}
    (hL : HasTwoLevels L S c f' g') :
    ShowsLevels (((M.snoc (.relabel e r π h)).snoc τ).snoc ρ') F₀ (K.beside G.codeUnion Z hap) L c
      (inTurn (inTurn f (inTurn (inTurn (fun _ => f' 0) f') fun _ => f' 1)) fun _ => f' 1)
      (inTurn (inTurn g (inTurn (inTurn (fun _ => g' 0) g') fun _ => g' 1)) fun _ => g' 1) := by
  obtain ⟨e', r', π', h', rfl⟩ := exists_relabel ρ' hρ'
  obtain ⟨d, ss, D, T, m, J, ν, hJ, m', J', ν', hJ', hτ⟩ := exists_act τ hτ
  cases hτ
  obtain ⟨r₁, G₁, hs₁, hc₁⟩ := exists_grown (D.compositeAssembly _ J ν hJ)
    (D.compositeAssembly _ J' ν' hJ')
  obtain ⟨hd, hl⟩ := names_birth G G₁ h h'
    (fun v v' => (TangleStep.keeps_act_iff D (.birth b) T J ν hJ J' ν' hJ' v v').trans (hs₁ _ _)) hK
  have hb : (BarNatan.MovieStep.act D (.birth b) T J ν hJ J' ν' hJ').toKnot.IsRealizedBy
      (h.frame Z) (h'.symm.frame (K.beside G.codeUnion Z hap)) S :=
    isBirthStep_frame hd hl (toKnot_birth D T G₁ hs₁ hc₁) hS fun _ hx h => hC.link_notMem hx (hr h)
  have h1 := (h0.snoc (h.isPlaneRecord_frame ⟨C, hC⟩) hb hL).snoc
    (h'.symm.isPlaneRecord_frame ⟨C', hC'⟩)
    (isRealizedBy_symm_frame h' _)
    (hasTwoLevels_cylinder fun x => (S.mem_carrier_one x).symm.trans (hL x 1))
  simp only [inTurn_const] at h1
  exact h1

include hC hr hC' hS in
/-- **A death is added**, between two relabellings. -/
theorem ShowsLevels.death {M : TangleMovie X Q} {e r π} {h : Q.IsRelabelling A e r π}
    {τ : TangleStep A B} {ρ' : TangleStep B P} (hτ : τ.interaction = some ⟨[], _, _, .death b⟩)
    (hρ' : ρ'.interaction = none)
    (hK : ∀ u u', (∃ v v', (TangleStep.relabel e r π h).Keeps u v ∧ τ.Keeps v v' ∧
      ρ'.Keeps v' u') ↔ G.strand (P.curve u') = Q.curve u)
    (h0 : ShowsLevels (M.snoc (.relabel e r π h)) F₀ (h.frame (K.beside G.codeUnion Z hap)) L c f g)
    {f' g' : ℝ → ℝ} (hL : HasTwoLevels L S.reverse c f' g') :
    ShowsLevels (((M.snoc (.relabel e r π h)).snoc τ).snoc ρ') F₀ Z L c
      (inTurn (inTurn f (inTurn (inTurn (fun _ => f' 0) f') fun _ => f' 1)) fun _ => f' 1)
      (inTurn (inTurn g (inTurn (inTurn (fun _ => g' 0) g') fun _ => g' 1)) fun _ => g' 1) := by
  obtain ⟨e', r', π', h', rfl⟩ := exists_relabel ρ' hρ'
  obtain ⟨d, ss, D, T, m, J, ν, hJ, m', J', ν', hJ', hτ⟩ := exists_act τ hτ
  cases hτ
  obtain ⟨r₁, G₁, hs₁, hc₁⟩ := exists_grown (D.compositeAssembly _ J' ν' hJ')
    (D.compositeAssembly _ J ν hJ)
  obtain ⟨hd, hl⟩ := names_death G G₁ h h'
    (fun v v' => (TangleStep.keeps_act_iff D (.death b) T J ν hJ J' ν' hJ' v v').trans
      ((share_comm _ _ _ _).trans (hs₁ _ _))) hK
  have hb : (BarNatan.MovieStep.act D (.death b) T J ν hJ J' ν' hJ').toKnot.IsRealizedBy
      (h.frame (K.beside G.codeUnion Z hap)) (h'.symm.frame Z) S.reverse :=
    isDeathStep_frame hd hl (toKnot_death D T G₁ hs₁ hc₁) hS fun _ hx h => hC.link_notMem hx (hr h)
  have h1 := (h0.snoc (h.isPlaneRecord_frame ⟨C', hC'⟩) hb hL).snoc
    (h'.symm.isPlaneRecord_frame ⟨C, hC⟩)
    (isRealizedBy_symm_frame h' _)
    (hasTwoLevels_cylinder fun x => (S.reverse.mem_carrier_one x).symm.trans (hL x 1))
  simp only [inTurn_const] at h1
  exact h1

end Events

end FurtherNotions
