/-
The disc of a cobordism between tangles contains the same at both ends.
-/
import Canon.Lemmas.BarNatan.Assembly.Unique.PlacedCrossings
import Canon.Lemmas.BarNatan.RingThroughRing.Steps
import Canon.Lemmas.Diagram.MarkedArcs
import Canon.Lemmas.Knot.Cobordism.StepReverse
import Canon.FurtherNotions.TangleMovieIsotopy

/-!
# The disc of a cobordism between tangles at its two ends

A link cobordism that rests outside a disc moves no crossing into the disc or out of it.  So if the
disc contains the crossings of a tangle diagram and no others before a movie that is placed into
surroundings, then it does so after the movie, and conversely.

## Main results

* `FurtherNotions.isDiscAround_innerCrossings_iff`: the two ends of a placed movie.
* `FurtherNotions.presentIsotopic_iff_isDiscAround_or`: the condition on the disc is needed at one end.
-/

open BarNatan Diagram Knot Set
open AdditionalLemmas (IsPart contDiff_vertProj)
open scoped Manifold ContDiff

namespace FurtherNotions

variable {D : Set (EuclideanSpace ℝ (Fin 2))} {p q r : EuclideanSpace ℝ (Fin 2)}

/-- Two points of the plane are equal, or both lie in the region `D`. -/
def SameOutside (D : Set (EuclideanSpace ℝ (Fin 2))) (p q : EuclideanSpace ℝ (Fin 2)) : Prop :=
  p = q ∨ p ∈ D ∧ q ∈ D

theorem SameOutside.trans (h : SameOutside D p q) (h' : SameOutside D q r) : SameOutside D p r := by
  rcases h with rfl | h
  · exact h'
  · rcases h' with rfl | h'
    · exact Or.inr h
    · exact Or.inr ⟨h.1, h'.2⟩

theorem SameOutside.symm (h : SameOutside D p q) : SameOutside D q p :=
  h.imp Eq.symm And.symm

/-- A path that has only finitely many points outside a closed region does not leave it. -/
theorem sameOutside_of_path (hD : IsClosed D) {K : Set (EuclideanSpace ℝ (Fin 2))} (hK : K.Finite)
    {f : ℝ → EuclideanSpace ℝ (Fin 2)} (hf : ContinuousOn f (Icc 0 1))
    (h : ∀ t ∈ Icc (0 : ℝ) 1, f t ∉ D → f t ∈ K) : SameOutside D (f 0) (f 1) := by
  have h0 : f 0 ∈ f '' Icc 0 1 := mem_image_of_mem f (left_mem_Icc.2 zero_le_one)
  have h1 : f 1 ∈ f '' Icc 0 1 := mem_image_of_mem f (right_mem_Icc.2 zero_le_one)
  have hc := isPreconnected_Icc.image f hf
  have hK' : (K \ D).Finite := hK.subset sdiff_subset
  rcases isPreconnected_iff_subset_of_disjoint_closed.1 hc D (K \ D) hD hK'.isClosed
    (by rintro _ ⟨t, ht, rfl⟩; by_cases hp : f t ∈ D; exacts [Or.inl hp, Or.inr ⟨h t ht hp, hp⟩])
    (by ext x; simp +contextual) with h | h
  · exact Or.inr ⟨h h0, h h1⟩
  · exact Or.inl (not_not.1 fun hne =>
      hc.infinite_of_nontrivial ⟨_, h0, _, h1, hne⟩ (hK'.subset h))

/-- Two points of a link over one point of the plane lie over a crossing. -/
theorem mem_crossings_of_ne {n : ℕ} {P : PlaneDiagram n}
    {L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (h : P.IsProjectionOf L) {a b : EuclideanSpace ℝ (Fin 3)} (ha : a ∈ L.carrier)
    (hb : b ∈ L.carrier) (hab : a ≠ b) (hp : vertProj a = vertProj b) :
    vertProj a ∈ P.crossings := by
  obtain ⟨i, s, rfl⟩ := mem_iUnion.1 ha
  obtain ⟨j, t, rfl⟩ := mem_iUnion.1 hb
  refine ⟨i, j, s, t, h.1 i s, (h.1 j t).trans hp.symm, ?_⟩
  rintro ⟨rfl, k, hk⟩
  exact hab (by rw [← (L.periodic i).int_mul k t, ← hk, add_sub_cancel])

section Step

variable {X Y : Σ P : PD, P.Orientation} {F : Frame X} {G : Frame Y}
  {E : LinkCobordism F.link G.link} {A : Set (EuclideanSpace ℝ (Fin 3))}
  {C : Set (EuclideanSpace ℝ (Fin 3) × ℝ)} {s₀ s₁ : ℝ}

/-- A family of links carries no crossing into a region outside which it rests. -/
theorem sameOutside_of_carriesDart (hD : IsClosed D)
    (hC : ∀ x ∉ vertCylinder D, ∀ t, (x, t) ∈ C ↔ x ∈ A) (hE : IsPart E C s₀ s₁)
    {Φ : ℝ → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) F.n}
    {e : Fin F.n ≃ Fin G.n} (ht : IsTrace F G E Φ e) {d : X.1.Dart} {d' : Y.1.Dart}
    (hd : CarriesDart F G Φ e d d') : SameOutside D (F.dartPoint d) (G.dartPoint d') := by
  obtain ⟨hΦ, h0, h1, hlev⟩ := ht
  obtain ⟨hc, -, -, u, v, hu, -, hu0, -, hu1, -, huv⟩ := hd
  have h2 : vertProj (Φ 0 (F.comp d) (u 0)) = F.dartPoint d := by
    rw [h0, hu0, ← F.isProjectionOf.1]
    rfl
  have h3 : vertProj (Φ 1 (F.comp d) (u 1)) = G.dartPoint d' := by
    obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 hu1
    rw [h1, ← hc, ← G.isProjectionOf.1, Frame.dartPoint,
      ← (G.diagram.periodic (G.comp d')).int_mul k (G.par d')]
    congr 1
    linarith
  have hlev' : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∉ vertCylinder D, x ∈ (Φ t).carrier → x ∈ F.link.carrier :=
    fun t ht x hx h => (E.mem_carrier_zero x).1 <| (hE 0 (left_mem_Icc.2 zero_le_one) x).1 <|
      (hC x hx _).2 <| (hC x hx _).1 <| (hE t ht x).2 <| (hlev t ht x).2 h
  rw [← h2, ← h3]
  refine sameOutside_of_path (f := fun t => vertProj (Φ t (F.comp d) (u t))) hD
    (F.isMarking.bijOn.image_eq ▸ finite_univ.image _) ?_ fun t ht hp => ?_
  · exact contDiff_vertProj.continuous.comp_continuousOn
      ((hΦ _).continuous.comp_continuousOn (continuousOn_id.prodMk hu))
  · obtain ⟨huv, hne⟩ := huv t ht
    exact mem_crossings_of_ne F.isProjectionOf
      (hlev' t ht _ hp (mem_iUnion.2 ⟨_, mem_range_self _⟩))
      (hlev' t ht _ (by rwa [vertCylinder, mem_preimage, ← huv])
        (mem_iUnion.2 ⟨_, mem_range_self _⟩)) (fun h => hne ((Φ t).injective h)) huv

/-- An elementary cobordism carries no crossing into a region outside which it rests. -/
theorem sameOutside_of_isRealizedBy (hD : IsClosed D)
    (hC : ∀ x ∉ vertCylinder D, ∀ t, (x, t) ∈ C ↔ x ∈ A) (hE : IsPart E C s₀ s₁)
    {s : Knot.MovieStep X Y} (hs : s.IsRealizedBy F G E) {d : X.1.Dart} {d' : Y.1.Dart}
    (hd : s.dart d d') : SameOutside D (F.dartPoint d) (G.dartPoint d') := by
  unfold Knot.MovieStep.IsRealizedBy at hs
  split at hs
  · obtain ⟨Φ, e, ht, -, hT⟩ := hs
    exact sameOutside_of_carriesDart hD hC hE ht ((hT.1 d d').1 hd)
  · obtain ⟨Φ, e, -, -, -, -, ht, -, -, -, -, -, -, hT⟩ := hs
    exact sameOutside_of_carriesDart hD hC hE ht ((hT.1 d d').1 hd)
  · obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hT⟩ := hs
    exact Or.inl ((hT.1 d d').1 hd).1
  · obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hT⟩ := hs
    exact Or.inl ((hT.1 d d').1 hd).1
  · obtain ⟨-, -, -, -, -, -, -, -, -, -, hT⟩ := hs
    exact Or.inl ((hT.1 d d').1 hd).1

/-- A planar isotopy carries no crossing into a region outside which it rests. -/
theorem sameOutside_of_isPlanarIsotopy (hD : IsClosed D)
    (hC : ∀ x ∉ vertCylinder D, ∀ t, (x, t) ∈ C ↔ x ∈ A) {F G : Frame X}
    {I : LinkCobordism F.link G.link} (hI : IsPart I C s₀ s₁) (h : IsPlanarIsotopy F G I)
    (d : X.1.Dart) : SameOutside D (F.dartPoint d) (G.dartPoint d) := by
  obtain ⟨Φ, e, ht, -, hT⟩ := h
  exact sameOutside_of_carriesDart hD hC hI ht ((hT.1 d d).1 rfl)

/-- The piece of a step of a movie carries no crossing into a region outside which it rests. -/
theorem sameOutside_of_isPiece (hD : IsClosed D)
    (hC : ∀ x ∉ vertCylinder D, ∀ t, (x, t) ∈ C ↔ x ∈ A) (hE : IsPart E C s₀ s₁)
    {s : Knot.MovieStep X Y} (hs : s.IsPiece F G E) {c : Fin X.1.numCrossings}
    {c' : Fin Y.1.numCrossings} (hc : StepCarriesCrossing s c c') :
    SameOutside D (F.dartPoint (c, 0)) (G.dartPoint (c', 0)) := by
  obtain ⟨F', G', I, E', I', h1, h2, h3, rfl⟩ := hs
  obtain ⟨p, p', hd⟩ := hc
  have h4 : F'.dartPoint (c, 0) = F'.dartPoint (c, p) := F'.isMarking.fst_eq_iff.1 rfl
  have h5 : G'.dartPoint (c', p') = G'.dartPoint (c', 0) := G'.isMarking.fst_eq_iff.1 rfl
  refine (sameOutside_of_isPlanarIsotopy hD hC hE.left.left h1 _).trans (SameOutside.trans ?_
    (sameOutside_of_isPlanarIsotopy hD hC hE.right h3 _))
  rw [h4, ← h5]
  exact sameOutside_of_isRealizedBy hD hC hE.left.right h2 hd

end Step

/-- A link cobordism carries no crossing into a region outside which it rests. -/
theorem sameOutside_of_isCutExactly (hD : IsClosed D) {A : Set (EuclideanSpace ℝ (Fin 3))}
    {C : Set (EuclideanSpace ℝ (Fin 3) × ℝ)}
    (hC : ∀ x ∉ vertCylinder D, ∀ t, (x, t) ∈ C ↔ x ∈ A) {X : Σ P : PD, P.Orientation} :
    ∀ {Y : Σ P : PD, P.Orientation} (m : Knot.Movie X Y) {F : Frame X}
      {J : List (Σ Z : Σ P : PD, P.Orientation, Frame Z)} {G : Frame Y}
      {S : LinkCobordism F.link G.link} {s₀ s₁ : ℝ}, m.IsCutExactly F J G S → IsPart S C s₀ s₁ →
      ∀ {c : Fin X.1.numCrossings} {c' : Fin Y.1.numCrossings}, CarriesCrossing m c c' →
        SameOutside D (F.dartPoint (c, 0)) (G.dartPoint (c', 0))
  | _, @Quiver.Path.nil _ Knot.movieQuiver _, _, _, _, _, _, _, h, _, _, _, hc => by
    simp only [Movie.IsCutExactly] at h
    obtain ⟨-, rfl, -⟩ := h
    obtain rfl := hc
    exact Or.inl rfl
  | _, @Quiver.Path.cons _ Knot.movieQuiver _ _ _ (@Quiver.Path.nil _ Knot.movieQuiver _) s,
      _, _, _, _, _, _, h, hS, _, _, hc => by
    simp only [Movie.IsCutExactly] at h
    obtain ⟨_, rfl, hc⟩ := hc
    exact sameOutside_of_isPiece hD hC hS h.2 hc
  | _, @Quiver.Path.cons _ Knot.movieQuiver _ _ _
      (@Quiver.Path.cons _ Knot.movieQuiver _ _ _ m s') s, _, _, _, _, _, _, h, hS, _, _, hc => by
    simp only [Movie.IsCutExactly] at h
    obtain ⟨_, _, _, _, -, h1, h2, rfl⟩ := h
    obtain ⟨_, hc, hc'⟩ := hc
    exact (sameOutside_of_isCutExactly hD hC _ h1 hS.left hc).trans
      (sameOutside_of_isPiece hD hC hS.right h2 hc')

/-- A crossing of a frame outside `D` is a crossing of every frame whose link is the same there. -/
theorem exists_dartPoint_eq {X Y : Σ P : PD, P.Orientation} {F : Frame X} {G : Frame Y}
    (h : ∀ x ∉ vertCylinder D, x ∈ G.link.carrier → x ∈ F.link.carrier)
    {c' : Fin Y.1.numCrossings} (hc' : G.dartPoint (c', 0) ∉ D) :
    ∃ c, F.dartPoint (c, 0) = G.dartPoint (c', 0) := by
  have hp : ∀ d : Y.1.Dart, G.dartPoint d = vertProj (G.link (G.comp d) (G.par d)) := fun d =>
    G.isProjectionOf.1 _ _
  have h01 : vertProj (G.link (G.comp (c', 0)) (G.par (c', 0))) =
      vertProj (G.link (G.comp (c', 1)) (G.par (c', 1))) := by
    rw [← hp, ← hp]
    exact G.isMarking.fst_eq_iff.1 rfl
  have h1 := mem_crossings_of_ne F.isProjectionOf
    (h _ (by rwa [vertCylinder, mem_preimage, ← hp]) (mem_iUnion.2 ⟨_, mem_range_self _⟩))
    (h _ (by rwa [vertCylinder, mem_preimage, ← h01, ← hp]) (mem_iUnion.2 ⟨_, mem_range_self _⟩))
    (fun h => (G.isMarking.2.1 c').2 (G.link.injective h)) h01
  obtain ⟨c, -, hc⟩ := F.isMarking.bijOn.surjOn h1
  exact ⟨c, hc.trans (hp _).symm⟩

section Ends

variable {s : List Bool} {E : TangleContext s []} {X Y : OrientedTangleDiagram s}

/-- The crossings of a composite diagram are those of the tangle diagram in the free hole and those
of the surroundings. -/
theorem notMem_innerCrossings_iff {c : Fin (E.fill X).numCrossings} :
    c ∉ innerCrossings E X ↔ ∃ w, E.crossing X w = c := by
  obtain ⟨⟨i, d⟩, rfl⟩ := (finSigmaFinEquiv
    (n := fun i => (withActive X E.piece i).numCrossings)).surjective c
  refine Iff.trans (b := i ≠ 0) (not_congr (Eq.congr_left (congrArg Sigma.fst
    (finSigmaFinEquiv.symm_apply_apply _)))) ⟨fun h => ?_, fun ⟨w, hw⟩ h => ?_⟩
  · obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 h
    exact ⟨⟨j, d⟩, rfl⟩
  · exact Fin.succ_ne_zero w.1 ((congrArg Sigma.fst (finSigmaFinEquiv.injective hw)).trans h)

/-- The disc contains the same crossings in two frames that are equal outside. -/
theorem dartPoint_mem_iff_of_sameOutside {F : Frame (E.fill X).toCode} {G : Frame (E.fill Y).toCode}
    (hl : ∀ x ∉ vertCylinder D, x ∈ G.link.carrier → x ∈ F.link.carrier)
    (hw : ∀ w, SameOutside D (F.dartPoint (E.crossing X w, 0)) (G.dartPoint (E.crossing Y w, 0)))
    (h : ∀ c, F.dartPoint (c, 0) ∈ D ↔ c ∈ innerCrossings E X) (c : Fin (E.fill Y).numCrossings) :
    G.dartPoint (c, 0) ∈ D ↔ c ∈ innerCrossings E Y := by
  have key : ∀ w, F.dartPoint (E.crossing X w, 0) = G.dartPoint (E.crossing Y w, 0) := fun w =>
    (hw w).resolve_right fun h' => notMem_innerCrossings_iff.2 ⟨w, rfl⟩ ((h _).1 h'.1)
  refine ⟨fun hc => not_not.1 fun hc' => ?_, fun hc => not_not.1 fun hc' => ?_⟩
  · obtain ⟨w, rfl⟩ := notMem_innerCrossings_iff.1 hc'
    exact notMem_innerCrossings_iff.2 ⟨w, rfl⟩ ((h _).1 (key w ▸ hc))
  · obtain ⟨b, hb⟩ := exists_dartPoint_eq hl hc'
    obtain ⟨w, rfl⟩ := notMem_innerCrossings_iff.1 fun hb' => hc' (hb ▸ (h b).2 hb')
    exact notMem_innerCrossings_iff.2 ⟨w, G.isMarking.fst_eq_iff.2 ((key w).symm.trans hb)⟩ hc

/-- **The disc of a cobordism between tangles.**  A movie is placed into surroundings, and it is the
movie of a link cobordism that rests outside the disc `D`.  If `D` contains the crossings of the
tangle diagram in the free hole and no others before the movie, then it does so after the movie, and
conversely. -/
theorem isDiscAround_innerCrossings_iff {m : TangleMovie X Y}
    {M : BarNatan.Movie (E.fill X) (E.fill Y)} (hM : E.IsPlaced m M.toTangle)
    {F₀ : Frame (E.fill X).toCode} {F₁ : Frame (E.fill Y).toCode}
    {J : List (Σ Z : Σ P : PD, P.Orientation, Frame Z)} {S : LinkCobordism F₀.link F₁.link}
    (hS : IsMovieOf M.toKnot F₀ J F₁ S)
    (hD : ∀ x ∉ vertCylinder D, ∀ t, (x, t) ∈ S.carrier ↔ x ∈ F₀.link.carrier) :
    IsDiscAround F₀ (innerCrossings E X) D ↔ IsDiscAround F₁ (innerCrossings E Y) D := by
  refine and_congr_right fun ⟨g, hg⟩ => ?_
  have hc : IsClosed D := hg ▸ ((isCompact_closedBall 0 1).image g.continuous).isClosed
  have hw : ∀ w, SameOutside D (F₀.dartPoint (E.crossing X w, 0))
      (F₁.dartPoint (E.crossing Y w, 0)) := fun w =>
    sameOutside_of_isCutExactly hc hD _ hS (s₀ := 0) (s₁ := 1) (fun t _ x => by simp)
      (hM.carriesCrossing w)
  have hl : ∀ x ∉ vertCylinder D, x ∈ F₁.link.carrier ↔ x ∈ F₀.link.carrier := fun x hx =>
    (S.mem_carrier_one x).symm.trans (hD x hx 1)
  exact ⟨dartPoint_mem_iff_of_sameOutside (fun x hx => (hl x hx).1) hw,
    dartPoint_mem_iff_of_sameOutside (fun x hx => (hl x hx).2) fun w => (hw w).symm⟩

/-- **One end is enough.**  In the definition of movies that present isotopic cobordisms between
tangles it does not matter whether the disc is asked to contain the crossings of the tangle diagrams
and no others at both ends, at the first end or at the last one. -/
theorem presentIsotopic_iff_isDiscAround_or {m m' : TangleMovie X Y} :
    PresentIsotopic m m' ↔ ∀ (E : TangleContext s []) (M M' : TangleMovie (E.fill X) (E.fill Y)),
      E.IsPlaced m M → E.IsPlaced m' M' → ∃ (N N' : BarNatan.Movie (E.fill X) (E.fill Y))
        (D : Set (EuclideanSpace ℝ (Fin 2))) (F₀ : Frame (E.fill X).toCode)
        (F₁ : Frame (E.fill Y).toCode) (S S' : LinkCobordism F₀.link F₁.link)
        (J J' : List (Σ Z : Σ P : PD, P.Orientation, Frame Z)),
        N.toTangle = M ∧ N'.toTangle = M' ∧
          (IsDiscAround F₀ (innerCrossings E X) D ∨ IsDiscAround F₁ (innerCrossings E Y) D) ∧
          (E.fill X).IsPlaneRecord F₀ ∧ (E.fill Y).IsPlaneRecord F₁ ∧
          IsMovieOf N.toKnot F₀ J F₁ S ∧ N.HasPlaneFrames J ∧
          IsMovieOf N'.toKnot F₀ J' F₁ S' ∧ N'.HasPlaneFrames J' ∧ IsotopicOver D S S' := by
  refine forall₃_congr fun E M M' => forall₂_congr fun hM hM' => ?_
  constructor
  · rintro ⟨N, N', D, F₀, F₁, S, S', J, J', hN, hN', h0, -, h⟩
    exact ⟨N, N', D, F₀, F₁, S, S', J, J', hN, hN', Or.inl h0, h⟩
  · rintro ⟨N, N', D, F₀, F₁, S, S', J, J', rfl, rfl, hD, hX, hY, hS, hJ, hS', hJ', h⟩
    have key := isDiscAround_innerCrossings_iff hM hS h.1
    exact ⟨N, N', D, F₀, F₁, S, S', J, J', rfl, rfl, hD.elim id key.2, hD.elim key.1 id, hX, hY, hS,
      hJ, hS', hJ', h⟩

end Ends

end FurtherNotions
