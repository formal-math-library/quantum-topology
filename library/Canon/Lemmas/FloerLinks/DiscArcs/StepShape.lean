/-
Drawings whose arcs in a disc carry the crossings of a move differ there as its two sides.
-/
import Canon.Lemmas.FloerLinks.DiscArcs.Crossings

/-!
# The shape of a step from the arcs of the links

Two drawings fit a disc, their links lie over its images in arcs that start and end over the same
points, and the double points on the arcs are those of a kink, a bigon or a positive triangle.
Then the drawings differ in the disc as the two sides of the move.

## Main definitions

* `FloerLinks.DiscArcs.IsArcsMove`: the arcs of two links carry the double points of a move.

## Main results

* `FloerLinks.DiscArcs.IsDrawnArcs.isMoveShape`: one side has the shape of a side of a move.
* `FloerLinks.DiscArcs.IsDrawnArcs.isStepShape`: **the two drawings have the shape of a step.**
-/

noncomputable section

open Set GlFoam FoamCat
open scoped Manifold ContDiff

open FloerLinks.MovePlacement (IsEntry Precedes StartsTogether crossingDet)

namespace FloerLinks.DiscArcs

variable {n n' a : ℕ}

/-- The arcs of two links carry the double points of a positive move: their numbers are those of a
move, no arc of several crosses itself, in a second move one arc is over at both double points,
and in a third move three layers cross pairwise, positively at first, along each arc in opposite
orders. -/
structure IsArcsMove (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n')
    (I : Fin a → Fin n) (lo hi : Fin a → ℝ) (I' : Fin a → Fin n') (lo' hi' : Fin a → ℝ) : Prop where
  kind : IsMoveKind a (arcDoubles L I lo hi).ncard (arcDoubles L' I' lo' hi').ncard
  apart : 2 ≤ a → (∀ y ∈ arcDoubles L I lo hi, y.1.1 ≠ y.2.1) ∧
    ∀ y ∈ arcDoubles L' I' lo' hi', y.1.1 ≠ y.2.1
  second : a = 2 →
    (∀ y ∈ arcDoubles L I lo hi, ∀ y' ∈ arcDoubles L I lo hi, y.1.1 = y'.1.1) ∧
    ∀ y ∈ arcDoubles L' I' lo' hi', ∀ y' ∈ arcDoubles L' I' lo' hi', y.1.1 = y'.1.1
  third : a = 3 → ∃ (T M B : Fin a) (X Y Z X' Y' Z' : ℝ × ℝ), T ≠ M ∧ T ≠ B ∧ M ≠ B ∧
    arcDoubles L I lo hi = {((T, X.1), M, X.2), ((T, Y.1), B, Y.2), ((M, Z.1), B, Z.2)} ∧
    arcDoubles L' I' lo' hi' =
      {((T, X'.1), M, X'.2), ((T, Y'.1), B, Y'.2), ((M, Z'.1), B, Z'.2)} ∧
    CyclicThird.IsPositiveSigns (arcDet L I ((T, X.1), M, X.2)) (arcDet L I ((T, Y.1), B, Y.2))
      (arcDet L I ((M, Z.1), B, Z.2)) ∧
    (X.1 < Y.1 ∧ Y'.1 < X'.1 ∨ Y.1 < X.1 ∧ X'.1 < Y'.1) ∧
    (X.2 < Z.1 ∧ Z'.1 < X'.2 ∨ Z.1 < X.2 ∧ X'.2 < Z'.1) ∧
    (Y.2 < Z.2 ∧ Z'.2 < Y'.2 ∨ Z.2 < Y.2 ∧ Y'.2 < Z'.2)

variable {D : DrawnDiagram}
  {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {h : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} {comp : Fin D.numEdges → Fin n} {u : Fin D.numEdges → ℝ → ℝ}
  {U : Set (ℝ × ℝ)} {m : ℕ} {I : Fin a → Fin n} {lo hi : Fin a → ℝ}

/-- A parameter at a crossing is inside the stretch of its segment. -/
theorem IsDrawnArcs.param_mem_stretch (H : IsDrawnArcs D L h comp u U m I lo hi)
    {e : Fin D.numEdges} {x s v : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (hv : v = x + (u e s - u e 0)) :
    v ∈ Ioo x (x + (u e 1 - u e 0)) := by
  have := H.param_mem_Ioo e hs
  constructor <;> linarith [this.1, this.2]

/-- Different crossings have different segments. -/
theorem branch_ne {c c' : Fin D.numCrossings} (hne : c ≠ c') (b b' : Bool) :
    (bif b then D.overEdge c else D.underEdge c) ≠
      bif b' then D.overEdge c' else D.underEdge c' := fun he => hne <| by
  have hinj := D.crossing_injective
  cases b <;> cases b'
  · exact Sum.inr_injective (hinj (a₁ := .inr c) (a₂ := .inr c') he)
  · exact absurd (hinj (a₁ := .inr c) (a₂ := .inl c') he) Sum.inr_ne_inl
  · exact absurd (hinj (a₁ := .inl c) (a₂ := .inr c') he) Sum.inl_ne_inr
  · exact Sum.inl_injective (hinj (a₁ := .inl c) (a₂ := .inl c') he)

/-- **A drawing whose arcs carry so many double points has the shape of a side of a move.** -/
theorem IsDrawnArcs.isMoveShape (H : IsDrawnArcs D L h comp u U m I lo hi)
    (hapart : 2 ≤ a → ∀ y ∈ arcDoubles L I lo hi, y.1.1 ≠ y.2.1)
    (hinj : a = 3 → ∀ y ∈ arcDoubles L I lo hi, ∀ y' ∈ arcDoubles L I lo hi,
      (y.1.1 = y'.1.1 ∧ y.2.1 = y'.2.1 ∨ y.1.1 = y'.2.1 ∧ y.2.1 = y'.1.1) → y = y') :
    IsMoveShape D U m a (arcDoubles L I lo hi).ncard := by
  refine ⟨H.ncard_inside, H.ncard_entries, fun e he => ?_, fun ha c hc hs => ?_,
    fun ha c c' hc hc' hs => ?_⟩
  · obtain ⟨q, x, hx⟩ := H.exists_startsAt he
    obtain ⟨g, hg⟩ := H.exists_first q
    exact ⟨g, (H.isEntry_iff hg).2 rfl, (H.sameArc_iff hg hx).2 rfl⟩
  · obtain ⟨y, hy, x, x', s, s', hx, hx', -⟩ := H.exists_crossesAt hc
    exact hapart ha y hy ((H.sameArc_iff hx hx').1 hs)
  · obtain ⟨y, hy, hcy⟩ := H.exists_crossesAt hc
    obtain ⟨y', hy', hcy'⟩ := H.exists_crossesAt hc'
    obtain ⟨x, z, -, -, hx, hz, -⟩ := id hcy
    obtain ⟨x', z', -, -, hx', hz', -⟩ := id hcy'
    obtain rfl : y = y' := hinj ha y hy y' hy' (hs.imp
      (And.imp (H.sameArc_iff hx hx').1 (H.sameArc_iff hz hz').1)
      (And.imp (H.sameArc_iff hx hz').1 (H.sameArc_iff hz hx').1))
    exact H.crossesAt_left_unique hcy hcy'

/-- Three layers have at most one double point on two arcs. -/
theorem eq_of_same_arcs {T M B : Fin a} (hTM : T ≠ M) (hTB : T ≠ B) (hMB : M ≠ B)
    {X Y Z : ℝ × ℝ} {S : Set ((Fin a × ℝ) × Fin a × ℝ)}
    (hS : S = {((T, X.1), M, X.2), ((T, Y.1), B, Y.2), ((M, Z.1), B, Z.2)})
    {y y' : (Fin a × ℝ) × Fin a × ℝ} (hy : y ∈ S) (hy' : y' ∈ S)
    (h : y.1.1 = y'.1.1 ∧ y.2.1 = y'.2.1 ∨ y.1.1 = y'.2.1 ∧ y.2.1 = y'.1.1) : y = y' := by
  subst hS
  simp only [mem_insert_iff, mem_singleton_iff] at hy hy'
  rcases hy with rfl | rfl | rfl <;> rcases hy' with rfl | rfl | rfl <;> grind

variable {D' : DrawnDiagram}
  {L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n'}
  {h' : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} {comp' : Fin D'.numEdges → Fin n'} {u' : Fin D'.numEdges → ℝ → ℝ}
  {I' : Fin a → Fin n'} {lo' hi' : Fin a → ℝ}

/-- Segments on arcs that start over one point start together. -/
theorem IsDrawnArcs.startsTogether (H : IsDrawnArcs D L h comp u U m I lo hi)
    (H' : IsDrawnArcs D' L' h' comp' u' U m I' lo' hi') {q : Fin a}
    (hlo : h.symm (planeProj (L (I q) (lo q))) = h'.symm (planeProj (L' (I' q) (lo' q))))
    {x x' : ℝ} {e : Fin D.numEdges} {e' : Fin D'.numEdges}
    (hx : StartsAt L comp u I lo hi q x e) (hx' : StartsAt L' comp' u' I' lo' hi' q x' e') :
    StartsTogether D D' U e e' := by
  obtain ⟨g, hg⟩ := H.exists_first q
  obtain ⟨g', hg'⟩ := H'.exists_first q
  refine ⟨g, g', (H.isEntry_iff hg).2 rfl, (H'.isEntry_iff hg').2 rfl, ?_,
    (H.precedes_iff hg hx).2 ⟨rfl, hx.1⟩, (H'.precedes_iff hg' hx').2 ⟨rfl, hx'.1⟩⟩
  rw [← h.symm_apply_apply (D.tail g), ← H.proj_tail, ← hg.2.2, hlo, hg'.2.2, H'.proj_tail,
    h'.symm_apply_apply]

/-- **Two drawings whose arcs carry the double points of a positive move, starting and ending
over the same points, have the shape of a step.** -/
theorem IsDrawnArcs.isStepShape (H : IsDrawnArcs D L h comp u U m I lo hi)
    (H' : IsDrawnArcs D' L' h' comp' u' U m I' lo' hi')
    (hA : IsArcsMove L L' I lo hi I' lo' hi')
    (hlo : ∀ q, h.symm (planeProj (L (I q) (lo q))) = h'.symm (planeProj (L' (I' q) (lo' q))))
    (hhi : ∀ q, h.symm (planeProj (L (I q) (hi q))) = h'.symm (planeProj (L' (I' q) (hi' q)))) :
    MovePlacement.IsStepShape D D' U m := by
  have hinj : a = 3 → (∀ y ∈ arcDoubles L I lo hi, ∀ y' ∈ arcDoubles L I lo hi,
      (y.1.1 = y'.1.1 ∧ y.2.1 = y'.2.1 ∨ y.1.1 = y'.2.1 ∧ y.2.1 = y'.1.1) → y = y') ∧
      ∀ y ∈ arcDoubles L' I' lo' hi', ∀ y' ∈ arcDoubles L' I' lo' hi',
      (y.1.1 = y'.1.1 ∧ y.2.1 = y'.2.1 ∨ y.1.1 = y'.2.1 ∧ y.2.1 = y'.1.1) → y = y' := fun ha => by
    obtain ⟨T, M, B, X, Y, Z, X', Y', Z', n1, n2, n3, e, e', -⟩ := hA.third ha
    exact ⟨fun y hy y' hy' => eq_of_same_arcs n1 n2 n3 e hy hy',
      fun y hy y' hy' => eq_of_same_arcs n1 n2 n3 e' hy hy'⟩
  refine ⟨a, _, _, hA.kind, H.isMoveShape (fun ha => (hA.apart ha).1) (fun ha => (hinj ha).1),
    H'.isMoveShape (fun ha => (hA.apart ha).2) (fun ha => (hinj ha).2), fun p p' => ?_,
    fun ha => ⟨fun c c' hc hc' => ?_, fun c c' hc hc' => ?_⟩, fun ha => ?_⟩
  · rw [H.joins_iff, H'.joins_iff]
    refine exists_congr fun q => and_congr ?_ ?_
    · rw [← h.eq_symm_apply, ← h'.eq_symm_apply, hlo]
    · rw [← h.eq_symm_apply, ← h'.eq_symm_apply, hhi]
  · obtain ⟨y, hy, x, -, -, -, hx, -⟩ := H.exists_crossesAt hc
    obtain ⟨y', hy', x', -, -, -, hx', -⟩ := H.exists_crossesAt hc'
    exact (H.sameArc_iff hx hx').2 ((hA.second ha).1 y hy y' hy')
  · obtain ⟨y, hy, x, -, -, -, hx, -⟩ := H'.exists_crossesAt hc
    obtain ⟨y', hy', x', -, -, -, hx', -⟩ := H'.exists_crossesAt hc'
    exact (H'.sameArc_iff hx hx').2 ((hA.second ha).2 y hy y' hy')
  obtain ⟨T, M, B, X, Y, Z, X', Y', Z', n1, n2, n3, e, e', hsign, o1, o2, o3⟩ := hA.third ha
  have mX : ((T, X.1), M, X.2) ∈ arcDoubles L I lo hi := e ▸ by simp
  have mY : ((T, Y.1), B, Y.2) ∈ arcDoubles L I lo hi := e ▸ by simp
  have mZ : ((M, Z.1), B, Z.2) ∈ arcDoubles L I lo hi := e ▸ by simp
  obtain ⟨x, hxm, hx⟩ := H.exists_crossing_of_mem mX
  obtain ⟨y, hym, hy⟩ := H.exists_crossing_of_mem mY
  obtain ⟨z, hzm, hz⟩ := H.exists_crossing_of_mem mZ
  obtain ⟨x', hxm', hx'⟩ :=
    H'.exists_crossing_of_mem (y := ((T, X'.1), M, X'.2)) (e' ▸ by simp)
  obtain ⟨y', hym', hy'⟩ :=
    H'.exists_crossing_of_mem (y := ((T, Y'.1), B, Y'.2)) (e' ▸ by simp)
  obtain ⟨z', hzm', hz'⟩ :=
    H'.exists_crossing_of_mem (y := ((M, Z'.1), B, Z'.2)) (e' ▸ by simp)
  have dx := H.det_pos_iff mX hx
  have dy := H.det_pos_iff mY hy
  have dz := H.det_pos_iff mZ hz
  obtain ⟨xo, xu, xs, xs', pxo, pxu, xmem, xmem', -, exo, exu⟩ := hx
  obtain ⟨yo, yu, ys, ys', pyo, pyu, ymem, ymem', -, eyo, eyu⟩ := hy
  obtain ⟨zo, zu, zs, zs', pzo, pzu, zmem, zmem', -, ezo, ezu⟩ := hz
  obtain ⟨xo', xu', t, t', qxo, qxu, tmem, tmem', -, fxo, fxu⟩ := hx'
  obtain ⟨yo', yu', v, v', qyo, qyu, vmem, vmem', -, fyo, fyu⟩ := hy'
  obtain ⟨zo', zu', w, w', qzo, qzu, wmem, wmem', -, fzo, fzu⟩ := hz'
  have hxy : x ≠ y := fun he => n3 (H.startsAt_unique pxu (he ▸ pyu)).1
  have hxz : x ≠ z := fun he => n1 (H.startsAt_unique pxo (he ▸ pzo)).1
  have hyz : y ≠ z := fun he => n1 (H.startsAt_unique pyo (he ▸ pzo)).1
  have hxy' : x' ≠ y' := fun he => n3 (H'.startsAt_unique qxu (he ▸ qyu)).1
  have hxz' : x' ≠ z' := fun he => n1 (H'.startsAt_unique qxo (he ▸ qzo)).1
  have hyz' : y' ≠ z' := fun he => n1 (H'.startsAt_unique qyo (he ▸ qzo)).1
  have e1 : D.overEdge x ≠ D.overEdge y := branch_ne hxy true true
  have e2 : D.underEdge x ≠ D.overEdge z := branch_ne hxz false true
  have e3 : D.underEdge y ≠ D.underEdge z := branch_ne hyz false false
  have f1 : D'.overEdge y' ≠ D'.overEdge x' := branch_ne hxy'.symm true true
  have f2 : D'.overEdge z' ≠ D'.underEdge x' := branch_ne hxz'.symm true false
  have f3 : D'.underEdge z' ≠ D'.underEdge y' := branch_ne hyz'.symm false false
  refine ⟨x, y, z, x', y', z',
    ⟨⟨hxm, hym, hzm⟩, hxy, hxz, hyz, (H.sameArc_iff pxo pyo).2 rfl, (H.sameArc_iff pxu pzo).2 rfl,
      (H.sameArc_iff pyu pzu).2 rfl⟩,
    ⟨⟨hxm', hym', hzm'⟩, hxy', hxz', hyz', (H'.sameArc_iff qxo qyo).2 rfl,
      (H'.sameArc_iff qxu qzo).2 rfl, (H'.sameArc_iff qyu qzu).2 rfl⟩,
    H.startsTogether H' (hlo T) pxo qxo, H.startsTogether H' (hlo M) pxu qxu,
    H.startsTogether H' (hlo B) pyu qyu, ?_, ?_, ?_, ?_⟩
  · simp only [CyclicThird.IsPositiveSigns] at hsign ⊢
    rwa [dx, dy, dz]
  · rw [H.precedes_iff_lt e1 pxo pyo (H.param_mem_stretch xmem exo)
      (H.param_mem_stretch ymem eyo), H'.precedes_iff_lt f1 qyo qxo
      (H'.param_mem_stretch vmem fyo) (H'.param_mem_stretch tmem fxo)]
    rcases o1 with ⟨p, p'⟩ | ⟨p, p'⟩
    exacts [iff_of_true p p', iff_of_false p.not_gt p'.not_gt]
  · rw [H.precedes_iff_lt e2 pxu pzo (H.param_mem_stretch xmem' exu)
      (H.param_mem_stretch zmem ezo), H'.precedes_iff_lt f2 qzo qxu
      (H'.param_mem_stretch wmem fzo) (H'.param_mem_stretch tmem' fxu)]
    rcases o2 with ⟨p, p'⟩ | ⟨p, p'⟩
    exacts [iff_of_true p p', iff_of_false p.not_gt p'.not_gt]
  · rw [H.precedes_iff_lt e3 pyu pzu (H.param_mem_stretch ymem' eyu)
      (H.param_mem_stretch zmem' ezu), H'.precedes_iff_lt f3 qzu qyu
      (H'.param_mem_stretch wmem' fzu) (H'.param_mem_stretch vmem' fyu)]
    rcases o3 with ⟨p, p'⟩ | ⟨p, p'⟩
    exacts [iff_of_true p p', iff_of_false p.not_gt p'.not_gt]

end FloerLinks.DiscArcs

end
