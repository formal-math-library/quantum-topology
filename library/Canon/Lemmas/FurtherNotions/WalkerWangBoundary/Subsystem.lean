/-
Plaquette curves with some of the curves left out.
-/
import Canon.LatticeConjectures.WalkerWang
import Canon.Lemmas.CombinatorialMap.PlaquetteSystem

/-!
# Leaving out curves

If the points of the plaquette curves `L` are mapped to those of `K`, in order on each side, so that
the curves of `L` become curves of `K`, then the string operators of `L` are those of `K`.

## Main definitions

* `FurtherNotions.WalkerWang.mapPoint`: a point of `L` as a point of `K`.

## Main results

* `FurtherNotions.WalkerWang.loopOp_subsystem`, `FurtherNotions.WalkerWang.plaquetteOp_subsystem`.
-/

-- the steps act on states and pairs of junctions, whose types need a larger search for instances
set_option synthInstance.maxSize 1024

namespace FurtherNotions.WalkerWang

open CombinatorialMapB FusionTheory LatticeConjectures

universe u

section Curves

variable {D : Type u} {V E F : Type*} [Fintype D] [DecidableEq D] {Γ : CombinatorialMapB D V E F}
  {P Q : Type*} {L : PlaquetteCurves Γ P} {K : PlaquetteCurves Γ Q}
  (f : ∀ d c top, Fin (Γ.sidePoints L.mid L.corner d c top) ↪o
    Fin (Γ.sidePoints K.mid K.corner d c top))

/-- A point of `L` as a point of `K`. -/
def mapPoint (x : Γ.SidePoint L.mid L.corner) : Γ.SidePoint K.mid K.corner :=
  ⟨x.1, x.2.1, x.2.2.1, f _ _ _ x.2.2.2⟩

/-- On one side the points keep their order. -/
theorem mapPoint_lt_mapPoint {x y : Γ.SidePoint L.mid L.corner} (h₁ : x.1 = y.1)
    (h₂ : x.2.1 = y.2.1) (h₃ : x.2.2.1 = y.2.2.1) :
    ((mapPoint f x).2.2.2 : ℕ) < (mapPoint f y).2.2.2 ↔ (x.2.2.2 : ℕ) < y.2.2.2 := by
  obtain ⟨d, c, top, i⟩ := x
  obtain ⟨d', c', top', j⟩ := y
  dsimp only at h₁ h₂ h₃
  subst h₁ h₂ h₃
  exact (f d c top).lt_iff_lt

/-- Different points stay different. -/
theorem mapPoint_injective : Function.Injective (mapPoint f) := by
  rintro ⟨d, c, top, i⟩ ⟨d', c', top', j⟩ h
  have h₁ : d = d' := congrArg (fun x => x.1) h
  have h₂ : c = c' := congrArg (fun x => x.2.1) h
  have h₃ : top = top' := congrArg (fun x => x.2.2.1) h
  subst h₁ h₂ h₃
  simpa [mapPoint] using h

/-- The legs that a chord passes stay the same. -/
theorem legsPassed_mapPoint {x y : Γ.SidePoint L.mid L.corner} (h : y.2.2.1 = x.2.2.1) :
    legsPassed (mapPoint f x) (mapPoint f y) = legsPassed x y := by
  unfold legsPassed
  refine if_ctx_congr Iff.rfl (fun h₁ => if_congr ?_ rfl rfl) fun _ => rfl
  rw [Prod.Lex.toLex_lt_toLex, Prod.Lex.toLex_lt_toLex]
  exact or_congr Iff.rfl (and_congr_right fun h₂ => mapPoint_lt_mapPoint f h₁.symm h₂ h)

variable {f} {ι : P → Q} (hchord : ∀ x, mapPoint f (L.chord x) = K.chord (mapPoint f x))
  (hjoin : ∀ x, mapPoint f (joinPoint x) = joinPoint (mapPoint f x))
  (hstart : ∀ p, mapPoint f (L.start p) = K.start (ι p))
include hchord hjoin

/-- The curves run through the same points. -/
theorem semiconj_mapPoint : Function.Semiconj (mapPoint f) L.next K.next := fun x => by
  rw [PlaquetteCurves.next, PlaquetteCurves.next, hjoin, hchord]

include hstart in
/-- The points of a curve in order. -/
theorem loop_subsystem (p : P) : K.loop (ι p) = (L.loop p).map (mapPoint f) := by
  have h := semiconj_mapPoint hchord hjoin
  have hper : Function.minimalPeriod K.next (K.start (ι p)) =
      Function.minimalPeriod L.next (L.start p) := by
    rw [← hstart]
    refine Function.minimalPeriod_eq_minimalPeriod_iff.2 fun n => ?_
    rw [Function.IsPeriodicPt, Function.IsPeriodicPt, Function.IsFixedPt, Function.IsFixedPt,
      ← (h.iterate_right n).eq]
    exact (mapPoint_injective f).eq_iff
  refine List.ext_getElem (by simp [PlaquetteCurves.loop, hper]) fun n h₁ h₂ => ?_
  simp only [PlaquetteCurves.loop, List.getElem_iterate, List.getElem_map, ← hstart]
  exact ((h.iterate_right n).eq _).symm

omit hchord hjoin in
variable (L) in
/-- The position of a point on the middle of an edge, read at the tail of the edge. -/
theorem rankFromRight_eq (b : {dir : E → D // Γ.IsBranching dir})
    {x : Γ.SidePoint L.mid L.corner} (hx : x.2.1 = false) :
    L.rankFromRight b x = (if b.1 (Γ.edge x.1) = x.1 then x else joinPoint x).2.2.2 := by
  unfold PlaquetteCurves.rankFromRight
  by_cases h : b.1 (Γ.edge x.1) = x.1
  · rw [if_pos h, if_pos h]
  · rw [if_neg h, if_neg h]
    obtain ⟨d, c, top, i⟩ := x
    dsimp only at hx
    subst hx
    simp [joinPoint, sidePoints]

omit hchord in
/-- Of two points in one sheet on the middle of an edge the same one is on the right. -/
theorem rankFromRight_mapPoint [DecidableEq E] (b : {dir : E → D // Γ.IsBranching dir})
    {x y : Γ.SidePoint L.mid L.corner} (hx : x.2.1 = false) (hy : y.2.1 = false)
    (he : Γ.edge x.1 = Γ.edge y.1) (h : x.2.2.1 = y.2.2.1) :
    K.rankFromRight b (mapPoint f x) < K.rankFromRight b (mapPoint f y) ↔
      L.rankFromRight b x < L.rankFromRight b y := by
  have htail : ∀ {x : Γ.SidePoint L.mid L.corner}, x.2.1 = false →
      let x' := if b.1 (Γ.edge x.1) = x.1 then x else joinPoint x
      x'.1 = b.1 (Γ.edge x.1) ∧ x'.2.1 = false ∧ x'.2.2.1 = x.2.2.1 := by
    intro x hx x'
    by_cases h : b.1 (Γ.edge x.1) = x.1
    · rw [show x' = x from if_pos h]
      exact ⟨h.symm, hx, rfl⟩
    · rw [show x' = joinPoint x from if_neg h]
      refine ⟨?_, (joinPoint_side x).trans hx, ?_⟩
      · rw [joinPoint_dart_of_mid hx]
        exact ((Γ.edge_eq_iff (b.1 (Γ.edge x.1)) x.1).1 (b.2.1 _)).elim (fun e => (h e.symm).elim)
          fun e => by rw [e, Γ.edge_flip_apply, b.2.1, Γ.flip_flip]
      · obtain ⟨d, c, top, i⟩ := x
        dsimp only at hx
        subst hx
        rfl
  have hmap : ∀ {x : Γ.SidePoint L.mid L.corner}, x.2.1 = false →
      K.rankFromRight b (mapPoint f x) =
        (mapPoint f (if b.1 (Γ.edge x.1) = x.1 then x else joinPoint x)).2.2.2 := by
    intro x hx
    rw [rankFromRight_eq K b hx, apply_ite (mapPoint f), hjoin]
    rfl
  rw [hmap hx, hmap hy, rankFromRight_eq L b hx, rankFromRight_eq L b hy]
  obtain ⟨h₁, h₂, h₃⟩ := htail hx
  obtain ⟨h₁', h₂', h₃'⟩ := htail hy
  exact mapPoint_lt_mapPoint f (by rw [h₁, h₁', he]) (h₂.trans h₂'.symm) (by rw [h₃, h₃', h])

omit hjoin in
/-- The steps along a chord. -/
theorem chordSteps_mapPoint (b : {dir : E → D // Γ.IsBranching dir})
    (x : Γ.SidePoint L.mid L.corner) :
    K.chordSteps b (mapPoint f x) (K.chord (mapPoint f x)) = L.chordSteps b x (L.chord x) := by
  rw [← hchord]
  unfold PlaquetteCurves.chordSteps
  rw [legsPassed_mapPoint f (L.chord_sheet x)]
  rfl

include hstart

/-- The steps along a curve. -/
theorem loopSteps_subsystem [DecidableEq E] (b : {dir : E → D // Γ.IsBranching dir}) (p : P) :
    K.loopSteps b (ι p) = L.loopSteps b p := by
  rw [PlaquetteCurves.loopSteps, PlaquetteCurves.loopSteps, loop_subsystem hchord hjoin hstart,
    List.flatMap_map]
  refine congrArg (fun g => List.flatMap g (L.loop p)) (funext fun x => ?_)
  rw [chordSteps_mapPoint hchord, ← hstart]
  refine congrArg (· ++ _) (if_ctx_congr ?_ (fun h => ?_) fun _ => rfl)
  · rw [(mapPoint_injective f).ne_iff]
    rfl
  · have hr := fun h' => rankFromRight_mapPoint hjoin b h.2.1 (L.start_mid p) h.2.2 h'
    have hr' := fun h' => rankFromRight_mapPoint hjoin b (L.start_mid p) h.2.1 h.2.2.symm h'
    refine congrArg (fun o => [Sum.inr (Sum.inr (_, o))]) ?_
    unfold PlaquetteCurves.isHigher
    refine if_ctx_congr Iff.rfl (fun hs => ?_) fun _ => rfl
    exact if_congr Iff.rfl (decide_eq_decide.2 (hr' hs)) (decide_eq_decide.2 (hr hs.symm))

/-- The vertices of a curve. -/
theorem plaquetteVertices_subsystem [DecidableEq V] (p : P) :
    K.plaquetteVertices (ι p) = L.plaquetteVertices p := by
  rw [PlaquetteCurves.plaquetteVertices, PlaquetteCurves.plaquetteVertices,
    loop_subsystem hchord hjoin hstart, List.map_map]
  rfl

end Curves

variable {M D : Type u} [Fintype M] [DecidableEq M] {V E F : Type*}
  [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {Γ : CombinatorialMapB D V E F} {P Q : Type*} {L : PlaquetteCurves Γ P} {K : PlaquetteCurves Γ Q}
  {f : ∀ d c top, Fin (Γ.sidePoints L.mid L.corner d c top) ↪o
    Fin (Γ.sidePoints K.mid K.corner d c top)} {ι : P → Q}
  (hchord : ∀ x, mapPoint f (L.chord x) = K.chord (mapPoint f x))
  (hjoin : ∀ x, mapPoint f (joinPoint x) = joinPoint (mapPoint f x))
  (hstart : ∀ p, mapPoint f (L.start p) = K.start (ι p))
  (T : FusionTheory M) (B : T.Braiding) (b : {dir : E → D // Γ.IsBranching dir})
include hchord hjoin hstart

/-- **The string operators of a curve** do not see the other curves. -/
theorem loopOp_subsystem (p : P) (s : M) : K.loopOp T B b (ι p) s = L.loopOp T B b p s := by
  have hv := plaquetteVertices_subsystem hchord hjoin hstart p
  have hs := loopSteps_subsystem hchord hjoin hstart b p
  have hl := loop_subsystem hchord hjoin hstart p
  have hd : (K.start (ι p)).1 = (L.start p).1 := by rw [← hstart]; rfl
  have he : ∀ e, (∀ x ∈ K.loop (ι p), x.2.1 = false → Γ.edge x.1 ≠ e) ↔
      ∀ x ∈ L.loop p, x.2.1 = false → Γ.edge x.1 ≠ e := fun e => by
    rw [hl, List.forall_mem_map]
    rfl
  unfold PlaquetteCurves.loopOp PlaquetteCurves.transferMatrix
  rw [hs]
  simp only [he, hd]
  unfold PlaquetteCurves.stepMatrix
  generalize K.plaquetteVertices (ι p) = S at hv ⊢
  subst hv
  rfl

/-- The plaquette operator of a curve does not see the other curves. -/
theorem plaquetteOp_subsystem (p : P) : K.plaquetteOp T B b (ι p) = L.plaquetteOp T B b p := by
  simp only [PlaquetteCurves.plaquetteOp, loopOp_subsystem hchord hjoin hstart]

end FurtherNotions.WalkerWang
