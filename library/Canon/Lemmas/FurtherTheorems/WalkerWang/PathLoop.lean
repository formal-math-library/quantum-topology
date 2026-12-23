/-
The exchange of a string along a path with the string along the curve of a two-cell.
-/
import Canon.Lemmas.FurtherTheorems.WalkerWang.LoopPasses
import Canon.Lemmas.FurtherTheorems.WalkerWang.PathSteps
import Canon.Lemmas.FurtherTheorems.WalkerWang.PathTensor

/-!
# Paths and the curves of two-cells

A path that follows other curves than those of the two-cells meets the curve of a two-cell only
where it steps sideways over it. At the vertices that both pass the strings along them exchange. On
an edge along which both run the exchanges at its two ends are inverse to each other, unless the
path steps over the curve there: then their senses are opposite.

## Main definitions

* `FurtherNotions.BoundaryStrings.StringPath.passes`: the points at which a path passes ends of edges.

## Main results

* `FurtherNotions.BoundaryStrings.StringPath.mulTensor_loopTensor_eq`: the exchange at a vertex.
-/

-- the sums over states and junctions need a larger search for instances
set_option synthInstance.maxSize 1024

open CombinatorialMapB FusionTheory LatticeConjectures LatticeConjectures.RegularModel
  FurtherTheorems.WalkerWang FurtherNotions.WalkerWang

universe u

namespace FurtherTheorems.WalkerWang

variable {D : Type u} {V E F : Type*} [Fintype D] [DecidableEq D] {Γ : CombinatorialMapB D V E F}
  {Q : Type*} {K : PlaquetteCurves Γ Q}

/-- The points on the middles of edges at which a curve passes are those of its track. -/
theorem exists_mem_track_loop_iff {q : Q} {y : Γ.SidePoint K.mid K.corner} (hy : y.2.1 = false) :
    (∃ e, (e, y) ∈ track {x | x ∈ K.loop q}) ↔ y ∈ K.loop q ∨ K.chord y ∈ K.loop q := by
  constructor
  · rintro ⟨_ | _, -, h⟩
    · obtain ⟨n, hn⟩ := K.mem_loop_iff_iterate.1 h
      dsimp only [cond_false] at hn
      obtain ⟨m, hm⟩ : ∃ m, K.next^[m + 1] (K.start q) = joinPoint y := by
        refine ⟨n + Function.minimalPeriod K.next (K.start q) - 1, ?_⟩
        have := K.minimalPeriod_next_pos (K.start q)
        rw [Nat.sub_add_cancel (by omega), Function.iterate_add_apply,
          Function.iterate_minimalPeriod, hn]
      refine Or.inr (K.mem_loop_iff_iterate.2 ⟨m, ?_⟩)
      rw [Function.iterate_succ_apply', PlaquetteCurves.next] at hm
      rw [← joinPoint_joinPoint y, ← hm, joinPoint_joinPoint, K.chord_chord]
    · exact Or.inl h
  · rintro (h | h)
    · exact ⟨true, hy, h⟩
    · refine ⟨false, hy, ?_⟩
      have h' := K.iterate_next_mem_loop h 1
      rwa [Function.iterate_one, PlaquetteCurves.next, K.chord_chord] at h'

open scoped Classical in
/-- The sense of an exchange with a point changes when the point is moved over the other string. -/
theorem exchangeSense_eq_xor (e along o o' : Bool) {i j k : ℕ} (hj : o = o' → i ≠ j)
    (hk : o = o' → i ≠ k) :
    exchangeSense (e == decide (i < j)) along o o' =
      (exchangeSense (e == decide (i < k)) along o o' ^^ decide (o = o' ∧ i ∈ Set.uIoo j k)) := by
  by_cases h : o = o'
  · have hj := hj h
    have hk := hk h
    subst h
    have hb : i ∈ Set.uIoo j k ↔ (i < j ↔ ¬i < k) := by
      simp only [Set.uIoo, Set.mem_Ioo, inf_lt_iff, lt_sup_iff]
      omega
    simp only [true_and, hb]
    by_cases h₁ : i < j <;> by_cases h₂ : i < k <;> simp only [h₁, h₂] <;>
      cases e <;> cases along <;> cases o <;> simp [exchangeSense]
  · have h' : decide (o = o' ∧ i ∈ Set.uIoo j k) = false := decide_eq_false fun h' => h h'.1
    rw [h', Bool.xor_false]
    exact exchangeSense_of_ne _ _ _ h

end FurtherTheorems.WalkerWang

namespace FurtherNotions.BoundaryStrings.StringPath

variable {D : Type u} {V E F : Type*} [Fintype D] [DecidableEq D] [DecidableEq V]
  {Γ : CombinatorialMapB D V E F} {P Q : Type*} {K : PlaquetteCurves Γ Q} (C : StringPath K)

/-- The points at which a path passes the ends of edges: it leaves an edge for a vertex at the entry
point of a visit and comes from the vertex at its exit point. -/
def passes : Set (Bool × Γ.SidePoint K.mid K.corner) :=
  {p | ∃ i < C.visitCount, p = (true, C.entryPoint i) ∨ p = (false, K.exitPoint (C.entryPoint i))}

omit [DecidableEq V] in
/-- A path passes the end of an edge at most once. -/
theorem passesOnce : PassesOnce C.passes := by
  constructor
  · rintro _ ⟨i, hi, rfl | rfl⟩
    · exact C.entryPoint_side i
    · exact K.exitPoint_side (C.entryPoint_side i)
  · rintro _ ⟨i, hi, rfl | rfl⟩ _ ⟨j, hj, rfl | rfl⟩ h
    · rw [C.eq_of_entryPoint_dart_eq hi hj h]
    · exact absurd h.symm (C.exitPoint_dart_ne hj hi)
    · exact absurd h (C.exitPoint_dart_ne hi hj)
    · rw [C.eq_of_exitPoint_dart_eq hi hj h]

omit [DecidableEq V] in
/-- At an edge that does not lead to an end of the path the path goes on with the next visit. -/
theorem exists_joint {p : Bool × Γ.SidePoint K.mid K.corner} (hp : p ∈ C.passes)
    (hs : Γ.vert (Γ.flip p.2.1) ≠ C.source) (ht : Γ.vert (Γ.flip p.2.1) ≠ C.target) :
    ∃ i < C.visitCount, (true, C.entryPoint (i + 1)) ∈ C.passes ∧
      Γ.edge p.2.1 = Γ.edge (C.entryPoint (i + 1)).1 := by
  have hC : C.stop = C.start → (true, C.entryPoint C.visitCount) ∈ C.passes := fun hC =>
    ⟨0, C.visitCount_pos, Or.inl (by rw [C.entryPoint_visitCount, hC, C.entryPoint_zero])⟩
  obtain ⟨i, hi, rfl | rfl⟩ := hp
  · rcases i with _ | i
    · obtain ⟨n, hn⟩ : ∃ n, C.visitCount = n + 1 :=
        ⟨_, (Nat.succ_pred_eq_of_pos C.visitCount_pos).symm⟩
      by_cases h : C.stop = C.start
      · refine ⟨n, by omega, hn ▸ hC h, ?_⟩
        rw [← hn, C.entryPoint_visitCount, h, C.entryPoint_zero]
      · refine absurd ?_ hs
        rw [C.entryPoint_zero, C.source_eq]
    · exact ⟨i, by omega, ⟨i + 1, hi, Or.inl rfl⟩, rfl⟩
  · have h := C.entryPoint_succ_dart hi
    refine ⟨i, hi, ?_, by rw [h, Γ.edge_flip_apply]⟩
    rcases Nat.lt_or_ge (i + 1) C.visitCount with h' | h'
    · exact ⟨i + 1, h', Or.inl rfl⟩
    · obtain h' : i + 1 = C.visitCount := by omega
      by_cases hs : C.stop = C.start
      · exact h' ▸ hC hs
      · refine absurd ?_ ht
        rw [← h, h', C.entryPoint_visitCount, C.target_eq]

omit [DecidableEq V] in
/-- A path that does not follow a curve passes no edge at a point of the curve. -/
theorem ne_of_mem_passes {q : Q}
    (hC : ∀ x ∈ C.start :: C.inner, x ∉ K.loop q ∧ K.chord x ∉ K.loop q) :
    ∀ p ∈ track {x | x ∈ K.loop q}, ∀ p' ∈ C.passes, p.2 ≠ p'.2 := by
  rintro ⟨e, y⟩ hp p' hp' rfl
  have h := (exists_mem_track_loop_iff hp.1).1 ⟨e, hp⟩
  obtain ⟨i, hi, rfl | rfl⟩ := hp'
  · exact h.elim (hC _ (C.entryPoint_mem hi)).1 (hC _ (C.entryPoint_mem hi)).2
  · have hx : K.next^[K.visitLength (C.entryPoint i) - 1] (C.entryPoint i) ∈
        C.start :: C.inner := by
      rw [C.cons_inner_eq_flatMap, List.mem_flatMap]
      refine ⟨_, C.entryPoint_of_lt hi ▸ List.getElem_mem hi, List.mem_iterate.2 ⟨_, ?_, rfl⟩⟩
      have := (K.visitLength_spec (C.entryPoint_side i)).1
      omega
    obtain ⟨h₁, h₂⟩ := hC _ hx
    refine h.elim h₂ fun h => h₁ ?_
    dsimp only [PlaquetteCurves.exitPoint] at h
    rwa [K.chord_chord] at h

/-- Between its visits `n` and `n + 1` the path steps over the curve `q`. -/
def Crosses (q : Q) (n : ℕ) : Prop :=
  ∃ y : Γ.SidePoint K.mid K.corner, (y ∈ K.loop q ∨ K.chord y ∈ K.loop q) ∧ y.2.1 = false ∧
    y.1 = (C.entryPoint (n + 1)).1 ∧ y.2.2.1 = (C.entryPoint (n + 1)).2.2.1 ∧
    (y.2.2.2 : ℕ) ∈ Set.uIoo ((joinPoint (K.exitPoint (C.entryPoint n))).2.2.2 : ℕ)
      (C.entryPoint (n + 1)).2.2.2

omit [DecidableEq V] in
variable {C} in
/-- Whether the path steps over a curve is seen at the point of the curve on the edge. -/
theorem crosses_iff {q : Q} (hP : IsTrack (track {x | x ∈ K.loop q})) {n : ℕ}
    {e : Bool} {y : Γ.SidePoint K.mid K.corner} (hy : (e, y) ∈ track {x | x ∈ K.loop q})
    (hd : y.1 = (C.entryPoint (n + 1)).1) :
    C.Crosses q n ↔ y.2.2.1 = (C.entryPoint (n + 1)).2.2.1 ∧
      (y.2.2.2 : ℕ) ∈ Set.uIoo ((joinPoint (K.exitPoint (C.entryPoint n))).2.2.2 : ℕ)
        (C.entryPoint (n + 1)).2.2.2 := by
  constructor
  · rintro ⟨y', h₁, h₂, h₃, h₄⟩
    obtain ⟨e', he'⟩ := (exists_mem_track_loop_iff h₂).2 h₁
    obtain rfl : y' = y := congrArg Prod.snd (hP.unique _ he' _ hy (h₃.trans hd.symm))
    exact h₄
  · exact fun h => ⟨y, (exists_mem_track_loop_iff hy.1).1 ⟨e, hy⟩, hy.1, hd, h⟩

section Tensor

variable {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M} {B : T.Braiding}
  {b : {dir : E → D // Γ.IsBranching dir}} {C}

/-- A string passes the vertices of its path. -/
theorem isPass_tensor {i : ℕ} (hi : i < C.visitCount) (s : M)
    (A : D → (Σ a b c, T.V a b c) → Prop) :
    IsPass b B C.passes s _ (C.tensor T B b s A (Γ.vert (C.entryPoint i).1)) (C.entryPoint i) :=
  ⟨⟨i, hi, Or.inl rfl⟩, ⟨i, hi, Or.inr rfl⟩, C.exitPoint_dart_ne hi hi, rfl,
    funext₃ fun ℓ' ℓ g => tensor_vert_entryPoint hi s A ℓ' ℓ g⟩

/-- A string is absent at the vertices off its path and its ends. -/
theorem tensor_eq_ite (s : M) (A : D → (Σ a b c, T.V a b c) → Prop) {v : V} (hv : v ∉ C.vertices)
    (hs : v ≠ C.source) (ht : v ≠ C.target) (ℓ' ℓ : T.LocalConfig Γ v)
    (g : {d // Γ.vert d = v} → Option (Σ a b c, T.V a b c)) :
    C.tensor T B b s A v ℓ' ℓ g = if ℓ' = ℓ ∧ ∀ d, g d = none then 1 else 0 := by
  classical
  have h : ∀ d : {d // Γ.vert d = v}, ¬(d.1 = C.stop.1 ∨ d.1 = Γ.flip C.start.1) := by
    rintro ⟨d, rfl⟩ (rfl | rfl)
    exacts [ht C.target_eq.symm, hs C.source_eq.symm]
  rw [StringPath.tensor, if_neg hv]
  refine if_congr ?_ rfl rfl
  simp only [h, if_false]
  exact ⟨fun hh => ⟨Prod.ext (funext fun d => (hh.2 d).2) hh.1, fun d => (hh.2 d).1⟩,
    fun hh => ⟨congrArg Prod.snd hh.1, fun d => ⟨hh.2 d, by rw [hh.1]⟩⟩⟩

omit [DecidableEq V] in
open scoped Classical in
/-- **The exchanges at the two ends of an edge** along which both a path and a curve run: they have
opposite senses if the path steps over the curve there, and the same one otherwise. -/
theorem exists_trackExchange_eq {q : Q} (hP : IsTrack (track {x | x ∈ K.loop q}))
    (hne : ∀ p ∈ track {x | x ∈ K.loop q}, ∀ p' ∈ C.passes, p.2 ≠ p'.2) {n : ℕ}
    (hn : n < C.visitCount) (hv : (true, C.entryPoint (n + 1)) ∈ C.passes)
    {e : Bool} {y : Γ.SidePoint K.mid K.corner} (hy : (e, y) ∈ track {x | x ∈ K.loop q})
    (hd : y.1 = (C.entryPoint (n + 1)).1) : ∃ top σ, ∀ s t,
      trackExchange B b t s (track {x | x ∈ K.loop q}) C.passes y.1 =
        endExchange B t s e true (runsAlong Γ b e y.1) top σ ∧
      trackExchange B b t s (track {x | x ∈ K.loop q}) C.passes (Γ.flip y.1) =
        endExchange B t s (!e) false (runsAlong Γ b e y.1) top (σ ^^ decide (C.Crosses q n)) := by
  have hexit : (false, K.exitPoint (C.entryPoint n)) ∈ C.passes := ⟨n, hn, Or.inr rfl⟩
  have hdx := C.entryPoint_succ_dart hn
  have hf := joinPoint_dart_of_mid hy.1
  have h₁ := fun s t => funext₂ fun j k => trackExchange_eq B (b := b) (s := t) (t := s) hP.1
    C.passesOnce hy hv hd.symm j k
  have h₂ := fun s t => funext₂ fun j k => trackExchange_eq B (b := b) (s := t) (t := s) hP.1
    C.passesOnce (hP.joinPoint_mem _ hy) hexit (by rw [hf, hd, hdx, Γ.flip_flip]) j k
  simp only [hf] at h₁ h₂
  simp only [h₁, h₂]
  have hyu : y ≠ joinPoint (K.exitPoint (C.entryPoint n)) := fun h =>
    hne _ (hP.joinPoint_mem _ hy) _ hexit (by dsimp only; rw [h, joinPoint_joinPoint])
  have hyv := hne _ hy _ hv
  have hc := crosses_iff hP hy hd
  have hu : K.exitPoint (C.entryPoint n) = joinPoint (joinPoint (K.exitPoint (C.entryPoint n))) :=
    (joinPoint_joinPoint _).symm
  obtain ⟨d, top, j, k, hj, hk⟩ := C.exists_joinPoint_exitPoint_eq hn
  rw [hj] at hyu hc hu
  rw [hk] at hyv hc hd
  rw [hu, hk]
  clear hu hj hk h₁ h₂ hexit hf hv
  have hy₀ := hy.1
  obtain ⟨d', c, top', i⟩ := y
  obtain rfl : c = false := hy₀
  obtain rfl : d' = d := hd
  refine ⟨top, exchangeSense (e == decide ((i : ℕ) < k)) (runsAlong Γ b e d') top' top,
    fun s t => ⟨rfl, (pointExchange_joinPoint B b t s e true (x := ⟨d', false, top', i⟩)
      (x' := ⟨d', false, top, j⟩) rfl rfl rfl hyu).trans ?_⟩⟩
  have hi : ∀ l : Fin (Γ.sidePoints K.mid K.corner d' false top),
      (⟨d', false, top', i⟩ : Γ.SidePoint K.mid K.corner) ≠ ⟨d', false, top, l⟩ → top' = top →
        (i : ℕ) ≠ l := by
    rintro l h rfl hl
    exact h (by rw [Fin.ext hl])
  congr 1
  refine (exchangeSense_eq_xor e _ top' top (hi j hyu) (hi k hyv)).trans ?_
  rw [decide_eq_decide.2 hc]

omit [DecidableEq V] in
/-- The ends of an edge see the same sense of a path. -/
theorem runsAlong_of_mem_passes [DecidableEq E] {p : Bool × Γ.SidePoint K.mid K.corner}
    (hp : p ∈ C.passes) : runsAlong Γ b p.1 p.2.1 = C.along b (Γ.edge p.2.1) := by
  obtain ⟨n, hn, rfl | rfl⟩ := hp
  · exact (C.along_entryPoint b hn.le).symm
  · have h := C.along_edge b hn (Or.inr rfl)
    rwa [decide_eq_false (C.exitPoint_dart_ne hn hn), eq_comm] at h

/-- A curve passes the vertices at both ends of the edges of its track. -/
theorem vert_mem_of_mem_track {q : Q} (hP : IsTrack (track {x | x ∈ K.loop q}))
    {p : Bool × Γ.SidePoint K.mid K.corner} (hp : p ∈ track {x | x ∈ K.loop q}) :
    Γ.vert p.2.1 ∈ K.plaquetteVertices q ∧ Γ.vert (Γ.flip p.2.1) ∈ K.plaquetteVertices q := by
  have key : ∀ p ∈ track {x | x ∈ K.loop q}, Γ.vert p.2.1 ∈ K.plaquetteVertices q := by
    intro p hp
    rcases (exists_mem_track_loop_iff hp.1).1 ⟨p.1, hp⟩ with h | h
    · exact List.mem_toFinset.2 (List.mem_map.2 ⟨_, h, rfl⟩)
    · exact List.mem_toFinset.2 (List.mem_map.2 ⟨_, h, K.chord_vert _⟩)
  refine ⟨key p hp, ?_⟩
  have h := key _ (hP.joinPoint_mem p hp)
  rwa [joinPoint_dart_of_mid hp.1] at h

/-- Where a path and a curve that does not pass its ends run along one edge, the path goes on with a
visit. -/
theorem exists_joint_of_mem_track {q : Q} (hP : IsTrack (track {x | x ∈ K.loop q}))
    (hs : C.source ∉ K.plaquetteVertices q) (ht : C.target ∉ K.plaquetteVertices q)
    {p p' : Bool × Γ.SidePoint K.mid K.corner} (hp : p ∈ track {x | x ∈ K.loop q})
    (hp' : p' ∈ C.passes) (h : p'.2.1 = p.2.1) : ∃ n < C.visitCount,
      (true, C.entryPoint (n + 1)) ∈ C.passes ∧ ∃ p₀ ∈ track {x | x ∈ K.loop q},
        p₀.2.1 = (C.entryPoint (n + 1)).1 ∧ Γ.edge p₀.2.1 = Γ.edge p.2.1 := by
  have hv := (vert_mem_of_mem_track hP hp).2
  rw [← h] at hv
  obtain ⟨n, hn, h₁, h₂⟩ := C.exists_joint hp' (fun e => hs (e ▸ hv)) fun e => ht (e ▸ hv)
  refine ⟨n, hn, h₁, ?_⟩
  rw [h] at h₂
  rcases (Γ.edge_eq_iff _ _).1 h₂ with h₃ | h₃
  · exact ⟨p, hp, h₃.symm, rfl⟩
  · have hf := joinPoint_dart_of_mid hp.1
    exact ⟨_, hP.joinPoint_mem p hp, hf.trans h₃.symm,
      (congrArg Γ.edge hf).trans (Γ.edge_flip_apply _)⟩

open scoped Classical in
/-- **The exchanges at the two ends of an edge are inverse to each other** where the path does not
step over the curve, or where the sense does not matter. -/
theorem sum_trackExchange_mul {q : Q} (hP : IsTrack (track {x | x ∈ K.loop q}))
    (hne : ∀ p ∈ track {x | x ∈ K.loop q}, ∀ p' ∈ C.passes, p.2 ≠ p'.2)
    (hs : C.source ∉ K.plaquetteVertices q) (ht : C.target ∉ K.plaquetteVertices q) (s t : M)
    (d : D) (hX : ∀ n < C.visitCount, Γ.edge (C.entryPoint (n + 1)).1 = Γ.edge d → C.Crosses q n →
      ∀ e e' o top σ, endExchange B t s e e' o top (!σ) = endExchange B t s e e' o top σ)
    (y y' : (Σ a b c, T.V a b c) × (Σ a b c, T.V a b c)) :
    ∑ z, trackExchange B b t s (track {x | x ∈ K.loop q}) C.passes d y z *
        trackExchange B b t s (track {x | x ∈ K.loop q}) C.passes (Γ.flip d) y' z =
      if y = y' then (if ∃ p ∈ track {x | x ∈ K.loop q}, ∃ p' ∈ C.passes, p'.2.1 = p.2.1 ∧
        Γ.edge p.2.1 = Γ.edge d ∧ y.1.1 = s ∧ y.2.1 = t ∧
          junctionOld (runsAlong Γ b p'.1 p.2.1) y.1 = junctionNew (runsAlong Γ b p.1 p.2.1) y.2
        then 1 else 0) else 0 := by
  by_cases hj : ∃ p ∈ track {x | x ∈ K.loop q}, ∃ p' ∈ C.passes, p'.2.1 = p.2.1 ∧
    Γ.edge p.2.1 = Γ.edge d
  · obtain ⟨p, hp, p', hp', h, hd⟩ := hj
    obtain ⟨n, hn, hv, ⟨e, x⟩, hx, hxd, hxe⟩ := exists_joint_of_mem_track hP hs ht hp hp' h
    dsimp only at hxd hxe
    rw [hd] at hxe
    obtain ⟨top, σ, h⟩ := exists_trackExchange_eq (B := B) (b := b) hP hne hn hv hx hxd
    obtain ⟨h₁, h₂⟩ := h s t
    replace h₂ : trackExchange B b t s (track {x | x ∈ K.loop q}) C.passes (Γ.flip x.1) =
        endExchange B t s (!e) (!true) (runsAlong Γ b e x.1) top σ := by
      rw [h₂]
      by_cases hc : C.Crosses q n
      · rw [decide_eq_true hc, Bool.xor_true, hX n hn (hxd ▸ hxe) hc]
        rfl
      · rw [decide_eq_false hc, Bool.xor_false]
        rfl
    have key := sum_endExchange_mul B t s e true (runsAlong Γ b e x.1) top σ
    rw [← h₁, ← h₂] at key
    have ho : runsAlong Γ b true x.1 = (runsAlong Γ b e x.1 ^^ e ^^ true) := by
      rw [runsAlong, runsAlong]
      cases e <;> simp
    have hr : ∀ y : (Σ a b c, T.V a b c) × (Σ a b c, T.V a b c),
        (∃ p ∈ track {x | x ∈ K.loop q}, ∃ p' ∈ C.passes, p'.2.1 = p.2.1 ∧
          Γ.edge p.2.1 = Γ.edge d ∧ y.1.1 = s ∧ y.2.1 = t ∧ junctionOld
            (runsAlong Γ b p'.1 p.2.1) y.1 = junctionNew (runsAlong Γ b p.1 p.2.1) y.2) ↔
        y.1.1 = s ∧ y.2.1 = t ∧ junctionOld (runsAlong Γ b e x.1 ^^ e ^^ true) y.1 =
          junctionNew (runsAlong Γ b e x.1) y.2 := by
      intro y
      rw [← ho]
      constructor
      · rintro ⟨p, hp, p', hp', h, hd', h₃, h₄, h₅⟩
        have h₆ := runsAlong_eq_of_edge_eq (b := b) hP hp hx (hd'.trans hxe.symm)
        have h₇ := (runsAlong_of_mem_passes (b := b) hp').trans
          ((congrArg _ (by rw [h, hd', ← hxe, hxd])).trans
            (runsAlong_of_mem_passes (b := b) hv).symm)
        dsimp only at h₆ h₇
        rw [h, ← hxd] at h₇
        exact ⟨h₃, h₄, by rwa [h₆, h₇] at h₅⟩
      · exact fun h => ⟨_, hx, _, hv, hxd.symm, hxe, h⟩
    simp only [hr]
    rcases (Γ.edge_eq_iff _ _).1 hxe with h₃ | h₃
    · rw [h₃]
      exact key y y'
    · rw [h₃, Γ.flip_flip, Finset.sum_congr rfl fun _ _ => mul_comm _ _, key y' y]
      by_cases h : y = y'
      · rw [h]
      · rw [if_neg h, if_neg (Ne.symm h)]
  · have h₀ : ∀ y z, trackExchange B b t s (track {x | x ∈ K.loop q}) C.passes d y z = 0 :=
      fun y z => dif_neg fun ⟨p, h1, h2, h3, h4⟩ =>
        hj ⟨p.1, h1, p.2, h2, h4.trans h3.symm, by rw [h3]⟩
    simp only [h₀, zero_mul, Finset.sum_const_zero]
    exact (ite_eq_right_iff.2 fun _ => if_neg fun ⟨p, hp, p', hp', h, hd, _⟩ =>
      hj ⟨p, hp, p', hp', h, hd⟩).symm

variable [Fintype V] [Fintype E] [DecidableEq E] {S : Γ.PlaquetteSystem P}
  {f : ∀ d c top, Fin (Γ.sidePoints (ofSystem S).mid (ofSystem S).corner d c top) ↪o
    Fin (Γ.sidePoints K.mid K.corner d c top)} {i : P → Q}
  (hchord : ∀ x, mapPoint f ((ofSystem S).chord x) = K.chord (mapPoint f x))
  (hjoin : ∀ x, mapPoint f (joinPoint x) = joinPoint (mapPoint f x))
  (hstart : ∀ p, mapPoint f ((ofSystem S).start p) = K.start (i p)) {p : P}
  (hs : C.source ∉ plaquetteVertices Γ S p) (ht : C.target ∉ plaquetteVertices Γ S p)
  (hC : ∀ x ∈ C.start :: C.inner, x ∉ K.loop (i p) ∧ K.chord x ∉ K.loop (i p))
include hchord hjoin hstart hs ht hC

/-- **The exchange of a string with a two-cell at a vertex.** -/
theorem mulTensor_loopTensor_eq (s t : M) (A : D → (Σ a b c, T.V a b c) → Prop) (v : V)
    (ℓ'' ℓ : T.LocalConfig Γ v)
    (Z : {d // Γ.vert d = v} → Option (Σ a b c, T.V a b c) × Option (Σ a b c, T.V a b c)) :
    mulTensor Γ (T.loopTensor B Γ b S p t) (C.tensor T B b s A) v ℓ'' ℓ Z =
      ∑ Y, mulTensor Γ (C.tensor T B b s A) (T.loopTensor B Γ b S p t) v ℓ'' ℓ Y *
        ∏ d, exchangeSlot Γ Finset.univ
          (trackExchange B b t s (track {x | x ∈ K.loop (i p)}) C.passes) d.1 (Y d) (Z d) := by
  have hP : IsTrack (track {x | x ∈ K.loop (i p)}) := isTrack_loop hchord hjoin hstart
    (fun p x hx y hy h₁ h₂ h₃ => S.eq_of_edge_eq hx hy h₁ h₂ h₃) p
  by_cases hv : v ∈ plaquetteVertices Γ S p
  · by_cases hv' : v ∈ C.vertices
    · obtain ⟨n, hn, rfl⟩ := C.mem_vertices_iff.1 hv'
      obtain ⟨m, -, hm⟩ := (ofSystem S).mem_plaquetteVertices_iff_exists_entryPoint.1 hv
      have h := isPass_loopTensor (T := T) (B := B) (b := b) hchord hjoin hstart t
        ((ofSystem S).entryPoint_mem_loop p m) ((ofSystem S).entryPoint_side p m)
      rw [hm] at h
      exact h.mulTensor_eq hP.1 C.passesOnce (C.ne_of_mem_passes hC) (isPass_tensor hn s A) ℓ'' ℓ Z
    · have h := tensor_eq_ite (T := T) (B := B) (b := b) s A hv' (fun h => hs (h ▸ hv))
        fun h => ht (h ▸ hv)
      simp only [mulTensor_of_left h, mulTensor_of_right h]
      exact (sum_mul_prod_exchangeSlot_right _ _ _ Z).symm
  · have h : ∀ ℓ' ℓ g, T.loopTensor B Γ b S p t v ℓ' ℓ g =
        if ℓ' = ℓ ∧ ∀ d, g d = none then 1 else 0 := fun _ _ _ => if_neg hv
    simp only [mulTensor_of_left h, mulTensor_of_right h]
    exact (sum_mul_prod_exchangeSlot_left _ _ _ Z).symm

end Tensor

end FurtherNotions.BoundaryStrings.StringPath
