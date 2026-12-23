/-
The way of the strands of a cut cable from stop to stop.
-/
import Canon.Khovanov.ColouredHomology.CutCable

/-!
# The stops of a cut cable

The strands of a cut cable stop at crossings and at marked points.  When some marked points are left
out, the strands go on to the next stop that is left.  Across the crossings they come to all stops
of their component.

## Main definitions

* `FurtherNotions.CutCable.travel`: the way from stop to stop, across the crossings.

## Main results

* `FurtherNotions.CutCable.apply_next`: the next stop when marked points are left out.
* `FurtherNotions.CutCable.sameCycle_travel`: the stops of a component lie on one way.
-/

namespace FurtherNotions.CutCable

open Diagram Diagram.PD

section List

variable {α β γ : Type*} [DecidableEq α] [DecidableEq β]

/-- Going around a list with its elements named anew. -/
theorem formPerm_map_apply {g : α → β} (hg : Function.Injective g) {L : List α} (hL : L.Nodup)
    (x : α) : (L.map g).formPerm (g x) = g (L.formPerm x) := by
  by_cases hx : x ∈ L
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    have h := List.formPerm_apply_getElem (L.map g) (hL.map hg) i (by simpa using hi)
    rw [List.getElem_map] at h
    rw [h, List.formPerm_apply_getElem L hL i hi, List.getElem_map]
    simp
  · rw [List.formPerm_apply_of_notMem hx, List.formPerm_apply_of_notMem]
    rwa [List.mem_map_of_injective hg]

/-- A function that does not change at the elements of `u` takes the same value at both ends of this
part of a cycle. -/
theorem apply_formPerm_of_append {W : α → γ} : ∀ (u v : List α) (x y : α),
    (x :: (u ++ y :: v)).Nodup →
    (∀ z ∈ u, W ((x :: (u ++ y :: v)).formPerm z) = W z) →
      W ((x :: (u ++ y :: v)).formPerm x) = W y
  | [], v, x, y, hn, _ => congrArg W (List.formPerm_apply_head x y v hn)
  | a :: u, v, x, y, hn, h => by
    have hr : (x :: (a :: u ++ y :: v)) ~r (a :: (u ++ y :: (v ++ [x]))) := by
      have := List.isRotated_append (l := [x]) (l' := a :: u ++ y :: v)
      simpa using this
    have he := List.formPerm_eq_of_isRotated hn hr
    have h₁ : (x :: (a :: u ++ y :: v)).formPerm x = a := List.formPerm_apply_head x a _ hn
    rw [h₁, ← h a (by simp), he]
    refine apply_formPerm_of_append u (v ++ [x]) a y (hr.nodup_iff.1 hn) fun z hz => ?_
    rw [← he]
    exact h z (by simp [hz])

/-- **Leaving out elements** of a cycle at which a function does not change. -/
theorem apply_formPerm_filter {W : α → γ} {p : α → Prop} [DecidablePred p] {L : List α}
    (hL : L.Nodup) (h : ∀ z, ¬p z → W (L.formPerm z) = W z) {x : α} (hx : x ∈ L) (hp : p x) :
    W (L.formPerm x) = W ((L.filter p).formPerm x) := by
  obtain ⟨A, B, rfl⟩ := List.append_of_mem hx
  have hr : (A ++ x :: B) ~r (x :: (B ++ A)) := List.isRotated_append
  have hr' : (A ++ x :: B).filter p ~r (x :: (B ++ A).filter p) := by
    have := List.isRotated_append (l := A.filter p) (l' := x :: B.filter p)
    simpa [List.filter_append, List.filter_cons, hp] using this
  have hn := hr.nodup_iff.1 hL
  rw [List.formPerm_eq_of_isRotated hL hr] at h ⊢
  rw [List.formPerm_eq_of_isRotated (hL.filter _) hr']
  generalize B ++ A = M at h hn
  rcases hM : M.filter p with - | ⟨y, t⟩
  · rw [hM, List.formPerm_singleton, Equiv.Perm.one_apply]
    have hM' : ∀ z ∈ M, ¬p z := by simpa [List.filter_eq_nil_iff] using hM
    rcases M with - | ⟨a, u⟩
    · rw [List.formPerm_singleton, Equiv.Perm.one_apply]
    · have hr : (x :: a :: u) ~r (a :: (u ++ x :: [])) := by
        simpa using List.isRotated_append (l := [x]) (l' := a :: u)
      have he := List.formPerm_eq_of_isRotated hn hr
      rw [List.formPerm_apply_head x a u hn, ← h a (hM' a (by simp)), he]
      refine apply_formPerm_of_append u [] a x (hr.nodup_iff.1 hn) fun z hz => ?_
      rw [← he]
      exact h z (hM' z (by simp [hz]))
  · obtain ⟨u, v, rfl, hu, hy, -⟩ := List.filter_eq_cons_iff.1 hM
    have hnt : (x :: y :: t).Nodup := by
      rw [← hM]
      exact hn.sublist (List.filter_sublist.cons_cons x)
    rw [hM, List.formPerm_apply_head x y t hnt]
    exact apply_formPerm_of_append u v x y hn fun z hz => h z (by simpa using hu z hz)

end List

section Next

variable {P : PD} {o : P.Orientation} {m : P.Component → ℕ} {r r' : ℕ}

/-- A strictly increasing list of numbers among all numbers. -/
theorem map_finRange {f : Fin r' → Fin r} (hf : StrictMono f) [DecidablePred (· ∈ Set.range f)] :
    (List.finRange r').map f = (List.finRange r).filter (· ∈ Set.range f) :=
  (List.Pairwise.map f (fun _ _ h => hf h) (List.pairwise_lt_finRange r')).eq_of_mem_iff
    ((List.pairwise_lt_finRange r).filter _) fun a => by simp

/-- A stop among those of a larger collection of marked points. -/
abbrev liftStop (o : P.Orientation) (m : P.Component → ℕ) (f : Fin r' → Fin r) :
    Stop o m r' → Stop o m r :=
  Sum.map id f

/-- The stops that are left when some marked points are taken away. -/
theorem map_stops (b : Fin r → Band o m) {f : Fin r' → Fin r} (hf : StrictMono f) (t : Band o m)
    [DecidablePred (· ∈ Set.range (liftStop o m f))] :
    (stops (b ∘ f) t).map (liftStop o m f) =
      (stops b t).filter (· ∈ Set.range (liftStop o m f)) := by
  classical
  have h₁ : ∀ L : List (Fin r), (L.map Sum.inr).filter (· ∈ Set.range (liftStop o m f)) =
      (L.filter (· ∈ Set.range f)).map Sum.inr := fun L => by
    rw [List.filter_map]
    congr 1
    refine List.filter_congr fun j _ => ?_
    simp [liftStop]
  have h₂ : ((List.finRange r').filter fun j => (b ∘ f) j = t).map f =
      ((List.finRange r).filter fun j => b j = t).filter (· ∈ Set.range f) := by
    rw [List.filter_comm, ← map_finRange hf, List.filter_map]
    rfl
  rw [stops, stops, List.map_append, List.filter_append, h₁, ← h₂, List.map_map, List.map_map]
  congr 1
  rcases t with d | i
  · refine (List.filter_eq_self.2 fun x hx => decide_eq_true ?_).symm
    exact ⟨Sum.inl d, (List.mem_singleton.1 hx).symm⟩
  · rfl

/-- The stops of a band are different. -/
theorem nodup_stops (b : Fin r → Band o m) (t : Band o m) : (stops b t).Nodup := by
  refine List.nodup_append.2 ⟨?_, ((List.nodup_finRange r).filter _).map Sum.inr_injective, ?_⟩
  · rcases t with d | i
    · exact List.nodup_singleton _
    · exact List.nodup_nil
  · intro x hx y hy hxy
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hy
    rcases t with d | i
    · rw [List.mem_singleton.1 hx] at hxy
      exact Sum.inl_ne_inr hxy
    · exact absurd hx List.not_mem_nil

/-- **The next stop that is left** when some marked points are taken away: a function that does not
change from these points to the next stop takes the same value there. -/
theorem apply_next {γ : Type*} (b : Fin r → Band o m) {f : Fin r' → Fin r} (hf : StrictMono f)
    (W : Stop o m r → γ) (hW : ∀ j ∉ Set.range f, W (next b (Sum.inr j)) = W (Sum.inr j))
    (x : Stop o m r') :
    W (next b (liftStop o m f x)) = W (liftStop o m f (next (b ∘ f) x)) := by
  classical
  have hx : stopBand b (liftStop o m f x) = stopBand (b ∘ f) x := by
    rcases x with d | j <;> rfl
  change W ((stops b (stopBand b (liftStop o m f x))).formPerm _) =
    W (liftStop o m f ((stops (b ∘ f) (stopBand (b ∘ f) x)).formPerm x))
  rw [← formPerm_map_apply (g := liftStop o m f)
    (Sum.map_injective.2 ⟨Function.injective_id, hf.injective⟩) (nodup_stops _ _), map_stops b hf,
    hx]
  refine apply_formPerm_filter (nodup_stops _ _) (fun z hz => ?_) (mem_stops.2 hx) ⟨x, rfl⟩
  by_cases hz' : z ∈ stops b (stopBand (b ∘ f) x)
  · rcases z with d | j
    · exact absurd ⟨Sum.inl d, rfl⟩ hz
    · rw [← mem_stops.1 hz']
      exact hW j fun ⟨i, hi⟩ => hz ⟨Sum.inr i, congrArg Sum.inr hi⟩
  · rw [List.formPerm_apply_of_notMem hz']

end Next

section Travel

variable {P : PD} {o : P.Orientation} {m : P.Component → ℕ} (hm : ∀ i, 0 < m i) {r : ℕ}
  (b : Fin r → Band o m)

/-- The band on which the strands go on across the crossing at the end of a band. -/
def nextBand : Equiv.Perm {d : P.Dart // o.out d = true ∧ P.InCable m d.1} where
  toFun d := ⟨P.strandStep d.1, (out_iterate_strandStep o d.1 1).trans d.2.1, hm _, hm _⟩
  invFun d := ⟨P.edge (P.opp d.1), by rw [o.out_edge, o.out_opp, d.2.1]; rfl, hm _, hm _⟩
  left_inv d := Subtype.ext (P.edge_opp_strandStep d.1)
  right_inv d := Subtype.ext ((congrArg P.opp (P.edge_edge _)).trans (P.opp_opp _))

/-- The way of the strands from stop to stop, across the crossings. -/
def travel : Equiv.Perm (Stop o m r) :=
  (next b).trans (Equiv.sumCongr (nextBand hm) (Equiv.refl _))

/-- A marked point comes next. -/
theorem travel_of_inr {x : Stop o m r} {j : Fin r} (h : next b x = Sum.inr j) :
    travel hm b x = Sum.inr j :=
  congrArg (Sum.map (nextBand hm) id) h

/-- A crossing comes next. -/
theorem travel_of_inl {x : Stop o m r} {d} (h : next b x = Sum.inl d) :
    travel hm b x = Sum.inl (nextBand hm d) :=
  congrArg (Sum.map (nextBand hm) id) h

/-- The next stop is the next one in the list of a band. -/
theorem next_eq_formPerm {b : Fin r → Band o m} {x : Stop o m r} {t : Band o m}
    (h : stopBand b x = t) : next b x = (stops b t).formPerm x := by
  subst h
  rfl

/-- All stops on a band but the first are marked points. -/
theorem exists_getElem_stops (t : Band o m) (i : ℕ) (hi : i + 1 < (stops b t).length) :
    ∃ j, (stops b t)[i + 1] = Sum.inr j := by
  rcases t with d | c
  · have h : (stops b (Sum.inl d))[i + 1] =
        (((List.finRange r).filter fun j => b j = Sum.inl d).map (Sum.inr (α := {d : P.Dart //
          o.out d = true ∧ P.InCable m d.1})))[i]'(by simpa [stops] using hi) := rfl
    exact ⟨_, h.trans (List.getElem_map _)⟩
  · exact ⟨_, List.getElem_map _⟩

/-- The strands meet all stops on a band. -/
theorem sameCycle_of_stopBand_eq {x y : Stop o m r} (h : stopBand b x = stopBand b y) :
    (travel hm b).SameCycle x y := by
  have key : ∀ (t : Band o m) (i : ℕ) (hi : i < (stops b t).length),
      (travel hm b).SameCycle ((stops b t)[0]) ((stops b t)[i]) := by
    intro t i
    induction i with
    | zero => exact fun _ => .refl _ _
    | succ i ih =>
      intro hi
      obtain ⟨j, hj⟩ := exists_getElem_stops b t i hi
      have h₁ := (next_eq_formPerm (mem_stops.1 (List.getElem_mem (by omega)))).trans
        ((List.formPerm_apply_lt_getElem (stops b t) (nodup_stops b t) i hi).trans hj)
      rw [hj, ← travel_of_inr hm b h₁, Equiv.Perm.sameCycle_apply_right]
      exact ih _
  have h₁ : ∀ t, x ∈ stops b t → y ∈ stops b t → (travel hm b).SameCycle x y := by
    intro t hx hy
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    obtain ⟨i', hi', rfl⟩ := List.getElem_of_mem hy
    exact (key t i hi).symm.trans (key t i' hi')
  exact h₁ _ (mem_stops.2 h) (mem_stops.2 rfl)

/-- The strands go on across the crossings. -/
theorem sameCycle_nextBand (d) :
    (travel hm b).SameCycle (Sum.inl d) (Sum.inl (nextBand hm d)) := by
  have h : next b ((next b).symm (Sum.inl d)) = Sum.inl d := Equiv.apply_symm_apply _ _
  rw [← travel_of_inl hm b h, Equiv.Perm.sameCycle_apply_right]
  refine sameCycle_of_stopBand_eq hm b ?_
  rw [← stopBand_next b ((next b).symm (Sum.inl d)), h]

/-- **The strands meet all stops on a component.** -/
theorem sameCycle_travel {x y : Stop o m r}
    (h : bandComponent (stopBand b x) = bandComponent (stopBand b y)) :
    (travel hm b).SameCycle x y := by
  have hd : ∀ d d' : {d : P.Dart // o.out d = true ∧ P.InCable m d.1},
      P.componentOf d.1 = P.componentOf d'.1 →
        (travel hm b).SameCycle (Sum.inl d) (Sum.inl d') := by
    intro d d' h
    have hn : ∀ n, (travel hm b).SameCycle (Sum.inl d)
        (Sum.inl ((nextBand hm)^[n] d)) := fun n => by
      induction n with
      | zero => exact .refl _ _
      | succ n ih =>
        rw [Function.iterate_succ_apply']
        exact ih.trans (sameCycle_nextBand hm b _)
    have hval : ∀ n, ((nextBand hm)^[n] d).1 = P.strandStep^[n] d.1 := fun n => by
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
        rfl
    have hpow : ∀ n x, ((P.oppPerm * P.edgePerm) ^ n) x = P.strandStep^[n] x := fun n x => by
      rw [← Equiv.Perm.iterate_eq_pow]
      rfl
    rcases (P.componentOf_eq_iff_sameCycle _ _).1 h with h | h <;>
      obtain ⟨n, hn'⟩ := h.exists_nat_pow_eq <;> rw [hpow] at hn'
    · rw [show d' = (nextBand hm)^[n] d from Subtype.ext (hn'.symm.trans (hval n).symm)]
      exact hn n
    · have h' := out_iterate_strandStep o d.1 n
      rw [hn', o.out_edge, d.2.1, d'.2.1] at h'
      exact absurd h' Bool.false_ne_true
  have hx : ∀ (x : Stop o m r) (d), stopBand b x = Sum.inl d →
      (travel hm b).SameCycle x (Sum.inl d) := fun x d h => sameCycle_of_stopBand_eq hm b h
  rcases h₁ : stopBand b x with d | c <;> rcases h₂ : stopBand b y with d' | c' <;>
    rw [h₁, h₂] at h
  · exact (hx x d h₁).trans ((hd d d' h).trans (hx y d' h₂).symm)
  · exact absurd d.2.2 (c'.2 d.1 h)
  · exact absurd d'.2.2 (c.2 d'.1 h.symm)
  · exact sameCycle_of_stopBand_eq hm b
      (h₁.trans ((congrArg Sum.inr (Subtype.ext h)).trans h₂.symm))

end Travel

end FurtherNotions.CutCable
