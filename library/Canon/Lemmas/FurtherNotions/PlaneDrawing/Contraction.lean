import Canon.Lemmas.FurtherNotions.PlaneDrawing.Words
import Mathlib.Data.Set.Card
import Mathlib.Logic.Relation

/-!
# Contracting connected sets of vertices of a plane map

* `FurtherNotions.HasPlaneWords.contract_fibres`: in a plane map without loops, sets of vertices that
  are connected inside themselves can be contracted to single vertices.
* `FurtherNotions.HasPlaneWords.add_loop`: a loop can be added at any vertex of a plane map.
-/

namespace FurtherNotions

open Function

variable {D K T : Type*}

/-- **Contracting connected sets of vertices.** Let a plane map with finitely many vertices have no
loops, and let `t` be a map of the vertices all of whose fibres are connected by edges inside the
fibre. Then the edges between different fibres form a plane map whose vertices are the fibres. -/
theorem HasPlaneWords.contract_fibres {τ : D → D} {p : D → Prop} {base : D → K}
    (h : HasPlaneWords τ p base) (hτ : Involutive τ) (hpτ : ∀ d, p d → p (τ d))
    (hloop : ∀ d, p d → base d ≠ base (τ d)) {U : Set K} (hU : U.Finite)
    (hbase : ∀ d, p d → base d ∈ U) (t : K → T)
    (hconn : ∀ x ∈ U, ∀ y ∈ U, t x = t y → Relation.ReflTransGen
      (fun a b => ∃ d, p d ∧ base d = a ∧ base (τ d) = b ∧ t a = t b) x y) :
    HasPlaneWords τ (fun d => p d ∧ t (base d) ≠ t (base (τ d))) fun d => t (base d) := by
  classical
  suffices key : ∀ (n : ℕ) (f : K → K), (f '' U).ncard = n → (∀ x, t (f x) = t x) →
      HasPlaneWords τ (fun d => p d ∧ f (base d) ≠ f (base (τ d))) (fun d => f (base d)) →
      HasPlaneWords τ (fun d => p d ∧ t (base d) ≠ t (base (τ d))) fun d => t (base d) from
    key _ id rfl (fun _ => rfl) (h.mono hτ (fun d hd => hd.1) fun d hd =>
      ⟨hpτ d hd.1, hloop _ (hpτ d hd.1)⟩)
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro f hn hf hw
  by_cases hex : ∃ d, p d ∧ t (base d) = t (base (τ d)) ∧ f (base d) ≠ f (base (τ d))
  · obtain ⟨d, hd, htd, hfd⟩ := hex
    let f' : K → K := fun y => if f y = f (base (τ d)) then f (base d) else f y
    have h1 : f' (base d) = f (base d) := if_neg hfd
    have h2 : f' (base (τ d)) = f (base d) := if_pos rfl
    have h3 : ∀ y y', f y = f y' → f' y = f' y' := fun y y' hy => by simp only [f', hy]
    have hc := hw.contract hτ (d := d) ⟨hd, hfd⟩ ⟨hpτ d hd, by rw [hτ]; exact hfd.symm⟩ hfd
    refine ih (f' '' U).ncard ?_ f' rfl (fun x => ?_) (hc.mono hτ (fun x hx => ?_) fun x hx => ?_)
    · rw [← hn]
      refine Set.ncard_lt_ncard ⟨?_, fun hsub => ?_⟩ (hU.image f)
      · rintro _ ⟨y, hy, rfl⟩
        by_cases hy' : f y = f (base (τ d))
        · exact ⟨base d, hbase d hd, (if_pos hy').symm⟩
        · exact ⟨y, hy, (if_neg hy').symm⟩
      · obtain ⟨y, -, hy⟩ := hsub ⟨base (τ d), hbase _ (hpτ d hd), rfl⟩
        by_cases hy' : f y = f (base (τ d))
        · exact hfd ((if_pos hy').symm.trans hy)
        · exact hy' ((if_neg hy').symm.trans hy)
    · by_cases hy' : f x = f (base (τ d))
      · show t (if f x = f (base (τ d)) then f (base d) else f x) = t x
        rw [if_pos hy', hf, htd, ← hf (base (τ d)), ← hy', hf]
      · show t (if f x = f (base (τ d)) then f (base d) else f x) = t x
        rw [if_neg hy', hf]
    · refine ⟨⟨hx.1, fun h4 => hx.2 (h3 _ _ h4)⟩, ?_, ?_⟩
      · rintro rfl
        exact hx.2 (h1.trans h2.symm)
      · rintro rfl
        refine hx.2 ?_
        rw [hτ]
        exact h2.trans h1.symm
    · refine ⟨hpτ x hx.1, ?_⟩
      rw [hτ]
      exact hx.2.symm
  · have h1 : ∀ d, p d → t (base d) = t (base (τ d)) → f (base d) = f (base (τ d)) :=
      fun d hd htd => by_contra fun hfd => hex ⟨d, hd, htd, hfd⟩
    have h2 : ∀ x y, f x = f y → t x = t y := fun x y hxy => by rw [← hf x, hxy, hf]
    refine (hw.mono (p' := fun d => p d ∧ t (base d) ≠ t (base (τ d))) hτ
      (fun d hd => ⟨hd.1, fun h3 => hd.2 (h2 _ _ h3)⟩) fun d hd => ⟨hpτ d hd.1, ?_⟩).of_ker
      fun d d' hd hd' => ⟨fun h3 => ?_, h2 _ _⟩
    · rw [hτ]
      exact hd.2.symm
    · have h4 := hconn _ (hbase d hd.1) _ (hbase d' hd'.1) h3
      have h5 : ∀ y, Relation.ReflTransGen
          (fun a b => ∃ d, p d ∧ base d = a ∧ base (τ d) = b ∧ t a = t b) (base d) y →
          f (base d) = f y := by
        intro y hy
        induction hy with
        | refl => rfl
        | tail _ hbc ih' =>
          obtain ⟨e, he, rfl, rfl, hte⟩ := hbc
          rw [ih', h1 e he hte]
      exact h5 _ h4

/-- **Adding a loop** at a vertex of a plane map. -/
theorem HasPlaneWords.add_loop {τ : D → D} {p : D → Prop} {base : D → K}
    (h : HasPlaneWords τ p base) (hτ : Involutive τ) {d : D} (hd : ¬ p d) (hd' : ¬ p (τ d))
    (hne : τ d ≠ d) (hb : base (τ d) = base d) :
    HasPlaneWords τ (fun x => p x ∨ x = d ∨ x = τ d) base := by
  classical
  obtain ⟨L, hL⟩ := h
  have hm : ∀ v x, x ∈ L v → x ≠ d ∧ x ≠ τ d := fun v x hx => by
    have h1 := ((hL.mem_iff v x).1 hx).1
    exact ⟨fun h2 => hd (h2 ▸ h1), fun h2 => hd' (h2 ▸ h1)⟩
  let L' : K → List D := fun v => if v = base d then L v ++ [d, τ d] else L v
  have e1 : L' (base d) = L (base d) ++ [d, τ d] := if_pos rfl
  have e2 : ∀ v, v ≠ base d → L' v = L v := fun v hv => if_neg hv
  refine ⟨L', fun v => ?_, fun v x => ?_, fun z hz hzv => ?_⟩
  · by_cases hv : v = base d
    · subst hv
      rw [e1]
      refine List.nodup_append.2 ⟨hL.nodup _, by simp [hne.symm], fun a ha b hb' hab => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb'
      rcases hb' with rfl | rfl
      · exact (hm _ a ha).1 hab
      · exact (hm _ a ha).2 hab
    · rw [e2 v hv]
      exact hL.nodup v
  · by_cases hv : v = base d
    · subst hv
      rw [e1, List.mem_append, hL.mem_iff]
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      constructor
      · rintro (⟨h1, h2⟩ | rfl | rfl)
        · exact ⟨Or.inl h1, h2⟩
        · exact ⟨Or.inr (Or.inl rfl), rfl⟩
        · exact ⟨Or.inr (Or.inr rfl), hb⟩
      · rintro ⟨h1 | h1, h2⟩
        · exact Or.inl ⟨h1, h2⟩
        · exact Or.inr h1
    · rw [e2 v hv, hL.mem_iff]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨Or.inl h1, h2⟩
      · rintro ⟨h1 | rfl | rfl, h2⟩
        · exact ⟨h1, h2⟩
        · exact absurd h2.symm hv
        · exact absurd (h2.symm.trans hb) hv
  · obtain ⟨b, hb', hw⟩ := hL.exists_corner z hz fun v => by
      have h1 := hzv v
      by_cases hv : v = base d
      · subst hv
        rw [e1] at h1
        simpa [hz] using h1
      · rwa [e2 v hv] at h1
    obtain ⟨s, hs⟩ := hw (base d)
    let b' : D → ℚ := fun x => if x = d then s else if x = τ d then s + z d else b x
    have f1 : b' d = s := if_pos rfl
    have f2 : b' (τ d) = s + z d := (if_neg hne).trans (if_pos rfl)
    have f3 : ∀ x, x ≠ d → x ≠ τ d → b' x = b x := fun x h1 h2 => (if_neg h1).trans (if_neg h2)
    have hcw : ∀ (l : List D) (r : ℚ), (∀ x ∈ l, x ≠ d ∧ x ≠ τ d) → CornerWalk b z r l →
        CornerWalk b' z r l := by
      intro l
      induction l with
      | nil => exact fun _ _ _ => trivial
      | cons x l ih =>
        intro r hx hl
        simp only [List.forall_mem_cons] at hx
        exact ⟨(f3 x hx.1.1 hx.1.2).trans hl.1, ih _ hx.2 hl.2⟩
    refine ⟨b', fun x hx => ?_, fun v => ?_⟩
    · by_cases h1 : x = d
      · rw [h1, f1, f2]
      · by_cases h2 : x = τ d
        · rw [h2, hτ, f1, f2, hz]
          ring
        · have h3 : p x := hx.resolve_right fun h => h.elim h1 h2
          rw [f3 x h1 h2, f3 (τ x) (fun h4 => h2 (by rw [← h4, hτ])) fun h4 => h1 (hτ.injective h4),
            hb' x h3]
    · by_cases hv : v = base d
      · subst hv
        rw [e1]
        refine ⟨s, ?_⟩
        have h1 := hzv (base d)
        rw [e1] at h1
        have h2 : ((L (base d)).map z).sum = 0 := by simpa [hz] using h1
        rw [cornerWalk_append, h2, add_zero]
        exact ⟨hcw _ _ (hm _) hs, f1, f2, trivial⟩
      · rw [e2 v hv]
        obtain ⟨r, hr⟩ := hw v
        exact ⟨r, hcw _ _ (hm _) hr⟩

end FurtherNotions
