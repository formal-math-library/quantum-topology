import Canon.Lemmas.LinkPoly.Contraction

/-!
# Contracting the strands of a smoothed picture

A smoothed link diagram cut along lines is a set `H` of half-edges with two involutions: `τ`
passes to the other side of a line and `β` to the other end of a piece of curve. Some of the
half-edges are the ends of the crossings, the image of a map `ι : D → H`; there `β` is the
smoothing `σ` of the crossings. The arcs of the diagram join the ends of the crossings: the arc
`e d` at the end `d` is found by walking from `τ (ι d)` with the step `τ ∘ β` up to the next end
of a crossing.

The closed curves of `(H, β, τ)` that meet an end of a crossing are the closed curves of
`(D, e, σ)`; the others are counted separately.

## Main definitions

* `StateCircles.firstDart ψ ι x`: the first point of the image of `ι` on the walk from `x` with
  the step `ψ`, if there is one.

## Main statements

* `StateCircles.numCircles_eq_add_of_strands`: if `k` closed curves of `(H, β, τ)` meet no end of
  a crossing, then `numCircles β τ = numCircles e σ + k`.
-/

namespace StateCircles

open Contraction

variable {H D : Type*}

/-- A half-edge lies on the closed curve of every half-edge that the walk from it visits. -/
theorem rel_iterate (β τ : H → H) (x : H) (j : ℕ) :
    (circleSetoid β τ).r x ((fun y => τ (β y))^[j] x) := by
  induction j with
  | zero => exact rel_refl β τ x
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact rel_trans ih (rel_trans (rel_fst β τ _) (rel_snd β τ _))

open Classical in
/-- The first point of the image of `ι` that the walk `x, ψ x, ψ (ψ x), …` visits, as the point
of `D` that `ι` sends to it; `none` if the walk never visits the image of `ι`. -/
noncomputable def firstDart (ψ : H → H) (ι : D → H) (x : H) : Option D :=
  if h : ∃ j, ψ^[j] x ∈ Set.range ι then some (Classical.choose (Nat.find_spec h)) else none

section

variable {ψ : H → H} {ι : D → H}

/-- The first point of the image of `ι` on a walk, from a step at which the walk is in the
image and before which it is not. -/
theorem firstDart_eq_some (hι : Function.Injective ι) {x : H} {d : D} {j : ℕ}
    (hj : ψ^[j] x = ι d) (hmin : ∀ i < j, ψ^[i] x ∉ Set.range ι) : firstDart ψ ι x = some d := by
  classical
  have h : ∃ j, ψ^[j] x ∈ Set.range ι := ⟨j, d, hj.symm⟩
  unfold firstDart
  rw [dif_pos h]
  have hfind : Nat.find h = j := by
    apply le_antisymm
    · exact Nat.find_min' h ⟨d, hj.symm⟩
    · by_contra hlt
      exact hmin _ (not_le.mp hlt) (Nat.find_spec h)
  have hc : ι (Classical.choose (Nat.find_spec h)) = ψ^[Nat.find h] x :=
    Classical.choose_spec (Nat.find_spec h)
  have e : ψ^[Nat.find h] x = ψ^[j] x := by rw [hfind]
  exact congrArg some (hι (hc.trans (e.trans hj)))

/-- If a walk has a first point in the image of `ι`, it reaches it at some step and is not in
the image before. -/
theorem exists_of_firstDart_eq_some {x : H} {d : D} (h : firstDart ψ ι x = some d) :
    ∃ j, ψ^[j] x = ι d ∧ ∀ i < j, ψ^[i] x ∉ Set.range ι := by
  classical
  unfold firstDart at h
  split_ifs at h with hex
  have hd : Classical.choose (Nat.find_spec hex) = d := Option.some.inj h
  refine ⟨Nat.find hex, ?_, fun i hi => Nat.find_min hex hi⟩
  rw [← hd]
  exact (Classical.choose_spec (Nat.find_spec hex)).symm

/-- A walk has no first point in the image of `ι` exactly if it never visits the image. -/
theorem firstDart_eq_none_iff {x : H} :
    firstDart ψ ι x = none ↔ ∀ j, ψ^[j] x ∉ Set.range ι := by
  classical
  unfold firstDart
  constructor
  · intro h j hj
    rw [dif_pos ⟨j, hj⟩] at h
    exact Option.some_ne_none _ h
  · intro h
    rw [dif_neg fun ⟨j, hj⟩ => h j hj]

/-- The walk from a point of the image of `ι` stops at once. -/
theorem firstDart_apply (hι : Function.Injective ι) (d : D) : firstDart ψ ι (ι d) = some d :=
  firstDart_eq_some hι (j := 0) rfl fun i hi => absurd hi (Nat.not_lt_zero i)

/-- The walk from a point outside the image of `ι` goes on from the next point. -/
theorem firstDart_of_notMem (hι : Function.Injective ι) {x : H} (hx : x ∉ Set.range ι) :
    firstDart ψ ι x = firstDart ψ ι (ψ x) := by
  cases h : firstDart ψ ι (ψ x) with
  | none =>
    rw [firstDart_eq_none_iff] at h ⊢
    intro j
    cases j with
    | zero => exact hx
    | succ j =>
      rw [Function.iterate_succ_apply]
      exact h j
  | some d =>
    obtain ⟨j, hj, hmin⟩ := exists_of_firstDart_eq_some h
    refine firstDart_eq_some hι (j := j + 1) (by rw [Function.iterate_succ_apply]; exact hj)
      fun i hi => ?_
    cases i with
    | zero => exact hx
    | succ i =>
      rw [Function.iterate_succ_apply]
      exact hmin i (by omega)

end

section

variable {β τ : H → H} {e σ : D → D} {ι : D → H}

/-- Walking back: if the walk from `x` first meets an end of a crossing at the end `d`, then the
walk from the other side of `x` first meets an end of a crossing at the other end `e d` of the
arc at `d`. -/
theorem firstDart_flip (hι : Function.Injective ι) (hβ : ∀ x, β (β x) = x)
    (hτ : ∀ x, τ (τ x) = x) (hσ : ∀ d, β (ι d) = ι (σ d))
    (he : ∀ d, ∃ k, (fun y => τ (β y))^[k] (τ (ι d)) = ι (e d) ∧
      ∀ j < k, (fun y => τ (β y))^[j] (τ (ι d)) ∉ Set.range ι)
    {x : H} {d : D} (h : firstDart (fun y => τ (β y)) ι x = some d) :
    firstDart (fun y => τ (β y)) ι (τ x) = some (e d) := by
  set ψ : H → H := fun y => τ (β y) with hψ
  obtain ⟨j, hj, hmin⟩ := exists_of_firstDart_eq_some h
  -- the smoothing maps the other half-edges to each other
  have hβD : ∀ y, y ∉ Set.range ι → β y ∉ Set.range ι := by
    rintro y hy ⟨d', hd'⟩
    apply hy
    refine ⟨σ d', ?_⟩
    rw [← hσ, hd', hβ]
  -- the walk from the far side of `ι d` runs back along the walk from `x`
  have hback : ∀ i, i ≤ j → ψ^[i] (τ (ι d)) = τ (ψ^[j - i] x) := by
    intro i
    induction i with
    | zero => intro _; rw [Function.iterate_zero, id, Nat.sub_zero, hj]
    | succ i ih =>
      intro hi
      obtain ⟨c, hc⟩ : ∃ c, j - i = c + 1 := ⟨j - i - 1, by omega⟩
      have hc' : j - (i + 1) = c := by omega
      rw [Function.iterate_succ_apply', ih (by omega), hc, hc', Function.iterate_succ_apply']
      change τ (β (τ (τ (β (ψ^[c] x))))) = τ (ψ^[c] x)
      rw [hτ, hβ]
  obtain ⟨k, hk, hkmin⟩ := he d
  have hjk : j ≤ k := by
    by_contra hlt
    have hlt' : k < j := not_le.mp hlt
    have h1 := hback k hlt'.le
    obtain ⟨c, hc⟩ : ∃ c, j - k = c + 1 := ⟨j - k - 1, by omega⟩
    rw [hc, Function.iterate_succ_apply'] at h1
    have h2 : ψ^[k] (τ (ι d)) = β (ψ^[c] x) := by
      rw [h1]
      change τ (τ (β (ψ^[c] x))) = β (ψ^[c] x)
      rw [hτ]
    exact hβD _ (hmin c (by omega)) ⟨e d, by rw [← h2, hk]⟩
  have hstart : ψ^[j] (τ (ι d)) = τ x := by
    rw [hback j le_rfl, Nat.sub_self, Function.iterate_zero, id]
  refine firstDart_eq_some hι (j := k - j) ?_ fun i hi => ?_
  · rw [← hstart, ← Function.iterate_add_apply, Nat.sub_add_cancel hjk, hk]
  · rw [← hstart, ← Function.iterate_add_apply]
    exact hkmin _ (by omega)

/-- **Contracting the strands.** Let `β` and `τ` be involutions of a finite set `H` of
half-edges, and let `ι : D → H` be an injective map onto the ends of the crossings, on which `β`
is the smoothing `σ`. Suppose that, for every end `d` of a crossing, the walk from `τ (ι d)` with
the step `τ ∘ β` first meets an end of a crossing at `ι (e d)`. If the closed curves of
`(H, β, τ)` that meet no end of a crossing are the curves of the half-edges `g 0, …, g (k - 1)`,
each once, then `(H, β, τ)` has `k` more closed curves than `(D, e, σ)`. -/
theorem numCircles_eq_add_of_strands [Finite H] (β τ : H → H) (e σ : D → D) (ι : D → H)
    (hι : Function.Injective ι) (hβ : ∀ x, β (β x) = x) (hτ : ∀ x, τ (τ x) = x)
    (hσ : ∀ d, β (ι d) = ι (σ d))
    (he : ∀ d, ∃ k, (fun y => τ (β y))^[k] (τ (ι d)) = ι (e d) ∧
      ∀ j < k, (fun y => τ (β y))^[j] (τ (ι d)) ∉ Set.range ι)
    {k : ℕ} (g : Fin k → H)
    (hg : ∀ i j, (fun y => τ (β y))^[j] (g i) ∉ Set.range ι)
    (hnone : ∀ x, (∀ j, (fun y => τ (β y))^[j] x ∉ Set.range ι) →
      ∃ i, (circleSetoid β τ).r x (g i))
    (hginj : ∀ i i', (circleSetoid β τ).r (g i) (g i') → i = i') :
    numCircles β τ = numCircles e σ + k := by
  set ψ : H → H := fun y => τ (β y) with hψ
  have hflip : ∀ {x d}, firstDart ψ ι x = some d → firstDart ψ ι (τ x) = some (e d) :=
    fun h => firstDart_flip hι hβ hτ hσ he h
  have hflipNone : ∀ {x}, firstDart ψ ι x = none → firstDart ψ ι (τ x) = none := by
    intro x hx
    cases h : firstDart ψ ι (τ x) with
    | none => rfl
    | some d =>
      have := hflip h
      rw [hτ, hx] at this
      exact absurd this (by simp)
  have hβD : ∀ y, y ∉ Set.range ι → β y ∉ Set.range ι := by
    rintro y hy ⟨d', hd'⟩
    apply hy
    refine ⟨σ d', ?_⟩
    rw [← hσ, hd', hβ]
  -- the walk from `β x`, for `x` not an end of a crossing
  have hβstep : ∀ {x}, x ∉ Set.range ι → firstDart ψ ι (β x) = firstDart ψ ι (τ x) := by
    intro x hx
    rw [firstDart_of_notMem hι (hβD x hx)]
    change firstDart ψ ι (τ (β (β x))) = _
    rw [hβ]
  refine numCircles_eq_add β τ e σ ι (firstDart ψ ι) g (fun u => firstDart_apply hι u)
    (fun u => ?_) (fun u => ?_) (fun x => ?_) (fun x => ?_) (fun x u hx => ?_)
    (fun i => firstDart_eq_none_iff.2 (hg i)) (fun x hx => hnone x (firstDart_eq_none_iff.1 hx))
    hginj
  · obtain ⟨k', hk', -⟩ := he u
    rw [← hk']
    exact rel_trans (rel_snd β τ _) (rel_iterate β τ _ k')
  · rw [← hσ]
    exact rel_fst β τ _
  · cases h : firstDart ψ ι x with
    | none =>
      have hx : x ∉ Set.range ι := by
        rintro ⟨d, rfl⟩
        rw [firstDart_apply hι] at h
        exact absurd h (by simp)
      rw [hβstep hx, hflipNone h]
      exact Or.inl rfl
    | some d =>
      by_cases hx : x ∈ Set.range ι
      · obtain ⟨d', rfl⟩ := hx
        rw [firstDart_apply hι] at h
        obtain rfl : d' = d := Option.some.inj h
        rw [hσ, firstDart_apply hι]
        exact Or.inr ⟨d', rfl, Or.inr rfl⟩
      · rw [hβstep hx, hflip h]
        exact Or.inr ⟨d, rfl, Or.inl rfl⟩
  · cases h : firstDart ψ ι x with
    | none =>
      rw [hflipNone h]
      exact Or.inl rfl
    | some d =>
      rw [hflip h]
      exact Or.inr ⟨d, rfl, Or.inl rfl⟩
  · obtain ⟨j, hj, -⟩ := exists_of_firstDart_eq_some hx
    rw [← hj]
    exact rel_iterate β τ x j

end

end StateCircles
