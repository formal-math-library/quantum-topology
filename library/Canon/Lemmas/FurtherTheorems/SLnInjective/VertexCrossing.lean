/-
The crossing of two neighbouring edges of one vertex.
-/
import Canon.Lemmas.FurtherTheorems.SLnInjective.FaceValue
import Canon.Lemmas.FurtherTheorems.SLnInjective.LayersPut
import Canon.Lemmas.FurtherTheorems.SLnInjective.VertexBraids

/-!
# Crossings of edges of one vertex

A function of the tangle over a face that satisfies the relations for crossings, kinks and circles,
and allows to replace a sink next to a source by framed tangles, is multiplied by a unit when two
neighbouring edges of one vertex of valency `2` or `3` are crossed.

## Main results

* `FurtherTheorems.SLnInjective.value_crossing_edges`: the value with a crossing.
-/

open CategoryTheory MonoidalCategory TangleB

noncomputable section

namespace FurtherTheorems.SLnInjective

/-- The edges of a row of vertices in two parts. -/
theorem fans_append (n : ℕ) (v w : List Bool) : fans n (v ++ w) = fans n v ++ fans n w :=
  List.flatMap_append

/-- The edges of the first vertex of a row and those of the others. -/
theorem fans_cons (n : ℕ) (s : Bool) (v : List Bool) :
    fans n (s :: v) = List.replicate n s ++ fans n v :=
  rfl

/-- A composite of a tangle between strands with another one, between more strands. -/
theorem put_put_comp {a a' b b' d d' e e' m r s t w w' : List Bool} (f : FT.of d ⟶ FT.of d')
    (g : FT.of e ⟶ FT.of e') (hr : r = a' ++ d ++ b') (he : e = a' ++ d' ++ b')
    (hs : s = a ++ r ++ b) (ht : t = a ++ e' ++ b) (hw : w = a ++ a') (hw' : w' = b' ++ b)
    (hm : m = a ++ e ++ b) :
    put (put f a' b' hr he ≫ g) a b hs ht =
      put f w w' (by simp [hs, hr, hw, hw']) (by simp [hm, he, hw, hw']) ≫ put g a b hm ht := by
  subst hw hw' hm
  rw [put_comp', put_put]

attribute [local instance] FT.strandPairing FT.strandPairing'

variable {R Q : Type*} [CommRing R] [AddCommGroup Q] [Module R Q]

/-- Arguments between vertical strands. -/
theorem IsSkeinFunctional.put {X X' w : FT} [ExactPairing X X'] [ExactPairing X' X] {p : Rˣ}
    {z κ δ : R} {s t u v : List Bool} {l : (FT.of s ⟶ w) → Q}
    (h : IsSkeinFunctional X X' p z κ δ l) (a b : List Bool) (hs : s = a ++ u ++ b)
    (ht : t = a ++ v ++ b) (f : FT.of t ⟶ w) :
    IsSkeinFunctional X X' p z κ δ
      fun g : FT.of u ⟶ FT.of v => l (SLnInjective.put g a b hs ht ≫ f) := by
  have h1 := ((h.comp (eqToHom (congrArg FT.of hs)) (eqToHom (congrArg FT.of ht).symm ≫ f)
    ).whiskerRight (v := FT.of (a ++ u)) (w := FT.of (a ++ v)) (y := FT.of b)).whiskerLeft
      (x := FT.of a) (v := FT.of u) (w := FT.of v)
  have e (g : FT.of u ⟶ FT.of v) : SLnInjective.put g a b hs ht ≫ f =
      eqToHom (congrArg FT.of hs) ≫ (FT.of a ◁ g) ▷ FT.of b ≫
        eqToHom (congrArg FT.of ht).symm ≫ f :=
    (Category.assoc _ _ _).trans (congrArg _ (Category.assoc _ _ _))
  simp only [e]
  exact h1

section Pairs

variable {n : ℕ} {c : List Bool} {L : FaceTangle n c → Q} {coef : Equiv.Perm (Fin n) → R}

/-- A tangle between strands above a row of vertices that is given in two ways. -/
theorem faceTangle_congr {r r' d d' a b t : List Bool} (h : r = r') (g : FT.of d ⟶ FT.of d')
    (hs : c ++ fans n r = a ++ d ++ b) (ht : t = a ++ d' ++ b) (f : FT.of t ⟶ FT.of []) :
    (⟨r, put g a b hs ht ≫ f⟩ : FaceTangle n c) = ⟨r', put g a b (h ▸ hs) ht ≫ f⟩ := by
  subst h
  rfl

/-- A vertex between two vertices of the opposite kind may be replaced together with either of
them. -/
theorem sum_pairs_eq
    (hL : ∀ (v v' : List Bool) (s : Bool)
      (f : FT.of (c ++ fans n (v ++ s :: (!s) :: v')) ⟶ FT.of []),
      L ⟨v ++ s :: (!s) :: v', f⟩ = ∑ σ : Equiv.Perm (Fin n), coef σ •
        L ⟨v ++ v', put (nestedCups s n ≫ putRight (permBraid s σ) (List.replicate n (!s)))
          (c ++ fans n v) (fans n v') (by simp [fans]) (by simp [fans]) ≫ f⟩)
    (v₁ v₂ : List Bool) (s : Bool) (f : FT.of (c ++ fans n (v₁ ++ s :: v₂)) ⟶ FT.of [])
    (hr : c ++ fans n (v₁ ++ s :: v₂) = c ++ fans n v₁ ++ List.replicate n s ++ fans n v₂)
    (g : FT.of (List.replicate n s ++ List.replicate n (!s) ++ List.replicate n s) ⟶
      FT.of (List.replicate n s)) :
    ∑ σ : Equiv.Perm (Fin n), coef σ • L ⟨v₁ ++ s :: v₂,
        put (put (nestedCups s n ≫ putRight (permBraid s σ) (List.replicate n (!s)))
          [] (List.replicate n s) (by simp) (by simp) ≫ g) (c ++ fans n v₁) (fans n v₂) hr hr ≫ f⟩ =
      ∑ σ : Equiv.Perm (Fin n), coef σ • L ⟨v₁ ++ s :: v₂,
        put (put (nestedCups (!s) n ≫ putRight (permBraid (!s) σ) (List.replicate n (!!s)))
          (List.replicate n s) [] (by simp) (by simp) ≫ g)
            (c ++ fans n v₁) (fans n v₂) hr hr ≫ f⟩ := by
  have h1 := hL v₁ (s :: v₂) s
    (put g (c ++ fans n v₁) (fans n v₂) (by simp [fans_append, fans_cons]) hr ≫ f)
  have h2 := hL (v₁ ++ [s]) v₂ (!s)
    (put g (c ++ fans n v₁) (fans n v₂) (by simp [fans_append, fans_cons]) hr ≫ f)
  have h3 := congrArg L (faceTangle_congr (r := v₁ ++ [s] ++ (!s) :: (!!s) :: v₂)
    (r' := v₁ ++ s :: (!s) :: s :: v₂) (by simp) g (by simp [fans_append, fans_cons]) hr f)
  refine (Eq.trans ?_ (h1.symm.trans (h3.symm.trans h2))).trans ?_
  · refine Finset.sum_congr rfl fun σ _ => ?_
    rw [put_put_comp _ _ _ _ _ _ (List.append_nil _).symm rfl
      (m := c ++ fans n (v₁ ++ s :: (!s) :: s :: v₂)) (by simp [fans_append, fans_cons]),
      Category.assoc]
    rfl
  · refine Finset.sum_congr rfl fun σ _ => ?_
    rw [faceTangle_congr (r := v₁ ++ [s] ++ v₂) (r' := v₁ ++ s :: v₂) (by simp),
      put_put_comp (w := c ++ fans n (v₁ ++ [s])) (w' := fans n v₂) _ _ _ _ _ _ (by simp [fans]) rfl
        (m := c ++ fans n (v₁ ++ [s] ++ (!s) :: (!!s) :: v₂)) (by simp [fans_append, fans_cons]),
      Category.assoc]

end Pairs

/-! ### Cups between strands for two and three strands -/

/-- Two nested cups with a braid, to the left of two strands. -/
theorem cupsTwo_left (s : Bool) (σ : Equiv.Perm (Fin 2)) :
    (cupsTwo s (!s) ≫ permBraid s σ ▷ FT.of [!s, !s]) ▷ FT.of [s, s] =
      put (nestedCups s 2 ≫ putRight (permBraid s σ) (List.replicate 2 (!s)))
        [] (List.replicate 2 s) rfl rfl :=
  Eq.trans (congrArg (fun c => (c ≫ permBraid s σ ▷ FT.of [!s, !s]) ▷ FT.of [s, s])
    (nestedCups_two s).symm) (put_nil_left _ (List.replicate 2 s) rfl rfl).symm

/-- Three nested cups with a braid, to the left of three strands. -/
theorem cupsThree_left (s : Bool) (σ : Equiv.Perm (Fin 3)) :
    (cupsThree s (!s) ≫ permBraid s σ ▷ FT.of [!s, !s, !s]) ▷ FT.of [s, s, s] =
      put (nestedCups s 3 ≫ putRight (permBraid s σ) (List.replicate 3 (!s)))
        [] (List.replicate 3 s) rfl rfl :=
  Eq.trans (congrArg (fun c => (c ≫ permBraid s σ ▷ FT.of [!s, !s, !s]) ▷ FT.of [s, s, s])
    (nestedCups_three s).symm) (put_nil_left _ (List.replicate 3 s) rfl rfl).symm

/-- Two nested cups with a braid, to the right of two strands. -/
theorem cupsTwo_right (s : Bool) (σ : Equiv.Perm (Fin 2)) :
    FT.of [s, s] ◁ (cupsTwo (!s) s ≫ permBraid (!s) σ ▷ FT.of [s, s]) =
      put (nestedCups (!s) 2 ≫ putRight (permBraid (!s) σ) (List.replicate 2 (!!s)))
        (List.replicate 2 s) [] rfl (by cases s <;> rfl) := by
  cases s with
  | false =>
    exact (congrArg (fun c => FT.of [false, false] ◁
      (c ≫ permBraid true σ ▷ FT.of [false, false])) (nestedCups_two true).symm).trans
        (put_nil_right (nestedCups true 2 ≫ putRight (permBraid true σ) (List.replicate 2 false))
          (List.replicate 2 false) rfl rfl).symm
  | true =>
    exact (congrArg (fun c => FT.of [true, true] ◁
      (c ≫ permBraid false σ ▷ FT.of [true, true])) (nestedCups_two false).symm).trans
        (put_nil_right (nestedCups false 2 ≫ putRight (permBraid false σ) (List.replicate 2 true))
          (List.replicate 2 true) rfl rfl).symm

/-- Three nested cups with a braid, to the right of three strands. -/
theorem cupsThree_right (s : Bool) (σ : Equiv.Perm (Fin 3)) :
    FT.of [s, s, s] ◁ (cupsThree (!s) s ≫ permBraid (!s) σ ▷ FT.of [s, s, s]) =
      put (nestedCups (!s) 3 ≫ putRight (permBraid (!s) σ) (List.replicate 3 (!!s)))
        (List.replicate 3 s) [] rfl (by cases s <;> rfl) := by
  cases s with
  | false =>
    exact (congrArg (fun c => FT.of [false, false, false] ◁
      (c ≫ permBraid true σ ▷ FT.of [false, false, false])) (nestedCups_three true).symm).trans
        (put_nil_right (nestedCups true 3 ≫ putRight (permBraid true σ) (List.replicate 3 false))
          (List.replicate 3 false) rfl rfl).symm
  | true =>
    exact (congrArg (fun c => FT.of [true, true, true] ◁
      (c ≫ permBraid false σ ▷ FT.of [true, true, true])) (nestedCups_three false).symm).trans
        (put_nil_right (nestedCups false 3 ≫ putRight (permBraid false σ) (List.replicate 3 true))
          (List.replicate 3 true) rfl rfl).symm

/-! ### The value of a crossing -/

/-- A crossing of the two edges of a vertex. -/
theorem value_crossing_two {c : List Bool} {L : FaceTangle 2 c → Q} {p : Rˣ}
    (hT : ∀ (v : List Bool) (s : Bool), IsSkeinFunctional (FT.of [s]) (FT.of [!s]) p
      ((p : R) ^ 2 - ((p⁻¹ : Rˣ) : R) ^ 2) (-(p : R) ^ 3)
      (-((p : R) ^ 2 + ((p⁻¹ : Rˣ) : R) ^ 2)) fun f => L ⟨v, f⟩)
    (hL : ∀ (v v' : List Bool) (s : Bool)
      (f : FT.of (c ++ fans 2 (v ++ s :: (!s) :: v')) ⟶ FT.of []),
      L ⟨v ++ s :: (!s) :: v', f⟩ = ∑ σ : Equiv.Perm (Fin 2),
        ((-((p ^ 2 : Rˣ) : R)) ^ Nat.choose 2 2 *
          (-((p ^ (1 - ((2 : ℕ) : ℤ)) : Rˣ) : R)) ^ Garside.Perm.invCount σ) •
            L ⟨v ++ v', put (nestedCups s 2 ≫ putRight (permBraid s σ) (List.replicate 2 (!s)))
              (c ++ fans 2 v) (fans 2 v') (by simp [fans]) (by simp [fans]) ≫ f⟩)
    (v v' : List Bool) (s : Bool)
    (h : c ++ fans 2 (v ++ s :: v') = c ++ fans 2 v ++ [s, s] ++ fans 2 v')
    (f : FT.of (c ++ fans 2 (v ++ s :: v')) ⟶ FT.of []) :
    L ⟨v ++ s :: v', put (fanCrossing s) (c ++ fans 2 v) (fans 2 v') h h ≫ f⟩ =
      -((p⁻¹ : Rˣ) : R) ^ 3 • L ⟨v ++ s :: v', f⟩ := by
  have h1 := (hT (v ++ s :: v') s).put (u := [s, s]) (v := [s, s]) (c ++ fans 2 v) (fans 2 v') h h f
  have h2 := (hT (v ++ s :: v') (!s)).put (u := [s, s]) (v := [s, s]) (c ++ fans 2 v) (fans 2 v')
    h h f
  have h3 : IsSkeinFunctional (FT.of [!s]) (FT.of [s]) p ((p : R) ^ 2 - ((p⁻¹ : Rˣ) : R) ^ 2)
      (-(p : R) ^ 3) (-((p : R) ^ 2 + ((p⁻¹ : Rˣ) : R) ^ 2))
      (fun g : FT.of [s, s] ⟶ FT.of [s, s] =>
        L ⟨v ++ s :: v', put g (c ++ fans 2 v) (fans 2 v') h h ≫ f⟩) := by
    cases s <;> exact h2
  have h4 := crossing_two h1 h3 fun g => by
    rw [← sum_permBraid_two, ← sum_permBraid_two]
    simp only [cupsTwo_left, cupsTwo_right]
    exact sum_pairs_eq hL v v' s f h g
  refine h4.trans ?_
  rw [put_id (c := [s, s]) _ _ h h, eqToHom_refl, Category.id_comp]

/-- The two crossings of neighbouring edges of a vertex with three edges. -/
theorem value_crossing_three {c : List Bool} {L : FaceTangle 3 c → Q} {p : Rˣ}
    (hT : ∀ (v : List Bool) (s : Bool), IsSkeinFunctional (FT.of [s]) (FT.of [!s]) p
      ((p : R) ^ 3 - ((p⁻¹ : Rˣ) : R) ^ 3) ((p : R) ^ 8)
      ((p : R) ^ 6 + 1 + ((p⁻¹ : Rˣ) : R) ^ 6) fun f => L ⟨v, f⟩)
    (hL : ∀ (v v' : List Bool) (s : Bool)
      (f : FT.of (c ++ fans 3 (v ++ s :: (!s) :: v')) ⟶ FT.of []),
      L ⟨v ++ s :: (!s) :: v', f⟩ = ∑ σ : Equiv.Perm (Fin 3),
        ((-((p ^ 3 : Rˣ) : R)) ^ Nat.choose 3 2 *
          (-((p ^ (1 - ((3 : ℕ) : ℤ)) : Rˣ) : R)) ^ Garside.Perm.invCount σ) •
            L ⟨v ++ v', put (nestedCups s 3 ≫ putRight (permBraid s σ) (List.replicate 3 (!s)))
              (c ++ fans 3 v) (fans 3 v') (by simp [fans]) (by simp [fans]) ≫ f⟩)
    (v v' : List Bool) (s : Bool)
    (h : c ++ fans 3 (v ++ s :: v') = c ++ fans 3 v ++ [s, s, s] ++ fans 3 v')
    (f : FT.of (c ++ fans 3 (v ++ s :: v')) ⟶ FT.of []) :
    L ⟨v ++ s :: v', put (putRight (fanCrossing s) [s]) (c ++ fans 3 v) (fans 3 v') h h ≫ f⟩ =
        -((p⁻¹ : Rˣ) : R) ^ 4 • L ⟨v ++ s :: v', f⟩ ∧
      L ⟨v ++ s :: v', put (putLeft [s] (fanCrossing s)) (c ++ fans 3 v) (fans 3 v') h h ≫ f⟩ =
        -((p⁻¹ : Rˣ) : R) ^ 4 • L ⟨v ++ s :: v', f⟩ := by
  have h1 := (hT (v ++ s :: v') s).put (u := [s, s, s]) (v := [s, s, s]) (c ++ fans 3 v) (fans 3 v')
    h h f
  have h2 := (hT (v ++ s :: v') (!s)).put (u := [s, s, s]) (v := [s, s, s]) (c ++ fans 3 v)
    (fans 3 v') h h f
  have h3 : IsSkeinFunctional (FT.of [!s]) (FT.of [s]) p ((p : R) ^ 3 - ((p⁻¹ : Rˣ) : R) ^ 3)
      ((p : R) ^ 8) ((p : R) ^ 6 + 1 + ((p⁻¹ : Rˣ) : R) ^ 6)
      (fun g : FT.of [s, s, s] ⟶ FT.of [s, s, s] =>
        L ⟨v ++ s :: v', put g (c ++ fans 3 v) (fans 3 v') h h ≫ f⟩) := by
    cases s <;> exact h2
  have h4 := crossing_three h1 h3 fun g => by
    rw [← sum_permBraid_three, ← sum_permBraid_three]
    simp only [cupsThree_left, cupsThree_right]
    exact sum_pairs_eq hL v v' s f h g
  rwa [put_id (c := [s, s, s]) _ _ h h, eqToHom_refl, Category.id_comp] at h4

/-- **Crossings of edges of one vertex.**  For a function of the tangle over a face that satisfies
the relations between webs for crossings, kinks and circles, and for a sink next to a source, a
crossing of two neighbouring edges of a vertex of valency `2` or `3` gives the factor
`-p^(-n-1)`. -/
theorem value_crossing_edges {n : ℕ} (hn : n = 2 ∨ n = 3) {c : List Bool} {L : FaceTangle n c → Q}
    {p : Rˣ}
    (hT : ∀ (v : List Bool) (s : Bool), IsSkeinFunctional (FT.of [s]) (FT.of [!s]) p
      (((p ^ n : Rˣ) : R) - (((p ^ n)⁻¹ : Rˣ) : R)) ((-1) ^ (n - 1) * ((p ^ (n ^ 2 - 1) : Rˣ) : R))
      ((-1) ^ (n - 1) * ∑ k ∈ Finset.range n, (((p ^ n) ^ ((n : ℤ) - 1 - 2 * k) : Rˣ) : R))
      fun f => L ⟨v, f⟩)
    (hL : ∀ (v v' : List Bool) (s : Bool)
      (f : FT.of (c ++ fans n (v ++ s :: (!s) :: v')) ⟶ FT.of []),
      L ⟨v ++ s :: (!s) :: v', f⟩ = ∑ σ : Equiv.Perm (Fin n),
        ((-((p ^ n : Rˣ) : R)) ^ n.choose 2 *
          (-((p ^ (1 - (n : ℤ)) : Rˣ) : R)) ^ Garside.Perm.invCount σ) •
            L ⟨v ++ v', put (nestedCups s n ≫ putRight (permBraid s σ) (List.replicate n (!s)))
              (c ++ fans n v) (fans n v') (by simp [fans]) (by simp [fans]) ≫ f⟩)
    (v v' : List Bool) (s : Bool) (i j : ℕ)
    (h : c ++ fans n (v ++ s :: v') =
      c ++ fans n v ++ List.replicate i s ++ [s, s] ++ (List.replicate j s ++ fans n v'))
    (f : FT.of (c ++ fans n (v ++ s :: v')) ⟶ FT.of []) :
    L ⟨v ++ s :: v', put (fanCrossing s) _ _ h h ≫ f⟩ =
      (-(((p ^ (n + 1))⁻¹ : Rˣ) : R)) • L ⟨v ++ s :: v', f⟩ := by
  have hij : i + 2 + j = n := by
    have := congrArg List.length h
    simp [fans_append, fans_cons] at this
    omega
  obtain rfl | rfl := hn
  · obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 0 := by omega
    have h1 := value_crossing_two (L := L) (p := p) (fun v s => by
      convert hT v s using 1
      · simp
      · simp
      · simp [Finset.sum_range_succ]) hL v v' s (by simp [fans_append, fans_cons]) f
    rw [← put_nil_nil (fanCrossing s) rfl rfl, put_put] at h1
    exact h1.trans (by simp)
  · have h1 := value_crossing_three (L := L) (p := p) (fun v s => by
      convert hT v s using 1
      · simp
      · simp
      · simp only [Finset.sum_range_succ]
        simp
        ring) hL v v' s (by simp [fans_append, fans_cons]) f
    rw [← put_nil_left (fanCrossing s) [s] rfl rfl, put_put,
      ← put_nil_right (fanCrossing s) [s] rfl rfl, put_put] at h1
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : i = 0 ∧ j = 1 ∨ i = 1 ∧ j = 0 := by omega
    · exact h1.1.trans (by simp)
    · exact h1.2.trans (by simp)

end FurtherTheorems.SLnInjective
