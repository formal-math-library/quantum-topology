import Canon.Lemmas.KhovanovRozansky.Wiring

/-!
# Contraction of a forest of arcs in a wiring

The contraction of one arc of a wiring removes one variable.  Here a whole forest of arcs is
contracted at once: if every variable outside the image of `e : ι' → ι` is joined by an arc to a
parent variable, and following the parents leads into the image of `e`, then the wiring with
these arcs has the complex of the wiring without them in which every variable is replaced by the
root of its tree.  In the same way a family of arcs from a variable to itself, at variables that
occur nowhere else, is replaced by circles.

The five elementary operations on wirings (reordering, renaming by a bijection, contraction of an
arc in either direction, replacing a closed arc by a circle) are taken together as one
hypothesis, `KhovanovRozansky.WiringCalculus n`, so that this file depends on their statements
only.

* `KhovanovRozansky.WiringCalculus n`: the five elementary operations hold for the wirings of
  `sl(n)`.
* `KhovanovRozansky.parentArc p dir x`: the arc joining `x` and its parent `p x`.
* `KhovanovRozansky.WiringCalculus.multiContract`: contraction of a forest of arcs.
* `KhovanovRozansky.WiringCalculus.multiLoop`: a family of closed arcs gives circles.
* `KhovanovRozansky.WiringCalculus.multiContractLoop`: the two together, for a wiring in which
  some chains of arcs close up.
-/

open MatrixFactorization

namespace KhovanovRozansky

variable {ι ι' κ : Type} {n : ℕ}

/-- The calculus of wirings for `sl(n)`: the complex of a wiring does not depend on the order of
the factors (`perm`) nor on the names of the variables (`mapEquiv`); an arc from `j` to a
variable `i` that is not on the boundary, or from `i` to `j`, may be contracted, `j` being
substituted for `i` (`contract`, `contract'`); and an arc from a variable `t` to itself, where
`t` is in no other factor and not on the boundary, may be replaced by a circle (`loop`). -/
structure WiringCalculus (n : ℕ) : Prop where
  perm : ∀ {ι κ : Type} {l l' : List (PieceCode ι)}, l.Perm l' → ∀ (f : κ → ι)
    (w : MvPolynomial κ ℚ), ComplexEquiv (wiringComplex n l f w) (wiringComplex n l' f w)
  mapEquiv : ∀ {ι ι' κ : Type} (e : ι ≃ ι') (l : List (PieceCode ι)) (f : κ → ι)
    (w : MvPolynomial κ ℚ),
    ComplexEquiv (wiringComplex n l f w) (wiringComplex n (l.map (PieceCode.map e)) (e ∘ f) w)
  contract : ∀ {ι ι' κ : Type} (e : ι' → ι), Function.Injective e → ∀ {i j : ι},
    (∀ x, x ∉ Set.range e ↔ x = i) → j ≠ i → ∀ σ : ι → ι', (∀ x, σ (e x) = x) → σ i = σ j →
    ∀ f' : κ → ι', Function.Injective f' → ∀ (w : MvPolynomial κ ℚ) (l : List (PieceCode ι)),
    (wiringPiece n (PieceCode.arc j i :: l)).1 = MvPolynomial.rename (e ∘ f') w →
    ComplexEquiv (wiringComplex n (PieceCode.arc j i :: l) (e ∘ f') w)
      (wiringComplex n (l.map (PieceCode.map σ)) f' w)
  contract' : ∀ {ι ι' κ : Type} (e : ι' → ι), Function.Injective e → ∀ {i j : ι},
    (∀ x, x ∉ Set.range e ↔ x = i) → j ≠ i → ∀ σ : ι → ι', (∀ x, σ (e x) = x) → σ i = σ j →
    ∀ f' : κ → ι', Function.Injective f' → ∀ (w : MvPolynomial κ ℚ) (l : List (PieceCode ι)),
    (wiringPiece n (PieceCode.arc i j :: l)).1 = MvPolynomial.rename (e ∘ f') w →
    ComplexEquiv (wiringComplex n (PieceCode.arc i j :: l) (e ∘ f') w)
      (wiringComplex n (l.map (PieceCode.map σ)) f' w)
  loop : ∀ {ι ι' κ : Type} (e : ι' → ι), Function.Injective e → ∀ {t : ι},
    (∀ x, x ∉ Set.range e ↔ x = t) → ∀ f' : κ → ι', Function.Injective f' →
    ∀ (w : MvPolynomial κ ℚ) (l : List (PieceCode ι')),
    (wiringPiece n l).1 = MvPolynomial.rename f' w →
    ComplexEquiv (wiringComplex n (PieceCode.arc t t :: l.map (PieceCode.map e)) (e ∘ f') w)
      (wiringComplex n (PieceCode.circle :: l) f' w)

/-- The potential of a wiring does not depend on the order of its factors. -/
theorem wiringPiece_fst_of_perm {l l' : List (PieceCode ι)} (h : l.Perm l') :
    (wiringPiece n l).1 = (wiringPiece n l').1 := by
  rw [wiringPiece_fst, wiringPiece_fst]
  exact (h.map _).sum_eq

/-- The potential of a wiring with one more factor. -/
theorem wiringPiece_cons_fst (p : PieceCode ι) (l : List (PieceCode ι)) :
    (wiringPiece n (p :: l)).1 = p.potential n + (wiringPiece n l).1 := by
  rw [wiringPiece_fst, wiringPiece_fst, List.map_cons, List.sum_cons]

/-- The potential of a wiring made of two lists. -/
theorem wiringPiece_append_fst (l l' : List (PieceCode ι)) :
    (wiringPiece n (l ++ l')).1 = (wiringPiece n l).1 + (wiringPiece n l').1 := by
  rw [wiringPiece_fst, wiringPiece_fst, wiringPiece_fst, List.map_append, List.sum_append]

/-- The potential of a wiring with renamed variables is the renamed potential. -/
theorem wiringPiece_map_fst (g : ι → ι') (l : List (PieceCode ι)) :
    (wiringPiece n (l.map (PieceCode.map g))).1 = MvPolynomial.rename g (wiringPiece n l).1 := by
  rw [wiringPiece_fst, wiringPiece_fst, List.map_map, map_list_sum, List.map_map]
  congr 1
  exact List.map_congr_left fun p _ => PieceCode.potential_map g p

/-- The arc joining a variable `x` and its parent `p x`: from the parent to `x` if `dir x`, from
`x` to the parent otherwise. -/
def parentArc (p : ι → ι) (dir : ι → Bool) (x : ι) : PieceCode ι :=
  if dir x then .arc (p x) x else .arc x (p x)

/-- Contraction of an arc in either direction: the arc joins the variable `x` that disappears and
another variable `j`. -/
theorem WiringCalculus.contract_of_bool (C : WiringCalculus n) (e : ι' → ι)
    (he : Function.Injective e)
    {x j : ι} (hx : ∀ y, y ∉ Set.range e ↔ y = x) (hjx : j ≠ x) (σ : ι → ι')
    (hσe : ∀ y, σ (e y) = y) (hσ : σ x = σ j) (f' : κ → ι') (hf' : Function.Injective f')
    (w : MvPolynomial κ ℚ) (l : List (PieceCode ι)) (b : Bool)
    (hw : (wiringPiece n ((if b then PieceCode.arc j x else PieceCode.arc x j) :: l)).1 =
      MvPolynomial.rename (e ∘ f') w) :
    ComplexEquiv
      (wiringComplex n ((if b then PieceCode.arc j x else PieceCode.arc x j) :: l) (e ∘ f') w)
      (wiringComplex n (l.map (PieceCode.map σ)) f' w) := by
  cases b
  · exact C.contract' e he hx hjx σ hσe hσ f' hf' w l hw
  · exact C.contract e he hx hjx σ hσe hσ f' hf' w l hw

/-- Contraction of a forest of arcs, by induction on the number `k` of variables that
disappear. -/
theorem WiringCalculus.multiContract_aux (C : WiringCalculus n) (k : ℕ) :
    ∀ {ι : Type} (e : ι' → ι) (_ : Function.Injective e) (σ : ι → ι') (_ : ∀ x, σ (e x) = x)
      (xs : List ι) (_ : xs.length = k) (_ : xs.Nodup) (_ : ∀ x, x ∈ xs ↔ x ∉ Set.range e)
      (p : ι → ι) (dir : ι → Bool) (h : ι → ℕ) (_ : ∀ x ∈ xs, σ (p x) = σ x)
      (_ : ∀ x ∈ xs, h (p x) < h x) (f' : κ → ι') (_ : Function.Injective f')
      (w : MvPolynomial κ ℚ) (l : List (PieceCode ι))
      (_ : (wiringPiece n (xs.map (parentArc p dir) ++ l)).1 = MvPolynomial.rename (e ∘ f') w),
      ComplexEquiv (wiringComplex n (xs.map (parentArc p dir) ++ l) (e ∘ f') w)
        (wiringComplex n (l.map (PieceCode.map σ)) f' w) := by
  classical
  induction k with
  | zero =>
    intro ι e he σ hσe xs hk hxs hmem p dir h hp hh f' hf' w l hw
    obtain rfl : xs = [] := List.length_eq_zero_iff.mp hk
    have hsurj : ∀ x, e (σ x) = x := fun x => by
      have hx : x ∈ Set.range e := by
        by_contra hx
        exact List.not_mem_nil ((hmem x).2 hx)
      obtain ⟨y, rfl⟩ := hx
      rw [hσe]
    have key := C.mapEquiv (⟨σ, e, hsurj, hσe⟩ : ι ≃ ι') l (e ∘ f') w
    have hf : (⟨σ, e, hsurj, hσe⟩ : ι ≃ ι') ∘ (e ∘ f') = f' := funext fun y => hσe (f' y)
    rw [hf] at key
    exact key
  | succ k ih =>
    intro ι e he σ hσe xs hk hxs hmem p dir h hp hh f' hf' w l hw
    -- a variable of largest height: it is the parent of no other variable
    have hne : xs.toFinset.Nonempty := by
      rw [List.toFinset_nonempty_iff]
      rintro rfl
      simp at hk
    obtain ⟨x, hx, hmax⟩ := Finset.exists_max_image xs.toFinset h hne
    rw [List.mem_toFinset] at hx
    have hmax' : ∀ y ∈ xs, h y ≤ h x := fun y hy => hmax y (List.mem_toFinset.mpr hy)
    have hpx : p x ≠ x := fun hpx => absurd (hh x hx) (by rw [hpx]; exact lt_irrefl _)
    have hxe : x ∉ Set.range e := (hmem x).1 hx
    have hperm : xs.Perm (x :: xs.erase x) := List.perm_cons_erase hx
    have hmem' : ∀ y, y ∈ xs.erase x ↔ y ≠ x ∧ y ∈ xs := fun y => hxs.mem_erase_iff
    have hpy : ∀ y ∈ xs.erase x, p y ≠ x := fun y hy hpy => by
      have h1 := hh y ((hmem' y).1 hy).2
      have h2 := hmax' y ((hmem' y).1 hy).2
      rw [hpy] at h1
      exact absurd h1 (not_lt.mpr h2)
    -- the variables other than `x`
    let e₁ : {y : ι // y ≠ x} → ι := Subtype.val
    let σ₁ : ι → {y : ι // y ≠ x} := fun y => if hy : y = x then ⟨p x, hpx⟩ else ⟨y, hy⟩
    let e' : ι' → {y : ι // y ≠ x} := fun y => ⟨e y, fun hy => hxe ⟨y, hy⟩⟩
    have hσ₁ : ∀ y : {y : ι // y ≠ x}, σ₁ y.1 = y := fun y => dif_neg y.2
    -- first step: the arc at `x` is brought to the front and contracted
    have hperm' : (xs.map (parentArc p dir) ++ l).Perm
        (parentArc p dir x :: ((xs.erase x).map (parentArc p dir) ++ l)) :=
      (hperm.map (parentArc p dir)).append_right l
    have hw₁ : (wiringPiece n (parentArc p dir x ::
        ((xs.erase x).map (parentArc p dir) ++ l))).1 = MvPolynomial.rename (e₁ ∘ (e' ∘ f')) w :=
      (wiringPiece_fst_of_perm hperm'.symm).trans hw
    have step₁ := C.perm hperm' (e ∘ f') w
    have step₂ := C.contract_of_bool e₁ Subtype.val_injective
      (x := x) (j := p x)
      (fun y => ⟨fun hy => by
        by_contra hyx
        exact hy ⟨⟨y, hyx⟩, rfl⟩, fun hy => by
        rintro ⟨z, rfl⟩
        exact z.2 hy⟩)
      hpx σ₁ hσ₁ (by
        show σ₁ x = σ₁ (p x)
        rw [show σ₁ x = ⟨p x, hpx⟩ from dif_pos rfl, show σ₁ (p x) = ⟨p x, hpx⟩ from dif_neg hpx])
      (e' ∘ f') (fun a b hab => hf' (he (congrArg Subtype.val hab))) w
      ((xs.erase x).map (parentArc p dir) ++ l) (dir x) hw₁
    -- the remaining arcs form a forest on the variables other than `x`
    let xs₁ : List {y : ι // y ≠ x} :=
      (xs.erase x).attach.map fun y => ⟨y.1, ((hmem' y.1).1 y.2).1⟩
    have hxs₁ : xs₁.map Subtype.val = xs.erase x := by
      rw [List.map_map]
      exact List.attach_map_subtype_val _
    have hmem₁ : ∀ y : {y : ι // y ≠ x}, y ∈ xs₁ ↔ y.1 ∈ xs.erase x := fun y => by
      constructor
      · intro hy
        rw [← hxs₁]
        exact List.mem_map_of_mem hy
      · intro hy
        exact List.mem_map.mpr ⟨⟨y.1, hy⟩, List.mem_attach _ _, Subtype.ext rfl⟩
    have harcs : ((xs.erase x).map (parentArc p dir)).map (PieceCode.map σ₁) =
        xs₁.map (parentArc (fun y => σ₁ (p y.1)) fun y => dir y.1) := by
      rw [← hxs₁, List.map_map, List.map_map]
      refine List.map_congr_left fun y _ => ?_
      show PieceCode.map σ₁ (parentArc p dir y.1) = _
      unfold parentArc
      split_ifs <;> simp [PieceCode.map, hσ₁]
    have hrest : ((xs.erase x).map (parentArc p dir) ++ l).map (PieceCode.map σ₁) =
        xs₁.map (parentArc (fun y => σ₁ (p y.1)) fun y => dir y.1) ++
          l.map (PieceCode.map σ₁) := by
      rw [List.map_append, harcs]
    have hw₂ : (wiringPiece n (xs₁.map (parentArc (fun y => σ₁ (p y.1)) fun y => dir y.1) ++
        l.map (PieceCode.map σ₁))).1 = MvPolynomial.rename (e' ∘ f') w := by
      rw [← hrest, wiringPiece_map_fst]
      have h1 := congrArg (MvPolynomial.rename σ₁) hw₁
      rw [wiringPiece_cons_fst, map_add, MvPolynomial.rename_rename] at h1
      have h2 : MvPolynomial.rename σ₁ ((parentArc p dir x).potential n) = 0 := by
        have h3 : σ₁ x = σ₁ (p x) := by
          rw [show σ₁ x = ⟨p x, hpx⟩ from dif_pos rfl,
            show σ₁ (p x) = ⟨p x, hpx⟩ from dif_neg hpx]
        unfold parentArc
        split_ifs <;> simp [PieceCode.potential, h3]
      rw [h2, zero_add] at h1
      rw [h1]
      congr 2
      funext a
      exact hσ₁ _
    have step₃ := ih (ι := {y : ι // y ≠ x}) e'
      (fun a b hab => he (congrArg Subtype.val hab)) (fun y => σ y.1) hσe xs₁
      (by
        have h1 := congrArg List.length hxs₁
        rw [List.length_map, List.length_erase_of_mem hx, hk] at h1
        simpa using h1)
      (by
        have h1 : (xs₁.map Subtype.val).Nodup := by
          rw [hxs₁]
          exact hxs.erase x
        exact List.Nodup.of_map _ h1)
      (fun y => by
        rw [hmem₁, hmem', hmem y.1]
        constructor
        · rintro ⟨-, hy⟩ ⟨z, hz⟩
          exact hy ⟨z, congrArg Subtype.val hz⟩
        · intro hy
          exact ⟨y.2, fun ⟨z, hz⟩ => hy ⟨z, Subtype.ext hz⟩⟩)
      (fun y => σ₁ (p y.1)) (fun y => dir y.1) (fun y => h y.1)
      (fun y hy => by
        have hy' := (hmem₁ y).1 hy
        show σ (σ₁ (p y.1)).1 = σ y.1
        rw [show σ₁ (p y.1) = ⟨p y.1, hpy y.1 hy'⟩ from dif_neg (hpy y.1 hy')]
        exact hp y.1 ((hmem' y.1).1 hy').2)
      (fun y hy => by
        have hy' := (hmem₁ y).1 hy
        show h (σ₁ (p y.1)).1 < h y.1
        rw [show σ₁ (p y.1) = ⟨p y.1, hpy y.1 hy'⟩ from dif_neg (hpy y.1 hy')]
        exact hh y.1 ((hmem' y.1).1 hy').2)
      f' hf' w (l.map (PieceCode.map σ₁)) hw₂
    have hfinal : (l.map (PieceCode.map σ₁)).map (PieceCode.map fun y => σ y.1) =
        l.map (PieceCode.map σ) := by
      rw [List.map_map]
      refine List.map_congr_left fun q _ => ?_
      show (q.map σ₁).map (fun y => σ y.1) = q.map σ
      rw [PieceCode.map_map]
      congr 1
      funext y
      show σ (σ₁ y).1 = σ y
      by_cases hy : y = x
      · rw [show σ₁ y = ⟨p x, hpx⟩ from dif_pos hy, hy]
        exact hp x hx
      · rw [show σ₁ y = ⟨y, hy⟩ from dif_neg hy]
    rw [hrest] at step₂
    rw [hfinal] at step₃
    exact step₁.trans (step₂.trans step₃)

/-- **Contraction of a forest of arcs.**  Let `e : ι' → ι` be injective with retraction `σ`,
and let `xs` list the variables outside the image of `e`.  Let every `x` in `xs` have a parent
`p x` with `σ (p x) = σ x` and smaller height.  A wiring made, up to the order, of the arcs
joining every `x` in `xs` and its parent and of further factors `l`, over a boundary in the image
of `e`, has the complex of the wiring `l` in which `σ` is applied to the variables. -/
theorem WiringCalculus.multiContract (C : WiringCalculus n) (e : ι' → ι)
    (he : Function.Injective e) (σ : ι → ι') (hσe : ∀ x, σ (e x) = x) (xs : List ι)
    (hxs : xs.Nodup) (hmem : ∀ x, x ∈ xs ↔ x ∉ Set.range e) (p : ι → ι) (dir : ι → Bool)
    (h : ι → ℕ) (hp : ∀ x ∈ xs, σ (p x) = σ x) (hh : ∀ x ∈ xs, h (p x) < h x) (f' : κ → ι')
    (hf' : Function.Injective f') (w : MvPolynomial κ ℚ) (l L : List (PieceCode ι))
    (hL : L.Perm (xs.map (parentArc p dir) ++ l))
    (hw : (wiringPiece n L).1 = MvPolynomial.rename (e ∘ f') w) :
    ComplexEquiv (wiringComplex n L (e ∘ f') w)
      (wiringComplex n (l.map (PieceCode.map σ)) f' w) :=
  (C.perm hL (e ∘ f') w).trans
    (C.multiContract_aux xs.length e he σ hσe xs rfl hxs hmem p dir h hp hh f' hf' w l
      ((wiringPiece_fst_of_perm hL.symm).trans hw))

/-- A family of closed arcs gives circles, by induction on the number `k` of the arcs. -/
theorem WiringCalculus.multiLoop_aux (C : WiringCalculus n) (k : ℕ) :
    ∀ {ι : Type} (e : ι' → ι) (_ : Function.Injective e) (ts : List ι) (_ : ts.length = k)
      (_ : ts.Nodup) (_ : ∀ x, x ∈ ts ↔ x ∉ Set.range e) (f' : κ → ι')
      (_ : Function.Injective f') (w : MvPolynomial κ ℚ) (l : List (PieceCode ι'))
      (_ : (wiringPiece n l).1 = MvPolynomial.rename f' w),
      ComplexEquiv
        (wiringComplex n (ts.map (fun t => PieceCode.arc t t) ++ l.map (PieceCode.map e))
          (e ∘ f') w)
        (wiringComplex n (List.replicate k PieceCode.circle ++ l) f' w) := by
  induction k with
  | zero =>
    intro ι e he ts hk hts hmem f' hf' w l hw
    obtain rfl : ts = [] := List.length_eq_zero_iff.mp hk
    have hsurj : Function.Surjective e := fun x => by
      by_contra hx
      exact List.not_mem_nil ((hmem x).2 hx)
    exact (C.mapEquiv (Equiv.ofBijective e ⟨he, hsurj⟩) l f' w).symm
  | succ k ih =>
    intro ι e he ts hk hts hmem f' hf' w l hw
    obtain ⟨t, ts', rfl⟩ := List.exists_cons_of_length_eq_add_one hk
    have hte : t ∉ Set.range e := (hmem t).1 List.mem_cons_self
    have htts' : t ∉ ts' := (List.nodup_cons.mp hts).1
    have hts' : ts'.Nodup := (List.nodup_cons.mp hts).2
    let e' : ι' → {y : ι // y ≠ t} := fun y => ⟨e y, fun hy => hte ⟨y, hy⟩⟩
    obtain ⟨ts₁, rfl⟩ : ∃ ts₁ : List {y : ι // y ≠ t}, ts₁.map Subtype.val = ts' :=
      ⟨ts'.attach.map fun y => ⟨y.1, fun hy => htts' (hy ▸ y.2)⟩, by
        rw [List.map_map]
        exact List.attach_map_subtype_val _⟩
    have hmem₁ : ∀ y : {y : ι // y ≠ t}, y ∈ ts₁ ↔ y.1 ∈ ts₁.map Subtype.val := fun y => by
      constructor
      · intro hy
        exact List.mem_map_of_mem hy
      · intro hy
        obtain ⟨z, hz, hzy⟩ := List.mem_map.mp hy
        rwa [← Subtype.ext hzy]
    have hmap : (ts₁.map (fun t => PieceCode.arc t t) ++ l.map (PieceCode.map e')).map
        (PieceCode.map Subtype.val) =
        (ts₁.map Subtype.val).map (fun t => PieceCode.arc t t) ++ l.map (PieceCode.map e) := by
      rw [List.map_append, List.map_map, List.map_map, List.map_map]
      congr 1
      refine List.map_congr_left fun q _ => ?_
      exact PieceCode.map_map Subtype.val e' q
    have hw₁ : (wiringPiece n (ts₁.map (fun t => PieceCode.arc t t) ++
        l.map (PieceCode.map e'))).1 = MvPolynomial.rename (e' ∘ f') w := by
      rw [wiringPiece_fst, List.map_append, List.sum_append, ← wiringPiece_fst (l.map _),
        wiringPiece_map_fst, hw, MvPolynomial.rename_rename, List.map_map]
      have h0 : (ts₁.map (PieceCode.potential n ∘ fun t => PieceCode.arc t t)).sum = 0 :=
        List.sum_eq_zero fun q hq => by
          obtain ⟨t, -, rfl⟩ := List.mem_map.mp hq
          exact sub_self _
      rw [h0, zero_add]
    have step₁ := C.loop (Subtype.val : {y : ι // y ≠ t} → ι) Subtype.val_injective (t := t)
      (fun y => ⟨fun hy => by
        by_contra hyt
        exact hy ⟨⟨y, hyt⟩, rfl⟩, fun hy => by
        rintro ⟨z, rfl⟩
        exact z.2 hy⟩)
      (e' ∘ f') (fun a b hab => hf' (he (congrArg Subtype.val hab))) w
      (ts₁.map (fun t => PieceCode.arc t t) ++ l.map (PieceCode.map e')) hw₁
    rw [hmap] at step₁
    have step₂ := C.perm (n := n) (List.perm_middle (a := PieceCode.circle)
      (l₁ := ts₁.map fun t => PieceCode.arc t t) (l₂ := l.map (PieceCode.map e'))).symm
      (e' ∘ f') w
    have hw₂ : (wiringPiece n (PieceCode.circle :: l)).1 = MvPolynomial.rename f' w := by
      rw [wiringPiece_cons_fst, hw]
      exact zero_add _
    have step₃ := ih (ι := {y : ι // y ≠ t}) e'
      (fun a b hab => he (congrArg Subtype.val hab)) ts₁
      (by simpa using hk)
      (List.Nodup.of_map _ hts')
      (fun y => by
        rw [hmem₁]
        constructor
        · rintro hy ⟨z, hz⟩
          exact (hmem y.1).1 (List.mem_cons_of_mem _ hy) ⟨z, congrArg Subtype.val hz⟩
        · intro hy
          have h1 : y.1 ∈ t :: ts₁.map Subtype.val :=
            (hmem y.1).2 fun ⟨z, hz⟩ => hy ⟨z, Subtype.ext hz⟩
          exact (List.mem_cons.mp h1).resolve_left y.2)
      f' hf' w (PieceCode.circle :: l) hw₂
    have hfinal : List.replicate k PieceCode.circle ++ PieceCode.circle :: l =
        List.replicate (k + 1) (PieceCode.circle : PieceCode ι') ++ l := by
      rw [List.replicate_succ', List.append_assoc, List.singleton_append]
    rw [hfinal] at step₃
    exact step₁.trans (step₂.trans step₃)

/-- **Closed arcs give circles.**  Let `e : ι' → ι` be injective and let `ts` list the variables
outside its image.  A wiring made, up to the order, of an arc from `t` to itself for every `t`
in `ts` and of factors `l` at the other variables has the complex of the wiring `l` with one
circle for each of these arcs. -/
theorem WiringCalculus.multiLoop (C : WiringCalculus n) (e : ι' → ι)
    (he : Function.Injective e) (ts : List ι) (hts : ts.Nodup)
    (hmem : ∀ x, x ∈ ts ↔ x ∉ Set.range e) (f' : κ → ι') (hf' : Function.Injective f')
    (w : MvPolynomial κ ℚ) (l : List (PieceCode ι')) (L : List (PieceCode ι))
    (hL : L.Perm (ts.map (fun t => PieceCode.arc t t) ++ l.map (PieceCode.map e)))
    (hw : (wiringPiece n l).1 = MvPolynomial.rename f' w) :
    ComplexEquiv (wiringComplex n L (e ∘ f') w)
      (wiringComplex n (List.replicate ts.length PieceCode.circle ++ l) f' w) :=
  (C.perm hL (e ∘ f') w).trans (C.multiLoop_aux ts.length e he ts rfl hts hmem f' hf' w l hw)

/-- The potential of the contracted wiring: if a wiring made, up to the order, of arcs joining
variables that `σ` identifies and of further factors `l` has the potential of the boundary,
then so has the wiring `l` with `σ` applied to the variables. -/
theorem wiringPiece_map_fst_of_parentArc (e : ι' → ι) (σ : ι → ι') (hσe : ∀ x, σ (e x) = x)
    (xs : List ι) (p : ι → ι) (dir : ι → Bool) (hp : ∀ x ∈ xs, σ (p x) = σ x) (f' : κ → ι')
    (w : MvPolynomial κ ℚ) (l L : List (PieceCode ι))
    (hL : L.Perm (xs.map (parentArc p dir) ++ l))
    (hw : (wiringPiece n L).1 = MvPolynomial.rename (e ∘ f') w) :
    (wiringPiece n (l.map (PieceCode.map σ))).1 = MvPolynomial.rename f' w := by
  rw [wiringPiece_map_fst]
  have h1 := congrArg (MvPolynomial.rename σ) ((wiringPiece_fst_of_perm hL.symm).trans hw)
  rw [wiringPiece_fst, List.map_append, List.sum_append, map_add, ← wiringPiece_fst l,
    MvPolynomial.rename_rename] at h1
  have h0 : MvPolynomial.rename σ
      ((xs.map (parentArc p dir)).map (PieceCode.potential n)).sum = 0 := by
    rw [map_list_sum, List.map_map, List.map_map]
    refine List.sum_eq_zero fun q hq => ?_
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hq
    show MvPolynomial.rename σ ((parentArc p dir x).potential n) = 0
    unfold parentArc
    split_ifs <;> simp [PieceCode.potential, hp x hx]
  rw [h0, zero_add] at h1
  rw [h1]
  congr 2
  funext a
  exact hσe _

/-- **Contraction of a forest of arcs and of closed chains.**  Here the variables that remain
after the contraction are those of `ι'` and one further variable for every `t : τ`, and after the
contraction the wiring consists, up to the order, of an arc from the variable of `t` to itself
for every `t` and of factors `l'` at the variables of `ι'`.  Then the wiring has the complex of
`l'` with one circle for every `t`. -/
theorem WiringCalculus.multiContractLoop (C : WiringCalculus n) {τ : Type} (e : ι' ⊕ τ → ι)
    (he : Function.Injective e) (σ : ι → ι' ⊕ τ) (hσe : ∀ x, σ (e x) = x) (xs : List ι)
    (hxs : xs.Nodup) (hmem : ∀ x, x ∈ xs ↔ x ∉ Set.range e) (p : ι → ι) (dir : ι → Bool)
    (h : ι → ℕ) (hp : ∀ x ∈ xs, σ (p x) = σ x) (hh : ∀ x ∈ xs, h (p x) < h x) (ts : List τ)
    (hts : ts.Nodup) (hall : ∀ t, t ∈ ts) (f' : κ → ι') (hf' : Function.Injective f')
    (w : MvPolynomial κ ℚ) (l L : List (PieceCode ι)) (l' : List (PieceCode ι'))
    (hL : L.Perm (xs.map (parentArc p dir) ++ l))
    (hl : (l.map (PieceCode.map σ)).Perm
      (ts.map (fun t => PieceCode.arc (Sum.inr t) (Sum.inr t)) ++
        l'.map (PieceCode.map Sum.inl)))
    (hw : (wiringPiece n L).1 = MvPolynomial.rename (e ∘ Sum.inl ∘ f') w) :
    ComplexEquiv (wiringComplex n L (e ∘ Sum.inl ∘ f') w)
      (wiringComplex n (List.replicate ts.length PieceCode.circle ++ l') f' w) := by
  have hw₁ : (wiringPiece n (l.map (PieceCode.map σ))).1 =
      MvPolynomial.rename (Sum.inl ∘ f') w :=
    wiringPiece_map_fst_of_parentArc e σ hσe xs p dir hp (Sum.inl ∘ f') w l L hL hw
  have hw₂ : (wiringPiece n l').1 = MvPolynomial.rename f' w := by
    apply MvPolynomial.rename_injective (Sum.inl : ι' → ι' ⊕ τ) Sum.inl_injective
    rw [MvPolynomial.rename_rename, ← hw₁, wiringPiece_fst_of_perm hl,
      wiringPiece_fst (_ ++ _), List.map_append, List.sum_append,
      ← wiringPiece_fst (l'.map _), wiringPiece_map_fst]
    have h0 : ((ts.map fun t => PieceCode.arc (Sum.inr t : ι' ⊕ τ) (Sum.inr t)).map
        (PieceCode.potential n)).sum = 0 :=
      List.sum_eq_zero fun q hq => by
        obtain ⟨q', hq', rfl⟩ := List.mem_map.mp hq
        obtain ⟨t, -, rfl⟩ := List.mem_map.mp hq'
        exact sub_self _
    rw [h0, zero_add]
  have step₁ := C.multiContract e he σ hσe xs hxs hmem p dir h hp hh (Sum.inl ∘ f')
    (Sum.inl_injective.comp hf') w l L hL hw
  have step₂ := C.multiLoop (Sum.inl : ι' → ι' ⊕ τ) Sum.inl_injective (ts.map Sum.inr)
    (hts.map Sum.inr_injective)
    (fun x => by
      cases x with
      | inl a => simp
      | inr t => simp [hall t])
    f' hf' w l' (l.map (PieceCode.map σ))
    (by rw [List.map_map]; exact hl) hw₂
  rw [List.length_map] at step₂
  exact step₁.trans step₂

end KhovanovRozansky
