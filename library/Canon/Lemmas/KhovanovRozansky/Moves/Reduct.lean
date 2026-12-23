import Canon.Lemmas.KhovanovRozansky.Moves.MultiContract

/-!
# Wirings reduced by contracting arcs

A wiring over variables `ι` is often reduced step by step: an arc is contracted and one of its
two variables disappears, or a closed arc is replaced by a circle.  After each step the wiring
lives over a smaller type of variables.  To follow such a reduction without naming these types,
this file keeps the list of codes over the original variables and records which variables have
disappeared.

* `KhovanovRozansky.IsReduct n f w X R L`: the complex `X` is equivalent to the complex of a
  wiring whose variables are the variables of `ι` outside `R` and whose codes, read in `ι`, are
  the list `L`.
* `KhovanovRozansky.IsReduct.contract`: a chain of three arcs `p → a → b → q` is replaced by the
  arc `p → q`; the variables `a`, `b` disappear.
* `KhovanovRozansky.IsReduct.loop`: two arcs `b → a → b` are replaced by a circle; the variables
  `a`, `b` disappear.
* `KhovanovRozansky.IsReduct.complexEquiv`: the complex `X` is equivalent to the complex of any
  wiring that names the remaining variables in another way.
-/

open MatrixFactorization

namespace KhovanovRozansky

variable {ι ι' κ : Type} {n : ℕ}

namespace PieceCode

/-- The variables of a code with renamed variables. -/
theorem vars_map (f : ι → ι') (p : PieceCode ι) : (p.map f).vars = p.vars.map f := by
  cases p <;> rfl

/-- Two renamings that agree on the variables of a code give the same code. -/
theorem map_congr {f g : ι → ι'} (p : PieceCode ι) (h : ∀ v ∈ p.vars, f v = g v) :
    p.map f = p.map g := by
  cases p with
  | crossing s i₁ i₂ i₃ i₄ =>
    simp only [map]
    rw [h i₁ (by simp [vars]), h i₂ (by simp [vars]), h i₃ (by simp [vars]),
      h i₄ (by simp [vars])]
  | arc j i =>
    simp only [map]
    rw [h j (by simp [vars]), h i (by simp [vars])]
  | circle => rfl

/-- Renaming the variables by an injective map is injective on codes. -/
theorem map_injective {e : ι → ι'} (he : Function.Injective e) :
    Function.Injective (PieceCode.map e) := by
  intro p q h
  cases p <;> cases q <;> simp only [map, crossing.injEq, arc.injEq, reduceCtorEq] at h ⊢
  · exact ⟨h.1, he h.2.1, he h.2.2.1, he h.2.2.2.1, he h.2.2.2.2⟩
  · exact ⟨he h.1, he h.2⟩

/-- A code all of whose variables are values of `e` is a code renamed by `e`. -/
theorem exists_map_eq {e : ι' → ι} (p : PieceCode ι) (h : ∀ v ∈ p.vars, v ∈ Set.range e) :
    ∃ p' : PieceCode ι', p'.map e = p := by
  cases p with
  | crossing s i₁ i₂ i₃ i₄ =>
    obtain ⟨x₁, rfl⟩ := h i₁ (by simp [vars])
    obtain ⟨x₂, rfl⟩ := h i₂ (by simp [vars])
    obtain ⟨x₃, rfl⟩ := h i₃ (by simp [vars])
    obtain ⟨x₄, rfl⟩ := h i₄ (by simp [vars])
    exact ⟨.crossing s x₁ x₂ x₃ x₄, rfl⟩
  | arc j i =>
    obtain ⟨x₁, rfl⟩ := h j (by simp [vars])
    obtain ⟨x₂, rfl⟩ := h i (by simp [vars])
    exact ⟨.arc x₁ x₂, rfl⟩
  | circle => exact ⟨.circle, rfl⟩

/-- A code that becomes an arc when its variables are renamed is an arc. -/
theorem map_eq_arc {e : ι' → ι} {p : PieceCode ι'} {j i : ι} (h : p.map e = .arc j i) :
    ∃ j' i', p = .arc j' i' ∧ e j' = j ∧ e i' = i := by
  cases p with
  | crossing s i₁ i₂ i₃ i₄ => exact absurd h (by simp [map])
  | arc j' i' =>
    simp only [map, arc.injEq] at h
    exact ⟨j', i', rfl, h.1, h.2⟩
  | circle => exact absurd h (by simp [map])

end PieceCode

/-- A list of codes all of whose variables are values of `e` is a list of codes renamed by
`e`. -/
theorem exists_map_pieceCode_eq {e : ι' → ι} (l : List (PieceCode ι))
    (h : ∀ p ∈ l, ∀ v ∈ p.vars, v ∈ Set.range e) :
    ∃ l' : List (PieceCode ι'), l'.map (PieceCode.map e) = l := by
  induction l with
  | nil => exact ⟨[], rfl⟩
  | cons p l ih =>
    obtain ⟨p', rfl⟩ := p.exists_map_eq (h p List.mem_cons_self)
    obtain ⟨l', rfl⟩ := ih fun q hq => h q (List.mem_cons_of_mem _ hq)
    exact ⟨p' :: l', rfl⟩

/-- The complex `X` is equivalent to the complex of a wiring whose variables are the variables
of `ι` outside `R`, whose boundary is `f` and whose codes, read in `ι`, are the list `L`. -/
def IsReduct (n : ℕ) (f : κ → ι) (w : MvPolynomial κ ℚ)
    (X : CochainComplex (GradedFactorization κ n w) ℤ) (R : Set ι) (L : List (PieceCode ι)) :
    Prop :=
  ∃ (ι' : Type) (e : ι' → ι) (f' : κ → ι') (L' : List (PieceCode ι')),
    Function.Injective e ∧ (∀ x, x ∈ Set.range e ↔ x ∉ R) ∧ (∀ k, e (f' k) = f k) ∧
      L'.map (PieceCode.map e) = L ∧ (wiringPiece n L').1 = MvPolynomial.rename f' w ∧
      ComplexEquiv X (wiringComplex n L' f' w)

namespace IsReduct

variable {f : κ → ι} {w : MvPolynomial κ ℚ} {X : CochainComplex (GradedFactorization κ n w) ℤ}
  {R : Set ι} {L : List (PieceCode ι)}

/-- The complex of a wiring is a reduct of itself, no variable having disappeared. -/
theorem refl (L : List (PieceCode ι)) (f : κ → ι) (w : MvPolynomial κ ℚ)
    (hw : (wiringPiece n L).1 = MvPolynomial.rename f w) :
    IsReduct n f w (wiringComplex n L f w) ∅ L :=
  ⟨ι, id, f, L, Function.injective_id, fun x => by simp, fun _ => rfl, by
    rw [show PieceCode.map (id : ι → ι) = id from funext PieceCode.map_id, List.map_id], hw,
    ComplexEquiv.refl _⟩

/-- The order of the codes does not matter. -/
theorem perm (C : WiringCalculus n) (h : IsReduct n f w X R L) {L₂ : List (PieceCode ι)}
    (hL : L.Perm L₂) : IsReduct n f w X R L₂ := by
  obtain ⟨ι', e, f', L', he, hr, hfe, rfl, hw, hX⟩ := h
  obtain ⟨L₂', rfl⟩ := exists_map_pieceCode_eq (e := e) L₂ fun p hp v hv => by
    obtain ⟨p', -, rfl⟩ := List.mem_map.1 (hL.mem_iff.2 hp)
    rw [PieceCode.vars_map] at hv
    obtain ⟨v', -, rfl⟩ := List.mem_map.1 hv
    exact ⟨v', rfl⟩
  have hperm : L'.Perm L₂' := (List.map_perm_map_iff (PieceCode.map_injective he)).1 hL
  exact ⟨ι', e, f', L₂', he, hr, hfe, rfl, (wiringPiece_fst_of_perm hperm.symm).trans hw,
    hX.trans (C.perm hperm f' w)⟩

/-- **A chain of three arcs is contracted.**  In a reduct whose codes are the arcs from `p` to
`a`, from `a` to `b` and from `b` to `q` together with codes `M` that do not involve `a` and
`b`, the three arcs may be replaced by one arc from `p` to `q`; the variables `a` and `b`
disappear. -/
theorem contract (C : WiringCalculus n) (hf : Function.Injective f) {p a b q : ι}
    {M : List (PieceCode ι)}
    (h : IsReduct n f w X R (.arc p a :: .arc a b :: .arc b q :: M)) (hab : a ≠ b)
    (hpa : p ≠ a) (hpb : p ≠ b) (hqa : q ≠ a) (hqb : q ≠ b)
    (hM : ∀ c ∈ M, ∀ v ∈ c.vars, v ≠ a ∧ v ≠ b) (hfa : ∀ k, f k ≠ a) (hfb : ∀ k, f k ≠ b)
    {R' : Set ι} (hR' : ∀ x, x ∈ R' ↔ x ∈ R ∨ x = a ∨ x = b) :
    IsReduct n f w X R' (.arc p q :: M) := by
  classical
  obtain ⟨ι', e, f', L', he, hr, hfe, hL, hw, hX⟩ := h
  -- the four variables and the three arcs in `ι'`
  obtain ⟨c₁, L₁, rfl⟩ : ∃ c₁ L₁, L' = c₁ :: L₁ := by
    cases L' with
    | nil => exact absurd hL (by simp)
    | cons c₁ L₁ => exact ⟨c₁, L₁, rfl⟩
  obtain ⟨c₂, L₂, rfl⟩ : ∃ c₂ L₂, L₁ = c₂ :: L₂ := by
    cases L₁ with
    | nil => exact absurd hL (by simp)
    | cons c₂ L₂ => exact ⟨c₂, L₂, rfl⟩
  obtain ⟨c₃, M', rfl⟩ : ∃ c₃ M', L₂ = c₃ :: M' := by
    cases L₂ with
    | nil => exact absurd hL (by simp)
    | cons c₃ M' => exact ⟨c₃, M', rfl⟩
  simp only [List.map_cons, List.cons.injEq] at hL
  obtain ⟨h₁, h₂, h₃, hM'⟩ := hL
  obtain ⟨p', a', rfl, rfl, rfl⟩ := PieceCode.map_eq_arc h₁
  obtain ⟨a'', b', rfl, haa, rfl⟩ := PieceCode.map_eq_arc h₂
  obtain rfl : a' = a'' := (he haa).symm
  obtain ⟨b'', q', rfl, hbb, rfl⟩ := PieceCode.map_eq_arc h₃
  obtain rfl : b' = b'' := (he hbb).symm
  subst hM'
  have hab' : a' ≠ b' := fun h => hab (congrArg e h)
  have hpa' : p' ≠ a' := fun h => hpa (congrArg e h)
  have hpb' : p' ≠ b' := fun h => hpb (congrArg e h)
  have hqa' : q' ≠ a' := fun h => hqa (congrArg e h)
  have hqb' : q' ≠ b' := fun h => hqb (congrArg e h)
  have hf' : Function.Injective f' := fun k k' hk => hf (by rw [← hfe, ← hfe, hk])
  have hfa' : ∀ k, f' k ≠ a' := fun k h => hfa k (by rw [← hfe, h])
  have hfb' : ∀ k, f' k ≠ b' := fun k h => hfb k (by rw [← hfe, h])
  have hM' : ∀ c ∈ M', ∀ v ∈ c.vars, v ≠ a' ∧ v ≠ b' := fun c hc v hv =>
    have h1 := hM (c.map e) (List.mem_map_of_mem hc) (e v) (by
      rw [PieceCode.vars_map]
      exact List.mem_map_of_mem hv)
    ⟨fun h => h1.1 (congrArg e h), fun h => h1.2 (congrArg e h)⟩
  -- the variables other than `a'` and `b'`
  let σ : ι' → {x : ι' // x ≠ a' ∧ x ≠ b'} := fun x =>
    if hx : x ≠ a' ∧ x ≠ b' then ⟨x, hx⟩ else ⟨p', hpa', hpb'⟩
  have hσ : ∀ x (hx : x ≠ a' ∧ x ≠ b'), σ x = ⟨x, hx⟩ := fun x hx => dif_pos hx
  have hσa : σ a' = ⟨p', hpa', hpb'⟩ := dif_neg fun h => h.1 rfl
  have hσb : σ b' = ⟨p', hpa', hpb'⟩ := dif_neg fun h => h.2 rfl
  let f₂ : κ → {x : ι' // x ≠ a' ∧ x ≠ b'} := fun k => ⟨f' k, hfa' k, hfb' k⟩
  let par : ι' → ι' := fun x => if x = a' then p' else a'
  let ht : ι' → ℕ := fun x => if x = a' then 1 else if x = b' then 2 else 0
  have hpar : ∀ x ∈ [a', b'], σ (par x) = σ x := by
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · rw [show par x = p' from if_pos rfl, hσa, hσ p' ⟨hpa', hpb'⟩]
    · obtain rfl : x = b' := List.mem_singleton.1 hx
      rw [show par x = a' from if_neg hab'.symm, hσa, hσb]
  have hLp : (PieceCode.arc p' a' :: PieceCode.arc a' b' :: PieceCode.arc b' q' :: M').Perm
      ([a', b'].map (parentArc par fun _ => true) ++ PieceCode.arc b' q' :: M') := by
    have h1 : parentArc par (fun _ => true) a' = PieceCode.arc p' a' := by
      unfold parentArc
      rw [if_pos rfl, show par a' = p' from if_pos rfl]
    have h2 : parentArc par (fun _ => true) b' = PieceCode.arc a' b' := by
      unfold parentArc
      rw [if_pos rfl, show par b' = a' from if_neg hab'.symm]
    rw [List.map_cons, List.map_cons, List.map_nil, h1, h2]
    exact List.Perm.refl _
  have key := C.multiContract (Subtype.val : {x : ι' // x ≠ a' ∧ x ≠ b'} → ι')
    Subtype.val_injective σ (fun x => hσ x.1 x.2) [a', b'] (by simp [hab'])
    (fun x => by
      constructor
      · rintro hx ⟨y, rfl⟩
        rcases List.mem_cons.1 hx with h | hx
        · exact y.2.1 h
        · exact y.2.2 (List.mem_singleton.1 hx)
      · intro hx
        by_contra hx'
        exact hx ⟨⟨x, fun h => hx' (by simp [h]), fun h => hx' (by simp [h])⟩, rfl⟩)
    par (fun _ => true) ht hpar
    (fun x hx => by
      rcases List.mem_cons.1 hx with rfl | hx
      · show ht (par x) < ht x
        rw [show par x = p' from if_pos rfl, show ht x = 1 from if_pos rfl,
          show ht p' = 0 from (if_neg hpa').trans (if_neg hpb')]
        exact Nat.zero_lt_one
      · obtain rfl : x = b' := List.mem_singleton.1 hx
        show ht (par x) < ht x
        rw [show par x = a' from if_neg hab'.symm, show ht a' = 1 from if_pos rfl,
          show ht x = 2 from (if_neg hab'.symm).trans (if_pos rfl)]
        exact Nat.one_lt_two)
    f₂ (fun k k' hk => hf' (congrArg Subtype.val hk)) w (PieceCode.arc b' q' :: M') _ hLp hw
  have hw₂ := wiringPiece_map_fst_of_parentArc (n := n)
    (Subtype.val : {x : ι' // x ≠ a' ∧ x ≠ b'} → ι') σ (fun x => hσ x.1 x.2) [a', b'] par
    (fun _ => true) hpar f₂ w (PieceCode.arc b' q' :: M') _ hLp hw
  refine ⟨{x : ι' // x ≠ a' ∧ x ≠ b'}, fun x => e x.1, f₂, _, fun x y hxy => Subtype.ext (he hxy),
    fun x => ?_, fun k => hfe k, ?_, hw₂, hX.trans key⟩
  · rw [hR']
    constructor
    · rintro ⟨y, rfl⟩ (h | h | h)
      · exact (hr _).1 ⟨y.1, rfl⟩ h
      · exact y.2.1 (he h)
      · exact y.2.2 (he h)
    · intro hx
      obtain ⟨y, rfl⟩ := (hr x).2 fun h => hx (Or.inl h)
      exact ⟨⟨y, fun h => hx (Or.inr (Or.inl (congrArg e h))),
        fun h => hx (Or.inr (Or.inr (congrArg e h)))⟩, rfl⟩
  · rw [List.map_cons, List.map_cons, List.map_map]
    congr 1
    · show PieceCode.arc (e (σ b').1) (e (σ q').1) = PieceCode.arc (e p') (e q')
      rw [hσb, hσ q' ⟨hqa', hqb'⟩]
    · refine List.map_congr_left fun c hc => ?_
      show (c.map σ).map (fun x => e x.1) = c.map e
      rw [PieceCode.map_map]
      refine PieceCode.map_congr c fun v hv => ?_
      show e (σ v).1 = e v
      rw [hσ v (hM' c hc v hv)]

/-- **A closed chain of two arcs gives a circle.**  In a reduct whose codes are the arcs from
`b` to `a` and from `a` to `b` together with codes `M` that do not involve `a` and `b`, the two
arcs may be replaced by a circle; the variables `a` and `b` disappear. -/
theorem loop (C : WiringCalculus n) (hf : Function.Injective f) {a b : ι}
    {M : List (PieceCode ι)} (h : IsReduct n f w X R (.arc b a :: .arc a b :: M)) (hab : a ≠ b)
    (hM : ∀ c ∈ M, ∀ v ∈ c.vars, v ≠ a ∧ v ≠ b) (hfa : ∀ k, f k ≠ a) (hfb : ∀ k, f k ≠ b)
    {R' : Set ι} (hR' : ∀ x, x ∈ R' ↔ x ∈ R ∨ x = a ∨ x = b) :
    IsReduct n f w X R' (.circle :: M) := by
  classical
  obtain ⟨ι', e, f', L', he, hr, hfe, hL, hw, hX⟩ := h
  -- the two variables and the two arcs in `ι'`
  obtain ⟨c₁, L₁, rfl⟩ : ∃ c₁ L₁, L' = c₁ :: L₁ := by
    cases L' with
    | nil => exact absurd hL (by simp)
    | cons c₁ L₁ => exact ⟨c₁, L₁, rfl⟩
  obtain ⟨c₂, M', rfl⟩ : ∃ c₂ M', L₁ = c₂ :: M' := by
    cases L₁ with
    | nil => exact absurd hL (by simp)
    | cons c₂ M' => exact ⟨c₂, M', rfl⟩
  simp only [List.map_cons, List.cons.injEq] at hL
  obtain ⟨h₁, h₂, hM'⟩ := hL
  obtain ⟨b', a', rfl, rfl, rfl⟩ := PieceCode.map_eq_arc h₁
  obtain ⟨a'', b'', rfl, haa, hbb⟩ := PieceCode.map_eq_arc h₂
  obtain rfl : a' = a'' := (he haa).symm
  obtain rfl : b' = b'' := (he hbb).symm
  subst hM'
  have hab' : a' ≠ b' := fun h => hab (congrArg e h)
  have hf' : Function.Injective f' := fun k k' hk => hf (by rw [← hfe, ← hfe, hk])
  have hfa' : ∀ k, f' k ≠ a' := fun k h => hfa k (by rw [← hfe, h])
  have hfb' : ∀ k, f' k ≠ b' := fun k h => hfb k (by rw [← hfe, h])
  have hM' : ∀ c ∈ M', ∀ v ∈ c.vars, v ≠ a' ∧ v ≠ b' := fun c hc v hv =>
    have h1 := hM (c.map e) (List.mem_map_of_mem hc) (e v) (by
      rw [PieceCode.vars_map]
      exact List.mem_map_of_mem hv)
    ⟨fun h => h1.1 (congrArg e h), fun h => h1.2 (congrArg e h)⟩
  -- the variables other than `a'` and `b'`, and one more variable for the closed chain
  let e₂ : {x : ι' // x ≠ a' ∧ x ≠ b'} ⊕ Unit → ι' := Sum.elim Subtype.val fun _ => b'
  let σ : ι' → {x : ι' // x ≠ a' ∧ x ≠ b'} ⊕ Unit := fun x =>
    if hx : x ≠ a' ∧ x ≠ b' then Sum.inl ⟨x, hx⟩ else Sum.inr ()
  have hσ : ∀ x (hx : x ≠ a' ∧ x ≠ b'), σ x = Sum.inl ⟨x, hx⟩ := fun x hx => dif_pos hx
  have hσa : σ a' = Sum.inr () := dif_neg fun h => h.1 rfl
  have hσb : σ b' = Sum.inr () := dif_neg fun h => h.2 rfl
  have he₂ : Function.Injective e₂ := by
    rintro (x | x) (y | y) hxy
    · exact congrArg Sum.inl (Subtype.ext hxy)
    · exact absurd hxy x.2.2
    · exact absurd hxy.symm y.2.2
    · rfl
  have hσe : ∀ x, σ (e₂ x) = x := by
    rintro (x | x)
    · exact hσ x.1 x.2
    · exact hσb
  let f₂ : κ → {x : ι' // x ≠ a' ∧ x ≠ b'} := fun k => ⟨f' k, hfa' k, hfb' k⟩
  let ht : ι' → ℕ := fun x => if x = a' then 1 else 0
  have hpar : ∀ x ∈ [a'], σ ((fun _ => b') x) = σ x := by
    intro x hx
    obtain rfl : x = a' := List.mem_singleton.1 hx
    rw [hσa, hσb]
  obtain ⟨l', hl'⟩ := exists_map_pieceCode_eq
    (e := (Sum.inl : {x : ι' // x ≠ a' ∧ x ≠ b'} → {x : ι' // x ≠ a' ∧ x ≠ b'} ⊕ Unit))
    (M'.map (PieceCode.map σ)) fun c hc v hv => by
      obtain ⟨c', hc', rfl⟩ := List.mem_map.1 hc
      rw [PieceCode.vars_map] at hv
      obtain ⟨v', hv', rfl⟩ := List.mem_map.1 hv
      exact ⟨⟨v', hM' c' hc' v' hv'⟩, (hσ v' _).symm⟩
  have hLp : (PieceCode.arc b' a' :: PieceCode.arc a' b' :: M').Perm
      ([a'].map (parentArc (fun _ => b') fun _ => true) ++ PieceCode.arc a' b' :: M') := by
    have h1 : parentArc (fun _ => b') (fun _ => true) a' = PieceCode.arc b' a' := if_pos rfl
    rw [List.map_cons, List.map_nil, h1]
    exact List.Perm.refl _
  have hl : ((PieceCode.arc a' b' :: M').map (PieceCode.map σ)).Perm
      ([()].map (fun t => PieceCode.arc (Sum.inr t) (Sum.inr t)) ++
        l'.map (PieceCode.map Sum.inl)) := by
    rw [hl', List.map_cons]
    show (PieceCode.arc (σ a') (σ b') :: _).Perm _
    rw [hσa, hσb]
    exact List.Perm.refl _
  have key := C.multiContractLoop e₂ he₂ σ hσe [a'] (List.nodup_singleton a')
    (fun x => by
      constructor
      · rintro hx ⟨y | y, rfl⟩
        · exact y.2.1 (List.mem_singleton.1 hx)
        · exact hab' (List.mem_singleton.1 hx).symm
      · intro hx
        by_contra hx'
        have hxa : x ≠ a' := fun h => hx' (List.mem_singleton.2 h)
        by_cases hxb : x = b'
        · exact hx ⟨Sum.inr (), hxb.symm⟩
        · exact hx ⟨Sum.inl ⟨x, hxa, hxb⟩, rfl⟩)
    (fun _ => b') (fun _ => true) ht hpar
    (fun x hx => by
      obtain rfl : x = a' := List.mem_singleton.1 hx
      show ht b' < ht x
      rw [show ht b' = 0 from if_neg hab'.symm, show ht x = 1 from if_pos rfl]
      exact Nat.zero_lt_one)
    [()] (List.nodup_singleton ()) (fun _ => List.mem_singleton.2 rfl) f₂
    (fun k k' hk => hf' (congrArg Subtype.val hk)) w (PieceCode.arc a' b' :: M') _ l' hLp hl hw
  have hw₁ := wiringPiece_map_fst_of_parentArc (n := n) e₂ σ hσe [a'] (fun _ => b')
    (fun _ => true) hpar (Sum.inl ∘ f₂) w (PieceCode.arc a' b' :: M') _ hLp hw
  have hw₂ : (wiringPiece n (PieceCode.circle :: l')).1 = MvPolynomial.rename f₂ w := by
    rw [wiringPiece_cons_fst]
    refine (zero_add _).trans ?_
    apply MvPolynomial.rename_injective
      (Sum.inl : {x : ι' // x ≠ a' ∧ x ≠ b'} → {x : ι' // x ≠ a' ∧ x ≠ b'} ⊕ Unit)
      Sum.inl_injective
    rw [MvPolynomial.rename_rename, ← hw₁, ← wiringPiece_map_fst, hl', List.map_cons,
      wiringPiece_cons_fst]
    show _ = (PieceCode.arc (σ a') (σ b')).potential n + _
    rw [hσa, hσb]
    exact (zero_add _).symm.trans (congrArg (· + _) (sub_self _).symm)
  refine ⟨{x : ι' // x ≠ a' ∧ x ≠ b'}, fun x => e x.1, f₂, _, fun x y hxy => Subtype.ext (he hxy),
    fun x => ?_, fun k => hfe k, ?_, hw₂, hX.trans key⟩
  · rw [hR']
    constructor
    · rintro ⟨y, rfl⟩ (h | h | h)
      · exact (hr _).1 ⟨y.1, rfl⟩ h
      · exact y.2.1 (he h)
      · exact y.2.2 (he h)
    · intro hx
      obtain ⟨y, rfl⟩ := (hr x).2 fun h => hx (Or.inl h)
      exact ⟨⟨y, fun h => hx (Or.inr (Or.inl (congrArg e h))),
        fun h => hx (Or.inr (Or.inr (congrArg e h)))⟩, rfl⟩
  · rw [List.map_cons]
    congr 1
    have h1 : l'.map (PieceCode.map fun x => e x.1) =
        (l'.map (PieceCode.map Sum.inl)).map (PieceCode.map fun y => e (e₂ y)) := by
      rw [List.map_map]
      refine List.map_congr_left fun c _ => ?_
      exact (PieceCode.map_map (fun y => e (e₂ y)) Sum.inl c).symm
    rw [h1, hl', List.map_map]
    refine List.map_congr_left fun c hc => ?_
    show (c.map σ).map (fun y => e (e₂ y)) = c.map e
    rw [PieceCode.map_map]
    refine PieceCode.map_congr c fun v hv => ?_
    show e (e₂ (σ v)) = e v
    rw [hσ v (hM' c hc v hv)]
    rfl

/-- **The complex of a reduct.**  The complex `X` is equivalent to the complex of any wiring
whose variables are matched by an injection `g` with the variables outside `R` and whose codes,
read through `g`, are the codes of the reduct up to their order. -/
theorem complexEquiv (C : WiringCalculus n) (h : IsReduct n f w X R L) {ι₁ : Type} (g : ι₁ → ι)
    (hg : Function.Injective g) (hrange : ∀ x, x ∈ Set.range g ↔ x ∉ R) (f₁ : κ → ι₁)
    (hf₁ : ∀ k, g (f₁ k) = f k) (L₁ : List (PieceCode ι₁))
    (hL₁ : (L₁.map (PieceCode.map g)).Perm L) :
    ComplexEquiv X (wiringComplex n L₁ f₁ w) := by
  obtain ⟨ι', e, f', L', he, hr, hfe, rfl, hw, hX⟩ := h
  have hrange' : Set.range e = Set.range g := Set.ext fun x => (hr x).trans (hrange x).symm
  let φ : ι' ≃ ι₁ := (Equiv.ofInjective e he).trans
    ((Equiv.setCongr hrange').trans (Equiv.ofInjective g hg).symm)
  have hφ : ∀ x, g (φ x) = e x := fun x =>
    Equiv.apply_ofInjective_symm hg (Equiv.setCongr hrange' (Equiv.ofInjective e he x))
  have hφf : φ ∘ f' = f₁ := funext fun k => hg (by
    show g (φ (f' k)) = g (f₁ k)
    rw [hφ, hfe, hf₁])
  have hperm : (L'.map (PieceCode.map φ)).Perm L₁ := by
    refine (List.map_perm_map_iff (PieceCode.map_injective hg)).1 (List.Perm.trans ?_ hL₁.symm)
    rw [List.map_map]
    refine List.Perm.of_eq (List.map_congr_left fun c _ => ?_)
    show (c.map φ).map g = c.map e
    rw [PieceCode.map_map]
    exact PieceCode.map_congr c fun v _ => hφ v
  have key := C.mapEquiv φ L' f' w
  rw [hφf] at key
  exact hX.trans (key.trans (C.perm hperm f₁ w))

end IsReduct

end KhovanovRozansky
