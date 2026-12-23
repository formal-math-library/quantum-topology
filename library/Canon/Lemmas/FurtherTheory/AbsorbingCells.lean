import Canon.Lemmas.HigherCat.BarGammaMonoidal
import Canon.Lemmas.HigherCat.ZeroLineSquareComplete

/-!
# Higher categories of absorbing cells

Let `M` be a commutative monoid in which `x + x = x`. There is a symmetric monoidal n-category
with one object in which a morphism of every positive dimension is an element of `M`, a cell
absorbs the elements of its source and of its target, the identity of a cell has the same
element, and every composition, like the tensor product, adds elements. A simplex of shape `m`
assigns an element to every box of the grid of shape `m`, degenerate boxes included: a box that
is degenerate in the first direction gets zero, cutting a box in two adds the values of the
parts, and a box that is degenerate in the direction `i` does not depend on the later
directions.

All cells other than the identities are non-invertible, so the completeness condition holds
with discrete levels.

## Main definitions and results

* `FurtherTheory.AbsorbingCells.gamma n M`: the symmetric monoidal n-category.
* `FurtherTheory.AbsorbingCells.isSymmetricMonoidalComplete_gamma`: it is symmetric monoidal
  and complete when `x + x = x` in `M`.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat

namespace FurtherTheory.AbsorbingCells

variable {n : ℕ}

/-- A box of a grid, which may be degenerate in any direction: two vertices, the first below
the second. -/
@[ext]
structure GridBox (m : Fin n → SimplexCategory) where
  /-- The lowest vertex. -/
  lo : GridVertex m
  /-- The highest vertex. -/
  hi : GridVertex m
  le : ∀ i, lo i ≤ hi i

/-- The image of a box under a morphism of shapes. -/
def GridBox.map {m m' : Fin n → SimplexCategory} (θ : m ⟶ m') (B : GridBox m) : GridBox m' :=
  ⟨fun i => (θ i).toOrderHom (B.lo i), fun i => (θ i).toOrderHom (B.hi i),
    fun i => (θ i).toOrderHom.monotone (B.le i)⟩

variable (M : Type u) [AddCommMonoid M]

/-- The laws of a simplex of absorbing cells. -/
structure IsAbsorbing {m : Fin n → SimplexCategory} (G : GridBox m → M) : Prop where
  eq_zero : ∀ (B : GridBox m) (i : Fin n), (i : ℕ) = 0 → B.lo i = B.hi i → G B = 0
  split : ∀ (i : Fin n) (B L R : GridBox m), L.hi i = R.lo i → L.lo = B.lo → R.hi = B.hi →
    (∀ j ≠ i, L.hi j = B.hi j) → (∀ j ≠ i, R.lo j = B.lo j) → G B = G L + G R
  glob : ∀ (i : Fin n) (B B' : GridBox m), B.lo i = B.hi i →
    (∀ j ≤ i, B.lo j = B'.lo j ∧ B.hi j = B'.hi j) → G B = G B'

/-- The simplices of absorbing cells of a shape form a submonoid of the functions of boxes. -/
def absorbing (m : Fin n → SimplexCategory) : AddSubmonoid (GridBox m → M) where
  carrier := {G | IsAbsorbing M G}
  zero_mem' := ⟨fun _ _ _ _ => rfl, fun _ _ _ _ _ _ _ _ _ => (add_zero 0).symm,
    fun _ _ _ _ _ => rfl⟩
  add_mem' {G H} hG hH := by
    refine ⟨fun B i h0 hB => ?_, fun i B L R h₁ h₂ h₃ h₄ h₅ => ?_, fun i B B' hB hj => ?_⟩
    · show G B + H B = 0
      rw [hG.eq_zero B i h0 hB, hH.eq_zero B i h0 hB, add_zero]
    · show G B + H B = G L + H L + (G R + H R)
      rw [hG.split i B L R h₁ h₂ h₃ h₄ h₅, hH.split i B L R h₁ h₂ h₃ h₄ h₅, add_add_add_comm]
    · show G B + H B = G B' + H B'
      rw [hG.glob i B B' hB hj, hH.glob i B B' hB hj]

variable {M}

/-- The laws are preserved by a morphism of shapes. -/
theorem IsAbsorbing.comp_map {m m' : Fin n → SimplexCategory} (θ : m ⟶ m')
    {G : GridBox m' → M} (hG : IsAbsorbing M G) : IsAbsorbing M fun B => G (B.map θ) := by
  refine ⟨fun B i h0 hB => hG.eq_zero _ i h0 (congrArg (θ i).toOrderHom hB),
    fun i B L R h₁ h₂ h₃ h₄ h₅ => hG.split i _ _ _ (congrArg (θ i).toOrderHom h₁) ?_ ?_
      (fun j hj => congrArg (θ j).toOrderHom (h₄ j hj))
      (fun j hj => congrArg (θ j).toOrderHom (h₅ j hj)),
    fun i B B' hB hj => hG.glob i _ _ (congrArg (θ i).toOrderHom hB) fun j hji =>
      ⟨congrArg (θ j).toOrderHom (hj j hji).1, congrArg (θ j).toOrderHom (hj j hji).2⟩⟩
  · exact funext fun j => congrArg (θ j).toOrderHom (congrFun h₂ j)
  · exact funext fun j => congrArg (θ j).toOrderHom (congrFun h₃ j)

variable (n M)

/-- The simplices of absorbing cells, as a diagram of commutative monoids. -/
def mon : (Fin n → SimplexCategory)ᵒᵖ ⥤ AddCommMonCat.{u} where
  obj m := AddCommMonCat.of (absorbing M m.unop)
  map θ := AddCommMonCat.ofHom
    { toFun := fun G => ⟨fun B => G.1 (B.map θ.unop), IsAbsorbing.comp_map θ.unop G.2⟩
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The symmetric monoidal n-category of absorbing cells, as a functor on Segal's category. -/
abbrev gamma : SegalGamma ⥤ NUpleSimplicialSpace.{u} n := gammaMonoid.obj (mon n M)

/-- The simplices of absorbing cells, as a diagram of sets. -/
def set : (Fin n → SimplexCategory)ᵒᵖ ⥤ Type u where
  obj m := absorbing M m.unop
  map θ := ↾fun G => ⟨fun B => G.1 (B.map θ.unop), IsAbsorbing.comp_map θ.unop G.2⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The n-uple simplicial space of absorbing cells. -/
def space : NUpleSimplicialSpace.{u} n := set n M ⋙ discrete

/-- A tuple of simplices of absorbing cells is a simplex with values in tuples. -/
def tupleEquiv (k : ℕ) (m : Fin n → SimplexCategory) :
    (Fin k → absorbing M m) ≃ absorbing (Fin k → M) m where
  toFun c := ⟨fun B a => (c a).1 B,
    fun B i h0 hB => funext fun a => (c a).2.eq_zero B i h0 hB,
    fun i B L R h₁ h₂ h₃ h₄ h₅ => funext fun a => (c a).2.split i B L R h₁ h₂ h₃ h₄ h₅,
    fun i B B' hB hj => funext fun a => (c a).2.glob i B B' hB hj⟩
  invFun G a := ⟨fun B => G.1 B a,
    fun B i h0 hB => congrFun (G.2.eq_zero B i h0 hB) a,
    fun i B L R h₁ h₂ h₃ h₄ h₅ => congrFun (G.2.split i B L R h₁ h₂ h₃ h₄ h₅) a,
    fun i B B' hB hj => congrFun (G.2.glob i B B' hB hj) a⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The value at `⟨k⟩` is the space of absorbing cells of the monoid of `k`-tuples. -/
def gammaObjIso (k : ℕ) : (gamma n M).obj k ≅ space n (Fin k → M) :=
  NatIso.ofComponents (fun m => discrete.mapIso (tupleEquiv n M k m.unop).toIso)
    (fun _ => rfl)

variable {n M}

section Slices

/-- The box of the grid `m'` that lies in the direction `i` between two given vertices and in
the other directions where a given box of the grid `m` lies. -/
def GridBox.replace {m m' : Fin n → SimplexCategory} (i : Fin n) (B : GridBox m)
    (hm : ∀ j ≠ i, (m j).len ≤ (m' j).len) (p q : Fin ((m' i).len + 1)) (hpq : p ≤ q) :
    GridBox m' where
  lo j := if h : j = i then ⟨p, by subst h; exact p.2⟩
    else ⟨B.lo j, (B.lo j).2.trans_le (Nat.succ_le_succ (hm j h))⟩
  hi j := if h : j = i then ⟨q, by subst h; exact q.2⟩
    else ⟨B.hi j, (B.hi j).2.trans_le (Nat.succ_le_succ (hm j h))⟩
  le j := by
    by_cases h : j = i
    · subst h
      simpa using hpq
    · simpa [h] using B.le j

/-- The lowest vertex of a replaced box in the replaced direction. -/
theorem GridBox.replace_lo_self {m m' : Fin n → SimplexCategory} (i : Fin n) (B : GridBox m)
    (hm : ∀ j ≠ i, (m j).len ≤ (m' j).len) (p q : Fin ((m' i).len + 1)) (hpq : p ≤ q) :
    (B.replace i hm p q hpq).lo i = p := by
  simp [GridBox.replace]

/-- The highest vertex of a replaced box in the replaced direction. -/
theorem GridBox.replace_hi_self {m m' : Fin n → SimplexCategory} (i : Fin n) (B : GridBox m)
    (hm : ∀ j ≠ i, (m j).len ≤ (m' j).len) (p q : Fin ((m' i).len + 1)) (hpq : p ≤ q) :
    (B.replace i hm p q hpq).hi i = q := by
  simp [GridBox.replace]

/-- The lowest vertex of a replaced box in another direction. -/
theorem GridBox.replace_lo_of_ne {m m' : Fin n → SimplexCategory} (i : Fin n) (B : GridBox m)
    (hm : ∀ j ≠ i, (m j).len ≤ (m' j).len) (p q : Fin ((m' i).len + 1)) (hpq : p ≤ q)
    {j : Fin n} (h : j ≠ i) : ((B.replace i hm p q hpq).lo j : ℕ) = B.lo j := by
  simp [GridBox.replace, h]

/-- The highest vertex of a replaced box in another direction. -/
theorem GridBox.replace_hi_of_ne {m m' : Fin n → SimplexCategory} (i : Fin n) (B : GridBox m)
    (hm : ∀ j ≠ i, (m j).len ≤ (m' j).len) (p q : Fin ((m' i).len + 1)) (hpq : p ≤ q)
    {j : Fin n} (h : j ≠ i) : ((B.replace i hm p q hpq).hi j : ℕ) = B.hi j := by
  simp [GridBox.replace, h]

/-- The box of `m'` at the offset `s` below a box of `m`: the vertices are moved down by `s`
and cut off at the highest vertex. -/
def GridBox.retract {m : Fin n → SimplexCategory} (m' : Fin n → SimplexCategory) (s : Fin n → ℕ)
    (B : GridBox m) : GridBox m' :=
  ⟨GridVertex.retract m' s B.lo, GridVertex.retract m' s B.hi, fun j => by
    have h : (B.lo j : ℕ) ≤ B.hi j := B.le j
    show min ((B.lo j : ℕ) - s j) _ ≤ min ((B.hi j : ℕ) - s j) _
    omega⟩

/-- The retraction preserves degeneracy in a direction. -/
theorem GridBox.retract_lo_eq_hi {m : Fin n → SimplexCategory} (m' : Fin n → SimplexCategory)
    (s : Fin n → ℕ) {B : GridBox m} {j : Fin n} (h : B.lo j = B.hi j) :
    (B.retract m' s).lo j = (B.retract m' s).hi j := by
  apply Fin.ext
  show min ((B.lo j : ℕ) - s j) _ = min ((B.hi j : ℕ) - s j) _
  rw [h]

/-- The retraction as a morphism of shapes. -/
def retractHom (m m' : Fin n → SimplexCategory) (s : Fin n → ℕ) : m ⟶ m' := fun j =>
  SimplexCategory.Hom.mk ⟨fun v => ⟨min ((v : ℕ) - s j) (m' j).len, by omega⟩, fun v w h => by
    have h' : (v : ℕ) ≤ w := h
    show min ((v : ℕ) - s j) _ ≤ min ((w : ℕ) - s j) _
    omega⟩

/-- Substituting along the retraction keeps the laws. -/
theorem IsAbsorbing.comp_retract {m' : Fin n → SimplexCategory} {G : GridBox m' → M}
    (hG : IsAbsorbing M G) (m : Fin n → SimplexCategory) (s : Fin n → ℕ) :
    IsAbsorbing M fun B : GridBox m => G (B.retract m' s) :=
  hG.comp_map (retractHom m m' s)

/-- A degenerate box absorbs itself. -/
theorem IsAbsorbing.add_self {m : Fin n → SimplexCategory} {G : GridBox m → M}
    (hG : IsAbsorbing M G) {B : GridBox m} {i : Fin n} (h : B.lo i = B.hi i) :
    G B + G B = G B :=
  (hG.split i B B B h.symm rfl rfl (fun _ _ => rfl) fun _ _ => rfl).symm

variable {m : Fin n → SimplexCategory}

/-- Two simplices glued along a hyperplane. -/
def glue (i : Fin n) (a : ℕ) (Y Z : GridBox m → M) (B : GridBox m) : M :=
  if (B.hi i : ℕ) ≤ a then Y B else if a ≤ (B.lo i : ℕ) then Z B else Y B + Z B

/-- Glueing two simplices that agree on the hyperplane and are constant beyond it gives a
simplex. -/
theorem isAbsorbing_glue (i : Fin n) (a : ℕ) {Y Z : GridBox m → M}
    (hY : IsAbsorbing M Y) (hZ : IsAbsorbing M Z)
    (hYZ : ∀ B : GridBox m, (∃ j < i, B.lo j = B.hi j) ∨
      ((B.lo i : ℕ) = a ∧ (B.hi i : ℕ) = a) → Y B = Z B)
    (hYc : ∀ B B' : GridBox m, B.lo = B'.lo → (∀ j ≠ i, B.hi j = B'.hi j) →
      a ≤ (B.hi i : ℕ) → a ≤ (B'.hi i : ℕ) → Y B = Y B')
    (hZc : ∀ B B' : GridBox m, B.hi = B'.hi → (∀ j ≠ i, B.lo j = B'.lo j) →
      (B.lo i : ℕ) ≤ a → (B'.lo i : ℕ) ≤ a → Z B = Z B') :
    IsAbsorbing M (glue i a Y Z) := by
  refine ⟨fun B j h0 hB => ?_, fun j B L R h₁ h₂ h₃ h₄ h₅ => ?_, fun j B B' hB hjj => ?_⟩
  · unfold glue
    split_ifs
    · exact hY.eq_zero B j h0 hB
    · exact hZ.eq_zero B j h0 hB
    · rw [hY.eq_zero B j h0 hB, hZ.eq_zero B j h0 hB, add_zero]
  · by_cases hji : j = i
    · subst hji
      have eL : L.lo j = B.lo j := congrFun h₂ j
      have eR : R.hi j = B.hi j := congrFun h₃ j
      have hL : (L.lo j : ℕ) ≤ L.hi j := L.le j
      have hR : (R.lo j : ℕ) ≤ R.hi j := R.le j
      have hs : ∀ {G : GridBox m → M}, IsAbsorbing M G → G B = G L + G R :=
        fun hG => hG.split j B L R h₁ h₂ h₃ h₄ h₅
      have e₁ : (L.hi j : ℕ) = R.lo j := congrArg Fin.val h₁
      have e₂ : (L.lo j : ℕ) = B.lo j := congrArg Fin.val eL
      have e₃ : (R.hi j : ℕ) = B.hi j := congrArg Fin.val eR
      unfold glue
      by_cases hq : (B.hi j : ℕ) ≤ a
      · rw [if_pos hq, if_pos (by omega), if_pos (by omega)]
        exact hs hY
      · rw [if_neg hq]
        by_cases hp : a ≤ (B.lo j : ℕ)
        · rw [if_pos hp]
          have hZL : (if (L.hi j : ℕ) ≤ a then Y L
              else if a ≤ (L.lo j : ℕ) then Z L else Y L + Z L) = Z L := by
            split_ifs
            · exact hYZ L (Or.inr ⟨by omega, by omega⟩)
            · rfl
            · omega
          rw [hZL, if_neg (by omega), if_pos (by omega)]
          exact hs hZ
        · rw [if_neg hp]
          rcases Nat.lt_trichotomy (L.hi j : ℕ) a with hc | hc | hc
          · rw [if_pos hc.le, if_neg (by omega), if_neg (by omega), hs hY, add_assoc,
              hZc B R h₃.symm (fun k hk => (h₅ k hk).symm) (by omega) (by omega)]
          · rw [if_pos hc.le, if_neg (by omega), if_pos (by omega),
              hYc B L h₂.symm (fun k hk => (h₄ k hk).symm) (by omega) (by omega),
              hZc B R h₃.symm (fun k hk => (h₅ k hk).symm) (by omega) (by omega)]
          · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega),
              hs hZ, hYc B L h₂.symm (fun k hk => (h₄ k hk).symm) (by omega) (by omega),
              add_assoc]
    · have hne : i ≠ j := fun h => hji h.symm
      have e₁ : (L.lo i : ℕ) = B.lo i := congrArg Fin.val (congrFun h₂ i)
      have e₂ : (L.hi i : ℕ) = B.hi i := congrArg Fin.val (h₄ i hne)
      have e₃ : (R.lo i : ℕ) = B.lo i := congrArg Fin.val (h₅ i hne)
      have e₄ : (R.hi i : ℕ) = B.hi i := congrArg Fin.val (congrFun h₃ i)
      unfold glue
      rw [e₁, e₂, e₃, e₄, hY.split j B L R h₁ h₂ h₃ h₄ h₅, hZ.split j B L R h₁ h₂ h₃ h₄ h₅]
      split_ifs
      exacts [rfl, rfl, add_add_add_comm _ _ _ _]
  · have gY := hY.glob j B B' hB hjj
    have gZ := hZ.glob j B B' hB hjj
    by_cases hij : i ≤ j
    · unfold glue
      rw [(hjj i hij).1, (hjj i hij).2, gY, gZ]
    · have hji : j < i := not_le.1 hij
      have hB' : B'.lo j = B'.hi j :=
        ((hjj j le_rfl).1.symm.trans hB).trans (hjj j le_rfl).2
      have key : ∀ C : GridBox m, C.lo j = C.hi j → glue i a Y Z C = Y C := fun C hC => by
        unfold glue
        rw [← hYZ C (Or.inl ⟨j, hji, hC⟩), hY.add_self hC, ite_self, ite_self]
      rw [key B hB, key B' hB', gY]

end Slices

section Segal

variable {m m₁ m₂ : Fin n → SimplexCategory}

/-- Two simplices that agree on their common face are the two parts of exactly one simplex. -/
theorem existsUnique_glue (ι₁ : m₁ ⟶ m) (ι₂ : m₂ ⟶ m) (i : Fin n) (a : ℕ)
    (h₁ : ∀ (j : Fin n) (x : Fin ((m₁ j).len + 1)), ((ι₁ j).toOrderHom x : ℕ) = x)
    (h₂ : ∀ (j : Fin n) (x : Fin ((m₂ j).len + 1)),
      ((ι₂ j).toOrderHom x : ℕ) = x + if j = i then a else 0)
    (hl₁ : ∀ j : Fin n, (m₁ j).len = if j = i then a else (m j).len)
    (hl₂ : ∀ j : Fin n, (m₂ j).len + (if j = i then a else 0) = (m j).len)
    (y : absorbing M m₁) (z : absorbing M m₂)
    (hyz : ∀ (B₁ : GridBox m₁) (B₂ : GridBox m₂),
      (B₁.lo i : ℕ) = a → (B₁.hi i : ℕ) = a → (B₂.lo i : ℕ) = 0 → (B₂.hi i : ℕ) = 0 →
      (∀ j ≠ i, (B₁.lo j : ℕ) = B₂.lo j ∧ (B₁.hi j : ℕ) = B₂.hi j) → y.1 B₁ = z.1 B₂) :
    ∃! x : absorbing M m,
      (fun B => x.1 (B.map ι₁)) = y.1 ∧ (fun B => x.1 (B.map ι₂)) = z.1 := by
  have hia : (m₁ i).len = a := by simpa using hl₁ i
  have hib : (m₂ i).len + a = (m i).len := by simpa using hl₂ i
  let s : Fin n → ℕ := fun j => if j = i then a else 0
  let Y : GridBox m → M := fun B => y.1 (B.retract m₁ fun _ => 0)
  let Z : GridBox m → M := fun B => z.1 (B.retract m₂ s)
  have hY : IsAbsorbing M Y := y.2.comp_retract m _
  have hZ : IsAbsorbing M Z := z.2.comp_retract m _
  have hle₁ : ∀ j ≠ i, (m j).len ≤ (m₁ j).len := fun j hj => by
    have := hl₁ j
    rw [if_neg hj] at this
    omega
  have hle₂ : ∀ j ≠ i, (m j).len ≤ (m₂ j).len := fun j hj => by
    have := hl₂ j
    rw [if_neg hj] at this
    omega
  have vr : ∀ (m' : Fin n → SimplexCategory) (t : Fin n → ℕ) (B : GridBox m) (j : Fin n),
      ((B.retract m' t).lo j : ℕ) = min ((B.lo j : ℕ) - t j) (m' j).len ∧
        ((B.retract m' t).hi j : ℕ) = min ((B.hi j : ℕ) - t j) (m' j).len :=
    fun _ _ _ _ => ⟨rfl, rfl⟩
  have hsi : s i = a := if_pos rfl
  have hs : ∀ j ≠ i, s j = 0 := fun j hj => if_neg hj
  have hYZ : ∀ B : GridBox m, (∃ j < i, B.lo j = B.hi j) ∨
      ((B.lo i : ℕ) = a ∧ (B.hi i : ℕ) = a) → Y B = Z B := by
    intro B hB
    rcases hB with ⟨j, hji, hj⟩ | ⟨hp, hq⟩
    · let C₁ : GridBox m₁ := B.replace i hle₁ ⟨a, by omega⟩ ⟨a, by omega⟩ le_rfl
      let C₂ : GridBox m₂ := B.replace i hle₂ 0 0 le_rfl
      refine (y.2.glob j _ C₁ (GridBox.retract_lo_eq_hi _ _ hj) fun k hk => ?_).trans
        ((hyz C₁ C₂ ?_ ?_ ?_ ?_ fun k hk => ?_).trans
          (z.2.glob j _ C₂ (GridBox.retract_lo_eq_hi _ _ hj) fun k hk => ?_).symm)
      · have hki : k ≠ i := (hk.trans_lt hji).ne
        have := hle₁ k hki
        have := (B.lo k).2
        have := (B.hi k).2
        exact ⟨Fin.ext (by rw [(vr _ _ B k).1, GridBox.replace_lo_of_ne _ _ _ _ _ _ hki]; omega),
          Fin.ext (by rw [(vr _ _ B k).2, GridBox.replace_hi_of_ne _ _ _ _ _ _ hki]; omega)⟩
      · exact congrArg Fin.val (GridBox.replace_lo_self _ _ _ _ _ _)
      · exact congrArg Fin.val (GridBox.replace_hi_self _ _ _ _ _ _)
      · exact congrArg Fin.val (GridBox.replace_lo_self _ _ _ _ _ _)
      · exact congrArg Fin.val (GridBox.replace_hi_self _ _ _ _ _ _)
      · exact ⟨(GridBox.replace_lo_of_ne _ _ _ _ _ _ hk).trans
            (GridBox.replace_lo_of_ne _ _ _ _ _ _ hk).symm,
          (GridBox.replace_hi_of_ne _ _ _ _ _ _ hk).trans
            (GridBox.replace_hi_of_ne _ _ _ _ _ _ hk).symm⟩
      · have hki : k ≠ i := (hk.trans_lt hji).ne
        have := hle₂ k hki
        have := (B.lo k).2
        have := (B.hi k).2
        have := hs k hki
        exact ⟨Fin.ext (by rw [(vr _ _ B k).1, GridBox.replace_lo_of_ne _ _ _ _ _ _ hki]; omega),
          Fin.ext (by rw [(vr _ _ B k).2, GridBox.replace_hi_of_ne _ _ _ _ _ _ hki]; omega)⟩
    · refine hyz _ _ ?_ ?_ ?_ ?_ fun k hk => ?_
      · rw [(vr _ _ B i).1]; omega
      · rw [(vr _ _ B i).2]; omega
      · rw [(vr _ _ B i).1]; omega
      · rw [(vr _ _ B i).2]; omega
      · have := hle₁ k hk
        have := hle₂ k hk
        have := (B.lo k).2
        have := (B.hi k).2
        have := hs k hk
        rw [(vr _ _ B k).1, (vr _ _ B k).2, (vr _ _ B k).1, (vr _ _ B k).2]
        omega
  have hYc : ∀ B B' : GridBox m, B.lo = B'.lo → (∀ j ≠ i, B.hi j = B'.hi j) →
      a ≤ (B.hi i : ℕ) → a ≤ (B'.hi i : ℕ) → Y B = Y B' := by
    intro B B' hlo hhi hB hB'
    refine congrArg y.1 (GridBox.ext (congrArg (GridVertex.retract m₁ _) hlo)
      (funext fun j => Fin.ext ?_))
    rw [(vr _ _ B j).2, (vr _ _ B' j).2]
    by_cases hj : j = i
    · subst hj
      omega
    · rw [hhi j hj]
  have hZc : ∀ B B' : GridBox m, B.hi = B'.hi → (∀ j ≠ i, B.lo j = B'.lo j) →
      (B.lo i : ℕ) ≤ a → (B'.lo i : ℕ) ≤ a → Z B = Z B' := by
    intro B B' hhi hlo hB hB'
    refine congrArg z.1 (GridBox.ext (funext fun j => Fin.ext ?_)
      (congrArg (GridVertex.retract m₂ _) hhi))
    rw [(vr _ _ B j).1, (vr _ _ B' j).1]
    by_cases hj : j = i
    · subst hj
      omega
    · rw [hlo j hj]
  have r₁ : ∀ B : GridBox m₁, (B.map ι₁).retract m₁ (fun _ => 0) = B := fun B => by
    refine GridBox.ext (funext fun j => Fin.ext ?_) (funext fun j => Fin.ext ?_)
    · have := (B.lo j).2
      show min (((ι₁ j).toOrderHom (B.lo j) : ℕ) - 0) _ = _
      rw [h₁]
      omega
    · have := (B.hi j).2
      show min (((ι₁ j).toOrderHom (B.hi j) : ℕ) - 0) _ = _
      rw [h₁]
      omega
  have r₂ : ∀ B : GridBox m₂, (B.map ι₂).retract m₂ s = B := fun B => by
    refine GridBox.ext (funext fun j => Fin.ext ?_) (funext fun j => Fin.ext ?_)
    · have := (B.lo j).2
      show min (((ι₂ j).toOrderHom (B.lo j) : ℕ) - s j) _ = _
      rw [h₂]
      show min (_ + s j - s j) _ = _
      omega
    · have := (B.hi j).2
      show min (((ι₂ j).toOrderHom (B.hi j) : ℕ) - s j) _ = _
      rw [h₂]
      show min (_ + s j - s j) _ = _
      omega
  have v₂ : ∀ B : GridBox m₂,
      ((B.map ι₂).lo i : ℕ) = B.lo i + a ∧ ((B.map ι₂).hi i : ℕ) = B.hi i + a := fun B =>
    ⟨(h₂ i (B.lo i)).trans (by rw [if_pos rfl]), (h₂ i (B.hi i)).trans (by rw [if_pos rfl])⟩
  refine ⟨⟨glue i a Y Z, isAbsorbing_glue i a hY hZ hYZ hYc hZc⟩,
    ⟨funext fun B => ?_, funext fun B => ?_⟩, ?_⟩
  · show glue i a Y Z (B.map ι₁) = y.1 B
    have : ((B.map ι₁).hi i : ℕ) ≤ a := by
      have := h₁ i (B.hi i)
      have := (B.hi i).2
      show ((ι₁ i).toOrderHom (B.hi i) : ℕ) ≤ a
      omega
    unfold glue
    rw [if_pos this]
    exact congrArg y.1 (r₁ B)
  · show glue i a Y Z (B.map ι₂) = z.1 B
    have hv := v₂ B
    have hle : (B.lo i : ℕ) ≤ B.hi i := B.le i
    unfold glue
    split_ifs
    · exact (hYZ _ (Or.inr ⟨by omega, by omega⟩)).trans (congrArg z.1 (r₂ B))
    · exact congrArg z.1 (r₂ B)
    · omega
  · rintro x ⟨hx₁, hx₂⟩
    refine Subtype.ext (funext fun B => ?_)
    have e₁ : ∀ C : GridBox m, (C.hi i : ℕ) ≤ a → x.1 C = y.1 (C.retract m₁ fun _ => 0) := by
      intro C hC
      refine Eq.trans (congrArg x.1 ?_) (congrFun hx₁ _)
      have hC' : (C.lo i : ℕ) ≤ C.hi i := C.le i
      refine GridBox.ext (funext fun j => Fin.ext ?_) (funext fun j => Fin.ext ?_)
      · show _ = ((ι₁ j).toOrderHom _ : ℕ)
        rw [h₁, (vr _ _ C j).1]
        have := (C.lo j).2
        by_cases hj : j = i
        · subst hj
          omega
        · have := hle₁ j hj
          omega
      · show _ = ((ι₁ j).toOrderHom _ : ℕ)
        rw [h₁, (vr _ _ C j).2]
        have := (C.hi j).2
        by_cases hj : j = i
        · subst hj
          omega
        · have := hle₁ j hj
          omega
    have e₂ : ∀ C : GridBox m, a ≤ (C.lo i : ℕ) → x.1 C = z.1 (C.retract m₂ s) := by
      intro C hC
      refine Eq.trans (congrArg x.1 ?_) (congrFun hx₂ _)
      have hC' : (C.lo i : ℕ) ≤ C.hi i := C.le i
      refine GridBox.ext (funext fun j => Fin.ext ?_) (funext fun j => Fin.ext ?_)
      · show _ = ((ι₂ j).toOrderHom _ : ℕ)
        rw [h₂, (vr _ _ C j).1]
        show _ = min (_ - s j) _ + s j
        have := (C.lo j).2
        have := hl₂ j
        by_cases hj : j = i
        · subst hj
          omega
        · have := hs j hj
          have := hle₂ j hj
          omega
      · show _ = ((ι₂ j).toOrderHom _ : ℕ)
        rw [h₂, (vr _ _ C j).2]
        show _ = min (_ - s j) _ + s j
        have := (C.hi j).2
        have := hl₂ j
        by_cases hj : j = i
        · subst hj
          omega
        · have := hs j hj
          have := hle₂ j hj
          omega
    show x.1 B = glue i a Y Z B
    unfold glue
    split_ifs with hq hp
    · exact e₁ B hq
    · exact e₂ B hp
    · have hB : (B.lo i : ℕ) ≤ B.hi i := B.le i
      have hlen : a < (m i).len + 1 := by omega
      let L : GridBox m := B.replace i (fun _ _ => le_rfl) (B.lo i) ⟨a, hlen⟩
        (Fin.le_def.2 (not_le.1 hp).le)
      let R : GridBox m := B.replace i (fun _ _ => le_rfl) ⟨a, hlen⟩ (B.hi i)
        (Fin.le_def.2 (not_le.1 hq).le)
      have hLlo : L.lo = B.lo := funext fun j => by
        by_cases hj : j = i
        · subst hj
          exact GridBox.replace_lo_self _ _ _ _ _ _
        · exact Fin.ext (GridBox.replace_lo_of_ne _ _ _ _ _ _ hj)
      have hRhi : R.hi = B.hi := funext fun j => by
        by_cases hj : j = i
        · subst hj
          exact GridBox.replace_hi_self _ _ _ _ _ _
        · exact Fin.ext (GridBox.replace_hi_of_ne _ _ _ _ _ _ hj)
      have hLi : (L.hi i : ℕ) = a := congrArg Fin.val (GridBox.replace_hi_self _ _ _ _ _ _)
      have hRi : (R.lo i : ℕ) = a := congrArg Fin.val (GridBox.replace_lo_self _ _ _ _ _ _)
      have hLj : ∀ j ≠ i, L.hi j = B.hi j := fun j hj =>
        Fin.ext (GridBox.replace_hi_of_ne _ _ _ _ _ _ hj)
      have hRj : ∀ j ≠ i, R.lo j = B.lo j := fun j hj =>
        Fin.ext (GridBox.replace_lo_of_ne _ _ _ _ _ _ hj)
      rw [x.2.split i B L R (Fin.ext (hLi.trans hRi.symm)) hLlo hRhi hLj hRj, e₁ L hLi.le,
        e₂ R hRi.ge]
      exact congrArg₂ (· + ·) (hYc L B hLlo hLj hLi.ge (not_le.1 hq).le)
        (hZc R B hRhi hRj hRi.le (not_le.1 hp).le)

/-- In every direction the simplices of absorbing cells form a strict Segal simplicial set. -/
theorem slice_isStrictSegal (i : Fin n) (m : Fin n → SimplexCategory) :
    SSet.IsStrictSegal ((sliceFunctor i m).op ⋙ set n M : SSet.{u}) := by
  rw [isStrictSegal_iff_forall_isPullback]
  intro a b
  rw [isPullback_glue_iff]
  intro y z hyz
  have hl₀ : ((sliceFunctor i m).obj ⦋0⦌ i).len = 0 := by simp [sliceFunctor_len]
  have := existsUnique_glue
    ((sliceFunctor i m).map (SimplexCategory.subinterval (n := a + b) 0 a (by omega)))
    ((sliceFunctor i m).map (SimplexCategory.subinterval (n := a + b) a b le_rfl)) i a
    (sliceFunctor_map_front_val i m a b) (sliceFunctor_map_back_val i m a b)
    (sliceFunctor_len_front i m a b) (sliceFunctor_len_back i m a b) y z
    fun B₁ B₂ hp₁ hq₁ hp₂ hq₂ hj => by
      have v₁ : ∀ v : Fin (((sliceFunctor i m).obj ⦋0⦌ i).len + 1),
          ((((sliceFunctor i m).map (SimplexCategory.const ⦋0⦌ ⦋a⦌ (Fin.last a))) i).toOrderHom
            v : ℕ) = a := fun v =>
        (sliceFunctor_map_val_self i m _ v (by have := v.2; simp only; omega)).trans rfl
      have v₂ : ∀ v : Fin (((sliceFunctor i m).obj ⦋0⦌ i).len + 1),
          ((((sliceFunctor i m).map (SimplexCategory.const ⦋0⦌ ⦋b⦌ 0)) i).toOrderHom
            v : ℕ) = 0 := fun v =>
        (sliceFunctor_map_val_self i m _ v (by have := v.2; simp only; omega)).trans rfl
      let B₀ : GridBox ((sliceFunctor i m).obj ⦋0⦌) := B₁.replace i
        (fun j hj => by rw [sliceFunctor_len, sliceFunctor_len, if_neg hj, if_neg hj]) 0 0 le_rfl
      have h := congrArg (fun t : absorbing M ((sliceFunctor i m).obj ⦋0⦌) => t.1 B₀) hyz
      refine Eq.trans (congrArg y.1 (GridBox.ext ?_ ?_))
        (h.trans (congrArg z.1 (GridBox.ext ?_ ?_)))
      all_goals refine funext fun j => Fin.ext ?_
      all_goals by_cases hji : j = i
      · subst hji
        exact hp₁.trans (v₁ _).symm
      · exact ((sliceFunctor_map_val_of_ne i m _ hji (B₀.lo j)).trans
          (GridBox.replace_lo_of_ne _ _ _ _ _ _ hji)).symm
      · subst hji
        exact hq₁.trans (v₁ _).symm
      · exact ((sliceFunctor_map_val_of_ne i m _ hji (B₀.hi j)).trans
          (GridBox.replace_hi_of_ne _ _ _ _ _ _ hji)).symm
      · subst hji
        exact (v₂ _).trans hp₂.symm
      · exact ((sliceFunctor_map_val_of_ne i m _ hji (B₀.lo j)).trans
          (GridBox.replace_lo_of_ne _ _ _ _ _ _ hji)).trans (hj j hji).1
      · subst hji
        exact (v₂ _).trans hq₂.symm
      · exact ((sliceFunctor_map_val_of_ne i m _ hji (B₀.hi j)).trans
          (GridBox.replace_hi_of_ne _ _ _ _ _ _ hji)).trans (hj j hji).2
  obtain ⟨x, ⟨hx₁, hx₂⟩, hu⟩ := this
  exact ⟨x, ⟨Subtype.ext hx₁, Subtype.ext hx₂⟩, fun x' hx' =>
    hu x' ⟨congrArg Subtype.val hx'.1, congrArg Subtype.val hx'.2⟩⟩

end Segal

section Complete

/-- A functor on multi-indices that is constant acts by identities on vertices. -/
theorem toOrderHom_val_of_eq_const {H : (Fin n → SimplexCategory) ⥤ SimplexCategory}
    {c : SimplexCategory} (e : H = (Functor.const _).obj c) {x y : Fin n → SimplexCategory}
    (g : x ⟶ y) (v : Fin ((H.obj x).len + 1)) : ((H.map g).toOrderHom v : ℕ) = v := by
  subst e
  rfl

/-- Behind a zero a morphism of frozen multi-indices does not move the earlier vertices. -/
theorem freezeFunctor_map_val (i : Fin n) (k : Fin n → SimplexCategory)
    {x y : Fin n → SimplexCategory} (g : x ⟶ y) {j : Fin n} (hj : j ≤ i)
    (v : Fin (((freezeFunctor i k).obj x j).len + 1)) :
    ((((freezeFunctor i k).map g) j).toOrderHom v : ℕ) = v := by
  rcases hj.eq_or_lt with rfl | h
  · exact toOrderHom_val_of_eq_const (c := ⦋0⦌)
      ((if_neg (lt_irrefl j)).trans (if_pos rfl)) g v
  · exact toOrderHom_val_of_eq_const (c := k j) (if_pos h) g v

/-- Behind a zero the simplices of absorbing cells are essentially constant. -/
theorem isEssentiallyConstant_freeze (i : Fin n) (k : Fin n → SimplexCategory) :
    IsEssentiallyConstant ((freezeFunctor i k).op ⋙ space n M) := by
  intro x
  let F := freezeFunctor i k
  let s : zeroIndex n ⟶ x := fun j => SimplexCategory.const ⦋0⦌ (x j) 0
  have hs : s ≫ toZero x = 𝟙 _ := funext fun j => Subsingleton.elim _ _
  refine (isWeakEquivalence_discrete_map_iff _).2
    ⟨fun a b h => ?_, fun b => ⟨(set n M).map (F.map s).op b, ?_⟩⟩
  · have key : ∀ c : (set n M).obj (op (F.obj (zeroIndex n))),
        (set n M).map (F.map s).op ((set n M).map (F.map (toZero x)).op c) = c := fun c => by
      rw [← Functor.map_comp_apply, ← op_comp, ← F.map_comp, hs, F.map_id, op_id,
        (set n M).map_id]
      rfl
    exact ((key a).symm.trans (congrArg ((set n M).map (F.map s).op) h)).trans (key b)
  · refine Subtype.ext (funext fun B => ?_)
    show b.1 ((B.map (F.map (toZero x))).map (F.map s)) = b.1 B
    refine (b.2.glob i B _ ?_ fun j hj => ?_).symm
    · apply Fin.ext
      have hlen := freezeFunctor_len_self i k x
      have h₁ : (B.lo i : ℕ) < ((freezeFunctor i k).obj x i).len + 1 := (B.lo i).2
      have h₂ : (B.hi i : ℕ) < ((freezeFunctor i k).obj x i).len + 1 := (B.hi i).2
      omega
    · exact ⟨Fin.ext ((freezeFunctor_map_val i k s hj _).trans
          (freezeFunctor_map_val i k (toZero x) hj _)).symm,
        Fin.ext ((freezeFunctor_map_val i k s hj _).trans
          (freezeFunctor_map_val i k (toZero x) hj _)).symm⟩

/-- In every direction, an arrow with a left inverse and a right inverse is an identity when
every element absorbs itself. -/
theorem isCompleteSegalSpace_slice (hM : ∀ x : M, x + x = x) (i : Fin n)
    (m : Fin n → SimplexCategory) :
    IsCompleteSegalSpace ((space n M).slice i m) := by
  have := slice_isStrictSegal (M := M) i m
  refine isCompleteSegalSpace_comp_discrete_of_forall_δ_δ
    ((sliceFunctor i m).op ⋙ set n M : SSet.{u}) fun t t' ⟨v, hv⟩ ⟨w, hw⟩ he => ⟨v, ?_⟩
  let F := sliceFunctor i m
  have hl : ∀ x : SimplexCategory, (F.obj x i).len = x.len := fun x => by
    rw [sliceFunctor_len, if_pos rfl]
  refine Subtype.ext (funext fun (B : GridBox (F.obj ⦋1⦌)) => ?_)
  let box : ∀ (x : SimplexCategory) (p q : Fin (x.len + 1)), p ≤ q → GridBox (F.obj x) :=
    fun x p q h => B.replace i
      (fun j hj => by rw [sliceFunctor_len, sliceFunctor_len, if_neg hj, if_neg hj])
      ⟨p, by have := hl x; omega⟩ ⟨q, by have := hl x; omega⟩ h
  have hmap : ∀ {x y : SimplexCategory} (θ : x ⟶ y) (p q : Fin (x.len + 1)) (h : p ≤ q),
      (box x p q h).map (F.map θ) =
        box y (θ.toOrderHom p) (θ.toOrderHom q) (θ.toOrderHom.monotone h) := by
    intro x y θ p q h
    refine GridBox.ext (funext fun j => Fin.ext ?_) (funext fun j => Fin.ext ?_)
    all_goals by_cases hj : j = i
    · subst hj
      refine (sliceFunctor_map_val_self j m θ _ ?_).trans ?_
      · simp only [box, GridBox.replace_lo_self]; exact p.2
      · simp only [box, GridBox.replace_lo_self]
    · exact (sliceFunctor_map_val_of_ne i m θ hj _).trans
        ((GridBox.replace_lo_of_ne _ _ _ _ _ _ hj).trans
          (GridBox.replace_lo_of_ne _ _ _ _ _ _ hj).symm)
    · subst hj
      refine (sliceFunctor_map_val_self j m θ _ ?_).trans ?_
      · simp only [box, GridBox.replace_hi_self]; exact q.2
      · simp only [box, GridBox.replace_hi_self]
    · exact (sliceFunctor_map_val_of_ne i m θ hj _).trans
        ((GridBox.replace_hi_of_ne _ _ _ _ _ _ hj).trans
          (GridBox.replace_hi_of_ne _ _ _ _ _ _ hj).symm)
  have split : ∀ (t : absorbing M (F.obj ⦋2⦌)) (p c q : Fin 3) (h₁ : p ≤ c) (h₂ : c ≤ q),
      t.1 (box ⦋2⦌ p q (h₁.trans h₂)) = t.1 (box ⦋2⦌ p c h₁) + t.1 (box ⦋2⦌ c q h₂) := by
    intro t p c q h₁ h₂
    refine t.2.split i _ _ _ ?_ ?_ ?_ (fun j hj => ?_) fun j hj => ?_
    · simp only [box, GridBox.replace_hi_self, GridBox.replace_lo_self]
    · refine funext fun j => ?_
      by_cases hj : j = i
      · subst hj
        simp only [box, GridBox.replace_lo_self]
      · exact Fin.ext ((GridBox.replace_lo_of_ne _ _ _ _ _ _ hj).trans
          (GridBox.replace_lo_of_ne _ _ _ _ _ _ hj).symm)
    · refine funext fun j => ?_
      by_cases hj : j = i
      · subst hj
        simp only [box, GridBox.replace_hi_self]
      · exact Fin.ext ((GridBox.replace_hi_of_ne _ _ _ _ _ _ hj).trans
          (GridBox.replace_hi_of_ne _ _ _ _ _ _ hj).symm)
    · exact Fin.ext ((GridBox.replace_hi_of_ne _ _ _ _ _ _ hj).trans
        (GridBox.replace_hi_of_ne _ _ _ _ _ _ hj).symm)
    · exact Fin.ext ((GridBox.replace_lo_of_ne _ _ _ _ _ _ hj).trans
        (GridBox.replace_lo_of_ne _ _ _ _ _ _ hj).symm)
  have face : ∀ (t : absorbing M (F.obj ⦋2⦌)) (d : Fin 3) (p q : Fin 2) (h : p ≤ q),
      (((F.op ⋙ set n M).map (SimplexCategory.δ d).op t : absorbing M (F.obj ⦋1⦌))).1
          (box ⦋1⦌ p q h) =
        t.1 (box ⦋2⦌ ((SimplexCategory.δ d).toOrderHom p) ((SimplexCategory.δ d).toOrderHom q)
          ((SimplexCategory.δ d).toOrderHom.monotone h)) :=
    fun t d p q h => congrArg t.1 (hmap _ p q h)
  have degen : ∀ (u : absorbing M (F.obj ⦋0⦌)) (p q : Fin 2) (h : p ≤ q),
      (((F.op ⋙ set n M).map (SimplexCategory.σ (0 : Fin 1)).op u : absorbing M (F.obj ⦋1⦌))).1
          (box ⦋1⦌ p q h) = u.1 (box ⦋0⦌ 0 0 le_rfl) := fun u p q h => by
    refine congrArg u.1 ((hmap _ p q h).trans ?_)
    congr 1 <;> exact Fin.fin_one_eq_zero _
  have long : ∀ (t : absorbing M (F.obj ⦋2⦌)) (u : absorbing M (F.obj ⦋0⦌)),
      (F.op ⋙ set n M).map (SimplexCategory.σ (0 : Fin 1)).op u =
          (F.op ⋙ set n M).map (SimplexCategory.δ (1 : Fin 3)).op t →
        t.1 (box ⦋2⦌ 0 0 le_rfl) = u.1 (box ⦋0⦌ 0 0 le_rfl) ∧
        t.1 (box ⦋2⦌ 0 2 (by decide)) = u.1 (box ⦋0⦌ 0 0 le_rfl) ∧
        t.1 (box ⦋2⦌ 2 2 le_rfl) = u.1 (box ⦋0⦌ 0 0 le_rfl) := fun t u h => by
    have e : ∀ (p q : Fin 2) (hpq : p ≤ q), u.1 (box ⦋0⦌ 0 0 le_rfl) =
        t.1 (box ⦋2⦌ ((SimplexCategory.δ (1 : Fin 3)).toOrderHom p)
          ((SimplexCategory.δ (1 : Fin 3)).toOrderHom q)
          ((SimplexCategory.δ (1 : Fin 3)).toOrderHom.monotone hpq)) := fun p q hpq =>
      ((degen u p q hpq).symm.trans (congrArg
        (fun s : absorbing M (F.obj ⦋1⦌) => s.1 (box ⦋1⦌ p q hpq)) h)).trans (face t 1 p q hpq)
    exact ⟨(e 0 0 le_rfl).symm, (e 0 1 (by decide)).symm, (e 1 1 le_rfl).symm⟩
  obtain ⟨tA, tB, -⟩ := long t v hv
  obtain ⟨-, sB, sC⟩ := long t' w hw
  have same : ∀ (p q : Fin 2) (h : p ≤ q),
      t.1 (box ⦋2⦌ ((SimplexCategory.δ (2 : Fin 3)).toOrderHom p)
          ((SimplexCategory.δ (2 : Fin 3)).toOrderHom q)
          ((SimplexCategory.δ (2 : Fin 3)).toOrderHom.monotone h)) =
        t'.1 (box ⦋2⦌ ((SimplexCategory.δ (0 : Fin 3)).toOrderHom p)
          ((SimplexCategory.δ (0 : Fin 3)).toOrderHom q)
          ((SimplexCategory.δ (0 : Fin 3)).toOrderHom.monotone h)) := fun p q h =>
    ((face t 2 p q h).symm.trans (congrArg
      (fun s : absorbing M (F.obj ⦋1⦌) => s.1 (box ⦋1⦌ p q h)) he)).trans (face t' 0 p q h)
  let A := v.1 (box ⦋0⦌ 0 0 le_rfl)
  have hW : t.1 (box ⦋2⦌ 0 1 (by decide)) = A := by
    have e₁ := split t 0 1 2 (by decide) (by decide)
    have e₂ := split t 0 0 1 le_rfl (by decide)
    rw [tB] at e₁
    rw [tA] at e₂
    refine e₂.trans ?_
    calc A + t.1 (box ⦋2⦌ 0 1 (by decide))
        = t.1 (box ⦋2⦌ 0 1 (by decide)) + t.1 (box ⦋2⦌ 1 2 (by decide)) +
            t.1 (box ⦋2⦌ 0 1 (by decide)) := congrArg (· + _) e₁
      _ = t.1 (box ⦋2⦌ 0 1 (by decide)) + t.1 (box ⦋2⦌ 1 2 (by decide)) := by
          rw [add_comm, ← add_assoc, hM]
      _ = A := e₁.symm
  have hB : t.1 (box ⦋2⦌ 1 1 le_rfl) = A := by
    have e₁ := split t' 0 1 2 (by decide) (by decide)
    have e₂ := split t' 1 2 2 (by decide) le_rfl
    have w01 : t.1 (box ⦋2⦌ 0 1 (by decide)) = t'.1 (box ⦋2⦌ 1 2 (by decide)) :=
      same 0 1 (by decide)
    have w11 : t.1 (box ⦋2⦌ 1 1 le_rfl) = t'.1 (box ⦋2⦌ 2 2 le_rfl) := same 1 1 le_rfl
    rw [hW] at w01
    rw [w11, sC]
    rw [sC, ← w01] at e₂
    rw [sB, ← w01] at e₁
    calc w.1 (box ⦋0⦌ 0 0 le_rfl)
        = t'.1 (box ⦋2⦌ 0 1 (by decide)) + A := e₁
      _ = t'.1 (box ⦋2⦌ 0 1 (by decide)) + A + A := by rw [add_assoc, hM]
      _ = w.1 (box ⦋0⦌ 0 0 le_rfl) + A := by rw [← e₁]
      _ = A := by rw [add_comm]; exact e₂.symm
  have hval : ∀ (p q : Fin 2) (h : p ≤ q),
      t.1 (box ⦋2⦌ ((SimplexCategory.δ (2 : Fin 3)).toOrderHom p)
          ((SimplexCategory.δ (2 : Fin 3)).toOrderHom q)
          ((SimplexCategory.δ (2 : Fin 3)).toOrderHom.monotone h)) = A := by
    intro p q h
    fin_cases p <;> fin_cases q
    · exact tA
    · exact hW
    · exact absurd h (by decide)
    · exact hB
  have hB' : B = box ⦋1⦌ ⟨B.lo i, by have := (B.lo i).2; have := hl ⦋1⦌; omega⟩
      ⟨B.hi i, by have := (B.hi i).2; have := hl ⦋1⦌; omega⟩ (B.le i) := by
    refine GridBox.ext (funext fun j => Fin.ext ?_) (funext fun j => Fin.ext ?_)
    all_goals by_cases hj : j = i
    · subst hj
      simp only [box, GridBox.replace_lo_self]
    · exact (GridBox.replace_lo_of_ne _ _ _ _ _ _ hj).symm
    · subst hj
      simp only [box, GridBox.replace_hi_self]
    · exact (GridBox.replace_hi_of_ne _ _ _ _ _ _ hj).symm
  rw [hB']
  exact (degen v _ _ _).trans ((hval _ _ (B.le i)).symm.trans (face t 2 _ _ (B.le i)).symm)

variable (n M)

/-- The space of absorbing cells is an n-fold Segal space. -/
theorem isNFoldSegal_space : IsNFoldSegal (space n M) :=
  ⟨fun i m => ⟨fun _ => discrete_kanComplex _,
    (forall_isHomotopyPullback_comp_discrete_iff_isStrictSegal
      ((sliceFunctor i m).op ⋙ set n M : SSet.{u})).2 (slice_isStrictSegal i m)⟩,
    isEssentiallyConstant_freeze⟩

/-- With `x + x = x` the space of absorbing cells is a complete n-fold Segal space. -/
theorem isCompleteNFoldSegal_space (hM : ∀ x : M, x + x = x) :
    IsCompleteNFoldSegal (space n M) :=
  ⟨isNFoldSegal_space n M, fun _ => discrete_kanComplex _,
    fun i _ => isCompleteSegalSpace_slice hM i _⟩

/-- With `x + x = x` absorbing cells form a symmetric monoidal complete n-fold Segal space. -/
theorem isSymmetricMonoidalComplete_gamma (hM : ∀ x : M, x + x = x) :
    IsSymmetricMonoidalComplete (gamma n M) :=
  ⟨⟨fun k => (isNFoldSegal_space n (Fin k → M)).of_iso (gammaObjIso n M k).symm,
      fun k l => isWeakEquivalence_pi_lift_gammaMonoid _ k l⟩,
    fun k => (isCompleteNFoldSegal_space n (Fin k → M)
      fun x => funext fun a => hM (x a)).of_iso (gammaObjIso n M k).symm⟩

end Complete

end FurtherTheory.AbsorbingCells
