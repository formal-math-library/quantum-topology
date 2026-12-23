import Canon.Lemmas.KLR.WStendhalPicture.Class

/-!
# Stacking drawn `w`-Stendhal diagrams

A picture is put on top of another one: the lower picture fills the lower third of the strip, the
upper one the upper third, and straight segments join the strands in the middle. The crossings and
dots of the stack are those of the lower picture followed by those of the upper one.

## Main definitions and results

* `KLR.WStendhalPicture.IsStack R P Q`: the picture `R` is the picture `P` on top of the picture
  `Q`.
* `KLR.WStendhalPicture.HasStack P E`: the pieces `E` are read off from the picture `P`.
* `KLR.WStendhalPicture.IsStack.hasStack`, `KLR.WStendhalPicture.exists_isStack`: reading a stack
  of pictures, and its existence.
-/

universe u

namespace KLR

open KLRAlgebra (Seq lo hi)
open StendhalPicture (Event IsGeneric glue glueDots lower upper)
open WStendhalDiagram (Piece IsReducedFor redPerm)

variable {I : Type u} {l : ℕ} {lam lam' lam₀ : Fin l → I → ℕ} {u v w : Equiv.Perm (Fin l)}
  {ν : Multiset I}

namespace WStrandRow

/-- The row with other names for the strands. -/
def rename (τ : Equiv.Perm (Fin l)) (σ : Equiv.Perm (Fin (Multiset.card ν)))
    (r : WStrandRow l ν) : WStrandRow l ν :=
  ⟨r.toStrandRow.rename σ, r.red.trans τ⟩

variable {τ : Equiv.Perm (Fin l)} {σ : Equiv.Perm (Fin (Multiset.card ν))} {i i' : Seq ν}
  {r r' : WStrandRow l ν}

/-- A crossing or dot with other names for the strands is drawn as the same piece. -/
theorem Draws.rename (hi : ∀ a, i'.1 a = i.1 (σ a)) {e : Sym2 (Strand l ν)} {p : Piece lam ν}
    (h : Draws i' r e p r') :
    Draws i (r.rename τ σ) (e.map (Equiv.sumCongr τ σ)) p (r'.rename τ σ) := by
  cases h with
  | @inl r r' e p ρ h =>
    have h' := Draws.inl (ρ.trans τ) (h.rename hi)
    rw [Sym2.map_map] at h' ⊢
    have e' : (Sum.map (ρ.trans τ) id ∘ Strand.rename σ : Strand l ν → Strand l ν) =
        Equiv.sumCongr τ σ ∘ Sum.map ρ id := funext fun s => by rcases s with m | a <;> rfl
    rwa [e'] at h'
  | redCross r ρ m h =>
    have h' := Draws.redCross (lam := lam) (i := i) (r.rename σ) (ρ.trans τ) m h
    rw [StrandRow.triple_rename hi] at h'
    exact h'

/-- A run with other names for the strands has the same stack. -/
theorem Run.rename (hi : ∀ a, i'.1 a = i.1 (σ a)) {M : List (Sym2 (Strand l ν))}
    {E : List (Piece lam ν)} (h : Run i' r M E r') :
    Run i (r.rename τ σ) (M.map (Sym2.map (Equiv.sumCongr τ σ))) E (r'.rename τ σ) := by
  induction h with
  | nil r => exact .nil _
  | cons hd _ ih => exact .cons (hd.rename hi) ih

/-- Strands with other names stand in the row with these names. -/
theorem Fits.rename {x : Strand l ν → ℝ} (h : r.Fits fun s => x (Equiv.sumCongr τ σ s)) :
    (r.rename τ σ).Fits x :=
  ⟨⟨fun _ _ hj => h.strandRow.strictMono hj, fun m j => h.strandRow.lt_kappa_iff m j⟩,
    fun _ _ hm => h.strictMono hm⟩

end WStrandRow

namespace WStendhalPicture

variable {P : WStendhalPicture lam u ν} {Q : WStendhalPicture lam' v ν}
  {R : WStendhalPicture lam w ν} {E E' : List (Piece lam₀ ν)}

/-- The pieces `E` are read off from the picture `P`. -/
def HasStack (P : WStendhalPicture lam w ν) (E : List (Piece lam₀ ν)) : Prop :=
  ∃ L, P.WeaklyReads L ∧ WStrandRow.Run P.label (P.row 0) (L.map Prod.snd) E (P.row 1)

/-- The picture `R` is the picture `P` **on top of** the picture `Q`: the lower third of `R` is
`Q`, the upper third is `P`, and in the middle the strands are joined by straight segments that do
not cross. The red strand `m` of `P` continues the red strand `u m` of `Q`, with the same label, and
for a permutation `σ` the black strand `a` of `P` continues the black strand `σ a` of `Q`. In `R`
the red strands have the names that they have in `P`, and the black ones those that they have in
`Q`. -/
def IsStack (R : WStendhalPicture lam w ν) (P : WStendhalPicture lam u ν)
    (Q : WStendhalPicture lam' v ν) : Prop :=
  (∀ m, lam m = lam' (u m)) ∧ R.label = Q.label ∧ ∃ σ : Equiv.Perm (Fin (Multiset.card ν)),
    (∀ a, P.label.1 a = Q.label.1 (σ a)) ∧
    (∀ s t, Q.curve (Sum.map u σ s) 1 < Q.curve (Sum.map u σ t) 1 ↔ P.curve s 0 < P.curve t 0) ∧
    (∀ s, R.curve (Sum.map id σ s) = glue (Q.curve (Sum.map u σ s)) (P.curve s)) ∧
    ∀ a, R.dots (σ a) = (Q.dots (σ a)).image lower ∪ (P.dots a).image upper

theorem isGeneric (P : WStendhalPicture lam w ν) : IsGeneric P.curve P.dots :=
  ⟨P.crosses, P.eq_or_eq, P.dot_free⟩

theorem fits_row (P : WStendhalPicture lam w ν) {y : unitInterval} (hy : y = 0 ∨ y = 1) :
    (P.row y).Fits fun s => P.curve s y :=
  WStrandRow.fits_ofPositions fun s t h => by
    by_contra hst
    exact P.curve_ne hst hy h

/-- The strands of the lower picture with the names of the upper one. -/
theorem fits_lower (Q : WStendhalPicture lam' v ν) (u : Equiv.Perm (Fin l)) {y : unitInterval}
    (hy : y = 0 ∨ y = 1) :
    ((Q.row y).rename u.symm 1).Fits fun s => Q.curve (Equiv.sumCongr u 1 s) y :=
  WStrandRow.Fits.rename (by simpa using Q.fits_row hy)

/-- The strands of the upper picture with the names of the lower one. -/
theorem fits_upper (P : WStendhalPicture lam u ν) (σ : Equiv.Perm (Fin (Multiset.card ν)))
    {y : unitInterval} (hy : y = 0 ∨ y = 1) :
    ((P.row y).rename 1 σ).Fits fun s => P.curve (Equiv.sumCongr 1 σ.symm s) y :=
  WStrandRow.Fits.rename (by simpa using P.fits_row hy)

section Joined

variable {σ : Equiv.Perm (Fin (Multiset.card ν))} (hl : ∀ a, P.label.1 a = Q.label.1 (σ a))
  (hj : ∀ s t, Q.curve (Sum.map u σ s) 1 < Q.curve (Sum.map u σ t) 1 ↔
    P.curve s 0 < P.curve t 0)

include hj in
/-- Where the strands are joined they are in the same order. -/
theorem lt_iff_of_joined (s t : Strand l ν) :
    Q.curve (Equiv.sumCongr u 1 s) 1 < Q.curve (Equiv.sumCongr u 1 t) 1 ↔
      P.curve (Equiv.sumCongr 1 σ.symm s) 0 < P.curve (Equiv.sumCongr 1 σ.symm t) 0 := by
  have h (s : Strand l ν) : Equiv.sumCongr u 1 s =
      Sum.map u σ (Equiv.sumCongr 1 σ.symm s) := by
    rcases s with m | a <;> simp
  rw [h, h, hj]

include hj in
/-- The strands that are joined stand in the same row. -/
theorem row_eq_of_joined : (Q.row 1).rename u.symm 1 = (P.row 0).rename 1 σ :=
  ((fits_lower Q u (Or.inr rfl)).congr (lt_iff_of_joined hj)).eq (fits_upper P σ (Or.inl rfl))

include hl hj in
/-- The crossings and dots of joined strands, and their stack. -/
theorem HasStack.joined (hP : P.HasStack E) (hQ : Q.HasStack E') :
    ∃ L, StendhalPicture.Lists (fun s => glue (Q.curve (Equiv.sumCongr u 1 s))
        (P.curve (Equiv.sumCongr 1 σ.symm s))) (glueDots Q.dots fun a => P.dots (σ.symm a)) L ∧
      WStrandRow.Run Q.label ((Q.row 0).rename u.symm 1) (L.map Prod.snd) (E ++ E')
        ((P.row 1).rename 1 σ) := by
  obtain ⟨L, hL, hr⟩ := hP
  obtain ⟨L', hL', hr'⟩ := hQ
  refine ⟨_, (hL'.rename u 1).glue (hL.rename 1 σ.symm) (Q.isGeneric.rename u 1)
    (P.isGeneric.rename 1 σ.symm) (lt_iff_of_joined hj), ?_⟩
  have h1 := hr'.rename (τ := u.symm) (σ := 1) (i := Q.label) fun _ => rfl
  have h2 := hr.rename (τ := 1) hl
  rw [row_eq_of_joined hj] at h1
  simp only [List.map_map] at h1 h2
  rw [List.map_append, List.map_map, List.map_map, List.map_map, List.map_map]
  exact h1.append h2

end Joined

/-- The positions of the strands at the bottom and at the top of a stack. -/
theorem glue_zero_one (f g : C(unitInterval, ℝ)) : glue f g 0 = f 0 ∧ glue f g 1 = g 1 := by
  have e0 : lower 0 = 0 := Subtype.ext (by show (0 : ℝ) / 3 = 0; norm_num)
  have e1 : upper 1 = 1 := Subtype.ext (by show ((1 : ℝ) + 2) / 3 = 1; norm_num)
  constructor
  · rw [← e0, StendhalPicture.glue_lower, e0]
  · rw [← e1, StendhalPicture.glue_upper, e1]

/-- The strands, the dots and the rows of a stack. -/
theorem IsStack.exists_joined (h : R.IsStack P Q) : ∃ σ : Equiv.Perm (Fin (Multiset.card ν)),
    (∀ a, P.label.1 a = Q.label.1 (σ a)) ∧
    (∀ s t, Q.curve (Sum.map u σ s) 1 < Q.curve (Sum.map u σ t) 1 ↔ P.curve s 0 < P.curve t 0) ∧
    (R.curve = fun s => glue (Q.curve (Equiv.sumCongr u 1 s))
      (P.curve (Equiv.sumCongr 1 σ.symm s))) ∧
    (R.dots = glueDots Q.dots fun a => P.dots (σ.symm a)) ∧
    R.row 0 = (Q.row 0).rename u.symm 1 ∧ R.row 1 = (P.row 1).rename 1 σ := by
  obtain ⟨-, -, σ, hl, hj, hc, hd⟩ := h
  have hc' : R.curve = fun s => glue (Q.curve (Equiv.sumCongr u 1 s))
      (P.curve (Equiv.sumCongr 1 σ.symm s)) := funext fun s => by
    have := hc (Equiv.sumCongr 1 σ.symm s)
    rcases s with m | a <;> simpa using this
  refine ⟨σ, hl, hj, hc', funext fun a => ?_, (R.fits_row (Or.inl rfl)).eq ?_,
    (R.fits_row (Or.inr rfl)).eq ?_⟩
  · simpa [glueDots] using hd (σ.symm a)
  · simp only [hc', (glue_zero_one _ _).1]
    exact fits_lower Q u (Or.inl rfl)
  · simp only [hc', (glue_zero_one _ _).2]
    exact fits_upper P σ (Or.inr rfl)

/-- The labels and the permutation of a stack. -/
theorem IsStack.perm_eq (h : R.IsStack P Q) : lam' = lam ∘ ⇑u⁻¹ ∧ w = v * u := by
  obtain ⟨σ, -, -, -, -, h0, -⟩ := h.exists_joined
  refine ⟨funext fun m => ?_, ?_⟩
  · exact (congrArg lam' (u.apply_symm_apply m)).symm.trans (h.1 _).symm
  · have h1 : w⁻¹ = u⁻¹ * v⁻¹ := by
      rw [← R.red_row_zero, h0, ← Q.red_row_zero]; rfl
    rw [← inv_inv w, h1, mul_inv_rev, inv_inv, inv_inv]

/-- The triples at the bottom, in the middle and at the top of a stack. -/
theorem IsStack.triple_eq (h : R.IsStack P Q) :
    (R.row 0).triple R.label = ((Q.row 0).triple Q.label : StendhalTriple lam₀ ν) ∧
      (Q.row 1).triple Q.label = ((P.row 0).triple P.label : StendhalTriple lam₀ ν) ∧
        (R.row 1).triple R.label = ((P.row 1).triple P.label : StendhalTriple lam₀ ν) := by
  obtain ⟨σ, hl, hj, -, -, h0, h1⟩ := h.exists_joined
  have e (r : WStrandRow l ν) : (r.rename 1 σ).triple Q.label =
      (r.triple P.label : StendhalTriple lam₀ ν) := StrandRow.triple_rename hl _
  refine ⟨?_, ?_, ?_⟩
  · rw [h.2.1, h0]; rfl
  · rw [← e, ← row_eq_of_joined hj]; rfl
  · rw [h.2.1, h1, e]

/-- **Reading a stack of pictures.** The pieces of the upper picture are on top of those of the
lower one. -/
theorem IsStack.hasStack (h : R.IsStack P Q) (hP : P.HasStack E) (hQ : Q.HasStack E') :
    R.HasStack (E ++ E') := by
  obtain ⟨σ, hl, hj, hc, hd, h0, h1⟩ := h.exists_joined
  obtain ⟨L, hL, hr⟩ := hP.joined hl hj hQ
  refine ⟨L, ?_, ?_⟩
  · unfold WeaklyReads
    rw [hc, hd]; exact hL
  · rw [h.2.1, h0, h1]; exact hr

/-- **Two pictures are put on top of each other** when the strands fit together and no two red
strands cross twice. -/
theorem exists_isStack (hlam : ∀ m, lam m = lam' (u m))
    (h : (Q.row 1).triple Q.label = ((P.row 0).triple P.label : StendhalTriple lam₀ ν))
    (hP : P.HasStack E) (hQ : Q.HasStack E') (hw : IsReducedFor w (E ++ E')) :
    ∃ R : WStendhalPicture lam w ν, R.IsStack P Q := by
  let σ := (Q.row 1).order
  have hl (a) : P.label.1 a = Q.label.1 (σ a) := by
    have := congrFun (congrArg (fun s => s.seq.1) h) a
    have h0 : P.label.1 ((P.row 0).order a) = P.label.1 a := by rw [P.order_row_zero]; rfl
    exact h0.symm.trans this.symm
  have hr : (Q.row 1).rename u.symm 1 = (P.row 0).rename 1 σ :=
    WStrandRow.eq_of_toStrandRow_eq (StrandRow.ext
      (by simp only [WStrandRow.rename, StrandRow.rename, P.order_row_zero]; rfl)
      (congrArg StendhalTriple.kappa h)) (by
        simp only [WStrandRow.rename, Q.red_row_one, P.red_row_zero]; rfl)
  have hi {l' : Fin l → I → ℕ} {x : Equiv.Perm (Fin l)} (T : WStendhalPicture l' x ν)
      {y : unitInterval} (hy : y = 0 ∨ y = 1) : Function.Injective fun s => T.curve s y :=
    fun s t h => by
      by_contra hst
      exact T.curve_ne hst hy h
  have hj (s t : Strand l ν) : Q.curve (Sum.map u σ s) 1 < Q.curve (Sum.map u σ t) 1 ↔
      P.curve s 0 < P.curve t 0 := by
    have := (fits_lower Q u (Or.inr rfl)).lt_iff_lt (hr ▸ fits_upper P σ (Or.inl rfl))
      ((hi Q (Or.inr rfl)).comp (Equiv.injective _)) ((hi P (Or.inl rfl)).comp (Equiv.injective _))
      (Equiv.sumCongr 1 σ s) (Equiv.sumCongr 1 σ t)
    have e (s : Strand l ν) : Equiv.sumCongr u (1 : Equiv.Perm (Fin (Multiset.card ν)))
        (Equiv.sumCongr (1 : Equiv.Perm (Fin l)) σ s) = Sum.map u σ s := by
      rcases s with m | a <;> rfl
    have e' (s : Strand l ν) : Equiv.sumCongr (1 : Equiv.Perm (Fin l)) σ.symm
        (Equiv.sumCongr (1 : Equiv.Perm (Fin l)) σ s) = s := by
      rcases s with m | a <;> simp
    simpa only [Function.comp_apply, e, e'] using this
  obtain ⟨L, hL, hrun⟩ := hP.joined hl hj hQ
  have hg := (Q.isGeneric.rename u 1).glue (P.isGeneric.rename 1 σ.symm) (lt_iff_of_joined hj)
  have hred : ((Q.row 0).rename u.symm 1).red = w⁻¹ := by
    have h1 := hrun.red_eq
    rw [hw.1, inv_inv] at h1
    refine eq_inv_of_mul_eq_one_left (h1.symm.trans ?_)
    simp only [WStrandRow.rename, P.red_row_one]; rfl
  have hvu (m) : w m = v (u m) := by
    have h1 : (u⁻¹ * v⁻¹ : Equiv.Perm (Fin l)) = w⁻¹ := by
      rw [← hred, WStrandRow.rename, Q.red_row_zero]; rfl
    rw [← inv_inv w, ← h1, mul_inv_rev, inv_inv, inv_inv, Equiv.Perm.mul_apply]
  let R : WStendhalPicture lam w ν :=
    { label := Q.label
      curve := fun s => glue (Q.curve (Equiv.sumCongr u 1 s)) (P.curve (Equiv.sumCongr 1 σ.symm s))
      dots := glueDots Q.dots fun a => P.dots (σ.symm a)
      red_lt_top := fun {m m'} hm => by
        rw [(glue_zero_one _ _).2, (glue_zero_one _ _).2]; exact P.red_lt_top hm
      red_lt_bottom := fun {m m'} hm => by
        rw [(glue_zero_one _ _).1, (glue_zero_one _ _).1]
        exact Q.red_lt_bottom (by rwa [hvu, hvu] at hm)
      red_once := fun {m m'} hm y hy y' hy' => eq_of_count_le_one
        (((hrun.isReducedFor_iff hred).1 hw).2 m m')
        ((hL.2.2 _ _).1 (Or.inl ⟨_, _, Sum.inl_injective.ne hm, hy, rfl⟩))
        ((hL.2.2 _ _).1 (Or.inl ⟨_, _, Sum.inl_injective.ne hm, hy', rfl⟩))
      black_lt := fun {a b} hab => by
        rw [(glue_zero_one _ _).1, (glue_zero_one _ _).1]; exact Q.black_lt hab
      crosses := hg.crosses
      eq_or_eq := hg.eq_or_eq
      dot_free := hg.dot_free }
  refine ⟨R, hlam, rfl, σ, hl, hj, fun s => ?_, fun a => ?_⟩
  · rcases s with m | a
    · rfl
    · exact congrArg (fun b => glue _ (P.curve (Sum.inr b))) (σ.symm_apply_apply a)
  · exact congrArg (fun b => _ ∪ (P.dots b).image upper) (σ.symm_apply_apply a)

end WStendhalPicture

/-- The pieces of a Stendhal diagram are pieces of a `w`-Stendhal diagram. -/
theorem StrandRow.Run.map_inl {i : Seq ν} {r r' : StrandRow l ν} {M : List (Sym2 (Strand l ν))}
    {E : List (StendhalDiagram.Piece lam ν)} (h : StrandRow.Run i r M E r') :
    WStrandRow.Run i ⟨r, 1⟩ M (E.map Sum.inl) ⟨r', 1⟩ := by
  induction h with
  | nil r => exact .nil _
  | @cons r r' r'' e p M E h _ ih =>
    have h' := WStrandRow.Draws.inl 1 h
    have e' : (Sum.map (1 : Equiv.Perm (Fin l)) id : Strand l ν → Strand l ν) = id :=
      funext fun s => by rcases s with m | a <;> rfl
    rw [e', Sym2.map_id] at h'
    rw [List.map_append]
    exact .cons h' ih

namespace StendhalPicture

/-- A Stendhal diagram, in which no two red strands cross, as a `w`-Stendhal diagram for `w = 1`. -/
def toWPicture (S : StendhalPicture lam ν) : WStendhalPicture lam 1 ν where
  label := S.label
  curve := S.curve
  dots := S.dots
  red_lt_top h := S.red_lt h 1
  red_lt_bottom h := S.red_lt h 0
  red_once {m m'} h y hy := by
    rcases lt_or_gt_of_ne h with h | h
    exacts [((S.red_lt h y).ne hy).elim, ((S.red_lt h y).ne' hy).elim]
  black_lt := S.black_lt
  crosses := S.crosses
  eq_or_eq := S.eq_or_eq
  dot_free := S.dot_free

theorem row_toWPicture (S : StendhalPicture lam ν) {y : unitInterval} (hy : y = 0 ∨ y = 1) :
    S.toWPicture.row y = ⟨S.row y, 1⟩ := by
  refine (S.toWPicture.fits_row hy).eq ⟨?_, fun m m' h => S.red_lt h y⟩
  have e' : (Sum.map (1 : Equiv.Perm (Fin l)) id : Strand l ν → Strand l ν) = id :=
    funext fun s => by rcases s with m | a <;> rfl
  simp only [e']
  exact StendhalPicture.fits_row fun _ _ h => S.toWPicture.curve_ne h hy

end StendhalPicture

end KLR
