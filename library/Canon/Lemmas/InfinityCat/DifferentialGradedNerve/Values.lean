import Canon.Lemmas.InfinityCat.DifferentialGradedNerve.Glue

/-!
# Values of simplices between named objects

The value of a simplex on a chain read as a morphism between given objects equal to its vertices,
families of values compared along a map of indices, and the identity satisfied by a cycle
condition split at a vertex.

## Main definitions and results

* `InfinityCat.DGNerve.Simplex.valueAt`: the value between given objects.
* `InfinityCat.DGNerve.boundaryEq_pullback`: the equations along a map of indices.
* `InfinityCat.DGNerve.comp_d_eq_zero`, `InfinityCat.DGNerve.comp_d_sub_rhs_eq_zero`: what the
  equations on a split tuple and its lower part say of the upper part.
-/

universe w v u

open CategoryTheory

noncomputable section

namespace InfinityCat.DGNerve

open EnrichedDGCategory

variable {k : Type w} [CommRing k] {C : Type u} [EnrichedDGCategory.{v} k C] {N M : ℕ}

/-- Composites of corresponding morphisms correspond. -/
theorem comp_heq {U U' W W' V V' : C} (hU : U = U') (hW : W = W') (hV : V = V')
    {p p' q q' n n' : ℤ} (hp : p = p') (hq : q = q') (h : p + q = n) (h' : p' + q' = n')
    {u : (hom (k := k) W V).X p} {u' : (hom (k := k) W' V').X p'}
    {l : (hom (k := k) U W).X q} {l' : (hom (k := k) U' W').X q'} (hu : HEq u u')
    (hl : HEq l l') : HEq (comp (k := k) p q n h u l) (comp (k := k) p' q' n' h' u' l') := by
  subst hU hW hV hp hq h h'
  obtain rfl := eq_of_heq hu
  obtain rfl := eq_of_heq hl
  rfl

/-- The zero morphisms between equal objects in equal degrees correspond. -/
theorem zero_heq {U U' V V' : C} (hU : U = U') (hV : V = V') {p p' : ℤ} (hp : p = p') :
    HEq (0 : (hom (k := k) U V).X p) (0 : (hom (k := k) U' V').X p') := by
  subst hU hV hp; rfl

namespace Simplex

/-- The value on a tuple, between given objects equal to its end vertices. -/
def valueAt (x : Simplex k C N) (m : ℕ) {i j : Fin (N + 1)} {U V : C} (hi : x.obj i = U)
    (hj : x.obj j = V) (c : Fin m → Fin (N + 1)) : (hom (k := k) U V).X (m : ℤ) :=
  cast (congrArg₂ (fun a b => ((hom (k := k) a b).X (m : ℤ) : Type v)) hi hj)
    (x.rawValue m i j c)

/-- The value between given objects is the value. -/
theorem valueAt_heq (x : Simplex k C N) {m : ℕ} {i j : Fin (N + 1)} {U V : C} (hi : x.obj i = U)
    (hj : x.obj j = V) (c : Fin m → Fin (N + 1)) :
    HEq (x.valueAt m hi hj c) (x.rawValue m i j c) :=
  cast_heq _ _

/-- Equal simplices have the same values on equal tuples. -/
theorem rawValue_heq {x y : Simplex k C N} (e : x = y) {m m' : ℕ} (hm : m = m')
    {i i' j j' : Fin (N + 1)} (hi : i = i') (hj : j = j') {c : Fin m → Fin (N + 1)}
    {c' : Fin m' → Fin (N + 1)} (hc : ∀ t, c t = c' (Fin.cast hm t)) :
    HEq (x.rawValue m i j c) (y.rawValue m' i' j' c') := by
  subst e hm hi hj
  obtain rfl : c = c' := funext hc
  rfl

/-- The values of a restriction on increasing tuples. -/
theorem rawValue_map (x : Simplex k C N) (α : Fin (M + 1) →o Fin (N + 1)) {m : ℕ}
    {i j : Fin (M + 1)} {c : Fin m → Fin (M + 1)} (h : IsChain i j c) :
    (x.map α).rawValue m i j c = x.rawValue m (α i) (α j) (α ∘ c) :=
  ((x.map α).rawValue_eq h).trans (x.rawValue_eq (h.map α)).symm

/-- The values of a restriction between given objects. -/
theorem valueAt_map (x : Simplex k C N) (α : Fin (M + 1) →o Fin (N + 1)) {m : ℕ}
    {i j : Fin (M + 1)} {U V : C} (hi : (x.map α).obj i = U) (hj : (x.map α).obj j = V)
    {c : Fin m → Fin (M + 1)} (h : IsChain i j c) :
    (x.map α).valueAt m hi hj c = x.valueAt m (i := α i) (j := α j) hi hj (α ∘ c) :=
  congrArg (cast _) (rawValue_map x α h)

/-- The value on a tuple with a repetition is zero. -/
theorem valueAt_eq_zero (x : Simplex k C N) {m : ℕ} {i j : Fin (N + 1)} {U V : C}
    (hi : x.obj i = U) (hj : x.obj j = V) {c : Fin m → Fin (N + 1)} (hm : i ≠ j ∨ m ≠ 0)
    (hs : ¬ IsStrictChain i j c) : x.valueAt m hi hj c = 0 := by
  subst hi hj
  show x.rawValue m i j c = 0
  by_cases h : IsChain i j c
  · rw [rawValue_eq x h]
    obtain _ | m := m
    · refine absurd ⟨lt_of_le_of_ne h.le (hm.resolve_right (not_not.2 rfl)), fun a => a.elim0,
        fun a => a.elim0, fun a => a.elim0⟩ hs
    · exact x.f_eq_zero m i j c h hs
  · exact dif_neg h

/-- The values of a simplex satisfy the equations. -/
theorem boundaryEq_rawValue (x : Simplex k C N) {m : ℕ} {i j : Fin (N + 1)}
    {c : Fin m → Fin (N + 1)} (h : IsChain i j c) : BoundaryEq x.rawValue m i j c := by
  cases m with
  | zero => exact (congrArg _ (x.rawValue_eq h)).trans (x.d_f_zero' i j c h)
  | succ m =>
    refine ((congrArg _ (x.rawValue_eq h)).trans (x.d_f_succ' m i j c h)).trans ?_
    exact Finset.sum_congr rfl fun t _ => congrArg _ (congrArg₂ (· - ·)
      (x.rawValue_eq (h.delete t)).symm (congrArg₂ (fun u l => comp (k := k) ((m - t : ℕ) : ℤ)
        ((t : ℕ) : ℤ) (m : ℤ) (by omega) u l) (x.rawValue_eq (h.upper t))
          (x.rawValue_eq (h.lower t))).symm)

end Simplex

section Pullback

variable {X : Fin (N + 1) → C} {Y : Fin (M + 1) → C}
  {g : ∀ (m : ℕ) (i j : Fin (N + 1)), (Fin m → Fin (N + 1)) →
    (hom (k := k) (X i) (X j)).X (m : ℤ)}
  {f : ∀ (m : ℕ) (i j : Fin (M + 1)), (Fin m → Fin (M + 1)) →
    (hom (k := k) (Y i) (Y j)).X (m : ℤ)}
  (α : Fin (M + 1) → Fin (N + 1)) (hobj : ∀ a, Y a = X (α a)) {S : Fin (M + 1) → Prop}
  (hval : ∀ (m : ℕ) (i j : Fin (M + 1)) (c : Fin m → Fin (M + 1)), IsChain i j c → S j →
    HEq (g m (α i) (α j) (α ∘ c)) (f m i j c))
include hobj hval

/-- The prescriptions of corresponding families correspond. -/
theorem rhs_pullback {m : ℕ} {i j : Fin (M + 1)} {c : Fin (m + 1) → Fin (M + 1)}
    (h : IsChain i j c) (hS : S j) (hS' : ∀ t, S (c t)) :
    HEq (rhs g m (α i) (α j) (α ∘ c)) (rhs f m i j c) := by
  obtain rfl : Y = fun a => X (α a) := funext hobj
  refine heq_of_eq (Finset.sum_congr rfl fun t _ => congrArg _ (congrArg₂ (· - ·)
    (eq_of_heq (hval _ _ _ _ (h.delete t) hS)) ?_))
  exact congrArg₂ (fun u l => comp (k := k) ((m - t : ℕ) : ℤ) ((t : ℕ) : ℤ) (m : ℤ) (by omega) u l)
    (eq_of_heq (hval _ _ _ _ (h.upper t) hS)) (eq_of_heq (hval _ _ _ _ (h.lower t) (hS' t)))

/-- The equations for corresponding families correspond. -/
theorem boundaryEq_pullback {m : ℕ} {i j : Fin (M + 1)} {c : Fin m → Fin (M + 1)}
    (h : IsChain i j c) (hS : S j) (hS' : ∀ t, S (c t)) :
    BoundaryEq g m (α i) (α j) (α ∘ c) ↔ BoundaryEq f m i j c := by
  have hr := fun m' i' j' c' h' hj' hc' =>
    rhs_pullback (g := g) (f := f) α hobj (S := S) hval (m := m') (i := i') (j := j') (c := c')
      h' hj' hc'
  obtain rfl : Y = fun a => X (α a) := funext hobj
  have e := eq_of_heq (hval m i j c h hS)
  cases m with
  | zero => simp only [BoundaryEq, e]
  | succ m => simp only [BoundaryEq, e, eq_of_heq (hr m i j c h hS hS')]

end Pullback

/-- A tuple made of two parts. -/
def splitChain {α : Type*} {m b L : ℕ} (h : m + b = L) (l : Fin b → α) (u : Fin m → α) :
    Fin L → α :=
  fun t => if ht : (t : ℕ) < b then l ⟨t, ht⟩ else u ⟨t - b, by omega⟩

/-- Composition with a tuple made of two parts. -/
theorem comp_splitChain {α β : Type*} {m b L : ℕ} (h : m + b = L) (φ : α → β) (l : Fin b → α)
    (u : Fin m → α) : φ ∘ splitChain h l u = splitChain h (φ ∘ l) (φ ∘ u) :=
  funext fun _ => apply_dite φ _ _ _

/-- Two strictly increasing parts on the two sides of a vertex make a strictly increasing tuple. -/
theorem isStrictChain_splitChain {m b L : ℕ} (h : m + b = L) {i P j : Fin (N + 1)}
    {l : Fin b → Fin (N + 1)} {u : Fin m → Fin (N + 1)} (hl : IsStrictChain i P l)
    (hu : IsStrictChain P j u) : IsStrictChain i j (splitChain h l u) := by
  refine ⟨hl.lt.trans hu.lt, fun x y hxy => ?_, fun t => ?_, fun t => ?_⟩
  · have hxy' := Fin.lt_def.1 hxy
    unfold splitChain
    split_ifs with hx hy
    · exact hl.strictMono hxy'
    · exact (hl.lt_right _).trans (hu.left_lt _)
    · omega
    · exact hu.strictMono (Fin.mk_lt_mk.2 (by omega))
  · unfold splitChain
    split_ifs
    · exact hl.left_lt _
    · exact hl.lt.trans (hu.left_lt _)
  · unfold splitChain
    split_ifs
    · exact (hl.lt_right _).trans hu.lt
    · exact hu.lt_right _

/-- A tuple made of two parts is cut between them. -/
theorem isCut_splitChain {m b L : ℕ} (h : m + b = L) {i P j : Fin (N + 1)}
    {l : Fin b → Fin (N + 1)} {u : Fin m → Fin (N + 1)} (hl : IsStrictChain i P l)
    (hu : IsStrictChain P j u) : IsCut P (splitChain h l u) b :=
  ⟨by omega, fun t ht => by rw [splitChain, dif_pos ht]; exact hl.lt_right _,
    fun t ht => by rw [splitChain, dif_neg (by omega)]; exact hu.left_lt _⟩

variable {X : Fin (N + 1) → C}
  {g : ∀ (m : ℕ) (i j : Fin (N + 1)), (Fin m → Fin (N + 1)) →
    (hom (k := k) (X i) (X j)).X (m : ℤ)}

/-- The expansion depends only on the entries. -/
theorem twoExpansion_congr {p q p' q' L : ℕ} (h : p + q = L + 1) (h' : p' + q' = L + 1)
    (hp : p = p') {i v j : Fin (N + 1)} {u : Fin p → Fin (N + 1)} {u' : Fin p' → Fin (N + 1)}
    (hu : ∀ r : Fin p, u r = u' (Fin.cast hp r)) {l : Fin q → Fin (N + 1)}
    {l' : Fin q' → Fin (N + 1)} (hl : ∀ r : Fin q, l r = l' (Fin.cast (by omega) r)) :
    twoExpansion g h i v j u l = twoExpansion g h' i v j u' l' := by
  subst hp
  obtain rfl : q = q' := by omega
  obtain rfl : u = u' := funext hu
  obtain rfl : l = l' := funext hl
  rfl

variable {P : Fin (N + 1)} (hg : IsSplitAt g P) {i j : Fin (N + 1)} {b : ℕ}
  {l : Fin b → Fin (N + 1)} (hl : IsStrictChain i P l) (hle : BoundaryEq g b i P l)
include hg hl

/-- The value on a tuple made of two parts is the composite of their values. -/
theorem split_splitChain {m L : ℕ} (h : m + b = L) {u : Fin m → Fin (N + 1)}
    (hu : IsStrictChain P j u) : g L i j (splitChain h l u) = two g h i P j u l := by
  refine (hg.split hl.lt hu.lt (isStrictChain_splitChain h hl hu) (isCut_splitChain h hl hu)).trans
    (two_congr (g := g) _ _ (by omega) rfl (fun r => ?_) fun r => ?_)
  · simp only [cutUpper, splitChain]
    rw [dif_neg (by omega)]
    exact congrArg u (Fin.ext (Nat.add_sub_cancel_left b r))
  · simp only [cutLower, splitChain]
    rw [dif_pos r.isLt]
    rfl

/-- The prescription on a tuple made of two parts. -/
theorem rhs_splitChain {m L : ℕ} (h : m + b = L + 1) {u : Fin m → Fin (N + 1)}
    (hu : IsStrictChain P j u) :
    rhs g L i j (splitChain h l u) = twoExpansion g h i P j u l := by
  refine (rhs_crossing hg hl.lt hu.lt (isStrictChain_splitChain h hl hu)
    (isCut_splitChain h hl hu)).trans
    (twoExpansion_congr (g := g) _ _ (by omega) (fun r => ?_) fun r => ?_)
  · simp only [cutUpper, splitChain]
    rw [dif_neg (by omega)]
    exact congrArg u (Fin.ext (Nat.add_sub_cancel_left b r))
  · simp only [cutLower, splitChain]
    rw [dif_pos r.isLt]
    rfl

include hle

/-- If the equations hold on the lower part and on the whole of a split tuple whose upper part has
no interior entry, the differential of the upper value composes to zero with the lower one. -/
theorem comp_d_eq_zero {u : Fin 0 → Fin (N + 1)} (hu : IsStrictChain P j u)
    (hw : BoundaryEq g b i j (splitChain (zero_add b) l u)) :
    comp (k := k) (-1) (b : ℤ) ((b : ℤ) - 1) (by omega)
      (((hom (k := k) (X P) (X j)).d ((0 : ℕ) : ℤ) (-1)).hom (g 0 P j u)) (g b i P l) = 0 := by
  cases b with
  | zero =>
    have e := split_splitChain hg hl (zero_add 0) hu
    simp only [BoundaryEq, e, two] at hw hle
    rw [leibniz (k := k) _ _ _ (-1) (-1) _ _ (by norm_num) (by norm_num) (by norm_num), hle,
      map_zero, smul_zero, add_zero] at hw
    exact hw
  | succ b =>
    have e := split_splitChain hg hl (zero_add (b + 1)) hu
    simp only [BoundaryEq, e, two, rhs_splitChain hg hl (zero_add (b + 1)) hu,
      twoExpansion_zero_left] at hw hle
    rw [leibniz (k := k) _ _ _ (-1) (b : ℤ) _ _ (by norm_num) (by simp) (by simp), hle,
      show (((0 : ℕ) : ℤ)).negOnePow = 1 from rfl, one_smul, add_eq_right] at hw
    exact eq_of_heq ((comp_heq rfl rfl rfl rfl rfl _ _ HEq.rfl HEq.rfl).trans
      ((heq_of_eq hw).trans (zero_heq rfl rfl (by simp))))

/-- If the equations hold on the lower part and on the whole of a split tuple, the defect of the
equation on the upper part composes to zero with the lower value. -/
theorem comp_d_sub_rhs_eq_zero {m : ℕ} {u : Fin (m + 1) → Fin (N + 1)} (hu : IsStrictChain P j u)
    (hw : BoundaryEq g (m + b + 1) i j (splitChain (Nat.succ_add m b) l u)) :
    comp (k := k) (m : ℤ) (b : ℤ) ((m + b : ℕ) : ℤ) (by omega)
      (((hom (k := k) (X P) (X j)).d ((m + 1 : ℕ) : ℤ) (m : ℤ)).hom (g (m + 1) P j u) -
        rhs g m P j u) (g b i P l) = 0 := by
  simp only [BoundaryEq, split_splitChain hg hl (Nat.succ_add m b) hu, two,
    rhs_splitChain hg hl (Nat.succ_add m b) hu] at hw
  rw [map_sub, LinearMap.sub_apply, sub_eq_zero]
  cases b with
  | zero =>
    simp only [BoundaryEq] at hle
    rw [leibniz (k := k) _ _ _ (m : ℤ) (-1) _ _ (by simp) (by norm_num) (by simp), hle, map_zero,
      smul_zero] at hw
    exact (add_zero _).symm.trans (hw.trans (twoExpansion_zero_right _ _ _ _))
  | succ b =>
    simp only [BoundaryEq] at hle
    rw [leibniz (k := k) _ _ _ (m : ℤ) (b : ℤ) _ _ (by simp) (by simp) (by simp), hle,
      twoExpansion_succ] at hw
    exact add_right_cancel hw

end InfinityCat.DGNerve
