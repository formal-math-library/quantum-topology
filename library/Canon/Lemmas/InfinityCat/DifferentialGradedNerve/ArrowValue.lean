import Canon.Lemmas.InfinityCat.DifferentialGradedNerve.UnderVertexSubtraction

/-!
# The value of an arrow out of an object on its whole chain

An arrow out of `a` of dimension `d` in a full simplicial subset of a differential graded nerve
has a value of degree `d` on the chain through all its vertices.  Over a simplex whose values of
positive degree vanish the differential of that value is the alternating sum of the values of its
faces, the last one followed by the last edge.  The arrow is determined by its projection, its
faces and the value, and the value is arbitrary subject to that equation.

## Main definitions and results

* `InfinityCat.DGNerve.Simplex.arrowValue`, `InfinityCat.DGNerve.Simplex.d_arrowValue`.
* `InfinityCat.DGNerve.Simplex.arrow_ext`.
-/

universe w v u

open CategoryTheory Simplicial Opposite SSet

noncomputable section

namespace InfinityCat.DGNerve.Simplex

open EnrichedDGCategory

variable {k : Type w} [CommRing k] {C : Type u} [EnrichedDGCategory.{v} k C]

/-- All vertices strictly between the first and the last one. -/
def fullChain (d : ℕ) : Fin d → Fin (d + 2) :=
  fun t => t.castSucc.succ

/-- The chain through all vertices is strictly increasing. -/
theorem isStrictChain_fullChain (d : ℕ) :
    IsStrictChain (0 : Fin (d + 2)) (Fin.last (d + 1)) (fullChain d) :=
  ⟨Fin.last_pos, fun _ _ h => Fin.succ_lt_succ_iff.2 (Fin.castSucc_lt_castSucc_iff.2 h),
    fun _ => Fin.succ_pos _, fun t => by
      rw [fullChain, Fin.lt_def, Fin.val_succ, Fin.val_castSucc, Fin.val_last]
      omega⟩

/-- The only strictly increasing chain with as many interior entries as there are vertices
strictly between the first and the last is that one. -/
theorem eq_fullChain {d : ℕ} {i j : Fin (d + 2)} {c : Fin d → Fin (d + 2)}
    (h : IsStrictChain i j c) : i = 0 ∧ j = Fin.last (d + 1) ∧ c = fullChain d := by
  obtain _ | N := d
  · obtain ⟨hij⟩ := h
    refine ⟨Fin.ext ?_, Fin.ext ?_, funext fun t => t.elim0⟩ <;>
    · simp only [Fin.lt_def] at hij
      simp only [Fin.val_zero, Fin.val_last]
      omega
  · exact eq_innerVertices_of_isStrictChain h

/-- The values on equal chains are equal. -/
theorem valueAt_congr {N : ℕ} (x : Simplex k C N) {m : ℕ} {i i' j j' : Fin (N + 1)} {U V : C}
    (hi : x.obj i = U) (hj : x.obj j = V) {c c' : Fin m → Fin (N + 1)} (ei : i = i') (ej : j = j')
    (ec : c = c') : x.valueAt m hi hj c =
      x.valueAt m (show x.obj i' = U from ei ▸ hi) (show x.obj j' = V from ej ▸ hj) c' := by
  subst ei ej ec; rfl

/-- The equation on the whole chain of a simplex whose values of positive degree away from the
first vertex vanish. -/
theorem d_valueAt_fullChain {N : ℕ} (s : Simplex k C (N + 2)) {U V W : C} (hU : s.obj 0 = U)
    (hV : s.obj (Fin.last (N + 2)) = V) (hW : s.obj (fullChain (N + 1) (Fin.last N)) = W)
    (htail : ∀ m i j c h, i ≠ 0 → s.f (m + 1) i j c h = 0) :
    ((hom (k := k) U V).d ((N + 1 : ℕ) : ℤ) (N : ℤ)).hom
        (s.valueAt (N + 1) hU hV (fullChain (N + 1))) =
      (∑ t : Fin (N + 1), ((N + 1 - t : ℕ) : ℤ).negOnePow •
          s.valueAt N hU hV (fullChain (N + 1) ∘ t.succAbove)) +
        comp (k := k) ((0 : ℕ) : ℤ) (N : ℤ) (N : ℤ) (by omega) (s.valueAt 0 hW hV Fin.elim0)
          (s.valueAt N hU hW (fullChain (N + 1) ∘ Fin.castSucc)) := by
  subst hU hV hW
  have hc := (isStrictChain_fullChain (N + 1)).isChain
  refine (s.boundaryEq_rawValue hc).trans ?_
  rw [rhs]
  simp only [smul_sub, Finset.sum_sub_distrib]
  show _ - _ = _
  rw [sub_eq_add_neg]
  refine congrArg (_ + ·) ?_
  have key : ∀ (p q : ℕ) (h : p + q = N) (v : Fin (N + 3)) (up : Fin p → Fin (N + 3))
      (lo : Fin q → Fin (N + 3)), IsChain v (Fin.last (N + 2)) up → v ≠ 0 → 1 ≤ p →
        two s.rawValue h 0 v (Fin.last (N + 2)) up lo = 0 := by
    rintro (_ | p) q h v up lo hu hv hp
    · omega
    · rw [two, rawValue_eq s hu, htail p v _ up hu hv]
      exact LinearMap.map_zero₂ _ _
  rw [Finset.sum_eq_single (Fin.last N)]
  · rw [show ((N + 1 - (Fin.last N : ℕ) : ℕ) : ℤ) = 1 by simp, Int.negOnePow_one, Units.neg_smul,
      one_smul, neg_neg]
    exact two_congr (g := s.rawValue) _ (show 0 + N = N by omega) (by simp) rfl
      (fun r => absurd r.isLt (by simp)) (fun r => rfl)
  · intro t _ ht
    refine (congrArg _ (key _ _ _ _ _ _ (hc.upper t) (Fin.succ_ne_zero _) ?_)).trans (smul_zero _)
    have : (t : ℕ) ≠ N := fun e => ht (Fin.ext (by simpa using e))
    omega
  · exact fun h => absurd (Finset.mem_univ _) h

variable {P : Set ((dgNerve k C) _⦋0⦌)}
  (a : (fullSubcomplex (dgNerve k C) P : SSet.{max u v}) _⦋0⦌) {d : ℕ}

/-- The value of an arrow out of `a` on its whole chain. -/
def arrowValue (x : (underVertex a) _⦋d⦌) {V : C}
    (hV : (under x.1).obj (Fin.last (d + 1)) = V) :
    (hom (k := k) ((under a).obj 0) V).X (d : ℤ) :=
  (under x.1).valueAt d (obj_zero a x) hV (fullChain d)

/-- Equal arrows have equal values. -/
theorem arrowValue_congr {x y : (underVertex a) _⦋d⦌} (e : x = y) {V : C}
    (hV : (under x.1).obj (Fin.last (d + 1)) = V) :
    arrowValue a x hV =
      arrowValue a y (show (under y.1).obj (Fin.last (d + 1)) = V from e ▸ hV) := by
  subst e; rfl

/-- The value of a restriction is a value. -/
theorem arrowValue_map {d' : ℕ} (x : (underVertex a) _⦋d'⦌) (g : ⦋d⦌ ⟶ ⦋d'⦌) {V : C}
    (hV : (under ((underVertex a).map g.op x).1).obj (Fin.last (d + 1)) = V) :
    arrowValue a ((underVertex a).map g.op x) hV =
      (under x.1).valueAt d (i := 0) (j := (underVertex.cons g).toOrderHom (Fin.last (d + 1)))
        (obj_zero a x) hV ((underVertex.cons g).toOrderHom ∘ fullChain d) :=
  valueAt_map (under x.1) (underVertex.cons g).toOrderHom _ _
    (isStrictChain_fullChain d).isChain

/-- The value of zero is zero. -/
theorem arrowValue_zeroArrow
    (τ : (fullSubcomplex (dgNerve k C) P : SSet.{max u v}) _⦋d⦌) {V : C}
    (hV : (under (zeroArrow a τ).1).obj (Fin.last (d + 1)) = V) :
    arrowValue a (zeroArrow a τ) hV = 0 := by
  subst hV
  refine eq_of_heq ((valueAt_heq _ _ _ _).trans
    ((heq_of_eq (rawValue_eq _ (isStrictChain_fullChain d).isChain)).trans ?_))
  show HEq (consValue ((under a).obj 0) (under τ) d 0 (Fin.last d).succ (fullChain d)) _
  exact zero_heq rfl rfl rfl

/-- The value of a difference is the difference of the values. -/
theorem arrowValue_subArrow (x y : (underVertex a) _⦋d⦌)
    (h : (underVertex.forget a).app _ x = (underVertex.forget a).app _ y) {V : C}
    (hV : (under x.1).obj (Fin.last (d + 1)) = V) :
    arrowValue a (subArrow a x y h) hV = arrowValue a x hV -
      arrowValue a y ((congrFun (obj_eq a x y h) _).trans hV) := by
  subst hV
  have hc := (isStrictChain_fullChain d).isChain
  refine eq_of_heq ((valueAt_heq _ _ _ _).trans
    ((heq_of_eq (rawValue_eq _ hc)).trans ?_))
  have e := firstSub_f_first (under x.1) (under y.1) (obj_eq a x y h) (tail_eq a x y h) hc
    Fin.last_pos.ne'
  refine (heq_of_eq e).trans ?_
  refine sub_heq (obj_zero a x) rfl ?_ ?_
  · exact (heq_of_eq (rawValue_eq _ hc).symm).trans (valueAt_heq _ _ _ _).symm
  · exact (castObj_f_heq _ _ (obj_eq a x y h) hc).trans
      ((heq_of_eq (rawValue_eq _ hc).symm).trans (valueAt_heq _ _ _ _).symm)

/-- The differential of the value of an arrow whose projection has no values of positive
degree. -/
theorem d_arrowValue {N : ℕ} (x : (underVertex a) _⦋N + 1⦌)
    (hhigh : ∀ m i j c h, (under ((underVertex.forget a).app _ x)).f (m + 1) i j c h = 0)
    {V W : C} (hV : (under x.1).obj (Fin.last (N + 2)) = V)
    (hW : (under x.1).obj (fullChain (N + 1) (Fin.last N)) = W)
    (hVl : (under ((underVertex a).δ (Fin.last (N + 1)) x).1).obj (Fin.last (N + 1)) = W)
    (hVt : ∀ t : Fin (N + 1),
      (under ((underVertex a).δ t.castSucc x).1).obj (Fin.last (N + 1)) = V) :
    ((hom (k := k) ((under a).obj 0) V).d ((N + 1 : ℕ) : ℤ) (N : ℤ)).hom (arrowValue a x hV) =
      (∑ t : Fin (N + 1), ((N + 1 - t : ℕ) : ℤ).negOnePow •
          arrowValue a ((underVertex a).δ t.castSucc x) (hVt t)) +
        comp (k := k) ((0 : ℕ) : ℤ) (N : ℤ) (N : ℤ) (by omega)
          ((under x.1).valueAt 0 hW hV Fin.elim0)
          (arrowValue a ((underVertex a).δ (Fin.last (N + 1)) x) hVl) := by
  have htail : ∀ m i j c h, i ≠ 0 → (under x.1).f (m + 1) i j c h = 0 := by
    intro m i j c h hi
    obtain ⟨i, rfl⟩ := i.eq_succ_of_ne_zero hi
    obtain ⟨j, rfl⟩ := j.eq_succ_of_ne_zero
      (Fin.pos_iff_ne_zero.1 ((Fin.succ_pos i).trans_le h.le))
    have hc := succ_dropFirst h
    obtain ⟨e, rfl⟩ : ∃ e, c = Fin.succ ∘ e := ⟨dropFirst ∘ c, funext fun t => (hc t).symm⟩
    exact hhigh m i j e ⟨Fin.succ_le_succ_iff.1 h.le,
      fun s t hst => Fin.succ_le_succ_iff.1 (h.mono hst),
      fun t => Fin.succ_le_succ_iff.1 (h.left_le t),
      fun t => Fin.succ_le_succ_iff.1 (h.le_right t)⟩
  refine (d_valueAt_fullChain (under x.1) (obj_zero a x) hV hW htail).trans ?_
  have hcons : ∀ (t : Fin (N + 2)) (i : Fin (N + 2)),
      (underVertex.cons (SimplexCategory.δ t)).toOrderHom i = t.succ.succAbove i := fun t i => by
    rw [underVertex.cons_δ]; rfl
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun t _ => congrArg _ ?_) (congrArg _ ?_)
  · refine ((arrowValue_map a x (SimplexCategory.δ t.castSucc) (hVt t)).trans ?_).symm
    refine valueAt_congr _ _ _ rfl ?_ (funext fun r => ?_)
    · rw [hcons]
      exact Fin.succ_succAbove_succ _ (Fin.last N) |>.trans (by simp)
    · rw [Function.comp_apply, hcons]
      refine (Fin.succ_succAbove_succ _ r.castSucc).trans ?_
      rw [Function.comp_apply, fullChain, Fin.castSucc_succAbove_castSucc]
  · refine ((arrowValue_map a x (SimplexCategory.δ (Fin.last (N + 1))) hVl).trans ?_).symm
    refine valueAt_congr _ _ _ rfl ?_ (funext fun r => ?_)
    · rw [hcons]
      exact (Fin.succ_succAbove_succ _ (Fin.last N)).trans (by simp [fullChain])
    · rw [Function.comp_apply, hcons]
      exact (Fin.succ_succAbove_succ _ r.castSucc).trans (by simp [fullChain])

/-- Arrows out of `a` with the same projection, the same faces and the same value are equal. -/
theorem arrow_ext {x y : (underVertex a) _⦋d⦌}
    (hπ : (underVertex.forget a).app _ x = (underVertex.forget a).app _ y)
    (hf : ∀ {N : ℕ} (e : d = N + 1) (l : Fin (N + 2)),
      (underVertex a).map ((SimplexCategory.δ l) ≫ eqToHom (by rw [e])).op x =
        (underVertex a).map ((SimplexCategory.δ l) ≫ eqToHom (by rw [e])).op y)
    {V : C} (hV : (under x.1).obj (Fin.last (d + 1)) = V)
    (hv : arrowValue a x hV =
      arrowValue a y ((congrFun (obj_eq a x y hπ) _).trans hV)) : x = y := by
  subst hV
  have hobj := (obj_eq a x y hπ).symm
  refine Subtype.ext (Subtype.ext (ext_of_forall hobj fun m i j c h => ?_))
  by_cases hi : i = 0
  swap
  · exact f_eq_of_map_succAbove 0 (tail_eq a x y hπ) h hi
      (fun e => hi (le_antisymm (e ▸ h.le) (Fin.zero_le i)))
      fun t e => hi (le_antisymm (e ▸ h.left_le t) (Fin.zero_le i))
  subst hi
  by_cases hs : IsStrictChain 0 j c
  swap
  · cases m with
    | zero =>
      obtain rfl : j = 0 := by
        by_contra hj
        exact hs ⟨Fin.pos_of_ne_zero hj, fun a => a.elim0, fun a => a.elim0, fun a => a.elim0⟩
      rw [(under x.1).f_self, (under y.1).f_self, congrFun hobj 0]
    | succ m =>
      exact ((heq_of_eq ((under x.1).f_eq_zero m 0 j c h hs)).trans
        (zero_heq (congrFun hobj 0) (congrFun hobj j) rfl)).trans
          (heq_of_eq ((under y.1).f_eq_zero m 0 j c h hs).symm)
  by_cases hfull : ∀ p : Fin (d + 2), p ≠ 0 → p = j ∨ ∃ t, c t = p
  · have hm : m = d := by
      have h₁ := Fintype.card_le_of_injective
        (fun t => (⟨c t - 1, by
          have := (hs.lt_right t).trans_le (Fin.le_last j)
          simp only [Fin.lt_def, Fin.val_last] at this
          have : (0 : ℕ) < c t := hs.left_lt t
          omega⟩ : Fin d)) fun s t hst => by
          have ha : (0 : ℕ) < c s := hs.left_lt s
          have hb : (0 : ℕ) < c t := hs.left_lt t
          refine hs.strictMono.injective (Fin.ext ?_)
          simp only [Fin.mk.injEq] at hst
          omega
      have hj : j = Fin.last (d + 1) := by
        rcases hfull (Fin.last _) Fin.last_pos.ne' with e | ⟨t, e⟩
        · exact e.symm
        · exact absurd (e ▸ (hs.lt_right t).trans_le (Fin.le_last j)) (lt_irrefl _)
      have h₂ : d ≤ m := by
        have hsur : ∀ r : Fin d, ∃ t, c t = fullChain d r := fun r => by
          rcases hfull (fullChain d r) (Fin.succ_ne_zero _) with e | e
          · exact absurd (e.trans hj) ((isStrictChain_fullChain d).lt_right r).ne
          · exact e
        choose g hg using hsur
        simpa using Fintype.card_le_of_injective g fun r r' e =>
          (isStrictChain_fullChain d).strictMono.injective
            (((hg r).symm.trans (congrArg c e)).trans (hg r'))
      simp only [Fintype.card_fin] at h₁
      omega
    subst hm
    obtain ⟨-, rfl, rfl⟩ := eq_fullChain hs
    exact (heq_of_eq (rawValue_eq _ h).symm).trans ((valueAt_heq _ (obj_zero a x) rfl _).symm.trans
      ((heq_of_eq hv).trans ((valueAt_heq _ _ _ _).trans (heq_of_eq (rawValue_eq _ h)))))
  · simp only [not_forall, not_or, not_exists] at hfull
    obtain ⟨p, hp, hpj, hpc⟩ := hfull
    obtain _ | N := d
    · exact absurd (Fin.ext (by
        have := hs.lt
        simp only [Fin.lt_def, Fin.val_zero] at this
        have := p.isLt
        have := j.isLt
        have : (p : ℕ) ≠ 0 := fun e => hp (Fin.ext e)
        omega)) hpj
    obtain ⟨l, rfl⟩ := p.eq_succ_of_ne_zero hp
    have e := congrArg (fun s => under s.1) (hf rfl l)
    refine f_eq_of_map_succAbove l.succ ?_ h hp.symm (Ne.symm hpj) hpc
    have hα : (Fin.succAboveOrderEmb l.succ).toOrderHom =
        (underVertex.cons (SimplexCategory.δ l ≫ 𝟙 ⦋N + 1⦌)).toOrderHom := by
      rw [Category.comp_id, underVertex.cons_δ]
      rfl
    rw [hα]
    exact e

end InfinityCat.DGNerve.Simplex
