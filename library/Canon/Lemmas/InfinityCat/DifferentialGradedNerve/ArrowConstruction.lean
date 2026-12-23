import Canon.Lemmas.InfinityCat.DifferentialGradedNerve.ArrowValue

/-!
# Arrows out of an object with prescribed values

In a full simplicial subset of a differential graded nerve an arrow out of `a` over any simplex,
with zero faces, can be given any cycle as its value on the whole chain; and a face opposite the
first vertex of an arrow with all other faces zero can be given any boundary.

## Main results

* `InfinityCat.DGNerve.Simplex.exists_arrow_cycle`.
* `InfinityCat.DGNerve.Simplex.exists_arrow_boundary`.
-/

universe w v u

open CategoryTheory Simplicial Opposite SSet

noncomputable section

namespace InfinityCat.DGNerve.Simplex

open EnrichedDGCategory Horn

variable {k : Type w} [CommRing k] {C : Type u} [EnrichedDGCategory.{v} k C] {d : ℕ}

/-- A chain of `m` interior entries among `d + 2` vertices has at most `d` of them. -/
theorem _root_.InfinityCat.DGNerve.IsStrictChain.length_le {m : ℕ} {i j : Fin (d + 2)} {c : Fin m → Fin (d + 2)}
    (h : IsStrictChain i j c) : m ≤ d := by
  have := Fintype.card_le_of_injective
    (fun t => (⟨c t - 1, by
      have := (h.lt_right t).trans_le (Fin.le_last j)
      simp only [Fin.lt_def, Fin.val_last] at this
      have : (0 : ℕ) < c t := (Fin.zero_le i).trans_lt (h.left_lt t)
      omega⟩ : Fin d)) fun a b hab => by
      have ha : (0 : ℕ) < c a := (Fin.zero_le i).trans_lt (h.left_lt a)
      have hb : (0 : ℕ) < c b := (Fin.zero_le i).trans_lt (h.left_lt b)
      refine h.strictMono.injective (Fin.ext ?_)
      simp only [Fin.mk.injEq] at hab
      omega
  simpa using this

open Classical in
/-- The element `z` on the whole chain and zero on the others. -/
def topExtra {X : Fin (d + 2) → C}
    (z : (hom (k := k) (X 0) (X (Fin.last (d + 1)))).X (d : ℤ)) (m : ℕ) (i j : Fin (d + 2))
    (c : Fin m → Fin (d + 2)) : (hom (k := k) (X i) (X j)).X (m : ℤ) :=
  if h : m = d ∧ i = 0 ∧ j = Fin.last (d + 1) ∧ HEq c (fullChain d) then
    cast (by obtain ⟨rfl, rfl, rfl, -⟩ := h; rfl) z
  else 0

/-- A simplex changed by a cycle on its whole chain. -/
def addCycle (x : Simplex k C (d + 1))
    (z : (hom (k := k) (x.obj 0) (x.obj (Fin.last (d + 1)))).X (d : ℤ))
    (hz : ∀ p : ℤ, ((hom (k := k) (x.obj 0) (x.obj (Fin.last (d + 1)))).d (d : ℤ) p).hom z = 0) :
    Simplex k C (d + 1) where
  obj := x.obj
  f m i j c h := x.f m i j c h + topExtra (X := x.obj) z m i j c
  f_self i c h := by
    rw [topExtra, dif_neg fun e => Fin.last_pos.ne (e.2.1 ▸ e.2.2.1), add_zero]
    exact x.f_self i c h
  f_eq_zero m i j c h hn := by
    rw [x.f_eq_zero m i j c h hn, zero_add, topExtra, dif_neg]
    rintro ⟨rfl, rfl, rfl, e⟩
    obtain rfl := eq_of_heq e
    exact hn (isStrictChain_fullChain _)
  d_f_zero i j c h hs := by
    rw [map_add, x.d_f_zero i j c h hs, zero_add, topExtra]
    split_ifs with e
    · obtain ⟨rfl, rfl, rfl, -⟩ := e
      exact hz _
    · exact map_zero _
  d_f_succ m i j c h hs := by
    have hm : m < d := hs.length_le
    have key : ∀ (p : ℕ) (i' j' : Fin (d + 2)) (c' : Fin p → Fin (d + 2)), p ≠ d →
        topExtra (X := x.obj) z p i' j' c' = 0 := fun p i' j' c' hp => dif_neg fun e => hp e.1
    have e₁ : ((hom (k := k) (x.obj i) (x.obj j)).d ((m + 1 : ℕ) : ℤ) (m : ℤ)).hom
        (topExtra (X := x.obj) z (m + 1) i j c) = 0 := by
      rw [topExtra]
      split_ifs with e
      · obtain ⟨rfl, rfl, rfl, -⟩ := e
        exact hz _
      · exact map_zero _
    rw [map_add, e₁, add_zero, x.d_f_succ m i j c h hs]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [key m _ _ _ hm.ne, key (m - t) _ _ _ (by omega),
      key t _ _ _ (by have := t.isLt; omega), add_zero, add_zero, add_zero]

/-- Off the whole chain a change by a cycle changes nothing. -/
theorem map_addCycle {M : ℕ} (x : Simplex k C (d + 1))
    (z : (hom (k := k) (x.obj 0) (x.obj (Fin.last (d + 1)))).X (d : ℤ))
    (hz : ∀ p : ℤ, ((hom (k := k) (x.obj 0) (x.obj (Fin.last (d + 1)))).d (d : ℤ) p).hom z = 0)
    (α : Fin (M + 1) →o Fin (d + 2)) {p : Fin (d + 2)} (hp : ∀ r, α r ≠ p) :
    (addCycle x z hz).map α = x.map α := by
  refine ext_of_forall rfl fun m i j c h => heq_of_eq ?_
  show x.f m (α i) (α j) (α ∘ c) _ + topExtra (X := x.obj) z m (α i) (α j) (α ∘ c) =
    x.f m (α i) (α j) (α ∘ c) _
  rw [topExtra, dif_neg, add_zero]
  rintro ⟨rfl, h₂, h₃, e⟩
  by_cases h0 : p = 0
  · exact hp i (h₂.trans h0.symm)
  obtain ⟨q, rfl⟩ := p.eq_succ_of_ne_zero h0
  rcases q.eq_castSucc_or_eq_last with ⟨t, rfl⟩ | rfl
  · exact hp (c t) (congrFun (eq_of_heq e) t)
  · exact hp j h₃

/-- The value of the changed simplex on the whole chain. -/
theorem addCycle_f_top (x : Simplex k C (d + 1))
    (z : (hom (k := k) (x.obj 0) (x.obj (Fin.last (d + 1)))).X (d : ℤ))
    (hz : ∀ p : ℤ, ((hom (k := k) (x.obj 0) (x.obj (Fin.last (d + 1)))).d (d : ℤ) p).hom z = 0)
    (h : IsChain (0 : Fin (d + 2)) (Fin.last (d + 1)) (fullChain d))
    (hx : x.f d 0 (Fin.last (d + 1)) (fullChain d) h = 0) :
    (addCycle x z hz).f d 0 (Fin.last (d + 1)) (fullChain d) h = z := by
  refine (congrArg (· + topExtra (X := x.obj) z d 0 _ _) hx).trans ((zero_add _).trans ?_)
  rw [topExtra, dif_pos ⟨rfl, rfl, rfl, HEq.rfl⟩, cast_eq]

/-- A change on the whole chain changes nothing on the faces that omit another vertex than the
chosen one. -/
theorem map_addTop {N M : ℕ} (x : Simplex k C (N + 2)) (J : Fin (N + 1))
    (y : (hom (k := k) (x.obj 0) (x.obj (Fin.last (N + 2)))).X ((N + 1 : ℕ) : ℤ))
    (α : Fin (M + 1) →o Fin (N + 3)) {p : Fin (N + 3)} (hp : ∀ r, α r ≠ p)
    (hJ : p ≠ innerVertices N J) : (addTop x J y).map α = x.map α := by
  refine ext_of_forall rfl fun m i j c h => heq_of_eq ?_
  show x.f m (α i) (α j) (α ∘ c) _ + extra (X := x.obj) J y m (α i) (α j) (α ∘ c) =
    x.f m (α i) (α j) (α ∘ c) _
  by_cases h0 : p = 0
  · rw [extra_eq_zero_of_ends (Or.inl (h0 ▸ hp i)), add_zero]
  by_cases hl : p = Fin.last (N + 2)
  · rw [extra_eq_zero_of_ends (Or.inr (hl ▸ hp j)), add_zero]
  obtain ⟨t, rfl⟩ := exists_innerVertices p h0 hl
  rw [extra_eq_zero, add_zero]
  · rintro ⟨rfl, -, -, e⟩
    exact hp (c t) (congrFun (eq_of_heq e) t)
  · rintro ⟨rfl, -, -, e⟩
    obtain ⟨r, hr⟩ := Fin.exists_succAbove_eq (x := t) (y := J) (fun e' => hJ (by rw [e']))
    exact hp (c r) ((congrFun (eq_of_heq e) r).trans (congrArg (innerVertices m) hr))

/-- The value of the changed simplex on the chain that omits the chosen vertex. -/
theorem addTop_f_omit {N : ℕ} (x : Simplex k C (N + 2)) (J : Fin (N + 1))
    (y : (hom (k := k) (x.obj 0) (x.obj (Fin.last (N + 2)))).X ((N + 1 : ℕ) : ℤ))
    (h : IsChain (0 : Fin (N + 3)) (Fin.last (N + 2)) (innerVertices N ∘ J.succAbove))
    (hx : x.f N 0 (Fin.last (N + 2)) (innerVertices N ∘ J.succAbove) h = 0) :
    (addTop x J y).f N 0 (Fin.last (N + 2)) (innerVertices N ∘ J.succAbove) h =
      ((N + 1 - J : ℕ) : ℤ).negOnePow •
        ((hom (k := k) (x.obj 0) (x.obj (Fin.last (N + 2)))).d ((N + 1 : ℕ) : ℤ) (N : ℤ)).hom y := by
  exact (congrArg (· + extra (X := x.obj) J y N 0 _ _) hx).trans
    ((zero_add _).trans (extra_omit J y))

variable {P : Set ((dgNerve k C) _⦋0⦌)}
  (a : (fullSubcomplex (dgNerve k C) P : SSet.{max u v}) _⦋0⦌)

/-- An arrow out of `a` over `τ` with zero faces and a prescribed cycle as value. -/
theorem exists_arrow_cycle (τ : (fullSubcomplex (dgNerve k C) P : SSet.{max u v}) _⦋d⦌)
    (z : (hom (k := k) ((under a).obj 0) ((under τ).obj (Fin.last d))).X (d : ℤ))
    (hz : ∀ p : ℤ,
      ((hom (k := k) ((under a).obj 0) ((under τ).obj (Fin.last d))).d (d : ℤ) p).hom z = 0) :
    ∃ (x : (underVertex a) _⦋d⦌) (hV : (under x.1).obj (Fin.last (d + 1)) =
        (under τ).obj (Fin.last d)),
      (underVertex.forget a).app _ x = τ ∧ arrowValue a x hV = z ∧
        ∀ {M : ℕ} (g : ⦋M⦌ ⟶ ⦋d⦌), (∃ l, ∀ r, g.toOrderHom r ≠ l) →
          (underVertex a).map g.op x = zeroArrow a ((fullSubcomplex _ P : SSet).map g.op τ) := by
  let s₀ := consZero ((under a).obj 0) (under τ)
  let z' : (hom (k := k) (s₀.obj 0) (s₀.obj (Fin.last (d + 1)))).X (d : ℤ) := z
  let x : (underVertex a) _⦋d⦌ := ⟨⟨addCycle s₀ z' hz,
    mem_fullSubcomplex _ <| Fin.cases (exists_point a 0) (exists_point τ)⟩,
    Subtype.ext (ext_point rfl)⟩
  refine ⟨x, rfl, ?_, ?_, fun {M} g hg => ?_⟩
  · refine Eq.trans (Subtype.ext ?_) (forget_zeroArrow a τ)
    exact map_addCycle s₀ z' hz (underVertex.tailFace ⦋d⦌).toOrderHom (p := 0)
      fun r => Fin.succ_ne_zero r
  · refine eq_of_heq ((valueAt_heq _ _ _ _).trans
      ((heq_of_eq (rawValue_eq _ (isStrictChain_fullChain d).isChain)).trans (heq_of_eq ?_)))
    exact addCycle_f_top s₀ z' hz _ rfl
  · obtain ⟨l, hl⟩ := hg
    refine Eq.trans (b := (underVertex a).map g.op (zeroArrow a τ)) (Subtype.ext (Subtype.ext ?_))
      (ConcreteCategory.congr_hom ((zeroSection a).naturality g.op) τ).symm
    refine map_addCycle s₀ z' hz (underVertex.cons g).toOrderHom (p := l.succ) ?_
    refine Fin.cases ?_ fun r => ?_
    · rw [underVertex.cons_zero]; exact (Fin.succ_ne_zero l).symm
    · rw [underVertex.cons_succ]; exact fun e => hl r (Fin.succ_injective _ e)

/-- An arrow out of `a` over `τ` whose faces after the first are zero and whose first face has a
prescribed boundary as value. -/
theorem exists_arrow_boundary (τ : (fullSubcomplex (dgNerve k C) P : SSet.{max u v}) _⦋d + 1⦌)
    (y : (hom (k := k) ((under a).obj 0) ((under τ).obj (Fin.last (d + 1)))).X ((d + 1 : ℕ) : ℤ)) :
    ∃ (R : (underVertex a) _⦋d + 1⦌)
      (hV : (under ((underVertex a).δ 0 R).1).obj (Fin.last (d + 1)) =
        (under τ).obj (Fin.last (d + 1))),
      (underVertex.forget a).app _ R = τ ∧
        (∀ l : Fin (d + 1), (underVertex a).δ l.succ R =
          zeroArrow a ((fullSubcomplex (dgNerve k C) P : SSet).δ l.succ τ)) ∧
        arrowValue a ((underVertex a).δ 0 R) hV = ((d + 1 : ℕ) : ℤ).negOnePow •
          ((hom (k := k) ((under a).obj 0) ((under τ).obj (Fin.last (d + 1)))).d
            ((d + 1 : ℕ) : ℤ) (d : ℤ)).hom y := by
  let s₀ := consZero ((under a).obj 0) (under τ)
  let y' : (hom (k := k) (s₀.obj 0) (s₀.obj (Fin.last (d + 2)))).X ((d + 1 : ℕ) : ℤ) := y
  let R : (underVertex a) _⦋d + 1⦌ := ⟨⟨addTop s₀ (0 : Fin (d + 1)) y',
      mem_fullSubcomplex _ <| Fin.cases (exists_point a 0) (exists_point τ)⟩,
      Subtype.ext (ext_point rfl)⟩
  have hlast : (underVertex.cons (SimplexCategory.δ (0 : Fin (d + 2)))).toOrderHom
      (Fin.last (d + 1)) = Fin.last (d + 2) := by
    rw [underVertex.cons_δ]
    exact (Fin.succ_succAbove_succ 0 (Fin.last d)).trans (by simp)
  have hV : (under ((underVertex a).δ 0 R).1).obj (Fin.last (d + 1)) =
      (under τ).obj (Fin.last (d + 1)) := congrArg s₀.obj hlast
  refine ⟨R, hV, ?_, fun l => ?_, ?_⟩
  · refine Eq.trans (Subtype.ext ?_) (forget_zeroArrow a τ)
    exact map_addTop s₀ 0 y' (underVertex.tailFace ⦋d + 1⦌).toOrderHom (p := 0)
      (fun r => Fin.succ_ne_zero r) (innerVertices_ne_zero _ _).symm
  · refine Eq.trans (b := (underVertex a).δ l.succ (zeroArrow a τ)) (Subtype.ext (Subtype.ext ?_))
      (ConcreteCategory.congr_hom ((zeroSection a).naturality (SimplexCategory.δ l.succ).op)
        τ).symm
    refine map_addTop s₀ 0 y' (underVertex.cons (SimplexCategory.δ l.succ)).toOrderHom
      (p := l.succ.succ) (fun r => ?_) fun e => ?_
    · rw [underVertex.cons_δ]
      exact Fin.succAbove_ne _ r
    · exact Fin.succ_ne_zero l (Fin.succ_injective _ e)
  · refine (arrowValue_map a R (SimplexCategory.δ 0) hV).trans ?_
    have hc : (underVertex.cons (SimplexCategory.δ (0 : Fin (d + 2)))).toOrderHom ∘ fullChain d =
        innerVertices d ∘ (0 : Fin (d + 1)).succAbove := funext fun r => by
      rw [Function.comp_apply, underVertex.cons_δ, Function.comp_apply, Fin.succAbove_zero]
      show (Fin.succ 0).succAbove r.castSucc.succ = r.succ.castSucc.succ
      rw [Fin.succ_succAbove_succ, Fin.succAbove_zero, Fin.castSucc_succ]
    refine (valueAt_congr _ _ _ rfl hlast hc).trans ?_
    have hchain : IsChain (0 : Fin (d + 3)) (Fin.last (d + 2))
        (innerVertices d ∘ (0 : Fin (d + 1)).succAbove) :=
      ((isStrictChain_fullChain (d + 1)).isChain).delete 0
    refine eq_of_heq ((valueAt_heq _ _ _ _).trans ((heq_of_eq (rawValue_eq _ hchain)).trans
      (heq_of_eq ?_)))
    exact addTop_f_omit s₀ 0 y' hchain rfl

end InfinityCat.DGNerve.Simplex
