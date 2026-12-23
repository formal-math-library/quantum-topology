/-
A regular choice from pairs spanning the kernel of circles whose squares vanish.
-/
import Canon.Lemmas.Dowlin.RegularPairs

/-!
# A regular choice from pairs, squares killed

Let `φ : K[X_s : s ∈ σ] → K[X_a : a ∈ C]` be a surjection sending variables to linear forms; `C`
may be empty.  If as many pairs as variables, homogeneous of degrees `(j, 2 - j)`, have entries
spanning the preimage of the squares of the variables and products adding up to zero, then one
entry of each pair can be chosen so that, in some order, they form a regular sequence spanning
this preimage (`Dowlin.exists_regular_picks_squares`): from the pairs of linear forms a largest
span, and from the others the entries of degree two, which become combinations of squares.

## Main declarations

* `Dowlin.variableSquaresIdeal`.
* `Dowlin.exists_regular_picks_squares`.
-/

open MvPolynomial Module

namespace Dowlin

variable {K : Type*} [Field K] {σ C : Type*}

/-- The ideal of the squares of the variables. -/
noncomputable def variableSquaresIdeal (K : Type*) [Field K] (C : Type*) :
    Ideal (MvPolynomial C K) :=
  Ideal.span (Set.range fun a : C => (X a : MvPolynomial C K) ^ 2)

/-- A linear form in the ideal of the squares is zero. -/
theorem eq_zero_of_mem_variableSquaresIdeal {x : MvPolynomial C K} (hx : x.IsHomogeneous 1)
    (hmem : x ∈ variableSquaresIdeal K C) : x = 0 := by
  have h := mem_span_of_mem_ideal_span (d := 1) (by
    rintro g ⟨a, rfl⟩
    exact ⟨2, one_le_two, isHomogeneous_X_pow a 2⟩) hx hmem
  refine (Submodule.mem_bot K).1 (Submodule.span_le.2 ?_ h)
  rintro g ⟨⟨a, rfl⟩, hg⟩
  exact absurd ((isHomogeneous_X_pow (R := K) a 2).inj_right hg (pow_ne_zero 2 (X_ne_zero a)))
    (by omega)

/-- A constant in the ideal of the squares is zero. -/
theorem eq_zero_of_C_mem_variableSquaresIdeal {r : K}
    (h : MvPolynomial.C r ∈ variableSquaresIdeal K C) : r = 0 := by
  have hle : variableSquaresIdeal K C ≤ RingHom.ker (eval (fun _ : C => (0 : K))) := by
    rw [variableSquaresIdeal, Ideal.span_le]
    rintro _ ⟨a, rfl⟩
    simp
  simpa using hle h

/-- An element of degree two of the ideal of the squares is a combination of them. -/
theorem exists_expand_eq_of_mem_variableSquaresIdeal {x : MvPolynomial C K}
    (hx : x.IsHomogeneous 2) (hmem : x ∈ variableSquaresIdeal K C) :
    ∃ u ∈ homogeneousSubmodule C K 1, expand 2 u = x := by
  have h := mem_span_of_mem_ideal_span (d := 2) (by
    rintro g ⟨a, rfl⟩
    exact ⟨2, le_rfl, isHomogeneous_X_pow a 2⟩) hx hmem
  refine (Submodule.span_le (p := (homogeneousSubmodule C K 1).map (expand 2).toLinearMap)).2 ?_ h
  rintro g ⟨⟨a, rfl⟩, -⟩
  exact ⟨X a, isHomogeneous_X K a, by simp⟩

/-- **Independent linear forms are regular.** -/
theorem isRegularPicks_of_linear [Fintype σ] {L : List (Pick (MvPolynomial σ K))}
    (hH : spanList K (L.map pickScalar) ≤ homogeneousSubmodule σ K 1)
    (hdim : (L.map pickScalar).length ≤ finrank K ↥(spanList K (L.map pickScalar))) :
    IsRegularPicks L (⊥ : Submodule (MvPolynomial σ K) (MvPolynomial σ K)) := by
  induction L with
  | nil => trivial
  | cons p L ih =>
    rw [List.map_cons] at hH hdim
    obtain ⟨hp, hdim'⟩ := spanList_tail hdim
    have hH' : spanList K (L.map pickScalar) ≤ homogeneousSubmodule σ K 1 :=
      le_trans (Submodule.span_mono fun x hx => List.mem_cons_of_mem _ hx) hH
    refine ⟨fun v hv => ?_, ih hH' hdim'⟩
    rw [pickModule_bot, smul_eq_mul] at hv
    rw [pickModule_bot]
    have e : Ideal.span {x | x ∈ L.map pickScalar} =
        Ideal.span (spanList K (L.map pickScalar) : Set (MvPolynomial σ K)) :=
      (Submodule.span_span_of_tower K (MvPolynomial σ K) _).symm
    rw [e] at hv ⊢
    exact mem_span_of_linear_mul_mem hH' (hH (Submodule.subset_span List.mem_cons_self)) hp hv

variable [Fintype C] [DecidableEq C] {φ : MvPolynomial σ K →ₐ[K] MvPolynomial C K}

/-- **Independent combinations of squares are regular** after linear forms spanning the kernel of
the surjection to the circles. -/
theorem isRegularPicks_expand_append (hsurj : Function.Surjective φ)
    {u : MvPolynomial σ K → MvPolynomial C K} (hu : ∀ x, (u x).IsHomogeneous 1)
    {Q L : List (Pick (MvPolynomial σ K))}
    (hQ : ∀ p ∈ Q, expand 2 (u (pickScalar p)) = φ (pickScalar p))
    (hdim : ((Q.map pickScalar).map u).length ≤
      finrank K ↥(spanList K ((Q.map pickScalar).map u)))
    (hL : ∀ x ∈ L.map pickScalar, φ x = 0)
    (hker : RingHom.ker φ ≤ Ideal.span {x | x ∈ L.map pickScalar})
    (hreg : IsRegularPicks L (⊥ : Submodule (MvPolynomial σ K) (MvPolynomial σ K))) :
    IsRegularPicks (Q ++ L) (⊥ : Submodule (MvPolynomial σ K) (MvPolynomial σ K)) := by
  induction Q with
  | nil => exact hreg
  | cons p Q ih =>
    rw [List.map_cons, List.map_cons] at hdim
    obtain ⟨hp, hdim'⟩ := spanList_tail hdim
    have hQ' : ∀ q ∈ Q, expand 2 (u (pickScalar q)) = φ (pickScalar q) := fun q hq =>
      hQ q (List.mem_cons_of_mem _ hq)
    refine ⟨fun v hv => ?_, ih hQ' hdim'⟩
    have hU : spanList K ((Q.map pickScalar).map u) ≤ homogeneousSubmodule C K 1 := by
      rw [spanList, Submodule.span_le]
      intro x hx
      obtain ⟨z, -, rfl⟩ := List.mem_map.1 hx
      exact hu z
    set J := pickModule (Q ++ L) (⊥ : Submodule (MvPolynomial σ K) (MvPolynomial σ K)) with hJ
    -- downstairs the chosen scalars are the squares of a space of linear forms
    have hmap : Ideal.map φ J = (Ideal.span (spanList K ((Q.map pickScalar).map u) :
        Set (MvPolynomial C K))).map (expand 2) := by
      rw [hJ, pickModule_bot, Ideal.map_span, spanList, Ideal.span, Ideal.span,
        Submodule.span_span_of_tower, ← Ideal.span, Ideal.map_span]
      refine le_antisymm (Ideal.span_le.2 ?_) (Ideal.span_le.2 ?_)
      · rintro _ ⟨x, hx, rfl⟩
        simp only [List.map_append, List.mem_append, Set.mem_ofPred_eq] at hx
        rcases hx with hx | hx
        · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hx
          exact Ideal.subset_span ⟨_, List.mem_map_of_mem (List.mem_map_of_mem hq), hQ' q hq⟩
        · rw [hL x hx]
          exact zero_mem _
      · rintro _ ⟨y, hy, rfl⟩
        obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
        refine Ideal.subset_span ⟨x, (by
          simp only [List.map_append, List.mem_append, Set.mem_ofPred_eq]
          exact Or.inl hx), ?_⟩
        obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hx
        exact (hQ' q hq).symm
    have hJeq : (Ideal.map φ J).comap φ = J := by
      rw [Ideal.comap_map_of_surjective φ hsurj, sup_eq_left]
      refine le_trans (fun x hx => hker hx) ?_
      rw [hJ, pickModule_bot]
      exact Ideal.span_mono fun x hx => by
        simp only [List.map_append, List.mem_append, Set.mem_ofPred_eq]
        exact Or.inr hx
    have hv' : pickScalar p * v ∈ J := hv
    show v ∈ J
    rw [← hJeq, Ideal.mem_comap] at hv' ⊢
    rw [hmap, map_mul, ← hQ p List.mem_cons_self] at hv'
    rw [hmap]
    exact mem_span_expand_of_mul_mem hU (hu _) hp hv'

variable [Fintype σ] [CharZero K] (φ) (hφ : ∀ s, (φ (X s)).IsHomogeneous 1)
  (hsurj : Function.Surjective φ)

include hφ hsurj in
/-- **A regular choice from the pairs.**  If the entries of pairs of degrees `(j, 2 - j)`, as many
as variables, span the preimage of the ideal of the squares and their products add up to zero,
some choice of one entry from each pair, in some order, is regular and spans it. -/
theorem exists_regular_picks_squares {l : List (MvPolynomial σ K × MvPolynomial σ K × ℤ)}
    (hdeg : ∀ p ∈ l, ∃ i : ℕ, i ≤ 2 ∧ p.2.2 = i ∧ p.1.IsHomogeneous i ∧
      p.2.1.IsHomogeneous (2 - i))
    (hspan : Ideal.span {x | ∃ p ∈ l, x = p.1 ∨ x = p.2.1} =
      (variableSquaresIdeal K C).comap φ)
    (hlen : l.length = Fintype.card σ)
    (hsum : (l.map fun p => p.1 * p.2.1).sum = 0) :
    ∃ L : List (Pick (MvPolynomial σ K)), (L.map Prod.fst).Perm l ∧
      IsRegularPicks L (⊥ : Submodule (MvPolynomial σ K) (MvPolynomial σ K)) ∧
      pickModule L (⊥ : Submodule (MvPolynomial σ K) (MvPolynomial σ K)) =
        (variableSquaresIdeal K C).comap φ := by
  classical
  have hmem : ∀ p ∈ l, φ p.1 ∈ variableSquaresIdeal K C ∧ φ p.2.1 ∈ variableSquaresIdeal K C :=
    fun p hp => ⟨hspan.le (Ideal.subset_span ⟨p, hp, Or.inl rfl⟩),
      hspan.le (Ideal.subset_span ⟨p, hp, Or.inr rfl⟩)⟩
  -- the pairs of linear forms and the others
  set Ll := l.filter fun p => decide (p.2.2 = 1) with hLl
  set Lq := l.filter fun p => !decide (p.2.2 = 1) with hLq
  let quad : (MvPolynomial σ K × MvPolynomial σ K × ℤ) → Pick (MvPolynomial σ K) :=
    fun p => (p, decide (p.2.2 = 2))
  have hlin : ∀ p ∈ Ll, p.1.IsHomogeneous 1 ∧ p.2.1.IsHomogeneous 1 := by
    intro p hp
    obtain ⟨hpl, hj⟩ := List.mem_filter.1 hp
    obtain ⟨i, -, hji, h₁, h₂⟩ := hdeg p hpl
    obtain rfl : i = 1 := by simpa [hji] using hj
    exact ⟨h₁, h₂⟩
  -- of another pair one entry is a constant, and zero
  have hquad : ∀ p ∈ Lq, (pickScalar (quad p)).IsHomogeneous 2 ∧
      φ (pickScalar (quad p)) ∈ variableSquaresIdeal K C ∧ p.1 * p.2.1 = 0 ∧
      ∀ x, x = p.1 ∨ x = p.2.1 → x = 0 ∨ x = pickScalar (quad p) := by
    intro p hp
    obtain ⟨hpl, hj⟩ := List.mem_filter.1 hp
    obtain ⟨i, hi, hji, h₁, h₂⟩ := hdeg p hpl
    obtain ⟨m₁, m₂⟩ := hmem p hpl
    have hconst : ∀ x : MvPolynomial σ K, x.IsHomogeneous 0 →
        φ x ∈ variableSquaresIdeal K C → x = 0 := by
      intro x hx hxm
      rw [eq_C_of_isHomogeneous_zero hx] at hxm ⊢
      rw [← algebraMap_eq, AlgHom.commutes, algebraMap_eq] at hxm
      rw [eq_zero_of_C_mem_variableSquaresIdeal hxm, map_zero]
    have hi1 : i ≠ 1 := by
      rintro rfl
      simp [hji] at hj
    rcases (show i = 0 ∨ i = 2 by omega) with rfl | rfl
    · have hq : pickScalar (quad p) = p.2.1 := by simp [quad, pickScalar, hji]
      have h0 := hconst _ h₁ m₁
      rw [hq]
      refine ⟨h₂, m₂, by rw [h0, zero_mul], ?_⟩
      rintro x (rfl | rfl)
      exacts [Or.inl h0, Or.inr rfl]
    · have hq : pickScalar (quad p) = p.1 := by simp [quad, pickScalar, hji]
      have h0 := hconst _ h₂ m₂
      rw [hq]
      refine ⟨h₁, m₁, by rw [h0, mul_zero], ?_⟩
      rintro x (rfl | rfl)
      exacts [Or.inr rfl, Or.inl h0]
  have hsumLl : ∑ i : Fin Ll.length, (Ll.get i).1 * (Ll.get i).2.1 = 0 := by
    have hperm := ((List.filter_append_perm (fun p => decide (p.2.2 = 1)) l).map
      fun p => p.1 * p.2.1).sum_eq
    have hzero : (Lq.map fun p => p.1 * p.2.1).sum = 0 := List.sum_eq_zero fun x hx => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
      exact (hquad p hp).2.2.1
    rw [List.map_append, List.sum_append, hsum, ← hLl, ← hLq, hzero, add_zero] at hperm
    rw [← hperm]
    conv_rhs => rw [← List.ofFn_get Ll]
    rw [List.map_ofFn, List.sum_ofFn]
    rfl
  obtain ⟨b, hb⟩ := exists_pick_span (fun c i => cond c (Ll.get i).1 (Ll.get i).2.1)
    (fun c i => by
      obtain ⟨h₁, h₂⟩ := hlin _ (List.get_mem Ll i)
      cases c
      · exact h₂
      · exact h₁) hsumLl
  let Lp : List (Pick (MvPolynomial σ K)) := List.ofFn fun i => (Ll.get i, b i)
  let Qp : List (Pick (MvPolynomial σ K)) := Lq.map quad
  have hLpfst : Lp.map Prod.fst = Ll := by
    simp only [Lp, List.map_ofFn]
    exact List.ofFn_get Ll
  have hQpfst : Qp.map Prod.fst = Lq := by simp [Qp, quad, Function.comp_def]
  -- the linear choices
  set W := spanList K (Lp.map pickScalar) with hWdef
  have hWmem : ∀ p ∈ Ll, ∀ x, x = p.1 ∨ x = p.2.1 → x ∈ W := by
    intro p hp x hx
    obtain ⟨i, rfl⟩ := List.get_of_mem hp
    have hsub : Submodule.span K (Set.range fun i => cond (b i) (Ll.get i).1 (Ll.get i).2.1) ≤
        W := by
      refine Submodule.span_mono ?_
      rintro _ ⟨i, rfl⟩
      exact List.mem_map.2 ⟨(Ll.get i, b i), List.mem_ofFn.2 ⟨i, rfl⟩, rfl⟩
    rcases hx with rfl | rfl
    · exact hsub (hb true i)
    · exact hsub (hb false i)
  have hWle : W ≤ linearKernel φ := by
    rw [hWdef, Submodule.span_le]
    intro x hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hp
    obtain ⟨h₁, h₂⟩ := hlin _ (List.get_mem Ll i)
    have hm := hmem _ (List.mem_filter.1 (List.get_mem Ll i)).1
    have key : ∀ y : MvPolynomial σ K, y.IsHomogeneous 1 → φ y ∈ variableSquaresIdeal K C →
        y ∈ linearKernel φ := fun y hy hym =>
      ⟨hy, eq_zero_of_mem_variableSquaresIdeal (isHomogeneous_map φ hφ hy) hym⟩
    cases b i <;> simp only [pickScalar, cond_true, cond_false]
    · exact key _ h₂ hm.2
    · exact key _ h₁ hm.1
  have hG : ∀ x ∈ {x | ∃ p ∈ l, x = p.1 ∨ x = p.2.1},
      x ∈ W ∧ x.IsHomogeneous 1 ∨ x ∈ Qp.map pickScalar ∨ x = 0 := by
    rintro x ⟨p, hp, hx⟩
    by_cases hj : p.2.2 = 1
    · have hpL : p ∈ Ll := List.mem_filter.2 ⟨hp, by simpa using hj⟩
      exact Or.inl ⟨hWmem p hpL x hx, by rcases hx with rfl | rfl <;> simp [hlin p hpL]⟩
    · have hpL : p ∈ Lq := List.mem_filter.2 ⟨hp, by simpa using hj⟩
      rcases (hquad p hpL).2.2.2 x hx with h | h
      · exact Or.inr (Or.inr h)
      · exact Or.inr (Or.inl (h ▸ List.mem_map_of_mem (List.mem_map_of_mem hpL)))
  have hQhom : ∀ x ∈ Qp.map pickScalar, x.IsHomogeneous 2 ∧ φ x ∈ variableSquaresIdeal K C := by
    intro x hx
    simp only [Qp, List.map_map, List.mem_map, Function.comp_apply] at hx
    obtain ⟨p, hp, rfl⟩ := hx
    exact ⟨(hquad p hp).1, (hquad p hp).2.1⟩
  have hkerW : linearKernel φ ≤ W := by
    intro x hx
    have hxspan : x ∈ Ideal.span {x | ∃ p ∈ l, x = p.1 ∨ x = p.2.1} :=
      hspan.ge (show φ x ∈ variableSquaresIdeal K C by
        rw [show φ x = 0 from hx.2]; exact zero_mem _)
    have h := mem_span_of_mem_ideal_span (d := 1) (fun g hg => by
      rcases hG g hg with h | h | h
      · exact ⟨1, le_rfl, h.2⟩
      · exact ⟨2, one_le_two, (hQhom g h).1⟩
      · exact ⟨1, le_rfl, h ▸ isHomogeneous_zero σ K 1⟩) hx.1 hxspan
    refine (Submodule.span_le.2 ?_) h
    rintro g ⟨hg, hg1⟩
    rcases hG g hg with h | h | h
    · exact h.1
    · rcases eq_or_ne g 0 with rfl | hne
      · exact zero_mem _
      · exact absurd ((hQhom g h).1.inj_right hg1 hne) (by omega)
    · exact h ▸ zero_mem _
  have hWeq : W = linearKernel φ := le_antisymm hWle hkerW
  -- the quadratic choices, as combinations of squares
  have hu : ∀ x, ∃ u ∈ homogeneousSubmodule C K 1,
      x ∈ Qp.map pickScalar → expand 2 u = φ x := by
    intro x
    by_cases hx : x ∈ Qp.map pickScalar
    · obtain ⟨u, hu, hux⟩ := exists_expand_eq_of_mem_variableSquaresIdeal
        (isHomogeneous_map φ hφ (hQhom x hx).1) (hQhom x hx).2
      exact ⟨u, hu, fun _ => hux⟩
    · exact ⟨0, zero_mem _, fun h => absurd h hx⟩
  choose u hu hux using hu
  let us := (Qp.map pickScalar).map u
  have hle : homogeneousSubmodule C K 1 ≤ spanList K us := by
    rw [homogeneousSubmodule_one_eq_span_X, Submodule.span_le]
    rintro _ ⟨a, rfl⟩
    obtain ⟨sa, -, hsaφ⟩ := exists_linear_lift φ hφ hsurj (isHomogeneous_X K a)
    have hx : sa ^ 2 ∈ Ideal.span {x | ∃ p ∈ l, x = p.1 ∨ x = p.2.1} :=
      hspan.ge (show φ (sa ^ 2) ∈ variableSquaresIdeal K C by
        rw [map_pow, hsaφ]; exact Ideal.subset_span ⟨a, rfl⟩)
    have h := Ideal.mem_map_of_mem φ hx
    rw [Ideal.map_span] at h
    have hmem2 : (X a ^ 2 : MvPolynomial C K) ∈
        Submodule.span K {g | g ∈ {y | ∃ z ∈ Qp.map pickScalar, y = φ z} ∧ g.IsHomogeneous 2} := by
      refine mem_span_of_mem_ideal_span ?_ (isHomogeneous_X_pow a 2) ?_
      · rintro _ ⟨z, hz, rfl⟩
        exact ⟨2, le_rfl, isHomogeneous_map φ hφ (hQhom z hz).1⟩
      · rw [map_pow, hsaφ] at h
        refine (Ideal.span_le.2 ?_) h
        rintro _ ⟨z, hz, rfl⟩
        rcases hG z hz with h' | h' | h'
        · rw [show φ z = 0 from (hWle h'.1).2]
          exact zero_mem _
        · exact Ideal.subset_span ⟨z, h', rfl⟩
        · rw [h', map_zero]
          exact zero_mem _
    have hsub : Submodule.span K
        {g | g ∈ {y | ∃ z ∈ Qp.map pickScalar, y = φ z} ∧ g.IsHomogeneous 2} ≤
          (spanList K us).map (expand 2).toLinearMap := by
      rw [Submodule.span_le]
      rintro _ ⟨⟨z, hz, rfl⟩, -⟩
      exact ⟨u z, Submodule.subset_span (List.mem_map_of_mem hz), hux z hz⟩
    obtain ⟨w, hw, hwe⟩ := hsub hmem2
    have hwX : w = X a := expand_injective (n := 2) (by norm_num) (by simpa using hwe)
    exact hwX ▸ hw
  -- counting
  have hcount : Ll.length + Lq.length = Fintype.card σ := by
    rw [← hlen, ← (List.filter_append_perm (fun p => decide (p.2.2 = 1)) l).length_eq,
      List.length_append]
  have hk := finrank_linearKernel φ hφ hsurj
  have hdims : (Lp.map pickScalar).length ≤ finrank K ↥W ∧
      us.length ≤ finrank K ↥(spanList K us) := by
    have h₁ := finrank_spanList_le (K := K) (Lp.map pickScalar)
    have h₂ := finrank_spanList_le (K := K) us
    have : FiniteDimensional K ↥(spanList K us) :=
      FiniteDimensional.span_of_finite K (List.finite_toSet _)
    have h₃ := Submodule.finrank_mono hle
    rw [finrank_homogeneousSubmodule_one] at h₃
    have hWk : finrank K ↥W = finrank K ↥(linearKernel φ) := by rw [hWeq]
    have e₁ : (Lp.map pickScalar).length = Ll.length := by simp [Lp]
    have e₂ : us.length = Lq.length := by simp [us, Qp]
    rw [← hWdef, e₁] at h₁
    rw [e₂] at h₂ ⊢
    rw [e₁]
    omega
  have hzero : ∀ x ∈ Lp.map pickScalar, φ x = 0 := fun x hx =>
    (hWle (Submodule.subset_span hx)).2
  have hker : RingHom.ker φ ≤ Ideal.span {x | x ∈ Lp.map pickScalar} := by
    intro x hx
    have h := mem_span_linearKernel φ hφ hsurj hx
    rw [← hWeq] at h
    rwa [hWdef, spanList, Ideal.span, Submodule.span_span_of_tower] at h
  refine ⟨Qp ++ Lp, ?_, isRegularPicks_expand_append hsurj hu
    (fun p hp => hux _ (List.mem_map_of_mem hp)) hdims.2 hzero hker
    (isRegularPicks_of_linear (hWle.trans inf_le_left) hdims.1), ?_⟩
  · rw [List.map_append, hLpfst, hQpfst]
    exact List.perm_append_comm.trans (List.filter_append_perm _ l)
  · rw [pickModule_bot]
    refine le_antisymm (Ideal.span_le.2 fun x hx => ?_) (hspan.ge.trans (Ideal.span_le.2 ?_))
    · simp only [List.map_append, List.mem_append, Set.mem_ofPred_eq] at hx
      rcases hx with hx | hx
      · exact (hQhom x hx).2
      · show φ x ∈ variableSquaresIdeal K C
        rw [hzero x hx]
        exact zero_mem _
    · intro x hx
      rcases hG x hx with h | h | h
      · have hsub : W ≤ (Ideal.span {x | x ∈ (Qp ++ Lp).map pickScalar}).restrictScalars K :=
          Submodule.span_le.2 fun y hy => Ideal.subset_span
            (by simp only [List.map_append, List.mem_append, Set.mem_ofPred_eq]; exact Or.inr hy)
        exact hsub h.1
      · refine Ideal.subset_span ?_
        simp only [List.map_append, List.mem_append, Set.mem_ofPred_eq]
        exact Or.inl h
      · rw [h]
        exact zero_mem _

end Dowlin
