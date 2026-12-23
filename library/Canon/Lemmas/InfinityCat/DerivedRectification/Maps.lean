import Canon.Lemmas.InfinityCat.DerivedRectification.Totalisation
import Mathlib.Algebra.Homology.Homotopy

/-!
# Maps to and from the totalisation of a simplex

Restricting a simplex along a monotone map of vertices gives a chain map of totalisations,
compatible with composition.  The projection to the first vertex is a homotopy equivalence; its
inverse is the case `r = 0` of the cochains from the vertices to the totalisations of restricted
simplices that are given by the values of the simplex on concatenated sequences.
-/

universe v u

open CategoryTheory CategoryTheory.Limits CochainComplex.HomComplex

namespace InfinityCat.DerivedRectification

open DGNerve

attribute [local instance] HasFiniteBiproducts.of_hasFiniteProducts

variable {A : Type u} [Category.{v} A] [Abelian A] {n l : ℕ}
  (σ : Simplex ℤ (ChainComplex A ℤ) n)

/-- The totalisation of a simplex, the homotopy limit of its vertices. -/
noncomputable abbrev totalComplex : CochainComplex A ℤ where
  X := totalX σ
  d := totalD σ
  shape _ _ h := totalD_shape σ h
  d_comp_d' p q r _ _ := totalD_comp_totalD σ p q r

/-- The differential of the totalisation. -/
theorem totalComplex_d (p q : ℤ) : (totalComplex σ).d p q = totalD σ p q := rfl

/-- The map of terms of totalisations along a monotone map of vertices. -/
noncomputable def restrictX (θ : Fin (l + 1) →o Fin (n + 1)) (p : ℤ) :
    totalX σ p ⟶ totalX (σ.map θ) p :=
  liftTotal (σ.map θ) p fun k c b q => component σ k (θ ∘ c) (θ b) p q

/-- The components of the restriction. -/
theorem restrictX_component (θ : Fin (l + 1) →o Fin (n + 1)) {k : ℕ} {c : ℕ → Fin (l + 1)}
    (hc : IsMonotoneUpTo c k) {b : Fin (l + 1)} (hb : b = c k) (p q : ℤ) :
    restrictX σ θ p ≫ component (σ.map θ) k c b p q = component σ k (θ ∘ c) (θ b) p q := by
  by_cases hq : q + k = p
  swap
  · rw [component_eq_zero_of_degree _ hq, component_eq_zero_of_degree _ hq]
    exact comp_zero
  by_cases hs : IsStrictUpTo c k
  · exact liftTotal_component _ _ hs hb hq fun c' hc' =>
      component_congr σ (fun i hi => congrArg θ (hc' i hi)) _ _ _
  · obtain ⟨i, hi, heq⟩ := hc.exists_eq_succ hs
    rw [component_eq_zero_of_eq _ hi heq, comp_zero]
    exact (component_eq_zero_of_eq σ hi (congrArg θ heq) _ _ _).symm

/-- The restriction of totalisations along a monotone map of vertices. -/
noncomputable def restrictTotal (θ : Fin (l + 1) →o Fin (n + 1)) :
    totalComplex σ ⟶ totalComplex (σ.map θ) where
  f := restrictX σ θ
  comm' p p' _ := totalX_ext (σ.map θ) fun k c hc q hq => by
    have hm := hc.isMonotoneUpTo
    rw [totalComplex_d, totalComplex_d, Category.assoc, Category.assoc,
      totalD_component _ hm rfl hq, restrictX_component σ θ hm rfl]
    refine Eq.trans ?_ (totalD_component σ (hm.map θ) rfl hq).symm
    simp only [differentialComponent, Preadditive.comp_zsmul, Preadditive.comp_sub,
      Preadditive.comp_sum]
    congr 2
    · refine Finset.sum_congr rfl fun t ht => ?_
      have htk := Finset.mem_range.1 ht
      rw [restrictX_component σ θ (k := k - 1) (c := c ∘ skip t)
        ((show IsMonotoneUpTo c (k - 1 + 1) by
          rw [Nat.sub_add_cancel (by omega : 1 ≤ k)]; exact hm).comp_skip t)
        (by simp [skip, show ¬ k - 1 < t by omega, show k - 1 + 1 = k by omega])]
      rfl
    · refine Finset.sum_congr rfl fun t ht => ?_
      have htk := Finset.mem_range.1 ht
      rw [← Category.assoc, restrictX_component σ θ (hm.mono (show t ≤ k by omega)) rfl,
        entry_map σ θ (hm.shiftBy (show t + (k - t) ≤ k by omega)) (congrArg c (Nat.add_zero t).symm)
          (congrArg c (by omega))]
      rfl

/-- Restriction along the identity is the identity. -/
theorem restrictTotal_id : restrictTotal σ OrderHom.id = 𝟙 (totalComplex σ) :=
  HomologicalComplex.hom_ext _ _ fun p => totalX_ext _ fun k c hc q _ => by
    refine (restrictX_component σ OrderHom.id hc.isMonotoneUpTo rfl p q).trans ?_
    exact (Category.id_comp _).symm

/-- Restriction along a composite is the composite of the restrictions. -/
theorem restrictTotal_comp (θ : Fin (l + 1) →o Fin (n + 1)) {l' : ℕ}
    (θ' : Fin (l' + 1) →o Fin (l + 1)) :
    restrictTotal σ (θ.comp θ') = restrictTotal σ θ ≫ restrictTotal (σ.map θ) θ' :=
  HomologicalComplex.hom_ext _ _ fun p => totalX_ext _ fun k c hc q _ => by
    refine (restrictX_component σ (θ.comp θ') hc.isMonotoneUpTo rfl p q).trans ?_
    change _ = (restrictX σ θ p ≫ restrictX (σ.map θ) θ' p) ≫
      component ((σ.map θ).map θ') k c (c k) p q
    rw [Category.assoc, restrictX_component (σ.map θ) θ' hc.isMonotoneUpTo rfl]
    exact (restrictX_component σ θ (hc.isMonotoneUpTo.map θ') rfl p q).symm

/-- The sequence `v 0, …, v r` followed by the sequence `w`. -/
def append {α : Type*} (r : ℕ) (v w : ℕ → α) (i : ℕ) : α :=
  if i ≤ r then v i else w (i - (r + 1))

/-- Concatenation of increasing sequences is increasing. -/
theorem isMonotoneUpTo_append {r k : ℕ} {v w : ℕ → Fin (n + 1)} (hv : IsMonotoneUpTo v r)
    (hw : IsMonotoneUpTo w k) (h : v r ≤ w 0) :
    IsMonotoneUpTo (append r v w) (r + k + 1) := fun i j hij hj => by
  unfold append
  split_ifs with h₁ h₂ h₂
  · exact hv i j hij h₂
  · exact (hv i r h₁ le_rfl).trans (h.trans (hw 0 _ (Nat.zero_le _) (by omega)))
  · omega
  · exact hw _ _ (by omega) (by omega)

/-- The cochain from the first vertex of an increasing sequence `v` of vertices to the
totalisation of a restricted simplex: its components are the values of the simplex on `v` followed
by a sequence of vertices of the restriction. -/
noncomputable def mixed (θ : Fin (l + 1) →o Fin (n + 1)) (r : ℕ) (v : ℕ → Fin (n + 1)) :
    Cochain (vertexComplex σ (v 0)) (totalComplex (σ.map θ)) (-(r : ℤ)) :=
  Cochain.mk fun p q _ => liftTotal (σ.map θ) q fun k c b s =>
    entry σ (r + k + 1) (append r v (θ ∘ c)) (v 0) (θ b) p s

/-- The components of a mixed cochain, at every increasing sequence. -/
theorem mixed_v_component (θ : Fin (l + 1) →o Fin (n + 1)) {r : ℕ} {v : ℕ → Fin (n + 1)}
    (p q : ℤ) (hpq : p + -(r : ℤ) = q) {k : ℕ} {c : ℕ → Fin (l + 1)}
    (hc : IsMonotoneUpTo c k) {b : Fin (l + 1)} (hb : b = c k) (s : ℤ) :
    (mixed σ θ r v).v p q hpq ≫ component (σ.map θ) k c b q s =
      entry σ (r + k + 1) (append r v (θ ∘ c)) (v 0) (θ b) p s := by
  by_cases hs : s + k = q
  swap
  · rw [component_eq_zero_of_degree _ hs, entry_eq_zero_of_degree σ (by omega)]
    exact comp_zero
  by_cases hstrict : IsStrictUpTo c k
  · refine liftTotal_component (σ.map θ) (fun k c b s => entry σ (r + k + 1) (append r v (θ ∘ c)) (v 0) (θ b) p s)
      hstrict hb hs fun c' hc' => entry_congr σ (fun i hi => ?_) (v 0) (θ b) p s
    unfold append
    split_ifs with h
    · rfl
    · exact congrArg θ (hc' _ (by omega))
  · obtain ⟨i, hi, heq⟩ := hc.exists_eq_succ hstrict
    rw [component_eq_zero_of_eq _ hi heq, comp_zero]
    refine (entry_eq_zero_of_eq σ (i := r + 1 + i) (by omega) (by omega) ?_ _ _ _ _).symm
    simp only [append, Function.comp_apply]
    rw [if_neg (by omega), if_neg (by omega), show r + 1 + i - (r + 1) = i by omega,
      show r + 1 + i + 1 - (r + 1) = i + 1 by omega, heq]

/-- The boundary of a mixed cochain: at each entry after the first, the mixed cochain of the
sequence without it minus the composite of the value on the part up to it with the mixed cochain
of the part from it on. -/
theorem δ_mixed (θ : Fin (l + 1) →o Fin (n + 1)) {r : ℕ} {v : ℕ → Fin (n + 1)}
    (hv : IsMonotoneUpTo v r) (h : v r ≤ θ 0) (d p q : ℤ) (hd : -(r : ℤ) + 1 = d)
    (hq : p + d = q) {k : ℕ} {c : ℕ → Fin (l + 1)} (hc : IsMonotoneUpTo c k) (s : ℤ) (hs : s + k = q) :
    (δ (-(r : ℤ)) d (mixed σ θ r v)).v p q hq ≫ component (σ.map θ) k c (c k) q s =
      ∑ t ∈ Finset.range r, sign (r - t) •
        (entry σ (r - 1 + k + 1) (append (r - 1) (v ∘ skip (t + 1)) (θ ∘ c)) (v 0) (θ (c k)) p s -
          entry σ (t + 1) v (v 0) (v (t + 1)) p (p + 1 - ((t + 1 : ℕ) : ℤ)) ≫
            entry σ (r - (t + 1) + k + 1) (append (r - (t + 1)) (shiftBy v (t + 1)) (θ ∘ c))
              (v (t + 1)) (θ (c k)) (p + 1 - ((t + 1 : ℕ) : ℤ)) s) := by
  have hsign : (d.negOnePow : ℤ) = sign (r + 1) := by
    rw [← coe_negOnePow_natCast, ← Int.negOnePow_neg ((r + 1 : ℕ) : ℤ),
      show d = -((r + 1 : ℕ) : ℤ) + 2 by omega, Int.negOnePow_add,
      Int.negOnePow_even 2 ⟨1, rfl⟩, mul_one]
  rw [δ_v _ _ hd _ p q hq (q - 1) (p + 1) rfl rfl, Preadditive.add_comp, Category.assoc,
    totalComplex_d, totalD_component _ hc rfl hs, Units.smul_def, hsign, Preadditive.zsmul_comp,
    Category.assoc, mixed_v_component σ θ (p + 1) q (by omega) hc rfl]
  have hcut : ∀ t ∈ Finset.range (k + 1), sign (k - t) •
      ((mixed σ θ r v).v p (q - 1) (by omega) ≫
        component (σ.map θ) t c (c t) (q - 1) (q - 1 - (t : ℤ)) ≫
          entry (σ.map θ) (k - t) (shiftBy c t) (c t) (c k) (q - 1 - (t : ℤ)) s) =
      sign (k - t) • (entry σ (r + t + 1) (append r v (θ ∘ c)) (v 0) (θ (c t)) p (q - 1 - (t : ℤ)) ≫
        entry σ (k - t) (shiftBy (θ ∘ c) t) (θ (c t)) (θ (c k)) (q - 1 - (t : ℤ)) s) := by
    intro t ht
    have htk := Finset.mem_range.1 ht
    rw [← Category.assoc, mixed_v_component σ θ p (q - 1) (by omega) (hc.mono (by omega)) rfl,
      entry_map σ θ (hc.shiftBy (show t + (k - t) ≤ k by omega)) (congrArg c (Nat.add_zero t).symm)
        (congrArg c (by omega))]
    rfl
  have hdel : ∀ t ∈ Finset.range k, sign (k - t) •
      ((mixed σ θ r v).v p (q - 1) (by omega) ≫
        component (σ.map θ) (k - 1) (c ∘ skip t) (c k) (q - 1) s) =
      sign (k - t) • entry σ (r + (k - 1) + 1) (append r v (θ ∘ c ∘ skip t)) (v 0) (θ (c k)) p s := by
    intro t ht
    have htk := Finset.mem_range.1 ht
    rw [mixed_v_component σ θ p (q - 1) (by omega)
      ((show IsMonotoneUpTo c (k - 1 + 1) by
          rw [Nat.sub_add_cancel (by omega : 1 ≤ k)]; exact hc).comp_skip t)
      (by simp [skip, show ¬ k - 1 < t by omega, show k - 1 + 1 = k by omega])]
    rfl
  simp only [differentialComponent, Preadditive.comp_zsmul, Preadditive.comp_sub,
    Preadditive.comp_sum]
  rw [Finset.sum_congr rfl hcut, Finset.sum_congr rfl hdel]
  -- the equation of the simplex on the concatenated sequence
  have hL : IsMonotoneUpTo (append r v (θ ∘ c)) (r + k + 1) :=
    isMonotoneUpTo_append hv (hc.map θ) (h.trans (θ.monotone (Fin.zero_le _)))
  have e := sum_cutEntry_of_eq σ hL (a := v 0) (b := θ (c k)) (by simp [append])
    (by simp [append, show r + k + 1 - (r + 1) = k by omega]) p s
  rw [show r + k + 1 + 1 = (r + 1) + (k + 1) by omega, Finset.sum_range_add _ (r + 1) (k + 1),
    Finset.sum_range_succ' _ r, show r + k + 1 - 1 = r + k by omega,
    Finset.sum_range_add _ r k] at e
  have h₁ : ∀ t ∈ Finset.range r, sign (r + k + 1 - (t + 1)) •
      (entry σ (t + 1) (append r v (θ ∘ c)) (v 0) (append r v (θ ∘ c) (t + 1)) p
          (p + 1 - ((t + 1 : ℕ) : ℤ)) ≫
        entry σ (r + k + 1 - (t + 1)) (shiftBy (append r v (θ ∘ c)) (t + 1))
          (append r v (θ ∘ c) (t + 1)) (θ (c k)) (p + 1 - ((t + 1 : ℕ) : ℤ)) s) =
      sign k • sign (r - t) • (entry σ (t + 1) v (v 0) (v (t + 1)) p (p + 1 - ((t + 1 : ℕ) : ℤ)) ≫
        entry σ (r - (t + 1) + k + 1) (append (r - (t + 1)) (shiftBy v (t + 1)) (θ ∘ c))
          (v (t + 1)) (θ (c k)) (p + 1 - ((t + 1 : ℕ) : ℤ)) s) := by
    intro t ht
    have htr := Finset.mem_range.1 ht
    rw [show append r v (θ ∘ c) (t + 1) = v (t + 1) from if_pos (by omega),
      entry_congr σ (k := t + 1) (c := append r v (θ ∘ c)) (c' := v)
        (fun i hi => if_pos (by omega)),
      entry_congr σ (k := r + k + 1 - (t + 1)) (c := shiftBy (append r v (θ ∘ c)) (t + 1))
        (c' := append (r - (t + 1)) (shiftBy v (t + 1)) (θ ∘ c)) (fun i hi => ?_),
      show r + k + 1 - (t + 1) = r - (t + 1) + k + 1 by omega,
      show r - (t + 1) + k + 1 = k + (r - t) by omega, sign_add, smul_smul]
    unfold shiftBy append
    split_ifs with u₁ u₂ u₂ <;> first | omega | rfl | (congr 1; omega)
  have h₂ : ∀ x ∈ Finset.range (k + 1), sign (r + k + 1 - (r + 1 + x)) •
      (entry σ (r + 1 + x) (append r v (θ ∘ c)) (v 0) (append r v (θ ∘ c) (r + 1 + x)) p
          (p + 1 - ((r + 1 + x : ℕ) : ℤ)) ≫
        entry σ (r + k + 1 - (r + 1 + x)) (shiftBy (append r v (θ ∘ c)) (r + 1 + x))
          (append r v (θ ∘ c) (r + 1 + x)) (θ (c k)) (p + 1 - ((r + 1 + x : ℕ) : ℤ)) s) =
      sign (k - x) • (entry σ (r + x + 1) (append r v (θ ∘ c)) (v 0) (θ (c x)) p (q - 1 - (x : ℤ)) ≫
        entry σ (k - x) (shiftBy (θ ∘ c) x) (θ (c x)) (θ (c k)) (q - 1 - (x : ℤ)) s) := by
    intro x hx
    rw [show append r v (θ ∘ c) (r + 1 + x) = θ (c x) from (if_neg (by omega)).trans (by simp),
      show r + k + 1 - (r + 1 + x) = k - x by omega,
      show p + 1 - ((r + 1 + x : ℕ) : ℤ) = q - 1 - (x : ℤ) by omega,
      show r + 1 + x = r + x + 1 by omega,
      entry_congr σ (k := k - x) (c := shiftBy (append r v (θ ∘ c)) (r + x + 1))
        (c' := shiftBy (θ ∘ c) x) (fun i hi => ?_)]
    unfold shiftBy append
    rw [if_neg (by omega), show r + x + 1 + i - (r + 1) = x + i by omega]
  have h₃ : ∀ t ∈ Finset.range r, sign (r + k - t) •
      entry σ (r + k) (append r v (θ ∘ c) ∘ skip (t + 1)) (v 0) (θ (c k)) p s =
      sign k • sign (r - t) •
        entry σ (r - 1 + k + 1) (append (r - 1) (v ∘ skip (t + 1)) (θ ∘ c)) (v 0) (θ (c k)) p s := by
    intro t ht
    have htr := Finset.mem_range.1 ht
    rw [entry_congr σ (k := r + k) (c := append r v (θ ∘ c) ∘ skip (t + 1))
        (c' := append (r - 1) (v ∘ skip (t + 1)) (θ ∘ c)) (fun i hi => ?_),
      show r + k = r - 1 + k + 1 by omega, show r - 1 + k + 1 - t = k + (r - t) by omega,
      sign_add, smul_smul]
    simp only [Function.comp_apply, append, skip]
    split_ifs <;> first | omega | rfl | (congr 1; congr 1; omega)
  have h₄ : ∀ x ∈ Finset.range k, sign (r + k - (r + x)) •
      entry σ (r + k) (append r v (θ ∘ c) ∘ skip (r + x + 1)) (v 0) (θ (c k)) p s =
      sign (k - x) • entry σ (r + (k - 1) + 1) (append r v (θ ∘ c ∘ skip x)) (v 0) (θ (c k)) p s := by
    intro x hx
    have hxk := Finset.mem_range.1 hx
    rw [entry_congr σ (k := r + k) (c := append r v (θ ∘ c) ∘ skip (r + x + 1))
        (c' := append r v (θ ∘ c ∘ skip x)) (fun i hi => ?_),
      show r + k - (r + x) = k - x by omega, show r + k = r + (k - 1) + 1 by omega]
    simp only [Function.comp_apply, append, skip]
    split_ifs <;> first | omega | rfl | (congr 2; omega)
  rw [Finset.sum_congr rfl h₁, Finset.sum_congr rfl h₂, Finset.sum_congr rfl h₃,
    Finset.sum_congr rfl h₄, show append r v (θ ∘ c) 0 = v 0 from if_pos (Nat.zero_le _),
    entry_zero σ (append r v (θ ∘ c)) (v 0) (if_pos (Nat.zero_le _)).symm, Nat.sub_zero,
    Nat.cast_zero, sub_zero,
    entry_congr σ (c := shiftBy (append r v (θ ∘ c)) 0) (c' := append r v (θ ∘ c))
      (fun i _ => congrArg _ (Nat.zero_add i)),
    ← Finset.smul_sum, ← Finset.smul_sum] at e
  rw [Finset.sum_congr rfl (fun t _ => smul_sub (sign (r - t)) _ _), Finset.sum_sub_distrib]
  rw [show r + k + 1 = k + (r + 1) by omega, sign_add] at e ⊢
  generalize hX : sign (r + 1) = ρ at e ⊢
  have e' := congrArg (sign k • ·) e
  simp only [smul_add, smul_smul, ← mul_assoc, sign_mul_self, one_mul, one_smul] at e'
  simp only [sign_succ, sign_zero, mul_neg, mul_one, neg_smul, smul_sub]
  have key : ∀ {G : Type v} [AddCommGroup G] {a b x y z : G},
      a + b + x = y + z → -z - -x + b = y - a := fun h => by
    rw [eq_sub_iff_add_eq, eq_sub_of_add_eq h.symm]
    abel
  exact key e'

end InfinityCat.DerivedRectification
