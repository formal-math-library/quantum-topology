/-
Lemmas only: a region between two symmetric graphs with two windows on the axis.
-/
import Canon.Lemmas.FloerAnalysis.IND.RegionEulerModel
import Canon.Lemmas.SingularHomology.EulerCover
import Mathlib.Analysis.Normed.Module.Convex

/-!
# Rings between symmetric graphs

The points of the plane over an interval whose squared ordinate is between two functions form,
when the lower function is negative on two intervals only, an upper and a lower piece joined
across the axis in two strips: a connected set of Euler characteristic zero.  The region that the
thin slid circle bounds with the circles before a slide is of this shape.

## Main results

* `FloerTheory.Slide.contractibleSpace_between`: the part between two graphs.
* `FloerTheory.Slide.euler_ring`: the ring.
-/

open Set AlgebraicTopology FloerAnalysis

noncomputable section

namespace FloerTheory.Slide

/-- The part of the plane between two graphs over an interval is contractible. -/
theorem contractibleSpace_between {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) {a b : ℝ}
    (hab : a < b) (hlt : ∀ t ∈ Ioo a b, f t < g t) {R : Set ℂ}
    (hR : ∀ z : ℂ, z ∈ R ↔ z.re ∈ Ioo a b ∧ f z.re < z.im ∧ z.im < g z.re) :
    ContractibleSpace R := by
  set Q : Set ℂ := {z | z.re ∈ Ioo a b ∧ z.im ∈ Ioo (0 : ℝ) 1} with hQ
  have hconv : Convex ℝ Q := ((convex_Ioo a b).linear_preimage Complex.reLm).inter
    ((convex_Ioo (0 : ℝ) 1).linear_preimage Complex.imLm)
  have : ContractibleSpace Q := hconv.contractibleSpace
    ⟨⟨(a + b) / 2, 1 / 2⟩, ⟨by simp only; linarith, by simp only; linarith⟩, by norm_num⟩
  have hd : ∀ z ∈ R, 0 < g z.re - f z.re := fun z hz => sub_pos.2 (hlt _ ((hR z).1 hz).1)
  let e : R ≃ₜ Q :=
    { toFun := fun z => ⟨⟨(z : ℂ).re, ((z : ℂ).im - f (z : ℂ).re) /
          (g (z : ℂ).re - f (z : ℂ).re)⟩, ((hR _).1 z.2).1,
        div_pos (sub_pos.2 ((hR _).1 z.2).2.1) (hd _ z.2),
        (div_lt_one (hd _ z.2)).2 (by linarith [((hR _).1 z.2).2.2])⟩
      invFun := fun u => ⟨⟨(u : ℂ).re, f (u : ℂ).re + (u : ℂ).im * (g (u : ℂ).re - f (u : ℂ).re)⟩,
        (hR _).2 ⟨u.2.1, by simp only; nlinarith [hlt _ u.2.1, u.2.2.1],
          by simp only; nlinarith [hlt _ u.2.1, u.2.2.2]⟩⟩
      left_inv := fun z => Subtype.ext (Complex.ext rfl (by
        have := (hd _ z.2).ne'
        simp only
        field_simp
        ring))
      right_inv := fun u => Subtype.ext (Complex.ext rfl (by
        have := (sub_pos.2 (hlt _ u.2.1)).ne'
        simp only
        field_simp
        ring))
      continuous_toFun := Continuous.subtype_mk (Complex.equivRealProdCLM.symm.continuous.comp
        (Continuous.prodMk (by fun_prop)
          (Continuous.div (by fun_prop) (by fun_prop) fun z => (hd _ z.2).ne'))) _
      continuous_invFun := Continuous.subtype_mk (Complex.equivRealProdCLM.symm.continuous.comp
        (Continuous.prodMk (by fun_prop) (by fun_prop))) _ }
  exact e.contractibleSpace

/-- A contractible subset is preconnected. -/
theorem isPreconnected_of_contractibleSpace {X : Type*} [TopologicalSpace X] {R : Set X}
    [ContractibleSpace R] : IsPreconnected R :=
  isPreconnected_iff_preconnectedSpace.2 inferInstance

/-- **A ring.**  Over an interval let `l < u` and `0 < u`, with `l` negative exactly on two
intervals.  The points with squared ordinate between `l` and `u` form a connected non-empty set
of Euler characteristic zero. -/
theorem euler_ring {l u : ℝ → ℝ} (hl : Continuous l) (hu : Continuous u) {a c₁ d₁ c₂ b : ℝ}
    (ha : a ≤ c₁) (h₁ : c₁ < d₁) (h₁₂ : d₁ ≤ c₂) (h₂ : c₂ < b)
    (hu0 : ∀ x ∈ Ioo a b, 0 < u x) (hlu : ∀ x ∈ Ioo a b, l x < u x)
    (hneg : ∀ x ∈ Ioo a b, l x < 0 ↔ x ∈ Ioo c₁ d₁ ∨ x ∈ Ioo c₂ b) {R : Set ℂ}
    (hR : ∀ z : ℂ, z ∈ R ↔ z.re ∈ Ioo a b ∧ l z.re < z.im ^ 2 ∧ z.im ^ 2 < u z.re) :
    IsPreconnected R ∧ R.Nonempty ∧ eulerCharacteristic R = 0 := by
  set J : Bool → Set ℝ := fun k => bif k then Ioo c₂ b else Ioo c₁ d₁ with hJ
  have hJne : ∀ k, (bif k then c₂ else c₁) < (bif k then b else d₁) := fun k => by
    cases k <;> assumption
  have hJeq : ∀ k, J k = Ioo (bif k then c₂ else c₁) (bif k then b else d₁) := fun k => by
    cases k <;> rfl
  have hJsub : ∀ k, J k ⊆ Ioo a b := fun k x hx => by
    cases k <;> obtain ⟨x1, x2⟩ := hx <;> exact ⟨by linarith, by linarith⟩
  have hJneg : ∀ k, ∀ x ∈ J k, l x < 0 := fun k x hx => (hneg x (hJsub k hx)).2 (by
    cases k
    exacts [Or.inl hx, Or.inr hx])
  have hJd : ∀ k k' x, x ∈ J k → x ∈ J k' → k = k' := fun k k' x hx hx' => by
    cases k <;> cases k' <;> first | rfl | (exfalso; linarith [hx.1, hx.2, hx'.1, hx'.2])
  -- the pieces as parts between graphs
  set lo : ℝ → ℝ := fun x => Real.sqrt (max (l x) 0) with hlo
  set hi : ℝ → ℝ := fun x => Real.sqrt (u x) with hhi
  have hloc : Continuous lo := by fun_prop
  have hhic : Continuous hi := by fun_prop
  have hlohi : ∀ x ∈ Ioo a b, lo x < hi x := fun x hx =>
    Real.sqrt_lt_sqrt (le_max_right _ _) (max_lt (hlu x hx) (hu0 x hx))
  have hup : ∀ {x y : ℝ}, (lo x < y ∧ y < hi x) ↔ (0 < y ∧ l x < y ^ 2 ∧ y ^ 2 < u x) := by
    intro x y
    constructor
    · rintro ⟨h, h'⟩
      have hy : 0 < y := (Real.sqrt_nonneg _).trans_lt h
      exact ⟨hy, (le_max_left _ _).trans_lt ((Real.sqrt_lt' hy).1 h),
        (Real.lt_sqrt hy.le).1 h'⟩
    · rintro ⟨hy, h, h'⟩
      exact ⟨(Real.sqrt_lt' hy).2 (max_lt h (by positivity)), (Real.lt_sqrt hy.le).2 h'⟩
  have hdown : ∀ {x y : ℝ}, (-hi x < y ∧ y < -lo x) ↔ (y < 0 ∧ l x < y ^ 2 ∧ y ^ 2 < u x) := by
    intro x y
    rw [neg_lt, lt_neg, and_comm, hup, neg_pos, neg_sq]
  set P : Bool → Set ℂ := fun σ => {z | z ∈ R ∧ bif σ then 0 < z.im else z.im < 0} with hP
  set Q : Bool → Set ℂ := fun k => {z | z ∈ R ∧ z.re ∈ J k} with hQ
  have hRo : IsOpen R := by
    have e : R = Complex.re ⁻¹' Ioo a b ∩
        ({z : ℂ | l z.re < z.im ^ 2} ∩ {z : ℂ | z.im ^ 2 < u z.re}) := Set.ext fun z => hR z
    rw [e]
    exact (isOpen_Ioo.preimage Complex.continuous_re).inter
      ((isOpen_lt (hl.comp Complex.continuous_re) (Complex.continuous_im.pow 2)).inter
        (isOpen_lt (Complex.continuous_im.pow 2) (hu.comp Complex.continuous_re)))
  have hPo : ∀ σ, IsOpen (P σ) := fun σ => by
    cases σ
    exacts [hRo.inter (isOpen_lt Complex.continuous_im continuous_const),
      hRo.inter (isOpen_lt continuous_const Complex.continuous_im)]
  have hQo : ∀ k, IsOpen (Q k) := fun k => by
    rw [show Q k = R ∩ Complex.re ⁻¹' J k from rfl, hJeq]
    exact hRo.inter (isOpen_Ioo.preimage Complex.continuous_re)
  have hPc : ∀ σ, ContractibleSpace (P σ) := fun σ => by
    cases σ
    · refine contractibleSpace_between hhic.neg hloc.neg (a := a) (b := b) (by linarith)
        (fun t ht => neg_lt_neg (hlohi t ht)) fun z => ?_
      simp only [hP, cond_false, mem_ofPred_eq, Pi.neg_apply, hR, hdown]
      tauto
    · refine contractibleSpace_between hloc hhic (a := a) (b := b) (by linarith) hlohi fun z => ?_
      simp only [hP, cond_true, mem_ofPred_eq, hR, hup]
      tauto
  have hsq : ∀ {x y : ℝ}, 0 ≤ u x → (-hi x < y ∧ y < hi x ↔ y ^ 2 < u x) := by
    intro x y h
    rw [← abs_lt, hhi, Real.lt_sqrt (abs_nonneg y), sq_abs]
  have hQc : ∀ k, ContractibleSpace (Q k) := fun k => by
    refine contractibleSpace_between hhic.neg hhic (hJne k)
      (fun t ht => by
        have := Real.sqrt_pos.2 (hu0 t (hJsub k (hJeq k ▸ ht)))
        simp only [hhi, Pi.neg_apply]
        linarith) fun z => ?_
    simp only [hQ, mem_ofPred_eq, ← hJeq, Pi.neg_apply]
    constructor
    · rintro ⟨hz, hk⟩
      exact ⟨hk, (hsq (hu0 _ ((hR z).1 hz).1).le).2 ((hR z).1 hz).2.2⟩
    · rintro ⟨hk, hy⟩
      have hab := hJsub k hk
      exact ⟨(hR z).2 ⟨hab, (hJneg k _ hk).trans_le (sq_nonneg _),
        (hsq (hu0 _ hab).le).1 hy⟩, hk⟩
  have hI : ∀ σk : Bool × Bool, ContractibleSpace ↥(P σk.1 ∩ Q σk.2) := fun ⟨σ, k⟩ => by
    have key : ∀ z : ℂ, z ∈ P σ ∩ Q k ↔ z.re ∈ J k ∧
        (bif σ then 0 < z.im else z.im < 0) ∧ z.im ^ 2 < u z.re := fun z => by
      simp only [hP, hQ, mem_inter_iff, mem_ofPred_eq]
      constructor
      · rintro ⟨⟨hz, hσ⟩, -, hk⟩
        exact ⟨hk, hσ, ((hR z).1 hz).2.2⟩
      · rintro ⟨hk, hσ, hy⟩
        have hz := (hR z).2 ⟨hJsub k hk, (hJneg k _ hk).trans_le (sq_nonneg _), hy⟩
        exact ⟨⟨hz, hσ⟩, hz, hk⟩
    have hpos : ∀ t ∈ J k, 0 < hi t := fun t ht => Real.sqrt_pos.2 (hu0 t (hJsub k ht))
    cases σ
    · refine contractibleSpace_between hhic.neg continuous_const (g := fun _ => 0) (hJne k)
        (fun t ht => neg_lt_zero.2 (hpos t (hJeq k ▸ ht))) fun z => (key z).trans ?_
      rw [← hJeq]
      refine and_congr_right fun hk => ⟨fun ⟨h, hy⟩ => ⟨?_, h⟩, fun ⟨h, hy⟩ => ⟨hy, ?_⟩⟩
      · exact ((hsq (hu0 _ (hJsub k hk)).le).2 hy).1
      · exact (hsq (hu0 _ (hJsub k hk)).le).1 ⟨h, hy.trans (hpos _ hk)⟩
    · refine contractibleSpace_between continuous_const hhic (f := fun _ => 0) (hJne k)
        (fun t ht => hpos t (hJeq k ▸ ht)) fun z => (key z).trans ?_
      rw [← hJeq]
      refine and_congr_right fun hk => and_congr_right fun h => ?_
      exact ⟨fun hy => ((hsq (hu0 _ (hJsub k hk)).le).2 hy).2,
        fun hy => (Real.lt_sqrt h.le).1 hy⟩
  have hcov : ∀ z ∈ R, (∃ σ, z ∈ P σ) ∨ ∃ k, z ∈ Q k := fun z hz => by
    rcases lt_trichotomy z.im 0 with h | h | h
    · exact Or.inl ⟨false, hz, h⟩
    · obtain ⟨hI, hlz, -⟩ := (hR z).1 hz
      rw [h] at hlz
      rcases (hneg _ hI).1 (by simpa using hlz) with hk | hk
      exacts [Or.inr ⟨false, hz, hk⟩, Or.inr ⟨true, hz, hk⟩]
    · exact Or.inl ⟨true, hz, h⟩
  have hIne : ∀ σ k, (P σ ∩ Q k).Nonempty := fun σ k => by
    have := hI (σ, k)
    exact Set.nonempty_coe_sort.1 inferInstance
  refine ⟨?_, (hIne true true).mono fun z hz => hz.1.1, ?_⟩
  · have hPp : ∀ σ, IsPreconnected (P σ) := fun σ => by
      have := hPc σ; exact isPreconnected_of_contractibleSpace
    have hQp : ∀ k, IsPreconnected (Q k) := fun k => by
      have := hQc k; exact isPreconnected_of_contractibleSpace
    have h1 : IsPreconnected (P true ∪ Q false ∪ P false ∪ Q true) := by
      refine IsPreconnected.union' ?_ (IsPreconnected.union' ?_
        (IsPreconnected.union' ?_ (hPp true) (hQp false)) (hPp false)) (hQp true)
      · obtain ⟨z, hz, hz'⟩ := hIne true true
        exact ⟨z, Or.inl (Or.inl hz), hz'⟩
      · obtain ⟨z, hz, hz'⟩ := hIne false false
        exact ⟨z, Or.inr hz', hz⟩
      · exact hIne true false
    convert h1 using 1
    refine Set.Subset.antisymm (fun z hz => ?_) ?_
    · rcases hcov z hz with ⟨σ, h⟩ | ⟨k, h⟩
      · cases σ
        exacts [Or.inl (Or.inr h), Or.inl (Or.inl (Or.inl h))]
      · cases k
        exacts [Or.inl (Or.inl (Or.inr h)), Or.inr h]
    · rintro z (((h | h) | h) | h) <;> exact h.1
  · have hpre : ∀ {A : Set ℂ}, A ⊆ R → ContractibleSpace A →
        ContractibleSpace ↥((Subtype.val : R → ℂ) ⁻¹' A) := fun {A} hA _ =>
      ((Topology.IsEmbedding.subtypeVal.homeomorphImage _).trans
        (Homeomorph.setCongr (by rw [Subtype.image_preimage_coe, inter_eq_right.2 hA])
          )).contractibleSpace
    have := fun σ => hpre (A := P σ) (fun z hz => hz.1) (hPc σ)
    have := fun k => hpre (A := Q k) (fun z hz => hz.1) (hQc k)
    have := fun σk : Bool × Bool =>
      hpre (A := P σk.1 ∩ Q σk.2) (fun z hz => hz.1.1) (hI σk)
    rw [eulerCharacteristic_eq_of_contractible_cover
      (fun σ => (Subtype.val : R → ℂ) ⁻¹' P σ) (fun k => (Subtype.val : R → ℂ) ⁻¹' Q k)
      (fun σk : Bool × Bool => (Subtype.val : R → ℂ) ⁻¹' (P σk.1 ∩ Q σk.2))
      (fun σ => (hPo σ).preimage continuous_subtype_val)
      (fun k => (hQo k).preimage continuous_subtype_val)
      (fun σk => ((hPo σk.1).inter (hQo σk.2)).preimage continuous_subtype_val)
      (fun σ σ' x h h' => by
        cases σ <;> cases σ' <;> first | rfl | (exfalso; simp only [hP, mem_preimage,
          mem_ofPred_eq, cond_false, cond_true] at h h'; linarith [h.2, h'.2]))
      (fun k k' x h h' => hJd k k' _ h.2 h'.2)
      (fun l l' x h h' => Prod.ext (by
        obtain ⟨σ, k⟩ := l; obtain ⟨σ', k'⟩ := l'
        cases σ <;> cases σ' <;> first | rfl | (exfalso; simp only [hP, mem_preimage,
          mem_inter_iff, mem_ofPred_eq, cond_false, cond_true] at h h'; linarith [h.1.2, h'.1.2]))
        (hJd _ _ _ h.2.2 h'.2.2))]
    · simp
    · refine eq_univ_of_forall fun z => ?_
      rcases hcov z.1 z.2 with ⟨σ, h⟩ | ⟨k, h⟩
      exacts [Or.inl (mem_iUnion.2 ⟨σ, h⟩), Or.inr (mem_iUnion.2 ⟨k, h⟩)]
    · ext z
      simp only [mem_inter_iff, mem_iUnion, mem_preimage, Prod.exists]
      tauto

end FloerTheory.Slide

end
