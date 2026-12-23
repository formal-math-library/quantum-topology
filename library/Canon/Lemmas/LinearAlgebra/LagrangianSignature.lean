/-
The signature of a symmetric form on a subspace which contains its orthogonal, in the presence
of a Lagrangian subspace; the signature read off a spanning orthogonal family.
-/
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.QuadraticForm.Signature
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Data.Real.Basic
import Mathlib.Data.Rat.Cast.Order

/-!
# Signatures, spanning families and Lagrangian subspaces

* `QuadraticForm.sigPos_eq_card_of_span`: if a quadratic form is spanned, up to vectors which do
  not change its values, by an orthogonal family, then `sigPos` is the number of members with a
  positive value.
* `QuadraticForm.sigPos_eq_of_ratSpan`: a real form which is spanned, up to such vectors, by the
  image of a rational form has the inertia of the rational form.
* `LinearMap.BilinForm.sigPos_restrict_sup`: the squares of orthogonal subspaces add.
* `LinearMap.BilinForm.sigPos_eq_sigNeg_restrict`: if a nondegenerate symmetric form has a
  Lagrangian subspace, its restriction to a subspace containing its own orthogonal has as many
  positive as negative squares.
-/

open QuadraticMap Module Finset

namespace QuadraticForm

section Span

variable {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
  {M : Type*} [AddCommGroup M] [Module 𝕜 M] {Q : QuadraticForm 𝕜 M}
  {ι : Type*} [Fintype ι]

omit [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [Fintype ι] in
/-- The value of a quadratic form on a combination of an orthogonal family. -/
theorem apply_sum_of_polar_eq_zero (e : ι → M) (he : ∀ i j, i ≠ j → polar Q (e i) (e j) = 0)
    (s : Finset ι) (c : ι → 𝕜) :
    Q (∑ i ∈ s, c i • e i) = ∑ i ∈ s, c i * c i * Q (e i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha, QuadraticMap.map_add Q, QuadraticMap.map_smul, ih,
      smul_eq_mul]
    have h : polar Q (c a • e a) (∑ i ∈ s, c i • e i) = 0 := by
      rw [← polarBilin_apply_apply, map_sum]
      refine sum_eq_zero fun i hi => ?_
      rw [polarBilin_apply_apply, polar_smul_left, polar_smul_right,
        he a i fun hai => ha (hai ▸ hi)]
      simp
    rw [h, add_zero]

/-- If every vector is a combination of an orthogonal family and a vector which does not change
the values of `Q`, then `sigPos Q` is the number of members with a positive value. -/
theorem sigPos_eq_card_of_span [FiniteDimensional 𝕜 M] (e : ι → M)
    (he : ∀ i j, i ≠ j → polar Q (e i) (e j) = 0)
    (hspan : ∀ x, ∃ c : ι → 𝕜, x - ∑ i, c i • e i ∈ Q.radical) :
    sigPos Q = #{i | 0 < Q (e i)} := by
  classical
  set p : Finset ι := {i | 0 < Q (e i)} with hp
  have hpos : ∀ c : ι → 𝕜, (∑ i ∈ p, c i * c i * Q (e i)) ≤ 0 → ∀ i ∈ p, c i = 0 := by
    intro c hc i hi
    have hnn : ∀ j ∈ p, 0 ≤ c j * c j * Q (e j) := fun j hj =>
      mul_nonneg (mul_self_nonneg _) (mem_filter.1 hj).2.le
    have h0 := (sum_eq_zero_iff_of_nonneg hnn).1 (le_antisymm hc (sum_nonneg hnn)) i hi
    rcases mul_eq_zero.1 h0 with h | h
    · exact mul_self_eq_zero.1 h
    · exact absurd h (mem_filter.1 hi).2.ne'
  have hli : LinearIndependent 𝕜 fun i : p => e i := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    let c : ι → 𝕜 := fun j => if hj : j ∈ p then g ⟨j, hj⟩ else 0
    have hc : ∀ j : p, c j = g j := fun j => dif_pos j.2
    have hsum : ∑ j ∈ p, c j • e j = 0 := by
      rw [← Finset.sum_coe_sort]
      simpa only [hc] using hg
    have h0 := hpos c (by rw [← apply_sum_of_polar_eq_zero e he p c, hsum, map_zero]) i i.2
    rwa [hc] at h0
  let P : Submodule 𝕜 M := Submodule.span 𝕜 (Set.range fun i : p => e i)
  have hPdim : finrank 𝕜 P = p.card :=
    (finrank_span_eq_card hli).trans (Fintype.card_coe p)
  have hPdef : (Q.restrict P).PosDef := by
    rintro ⟨x, hx⟩ hne
    obtain ⟨g, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun 𝕜).1 hx
    let c : ι → 𝕜 := fun j => if hj : j ∈ p then g ⟨j, hj⟩ else 0
    have hc : ∀ j : p, c j = g j := fun j => dif_pos j.2
    have hsum : ∑ j ∈ p, c j • e j = ∑ j : p, g j • e j := by
      rw [← Finset.sum_coe_sort]
      simp only [hc]
    rw [restrict_apply]
    by_contra hle
    have hle' : Q (∑ j : p, g j • e j) ≤ 0 := not_lt.1 hle
    rw [← hsum, apply_sum_of_polar_eq_zero e he p c] at hle'
    refine hne (Subtype.ext ?_)
    show ∑ j : p, g j • e j = 0
    rw [← hsum]
    exact sum_eq_zero fun j hj => by rw [hpos c hle' j hj, zero_smul]
  let N : Submodule 𝕜 M := Submodule.span 𝕜 (e '' ↑pᶜ) ⊔ Q.radical
  have hN : ∀ x ∈ N, Q x ≤ 0 := by
    intro x hx
    obtain ⟨y, hy, r, hr, rfl⟩ := Submodule.mem_sup.1 hx
    rw [add_comm, (mem_radical_iff'.1 hr).2 y]
    obtain ⟨l, hl, rfl⟩ := (Finsupp.mem_span_image_iff_linearCombination 𝕜).1 hy
    have hsub : l.support ⊆ pᶜ := fun i hi => by
      simpa using (Finsupp.mem_supported 𝕜 l).1 hl hi
    rw [Finsupp.linearCombination_apply,
      Finsupp.sum_of_support_subset l hsub (fun i a => a • e i) fun i _ => zero_smul 𝕜 (e i),
      apply_sum_of_polar_eq_zero e he]
    refine sum_nonpos fun i hi => ?_
    exact mul_nonpos_of_nonneg_of_nonpos (mul_self_nonneg _)
      (not_lt.1 fun h => mem_compl.1 hi (mem_filter.2 ⟨mem_univ i, h⟩))
  have htop : P ⊔ N = ⊤ := by
    refine eq_top_iff.2 fun x _ => ?_
    obtain ⟨c, hc⟩ := hspan x
    rw [← sub_add_cancel x (∑ i, c i • e i)]
    refine Submodule.add_mem _ (Submodule.mem_sup_right (Submodule.mem_sup_right hc)) ?_
    rw [← sum_add_sum_compl p]
    exact Submodule.add_mem_sup
      (Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩))
      (Submodule.mem_sup_left (Submodule.sum_mem _ fun i hi =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩)))
  have h1 := sigPos_add_finrank_le_of_nonpos hN
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq P N
  rw [htop, finrank_top] at h2
  have h3 := le_sigPos_of_posDef Q hPdef
  omega

/-- The same for the negative squares. -/
theorem sigNeg_eq_card_of_span [FiniteDimensional 𝕜 M] (e : ι → M)
    (he : ∀ i j, i ≠ j → polar Q (e i) (e j) = 0)
    (hspan : ∀ x, ∃ c : ι → 𝕜, x - ∑ i, c i • e i ∈ Q.radical) :
    sigNeg Q = #{i | Q (e i) < 0} := by
  rw [← sigPos_neg, sigPos_eq_card_of_span e (fun i j hij => ?_) fun x => ?_]
  · simp
  · rw [show ⇑(-Q) = -⇑Q from rfl, polar_neg, he i j hij, neg_zero]
  · obtain ⟨c, hc⟩ := hspan x
    refine ⟨c, mem_radical_iff'.2 ⟨?_, fun n => ?_⟩⟩
    · rw [neg_apply, (mem_radical_iff'.1 hc).1, neg_zero]
    · rw [neg_apply, neg_apply, (mem_radical_iff'.1 hc).2 n]

end Span

section Rat

variable {K : Type*} [AddCommGroup K] [Module ℚ K] [FiniteDimensional ℚ K] (q : QuadraticForm ℚ K)
  {M : Type*} [AddCommGroup M] [Module ℝ M] [FiniteDimensional ℝ M] {Q : QuadraticForm ℝ M}

/-- **The real inertia of a rational form.**  If a real form `Q` takes on the image of an
additive map from a rational space the values of a rational form `q`, and every vector is, up to
the radical, a real combination of such images, then `Q` has the inertia of `q`. -/
theorem sigPos_eq_of_ratSpan (f : K →+ M) (hf : ∀ (r : ℚ) (x : K), f (r • x) = (r : ℝ) • f x)
    (hQ : ∀ x, Q (f x) = (q x : ℝ))
    (hspan : ∀ y : M, ∃ r ∈ Submodule.span ℝ (Set.range f), y - r ∈ Q.radical) :
    sigPos Q = sigPos q ∧ sigNeg Q = sigNeg q := by
  classical
  have : Invertible (2 : ℚ) := invertibleOfNonzero two_ne_zero
  obtain ⟨v, hv⟩ := LinearMap.BilinForm.exists_orthogonal_basis (QuadraticForm.associated_isSymm ℚ q)
  have hqo : ∀ i j, i ≠ j → polar q (v i) (v j) = 0 := fun i j hij => by
    have h1 : associated (R := ℚ) q (v i) (v j) = 0 := hv hij
    simpa [associated_apply, polar] using h1
  have hQo : ∀ i j, i ≠ j → polar Q (f (v i)) (f (v j)) = 0 := fun i j hij => by
    have h1 := hqo i j hij
    simp only [polar] at h1 ⊢
    rw [← map_add, hQ, hQ, hQ]
    exact_mod_cast h1
  have hq : ∀ x, ∃ c : Fin (finrank ℚ K) → ℚ, x - ∑ i, c i • v i ∈ q.radical := fun x =>
    ⟨fun i => v.repr x i, by rw [v.sum_repr, sub_self]; exact Submodule.zero_mem _⟩
  have hle : Submodule.span ℝ (Set.range f) ≤ Submodule.span ℝ (Set.range (f ∘ v)) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨x, rfl⟩
    rw [SetLike.mem_coe, ← v.sum_repr x, map_sum]
    exact Submodule.sum_mem _ fun i _ => by
      rw [hf]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hM : ∀ y, ∃ c : _ → ℝ, y - ∑ i, c i • f (v i) ∈ Q.radical := fun y => by
    obtain ⟨r, hr, hy⟩ := hspan y
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 (hle hr)
    exact ⟨c, hy⟩
  constructor
  · rw [sigPos_eq_card_of_span _ hQo hM, sigPos_eq_card_of_span _ hqo hq]
    simp only [hQ, Rat.cast_pos]
  · rw [sigNeg_eq_card_of_span _ hQo hM, sigNeg_eq_card_of_span _ hqo hq]
    simp only [hQ, Rat.cast_lt_zero]

end Rat

end QuadraticForm

namespace LinearMap.BilinForm

variable {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
  {H : Type*} [AddCommGroup H] [Module 𝕜 H] [FiniteDimensional 𝕜 H]

/-- **A Lagrangian subspace forces signature zero.**  Let `B` be a nondegenerate symmetric form
with a subspace `L` equal to its orthogonal.  On a subspace `A` which contains its orthogonal the
form has as many positive as negative squares. -/
theorem sigPos_eq_sigNeg_restrict (B : LinearMap.BilinForm 𝕜 H) (hB : B.IsSymm)
    (hnd : B.Nondegenerate) (L A : Submodule 𝕜 H) (hL : B.orthogonal L = L)
    (hA : B.orthogonal A ≤ A) :
    sigPos (B.toQuadraticMap.restrict A) = sigNeg (B.toQuadraticMap.restrict A) := by
  have : Invertible (2 : 𝕜) := invertibleOfNonzero two_ne_zero
  have hr : B.IsRefl := hB.isRefl
  set L' : Submodule 𝕜 H := L ⊓ A ⊔ B.orthogonal A with hL'
  have hL'A : L' ≤ A := sup_le inf_le_right hA
  have hself : ∀ x ∈ L', ∀ y ∈ L', B x y = 0 := by
    intro x hx y hy
    obtain ⟨l, hl, a, ha, rfl⟩ := Submodule.mem_sup.1 hx
    obtain ⟨l', hl', a', ha', rfl⟩ := Submodule.mem_sup.1 hy
    have h1 : B l l' = 0 := (hL.symm ▸ hl'.1 : l' ∈ B.orthogonal L) l hl.1
    have h2 : B l a' = 0 := ha' l hl.2
    have h3 : B a l' = 0 := hr _ _ (ha l' hl'.2)
    have h4 : B a a' = 0 := ha' a (hA ha)
    simp [h1, h2, h3, h4]
  have hmax : ∀ x ∈ A, (∀ y ∈ L', B x y = 0) → x ∈ L' := by
    intro x hx hxy
    have hinf : B.orthogonal (L ⊓ A) = L ⊔ B.orthogonal A := by
      rw [← orthogonal_orthogonal hnd hr (L ⊔ B.orthogonal A)]
      congr 1
      refine le_antisymm (fun y hy n hn => ?_) fun y hy => ⟨?_, ?_⟩
      · obtain ⟨l, hl, a, ha, rfl⟩ := Submodule.mem_sup.1 hn
        have h1 : B l y = 0 := (hL.symm ▸ hy.1 : y ∈ B.orthogonal L) l hl
        have h2 : B a y = 0 := hr _ _ (ha y hy.2)
        simp [h1, h2]
      · rw [← hL]
        exact fun n hn => hy n (Submodule.mem_sup_left hn)
      · rw [← orthogonal_orthogonal hnd hr A]
        exact fun n hn => hy n (Submodule.mem_sup_right hn)
    have hxo : x ∈ B.orthogonal (L ⊓ A) := fun n hn =>
      hr _ _ (hxy n (Submodule.mem_sup_left hn))
    rw [hinf] at hxo
    obtain ⟨l, hl, a, ha, rfl⟩ := Submodule.mem_sup.1 hxo
    refine Submodule.add_mem_sup ⟨hl, ?_⟩ ha
    exact (Submodule.add_mem_iff_left _ (hA ha)).1 hx
  -- the restricted form, its radical and the pairing of `A` with `L'`
  set Q := B.toQuadraticMap.restrict A with hQ
  have hrad : ∀ x : A, x ∈ Q.radical → ∀ y : A, B x y = 0 := by
    intro x hx y
    have h1 := (mem_radical_iff'.1 hx).2 y
    have h0 := (mem_radical_iff'.1 hx).1
    have e : ∀ u : A, Q u = B u u := fun u => rfl
    rw [e] at h0
    rw [e, e, Submodule.coe_add, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply] at h1
    rw [hB.eq (y : H) (x : H), h0] at h1
    linarith
  set I : Submodule 𝕜 A := L'.comap A.subtype with hI
  have hIneg : ∀ x ∈ I, Q x ≤ 0 := fun x hx => (hself x hx x hx).le
  have hIneg' : ∀ x ∈ I, (-Q) x ≤ 0 := fun x hx => by
    rw [_root_.neg_apply, show Q x = 0 from hself x hx x hx, neg_zero]
  have h1 := QuadraticForm.sigPos_add_finrank_le_of_nonpos hIneg
  have h2 := QuadraticForm.sigPos_add_finrank_le_of_nonpos hIneg'
  rw [sigPos_neg] at h2
  have h3 := QuadraticForm.sigPos_add_sigNeg_add_radical (Q := Q)
  -- `A / L'` embeds in the functionals on `L'` which vanish on the radical
  let Φ : A →ₗ[𝕜] Module.Dual 𝕜 I := ((B.compl₁₂ A.subtype A.subtype)).compl₂ I.subtype
  have hker : LinearMap.ker Φ = I := by
    ext x
    constructor
    · intro hx
      exact hmax x x.2 fun y hy =>
        LinearMap.congr_fun (LinearMap.mem_ker.1 hx) ⟨⟨y, hL'A hy⟩, hy⟩
    · intro hx
      exact LinearMap.mem_ker.2 (LinearMap.ext fun y => hself x hx y.1 y.2)
  have hradI : Q.radical ≤ I := fun x hx => hmax x x.2 fun y hy => hrad x hx ⟨y, hL'A hy⟩
  have hran : LinearMap.range Φ ≤ (Q.radical.comap I.subtype).dualAnnihilator := by
    rintro _ ⟨a, rfl⟩
    rw [Submodule.mem_dualAnnihilator]
    exact fun w hw => hr _ _ (hrad w.1 hw a)
  have h4 := LinearMap.finrank_range_add_finrank_ker Φ
  rw [hker] at h4
  have h5 := Submodule.finrank_mono hran
  have h6 := Subspace.finrank_add_finrank_dualAnnihilator_eq (Q.radical.comap I.subtype)
  have h7 : finrank 𝕜 (Q.radical.comap I.subtype) = finrank 𝕜 Q.radical :=
    (Submodule.comapSubtypeEquivOfLe hradI).finrank_eq
  omega

/-- On the sum of two orthogonal subspaces the positive squares, and the negative ones, add. -/
theorem sigPos_restrict_sup (B : LinearMap.BilinForm 𝕜 H) (hB : B.IsSymm) (A A' : Submodule 𝕜 H)
    (h : ∀ x ∈ A, ∀ y ∈ A', B x y = 0) :
    sigPos (B.toQuadraticMap.restrict (A ⊔ A')) =
        sigPos (B.toQuadraticMap.restrict A) + sigPos (B.toQuadraticMap.restrict A') ∧
      sigNeg (B.toQuadraticMap.restrict (A ⊔ A')) =
        sigNeg (B.toQuadraticMap.restrict A) + sigNeg (B.toQuadraticMap.restrict A') := by
  classical
  have : Invertible (2 : 𝕜) := invertibleOfNonzero two_ne_zero
  set Q := B.toQuadraticMap
  have hpol : ∀ S : Submodule 𝕜 H, ∀ x y : S, polar (Q.restrict S) x y = B x y + B x y := by
    intro S x y
    show B (x + y : S) (x + y : S) - B x x - B y y = _
    rw [Submodule.coe_add, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply,
      hB.eq (y : H) (x : H)]
    ring
  obtain ⟨v, hv⟩ := LinearMap.BilinForm.exists_orthogonal_basis
    (QuadraticForm.associated_isSymm 𝕜 (Q.restrict A))
  obtain ⟨v', hv'⟩ := LinearMap.BilinForm.exists_orthogonal_basis
    (QuadraticForm.associated_isSymm 𝕜 (Q.restrict A'))
  have ho : ∀ i j, i ≠ j → polar (Q.restrict A) (v i) (v j) = 0 := fun i j hij => by
    have h1 : associated (R := 𝕜) (Q.restrict A) (v i) (v j) = 0 := hv hij
    simpa [associated_apply, polar] using h1
  have ho' : ∀ i j, i ≠ j → polar (Q.restrict A') (v' i) (v' j) = 0 := fun i j hij => by
    have h1 : associated (R := 𝕜) (Q.restrict A') (v' i) (v' j) = 0 := hv' hij
    simpa [associated_apply, polar] using h1
  let e : Fin (finrank 𝕜 A) ⊕ Fin (finrank 𝕜 A') → (A ⊔ A' : Submodule 𝕜 H) :=
    Sum.elim (fun i => Submodule.inclusion le_sup_left (v i))
      fun i => Submodule.inclusion le_sup_right (v' i)
  have he : ∀ i j, i ≠ j → polar (Q.restrict (A ⊔ A')) (e i) (e j) = 0 := by
    rintro (i | i) (j | j) hij <;> rw [hpol]
    · exact (hpol A _ _).symm.trans (ho i j fun hh => hij (congrArg _ hh))
    · simp [e, h _ (v i).2 _ (v' j).2]
    · simp [e, hB.eq (v' i : H) (v j : H), h _ (v j).2 _ (v' i).2]
    · exact (hpol A' _ _).symm.trans (ho' i j fun hh => hij (congrArg _ hh))
  have hspan : ∀ x : (A ⊔ A' : Submodule 𝕜 H), ∃ c : _ → 𝕜,
      x - ∑ i, c i • e i ∈ (Q.restrict (A ⊔ A')).radical := by
    rintro ⟨x, hx⟩
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hx
    refine ⟨Sum.elim (fun i => v.repr ⟨a, ha⟩ i) fun i => v'.repr ⟨b, hb⟩ i, ?_⟩
    have h0 : (⟨a + b, hx⟩ : (A ⊔ A' : Submodule 𝕜 H)) =
        ∑ i, (Sum.elim (fun i => v.repr ⟨a, ha⟩ i) fun i => v'.repr ⟨b, hb⟩ i) i • e i := by
      refine Subtype.ext ?_
      rw [Fintype.sum_sum_type, Submodule.coe_add, Submodule.coe_sum, Submodule.coe_sum]
      have h1 := congrArg Subtype.val (v.sum_repr ⟨a, ha⟩)
      have h2 := congrArg Subtype.val (v'.sum_repr ⟨b, hb⟩)
      rw [Submodule.coe_sum] at h1 h2
      exact (congrArg₂ (· + ·) h1 h2).symm
    rw [← h0, sub_self]
    exact Submodule.zero_mem _
  have hspanA : ∀ x : A, ∃ c : Fin (finrank 𝕜 A) → 𝕜,
      x - ∑ i, c i • v i ∈ (Q.restrict A).radical := fun x =>
    ⟨fun i => v.repr x i, by rw [v.sum_repr, sub_self]; exact Submodule.zero_mem _⟩
  have hspanA' : ∀ x : A', ∃ c : Fin (finrank 𝕜 A') → 𝕜,
      x - ∑ i, c i • v' i ∈ (Q.restrict A').radical := fun x =>
    ⟨fun i => v'.repr x i, by rw [v'.sum_repr, sub_self]; exact Submodule.zero_mem _⟩
  constructor
  · rw [QuadraticForm.sigPos_eq_card_of_span e he hspan, QuadraticForm.sigPos_eq_card_of_span v ho hspanA,
      QuadraticForm.sigPos_eq_card_of_span v' ho' hspanA', card_filter, card_filter,
      card_filter, Fintype.sum_sum_type]
    rfl
  · rw [QuadraticForm.sigNeg_eq_card_of_span e he hspan, QuadraticForm.sigNeg_eq_card_of_span v ho hspanA,
      QuadraticForm.sigNeg_eq_card_of_span v' ho' hspanA', card_filter, card_filter,
      card_filter, Fintype.sum_sum_type]
    rfl

end LinearMap.BilinForm
