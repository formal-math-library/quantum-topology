/-
Reduction of the entries of a Koszul factorization by twists.
-/
import Canon.Lemmas.FoamCategories.Comparison.Twist
import Canon.Lemmas.KhovanovRozansky.VertexSyzygy
import Mathlib.RingTheory.Ideal.Span

/-!
# Reduction by twists

Three ways to simplify homogeneous entries by twists.

* `FoamCat.TwistsTo.update`, `FoamCat.TwistsTo.updates`: entries whose dual entries vanish can
  be changed by any element of the ideal of the other entries, all else staying as it is.
* `FoamCat.TwistsTo.exists_rows`: right entries can be changed triangularly, the left entries
  staying in the ideal of the old ones.
* `FoamCat.TwistsTo.exists_left`: left entries with the same potential along a regular sequence
  of right entries are related by twists.
-/

open MvPolynomial

namespace FoamCat

variable {σ k : Type*} [CommRing k] {w : σ → ℤ}

/-- A homogeneous element of an ideal of homogeneous elements is a combination of them with
homogeneous coefficients. -/
theorem exists_homogeneous_coeff {κ : Type*} {T : Finset κ} {g : κ → MvPolynomial σ k}
    {e : κ → ℤ} (hg : ∀ r ∈ T, IsWeightedHomogeneous w (g r) (e r)) {p : MvPolynomial σ k}
    {j : ℤ} (hp : IsWeightedHomogeneous w p j) (h : p ∈ Ideal.span (g '' T)) :
    ∃ c : κ → MvPolynomial σ k, (∀ r ∈ T, IsWeightedHomogeneous w (c r) (j - e r)) ∧
      ∑ r ∈ T, c r * g r = p := by
  obtain ⟨c, hc⟩ := (Submodule.mem_span_image_finset_iff_exists_fun' _).1 h
  refine ⟨fun r => weightedHomogeneousComponent w (j - e r) (c r),
    fun r _ => weightedHomogeneousComponent_isWeightedHomogeneous _ _, ?_⟩
  conv_rhs => rw [← hp.weightedHomogeneousComponent_same, ← hc, map_sum]
  refine Finset.sum_congr rfl fun r hr => ?_
  rw [smul_eq_mul, weightedHomogeneousComponent_mul_of_isWeightedHomogeneous w (hg r hr)]

variable {ι : Type*} [DecidableEq ι] {D : ℤ} {d : ι → ℤ} {f : ι ⊕ ι → MvPolynomial σ k}

namespace TwistsTo

/-- An entry whose dual entry vanishes can be moved inside the ideal of the other entries, all
else staying as it is. -/
theorem update [Fintype ι] (hf : ∀ z, IsWeightedHomogeneous w (f z) (entryDegree D d z))
    {x : ι ⊕ ι} (hx : f x.swap = 0) {S : Set (ι ⊕ ι)} (hS : x ∉ S) {v : MvPolynomial σ k}
    (hv : IsWeightedHomogeneous w v (entryDegree D d x)) (h : f x - v ∈ Ideal.span (f '' S)) :
    TwistsTo w D d f (Function.update f x v) := by
  classical
  set T : Finset (ι ⊕ ι) := Finset.univ.filter fun z => z ∈ S ∧ z ≠ x.swap with hT
  have hspan : Ideal.span (f '' S) ≤ Ideal.span (f '' T) := by
    rw [Ideal.span_le]
    rintro _ ⟨z, hz, rfl⟩
    by_cases e : z = x.swap
    · rw [e, hx]
      exact zero_mem _
    · exact Ideal.subset_span ⟨z, by simp [hT, hz, e], rfl⟩
  obtain ⟨c, hc, hsum⟩ := exists_homogeneous_coeff (T := T) (fun z _ => hf z)
    ((hf x).sub hv) (hspan h)
  have key : ∀ U ⊆ T,
      TwistsTo w D d f (Function.update f x (f x - ∑ z ∈ U, c z * f z)) := by
    intro U
    induction U using Finset.induction_on with
    | empty => intro; simpa using TwistsTo.refl f
    | insert z U hz ih =>
      intro hU
      obtain ⟨-, hzS, hzx⟩ := Finset.mem_filter.1 (hU (Finset.mem_insert_self z U))
      have hxz : z ≠ x := fun e => hS (e ▸ hzS)
      let t : KoszulTwist (MvPolynomial σ k) ι := ⟨x, z.swap, -c z,
        fun e => hzx (by rw [← e, Sum.swap_swap]),
        fun e => hxz (by simpa using congrArg Sum.swap e)⟩
      have ht : t.IsHomogeneous w (entryDegree D d) D := by
        have hdeg : IsWeightedHomogeneous w (c z) (entryDegree D d x - entryDegree D d z) :=
          hc z (hU (Finset.mem_insert_self z U))
        show IsWeightedHomogeneous w (-c z) (_ + entryDegree D d z.swap - D)
        rw [entryDegree_swap]
        convert hdeg.neg using 1
        ring
      refine (ih fun u hu => hU (Finset.mem_insert_of_mem hu)).trans
        (Eq.subst (motive := TwistsTo w D d _) ?_ (TwistsTo.single t ht _))
      have hsx : x.swap ≠ x := by rcases x with i | i <;> simp
      funext u
      simp only [KoszulTwist.act, t, Sum.swap_swap, Pi.add_apply, Pi.sub_apply,
        Function.update_of_ne hxz, Function.update_of_ne hsx, hx, mul_zero,
        Pi.single_zero, Pi.zero_apply, sub_zero, Finset.sum_insert hz]
      by_cases hu : u = x
      · subst hu
        simp
        ring
      · simp [hu]
  have hfin := key T subset_rfl
  rwa [hsum, sub_sub_cancel] at hfin

/-- Entries whose dual entries vanish can be moved inside the ideal of entries that stay. -/
theorem updates [Fintype ι] (hf : ∀ z, IsWeightedHomogeneous w (f z) (entryDegree D d z))
    (X : Finset (ι ⊕ ι)) (hX : ∀ x ∈ X, f x.swap = 0 ∧ x.swap ∉ X) {S : Set (ι ⊕ ι)}
    (hS : ∀ x ∈ X, x ∉ S) (v : ι ⊕ ι → MvPolynomial σ k)
    (hv : ∀ x ∈ X, IsWeightedHomogeneous w (v x) (entryDegree D d x))
    (h : ∀ x ∈ X, f x - v x ∈ Ideal.span (f '' S)) :
    TwistsTo w D d f (X.piecewise v f) := by
  classical
  induction X using Finset.induction_on with
  | empty => simpa using TwistsTo.refl f
  | insert x X hx ih =>
    have hX' : ∀ z ∈ X, f z.swap = 0 ∧ z.swap ∉ X := fun z hz =>
      ⟨(hX z (Finset.mem_insert_of_mem hz)).1,
        fun e => (hX z (Finset.mem_insert_of_mem hz)).2 (Finset.mem_insert_of_mem e)⟩
    have h₁ := ih hX' (fun z hz => hS z (Finset.mem_insert_of_mem hz))
      (fun z hz => hv z (Finset.mem_insert_of_mem hz))
      fun z hz => h z (Finset.mem_insert_of_mem hz)
    rw [Finset.piecewise_insert]
    have hxe : X.piecewise v f x = f x := Finset.piecewise_eq_of_notMem _ _ _ hx
    refine h₁.trans (update (h₁.isWeightedHomogeneous hf) ?_ (hS x (Finset.mem_insert_self x X))
      (hv x (Finset.mem_insert_self x X)) ?_)
    · rw [Finset.piecewise_eq_of_notMem _ _ _ fun e =>
        (hX x (Finset.mem_insert_self x X)).2 (Finset.mem_insert_of_mem e)]
      exact (hX x (Finset.mem_insert_self x X)).1
    · rw [hxe]
      have e : X.piecewise v f '' S = f '' S := Set.image_congr fun z hz =>
        Finset.piecewise_eq_of_notMem _ _ _ fun e => hS z (Finset.mem_insert_of_mem e) hz
      rw [e]
      exact h x (Finset.mem_insert_self x X)

/-- A right entry can be changed by a combination of the others, the left entries staying in the
ideal of the old ones. -/
theorem exists_row [Fintype ι] (hf : ∀ z, IsWeightedHomogeneous w (f z) (entryDegree D d z))
    {i : ι} {v : MvPolynomial σ k} (hv : IsWeightedHomogeneous w v (d i))
    (h : f (Sum.inr i) - v ∈ Ideal.span ((fun r => f (Sum.inr r)) '' {r | r ≠ i})) :
    ∃ g, TwistsTo w D d f g ∧
      (∀ r, g (Sum.inr r) = Function.update (fun r => f (Sum.inr r)) i v r) ∧
      ∀ r, g (Sum.inl r) ∈ Ideal.span (Set.range fun r => f (Sum.inl r)) := by
  classical
  set T : Finset ι := Finset.univ.erase i with hT
  obtain ⟨c, hc, hsum⟩ := exists_homogeneous_coeff (T := T) (fun r _ => hf (Sum.inr r))
    ((hf (Sum.inr i)).sub hv) (by
      convert h
      ext r
      simp [hT])
  have key : ∀ U ⊆ T, ∃ g, TwistsTo w D d f g ∧ g (Sum.inl i) = f (Sum.inl i) ∧
      (∀ r, g (Sum.inr r) = Function.update (fun r => f (Sum.inr r)) i
        (f (Sum.inr i) - ∑ s ∈ U, c s * f (Sum.inr s)) r) ∧
      ∀ r, g (Sum.inl r) ∈ Ideal.span (Set.range fun r => f (Sum.inl r)) := by
    intro U
    induction U using Finset.induction_on with
    | empty => exact fun _ => ⟨f, .refl f, rfl, fun r => by simp,
        fun r => Ideal.subset_span ⟨r, rfl⟩⟩
    | insert s U hs ih =>
      intro hU
      obtain ⟨g, hg, hgi, hgr, hgl⟩ := ih fun u hu => hU (Finset.mem_insert_of_mem hu)
      have hsi : s ≠ i := by simpa [hT] using hU (Finset.mem_insert_self s U)
      let t : KoszulTwist (MvPolynomial σ k) ι := ⟨Sum.inr i, Sum.inl s, -c s, by simp,
        by simpa using hsi⟩
      have ht : t.IsHomogeneous w (entryDegree D d) D := by
        have hdeg : IsWeightedHomogeneous w (c s) (d i - d s) :=
          hc s (hU (Finset.mem_insert_self s U))
        show IsWeightedHomogeneous w (-c s) (d i + (D - d s) - D)
        convert hdeg.neg using 1
        ring
      refine ⟨t.act g, hg.trans (.single t ht g), ?_, fun r => ?_, fun r => ?_⟩
      · simp [KoszulTwist.act, t, hgi, Ne.symm hsi]
      · simp only [KoszulTwist.act, t, Sum.swap_inl, Sum.swap_inr, Pi.add_apply, Pi.sub_apply,
          hgr, Function.update_of_ne hsi, Pi.single_apply, Sum.inr.injEq, reduceCtorEq, if_false,
          sub_zero, Finset.sum_insert hs]
        by_cases hr : r = i
        · subst hr
          simp
          ring
        · simp [hr]
      · simp only [KoszulTwist.act, t, Sum.swap_inr, Pi.add_apply, Pi.sub_apply, hgi,
          Pi.single_apply, reduceCtorEq, if_false, add_zero]
        refine sub_mem (hgl r) ?_
        split_ifs
        · exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)
        · exact zero_mem _
  obtain ⟨g, hg, -, hgr, hgl⟩ := key T subset_rfl
  exact ⟨g, hg, fun r => by rw [hgr, hsum, sub_sub_cancel], hgl⟩

/-- Right entries can be changed triangularly, the left entries staying in the ideal of the old
ones. -/
theorem exists_rows [Fintype ι] (hf : ∀ z, IsWeightedHomogeneous w (f z) (entryDegree D d z))
    (ord : ι → ℕ) (c : ι → MvPolynomial σ k) (hc : ∀ i, IsWeightedHomogeneous w (c i) (d i))
    (T : Finset ι) (hout : ∀ i ∉ T, c i = f (Sum.inr i))
    (h : ∀ i ∈ T, f (Sum.inr i) - c i ∈
      Ideal.span (c '' {r | r ≠ i ∧ (r ∉ T ∨ ord r < ord i)})) :
    ∃ g, TwistsTo w D d f g ∧ (∀ i, g (Sum.inr i) = c i) ∧
      ∀ i, g (Sum.inl i) ∈ Ideal.span (Set.range fun r => f (Sum.inl r)) := by
  classical
  induction T using Finset.induction_on_max_value ord generalizing c with
  | empty =>
    exact ⟨f, .refl f, fun i => (hout i (Finset.notMem_empty i)).symm,
      fun i => Ideal.subset_span ⟨i, rfl⟩⟩
  | insert i T hi hmax ih =>
    let c' := Function.update c i (f (Sum.inr i))
    obtain ⟨g, hg, hgr, hgl⟩ := ih c'
      (fun r => by
        by_cases e : r = i
        · subst e
          simpa [c', entryDegree] using hf (Sum.inr r)
        · simpa [c', e] using hc r)
      (fun r hr => by
        by_cases e : r = i
        · subst e
          simp [c']
        · simpa [c', e] using hout r (by simp [e, hr]))
      fun r hr => by
        have hri : r ≠ i := fun e => hi (e ▸ hr)
        rw [show c' r = c r from Function.update_of_ne hri _ _]
        refine Ideal.span_mono ?_ (h r (Finset.mem_insert_of_mem hr))
        rintro _ ⟨s, ⟨hsr, hs⟩, rfl⟩
        have hsi : s ≠ i := fun e => hs.elim (fun hs => hs (e ▸ Finset.mem_insert_self i T))
          fun hs => absurd (hmax r hr) (by rw [e] at hs; omega)
        refine ⟨s, ⟨hsr, hs.imp (fun hs => fun hsT => hs (Finset.mem_insert_of_mem hsT)) id⟩, ?_⟩
        simp [c', hsi]
    obtain ⟨g', hg', hgr', hgl'⟩ := exists_row (hg.isWeightedHomogeneous hf) (hc i) (by
      have e₁ : g (Sum.inr i) = f (Sum.inr i) := by rw [hgr]; simp [c']
      rw [e₁]
      refine Ideal.span_mono ?_ (h i (Finset.mem_insert_self i T))
      rintro _ ⟨s, ⟨hsi, -⟩, rfl⟩
      exact ⟨s, hsi, by simp [hgr, c', hsi]⟩)
    refine ⟨g', hg.trans hg', fun r => ?_, fun r => ?_⟩
    · rw [hgr']
      by_cases e : r = i
      · subst e
        simp
      · simp [e, hgr, c']
    · refine Ideal.span_le.2 ?_ (hgl' r)
      rintro _ ⟨s, rfl⟩
      exact hgl s

/-- Left entries with the same potential along a regular sequence of right entries are related by
twists. -/
theorem exists_left (hf : ∀ z, IsWeightedHomogeneous w (f z) (entryDegree D d z))
    (a : ι → MvPolynomial σ k) (ha : ∀ i, IsWeightedHomogeneous w (a i) (D - d i))
    (T : Finset ι) (ord : ι → ℕ) (hord : Set.InjOn ord T)
    (hreg : ∀ r ∈ T, ∀ p,
      f (Sum.inr r) * p ∈ Ideal.span ((fun s => f (Sum.inr s)) '' {s ∈ T | ord s < ord r}) →
      p ∈ Ideal.span ((fun s => f (Sum.inr s)) '' {s ∈ T | ord s < ord r}))
    (hout : ∀ i ∉ T, a i = f (Sum.inl i))
    (hsum : ∑ r ∈ T, (f (Sum.inl r) - a r) * f (Sum.inr r) = 0) :
    TwistsTo w D d f (Sum.elim a fun i => f (Sum.inr i)) := by
  classical
  induction T using Finset.induction_on_max_value ord generalizing f with
  | empty =>
    have e : f = Sum.elim a fun i => f (Sum.inr i) := funext fun z => by
      rcases z with i | i
      · exact (hout i (Finset.notMem_empty i)).symm
      · rfl
    rw [← e]
    exact .refl f
  | insert i T hi hmax ih =>
    have hlt : ∀ s ∈ T, ord s < ord i := fun s hs => lt_of_le_of_ne (hmax s hs) fun e =>
      hi (hord (Finset.mem_insert_of_mem hs) (Finset.mem_insert_self i T) e ▸ hs)
    have hset : {s | s ∈ insert i T ∧ ord s < ord i} = (T : Set ι) := Set.ext fun s => by
      simp only [Set.mem_ofPred_eq, Finset.mem_insert, Finset.mem_coe]
      exact ⟨fun ⟨h, hs⟩ => h.resolve_left fun e => by rw [e] at hs; omega,
        fun hs => ⟨.inr hs, hlt s hs⟩⟩
    rw [Finset.sum_insert hi] at hsum
    have hmem : f (Sum.inl i) - a i ∈
        Ideal.span ((fun s => f (Sum.inr s)) '' (T : Set ι)) := by
      rw [← hset]
      refine hreg i (Finset.mem_insert_self i T) _ ?_
      rw [hset, mul_comm, eq_neg_of_add_eq_zero_left hsum]
      exact neg_mem (sum_mem fun s hs =>
        Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨s, hs, rfl⟩))
    obtain ⟨μ, hμ, hμsum⟩ := exists_homogeneous_coeff (T := T) (fun s _ => hf (Sum.inr s))
      ((hf (Sum.inl i)).sub (ha i)) hmem
    have key : ∀ U ⊆ T, TwistsTo w D d f (Sum.elim
        (fun r => f (Sum.inl r) - (if r = i then ∑ s ∈ U, μ s * f (Sum.inr s) else 0) +
          if r ∈ U then μ r * f (Sum.inr i) else 0)
        fun r => f (Sum.inr r)) := by
      intro U
      induction U using Finset.induction_on with
      | empty =>
        intro
        convert TwistsTo.refl f
        funext z
        rcases z with r | r <;> simp
      | insert s U hs ihU =>
        intro hU
        have hsi : s ≠ i := fun e => hi (e ▸ hU (Finset.mem_insert_self s U))
        let t : KoszulTwist (MvPolynomial σ k) ι := ⟨Sum.inl i, Sum.inl s, -μ s,
          by simpa using hsi, by simp⟩
        have ht : t.IsHomogeneous w (entryDegree D d) D := by
          have hdeg : IsWeightedHomogeneous w (μ s) (D - d i - d s) :=
            hμ s (hU (Finset.mem_insert_self s U))
          show IsWeightedHomogeneous w (-μ s) (D - d i + (D - d s) - D)
          convert hdeg.neg using 1
          ring
        refine (ihU fun u hu => hU (Finset.mem_insert_of_mem hu)).trans
          (Eq.subst (motive := TwistsTo w D d _) ?_ (TwistsTo.single t ht _))
        funext z
        rcases z with r | r
        · simp only [KoszulTwist.act, t, Sum.swap_inl, Sum.elim_inr, Sum.elim_inl, Pi.add_apply,
            Pi.sub_apply, Pi.single_apply, Sum.inl.injEq, Finset.sum_insert hs, Finset.mem_insert]
          by_cases hri : r = i
          · subst hri
            simp [Ne.symm hsi]
            ring
          · by_cases hrs : r = s
            · subst hrs
              simp [hri, hs]
            · simp [hri, hrs]
        · simp [KoszulTwist.act, t]
    have hstep := key T subset_rfl
    rw [hμsum] at hstep
    refine hstep.trans (ih ?_ (hord.mono (Finset.coe_subset.2 (Finset.subset_insert i T)))
      ?_ ?_ ?_)
    · exact hstep.isWeightedHomogeneous hf
    · intro r hr p
      have e : {s | s ∈ T ∧ ord s < ord r} = {s | s ∈ insert i T ∧ ord s < ord r} :=
        Set.ext fun s => by
          simp only [Set.mem_ofPred_eq, Finset.mem_insert]
          exact ⟨fun h => ⟨.inr h.1, h.2⟩, fun h => ⟨h.1.resolve_left fun e => by
            have := hmax r hr; rw [e] at h; omega, h.2⟩⟩
      simpa [e] using hreg r (Finset.mem_insert_of_mem hr) p
    · intro r hr
      by_cases e : r = i
      · subst e
        simp [hr]
      · simp [e, hr, hout r (by simp [e, hr])]
    · have hne : ∀ r ∈ T, r ≠ i := fun r hr e => hi (e ▸ hr)
      calc ∑ r ∈ T, _ = ∑ r ∈ T, ((f (Sum.inl r) - a r) * f (Sum.inr r) +
            μ r * f (Sum.inr r) * f (Sum.inr i)) := Finset.sum_congr rfl fun r hr => by
            simp [hne r hr, hr]
            ring
        _ = _ := by
            rw [Finset.sum_add_distrib, ← Finset.sum_mul, hμsum, add_comm]
            exact hsum

end TwistsTo

end FoamCat
