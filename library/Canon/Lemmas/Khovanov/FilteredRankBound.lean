/-
The filtered Lee homology of one degree is bounded by the Khovanov homology above that level.
-/
import Canon.Lemmas.Homology.FilteredRank
import Canon.Lemmas.Khovanov.HomologyEuler
import Canon.Lemmas.Lee.GradingBounds
import Canon.Lemmas.Lee.HomologicalGrading
import Canon.Lemmas.Lee.IncidenceDegree
import Mathlib.Data.Int.Interval
import Mathlib.Order.Interval.Finset.SuccPred

/-!
# Khovanov homology above a level bounds filtered Lee homology

Lee's differential is Khovanov's plus terms that raise the quantum degree.  So the classes of Lee
homology of homological degree `i` that have a representative of quantum degree at least `a` have
a filtration whose graded pieces are subquotients of the Khovanov groups `H^{i,j}` with `a ≤ j`.

## Main results

* `FilteredRank.finrank_map_mkQ_cycles_le`: the bound for a perturbed differential.
* `KhovanovB.finrank_leeHomologyDegree_inf_leeFiltration_le`: the bound for Lee homology.
-/

namespace FilteredRank

open Module EulerPoincare

variable {K : Type*} [Field K] {X : Type*} (ht q : X → ℤ)

/-- The chains of height `k` in the degrees from `n` on. -/
abbrev atLeast (K : Type*) [Field K] (k n : ℤ) : Submodule K (X → K) :=
  supported K fun x => ht x = k ∧ n ≤ q x

/-- The rank of an image is at most that of the image of a kernel plus that of the other map. -/
theorem finrank_range_le_map_ker_add {Z V H : Type*} [AddCommGroup Z] [Module K Z]
    [FiniteDimensional K Z] [AddCommGroup V] [Module K V] [AddCommGroup H] [Module K H]
    (P : Z →ₗ[K] V) (ψ : Z →ₗ[K] H) :
    finrank K (LinearMap.range P) ≤
      finrank K ((LinearMap.ker ψ).map P) + finrank K (LinearMap.range ψ) := by
  have h1 := LinearMap.finrank_range_add_finrank_ker P
  have h2 := LinearMap.finrank_range_add_finrank_ker ψ
  have h3 := LinearMap.finrank_range_add_finrank_ker (P.domRestrict (LinearMap.ker ψ))
  have h4 : LinearMap.range (P.domRestrict (LinearMap.ker ψ)) = (LinearMap.ker ψ).map P := by
    ext y
    simp [LinearMap.domRestrict, Submodule.mem_map]
  have h5 : finrank K (LinearMap.ker (P.domRestrict (LinearMap.ker ψ))) ≤
      finrank K (LinearMap.ker P) := by
    refine LinearMap.finrank_le_finrank_of_injective
      (f := ((LinearMap.ker ψ).subtype.comp
        (LinearMap.ker (P.domRestrict (LinearMap.ker ψ))).subtype).codRestrict
          (LinearMap.ker P) fun z => z.2) fun a b h => ?_
    exact Subtype.ext (Subtype.ext (congrArg (fun w : LinearMap.ker P => (w : Z)) h))
  rw [h4] at h3
  omega

variable [Fintype X] {ht q} {d d' : (X → K) →ₗ[K] (X → K)}

omit [Fintype X] in
/-- A cycle of the perturbed differential whose part in the degree `n` is the boundary of `u` lies,
after the boundary of `u` is subtracted, in the degrees from `n + 1` on. -/
theorem sub_mem_cycles_atLeast_succ
    (hup : ∀ k n, ∀ f ∈ atLeast ht q K k n, d' f ∈ atLeast ht q K (k + 1) n)
    (hlead : ∀ k n, ∀ f ∈ atLeast ht q K k n, lead q K n (d' f) = d (lead q K n f))
    (hsq' : ∀ f, d' (d' f) = 0) {k n : ℤ} {f u : X → K} (hf : f ∈ cycles d' (atLeast ht q K k n))
    (hu : u ∈ piece ht q K (k - 1) n) (hu' : d u = lead q K n f) :
    f - d' u ∈ cycles d' (atLeast ht q K k (n + 1)) := by
  have hu1 : u ∈ atLeast ht q K (k - 1) n := fun x hx => ⟨(hu x hx).1, (hu x hx).2.ge⟩
  have hdu : d' u ∈ atLeast ht q K k n := by simpa using hup _ _ u hu1
  have h0 : lead q K n (f - d' u) = 0 := by
    rw [map_sub, hlead _ _ u hu1, lead_of_mem_piece ht q hu, hu', sub_self]
  refine ⟨?_, fun x hx => ?_⟩
  · show d' (f - d' u) = 0
    rw [map_sub, LinearMap.mem_ker.1 hf.1, hsq', sub_zero]
  · obtain ⟨h1, h2⟩ := sub_mem hf.2 hdu x hx
    refine ⟨h1, ?_⟩
    rcases lt_or_eq_of_le h2 with h3 | h3
    · omega
    · have := congrFun h0 x
      rw [lead_apply, if_pos h3.symm] at this
      exact absurd this hx

/-- **The bound for a perturbed differential.**  Let `d` keep the degree and `d'` differ from it
by terms that raise the degree.  The classes of `d'` that have a representative of height `k` in
the degrees from `n` on are at most as many as the homology of `d` in height `k` and those
degrees. -/
theorem finrank_map_mkQ_cycles_le
    (hup : ∀ k n, ∀ f ∈ atLeast ht q K k n, d' f ∈ atLeast ht q K (k + 1) n)
    (hlead : ∀ k n, ∀ f ∈ atLeast ht q K k n, lead q K n (d' f) = d (lead q K n f))
    (hsq' : ∀ f, d' (d' f) = 0) {M : ℤ} (hM : ∀ x, q x ≤ M) (k n : ℤ) :
    finrank K ((cycles d' (atLeast ht q K k n)).map (LinearMap.range d').mkQ) ≤
      ∑ j ∈ Finset.Icc n M, finrank K (cycles d (piece ht q K k j) ⧸
        boundaries d (piece ht q K k j) (piece ht q K (k - 1) j)) := by
  induction h : (M + 1 - n).toNat generalizing n with
  | zero =>
    have hbot : atLeast ht q K k n = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro f hf
      funext x
      by_contra h0
      have := (hf x h0).2
      have := hM x
      omega
    have hc : cycles d' (atLeast ht q K k n) = ⊥ := by rw [cycles, hbot, inf_bot_eq]
    rw [hc, Submodule.map_bot, finrank_bot]
    exact Nat.zero_le _
  | succ m ih =>
    have hnM : n ≤ M := by omega
    have hsum : ∑ j ∈ Finset.Icc n M, finrank K (cycles d (piece ht q K k j) ⧸
          boundaries d (piece ht q K k j) (piece ht q K (k - 1) j)) =
        finrank K (cycles d (piece ht q K k n) ⧸
          boundaries d (piece ht q K k n) (piece ht q K (k - 1) n)) +
        ∑ j ∈ Finset.Icc (n + 1) M, finrank K (cycles d (piece ht q K k j) ⧸
          boundaries d (piece ht q K k j) (piece ht q K (k - 1) j)) := by
      have hins : Finset.Icc n M = insert n (Finset.Icc (n + 1) M) := by
        ext j
        simp only [Finset.mem_insert, Finset.mem_Icc]
        omega
      rw [hins, Finset.sum_insert (by simp)]
    have hlm : ∀ f ∈ cycles d' (atLeast ht q K k n),
        lead q K n f ∈ cycles d (piece ht q K k n) := fun f hf => by
      refine ⟨?_, fun x hx => ?_⟩
      · show d (lead q K n f) = 0
        rw [← hlead k n f hf.2, LinearMap.mem_ker.1 hf.1, map_zero]
      · rw [lead_apply] at hx
        by_cases hq : q x = n
        · rw [if_pos hq] at hx
          exact ⟨(hf.2 x hx).1, hq⟩
        · exact absurd (if_neg hq) hx
    let ψ : cycles d' (atLeast ht q K k n) →ₗ[K]
        cycles d (piece ht q K k n) ⧸
          boundaries d (piece ht q K k n) (piece ht q K (k - 1) n) :=
      (Submodule.mkQ _).comp ((lead q K n).restrict hlm)
    let P : cycles d' (atLeast ht q K k n) →ₗ[K] (X → K) ⧸ LinearMap.range d' :=
      (LinearMap.range d').mkQ.comp (cycles d' (atLeast ht q K k n)).subtype
    have hP : LinearMap.range P = (cycles d' (atLeast ht q K k n)).map (LinearMap.range d').mkQ := by
      rw [LinearMap.range_comp, Submodule.range_subtype]
    have hker : (LinearMap.ker ψ).map P ≤
        (cycles d' (atLeast ht q K k (n + 1))).map (LinearMap.range d').mkQ := by
      rintro _ ⟨⟨f, hf⟩, hψ, rfl⟩
      have hψ' : (⟨lead q K n f, hlm f hf⟩ : cycles d (piece ht q K k n)) ∈
          boundaries d (piece ht q K k n) (piece ht q K (k - 1) n) :=
        (Submodule.Quotient.mk_eq_zero _).1 hψ
      obtain ⟨u, hu, hu'⟩ := Submodule.mem_map.1 (Submodule.mem_comap.1 hψ')
      refine Submodule.mem_map.2
        ⟨f - d' u, sub_mem_cycles_atLeast_succ hup hlead hsq' hf hu hu', ?_⟩
      show Submodule.Quotient.mk (f - d' u) = Submodule.Quotient.mk f
      rw [Submodule.Quotient.eq, sub_sub_cancel_left]
      exact neg_mem (LinearMap.mem_range_self d' u)
    have h1 := finrank_range_le_map_ker_add P ψ
    have h2 := Submodule.finrank_mono hker
    have h3 := Submodule.finrank_le (LinearMap.range ψ)
    have h4 := ih (n + 1) (by omega)
    rw [hP] at h1
    omega

end FilteredRank

namespace KhovanovB

open Diagram FilteredRank EulerPoincare Module

variable {D : PD}

/-- Lee's differential of a planar diagram keeps the degrees from `n` on, and its part in the
degree `n` is Khovanov's. -/
theorem leeDifferential_mem_atLeast_and_lead (hD : D.IsPlanar) (k n : ℤ)
    {f : EnhancedState D → ℚ}
    (hf : f ∈ atLeast (fun x : EnhancedState D => x.height) (fun x => x.qDegree) ℚ k n) :
    leeDifferential D f ∈
        atLeast (fun x : EnhancedState D => x.height) (fun x => x.qDegree) ℚ (k + 1) n ∧
      lead (fun x : EnhancedState D => x.qDegree) ℚ n (leeDifferential D f) =
        differential ℚ D (lead (fun x : EnhancedState D => x.qDegree) ℚ n f) := by
  refine ⟨fun y hy => ?_, funext fun y => ?_⟩
  · rw [leeDifferential_apply] at hy
    obtain ⟨x, -, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy
    have h1 : x.height = k := (hf x (left_ne_zero_of_mul hx)).1
    have h2 : n ≤ x.qDegree := (hf x (left_ne_zero_of_mul hx)).2
    have hne : leeIncidence D x y ≠ 0 := fun h0 => hx (by rw [h0, Int.cast_zero, mul_zero])
    obtain ⟨h3, h4⟩ := degree_of_leeIncidence_ne_zero hD hne
    show y.height = k + 1 ∧ n ≤ y.qDegree
    omega
  · rw [lead_apply, leeDifferential_apply, differential_apply]
    by_cases hy : y.qDegree = n
    · rw [if_pos hy]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [lead_apply]
      by_cases hx : x.qDegree = n
      · rw [if_pos hx, leeIncidence_eq_incidence hD x y (by omega)]
      · rw [if_neg hx, zero_mul]
        by_contra hne
        have h2 : n ≤ x.qDegree := (hf x (left_ne_zero_of_mul hne)).2
        have hinc : leeIncidence D x y ≠ 0 := fun h0 => hne (by rw [h0, Int.cast_zero, mul_zero])
        rcases (degree_of_leeIncidence_ne_zero hD hinc).2 with h3 | h3 <;> omega
    · rw [if_neg hy]
      refine (Finset.sum_eq_zero fun x _ => ?_).symm
      rw [lead_apply]
      by_cases hx : x.qDegree = n
      · have h0 : incidence D x y = 0 := by
          by_contra hinc
          have := (incidence_ne_zero hD hinc).2
          omega
        rw [h0, Int.cast_zero, mul_zero]
      · rw [if_neg hx, zero_mul]

/-- **Filtered Lee homology is bounded by Khovanov homology above the level.**  The classes of
homological degree `i` in the term `a` of the filtration of Lee homology span at most as many
dimensions as the rational Khovanov groups `H^{i,j}` with `a ≤ j` together, `M` being any bound of
the quantum degrees. -/
theorem finrank_leeHomologyDegree_inf_leeFiltration_le (D : PD) (o : D.Orientation) {i a M : ℤ}
    (hM : ∀ x : EnhancedState D, x.qDegree
      + ((Finset.univ.filter fun c => D.sign o c = 1).card : ℤ)
      - 2 * ((Finset.univ.filter fun c => D.sign o c = -1).card : ℤ) ≤ M) :
    finrank ℚ ↥(leeHomologyDegree D o i ⊓ leeFiltration D o a) ≤
      ∑ j ∈ Finset.Icc a M, finrank ℚ (homology ℚ D o i j) := by
  set p : ℤ := ((Finset.univ.filter fun c => D.sign o c = 1).card : ℤ) with hp
  set m : ℤ := ((Finset.univ.filter fun c => D.sign o c = -1).card : ℤ) with hm
  let ht : EnhancedState D → ℤ := fun x => x.height
  let qd : EnhancedState D → ℤ := fun x => x.qDegree
  let W := (cycles (leeDifferential D) (atLeast ht qd ℚ (i + m) (a - p + 2 * m))).map
    (LinearMap.range (leeDifferential D)).mkQ
  let ι : LeeHomology D →ₗ[ℚ] (EnhancedState D → ℚ) ⧸ LinearMap.range (leeDifferential D) :=
    Submodule.mapQ _ _ (leeCycles D).subtype le_rfl
  have hι : Function.Injective ι := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ v
    exact (Submodule.Quotient.mk_eq_zero _).2
      ((Submodule.Quotient.mk_eq_zero (LinearMap.range (leeDifferential D)) (x := z.1)).1 hv)
  have hle : (leeHomologyDegree D o i ⊓ leeFiltration D o a).map ι ≤ W := by
    rintro _ ⟨v, ⟨hvd, hvf⟩, rfl⟩
    obtain ⟨z, hz, rfl⟩ := Submodule.mem_map.1 hvf
    have hzq : ∀ x, (z : EnhancedState D → ℚ) x ≠ 0 → a ≤ x.qDegree + p - 2 * m :=
      (mem_qFiltration_iff D o a _).1 hz
    have hpart : leeHomologyPart D (i + m) (Submodule.Quotient.mk z : LeeHomology D) =
        Submodule.Quotient.mk z := leeHomologyPart_of_mem o hvd
    refine Submodule.mem_map.2 ⟨heightPart D (i + m) z,
      ⟨heightPart_mem_ker _ z.2, fun x hx => ?_⟩, ?_⟩
    · rw [heightPart_apply] at hx
      by_cases hh : x.height = i + m
      · rw [if_pos hh] at hx
        have := hzq x hx
        exact ⟨hh, by dsimp only [qd]; omega⟩
      · exact absurd (if_neg hh) hx
    · exact congrArg ι hpart
  have hb := finrank_map_mkQ_cycles_le (ht := ht) (q := qd) (d := differential ℚ D)
    (d' := leeDifferential D)
    (fun k n f hf => (leeDifferential_mem_atLeast_and_lead D.isPlanar k n hf).1)
    (fun k n f hf => (leeDifferential_mem_atLeast_and_lead D.isPlanar k n hf).2)
    (leeDifferential_leeDifferential_of_isPlanar D.isPlanar)
    (M := M - p + 2 * m) (fun x => by have := hM x; dsimp only [qd]; omega) (i + m)
    (a - p + 2 * m)
  calc finrank ℚ ↥(leeHomologyDegree D o i ⊓ leeFiltration D o a)
      = finrank ℚ ↥((leeHomologyDegree D o i ⊓ leeFiltration D o a).map ι) :=
        (Submodule.equivMapOfInjective ι hι _).finrank_eq
    _ ≤ finrank ℚ W := Submodule.finrank_mono hle
    _ ≤ _ := hb
    _ = ∑ j ∈ Finset.Icc a M, finrank ℚ (homology ℚ D o i j) := by
      refine Finset.sum_nbij' (fun j => j + p - 2 * m) (fun j => j - p + 2 * m)
        (fun j hj => by simp only [Finset.mem_Icc] at hj ⊢; omega)
        (fun j hj => by simp only [Finset.mem_Icc] at hj ⊢; omega)
        (fun j _ => by ring) (fun j _ => by ring) (fun j _ => ?_)
      rw [finrank_homology, ← hp, ← hm, show j + p - 2 * m + (-p + 2 * m) = j by ring]
      rfl

end KhovanovB
