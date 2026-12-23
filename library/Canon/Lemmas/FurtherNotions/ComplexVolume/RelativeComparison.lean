/-
Comparison of equivariant chain maps that agree on a subcomplex.
-/
import Canon.Lemmas.Homology.EquivariantComparison

/-!
# Comparison relative to a subcomplex

Let a group act freely on the bases of a chain complex, and let two equivariant chain maps to an
exact augmented complex agree on a stable part `B` of the bases that is closed under boundaries.
They are equivariantly homotopic by a homotopy that vanishes on `B`. So every invariant map that
kills boundaries takes the same value on the two images of a chain whose boundary is carried, in
the coinvariants, by `B`.

## Main results

* `EquivariantChain.exists_homotopy_of_eqOn`: the homotopy.
* `EquivariantChain.value_eq_of_eqOn`: equality of the values.
-/

open Finsupp

namespace EquivariantChain

variable {G : Type*} [Group G] {S : ℕ → Type*} [∀ n, MulAction G (S n)] {T : ℕ → Type*}
  [∀ n, AddCommGroup (T n)] [∀ n, DistribMulAction G (T n)]
  {d : ∀ n, S (n + 1) → S n →₀ ℤ} {δ : ∀ n, T (n + 1) →+ T n} {ε : T 0 →+ ℤ}

/-- Two equivariant chain maps with the same augmentation that agree on a stable part of the bases,
closed under boundaries, are equivariantly homotopic by a homotopy that vanishes on this part. -/
theorem exists_homotopy_of_eqOn (hd : ∀ n (g : G) s, d n (g • s) = mapDomain (g • ·) (d n s))
    (hdd : ∀ n s, linearCombination ℤ (d n) (d (n + 1) s) = 0)
    (hfree : ∀ n (g : G) (s : S n), g • s = s → g = 1)
    (hδ : ∀ n (g : G) t, δ n (g • t) = g • δ n t)
    (hexact : ∀ n t, δ n t = 0 → ∃ u, δ (n + 1) u = t)
    (hexact₀ : ∀ t, ε t = 0 → ∃ u, δ 0 u = t)
    {f f' : ∀ n, S n → T n} (hf : IsChainMap (G := G) d δ f)
    (hf' : IsChainMap (G := G) d δ f') (hε : ∀ s, ε (f' 0 s) = ε (f 0 s))
    (B : ∀ n, Set (S n)) (hB : ∀ n (g : G) s, s ∈ B n → g • s ∈ B n)
    (hBd : ∀ n, ∀ s ∈ B (n + 1), ∀ r ∈ (d n s).support, r ∈ B n)
    (hagree : ∀ n, ∀ s ∈ B n, f' n s = f n s) :
    ∃ h : ∀ n, S n → T (n + 1), (∀ n (g : G) s, h n (g • s) = g • h n s) ∧
      (∀ n, ∀ s ∈ B n, h n s = 0) ∧
      (∀ s, δ 0 (h 0 s) = f' 0 s - f 0 s) ∧
      ∀ n s, δ (n + 1) (h (n + 1) s) =
        f' (n + 1) s - f (n + 1) s - linearCombination ℤ (h n) (d n s) := by
  have hB' : ∀ n (g : G) s, g • s ∈ B n → s ∈ B n := fun n g s h => by
    simpa only [inv_smul_smul] using hB n g⁻¹ _ h
  obtain ⟨h₀, hh₀, hh₀'⟩ :=
    exists_equivariant_section (G := G) (fun s t => δ 0 t = f' 0 s - f 0 s ∧ (s ∈ B 0 → t = 0))
    (fun g s t h => ⟨by rw [hδ, h.1, hf.equivariant, hf'.equivariant, smul_sub],
      fun hs => by rw [h.2 (hB' 0 g s hs), smul_zero]⟩) fun s => by
      by_cases h : s ∈ B 0
      · exact ⟨0, ⟨by rw [map_zero, hagree 0 s h, sub_self], fun _ => rfl⟩, fun g _ => smul_zero g⟩
      · obtain ⟨t, ht⟩ := hexact₀ (f' 0 s - f 0 s) (by rw [map_sub, hε, sub_self])
        exact ⟨t, ⟨ht, fun hs => absurd hs h⟩, fun g hg => by rw [hfree 0 g s hg, one_smul]⟩
  let R : ∀ n, (S n → T (n + 1)) → S (n + 1) → T (n + 1) := fun n a s =>
    f' (n + 1) s - f (n + 1) s - linearCombination ℤ a (d n s)
  let Good : ∀ n, (S n → T (n + 1)) → Prop := fun n a =>
    ((∀ (g : G) s, a (g • s) = g • a s) ∧ ∀ s ∈ B n, a s = 0) ∧ ∀ s, δ n (R n a s) = 0
  have good₀ : Good 0 h₀ := ⟨⟨hh₀, fun s hs => (hh₀' s).2 hs⟩, fun s => by
    rw [map_sub, map_sub, hf.comm, hf'.comm]
    have : ∀ z, δ 0 (linearCombination ℤ h₀ z) =
        linearCombination ℤ (f' 0) z - linearCombination ℤ (f 0) z := fun z => by
      induction z using Finsupp.induction_linear with
      | zero => simp
      | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, map_add]; abel
      | single x m => simp [linearCombination_single, (hh₀' _).1, smul_sub]
    rw [this, sub_self]⟩
  have step : ∀ n (a : {a : S n → T (n + 1) // Good n a}),
      ∃ b : {b : S (n + 1) → T (n + 2) // Good (n + 1) b},
        ∀ s, δ (n + 1) (b.1 s) = R n a.1 s := fun n a => by
    have hR0 : ∀ s ∈ B (n + 1), R n a.1 s = 0 := fun s hs => by
      simp only [R]
      rw [hagree (n + 1) s hs, sub_self, zero_sub, neg_eq_zero, linearCombination_apply]
      exact Finset.sum_eq_zero fun r hr =>
        smul_eq_zero_of_right _ (a.2.1.2 r (hBd n s hs r hr))
    obtain ⟨b, hb, hb'⟩ :=
      exists_equivariant_section (G := G)
      (fun s t => δ (n + 1) t = R n a.1 s ∧ (s ∈ B (n + 1) → t = 0))
      (fun g s t h => ⟨by
        rw [hδ, h.1]
        simp only [R]
        rw [hd, linearCombination_mapDomain_smul a.1 a.2.1.1, hf.equivariant, hf'.equivariant,
          smul_sub, smul_sub], fun hs => by rw [h.2 (hB' _ g s hs), smul_zero]⟩)
      fun s => by
        by_cases h : s ∈ B (n + 1)
        · exact ⟨0, ⟨by rw [map_zero, hR0 s h], fun _ => rfl⟩, fun g _ => smul_zero g⟩
        · obtain ⟨t, ht⟩ := hexact n _ (a.2.2 s)
          exact ⟨t, ⟨ht, fun hs => absurd hs h⟩, fun g hg => by rw [hfree _ g s hg, one_smul]⟩
    refine ⟨⟨b, ⟨hb, fun s hs => (hb' s).2 hs⟩, fun s => ?_⟩, fun s => (hb' s).1⟩
    have key : ∀ z, δ (n + 1) (linearCombination ℤ b z) = linearCombination ℤ (f' (n + 1)) z -
        linearCombination ℤ (f (n + 1)) z -
          linearCombination ℤ a.1 (linearCombination ℤ (d n) z) := fun z => by
      induction z using Finsupp.induction_linear with
      | zero => simp
      | add x y hx hy => simp only [map_add, hx, hy]; abel
      | single x m => simp [linearCombination_single, (hb' _).1, R, smul_sub]
    simp only [R]
    rw [map_sub, map_sub, hf.comm, hf'.comm, key, hdd, map_zero, sub_zero, sub_self]
  choose next hnext using step
  let H : ∀ n, {a : S n → T (n + 1) // Good n a} := fun n =>
    Nat.rec ⟨h₀, good₀⟩ (fun n a => next n a) n
  exact ⟨fun n => (H n).1, fun n => (H n).2.1.1, fun n => (H n).2.1.2, fun s => (hh₀' s).1,
    fun n s => hnext n (H n) s⟩

/-- **Comparison relative to a subcomplex.** Two equivariant chain maps that agree on a stable part
of the bases, closed under boundaries, give the same value of an invariant map that kills
boundaries, on every chain whose boundary is carried by this part in the coinvariants. -/
theorem value_eq_of_eqOn (hd : ∀ n (g : G) s, d n (g • s) = mapDomain (g • ·) (d n s))
    (hdd : ∀ n s, linearCombination ℤ (d n) (d (n + 1) s) = 0)
    (hfree : ∀ n (g : G) (s : S n), g • s = s → g = 1)
    (hδ : ∀ n (g : G) t, δ n (g • t) = g • δ n t)
    (hexact : ∀ n t, δ n t = 0 → ∃ u, δ (n + 1) u = t)
    (hexact₀ : ∀ t, ε t = 0 → ∃ u, δ 0 u = t)
    {f f' : ∀ n, S n → T n} (hf : IsChainMap (G := G) d δ f)
    (hf' : IsChainMap (G := G) d δ f') (hε : ∀ s, ε (f' 0 s) = ε (f 0 s))
    (B : ∀ n, Set (S n)) (hB : ∀ n (g : G) s, s ∈ B n → g • s ∈ B n)
    (hBd : ∀ n, ∀ s ∈ B (n + 1), ∀ r ∈ (d n s).support, r ∈ B n)
    (hagree : ∀ n, ∀ s ∈ B n, f' n s = f n s)
    {A : Type*} [AddCommGroup A] {n : ℕ} (V : T (n + 1) →+ A)
    (hV : ∀ (g : G) t, V (g • t) = V t) (hVδ : ∀ t, V (δ (n + 1) t) = 0)
    {c : S (n + 1) →₀ ℤ}
    (hc : ∀ q ∈ (mapDomain (Quotient.mk'' : S n → MulAction.orbitRel.Quotient G (S n))
      (linearCombination ℤ (d n) c)).support, ∃ s ∈ B n, Quotient.mk'' s = q) :
    V (linearCombination ℤ (f' (n + 1)) c) = V (linearCombination ℤ (f (n + 1)) c) := by
  obtain ⟨h, hh, hh0, -, hh'⟩ :=
    exists_homotopy_of_eqOn hd hdd hfree hδ hexact hexact₀ hf hf' hε B hB hBd hagree
  have key : ∀ z : S (n + 1) →₀ ℤ, V (linearCombination ℤ (f' (n + 1)) z) -
      V (linearCombination ℤ (f (n + 1)) z) =
        linearCombination ℤ (fun s => V (h n s)) (linearCombination ℤ (d n) z) := fun z => by
    induction z using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [map_add, ← hx, ← hy]; abel
    | single x m =>
      have h1 : V (f' (n + 1) x) - V (f (n + 1) x) = V (linearCombination ℤ (h n) (d n x)) := by
        have := congrArg V (hh' n x)
        rw [hVδ, map_sub, map_sub] at this
        exact (sub_eq_zero.1 this.symm)
      have h2 : V (linearCombination ℤ (h n) (d n x)) =
          linearCombination ℤ (fun s => V (h n s)) (d n x) :=
        apply_linearCombination ℤ V.toIntLinearMap (h n) (d n x)
      simp only [linearCombination_single, map_smul, map_zsmul, ← smul_sub, h1, h2]
  let W : MulAction.orbitRel.Quotient G (S n) → A := Quotient.lift (fun s => V (h n s))
    fun a b hab => by
      obtain ⟨g, rfl⟩ := MulAction.orbitRel_apply.mp hab
      show V (h n (g • b)) = V (h n b)
      rw [hh, hV]
  have hW : ∀ z : S n →₀ ℤ, linearCombination ℤ (fun s => V (h n s)) z =
      linearCombination ℤ W (mapDomain (Quotient.mk'' : S n → _) z) := fun z => by
    rw [linearCombination_mapDomain]
    rfl
  rw [← sub_eq_zero, key, hW, linearCombination_apply]
  refine Finset.sum_eq_zero fun q hq => smul_eq_zero_of_right _ ?_
  obtain ⟨s, hs, rfl⟩ := hc q hq
  exact (congrArg V (hh0 n s hs)).trans (map_zero V)

end EquivariantChain
