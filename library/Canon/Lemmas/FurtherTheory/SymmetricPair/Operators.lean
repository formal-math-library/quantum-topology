/-
Operators on integrable modules that satisfy the Serre relations, and reduced words.
-/
import Canon.Lemmas.QuantumGroup.IntegrableRep.FinitelyGenerated
import Canon.Lemmas.QuantumGroup.QuantumWeyl.WeightModule
import Canon.Lemmas.QuantumGroup.RootVectorMap
import Canon.Lemmas.QuantumGroup.SymmetricPair.BraidWord

/-!
# Operators of Serre type do not depend on the reduced word

Let `M` be an integrable module over a quantum group of finite type and let `Y` be an operator on
`M` that commutes with the `F_j`, has a weight for the `K_j` and satisfies the quantum Serre
relations with the `E_j`, as multiplication by one more generator `E_i` of a larger quantum group
does.  The formula of the braid group action for `T_j (E_i)` then defines an operator `Y_w` for each
word `w`.

## Main results

* `FurtherTheory.SymmetricPair.eq_of_wordProd_eq`: `Y_w` depends only on the element of the Weyl
  group of the reduced word `w`.

## Implementation notes

On the sum of two finite-dimensional submodules `N` and `P` with `Y N ⊆ P` the symmetries `T_j` of
Lusztig are defined.  They conjugate `Y`, as a map from `N` to `P`, into `Y_w`, and they satisfy the
braid relations.
-/

namespace FurtherTheory.SymmetricPair

open QuantumGroup Finsupp

/-- Elements `f i` of a monoid with `f b · f l = f m · f b` whenever `b ++ [l]` is reduced and `b`
sends `α_l` to `α_m` have the same product along two reduced words with the same product. -/
theorem prod_map_eq_of_forall_append_singleton {I : Type*} {C : CartanDatum I} {G : Type*}
    [Monoid G] {f : I → G}
    (hf : ∀ {b : List I} {l m : I}, C.IsReducedWord (b ++ [l]) →
      C.wordProd b (single l 1) = single m 1 →
        ((b ++ [l]).map f).prod = ((m :: b).map f).prod)
    {u v : List I} (hu : C.IsReducedWord u) (hv : C.IsReducedWord v)
    (h : C.wordProd u = C.wordProd v) : (u.map f).prod = (v.map f).prod := by
  induction u using List.reverseRecOn generalizing v with
  | nil => rw [List.eq_nil_of_length_eq_zero (l := v) (Nat.le_zero.mp (hv [] h))]
  | append_singleton u a ih =>
    have hu' : C.IsReducedWord u := CartanDatum.IsReducedWord.of_append_left C hu
    have hneg : C.wordProd v (single a 1) ≤ 0 := by
      rw [← h, CartanDatum.wordProd_append_singleton, AddMonoidHom.comp_apply,
        CartanDatum.rootLatticeReflection_single_self, single_neg, map_neg, neg_nonpos]
      exact CartanDatum.IsReducedWord.wordProd_single_nonneg_of_append C hu
    obtain ⟨p, l, r, rfl, hr⟩ := C.exists_split_of_wordProd_nonpos v hneg
    have hrred : C.IsReducedWord r :=
      CartanDatum.IsReducedWord.of_append_right C (u := p ++ [l]) (by simpa using hv)
    have hra : C.IsReducedWord (r ++ [a]) := CartanDatum.IsReducedWord.append_singleton C hrred a
      (hr ▸ single_nonneg.mpr zero_le_one)
    have hprod : C.wordProd (p ++ r) = C.wordProd u := by
      refine CartanDatum.wordProd_comp_right_cancel (C := C) (x := [a]) ?_
      rw [← CartanDatum.wordProd_append, ← CartanDatum.wordProd_append, h, List.append_assoc,
        CartanDatum.wordProd_append, C.wordProd_append_singleton_eq_cons r a l hr,
        ← CartanDatum.wordProd_append]
    have hlen : (p ++ r).length = u.length := by
      have h1 := hu _ h.symm
      have h2 := hv _ h
      simp only [List.length_append, List.length_cons, List.length_nil] at h1 h2 ⊢
      omega
    rw [List.map_append, List.prod_append, ih hu' (hu'.of_wordProd_eq hprod hlen) hprod.symm,
      List.map_append, List.prod_append, mul_assoc, ← List.prod_append, ← List.map_append,
      hf hra hr, ← List.prod_append, ← List.map_append]

section Weights

variable {I : Type*} {C : CartanDatum I} {k : Type*} [Field k] {q : kˣ}
  {M : Type*} [AddCommGroup M] [Module k M]
  [Module (Uq k q (RootDatum.rootLattice C)) M]
  [IsScalarTower k (Uq k q (RootDatum.rootLattice C)) M]
  {M' : Type*} [AddCommGroup M'] [Module k M']
  [Module (Uq k q (RootDatum.rootLattice C)) M']
  [IsScalarTower k (Uq k q (RootDatum.rootLattice C)) M']

/-- A homomorphism out of a sum of weight spaces has its values in the sum of the weight spaces. -/
theorem map_mem_iSup_weightSpace (f : M →ₗ[Uq k q (RootDatum.rootLattice C)] M')
    (h : ⨆ wt, weightSpace q (RootDatum.rootLattice C) M wt = ⊤) (x : M) :
    f x ∈ ⨆ wt, weightSpace q (RootDatum.rootLattice C) M' wt :=
  Submodule.iSup_induction _ (motive := fun x => f x ∈ _) (h ▸ Submodule.mem_top : x ∈ _)
    (fun wt _ hy => Submodule.mem_iSup_of_mem wt (map_mem_weightSpace f hy)) (by simp)
    fun y z hy hz => by rw [map_add]; exact add_mem hy hz

/-- The product of two sums of weight spaces is the sum of its weight spaces. -/
theorem iSup_weightSpace_prod
    (h : ⨆ wt, weightSpace q (RootDatum.rootLattice C) M wt = ⊤)
    (h' : ⨆ wt, weightSpace q (RootDatum.rootLattice C) M' wt = ⊤) :
    ⨆ wt, weightSpace q (RootDatum.rootLattice C) (M × M') wt = ⊤ := by
  refine eq_top_iff.2 fun x _ => ?_
  have h1 := add_mem (map_mem_iSup_weightSpace (LinearMap.inl _ M M') h x.1)
    (map_mem_iSup_weightSpace (LinearMap.inr _ M M') h' x.2)
  simpa using h1

end Weights

section Operators

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type*} [Field k]
  {q : kˣ} {σ : RatFunc ℚ →+* k} {M : Type*} [AddCommGroup M] [Module k M]
  [Module (Uq k q (RootDatum.rootLattice C)) M]
  [IsScalarTower k (Uq k q (RootDatum.rootLattice C)) M]

/-- A finitely generated submodule of an integrable module has finite dimension. -/
theorem finiteDimensional_of_fg (hC : C.IsFiniteType) (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    (hM : ⨆ x : I → ℤ, weightSpace q (RootDatum.rootLattice C) M (C.weight x) = ⊤)
    (hE : ∀ i (v : M), ∃ n : ℕ, Uq.E k q (RootDatum.rootLattice C) i ^ n • v = 0)
    (hF : ∀ i (v : M), ∃ n : ℕ, Uq.F k q (RootDatum.rootLattice C) i ^ n • v = 0)
    {N : Submodule (Uq k q (RootDatum.rootLattice C)) M} (hN : N.FG) :
    FiniteDimensional k N := by
  have : Module.Finite (Uq k q (RootDatum.rootLattice C)) N := Module.Finite.iff_fg.2 hN
  have hM' : ⨆ wt ∈ Set.range C.weight, weightSpace q (RootDatum.rootLattice C) M wt = ⊤ := by
    rw [iSup_range, hM]
  refine Uq.finiteDimensional_of_finite hC hq ?_ (fun i v => ?_) fun i v => ?_
  · rw [← iSup_weightSpace_submodule hq hM' N, iSup_range]
  · obtain ⟨n, hn⟩ := hE i v
    exact ⟨n, Subtype.ext hn⟩
  · obtain ⟨n, hn⟩ := hF i v
    exact ⟨n, Subtype.ext hn⟩

/-- **Independence of the word.**  Let the operator `Y []` on an integrable module in finite type
commute with the `F_j`, have the weight `-r` for the `K_j` and satisfy the quantum Serre relations
with the `E_j`, and let `Y (w ++ [j])` be given by `Y w` and `T_w (E_j)` as in the braid group
action.  Then `Y u = Y v` for reduced words `u` and `v` with the same product. -/
theorem eq_of_wordProd_eq (hσ : σ RatFunc.X = q) (hC : C.IsFiniteType)
    (hM : ⨆ x : I → ℤ, weightSpace q (RootDatum.rootLattice C) M (C.weight x) = ⊤)
    (hE : ∀ i (v : M), ∃ n : ℕ, Uq.E k q (RootDatum.rootLattice C) i ^ n • v = 0)
    (hF : ∀ i (v : M), ∃ n : ℕ, Uq.F k q (RootDatum.rootLattice C) i ^ n • v = 0)
    {r : I → ℕ} {Y : List I → Module.End k M}
    (hYF : ∀ j x, Y [] (Uq.F k q (RootDatum.rootLattice C) j • x) =
      Uq.F k q (RootDatum.rootLattice C) j • Y [] x)
    (hYK : ∀ j x, Uq.K k q (RootDatum.rootLattice C) (single j 1) • Y [] x =
      ((q ^ C.d j : kˣ) : k) ^ (-(r j : ℤ)) •
        Y [] (Uq.K k q (RootDatum.rootLattice C) (single j 1) • x))
    (hYS : ∀ j x, ∑ s ∈ Finset.range (r j + 2), (-1 : k) ^ s •
      (dividedPowerB (q ^ C.d j) (Uq.E k q (RootDatum.rootLattice C) j) (r j + 1 - s) •
        Y [] (dividedPowerB (q ^ C.d j) (Uq.E k q (RootDatum.rootLattice C) j) s • x)) = 0)
    (hY : ∀ w j x, Y (w ++ [j]) x = ∑ s ∈ Finset.range (r j + 1),
      ((-1 : k) ^ s * ((q ^ C.d j : kˣ) : k) ^ (-(s : ℤ))) •
        (dividedPowerB (q ^ C.d j) (Uq.braidImageE k q C w j) (r j - s) •
          Y w (dividedPowerB (q ^ C.d j) (Uq.braidImageE k q C w j) s • x)))
    {u v : List I} (hu : C.IsReducedWord u) (hv : C.IsReducedWord v)
    (h : C.wordProd u = C.wordProd v) : Y u = Y v := by
  have hq := Uq.pow_ne_one_of_map_X hσ
  have hfd := fun {N : Submodule (Uq k q (RootDatum.rootLattice C)) M} =>
    finiteDimensional_of_fg (N := N) hC hq hM hE hF
  have hM' : ⨆ wt, weightSpace q (RootDatum.rootLattice C) M wt = ⊤ :=
    eq_top_iff.2 (hM ▸ iSup_le fun x => le_iSup _ (C.weight x))
  have hsub : ∀ N : Submodule (Uq k q (RootDatum.rootLattice C)) M,
      ⨆ wt, weightSpace q (RootDatum.rootLattice C) N wt = ⊤ := fun N => by
    simpa using iSup_weightSpace_submodule hq (S := Set.univ) (by simpa using hM') N
  ext m
  let N : Submodule (Uq k q (RootDatum.rootLattice C)) M := Submodule.span _ {m}
  have hNfd : FiniteDimensional k N := hfd (Submodule.fg_span_singleton m)
  obtain ⟨S, hS⟩ := (Submodule.fg_iff_finiteDimensional (N.restrictScalars k)).2 hNfd
  let P : Submodule (Uq k q (RootDatum.rootLattice C)) M := Submodule.span _ (Y [] '' S)
  have hPfd : FiniteDimensional k P := hfd (Submodule.fg_span (S.finite_toSet.image _))
  have hNP : ∀ n : N, Y [] n ∈ P := fun n => by
    have hn : (n : M) ∈ Submodule.span k (S : Set M) := hS ▸ n.2
    have h1 := Submodule.mem_map_of_mem (f := Y []) hn
    rw [Submodule.map_span] at h1
    exact Submodule.span_le_restrictScalars k _ _ h1
  let X : Module.End k (N × P) := LinearMap.inr k N P ∘ₗ
    (((Y []) ∘ₗ (N.restrictScalars k).subtype).codRestrict (P.restrictScalars k) hNP) ∘ₗ
      LinearMap.fst k N P
  have hX : ∀ x : N × P, ((X x).1 = 0) ∧ ((X x).2 : M) = Y [] x.1 := fun x => ⟨rfl, rfl⟩
  let ρ : Uq k q (RootDatum.rootLattice C) →ₐ[k] Module.End k (N × P) := Algebra.lsmul k k _
  choose Q hQ using Uq.exists_isSl2WeightModule (C := C) (M := N × P) hq
    (iSup_weightSpace_prod (hsub N) (hsub P))
  let T : I → Module.End k (N × P) := fun j => braidElt (q ^ C.d j)
    (dividedPowerB (q ^ C.d j) (ρ (Uq.E k q (RootDatum.rootLattice C) j)))
    (dividedPowerB (q ^ C.d j) (ρ (Uq.F k q (RootDatum.rootLattice C) j))) (Q j)
  have hT : ∀ j y, T j * ρ y = ρ (Uq.braid k q hC hq j y) * T j := fun j y =>
    Uq.braidElt_mul_map_eq_map_braid hC hq j (hQ j) y
  have hTX : ∀ j, T j * X = (∑ s ∈ Finset.range (r j + 1),
      ((-1 : k) ^ s * ((q ^ C.d j : kˣ) : k) ^ (-(s : ℤ))) •
        (ρ (dividedPowerB (q ^ C.d j) (Uq.E k q (RootDatum.rootLattice C) j) (r j - s)) * X *
          ρ (dividedPowerB (q ^ C.d j) (Uq.E k q (RootDatum.rootLattice C) j) s))) * T j := by
    intro j
    simp only [map_dividedPower]
    refine (hQ j).braidElt_mul_of_commute_F (r j) ?_ ?_ ?_
    · refine LinearMap.ext fun x => Prod.ext ?_ (Subtype.ext ?_)
      · simp [hX]
      · simpa [hX, ρ] using hYF j x.1
    · refine LinearMap.ext fun x => Prod.ext ?_ (Subtype.ext ?_)
      · simp [hX]
      · simpa [hX, ρ] using hYK j x.1
    · simp only [← map_dividedPower]
      refine LinearMap.ext fun x => Prod.ext ?_ (Subtype.ext ?_)
      · simp [hX, Prod.fst_sum]
      · simpa [hX, ρ, Prod.snd_sum] using hYS j x.1
  have key : ∀ w : List I, ∃ Z : Module.End k (N × P),
      (w.map T).prod * X = Z * (w.map T).prod ∧ ∀ x : N × P, ((Z x).2 : M) = Y w x.1 := by
    intro w
    induction w using List.reverseRecOn with
    | nil => exact ⟨X, by simp, fun x => (hX x).2⟩
    | append_singleton w j ih =>
      obtain ⟨Z, hZ, hZY⟩ := ih
      refine ⟨∑ s ∈ Finset.range (r j + 1),
        ((-1 : k) ^ s * ((q ^ C.d j : kˣ) : k) ^ (-(s : ℤ))) •
          (ρ (dividedPowerB (q ^ C.d j) (Uq.braidImageE k q C w j) (r j - s)) * Z *
            ρ (dividedPowerB (q ^ C.d j) (Uq.braidImageE k q C w j) s)), ?_, fun x => ?_⟩
      · have hdp : ∀ n : ℕ, (w.map T).prod *
            ρ (dividedPowerB (q ^ C.d j) (Uq.E k q (RootDatum.rootLattice C) j) n) =
            ρ (dividedPowerB (q ^ C.d j) (Uq.braidImageE k q C w j) n) * (w.map T).prod := by
          intro n
          have h1 := map_dividedPower_of_commRing (Uq.braidWord k q hC hq w).toAlgHom (q ^ C.d j)
            (Uq.E k q (RootDatum.rootLattice C) j) n
          rw [Uq.prod_map_mul_map_eq hC hq hT, Uq.braidImageE_eq_braidWord hC hq]
          exact congrArg (fun z => ρ z * _) h1
        rw [List.map_append, List.prod_append, List.map_singleton, List.prod_singleton, mul_assoc,
          hTX, ← mul_assoc, ← mul_assoc]
        congr 1
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [mul_smul_comm, smul_mul_assoc, ← mul_assoc, ← mul_assoc, hdp, mul_assoc _ _ X, hZ,
          ← mul_assoc, mul_assoc _ _ (ρ _), hdp, mul_assoc, mul_assoc, mul_assoc]
      · simp [hY, hZY, ρ, Prod.snd_sum]
  have hT' : ∀ w : List I, IsUnit (w.map T).prod := fun w => List.prod_isUnit fun t ht => by
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp ht
    exact Uq.isUnit_braidElt hQ (fun _ => rfl) i
  have huv : (u.map T).prod = (v.map T).prod :=
    prod_map_eq_of_forall_append_singleton (fun hb hb' =>
      Uq.prod_map_braidElt_append_singleton hQ (fun _ => rfl) hC hσ hb hb') hu hv h
  obtain ⟨Z, hZ, hZY⟩ := key u
  obtain ⟨Z', hZ', hZY'⟩ := key v
  have hZZ : Z = Z' := (hT' u).mul_right_cancel (by rw [← hZ, huv, hZ'])
  have hm := hZY (⟨m, Submodule.mem_span_singleton_self m⟩, 0)
  rw [hZZ, hZY'] at hm
  exact hm.symm

end Operators

end FurtherTheory.SymmetricPair
