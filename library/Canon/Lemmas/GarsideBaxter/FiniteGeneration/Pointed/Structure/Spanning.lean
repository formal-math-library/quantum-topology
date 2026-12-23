import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Pointed.Linked.Basis
import Canon.Lemmas.QuantumGroup.PBW.OrderedMonomials

/-!
# Spanning by monomials with bounded exponents

Let the components of a linking have bases of ordered monomials in elements `v r`.  In a
realisation where each power `v r ^ N r` becomes a combination of group elements, the products of
the monomials with exponents below `N`, times the group elements, span the image of the universal
realisation.

## Main statements

* `Linking.IsRealisation.K_mul_lift`: a group element passes a polynomial by scaling it.
* `Linking.ComponentBases.toHom_mem_span_of_reduces`: the spanning when the monomials of the
  components reduce.
* `Linking.ComponentBases.toHom_mem_span_restricted`: the spanning for ordered monomials.
-/

noncomputable section

open FreeAlgebra

namespace GarsideBaxter.FiniteGeneration.Pointed

/-- An ordered product of eigenvectors of a scaling is an eigenvector of it. -/
theorem exists_scaleHom_prod_ofFn {k ι : Type*} [Field k] (c : ι → k) {m : ℕ}
    {u : Fin m → FreeAlgebra k ι} (hu : ∀ r, ∃ t : k, scaleHom c (u r) = t • u r) :
    ∃ t : k, scaleHom c (List.ofFn u).prod = t • (List.ofFn u).prod := by
  induction m with
  | zero => exact ⟨1, by simp⟩
  | succ m ih =>
    obtain ⟨s, hs⟩ := ih fun r => hu r.succ
    obtain ⟨t, ht⟩ := hu 0
    exact ⟨t * s, by rw [List.ofFn_succ, List.prod_cons, map_mul, ht, hs, smul_mul_smul_comm]⟩

/-- The span of the image of a monoid is closed under products. -/
theorem mul_mem_span_range {k M A : Type*} [CommSemiring k] [Monoid M] [Semiring A] [Algebra k A]
    (K : M →* A) {y z : A} (hy : y ∈ Submodule.span k (Set.range K))
    (hz : z ∈ Submodule.span k (Set.range K)) : y * z ∈ Submodule.span k (Set.range K) := by
  refine (Submodule.span_mul_span k (Set.range K) (Set.range K)).trans_le ?_
    (Submodule.mul_mem_mul hy hz)
  refine Submodule.span_mono ?_
  rintro _ ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩
  exact ⟨a * b, map_mul K a b⟩

namespace Linking

variable {k ι Γ A : Type*} [Field k] [CommGroup Γ] [DecidableEq ι] [Ring A] [Algebra k A]
  {D : Datum k Γ ι} {S : Linking D} {n : ℕ} {K : Γ →* A} {x : ι → A}

/-- A group element passes a polynomial by scaling it. -/
theorem IsRealisation.K_mul_lift (h : S.IsRealisation n K x) (a : Γ) (u : FreeAlgebra k ι) :
    K a * lift k x u = lift k x (scaleHom (fun j => (D.χ j a : k)) u) * K a := by
  induction u using FreeAlgebra.induction with
  | grade0 r => simp only [AlgHom.commutes, Algebra.commutes]
  | grade1 j => simp [h.K_mul a j]
  | mul u v hu hv => rw [map_mul, ← mul_assoc, hu, mul_assoc, hv, map_mul, map_mul, mul_assoc]
  | add u v hu hv => simp only [map_add, mul_add, add_mul, hu, hv]

/-- Combinations of group elements pass an eigenvector of the scalings. -/
theorem IsRealisation.exists_mul_lift_eq (h : S.IsRealisation n K x) {z : A}
    (hz : z ∈ Submodule.span k (Set.range K)) {u : FreeAlgebra k ι}
    (hu : ∀ c : ι → k, ∃ r : k, scaleHom c u = r • u) :
    ∃ z' ∈ Submodule.span k (Set.range K), z * lift k x u = lift k x u * z' := by
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨a, rfl⟩ := hz
    obtain ⟨r, hr⟩ := hu fun j => (D.χ j a : k)
    exact ⟨r • K a, Submodule.smul_mem _ r (Submodule.subset_span ⟨a, rfl⟩),
      by rw [h.K_mul_lift, hr, map_smul, smul_mul_assoc, mul_smul_comm]⟩
  | zero => exact ⟨0, zero_mem _, by simp⟩
  | add z₁ z₂ _ _ h₁ h₂ =>
    obtain ⟨w₁, hw₁, e₁⟩ := h₁
    obtain ⟨w₂, hw₂, e₂⟩ := h₂
    exact ⟨w₁ + w₂, add_mem hw₁ hw₂, by rw [add_mul, e₁, e₂, mul_add]⟩
  | smul c z _ h' =>
    obtain ⟨w, hw, e⟩ := h'
    exact ⟨c • w, Submodule.smul_mem _ c hw, by rw [smul_mul_assoc, e, mul_smul_comm]⟩

/-- An ordered product reduces to the one with exponents below `N`. -/
theorem IsRealisation.exists_prod_ofFn_eq (h : S.IsRealisation n K x) {m : ℕ}
    {v : Fin m → FreeAlgebra k ι} {N : Fin m → ℕ}
    (hv : ∀ r (c : ι → k), ∃ t : k, scaleHom c (v r) = t • v r)
    (hz : ∀ r, lift k x (v r) ^ N r ∈ Submodule.span k (Set.range K)) (e : Fin m → ℕ) :
    ∃ z ∈ Submodule.span k (Set.range K), lift k x (List.ofFn fun r => v r ^ e r).prod =
      lift k x (List.ofFn fun r => v r ^ (e r % N r)).prod * z := by
  induction m with
  | zero => exact ⟨1, Submodule.subset_span ⟨1, map_one K⟩, by simp⟩
  | succ m ih =>
    obtain ⟨z', hz', he⟩ := ih (fun r => hv r.succ) (fun r => hz r.succ) fun r => e r.succ
    have hpow : (lift k x (v 0) ^ N 0) ^ (e 0 / N 0) ∈ Submodule.span k (Set.range K) := by
      induction e 0 / N 0 with
      | zero => exact Submodule.subset_span ⟨1, by rw [map_one, pow_zero]⟩
      | succ d ih' =>
        rw [pow_succ]
        exact mul_mem_span_range K ih' (hz 0)
    obtain ⟨z, hz0, ez⟩ := h.exists_mul_lift_eq hpow
      (u := (List.ofFn fun r : Fin m => v r.succ ^ (e r.succ % N r.succ)).prod) fun c =>
        exists_scaleHom_prod_ofFn c fun r => by
          obtain ⟨t, ht⟩ := hv r.succ c
          exact ⟨t ^ (e r.succ % N r.succ), by rw [map_pow, ht, smul_pow]⟩
    refine ⟨z * z', mul_mem_span_range K hz0 hz', ?_⟩
    rw [List.ofFn_succ, List.prod_cons, map_mul, he, List.ofFn_succ, List.prod_cons, map_mul,
      map_pow, map_pow]
    have hsplit : lift k x (v 0) ^ e 0 =
        lift k x (v 0) ^ (e 0 % N 0) * (lift k x (v 0) ^ N 0) ^ (e 0 / N 0) := by
      rw [← pow_mul, ← pow_add, Nat.mod_add_div]
    rw [hsplit]
    simp only [mul_assoc]
    rw [← mul_assoc _ _ z', ez, mul_assoc]

namespace ComponentBases

variable [Fintype ι]

section

variable {σ : Type*} [Fintype σ] (P : ComponentBases S σ) {N : σ → ℕ}

/-- A product of monomials below a level reduces to the one with exponents below `N` when the
monomials of the components do. -/
theorem exists_word_eq (h : S.IsRealisation n K x)
    (hred : ∀ l α, ∃ z ∈ Submodule.span k (Set.range K), lift k x (P.mono (P.partOf l α)) =
      lift k x (P.mono (P.partOf l fun r => α r % N r)) * z) (α : σ → ℕ) (l : ℕ) :
    ∃ z ∈ Submodule.span k (Set.range K), lift k x (P.word l α) =
      lift k x (P.word l fun r => α r % N r) * z := by
  induction l with
  | zero => exact ⟨1, Submodule.subset_span ⟨1, map_one K⟩, by simp [word]⟩
  | succ l ih =>
    obtain ⟨z₂, hz₂, e₂⟩ := ih
    obtain ⟨z₁, hz₁, e₁⟩ := hred l α
    obtain ⟨z, hz', ez⟩ := h.exists_mul_lift_eq hz₁ (u := P.word l fun r => α r % N r) fun c =>
      ⟨_, P.scaleHom_word c l _⟩
    refine ⟨z * z₂, mul_mem_span_range K hz' hz₂, ?_⟩
    rw [word, map_mul, e₁, e₂, word, map_mul]
    simp only [mul_assoc]
    rw [← mul_assoc z₁, ez, mul_assoc]

/-- **The spanning.**  If the monomials of the components reduce to those with exponents below `N`,
the products with exponents below `N`, times the group, span the image of the universal
realisation. -/
theorem toHom_mem_span_of_reduces (h : S.IsRealisation n K x) (hN : ∀ r, 0 < N r)
    (hred : ∀ l α, ∃ z ∈ Submodule.span k (Set.range K), lift k x (P.mono (P.partOf l α)) =
      lift k x (P.mono (P.partOf l fun r => α r % N r)) * z) (a : S.LinkedAlgebra n) :
    h.toHom a ∈ Submodule.span k (Set.range fun p : ((r : σ) → Fin (N r)) × Γ =>
      lift k x (P.word n fun r => p.1 r) * K p.2) := by
  have htop : a ∈ Submodule.span k (Set.range (P.linkedBasis n)) := (P.linkedBasis n).mem_span a
  induction htop using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨⟨α, μ⟩, rfl⟩ := hy
    rw [linkedBasis_apply, map_mul, h.toHom_group, h.toHom_lift_gen]
    obtain ⟨z, hz', e⟩ := P.exists_word_eq h hred α.1 n
    rw [e, mul_assoc]
    have hzK := mul_mem_span_range K hz' (Submodule.subset_span ⟨μ, rfl⟩)
    generalize z * K μ = w at hzK
    induction hzK using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨b, rfl⟩ := hw
      exact Submodule.subset_span ⟨(fun r => ⟨α.1 r % N r, Nat.mod_lt _ (hN r)⟩, b), rfl⟩
    | zero => simp
    | add w w' _ _ hw hw' => rw [mul_add]; exact add_mem hw hw'
    | smul c w _ hw => rw [mul_smul_comm]; exact Submodule.smul_mem _ c hw
  | zero => simp
  | add y y' _ _ hy hy' => rw [map_add]; exact add_mem hy hy'
  | smul c y _ hy => rw [map_smul]; exact Submodule.smul_mem _ c hy

end

variable {m : ℕ} (P : ComponentBases S (Fin m)) {v : Fin m → FreeAlgebra k ι} {N : Fin m → ℕ}

/-- The factors of an ordered monomial are eigenvectors of the scalings. -/
theorem scaleHom_factor (hmono : ∀ α, P.mono α = (List.ofFn fun r => v r ^ α r).prod)
    (c : ι → k) (r : Fin m) :
    scaleHom c (v r) = (∏ i, c i ^ P.deg r i) • v r := by
  have h1 : ∀ {p : ℕ} (w : Fin p → FreeAlgebra k ι) (r : Fin p),
      (List.ofFn fun s => w s ^ (Pi.single r 1 : Fin p → ℕ) s).prod = w r := fun w r => by
    rw [QuantumGroup.OrderedMonomial.prod_ofFn_eq_of_ne _ r fun s hs => by
      rw [Pi.single_eq_of_ne hs, pow_zero], Pi.single_eq_same, pow_one]
  have h := P.scale_mono c (Pi.single r 1)
  rw [hmono, h1] at h
  rw [h]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single r (fun s _ hs => by rw [Pi.single_eq_of_ne hs, zero_mul]) (by simp),
    Pi.single_eq_same, one_mul]

/-- The spanning for ordered monomials in elements `v r` whose powers `v r ^ N r` become
combinations of group elements. -/
theorem toHom_mem_span_restricted (h : S.IsRealisation n K x) (hN : ∀ r, 0 < N r)
    (hmono : ∀ α, P.mono α = (List.ofFn fun r => v r ^ α r).prod)
    (hz : ∀ r, lift k x (v r) ^ N r ∈ Submodule.span k (Set.range K)) (a : S.LinkedAlgebra n) :
    h.toHom a ∈ Submodule.span k (Set.range fun p : ((r : Fin m) → Fin (N r)) × Γ =>
      lift k x (P.word n fun r => p.1 r) * K p.2) := by
  refine P.toHom_mem_span_of_reduces h hN (fun l α => ?_) a
  obtain ⟨z, hz', e⟩ := h.exists_prod_ofFn_eq (fun r c => ⟨_, P.scaleHom_factor hmono c r⟩) hz
    (P.partOf l α)
  refine ⟨z, hz', ?_⟩
  have hmod : P.partOf l (fun r => α r % N r) = fun r => P.partOf l α r % N r := funext fun r => by
    simp only [partOf, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    split_ifs <;> simp
  rw [hmono, e, hmono, hmod]

end ComponentBases

end Linking

end GarsideBaxter.FiniteGeneration.Pointed
