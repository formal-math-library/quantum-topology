/-
Lemmas only: highest weight vectors and the words of lowering operators.
-/
import Canon.QuantumGroup.LusztigRep
import Canon.Lemmas.QuantumGroup.LusztigRep.BraidMap
import Canon.Lemmas.QuantumGroup.LusztigRep.Fraction
import Canon.Lemmas.QuantumGroup.Reducibility.Semisimple

/-!
# The span of the lowered vectors of a highest weight vector

Where the differences `q^n - 1`, `n ≠ 0`, become units, the divided powers are multiples of
powers, so the vectors that the words in the `F_i` make from a highest weight vector span a
subspace stable under the whole integral form.  It is everything if the vector generates, and
over a field it is then simple: a proper stable subspace is zero.

## Main results

* `FloerLinks.Webster.baseChange_mem_lowerSpan`: stability.
* `FloerLinks.Webster.lowerSpan_eq_top`: generation by the words.
* `FloerLinks.Webster.eq_bot_of_stable`: simplicity over a field.
-/

universe u

open scoped TensorProduct

noncomputable section

namespace FloerLinks.Webster

open QuantumGroup

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {k : Type u} [CommRing k] {q : kˣ}
  (R : Type*) [CommRing R] [Algebra k R] (X : LusztigRep G k q)

/-- The vector made by the `F_i` of a list applied in turn, the first one first. -/
def lowerWord (L : List I) (v : X.V) : X.V :=
  L.foldl (fun x i => X.ρ (RestrictedUq.F G.latticeDatum k q i 1) x) v

/-- The span after extension of scalars of the vectors made by the words in the `F_i`. -/
def lowerSpan (v : X.V) : Submodule R (R ⊗[k] X.V) :=
  Submodule.span R (Set.range fun L : List I => (1 : R) ⊗ₜ[k] lowerWord X L v)

/-- A longer word applies one more operator. -/
theorem lowerWord_concat (L : List I) (i : I) (v : X.V) :
    lowerWord X (L ++ [i]) v = X.ρ (RestrictedUq.F G.latticeDatum k q i 1) (lowerWord X L v) := by
  rw [lowerWord, List.foldl_append]
  rfl

/-- A word lowers the weight by its roots. -/
theorem lowerWord_mem_weight {x : Λ} {v : X.V} (hv : v ∈ X.weight x) (L : List I) :
    lowerWord X L v ∈ X.weight (x - (L.map G.root).sum) := by
  induction L using List.reverseRecOn with
  | nil => simpa [lowerWord] using hv
  | append_singleton L i ih =>
    have h := X.F_mem i 1 _ _ ih
    rw [one_smul, sub_sub] at h
    rw [lowerWord_concat, List.map_append, List.sum_append]
    simpa using h

/-- The words are in their span. -/
theorem tmul_lowerWord_mem (L : List I) (v : X.V) :
    (1 : R) ⊗ₜ[k] lowerWord X L v ∈ lowerSpan R X v :=
  Submodule.subset_span ⟨L, rfl⟩

variable {R X}

/-- Where the `q^n - 1` are units, so are the quantum factorials. -/
theorem isUnit_algebraMap_qFactorial
    (hR : ∀ m : ℕ, m ≠ 0 → IsUnit (algebraMap k R (((q ^ m : kˣ) : k) - 1))) {d : ℕ} (hd : d ≠ 0)
    (n : ℕ) : IsUnit (algebraMap k R (qFactorial (q ^ d) n)) := by
  rw [qFactorial, map_prod]
  refine IsUnit.prod_iff.2 fun j _ => ?_
  set v := q ^ d
  have h : algebraMap k R (((v : k) - ((v⁻¹ : kˣ) : k)) * qInt v ((j : ℤ) + 1)) =
      algebraMap k R (((v ^ (-((j : ℤ) + 1)) : kˣ) : k) *
        ((((q ^ (2 * d * (j + 1)) : kˣ) : k)) - 1)) := by
    congr 1
    rw [sub_inv_mul_qInt, mul_sub, mul_one, ← Units.val_mul]
    congr 2
    rw [show q ^ (2 * d * (j + 1)) = v ^ ((2 * (j + 1) : ℕ) : ℤ) by
      rw [zpow_natCast, ← pow_mul]; congr 1; ring, ← zpow_add]
    congr 1
    push_cast
    ring
  refine isUnit_of_mul_isUnit_right (x := algebraMap k R ((v : k) - ((v⁻¹ : kˣ) : k))) ?_
  rw [← map_mul, h, map_mul]
  exact ((Units.isUnit _).map _).mul (hR _ (by simp [hd]))

variable {x : Λ} {v : X.V} (hv : v ∈ X.weight x)
  (hE : ∀ i, X.ρ (RestrictedUq.E G.latticeDatum k q i 1) v = 0)
  (hR : ∀ m : ℕ, m ≠ 0 → IsUnit (algebraMap k R (((q ^ m : kˣ) : k) - 1)))

/-- Whatever maps the words into the span maps the span into it. -/
theorem map_mem_lowerSpan {f : Module.End R (R ⊗[k] X.V)}
    (h : ∀ L, f ((1 : R) ⊗ₜ[k] lowerWord X L v) ∈ lowerSpan R X v) {z : R ⊗[k] X.V}
    (hz : z ∈ lowerSpan R X v) : f z ∈ lowerSpan R X v := by
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨L, rfl⟩ := hz
    exact h L
  | zero => simp
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | smul c a _ ha => rw [map_smul]; exact Submodule.smul_mem _ c ha

/-- The span is stable under `F_i`. -/
theorem F_mem_lowerSpan (i : I) {z : R ⊗[k] X.V} (hz : z ∈ lowerSpan R X v) :
    (X.ρ (RestrictedUq.F G.latticeDatum k q i 1)).baseChange R z ∈ lowerSpan R X v :=
  map_mem_lowerSpan (fun L => by
    rw [LinearMap.baseChange_tmul, ← lowerWord_concat]
    exact tmul_lowerWord_mem R X _ v) hz

include hv hE in
/-- The span is stable under `E_i`. -/
theorem E_mem_lowerSpan (i : I) {z : R ⊗[k] X.V} (hz : z ∈ lowerSpan R X v) :
    (X.ρ (RestrictedUq.E G.latticeDatum k q i 1)).baseChange R z ∈ lowerSpan R X v := by
  refine map_mem_lowerSpan (fun L => ?_) hz
  rw [LinearMap.baseChange_tmul]
  induction L using List.reverseRecOn with
  | nil => simp [lowerWord, hE i]
  | append_singleton L j ih =>
    have hF := F_mem_lowerSpan j ih
    rw [LinearMap.baseChange_tmul, ← Module.End.mul_apply, ← map_mul] at hF
    rw [lowerWord_concat, ← Module.End.mul_apply, ← map_mul]
    by_cases hij : i = j
    · subst hij
      rw [sub_eq_iff_eq_add.1 (RestrictedUq.E_mul_F_sub G.latticeDatum k q i), map_add,
        LinearMap.add_apply, TensorProduct.tmul_add,
        X.kBinomial_apply i 0 1 _ _ (lowerWord_mem_weight X hv L), TensorProduct.tmul_smul,
        ← algebraMap_smul R]
      exact add_mem (Submodule.smul_mem _ _ (tmul_lowerWord_mem R X L v)) hF
    · rwa [RestrictedUq.E_mul_F_comm G.latticeDatum k q hij]

/-- A power of an operator stabilising a submodule stabilises it. -/
theorem pow_apply_mem {A M : Type*} [Semiring A] [AddCommMonoid M] [Module A M]
    {p : Submodule A M} {f : Module.End A M} (hf : ∀ z ∈ p, f z ∈ p) (n : ℕ) {z : M}
    (hz : z ∈ p) : (f ^ n) z ∈ p := by
  induction n generalizing z with
  | zero => exact hz
  | succ n ih => rw [pow_succ, Module.End.mul_apply]; exact ih (hf z hz)

include hv hE hR in
/-- **The span is stable under the whole integral form.** -/
theorem baseChange_mem_lowerSpan (b : RestrictedUq G.latticeDatum k q) {z : R ⊗[k] X.V}
    (hz : z ∈ lowerSpan R X v) : (X.ρ b).baseChange R z ∈ lowerSpan R X v := by
  let φ : RestrictedUq G.latticeDatum k q →ₐ[k] Module.End R (R ⊗[k] X.V) :=
    (Module.End.baseChangeHom k R X.V).comp X.ρ
  have hdiv : ∀ (a : RestrictedUq G.latticeDatum k q) (b : RestrictedUq G.latticeDatum k q)
      (c : k) (n : ℕ), a ^ n = c • b → IsUnit (algebraMap k R c) →
      (∀ z ∈ lowerSpan R X v, φ a z ∈ lowerSpan R X v) →
      ∀ z ∈ lowerSpan R X v, φ b z ∈ lowerSpan R X v := fun a b c n hab hc ha z hz => by
    have h := pow_apply_mem ha n hz
    rw [← map_pow, hab, map_smul, LinearMap.smul_apply, ← algebraMap_smul R] at h
    exact (Submodule.smul_mem_iff_of_isUnit _ hc).1 h
  suffices ∀ z ∈ lowerSpan R X v, φ b z ∈ lowerSpan R X v from this z hz
  clear hz z
  have hb : b ∈ Algebra.adjoin k
      (Set.range (fun p : I × ℕ => RestrictedUq.E G.latticeDatum k q p.1 p.2) ∪
        Set.range (fun p : I × ℕ => RestrictedUq.F G.latticeDatum k q p.1 p.2) ∪
        Set.range (RestrictedUq.K G.latticeDatum k q)) := by
    rw [RestrictedUq.adjoin_generators]
    trivial
  induction hb using Algebra.adjoin_induction with
  | mem b hb =>
    rcases hb with (⟨⟨i, m⟩, rfl⟩ | ⟨⟨i, m⟩, rfl⟩) | ⟨μ, rfl⟩
    · exact hdiv _ _ _ m (RestrictedUq.E_one_pow G.latticeDatum k q i m)
        (isUnit_algebraMap_qFactorial hR (G.cartan.d_pos i).ne' m)
        fun z hz => E_mem_lowerSpan hv hE i hz
    · exact hdiv _ _ _ m (RestrictedUq.F_one_pow G.latticeDatum k q i m)
        (isUnit_algebraMap_qFactorial hR (G.cartan.d_pos i).ne' m)
        fun z hz => F_mem_lowerSpan i hz
    · intro z hz
      refine map_mem_lowerSpan (fun L => ?_) hz
      show (X.ρ _).baseChange R _ ∈ _
      rw [LinearMap.baseChange_tmul, X.K_apply μ _ _ (lowerWord_mem_weight X hv L),
        TensorProduct.tmul_smul, ← algebraMap_smul R]
      exact Submodule.smul_mem _ _ (tmul_lowerWord_mem R X L v)
  | algebraMap r =>
    intro z hz
    rw [AlgHom.commutes, Module.algebraMap_end_apply, ← algebraMap_smul R]
    exact Submodule.smul_mem _ _ hz
  | add a b _ _ iha ihb =>
    intro z hz
    rw [map_add, LinearMap.add_apply]
    exact add_mem (iha z hz) (ihb z hz)
  | mul a b _ _ iha ihb =>
    intro z hz
    rw [map_mul, Module.End.mul_apply]
    exact iha _ (ihb z hz)

include hv hE hR in
/-- **The words span everything** if the highest weight vector generates. -/
theorem lowerSpan_eq_top (hgen : Function.Surjective fun a => X.ρ a v) :
    lowerSpan R X v = ⊤ := by
  refine eq_top_iff.2 fun z _ => ?_
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => exact add_mem (ha trivial) (hb trivial)
  | tmul c u =>
    obtain ⟨a, rfl⟩ := hgen u
    have h := Submodule.smul_mem _ c
      (baseChange_mem_lowerSpan hv hE hR a (tmul_lowerWord_mem R X [] v))
    rwa [LinearMap.baseChange_tmul, TensorProduct.smul_tmul', smul_eq_mul, mul_one] at h

/-- **Over a field a proper stable subspace is zero**, if `q` is not a root of unity and a
highest weight vector of dominant weight generates. -/
theorem eq_bot_of_stable {L : Type*} [Field L] [Algebra k L] {qL : Lˣ}
    (hqL : (qL : L) = algebraMap k L q) (hq : ∀ n : ℕ, n ≠ 0 → qL ^ n ≠ 1)
    [Module.Finite k X.V] {n : I → ℕ} (hx : ∀ i, G.coroot i x = n i) (hv : v ∈ X.weight x)
    (hE : ∀ i, X.ρ (RestrictedUq.E G.latticeDatum k q i 1) v = 0)
    (hgen : Function.Surjective fun a => X.ρ a v) {Z : Submodule L (L ⊗[k] X.V)}
    (hZE : ∀ i, ∀ z ∈ Z, (X.ρ (RestrictedUq.E G.latticeDatum k q i 1)).baseChange L z ∈ Z)
    (hZF : ∀ i, ∀ z ∈ Z, (X.ρ (RestrictedUq.F G.latticeDatum k q i 1)).baseChange L z ∈ Z)
    (hZK : ∀ μ, ∀ z ∈ Z, (X.ρ (RestrictedUq.K G.latticeDatum k q μ)).baseChange L z ∈ Z)
    (hne : Z ≠ ⊤) : Z = ⊥ := by
  classical
  let W := L ⊗[k] X.V
  have hq' : ∀ i, ((qL ^ G.cartan.d i : Lˣ) : L) - (((qL ^ G.cartan.d i)⁻¹ : Lˣ) : L) ≠ 0 :=
    fun i => QuantumGroup.val_pow_sub_inv_ne_zero hq (G.cartan.d_pos i)
  let σ := RestrictedUq.fractionRep G.latticeDatum q hqL hq' X.ρ
  let τ := σ.comp (Uq.ofRootLattice qL G.latticeDatum)
  let _ : Module (Uq L qL (RootDatum.rootLattice G.cartan)) W :=
    Module.compHom W τ.toRingHom
  have hsmul : ∀ (u : Uq L qL (RootDatum.rootLattice G.cartan)) (z : W), u • z = τ u z :=
    fun _ _ => rfl
  have : IsScalarTower L (Uq L qL (RootDatum.rootLattice G.cartan)) W :=
    ⟨fun c u z => by rw [hsmul, hsmul, map_smul, LinearMap.smul_apply]⟩
  let z₀ : W := (1 : L) ⊗ₜ[k] v
  have hLR : ∀ m : ℕ, m ≠ 0 → IsUnit (algebraMap k L (((q ^ m : kˣ) : k) - 1)) := fun m hm => by
    rw [isUnit_iff_ne_zero, map_sub, map_one, sub_ne_zero, Units.val_pow_eq_pow_val, map_pow,
      ← hqL, ← Units.val_pow_eq_pow_val]
    exact fun h => hq m hm (Units.ext h)
  have htop := lowerSpan_eq_top (R := L) hv hE hLR hgen
  by_cases hz0 : z₀ = 0
  · have hle : lowerSpan L X v ≤ Z := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨w, rfl⟩
      induction w using List.reverseRecOn with
      | nil => show z₀ ∈ Z; rw [hz0]; exact zero_mem _
      | append_singleton w i ih =>
        have h := hZF i _ ih
        rw [LinearMap.baseChange_tmul, ← lowerWord_concat] at h
        exact h
    exact absurd (top_le_iff.1 (htop ▸ hle)) hne
  have hprim : Uq.IsPrimitive qL (RootDatum.rootLattice G.cartan) z₀
      (fun i => ((qL ^ ((G.cartan.d i : ℤ) * (n i : ℤ)) : Lˣ) : L)) n :=
    { E_smul := fun i => by
        rw [hsmul, AlgHom.comp_apply, Uq.ofRootLattice_E, RestrictedUq.fractionRep_E,
          LinearMap.baseChange_tmul, hE]
        exact TensorProduct.tmul_zero _ _
      K_smul := fun i => by
        rw [hsmul, AlgHom.comp_apply, Uq.ofRootLattice_K, LatticeDatum.rootLattice_root,
          Uq.rootSum_single_one, RestrictedUq.fractionRep_K, LinearMap.baseChange_tmul,
          X.K_apply _ x v hv, TensorProduct.tmul_smul, ← algebraMap_smul L,
          RestrictedUq.algebraMap_val_zpow q hqL, G.latticeDatum_root, AddMonoidHom.smul_apply,
          hx i, smul_eq_mul]
      sq := fun i => by
        rw [← Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_mul]
        congr 2
        push_cast
        ring }
  have hroot : AddSubgroup.closure (Set.range (RootDatum.rootLattice G.cartan).root) = ⊤ := by
    have h := closure_range_single_one (I := I)
    convert h using 3
    exact funext fun i => LatticeDatum.rootLattice_root G.cartan i
  have hsimple := Uq.isSimpleModule_span_singleton G.isFiniteType hq hroot hprim hz0
  let S := Submodule.span (Uq L qL (RootDatum.rootLattice G.cartan)) {z₀}
  -- the simple module is everything, as it contains the words
  have hS : ∀ z : W, z ∈ S := by
    have hsc : ∀ (c : L) (z : W), z ∈ S → c • z ∈ S := fun c z hz => by
      have h := S.smul_mem (algebraMap L (Uq L qL (RootDatum.rootLattice G.cartan)) c) hz
      rwa [algebraMap_smul (R := L) (A := Uq L qL (RootDatum.rootLattice G.cartan)) c z] at h
    intro z
    have hz : z ∈ lowerSpan L X v := htop ▸ Submodule.mem_top
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨w, rfl⟩ := hz
      induction w using List.reverseRecOn with
      | nil => exact Submodule.subset_span rfl
      | append_singleton w i ih =>
        have h := S.smul_mem (Uq.F L qL (RootDatum.rootLattice G.cartan) i) ih
        rw [hsmul, AlgHom.comp_apply, Uq.ofRootLattice_F, RestrictedUq.fractionRep_F,
          LinearMap.baseChange_tmul, ← lowerWord_concat] at h
        exact h
    | zero => exact S.zero_mem
    | add a b _ _ ha hb => exact S.add_mem ha hb
    | smul c a _ ha => exact hsc c a ha
  have hτ : ∀ u, ∀ z ∈ Z, τ u z ∈ Z := fun u => by
    induction u using Uq.induction_on with
    | algebraMap r =>
      intro z hz
      rw [AlgHom.commutes, Module.algebraMap_end_apply]
      exact Z.smul_mem r hz
    | E i =>
      intro z hz
      rw [AlgHom.comp_apply, Uq.ofRootLattice_E, RestrictedUq.fractionRep_E]
      exact hZE i z hz
    | F i =>
      intro z hz
      rw [AlgHom.comp_apply, Uq.ofRootLattice_F, RestrictedUq.fractionRep_F]
      exact hZF i z hz
    | K μ =>
      intro z hz
      rw [AlgHom.comp_apply, Uq.ofRootLattice_K, RestrictedUq.fractionRep_K]
      exact hZK _ z hz
    | add a b iha ihb =>
      intro z hz
      rw [map_add, LinearMap.add_apply]
      exact Z.add_mem (iha z hz) (ihb z hz)
    | mul a b iha ihb =>
      intro z hz
      rw [map_mul, Module.End.mul_apply]
      exact iha _ (ihb z hz)
  let P : Submodule (Uq L qL (RootDatum.rootLattice G.cartan)) W :=
    { carrier := Z
      zero_mem' := Z.zero_mem
      add_mem' := Z.add_mem
      smul_mem' := fun u z hz => by rw [hsmul]; exact hτ u z hz }
  have hPS : P = ⊥ := by
    by_contra hne'
    have h : P = S :=
      ((isSimpleModule_iff_isAtom.1 hsimple).le_iff.1
        (show P ≤ S from fun z _ => hS z)).resolve_left hne'
    exact hne (eq_top_iff.2 fun z _ => h.ge (hS z))
  exact (Submodule.eq_bot_iff _).2 fun z hz => (Submodule.mem_bot _).1 (hPS.le hz)

end FloerLinks.Webster
