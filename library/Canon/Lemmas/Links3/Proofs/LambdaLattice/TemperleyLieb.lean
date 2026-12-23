import Canon.Lemmas.Checks.LambdaLattice.TemperleyLiebJones
import Canon.Lemmas.SmallIndexSubfactors.StandardInvariantClass
import Canon.Lemmas.TemperleyLieb.MarkovProperty

/-!
# The Temperley–Lieb lattice of the proofs and its trace

Some proofs use a λ-lattice `LambdaLattice.temperleyLieb n`, built inside the tensor powers of the
`n × n` matrices, and its trace `LambdaLattice.tlTr n`.

## Main results

* `Published3.Links.isomorphic_temperleyLieb_iff`: the λ-lattices isomorphic to it are the
  Temperley–Lieb–Jones λ-lattices of modulus `n`.
* `Published3.Links.tlTr_agreement`: its algebras are images of the Temperley–Lieb algebras with
  loop value `n`, and its trace is the Markov trace divided by `n ^ k` on `k` strands.
-/

namespace Published3.Links

open LambdaLattice TemperleyLiebB

/-- **The Temperley–Lieb lattice.** A λ-lattice is isomorphic to the lattice of the proofs exactly
when it is Temperley–Lieb–Jones and of modulus `n`. -/
theorem isomorphic_temperleyLieb_iff {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄]
    [StarModule ℂ 𝔄] (L : CommutingSquareLattice 𝔄) (n : ℕ) [NeZero n] :
    L.Isomorphic (temperleyLieb n).toCommutingSquareLattice ↔
      L.IsTemperleyLiebJones ∧ L.modulus = n :=
  ⟨fun h => ⟨SmallIndexSubfactors.isTemperleyLiebJones_of_isomorphic h.symm
      (Checks.TemperleyLiebJones.isTemperleyLiebJones_temperleyLieb n), h.modulus_eq⟩,
    fun h => Checks.TemperleyLiebJones.isomorphic_temperleyLieb h.1 h.2⟩

variable (n : ℕ) [NeZero n]

/-- The Jones projections of the lattice, multiplied by the modulus, satisfy the relations of the
diagrams with one cup and one cap. -/
theorem exists_algHom_temperleyLieb (k : ℕ) : ∃ φ : TL ℂ (n : ℂ) k →ₐ[ℂ] TensorTower.tlTop n,
    ∀ (i : ℕ) (hi : i + 1 < k), φ (TL.gen ℂ n i hi) = (n : ℂ) • (temperleyLieb n).e (i + 1) := by
  have hn : (n : ℂ) ≠ 0 := NeZero.ne _
  have hm : (((temperleyLieb n).modulus : ℝ) : ℂ) = n := by
    simp [temperleyLieb]
  refine TL.exists_algHom_of_relations (fun i => (n : ℂ) • (temperleyLieb n).e (i + 1))
    (fun i _ => ?_) (fun i j _ _ hij => ?_) fun i j _ _ hij => ?_
  · have h := ((temperleyLieb n).e_isStarProjection (i + 1) i.succ_pos).isIdempotentElem
    rw [smul_mul_smul_comm, h.eq, smul_smul]
  · have h : (temperleyLieb n).e (i + 1) * (temperleyLieb n).e (j + 1) *
        (temperleyLieb n).e (i + 1) = ((n : ℂ)⁻¹ ^ 2) • (temperleyLieb n).e (i + 1) := by
      rw [← hm]
      rcases hij with rfl | rfl
      · exact (temperleyLieb n).e_succ_mul_e_mul_e_succ (j + 1) j.succ_pos
      · exact (temperleyLieb n).e_mul_e_succ_mul_e (i + 1) i.succ_pos
    rw [smul_mul_smul_comm, smul_mul_smul_comm, h, smul_smul]
    congr 1
    field_simp
  · rw [smul_mul_smul_comm, smul_mul_smul_comm,
      (temperleyLieb n).e_mul_comm (i + 1) (j + 1) i.succ_pos (by omega)]

omit [NeZero n] in
/-- Two homomorphisms from a Temperley–Lieb algebra agree if they agree on the generators. -/
theorem temperleyLieb_algHom_ext {k : ℕ} {A : Type*} [Semiring A] [Algebra ℂ A]
    {φ ψ : TL ℂ (n : ℂ) k →ₐ[ℂ] A}
    (h : ∀ (i : ℕ) (hi : i + 1 < k), φ (TL.gen ℂ n i hi) = ψ (TL.gen ℂ n i hi)) : φ = ψ := by
  refine AlgHom.ext_of_adjoin_eq_top TL.adjoin_gen_eq_top ?_
  rintro _ ⟨i, hi, rfl⟩
  exact h i hi

/-- The algebra `A 0 k` of the lattice is the image of the Temperley–Lieb algebra on `k` strands. -/
theorem mem_alg_temperleyLieb_iff {k : ℕ} {φ : TL ℂ (n : ℂ) k →ₐ[ℂ] TensorTower.tlTop n}
    (hφ : ∀ (i : ℕ) (hi : i + 1 < k),
      φ (TL.gen ℂ n i hi) = (n : ℂ) • (temperleyLieb n).e (i + 1)) (y : TensorTower.tlTop n) :
    y ∈ (temperleyLieb n).alg 0 k ↔ ∃ x, φ x = y := by
  have hn : (n : ℂ) ≠ 0 := NeZero.ne _
  constructor
  · intro hy
    have h : ∀ z ∈ StarAlgebra.adjoin ℂ {a | ∃ j, 1 ≤ j ∧ j + 1 ≤ k ∧ a = (temperleyLieb n).e j},
        z ∈ φ.range := by
      intro z hz
      rw [← StarSubalgebra.mem_toSubalgebra, StarAlgebra.adjoin_toSubalgebra] at hz
      refine Algebra.adjoin_le ?_ hz
      have he : ∀ j, 1 ≤ j → j + 1 ≤ k → (temperleyLieb n).e j ∈ φ.range := fun j h1 h2 => by
        obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
        refine ⟨(n : ℂ)⁻¹ • TL.gen ℂ n i h2, ?_⟩
        change φ _ = _
        rw [map_smul, hφ i h2, smul_smul, inv_mul_cancel₀ hn, one_smul]
      rintro a (⟨j, h1, h2, rfl⟩ | ⟨j, h1, h2, h⟩)
      · exact he j h1 h2
      · rw [star_eq_iff_star_eq, ((temperleyLieb n).e_isStarProjection j h1).isSelfAdjoint.star_eq]
          at h
        exact h ▸ he j h1 h2
    exact h y (temperleyLieb_alg_le_adjoin n k hy)
  · rintro ⟨x, rfl⟩
    have hx : x ∈ (⊤ : Subalgebra ℂ (TL ℂ (n : ℂ) k)) := Algebra.mem_top
    rw [← TL.adjoin_gen_eq_top] at hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨i, hi, rfl⟩ := hx
      rw [hφ i hi]
      exact SMulMemClass.smul_mem _ (e_mem_alg_zero _ i.succ_pos hi)
    | algebraMap c => rw [AlgHom.commutes]; exact algebraMap_mem _ c
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy

/-- **The trace of the Temperley–Lieb lattice.** The algebra `A 0 k` of the lattice is the image of
the Temperley–Lieb algebra on `k` strands with loop value `n`, whose generators go to `n` times the
Jones projections, and the trace of the lattice is there the Markov trace divided by `n ^ k`. -/
theorem tlTr_agreement (k : ℕ) : ∃ φ : TL ℂ (n : ℂ) k →ₐ[ℂ] TensorTower.tlTop n,
    (∀ (i : ℕ) (hi : i + 1 < k), φ (TL.gen ℂ n i hi) = (n : ℂ) • (temperleyLieb n).e (i + 1)) ∧
      (∀ y, y ∈ (temperleyLieb n).alg 0 k ↔ ∃ x, φ x = y) ∧
      ∀ x, tlTr n (φ x) = ((n : ℂ) ^ k)⁻¹ * markovTrace ℂ (n : ℂ) k x := by
  have hn : (n : ℂ) ≠ 0 := NeZero.ne _
  choose φ hφ using exists_algHom_temperleyLieb n
  -- adding a strand does not change the image
  have hadd : ∀ (k : ℕ) (x : TL ℂ (n : ℂ) k), φ (k + 1) (TL.addStrand ℂ n k x) = φ k x := by
    intro k x
    have h : (φ (k + 1)).comp (TL.addStrandHom ℂ (n : ℂ) k) = φ k :=
      temperleyLieb_algHom_ext n fun i hi => by
        rw [AlgHom.comp_apply, TL.addStrandHom_apply, TL.addStrand_gen, hφ, hφ]
    exact DFunLike.congr_fun h x
  have key := eq_markovTrace_of_markov (k := ℂ) (δ := (n : ℂ))
    (fun k => ((n : ℂ) ^ k) • (tlTr n).comp (φ k).toLinearMap) ?_ ?_ ?_ ?_ k
  · refine ⟨φ k, hφ k, mem_alg_temperleyLieb_iff n (hφ k), fun x => ?_⟩
    rw [← key, LinearMap.smul_apply, smul_eq_mul, inv_mul_cancel_left₀ (pow_ne_zero k hn)]
    rfl
  · change (n : ℂ) ^ 0 • tlTr n (φ 0 1) = 1
    rw [map_one, pow_zero, one_smul]
    exact (temperleyLieb n).tr_one
  · intro k x y
    change (n : ℂ) ^ k • tlTr n (φ k (x * y)) = (n : ℂ) ^ k • tlTr n (φ k (y * x))
    rw [map_mul (φ k), map_mul (φ k)]
    exact congrArg _ ((temperleyLieb n).tr_mul_comm _ _)
  · intro k x
    change (n : ℂ) ^ (k + 1) • tlTr n (φ (k + 1) (TL.addStrand ℂ n k x)) =
      n * ((n : ℂ) ^ k • tlTr n (φ k x))
    rw [hadd, smul_eq_mul, smul_eq_mul]
    ring
  · intro k x
    change (n : ℂ) ^ (k + 2) • tlTr n (φ (k + 2) (TL.addStrand ℂ n (k + 1) x *
      TL.gen ℂ n k (Nat.lt_succ_self (k + 1)))) = (n : ℂ) ^ (k + 1) • tlTr n (φ (k + 1) x)
    have hx : φ (k + 1) x ∈ (temperleyLieb n).alg 0 (k + 1) :=
      (mem_alg_temperleyLieb_iff n (hφ (k + 1)) _).2 ⟨x, rfl⟩
    have h1 : tlTr n ((temperleyLieb n).e (k + 1) * φ (k + 1) x) =
        ((n : ℂ)⁻¹ ^ 2) * tlTr n (φ (k + 1) x) := by
      have h := (temperleyLieb n).tr_cond_mul 0 (k + 1) ((temperleyLieb n).e (k + 1)) _ hx
      rw [(temperleyLieb n).cond_e 0 (k + 1) (by omega), smul_mul_assoc, one_mul, map_smul] at h
      simpa [temperleyLieb] using h.symm
    have h2 : tlTr n (φ (k + 1) x * (temperleyLieb n).e (k + 1)) =
        tlTr n ((temperleyLieb n).e (k + 1) * φ (k + 1) x) := (temperleyLieb n).tr_mul_comm _ _
    rw [map_mul, hadd, hφ, mul_smul_comm, map_smul, h2, h1, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    field_simp
    ring

end Published3.Links
