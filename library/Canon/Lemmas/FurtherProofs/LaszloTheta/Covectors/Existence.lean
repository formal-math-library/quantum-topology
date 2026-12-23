/-
General covectors exist.
-/
import Canon.Lemmas.FurtherProofs.LaszloTheta.Covectors.Specialisation

/-!
# General covectors

Given linear maps `E i` on a finite-dimensional space and covectors in given subspaces of the dual
of `k ^ (a ⊕ c)`, with the last coordinates free, the equations `∑ s, lam i s • E i (v s) = 0` have
no solution but zero for general covectors, if no subspace has too small images under the `E i` and
no family of `a` vectors satisfies too many relations.  Several systems are served by the same
covectors.

## Main results

* `LaszloTheta.exists_covectors`.
-/

open Module

namespace LaszloTheta

variable {k K : Type*} [Field k] [Field K] [Algebra k K]
  {ι a b c e : Type*} [Fintype a] [Fintype b] [Fintype c]

/-- The matrix of the equations. -/
def equationMatrix (E : ι → Matrix e b k) (lam : ι → a ⊕ c → K) :
    Matrix (ι × e) ((a ⊕ c) × b) K :=
  Matrix.of fun p q => lam p.1 q.1 * algebraMap k K (E p.1 p.2 q.2)

/-- The equations through their matrix. -/
theorem equationMatrix_mulVec (E : ι → Matrix e b k) (lam : ι → a ⊕ c → K) (v : a ⊕ c → b → K)
    (p : ι × e) :
    (equationMatrix E lam).mulVec (fun q => v q.1 q.2) p = equations E lam v p.1 p.2 := by
  rw [equations_apply, Finset.sum_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [equationMatrix, Matrix.of_apply, constantMap, Pi.smul_apply, Matrix.mulVecLin_apply,
    Matrix.mulVec, dotProduct, smul_eq_mul, Finset.mul_sum, Matrix.map_apply, mul_assoc]

variable [IsAlgClosed k] [Finite ι] {J : Type*} [Finite J] {b e : J → Type*} [∀ j, Fintype (b j)]
  [∀ j, Finite (e j)]

/-- Equations without solution but zero over the larger field specialise to such equations. -/
theorem exists_ker_equations_eq_bot (E : ∀ j, ι → Matrix (e j) (b j) k)
    (B : ι → Matrix (a ⊕ c) (a ⊕ c) k) (X : ι → a ⊕ c → K)
    (h : ∀ j, (equations (E j) fun i => constantMap K (B i) (X i)).ker = ⊥) :
    ∃ x : ι → a ⊕ c → k, ∀ j,
      (equations (K := k) (E j) fun i => (B i).mulVec (x i)).ker = ⊥ := by
  classical
  have := Fintype.ofFinite ι
  have := fun j => Fintype.ofFinite (e j)
  set lam : ι → a ⊕ c → K := fun i => constantMap K (B i) (X i)
  have hL : ∀ j, ∃ L : Matrix ((a ⊕ c) × b j) (ι × e j) K,
      L * equationMatrix (E j) lam = (1 : Matrix _ _ k).map (algebraMap k K) := fun j => by
    obtain ⟨g, hg⟩ := (equationMatrix (E j) lam).mulVecLin.exists_leftInverse_of_injective <|
      LinearMap.ker_eq_bot'.2 fun v hv => by
        have h1 : equations (E j) lam (fun s x => v (s, x)) = 0 := funext fun i => funext fun t =>
          (equationMatrix_mulVec (E j) lam _ (i, t)).symm.trans (congrFun hv (i, t))
        have h2 := (LinearMap.ker_eq_bot'.1 (h j)) _ h1
        exact funext fun q => congrFun (congrFun h2 q.1) q.2
    refine ⟨LinearMap.toMatrix' g, ?_⟩
    rw [Matrix.map_one _ (map_zero _) (map_one _), ← LinearMap.toMatrix'_id, ← hg,
      LinearMap.toMatrix'_comp]
    exact congrArg (LinearMap.toMatrix' g * ·) (LinearMap.toMatrix'_toLin' _).symm
  choose L hL using hL
  obtain ⟨A, hA, ⟨φ⟩⟩ := exists_specialisation (k := k) (K := K)
    (F := (Set.range fun q : ι × (a ⊕ c) => X q.1 q.2) ∪
      ⋃ j, Set.range fun q : ((a ⊕ c) × b j) × (ι × e j) => L j q.1 q.2)
    ((Set.finite_range _).union (Set.finite_iUnion fun j => Set.finite_range _))
  have hX : ∀ i s, X i s ∈ A := fun i s => hA (.inl ⟨(i, s), rfl⟩)
  have hLA : ∀ j p q, L j p q ∈ A := fun j p q => hA (.inr (Set.mem_iUnion.2 ⟨j, (p, q), rfl⟩))
  have hlam : ∀ i t, lam i t = ((∑ s, B i t s • ⟨X i s, hX i s⟩ : A) : K) := fun i t => by
    simp [lam, constantMap, Matrix.mulVec, dotProduct, Algebra.smul_def]
  refine ⟨fun i s => φ ⟨X i s, hX i s⟩, fun j => LinearMap.ker_eq_bot'.2 fun v hv => ?_⟩
  have hM : ∀ p q, equationMatrix (E j) lam p q ∈ A := fun p q =>
    A.mul_mem (hlam _ _ ▸ Subtype.prop _) (A.algebraMap_mem _)
  have h1 : valueMatrix φ (L j) (hLA j) * valueMatrix φ (equationMatrix (E j) lam) hM = 1 :=
    (valueMatrix_mul φ (hLA j) hM (map_algebraMap_mem A 1) (hL j)).trans (valueMatrix_map φ 1)
  have h2 : valueMatrix φ (equationMatrix (E j) lam) hM =
      equationMatrix (E j) fun i => (B i).mulVec fun s => φ ⟨X i s, hX i s⟩ := by
    ext p q
    have h3 : (⟨equationMatrix (E j) lam p q, hM p q⟩ : A) =
        (∑ s, B p.1 q.1 s • ⟨X p.1 s, hX p.1 s⟩) * algebraMap k A (E j p.1 p.2 q.2) :=
      Subtype.ext (by rw [A.coe_mul, ← hlam]; rfl)
    rw [valueMatrix, Matrix.of_apply, h3, map_mul, map_sum, AlgHom.commutes]
    simp only [map_smul, smul_eq_mul, equationMatrix, Matrix.of_apply, Matrix.mulVec, dotProduct]
  have h4 := congrArg (valueMatrix φ (L j) (hLA j)).mulVec
    (funext fun p => (equationMatrix_mulVec (E j) _ v p).trans (congrFun (congrFun hv p.1) p.2))
  rw [← h2, Matrix.mulVec_mulVec, h1, Matrix.one_mulVec] at h4
  funext s x
  exact (congrFun h4 (s, x)).trans (by simp [Matrix.mulVec, dotProduct])

omit [IsAlgClosed k] [Finite ι] in
/-- The generic point of the covectors in the images of given matrices. -/
theorem isGeneralFor_fractionRing [DecidableEq ι] (B : ι → Matrix (a ⊕ c) (a ⊕ c) k) :
    IsGeneralFor B
      (fun i => constantMap (FractionRing (MvPolynomial (ι × (a ⊕ c)) k)) (B i) fun s =>
        algebraMap (MvPolynomial (ι × (a ⊕ c)) k) _ (MvPolynomial.X (i, s)))
      fun i s => (MvPolynomial.pderiv (i, s)).fractionRing _ := by
  classical
  intro i s j t
  have h : ∀ s', (MvPolynomial.pderiv (R := k) (i, s)).fractionRing
      (FractionRing (MvPolynomial (ι × (a ⊕ c)) k))
        (algebraMap (MvPolynomial (ι × (a ⊕ c)) k) _ (MvPolynomial.X (j, s'))) =
      if j = i ∧ s' = s then 1 else 0 := fun s' => by
    rw [Derivation.fractionRing_algebraMap, MvPolynomial.pderiv_X, Pi.single_apply]
    simp only [Prod.mk.injEq]
    split <;> simp
  rw [← congrFun (constantMap_derivation (B j) _ _) t]
  simp only [h, constantMap, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.map_apply]
  rcases eq_or_ne j i with rfl | hji
  · simp
  · simp [hji]

/-- **General covectors.**  If no subspace has too small images under the maps of each system, and
no family of vectors satisfies too many relations, then for some covectors in the images of the
matrices `P i`, with the last coordinates free, no system has a solution but zero. -/
theorem exists_covectors (P : ι → Matrix a a k) (E : ∀ j, ι → Matrix (e j) (b j) k)
    [Fintype ι]
    (hdim : ∀ j, (Fintype.card a + Fintype.card c) * Fintype.card (b j) ≤
      ∑ i, finrank k (E j i).mulVecLin.range)
    (hsub : ∀ j, ∀ S : Submodule k (b j → k), S ≠ ⊥ → S ≠ ⊤ →
      (Fintype.card a + Fintype.card c) * finrank k S +
        finrank k S * ((finrank k S + Fintype.card a) * (Fintype.card (b j) - finrank k S)) <
        ∑ i, finrank k (S.map (E j i).mulVecLin))
    (hrel : ∀ j, ∀ f : a → b j → k, f ≠ 0 → Fintype.card a * Fintype.card (b j) <
      Nat.card {i | ∃ s, ∑ t, P i t s • (E j i).mulVec (f t) ≠ 0}) :
    ∃ (y : ι → a → k) (z : ι → c → k), ∀ j, (equations (K := k) (E j) fun i =>
      Sum.elim ((P i).mulVec (y i)) (z i)).ker = ⊥ := by
  classical
  set K := FractionRing (MvPolynomial (ι × (a ⊕ c)) k)
  set B : ι → Matrix (a ⊕ c) (a ⊕ c) k := fun i => Matrix.fromBlocks (P i) 0 0 1
  have hB : ∀ i t s, B i t (Sum.inr s) = if t = Sum.inr s then 1 else 0 := fun i t s => by
    rcases t with t | t
    · simp [B]
    · simp [B, Matrix.one_apply]
  obtain ⟨x, hx⟩ := exists_ker_equations_eq_bot E B
    (fun i s => algebraMap (MvPolynomial (ι × (a ⊕ c)) k) K (MvPolynomial.X (i, s))) fun j => by
      have := Fintype.ofFinite (e j)
      refine ker_equations_eq_bot hB (isGeneralFor_fractionRing B) ?_ (fun S hS hS' => ?_)
        fun f hf => ?_
      · obtain ⟨S₀, hS₀, hle⟩ := exists_submodule_specialisation (E j) (⊤ : Submodule K (b j → K))
        have htop : S₀ = ⊤ := Submodule.eq_top_of_finrank_eq <| by
          rw [hS₀, finrank_top, Module.finrank_fintype_fun_eq_card,
            Module.finrank_fintype_fun_eq_card]
        refine (hdim j).trans (Finset.sum_le_sum fun i _ => ?_)
        rw [LinearMap.range_eq_map, LinearMap.range_eq_map, ← htop]
        exact hle i
      · obtain ⟨S₀, hS₀, hle⟩ := exists_submodule_specialisation (E j) S
        rw [← hS₀]
        refine (hsub j S₀ (fun h => hS ?_) fun h => hS' ?_).trans_le
          (Finset.sum_le_sum fun i _ => hle i)
        · rw [h, finrank_bot] at hS₀
          exact Submodule.finrank_eq_zero.1 hS₀.symm
        · rw [h, finrank_top, Module.finrank_fintype_fun_eq_card] at hS₀
          exact Submodule.eq_top_of_finrank_eq
            (hS₀.symm.trans (Module.finrank_fintype_fun_eq_card K).symm)
      · obtain ⟨t, x, htx⟩ : ∃ t x, f t x ≠ 0 := by
          by_contra! h
          exact hf (funext fun t => funext fun x => h t x)
        obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : Module.Dual k K, ℓ (f t x) ≠ 0 := by
          by_contra! h
          exact htx ((Module.forall_dual_apply_eq_zero_iff k _).1 h)
        refine (hrel j (fun t x => ℓ (f t x)) fun h => hℓ (congrFun (congrFun h t) x)).trans_le
          (Nat.card_mono (Set.toFinite _) fun i hi => ?_)
        obtain ⟨s, hs⟩ := hi
        refine ⟨s, fun h => hs (funext fun q => ?_)⟩
        have h1 := congrArg ℓ (congrFun h q)
        simp only [Finset.sum_apply, Pi.smul_apply, algebraMap_smul, map_sum, map_smul,
          constantMap, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.map_apply,
          ← Algebra.smul_def, Pi.zero_apply, map_zero, B, Matrix.fromBlocks_apply₁₁] at h1
        simpa [Matrix.mulVec, dotProduct] using h1
  refine ⟨fun i s => x i (Sum.inl s), fun i s => x i (Sum.inr s), fun j => ?_⟩
  convert hx j using 4 with i
  rw [← Sum.elim_comp_inl_inr (x i), Matrix.fromBlocks_mulVec]
  simp only [Matrix.zero_mulVec, Matrix.one_mulVec, add_zero, zero_add]
  rfl

end LaszloTheta
