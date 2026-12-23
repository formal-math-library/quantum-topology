/-
General covectors: the equations at the generic point.
-/
import Mathlib.Algebra.Module.Submodule.Range
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.Derivation.Basic

/-!
# Equations with general covectors

Linear maps `E i` with constant coefficients and covectors `lam i` over a larger field `K` give the
equations `∑ s, lam i s • E i (v s) = 0` for families of vectors `v s`.  If the covectors are as
general as a subspace allows, which is said by derivations of `K`, and no subspace has too small
images under the `E i`, there is no solution but zero.

## Main results

* `LaszloTheta.ker_equations_eq_bot`.
-/

open Module

namespace LaszloTheta

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

/-- A matrix with constant coefficients as a linear map over the larger field. -/
def constantMap (K : Type*) [Field K] [Algebra k K] {b e : Type*} [Fintype b]
    (E : Matrix e b k) : (b → K) →ₗ[K] e → K :=
  (E.map (algebraMap k K)).mulVecLin

/-- A derivation acts on the entries of vectors, and commutes with constant matrices. -/
theorem constantMap_derivation {b e : Type*} [Fintype b] (E : Matrix e b k)
    (D : Derivation k K K) (v : b → K) :
    constantMap K E (fun x => D (v x)) = fun t => D (constantMap K E v t) := by
  funext t
  simp [constantMap, Matrix.mulVec, dotProduct, ← Algebra.smul_def]

variable {ι a b c e : Type*} [Fintype a] [Fintype b] [Fintype c]

/-- The equations with the covectors `lam i`, for families of vectors. -/
def equations (E : ι → Matrix e b k) (lam : ι → a ⊕ c → K) :
    (a ⊕ c → b → K) →ₗ[K] ι → e → K :=
  LinearMap.pi fun i => ∑ s, lam i s • (constantMap K (E i)).comp (LinearMap.proj s)

theorem equations_apply (E : ι → Matrix e b k) (lam : ι → a ⊕ c → K) (v : a ⊕ c → b → K)
    (i : ι) : equations E lam v i = ∑ s, lam i s • constantMap K (E i) (v s) := by
  simp [equations]

/-- The derivations `D i s` say that the covectors `lam i` are general in the images of the
matrices `B i`. -/
def IsGeneralFor [DecidableEq ι] (B : ι → Matrix (a ⊕ c) (a ⊕ c) k) (lam : ι → a ⊕ c → K)
    (D : ι → a ⊕ c → Derivation k K K) : Prop :=
  ∀ i s j t, D i s (lam j t) = if j = i then algebraMap k K (B i t s) else 0

/-- The derivative of the equations at a solution. -/
theorem equations_derivation [DecidableEq ι] {E : ι → Matrix e b k}
    {B : ι → Matrix (a ⊕ c) (a ⊕ c) k} {lam : ι → a ⊕ c → K}
    {D : ι → a ⊕ c → Derivation k K K} (hD : IsGeneralFor B lam D) {v : a ⊕ c → b → K}
    (hv : equations E lam v = 0) (i : ι) (s : a ⊕ c) :
    equations E lam (fun t x => D i s (v t x)) =
      -Pi.single i (∑ t, algebraMap k K (B i t s) • constantMap K (E i) (v t)) := by
  funext j
  have h0 : ∑ t, lam j t • constantMap K (E j) (v t) = 0 := by
    rw [← equations_apply, hv, Pi.zero_apply]
  rw [equations_apply, Pi.neg_apply, eq_neg_iff_add_eq_zero]
  funext x
  have h1 : D i s (∑ t, lam j t * constantMap K (E j) (v t) x) = 0 := by
    have h2 := congrFun h0 x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h2
    rw [h2, map_zero]
  rw [map_sum] at h1
  simp only [Derivation.leibniz, smul_eq_mul, Finset.sum_add_distrib, hD i s j] at h1
  simp only [constantMap_derivation, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Pi.zero_apply]
  rw [← h1]
  congr 1
  rcases eq_or_ne j i with rfl | hji
  · simp [mul_comm, Algebra.smul_def]
  · simp [hji]

variable [Fintype ι]

/-- The dimension of a subspace of a product that contains given subspaces of the factors. -/
theorem sum_finrank_le_of_single_mem [DecidableEq ι] [Finite e] {S : ι → Submodule K (e → K)}
    {R : Submodule K (ι → e → K)} (h : ∀ i, ∀ w ∈ S i, Pi.single i w ∈ R) :
    ∑ i, finrank K (S i) ≤ finrank K R := by
  rw [← Module.finrank_pi_fintype K]
  let F : (∀ i, S i) →ₗ[K] R :=
    { toFun := fun y => ⟨fun i => y i, by
        rw [← Finset.univ_sum_single fun i => (y i : e → K)]
        exact Submodule.sum_mem _ fun i _ => h i _ (y i).2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact LinearMap.finrank_le_finrank_of_injective (f := F) fun y y' h => funext fun i =>
    Subtype.ext (congrFun (congrArg Subtype.val h) i)

/-- The span of the free components of the solutions. -/
def solutionSpan (E : ι → Matrix e b k) (lam : ι → a ⊕ c → K) : Submodule K (b → K) :=
  Submodule.span K {w | ∃ v, equations E lam v = 0 ∧ ∃ s, v (Sum.inr s) = w}

omit [Fintype b] in
/-- The derivative of a vector of a subspace along a combination of derivations lies in the
subspace if the derivatives of a spanning family do. -/
theorem sum_smul_derivation_mem {κ : Type*} {S : Submodule K (b → K)} {f : κ → b → K}
    (hf : Submodule.span K (Set.range f) = S) {D : ι → Derivation k K K} {ν : ι → K}
    (hν : ∀ l, ∑ i, ν i • (fun x => D i (f l x)) ∈ S) {w : b → K} (hw : w ∈ S) :
    ∑ i, ν i • (fun x => D i (w x)) ∈ S := by
  have hfS : ∀ l, f l ∈ S := fun l => hf ▸ Submodule.subset_span ⟨l, rfl⟩
  rw [← hf] at hw
  refine Submodule.span_induction (p := fun w _ => ∑ i, ν i • (fun x => D i (w x)) ∈ S)
    ?_ ?_ ?_ ?_ hw
  · rintro _ ⟨l, rfl⟩
    exact hν l
  · convert S.zero_mem
    funext x
    simp
  · intro w w' _ _ h h'
    convert S.add_mem h h' using 1
    funext x
    simp [mul_add, Finset.sum_add_distrib]
  · intro r w hwS h
    convert S.add_mem (S.smul_mem r h) (S.smul_mem (∑ i, ν i * D i r) (hf ▸ hwS)) using 1
    funext x
    simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply, Pi.add_apply, Derivation.leibniz,
      Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring

/-- If a linear map takes the kernel of another one to a subspace, its rank is at most the sum of
the dimension of the subspace and that of the target of the other one. -/
theorem finrank_range_le_add {V W U : Type*} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [AddCommGroup W] [Module K W] [FiniteDimensional K W] [AddCommGroup U]
    [Module K U] [FiniteDimensional K U] (F : V →ₗ[K] W) (G : V →ₗ[K] U) {Q : Submodule K W}
    (h : ∀ v, G v = 0 → F v ∈ Q) : finrank K F.range ≤ finrank K Q + finrank K U := by
  set P := Q.mkQ ∘ₗ F
  have h1 := F.finrank_range_add_finrank_ker
  have h2 := P.finrank_range_add_finrank_ker
  have h3 := G.finrank_range_add_finrank_ker
  have h4 : finrank K G.ker ≤ finrank K P.ker := Submodule.finrank_mono fun v hv => by
    simpa [P] using h v hv
  have h5 : finrank K G.range ≤ finrank K U := Submodule.finrank_le _
  let R : P.ker →ₗ[K] Q := F.restrict fun v hv => by simpa [P] using hv
  have h6 := R.finrank_range_add_finrank_ker
  have h7 : finrank K R.range ≤ finrank K Q := Submodule.finrank_le _
  let e : R.ker →ₗ[K] F.ker := (P.ker.subtype ∘ₗ R.ker.subtype).codRestrict F.ker fun v =>
    congrArg Subtype.val (LinearMap.mem_ker.1 v.2)
  have h8 : finrank K R.ker ≤ finrank K F.ker :=
    LinearMap.finrank_le_finrank_of_injective (f := e) fun v v' hv =>
      Subtype.ext (Subtype.ext (show (e v : V) = e v' by rw [hv]))
  omega

/-- The images of the span of the free components of the solutions are not large. -/
theorem sum_finrank_map_solutionSpan_le [DecidableEq ι] [DecidableEq a] [DecidableEq c] [Finite e]
    {E : ι → Matrix e b k} {B : ι → Matrix (a ⊕ c) (a ⊕ c) k}
    (hB : ∀ i t s, B i t (Sum.inr s) = if t = Sum.inr s then 1 else 0) {lam : ι → a ⊕ c → K}
    {D : ι → a ⊕ c → Derivation k K K} (hD : IsGeneralFor B lam D) :
    ∑ i, finrank K ((solutionSpan E lam).map (constantMap K (E i))) ≤
      (Fintype.card a + Fintype.card c) * finrank K (solutionSpan E lam) +
        finrank K (solutionSpan E lam) * ((finrank K (solutionSpan E lam) + Fintype.card a) *
          (Fintype.card b - finrank K (solutionSpan E lam))) := by
  set S := solutionSpan E lam with hS
  set m := finrank K S
  obtain ⟨f, hf, hspan⟩ : ∃ f : Fin m → b → K,
      (∀ j, ∃ v, equations E lam v = 0 ∧ ∃ s, v (Sum.inr s) = f j) ∧
        Submodule.span K (Set.range f) = S :=
    have ⟨f, hf, hspan, _⟩ := Submodule.exists_fun_fin_finrank_span_eq K
      {w | ∃ v, equations E lam v = 0 ∧ ∃ s, v (Sum.inr s) = w}
    ⟨f, hf, hspan⟩
  choose v hv γ hγ using hf
  let Θ : (Fin m → ι → K) →ₗ[K] ι → e → K :=
    { toFun := fun ν i => ∑ j, ν j i • constantMap K (E i) (f j)
      map_add' := fun ν ν' => funext fun i => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r ν => funext fun i => by simp [mul_smul, Finset.smul_sum] }
  let Ξ : (Fin m → ι → K) →ₗ[K] Fin m → Fin m ⊕ a → (b → K) ⧸ S :=
    { toFun := fun ν j q => S.mkQ (∑ i, ν j i •
        (fun x => D i (Sum.inr (γ j)) (Sum.elim f (fun α => v j (Sum.inl α)) q x)))
      map_add' := fun ν ν' => funext fun j => funext fun q => by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, map_add]
      map_smul' := fun r ν => funext fun j => funext fun q => by
        simp only [Pi.smul_apply, smul_assoc, ← Finset.smul_sum, map_smul, RingHom.id_apply] }
  let Q := (Submodule.pi Set.univ fun _ : a ⊕ c => S).map (equations E lam)
  have hfS : ∀ j, f j ∈ S := fun j => hspan ▸ Submodule.subset_span ⟨j, rfl⟩
  have hker : ∀ ν, Ξ ν = 0 → Θ ν ∈ Q := fun ν hν => by
    have hν' : ∀ j q, ∑ i, ν j i • (fun x => D i (Sum.inr (γ j))
        (Sum.elim f (fun α => v j (Sum.inl α)) q x)) ∈ S := fun j q =>
      (Submodule.Quotient.mk_eq_zero _).1 (congrFun (congrFun hν j) q)
    have h1 : Θ ν = ∑ j, equations E lam
        (-∑ i, ν j i • fun t x => D i (Sum.inr (γ j)) (v j t x)) := by
      funext i
      rw [Finset.sum_apply]
      change ∑ j, ν j i • constantMap K (E i) (f j) = _
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_neg, map_sum]
      simp only [map_smul, equations_derivation hD (hv j), hB]
      simp [Finset.sum_apply, Pi.single_apply, hγ]
    rw [h1]
    refine Submodule.sum_mem _ fun j _ => Submodule.mem_map_of_mem ?_
    refine Submodule.neg_mem _ fun t _ => ?_
    rw [Finset.sum_apply]
    rcases t with α | s
    · exact hν' j (Sum.inr α)
    · exact sum_smul_derivation_mem hspan (fun l => hν' j (Sum.inl l))
        (Submodule.subset_span ⟨v j, hv j, s, rfl⟩)
  have hΘ := finrank_range_le_add Θ Ξ hker
  have hQ : finrank K Q ≤ (Fintype.card a + Fintype.card c) * m := by
    refine (Submodule.finrank_map_le _ _).trans ?_
    let F : (Submodule.pi Set.univ fun _ : a ⊕ c => S) →ₗ[K] a ⊕ c → S :=
      { toFun := fun y t => ⟨y.1 t, y.2 t trivial⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    refine (LinearMap.finrank_le_finrank_of_injective (f := F) fun y y' h =>
      Subtype.ext (funext fun t => congrArg Subtype.val (congrFun h t))).trans_eq ?_
    simp [Module.finrank_pi_fintype, m]
  have hU : finrank K (Fin m → Fin m ⊕ a → (b → K) ⧸ S) =
      m * ((m + Fintype.card a) * (Fintype.card b - m)) := by
    have h := S.finrank_quotient_add_finrank
    rw [Module.finrank_fintype_fun_eq_card] at h
    simp only [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      Fintype.card_sum, smul_eq_mul]
    rw [← h, Nat.add_sub_cancel]
  refine (?_ : _ ≤ finrank K Θ.range).trans (hΘ.trans (by rw [hU]; exact Nat.add_le_add hQ le_rfl))
  refine sum_finrank_le_of_single_mem fun i _ hw => ?_
  obtain ⟨w, hw, rfl⟩ := hw
  rw [SetLike.mem_coe, ← hspan, Submodule.mem_span_range_iff_exists_fun] at hw
  obtain ⟨r, rfl⟩ := hw
  refine ⟨fun j => Pi.single i (r j), funext fun i' => ?_⟩
  change ∑ j, (Pi.single i (r j) : ι → K) i' • constantMap K (E i') (f j) = _
  rcases eq_or_ne i' i with rfl | hi
  · simp
  · simp [hi]

/-- **The equations with general covectors have no solution but zero**, if no subspace has too
small images under the maps, and no family of vectors too many relations. -/
theorem ker_equations_eq_bot [DecidableEq ι] [DecidableEq a] [DecidableEq c] [Finite e]
    {E : ι → Matrix e b k} {B : ι → Matrix (a ⊕ c) (a ⊕ c) k}
    (hB : ∀ i t s, B i t (Sum.inr s) = if t = Sum.inr s then 1 else 0) {lam : ι → a ⊕ c → K}
    {D : ι → a ⊕ c → Derivation k K K} (hD : IsGeneralFor B lam D)
    (hdim : (Fintype.card a + Fintype.card c) * Fintype.card b ≤
      ∑ i, finrank K (constantMap K (E i)).range)
    (hsub : ∀ S : Submodule K (b → K), S ≠ ⊥ → S ≠ ⊤ →
      (Fintype.card a + Fintype.card c) * finrank K S +
        finrank K S * ((finrank K S + Fintype.card a) * (Fintype.card b - finrank K S)) <
        ∑ i, finrank K (S.map (constantMap K (E i))))
    (hrel : ∀ f : a → b → K, f ≠ 0 → Fintype.card a * Fintype.card b <
      Nat.card {i | ∃ s, ∑ t, algebraMap k K (B i (Sum.inl t) (Sum.inl s)) •
        constantMap K (E i) (f t) ≠ 0}) :
    (equations E lam).ker = ⊥ := by
  by_cases htop : solutionSpan E lam = ⊤
  · have hmem : ∀ i, ∀ w ∈ (constantMap K (E i)).range,
        Pi.single i w ∈ (equations E lam).range := by
      rintro i _ ⟨w, rfl⟩
      have hw : w ∈ solutionSpan E lam := htop ▸ Submodule.mem_top
      refine Submodule.span_induction
        (p := fun w _ => Pi.single i (constantMap K (E i) w) ∈ (equations E lam).range)
        ?_ ?_ ?_ ?_ hw
      · rintro _ ⟨v, hv, s, rfl⟩
        have h := equations_derivation hD hv i (Sum.inr s)
        rw [eq_neg_iff_add_eq_zero, add_comm, ← eq_neg_iff_add_eq_zero, ← map_neg] at h
        refine ⟨_, h.symm.trans ?_⟩
        simp [hB]
      · rw [map_zero, Pi.single_zero]
        exact Submodule.zero_mem _
      · intro w w' _ _ h h'
        rw [map_add, Pi.single_add]
        exact Submodule.add_mem _ h h'
      · intro r w _ h
        rw [map_smul, Pi.single_smul]
        exact Submodule.smul_mem _ r h
    have h1 := sum_finrank_le_of_single_mem hmem
    have h2 := (equations E lam).finrank_range_add_finrank_ker
    have h3 : finrank K (a ⊕ c → b → K) =
        (Fintype.card a + Fintype.card c) * Fintype.card b := by
      simp [Module.finrank_pi_fintype]
    exact Submodule.finrank_eq_zero.1 (by omega)
  by_cases hbot : solutionSpan E lam = ⊥
  · refine (Submodule.eq_bot_iff _).2 fun v hv => by_contra fun hv0 => ?_
    have hv : equations E lam v = 0 := hv
    have hr : ∀ s, v (Sum.inr s) = 0 := fun s => (Submodule.mem_bot K).1
      (hbot ▸ Submodule.subset_span ⟨v, hv, s, rfl⟩)
    have hl : (fun t => v (Sum.inl t)) ≠ 0 := fun h => hv0 <| funext fun t => by
      rcases t with t | s
      exacts [congrFun h t, hr s]
    refine (hrel _ hl).not_ge ?_
    set A := {i | ∃ s, ∑ t, algebraMap k K (B i (Sum.inl t) (Sum.inl s)) •
      constantMap K (E i) (v (Sum.inl t)) ≠ 0}
    choose s hs using fun i : A => i.2
    let := Fintype.ofFinite A
    let F : (A → K) →ₗ[K] a → b → K :=
      { toFun := fun ν t x => ∑ i, ν i * D i (Sum.inl (s i)) (v (Sum.inl t) x)
        map_add' := fun ν ν' => by
          funext t x
          simp [add_mul, Finset.sum_add_distrib]
        map_smul' := fun r ν => by
          funext t x
          simp [mul_assoc, Finset.mul_sum] }
    have hF : ∀ ν, F ν = 0 → ν = 0 := fun ν hν => by
      have h1 : ∑ i, ν i • (fun t x => D i (Sum.inl (s i)) (v t x)) = 0 := by
        funext t x
        rcases t with t | t
        · have h : ∑ i, ν i * D i (Sum.inl (s i)) (v (Sum.inl t) x) = 0 :=
            congrFun (congrFun hν t) x
          simpa using h
        · simp [hr]
      have h2 := congrArg (equations E lam) h1
      simp only [map_sum, map_smul, equations_derivation hD hv, Fintype.sum_sum_type, hr, map_zero,
        smul_zero, Finset.sum_const_zero, add_zero] at h2
      funext i
      have h3 := congrFun h2 i
      rw [Finset.sum_apply, Finset.sum_eq_single i (fun j _ hj => by
        rw [Pi.smul_apply, Pi.neg_apply, Pi.single_eq_of_ne fun h => hj (Subtype.ext h.symm),
          neg_zero, smul_zero]) (fun h => absurd (Finset.mem_univ _) h), Pi.smul_apply,
        Pi.neg_apply, Pi.single_eq_same, smul_neg, Pi.zero_apply, neg_eq_zero] at h3
      exact (smul_eq_zero.1 h3).resolve_right (hs i)
    have h := LinearMap.finrank_le_finrank_of_injective (f := F)
      ((injective_iff_map_eq_zero F).2 hF)
    rw [Module.finrank_fintype_fun_eq_card] at h
    simpa [Module.finrank_pi_fintype, Nat.card_eq_fintype_card] using h
  exact absurd (sum_finrank_map_solutionSpan_le hB hD) (hsub _ hbot htop).not_ge

end LaszloTheta
