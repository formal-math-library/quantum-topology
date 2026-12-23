/-
Two turns that share their backward edge as factors.
-/
import Canon.Lemmas.FoamCategories.Comparison.CutTwist
import Canon.Lemmas.FoamCategories.Comparison.HeadElimination
import Canon.Lemmas.FoamCategories.Comparison.MappedStates
import Canon.Lemmas.FoamCategories.Comparison.UnionAlphabet

/-!
# Two turns that share their backward edge, reduced

A link from `0` to the union of two alphabets `X`, `B` and one from the union of `X'`, `B` to `0`,
with `B` free variables that no other factor reads, have the homology of the link from `X'` to
`X`, with rows `(0, 0)`: twist, split the rows and eliminate `B`.

* `FoamCat.ColouredKR.sameTotal_split`: a first factor of rows split at a place.
* `FoamCat.ColouredKR.exists_unionSubstitution`: the rows that eliminate `B`.
* `FoamCat.ColouredKR.sameTotal_turnPair`: **the reduction**.
-/

noncomputable section

namespace FoamCat.ColouredKR

open MvPolynomial Koszul

variable {k σ : Type} [Field k] {wt : σ → ℤ} {γ : ℤ} {a c n : ℕ}

/-- A first factor of rows is the product of its first `a` rows and of the others. -/
theorem sameTotal_split (h : a + c = n) {s s₁ s₂ : ℤ} (hs : s = s₁ + s₂) {d : Fin n → ℤ}
    {d₁ : Fin a → ℤ} {d₂ : Fin c → ℤ} {A B : Fin n → MvPolynomial σ k}
    {A₁ B₁ : Fin a → MvPolynomial σ k} {A₂ B₂ : Fin c → MvPolynomial σ k}
    (h₁ : ∀ (i : Fin a) (j : Fin n), (j : ℕ) = i → d j = d₁ i ∧ A j = A₁ i ∧ B j = B₁ i)
    (h₂ : ∀ (i : Fin c) (j : Fin n), (j : ℕ) = a + i → d j = d₂ i ∧ A j = A₂ i ∧ B j = B₂ i)
    (L : List (Factor k σ)) :
    SameTotal wt wt γ (listFamily (Factor.ofRows γ s d A B :: L))
      (listFamily (Factor.ofRows γ s₁ d₁ A₁ B₁ :: Factor.ofRows γ s₂ d₂ A₂ B₂ :: L)) := by
  subst h hs
  obtain rfl : d = Fin.append d₁ d₂ := funext fun r => by
    induction r using Fin.addCases with
    | left i => simpa using (h₁ i _ (by simp)).1
    | right i => simpa using (h₂ i _ (by simp)).1
  obtain rfl : A = Fin.append A₁ A₂ := funext fun r => by
    induction r using Fin.addCases with
    | left i => simpa using (h₁ i _ (by simp)).2.1
    | right i => simpa using (h₂ i _ (by simp)).2.1
  obtain rfl : B = Fin.append B₁ B₂ := funext fun r => by
    induction r using Fin.addCases with
    | left i => simpa using (h₁ i _ (by simp)).2.2
    | right i => simpa using (h₂ i _ (by simp)).2.2
  exact (sameTotal_append L).2

/-- A factor over its own ring. -/
theorem Factor.map_id (F : Factor k σ) : F.map (RingHom.id _) = F := by
  obtain ⟨G, data⟩ := F
  exact Sigma.ext rfl (heq_of_eq (funext fun g =>
    Prod.ext rfl (Prod.ext (Finsupp.ext fun _ => rfl) (Finsupp.ext fun _ => rfl))))

/-- The variables of the free alphabet. -/
theorem isWeightedHomogeneous_X_inr (i : Fin c) :
    IsWeightedHomogeneous (Sum.elim wt fun j : Fin c => 2 * (((j : ℕ) : ℤ) + 1))
      (X (Sum.inr i) : MvPolynomial (σ ⊕ Fin c) k) (2 * (((i : ℕ) : ℤ) + 1)) :=
  isWeightedHomogeneous_X k _ _

/-- Renaming into the larger ring keeps the degrees. -/
theorem isWeightedHomogeneous_rename_inl {τ : Type} {w : τ → ℤ} {p : MvPolynomial σ k} {j : ℤ}
    (hp : IsWeightedHomogeneous wt p j) :
    IsWeightedHomogeneous (Sum.elim wt w) (rename Sum.inl p) j := by
  rw [show (rename Sum.inl : MvPolynomial σ k →ₐ[k] MvPolynomial (σ ⊕ τ) k) =
    aeval (fun v => X (Sum.inl v)) from algHom_ext fun v => by simp]
  exact isWeightedHomogeneous_aeval (fun v => isWeightedHomogeneous_X k _ (Sum.inl v)) hp

/-- **The rows that eliminate the free alphabet**: the first coefficients of a union with it are
exact and generate the kernel of a homogeneous substitution for its variables. -/
theorem exists_unionSubstitution (hcn : c ≤ n) {x : Fin a → MvPolynomial σ k}
    (hx : ∀ i, IsWeightedHomogeneous wt (x i) (2 * (((i : ℕ) : ℤ) + 1))) :
    ∃ ψ : MvPolynomial (σ ⊕ Fin c) k →ₐ[k] MvPolynomial σ k,
      ψ.comp (rename Sum.inl) = AlgHom.id k _ ∧
      (∀ p j, IsWeightedHomogeneous (Sum.elim wt fun j : Fin c => 2 * (((j : ℕ) : ℤ) + 1)) p j →
        IsWeightedHomogeneous wt (ψ p) j) ∧
      RingHom.ker ψ.toRingHom = Ideal.span (Set.range fun j : Fin c =>
        unionAlphabet n ((rename Sum.inl : _ →ₐ[k] MvPolynomial (σ ⊕ Fin c) k) ∘ x)
          (fun i => X (Sum.inr i)) (Fin.castLE hcn j)) ∧
      IsExact fun j : Fin c =>
        unionAlphabet n ((rename Sum.inl : _ →ₐ[k] MvPolynomial (σ ⊕ Fin c) k) ∘ x)
          (fun i => X (Sum.inr i)) (Fin.castLE hcn j) := by
  classical
  let wt' : σ ⊕ Fin c → ℤ := Sum.elim wt fun j => 2 * (((j : ℕ) : ℤ) + 1)
  let y : Fin a → MvPolynomial (σ ⊕ Fin c) k :=
    (rename Sum.inl : _ →ₐ[k] MvPolynomial (σ ⊕ Fin c) k) ∘ x
  let U : Fin c → MvPolynomial (σ ⊕ Fin c) k := fun j =>
    unionAlphabet n y (fun i => X (Sum.inr i)) (Fin.castLE hcn j)
  have hy : ∀ i, IsWeightedHomogeneous wt' (y i) (2 * (((i : ℕ) : ℤ) + 1)) := fun i =>
    isWeightedHomogeneous_rename_inl (hx i)
  have hU : ∀ j, IsWeightedHomogeneous wt' (U j) (2 * (((j : ℕ) : ℤ) + 1)) := fun j =>
    isWeightedHomogeneous_unionAlphabet hy isWeightedHomogeneous_X_inr (Fin.castLE hcn j)
  have hg : ∀ j, U j - X (Sum.inr j) ∈
      supported k (Set.range Sum.inl ∪ Sum.inr '' {i | i < j}) := fun j => by
    set S : Set (σ ⊕ Fin c) := Set.range Sum.inl ∪ Sum.inr '' {i | i < j}
    have hX : ∀ p, (alphabetPoly y).coeff p ∈ supported k S := fun p => by
      rcases p with _ | p
      · rw [coeff_zero_alphabetPoly]
        exact one_mem _
      · rw [coeff_succ_alphabetPoly]
        split_ifs
        · refine mem_supported.2 ((Finset.coe_subset.2 (vars_rename _ _)).trans ?_)
          simp [S]
        · exact zero_mem _
    have hB : ∀ q ≤ (j : ℕ),
        (alphabetPoly fun i : Fin c => (X (Sum.inr i) : MvPolynomial (σ ⊕ Fin c) k)).coeff q ∈
          supported k S := fun q hq => by
      rcases q with _ | q
      · rw [coeff_zero_alphabetPoly]
        exact one_mem _
      · rw [coeff_succ_alphabetPoly]
        split_ifs with h
        · exact Algebra.subset_adjoin
            ⟨Sum.inr ⟨q, h⟩, Or.inr ⟨_, Fin.lt_def.2 (by simp only; omega), rfl⟩, rfl⟩
        · exact zero_mem _
    simp only [U, unionAlphabet, Fin.val_castLE, Polynomial.coeff_mul]
    rw [← Finset.add_sum_erase _ _ (show (0, (j : ℕ) + 1) ∈ Finset.antidiagonal ((j : ℕ) + 1) by
      simp), coeff_zero_alphabetPoly, coeff_succ_alphabetPoly, dif_pos j.isLt, Fin.eta, one_mul,
      add_sub_cancel_left]
    refine sum_mem fun pq hpq => mul_mem (hX _) (hB _ ?_)
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.1 hpq
    rw [Finset.mem_antidiagonal] at hmem
    rcases Nat.eq_zero_or_pos pq.1 with h0 | h0
    · exact (hne (Prod.ext h0 (by simp only; omega))).elim
    · omega
  obtain ⟨q, hqd, hker, hexact⟩ := exists_triangular (wt := wt)
    (fun j : Fin c => 2 * (((j : ℕ) : ℤ) + 1)) (fun j => U j - X (Sum.inr j)) hg
    fun j => (hU j).sub (isWeightedHomogeneous_X_inr j)
  have hfun : (fun j => X (Sum.inr j) + (U j - X (Sum.inr j))) = U :=
    funext fun j => add_sub_cancel _ _
  rw [hfun] at hker hexact
  refine ⟨aeval (Sum.elim X q), algHom_ext fun v => by simp,
    fun p j hp => isWeightedHomogeneous_aeval (fun v => ?_) hp, hker, hexact⟩
  rcases v with v | v
  · exact isWeightedHomogeneous_X k wt v
  · exact hqd v

variable [CharZero k]

/-- **Two turns that share their backward edge**: the link between the forward alphabets beside
rows `(0, 0)`, the backward alphabet eliminated. -/
theorem sameTotal_turnPair (hn : a + c = n) {x x' : Fin a → MvPolynomial σ k}
    (hx : ∀ i, IsWeightedHomogeneous wt (x i) (2 * (((i : ℕ) : ℤ) + 1)))
    (hx' : ∀ i, IsWeightedHomogeneous wt (x' i) (2 * (((i : ℕ) : ℤ) + 1)))
    (s₁ s₂ : ℤ) (L : List (Factor k σ))
    (hL : ∀ F ∈ L, ∃ w, F.IsMorphic wt ((n : ℤ) + 1) w) :
    let wt' : σ ⊕ Fin c → ℤ := Sum.elim wt fun j => 2 * (((j : ℕ) : ℤ) + 1)
    let ι : MvPolynomial σ k →ₐ[k] MvPolynomial (σ ⊕ Fin c) k := rename Sum.inl
    let b : Fin c → MvPolynomial (σ ⊕ Fin c) k := fun j => X (Sum.inr j)
    SameTotal wt' wt ((n : ℤ) + 1)
      (listFamily (Factor.link n s₁ (unionAlphabet n (ι ∘ x) b) 0 ::
        Factor.link n s₂ 0 (unionAlphabet n (ι ∘ x') b) :: L.map (Factor.map · ι.toRingHom)))
      (listFamily (Factor.link n (s₁ + s₂) x x' ::
        Factor.ofRows ((n : ℤ) + 1) 0 (fun j : Fin a => 2 * ((c : ℤ) + (j : ℕ) + 1)) 0 0 ::
        Factor.ofRows ((n : ℤ) + 1) 0 (fun j : Fin c => 2 * ((a : ℤ) + (j : ℕ) + 1)) 0 0 ::
          L)) := by
  classical
  intro wt' ι b
  let γ : ℤ := (n : ℤ) + 1
  let U := unionAlphabet n (ι ∘ x) b
  let V := unionAlphabet n (ι ∘ x') b
  let d : Fin n → ℤ := fun i => 2 * (((i : ℕ) : ℤ) + 1)
  have hι : ∀ p j, IsWeightedHomogeneous wt p j → IsWeightedHomogeneous wt' (ι p) j :=
    fun p j hp => isWeightedHomogeneous_rename_inl hp
  -- the twist of the universal ring at these values
  let val : ∀ s : Fin 3, Fin (TurnPair.colour a c s) → MvPolynomial (σ ⊕ Fin c) k :=
    fun s => match s with
      | 0 => ι ∘ x
      | 1 => ι ∘ x'
      | 2 => b
  let φ : MvPolynomial (TurnPair.Var a c) k →ₐ[k] MvPolynomial (σ ⊕ Fin c) k :=
    aeval fun v => val v.1 v.2
  have hφd : ∀ p j, IsWeightedHomogeneous MarkedWeb.varDegree p j →
      IsWeightedHomogeneous wt' (φ p) j := fun p j hp => by
    refine isWeightedHomogeneous_aeval (fun v => ?_) hp
    obtain ⟨s, i⟩ := v
    fin_cases s
    · exact hι _ _ (hx i)
    · exact hι _ _ (hx' i)
    · exact isWeightedHomogeneous_X_inr i
  have hφ0 : ∀ i : Fin a, φ (X ⟨0, i⟩) = ι (x i) := fun i => by simp [φ, val]
  have hφ1 : ∀ i : Fin a, φ (X ⟨1, i⟩) = ι (x' i) := fun i => by simp [φ, val]
  have hout : ∀ j : Fin n, φ ((TurnPair.outsPoly k a c).coeff ((j : ℕ) + 1)) = U j := fun j => by
    rw [← AlgHom.coe_toRingHom, ← Polynomial.coeff_map, TurnPair.outsPoly, Polynomial.map_mul,
      segmentPoly_map_eq, segmentPoly_map_eq]
    simp only [U, unionAlphabet, φ, AlgHom.coe_toRingHom, aeval_X]
    rfl
  have hins : ∀ j : Fin n, φ ((TurnPair.insPoly k a c).coeff ((j : ℕ) + 1)) = V j := fun j => by
    rw [← AlgHom.coe_toRingHom, ← Polynomial.coeff_map, TurnPair.insPoly, Polynomial.map_mul,
      segmentPoly_map_eq, segmentPoly_map_eq]
    simp only [V, unionAlphabet, φ, AlgHom.coe_toRingHom, aeval_X]
    rfl
  let L₁ : Fin n → MvPolynomial (σ ⊕ Fin c) k := φ ∘ TurnPair.arcLeft k a c n
  let R₁ : Fin n → MvPolynomial (σ ⊕ Fin c) k := φ ∘ TurnPair.arcRight k a c n
  let Uc : Fin n → MvPolynomial (σ ⊕ Fin c) k := fun j => if (j : ℕ) < c then U j else 0
  have hφu : φ ∘ (fun j : Fin n => (TurnPair.outsPoly k a c).coeff ((j : ℕ) + 1)) = U := funext hout
  have hφv : φ ∘ (fun j : Fin n => (TurnPair.insPoly k a c).coeff ((j : ℕ) + 1)) = V := funext hins
  have hφz : φ ∘ (0 : Fin n → MvPolynomial (TurnPair.Var a c) k) = 0 := funext fun _ => map_zero φ
  have htw : TwistsTo wt' (2 * γ) (Sum.elim d d)
      (Sum.elim
        (Sum.elim (telescopingQuotient k (powerSumInElementary k n n) U 0)
          (telescopingQuotient k (powerSumInElementary k n n) 0 V))
        (Sum.elim (fun i => U i - (0 : Fin n → MvPolynomial (σ ⊕ Fin c) k) i)
          fun i => (0 : Fin n → MvPolynomial (σ ⊕ Fin c) k) i - V i))
      (Sum.elim (Sum.elim 0 L₁) (Sum.elim Uc R₁)) := by
    have h := (TurnPair.twistsTo_normal (k := k) hn).map (w' := wt') φ.toRingHom hφd
    rw [show TurnPair.rowDeg n = Sum.elim d d from
      funext fun r => by rcases r with i | i <;> rfl] at h
    convert h using 1 <;> funext z <;> rcases z with (j | j) | (j | j) <;>
      simp [TurnPair.entries, TurnPair.normal, map_telescopingQuotient, hφu, hφv, hφz, hout, hins,
        Uc, L₁, R₁, apply_ite φ]
  -- the rows after the twist
  have hR₁ : ∀ r, IsWeightedHomogeneous wt' (R₁ r) (d r) := fun r =>
    hφd _ _ (TurnPair.isWeightedHomogeneous_arcRight r)
  have hL₁ : ∀ r, IsWeightedHomogeneous wt' (L₁ r) (2 * γ - d r) := fun r =>
    hφd _ _ ((TurnPair.twistsTo_normal (k := k) hn).isWeightedHomogeneous
      TurnPair.isWeightedHomogeneous_entries (Sum.inl (Sum.inr r)))
  obtain ⟨ψ, hψι, hψd, hψker, hψex⟩ :=
    exists_unionSubstitution (k := k) (c := c) (n := n) (wt := wt) (by omega) hx
  let U₁ : Fin c → MvPolynomial (σ ⊕ Fin c) k := fun j => U (Fin.castLE (by omega) j)
  let dA : Fin a → ℤ := fun j => 2 * ((c : ℤ) + (j : ℕ) + 1)
  let dC : Fin c → ℤ := fun j => 2 * ((a : ℤ) + (j : ℕ) + 1)
  let d₁ : Fin c → ℤ := fun j => 2 * (((j : ℕ) : ℤ) + 1)
  let E := Factor.ofRows γ 0 d₁ (0 : Fin c → MvPolynomial (σ ⊕ Fin c) k) U₁
  let ZA := Factor.ofRows γ 0 dA (0 : Fin a → MvPolynomial (σ ⊕ Fin c) k) 0
  let ZC := Factor.ofRows γ 0 dC (0 : Fin c → MvPolynomial (σ ⊕ Fin c) k) 0
  let A := Factor.ofRows γ (s₁ + s₂) d L₁ R₁
  let A' := Factor.link n (s₁ + s₂) (ι ∘ x) (ι ∘ x')
  let M := L.map (Factor.map · ι.toRingHom)
  have hM : ∀ F ∈ M, ∃ w, F.IsMorphic wt' γ w := fun F hF => by
    obtain ⟨F₀, hF₀, rfl⟩ := List.mem_map.1 hF
    obtain ⟨w, hw⟩ := hL F₀ hF₀
    exact ⟨_, hw.map hι⟩
  have hz : ∀ {m : ℕ} (e : Fin m → ℤ), ∃ w, (Factor.ofRows γ 0 e
      (0 : Fin m → MvPolynomial (σ ⊕ Fin c) k) 0).IsMorphic wt' γ w := fun e =>
    ⟨_, Factor.isMorphic_ofRows (fun r => isWeightedHomogeneous_zero k wt' _)
      fun r => isWeightedHomogeneous_zero k wt' _⟩
  have hE : ∃ w, E.IsMorphic wt' γ w :=
    ⟨_, Factor.isMorphic_ofRows (fun r => isWeightedHomogeneous_zero k wt' _) fun r =>
      isWeightedHomogeneous_unionAlphabet (fun i => hι _ _ (hx i)) isWeightedHomogeneous_X_inr _⟩
  refine ((sameTotal_twist_pair M htw).1).trans ?_
  -- the shift of the first factor goes to the arc
  refine (sameTotal_append M).1.trans ?_
  rw [show s₁ + s₂ = 0 + (s₁ + s₂) from (zero_add _).symm]
  refine (sameTotal_append M).2.trans ?_
  rw [zero_add]
  refine (sameTotal_split (a := c) (c := a) (by omega) (show (0 : ℤ) = 0 + 0 by simp)
    (d₁ := d₁) (d₂ := dA) (A₁ := 0) (B₁ := U₁) (A₂ := 0) (B₂ := 0) ?_ ?_ (A :: M)).trans ?_
  · intro i j hj
    obtain ⟨_, _⟩ := j
    subst hj
    exact ⟨rfl, rfl, by simp [Uc, U₁]; rfl⟩
  · intro i j hj
    refine ⟨by simp [d, dA, hj], rfl, ?_⟩
    simp [Uc, show ¬(j : ℕ) < c by omega]
  refine (sameTotal_perm (L' := A :: E :: ZA :: M) (List.perm_middle (l₁ := [E, ZA]))
    fun F hF => ?_).trans ?_
  · simp only [List.cons_append, List.nil_append, List.mem_cons] at hF
    rcases hF with rfl | rfl | rfl | hF
    · exact hE
    · exact hz dA
    · exact ⟨_, Factor.isMorphic_ofRows hL₁ hR₁⟩
    · exact hM F hF
  refine (sameTotal_split hn (add_zero (s₁ + s₂)).symm
    (d₁ := fun j : Fin a => 2 * (((j : ℕ) : ℤ) + 1)) (d₂ := dC)
    (A₁ := telescopingQuotient k (powerSumInElementary k a n) (ι ∘ x) (ι ∘ x'))
    (B₁ := fun i => ι (x i) - ι (x' i)) (A₂ := 0) (B₂ := 0) ?_ ?_ (E :: ZA :: M)).trans ?_
  · intro i j hj
    refine ⟨by simp [d, hj], ?_, ?_⟩
    · simp only [L₁, Function.comp_apply, TurnPair.arcLeft, dif_pos (show (j : ℕ) < a by omega),
        map_telescopingQuotient]
      congr 1 <;> first | exact funext hφ0 | exact funext hφ1 | exact Fin.ext hj
    · simp [R₁, TurnPair.arcRight, hj, map_sub, hφ0, hφ1]
  · intro i j hj
    have hja : ¬(j : ℕ) < a := by omega
    refine ⟨by simp [d, dC, hj], ?_, ?_⟩ <;> simp [L₁, R₁, TurnPair.arcLeft, TurnPair.arcRight, hja]
  refine (sameTotal_perm (L' := E :: A' :: ZA :: ZC :: M)
    ((List.perm_middle (l₁ := [A', ZC])).trans
      (List.Perm.cons _ (List.Perm.cons _ (List.Perm.swap _ _ _)))) fun F hF => ?_).trans ?_
  · simp only [List.cons_append, List.nil_append, List.mem_cons] at hF
    rcases hF with rfl | rfl | rfl | rfl | hF
    · exact ⟨_, Factor.isMorphic_link (fun i => hι _ _ (hx i)) fun i => hι _ _ (hx' i)⟩
    · exact hz dC
    · exact hE
    · exact hz dA
    · exact hM F hF
  -- the elimination
  obtain ⟨e, he, hq⟩ := isKoszulHead_ofRows (γ := γ)
    (F := listFamily (E :: A' :: ZA :: ZC :: M)) (m := (A' :: ZA :: ZC :: M).length) rfl
  have hsurj : Function.Surjective ψ := fun p => ⟨ι p, AlgHom.congr_fun hψι p⟩
  refine (sameTotal_eliminate he hψex ((hq ∅).trans (by simp [rowsDegree])) ψ hsurj hψker
    hψd).trans (sameTotal_of_eq ?_)
  have hcomp : ψ.toRingHom.comp ι.toRingHom = RingHom.id _ :=
    congrArg AlgHom.toRingHom hψι
  have hfun : ∀ p, ψ (ι p) = p := AlgHom.congr_fun hψι
  have hx₀ : ψ ∘ ι ∘ x = x := funext fun i => hfun _
  have hx₀' : ψ ∘ ι ∘ x' = x' := funext fun i => hfun _
  have hψ0 : ∀ {m : ℕ},
      ψ.toRingHom ∘ (0 : Fin m → MvPolynomial (σ ⊕ Fin c) k) = 0 :=
    funext fun _ => map_zero ψ.toRingHom
  simp only [A', ZA, ZC, List.map_cons, M, List.map_map, Factor.map_link, Factor.map_ofRows, hx₀,
    hx₀', hψ0, γ, dA, dC]
  congr 3
  refine (List.map_congr_left fun F _ => ?_).trans (List.map_id L)
  rw [Function.comp_apply, Factor.map_map, hcomp, Factor.map_id, id]

end FoamCat.ColouredKR

end
