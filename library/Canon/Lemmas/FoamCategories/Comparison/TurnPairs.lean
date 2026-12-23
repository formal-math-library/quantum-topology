/-
Pairs of turns that share their backward edges, all reduced.
-/
import Canon.Lemmas.FoamCategories.Comparison.CutMarks
import Canon.Lemmas.FoamCategories.Comparison.PairReduction

/-!
# Pairs of turns reduced

Every pair of links from `0` to a union and from a union to `0` that share a free alphabet of their
own is reduced as one pair is, the others being passengers.

* `FoamCat.ColouredKR.sameTotal_turnPairs`: **all the reductions**.
-/

noncomputable section

namespace FoamCat.ColouredKR

open MvPolynomial

variable {k σ : Type} [Field k] [CharZero k] {n m : ℕ} {wt : σ → ℤ}

/-- **All pairs of turns**: each becomes the link between its forward alphabets beside two blocks
of zero rows, the first of which carries the shift of the pair. -/
theorem sameTotal_turnPairs (a c : Fin m → ℕ) (hn : ∀ i, a i + c i = n)
    (x x' : ∀ i, Fin (a i) → MvPolynomial σ k)
    (hx : ∀ i j, IsWeightedHomogeneous wt (x i j) (2 * (((j : ℕ) : ℤ) + 1)))
    (hx' : ∀ i j, IsWeightedHomogeneous wt (x' i j) (2 * (((j : ℕ) : ℤ) + 1)))
    (s₁ s₂ : Fin m → ℤ) (L : List (Factor k σ))
    (hL : ∀ F ∈ L, ∃ w, F.IsMorphic wt ((n : ℤ) + 1) w) :
    let ι : MvPolynomial σ k →ₐ[k] MvPolynomial (σ ⊕ Σ i, Fin (c i)) k := rename Sum.inl
    let b : ∀ i, Fin (c i) → MvPolynomial (σ ⊕ Σ i, Fin (c i)) k := fun i j =>
      X (Sum.inr ⟨i, j⟩)
    SameTotal (Sum.elim wt fun v : (Σ i, Fin (c i)) => 2 * (((v.2 : ℕ) : ℤ) + 1)) wt
      ((n : ℤ) + 1)
      (listFamily (((List.finRange m).flatMap fun i =>
        [Factor.link n (s₁ i) (unionAlphabet n (ι ∘ x i) (b i)) 0,
          Factor.link n (s₂ i) 0 (unionAlphabet n (ι ∘ x' i) (b i))]) ++
        L.map (Factor.map · ι.toRingHom)))
      (listFamily (((List.finRange m).flatMap fun i =>
        [Factor.link n 0 (x i) (x' i),
          Factor.ofRows ((n : ℤ) + 1) (s₁ i + s₂ i)
            (fun j : Fin (a i) => 2 * ((c i : ℤ) + (j : ℕ) + 1)) 0 0,
          Factor.ofRows ((n : ℤ) + 1) 0
            (fun j : Fin (c i) => 2 * ((a i : ℤ) + (j : ℕ) + 1)) 0 0]) ++ L)) := by
  induction m generalizing L with
  | zero =>
    intro ι b
    let ψ : MvPolynomial (σ ⊕ Σ i, Fin (c i)) k →ₐ[k] MvPolynomial σ k :=
      aeval (Sum.elim X fun v => v.1.elim0)
    have hψι : ∀ p, ψ (ι p) = p := fun p => AlgHom.congr_fun
      (show ψ.comp ι = AlgHom.id k _ from algHom_ext fun u => by simp [ψ, ι]) p
    have hιψ : ∀ p, ι (ψ p) = p := fun p => AlgHom.congr_fun
      (show ι.comp ψ = AlgHom.id k _ from algHom_ext fun v => by
        rcases v with v | v
        · simp [ψ, ι]
        · exact v.1.elim0) p
    refine (sameTotal_map _ ψ ⟨Function.LeftInverse.injective hιψ, fun p => ⟨_, hψι p⟩⟩
      fun p j hp => isWeightedHomogeneous_aeval (fun v => ?_) hp).trans (sameTotal_of_eq ?_)
    · rcases v with v | v
      · exact isWeightedHomogeneous_X k wt v
      · exact v.1.elim0
    simp only [List.finRange_zero, List.flatMap_nil, List.nil_append, List.map_map]
    refine (List.map_congr_left fun F _ => ?_).trans (List.map_id L)
    rw [Function.comp_apply, Factor.map_map,
      show ψ.toRingHom.comp ι.toRingHom = RingHom.id _ from RingHom.ext hψι, Factor.map_id, id]
  | succ m ih =>
    intro ι b
    let γ : ℤ := (n : ℤ) + 1
    let τ := σ ⊕ Σ i : Fin m, Fin (c i.succ)
    let wτ : τ → ℤ := Sum.elim wt fun v => 2 * (((v.2 : ℕ) : ℤ) + 1)
    let ιτ : MvPolynomial σ k →ₐ[k] MvPolynomial τ k := rename Sum.inl
    let ι₀ : MvPolynomial τ k →ₐ[k] MvPolynomial (τ ⊕ Fin (c 0)) k := rename Sum.inl
    let w₀ : τ ⊕ Fin (c 0) → ℤ := Sum.elim wτ fun j => 2 * (((j : ℕ) : ℤ) + 1)
    let bτ : ∀ i : Fin m, Fin (c i.succ) → MvPolynomial τ k := fun i j => X (Sum.inr ⟨i, j⟩)
    let pairs : Fin m → List (Factor k τ) := fun i =>
      [Factor.link n (s₁ i.succ) (unionAlphabet n (ιτ ∘ x i.succ) (bτ i)) 0,
        Factor.link n (s₂ i.succ) 0 (unionAlphabet n (ιτ ∘ x' i.succ) (bτ i))]
    let P := (List.finRange m).flatMap pairs
    let out : Fin (m + 1) → List (Factor k σ) := fun i =>
      [Factor.link n 0 (x i) (x' i),
        Factor.ofRows γ (s₁ i + s₂ i) (fun j : Fin (a i) => 2 * ((c i : ℤ) + (j : ℕ) + 1)) 0 0,
        Factor.ofRows γ 0 (fun j : Fin (c i) => 2 * ((a i : ℤ) + (j : ℕ) + 1)) 0 0]
    -- the variables of the first pair apart
    let θ : (σ ⊕ Σ i, Fin (c i)) ≃ τ ⊕ Fin (c 0) :=
      { toFun := Sum.elim (fun u => Sum.inl (Sum.inl u)) fun v =>
          Fin.cases (motive := fun i => Fin (c i) → τ ⊕ Fin (c 0)) Sum.inr
            (fun i j => Sum.inl (Sum.inr ⟨i, j⟩)) v.1 v.2
        invFun := Sum.elim (Sum.elim Sum.inl fun v => Sum.inr ⟨v.1.succ, v.2⟩)
          fun j => Sum.inr ⟨0, j⟩
        left_inv := by
          rintro (u | ⟨i, j⟩)
          · rfl
          · induction i using Fin.cases <;> rfl
        right_inv := by
          rintro ((u | ⟨i, j⟩) | j) <;> rfl }
    let φ : MvPolynomial (σ ⊕ Σ i, Fin (c i)) k →ₐ[k] MvPolynomial (τ ⊕ Fin (c 0)) k :=
      (renameEquiv k θ).toAlgHom
    have hφι : ∀ p, φ (ι p) = ι₀ (ιτ p) := fun p => AlgHom.congr_fun
      (show φ.comp ι = ι₀.comp ιτ from algHom_ext fun u => by simp [φ, ι, ι₀, ιτ, θ]) p
    have hb₀ : φ ∘ b 0 = fun j => X (Sum.inr j) := funext fun j => by simp [φ, b, θ]
    have hb : ∀ i : Fin m, φ ∘ b i.succ = ι₀ ∘ bτ i :=
      fun i => funext fun j => by simp [φ, b, θ, ι₀, bτ]
    have hιτ : ∀ i j, IsWeightedHomogeneous wτ (ιτ (x i j)) (2 * (((j : ℕ) : ℤ) + 1)) ∧
        IsWeightedHomogeneous wτ (ιτ (x' i j)) (2 * (((j : ℕ) : ℤ) + 1)) := fun i j =>
      ⟨isWeightedHomogeneous_rename_inl (hx i j), isWeightedHomogeneous_rename_inl (hx' i j)⟩
    have hLτ : ∀ F ∈ L.map (Factor.map · ιτ.toRingHom), ∃ w, F.IsMorphic wτ γ w := fun F hF => by
      obtain ⟨G, hG, rfl⟩ := List.mem_map.1 hF
      obtain ⟨w, hw⟩ := hL G hG
      exact ⟨_, hw.map fun p j hp => isWeightedHomogeneous_rename_inl hp⟩
    have hP : ∀ F ∈ P, ∃ w, F.IsMorphic wτ γ w := fun F hF => by
      obtain ⟨i, -, hi⟩ := List.mem_flatMap.1 hF
      have hb' : ∀ j, IsWeightedHomogeneous wτ (bτ i j) (2 * (((j : ℕ) : ℤ) + 1)) :=
        fun j => isWeightedHomogeneous_X k wτ _
      simp only [pairs, List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl
      · exact ⟨_, Factor.isMorphic_link
          (isWeightedHomogeneous_unionAlphabet (fun j => (hιτ _ j).1) hb')
          fun j => isWeightedHomogeneous_zero k wτ _⟩
      · exact ⟨_, Factor.isMorphic_link (fun j => isWeightedHomogeneous_zero k wτ _)
          (isWeightedHomogeneous_unionAlphabet (fun j => (hιτ _ j).2) hb')⟩
    have hout : ∀ i, ∀ F ∈ out i, ∃ w, F.IsMorphic wt γ w := fun i F hF => by
      simp only [out, List.mem_cons, List.not_mem_nil, or_false] at hF
      rcases hF with rfl | rfl | rfl
      · exact ⟨_, Factor.isMorphic_link (hx i) (hx' i)⟩
      all_goals exact ⟨_, Factor.isMorphic_ofRows (fun r => isWeightedHomogeneous_zero k wt _)
        fun r => isWeightedHomogeneous_zero k wt _⟩
    refine SameTotal.trans (wt' := w₀) (sameTotal_map _ φ (renameEquiv k θ).bijective
      fun p j hp => ?_) ?_
    · change IsWeightedHomogeneous w₀ (rename θ p) j
      rw [show (rename θ : _ →ₐ[k] MvPolynomial (τ ⊕ Fin (c 0)) k) = aeval (fun v => X (θ v)) from
        algHom_ext fun v => by simp]
      refine isWeightedHomogeneous_aeval (fun v => ?_) hp
      have e : Sum.elim wt (fun v : (Σ i, Fin (c i)) => 2 * (((v.2 : ℕ) : ℤ) + 1)) v =
          w₀ (θ v) := by
        rcases v with u | ⟨i, j⟩
        · rfl
        · induction i using Fin.cases <;> rfl
      exact e ▸ isWeightedHomogeneous_X k w₀ (θ v)
    refine (sameTotal_of_eq (L' := Factor.link n (s₁ 0)
        (unionAlphabet n (ι₀ ∘ (ιτ ∘ x 0)) fun j => X (Sum.inr j)) 0 ::
      Factor.link n (s₂ 0) 0 (unionAlphabet n (ι₀ ∘ (ιτ ∘ x' 0)) fun j => X (Sum.inr j)) ::
      (P ++ L.map (Factor.map · ιτ.toRingHom)).map (Factor.map · ι₀.toRingHom)) ?_).trans ?_
    · have hU : ∀ {a' c' : ℕ} (u : Fin a' → MvPolynomial σ k)
          (v : Fin c' → MvPolynomial (σ ⊕ Σ i, Fin (c i)) k),
          φ ∘ unionAlphabet n (ι ∘ u) v = unionAlphabet n (ι₀ ∘ (ιτ ∘ u)) (φ ∘ v) := fun u v => by
        rw [← AlgHom.coe_toRingHom, map_unionAlphabet]
        exact congrArg (unionAlphabet n · _) (funext fun j => hφι (u j))
      have hU' : ∀ {a' c' : ℕ} (u : Fin a' → MvPolynomial τ k) (v : Fin c' → MvPolynomial τ k),
          ι₀ ∘ unionAlphabet n u v = unionAlphabet n (ι₀ ∘ u) (ι₀ ∘ v) := fun u v => by
        rw [← AlgHom.coe_toRingHom, map_unionAlphabet]
      have h0 : φ ∘ (0 : Fin n → MvPolynomial (σ ⊕ Σ i, Fin (c i)) k) = 0 :=
        funext fun _ => map_zero φ
      have h0' : ι₀ ∘ (0 : Fin n → MvPolynomial τ k) = 0 := funext fun _ => map_zero ι₀
      simp only [List.finRange_succ, List.flatMap_cons, List.flatMap_map, List.map_append,
        List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.map_flatMap,
        List.map_map, Factor.map_link, hU, hb₀, h0, hb, P, pairs, hU', h0']
      refine congrArg (List.cons _) (congrArg (List.cons _) (congrArg₂ (· ++ ·) rfl ?_))
      refine List.map_congr_left fun F _ => ?_
      simp only [Function.comp_apply, Factor.map_map]
      exact congrArg (Factor.map F) (RingHom.ext hφι)
    refine (sameTotal_turnPair (hn 0) (fun j => (hιτ 0 j).1) (fun j => (hιτ 0 j).2) (s₁ 0) (s₂ 0)
      (P ++ L.map (Factor.map · ιτ.toRingHom))
      fun F hF => (List.mem_append.1 hF).elim (hP F) (hLτ F)).trans ?_
    refine (sameTotal_shift₃ (t₁ := 0) (t₂ := s₁ 0 + s₂ 0) (t₃ := 0) (by ring) _).trans ?_
    refine (sameTotal_perm (L' := P ++ (out 0 ++ L).map (Factor.map · ιτ.toRingHom)) ?_ ?_).trans ?_
    · have h0 : ∀ {q : ℕ}, ιτ.toRingHom ∘ (0 : Fin q → MvPolynomial σ k) = 0 :=
        funext fun _ => map_zero ιτ.toRingHom
      simp only [out, List.map_append, List.map_cons, List.map_nil, Factor.map_link,
        Factor.map_ofRows, h0]
      refine List.Perm.trans ?_ (List.perm_append_comm_assoc _ _ _)
      exact List.Perm.refl _
    · intro F hF
      simp only [List.mem_cons, List.mem_append] at hF
      rcases hF with rfl | rfl | rfl | hF | hF
      · exact ⟨_, Factor.isMorphic_link (fun j => (hιτ 0 j).1) fun j => (hιτ 0 j).2⟩
      · exact ⟨_, Factor.isMorphic_ofRows (fun r => isWeightedHomogeneous_zero k wτ _)
          fun r => isWeightedHomogeneous_zero k wτ _⟩
      · exact ⟨_, Factor.isMorphic_ofRows (fun r => isWeightedHomogeneous_zero k wτ _)
          fun r => isWeightedHomogeneous_zero k wτ _⟩
      · exact hP F hF
      · exact hLτ F hF
    refine (ih (fun i => a i.succ) (fun i => c i.succ) (fun i => hn _) (fun i => x i.succ)
      (fun i => x' i.succ) (fun i => hx _) (fun i => hx' _) (fun i => s₁ i.succ)
      (fun i => s₂ i.succ) (out 0 ++ L)
      fun F hF => (List.mem_append.1 hF).elim (hout 0 F) (hL F)).trans ?_
    refine (sameTotal_perm (List.perm_append_comm_assoc _ _ _) fun F hF => ?_).trans
      (sameTotal_of_eq ?_)
    · rcases List.mem_append.1 hF with hF | hF
      · obtain ⟨i, -, hi⟩ := List.mem_flatMap.1 hF
        exact hout i.succ F hi
      · exact (List.mem_append.1 hF).elim (hout 0 F) (hL F)
    simp only [List.finRange_succ, List.flatMap_cons, List.flatMap_map, out, γ,
      List.append_assoc]

end FoamCat.ColouredKR

end
