/-
The direction of a branch, by the letters of its discs.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.BranchWords
import Canon.Lemmas.FurtherProofs.KnotContact.Limits.WordLetters
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.BranchDirection

/-!
# The direction of a branch, by letters

The discs of a branch with signs form a signed row.  So the signs determine in which direction the
necks get longer, once the word of the discs near the branch is the one that its discs spell.

## Main results

* `KnotContact.Gluing.IsBranch.isBranchDirection_of_letters`: the direction of the necks.
-/

open Set Filter Topology UpperHalfPlane

noncomputable section

namespace KnotContact

open Compactness Gluing

variable {ν : Type} {𝒯 : Set Target} {L : Set Phase} {R δ : ℝ} {V : Cylinders ν}
  {N : Phase → Phase} {T : Target} {F G : FramedTarget} {S : Subgroup ℝˣ} {A : Set HalfMap}
  {κ : HalfMap → (ℍ → Phase) → ℤ} {ι ι' : Type} {k₀ k₁ n₀ n₁ K : ℕ} {k' n' : ι → ℕ}
  {D₀ : MarkedDisc k₀ n₀} {D₁ : MarkedDisc k₁ n₁} {E : ∀ i, MarkedDisc (k' i) (n' i)}
  {p₀ : Fin k₀} {p : ι → Fin k₁} {c : ν} {e₀ : Fin k₀ → ν} {e₁ : Fin k₁ → ν}
  {e' : ∀ i, Fin (k' i) → ν}

/-- A branch with its last discs numbered in another way. -/
theorem Gluing.IsBranch.comp_equiv {σ : ℝ} (h : IsBranch 𝒯 L R V N D₀ D₁ E p₀ p c e₀ e₁ e' σ T)
    (τ : ι' ≃ ι) : IsBranch 𝒯 L R V N D₀ D₁ (fun i => E (τ i)) p₀ (fun i => p (τ i)) c e₀ e₁
      (fun i => e' (τ i)) σ T where
  injective := h.injective.comp τ.injective
  last := ⟨h.last.1, fun i => h.last.2 _⟩
  mem := ⟨h.mem.1, h.mem.2.1, h.mem.2.2.1, fun i => h.mem.2.2.2 _⟩
  isRegular := ⟨h.isRegular.1, h.isRegular.2.1, fun i => h.isRegular.2.2 _⟩
  strictMono := ⟨h.strictMono.1, h.strictMono.2.1, fun i => h.strictMono.2.2 _⟩
  isEndDisc := h.isEndDisc
  isEndDisc_middle := h.isEndDisc_middle
  isEndDisc_last := fun i => h.isEndDisc_last _
  sign := h.sign
  action_pos := ⟨h.action_pos.1, h.action_pos.2.1, fun i => h.action_pos.2.2 _⟩
  isSame := ⟨h.isSame.1, fun i => h.isSame.2 _⟩
  isBelow := by
    rw [show range (fun i => p (τ i)) = range p from τ.surjective.range_comp p]
    exact h.isBelow

/-- The direction does not depend on how the last discs are numbered. -/
theorem Gluing.IsBranchDirection.of_comp_equiv {σ : ℝ} {d : ℤ} (τ : ι' ≃ ι)
    (h : IsBranchDirection N D₀ D₁ (fun i => E (τ i)) p₀ (fun i => p (τ i)) S σ A κ d) :
    IsBranchDirection N D₀ D₁ E p₀ p S σ A κ d := by
  filter_upwards [h] with ρ h
  filter_upwards [h] with ε h γ t R c a₀ b₀ a₁ b₁ a' b' r χ α₀ β₀ α₁ β₁ α' β' hγ hγA hcr hn hχ ht₀
    ht₁ ht'
  exact h γ t R c a₀ b₀ a₁ b₁ (fun i => a' (τ i)) (fun i => b' (τ i)) r χ α₀ β₀ α₁ β₁
    (fun i => α' (τ i)) (fun i => β' (τ i)) hγ hγA hcr ⟨hn.inv_lt, hn.eq_zero, hn.isNormal,
      hn.isNormal_middle, fun i => hn.isNormal_last _, hn.near_middle, fun i => hn.near_last _⟩ hχ
        ht₀ ht₁ fun i => ht' _

/-- **The direction of the necks of a branch**, by the letters of its discs.  The letters have ends
`z` and operators `op`, and the maps have the letters `e` of the branch. -/
theorem Gluing.IsBranch.isBranchDirection_of_letters [Fintype ι] {D₁ : MarkedDisc k₁ 3}
    {Z : Type} {z : Z → ν} {op : Z → EndOperator} {l₀ : Fin k₀ → Z} {l₁ : Fin k₁ → Z}
    {l' : ∀ i, Fin (k' i) → Z} {e : Fin K → Z} {v : Fin k₁ → FreeMonoid Z} {σ : ℤˣ} {r r₁ : Vec}
    {r' : ι → Vec} {C₀ : EndOperator} {C : Fin k₀ → EndOperator} {C₁ : Fin k₁ → EndOperator}
    {C' : ∀ i, Fin (k' i) → EndOperator} {τ₀ τ₁ : ℤˣ} {τ' : ι → ℤˣ}
    (h : IsBranch 𝒯 L R V N D₀ D₁ E p₀ p c e₀ e₁ e' (σ : ℤ) T) (hG : IsGluingSetting 𝒯 L R V N δ)
    (hF : F.IsTame L ∧ F.SpansVelocities L) (hF₁ : G.IsTame L ∧ G.SpansVelocities L)
    (hTF : EqOn T.acs F.acs punctured)
    (hS : S = ⊥ ∧ n₀ = 2 ∨ n₀ = 3 ∧ F.IsConic L ∧ ∀ s : ℝ, 0 < s → (T.scale s).IsSame T)
    (hlow : (∀ s > 0, ∀ y : Phase, y.2 ≠ 0 → F.MatchesAt L G s y) ∨
      S = ⊥ ∧ σ = 1 ∧ (∀ j ∉ range p, 0 < V.action (e₁ j)) ∧
        ∃ M > 0, ∀ s > 0, ∀ y : Phase, y.2 ≠ 0 → ‖y.2‖ < M → F.MatchesAt L G s y)
    (hs₀ : D₀.IsSigned F r C₀ C τ₀) (hs₁ : D₁.IsSigned G r₁ (C p₀) C₁ τ₁)
    (hs' : ∀ i, n' i = 2 ∧ (E i).IsSigned F (r' i) (C₁ (p i)) (C' i) (τ' i))
    (hcap : C₀.IsCap r ∧ (C p₀).IsCap r₁ ∧ ∀ i, (C₁ (p i)).IsCap (r' i))
    (hop : ∀ x, ∃ v, (op x).IsCap v) (h₀ : ∀ j ≠ p₀, e₀ j = z (l₀ j) ∧ C j = op (l₀ j))
    (h₁ : ∀ j ∉ range p, e₁ j = z (l₁ j) ∧ C₁ j = op (l₁ j))
    (h' : ∀ i j, e' i j = z (l' i j) ∧ C' i j = op (l' i j))
    (hv : ∀ i, v (p i) = .ofList (List.ofFn (l' i))) (hv' : ∀ j ∉ range p, v j = .of (l₁ j))
    (hw : (List.ofFn (Function.update (fun j => .of (l₀ j)) p₀ (List.ofFn v).prod)).prod =
      FreeMonoid.ofList (List.ofFn e))
    (hA : HasSlices S A) (hκ : IsDirection S A κ)
    (hdir : F.Directs S A (fun x u => IsEndDisc T L R V x c (fun i => z (e i)) u) r n₀ C₀
      (fun i => op (e i)) κ) :
    IsBranchDirection N D₀ D₁ E p₀ p S (σ : ℤ) A κ ((-σ) ^ Fintype.card ι *
      ((-1) ^ (∑ j with j ≠ p₀, (C j).index) * (τ₀ * τ₁ * ∏ i, τ' i)) : ℤˣ) := by
  obtain ⟨m, hm, ⟨τ⟩⟩ : ∃ m, Fintype.card ι = m ∧ Nonempty (Fin m ≃ ι) :=
    ⟨_, rfl, ⟨(Fintype.equivFin ι).symm⟩⟩
  rw [hm]
  refine .of_comp_equiv τ ?_
  let W : Fin (m + 1 + 1) → RowDisc ν := branchRow τ ⟨k₀, n₀, D₀, c, e₀, F⟩
    ⟨k₁, 3, D₁, e₀ p₀, e₁, G⟩ fun i : ι => ⟨k' i, n' i, E i, e₁ (p i), e' i, F⟩
  have hb : IsBranch 𝒯 L R V N (W 0).disc (W 1).disc (fun i : Fin m => (W i.succ.succ).disc) p₀
      (fun i => p (τ i)) (W 0).top (W 0).ends (W 1).ends (fun i => (W i.succ.succ).ends) (σ : ℤ)
        T := h.comp_equiv τ
  have hrange : range (fun i => p (τ i)) = range p := τ.surjective.range_comp p
  have h2 (j) : ∃ v, (C j).IsCap v ∧ (j = p₀ → v = r₁) := by
    obtain rfl | hj := eq_or_ne j p₀
    · exact ⟨r₁, hcap.2.1, fun _ => rfl⟩
    · obtain ⟨v, hv⟩ := hop (l₀ j)
      exact ⟨v, (h₀ j hj).2 ▸ hv, fun h3 => (hj h3).elim⟩
  have h3 (j) : ∃ v, (C₁ j).IsCap v ∧ ∀ i, j = p i → v = r' i := by
    by_cases hj : j ∈ range p
    · obtain ⟨i, rfl⟩ := hj
      exact ⟨r' i, hcap.2.2 i, fun i' hi' => congrArg r' (h.injective hi')⟩
    · obtain ⟨v, hv⟩ := hop (l₁ j)
      exact ⟨v, (h₁ j hj).2 ▸ hv, fun i hi => (hj ⟨i, hi.symm⟩).elim⟩
  have h4 (i j) : ∃ v, (C' i j).IsCap v := (h' i j).2 ▸ hop _
  choose w₀ hw₀ hw₀' using h2
  choose w₁ hw₁ hw₁' using h3
  choose w' hw' using h4
  let cons {α : Type} (f₀ : Fin k₀ → α) (f₁ : Fin k₁ → α) (f' : ∀ i, Fin (k' i) → α) (i) :
      Fin (W i).arity → α := Fin.cases f₀ (Fin.cases f₁ fun i => f' (τ i)) i
  have hn₀ : 1 < n₀ := by rcases hS with h2 | h2 <;> omega
  have hm₁ : m ≤ 1 := by
    have := h.subsingleton
    exact hm ▸ Fintype.card_le_one_iff_subsingleton.2 this
  have hlast {k : ℕ} {a b : Fin k} (hb : ∀ j, j ≤ b) (ha : (a : ℕ) + 1 = k) : a = b := by
    refine (hb a).antisymm (Fin.le_def.2 ?_)
    have := b.isLt
    lia
  have hone (i : Fin m) : i.succ.castSucc = 1 := Fin.ext (by simp; lia)
  have hW : IsSignedRow 𝒯 L R V N W (branchRow τ r r₁ r') (cons w₀ w₁ w')
      (branchRow τ C₀ (C p₀) fun i => C₁ (p i)) (cons C C₁ C') (branchRow τ τ₀ τ₁ τ') :=
    { isSetting := hG.toIsSetting
      isRetraction := hG.isRetraction
      exists_exponent := hG.exists_exponent
      isTame := Fin.cases hF (Fin.cases hF₁ fun _ => hF)
      isEndDisc := Fin.cases ⟨h.mem.2.1, h.isEndDisc⟩ (Fin.cases ⟨h.mem.2.2.1, h.isEndDisc_middle⟩
        fun i => ⟨h.mem.2.2.2 _, h.isEndDisc_last _⟩)
      isSpread := Fin.cases ⟨h.isRegular.1.1, h.strictMono.1⟩
        (Fin.cases ⟨h.isRegular.2.1.1, h.strictMono.2.1⟩
          fun i => ⟨(h.isRegular.2.2 _).1, h.strictMono.2.2 _⟩)
      isSigned := Fin.cases ⟨hn₀, hs₀⟩ (Fin.cases ⟨Nat.one_lt_succ_succ 1, hs₁⟩
        fun i => ⟨one_lt_two.trans_eq (hs' (τ i)).1.symm, (hs' _).2⟩)
      isCap := Fin.cases ⟨hcap.1, hw₀⟩ (Fin.cases ⟨hcap.2.1, hw₁⟩ fun i => ⟨hcap.2.2 _, hw' _⟩)
      pos := by
        refine Fin.cases (Fin.pos p₀) fun i => ?_
        rw [hone]
        exact Fin.pos (p (τ i))
      link := by
        refine Fin.cases (fun a ha => ?_) fun i => ?_
        · have h5 : a = p₀ := hlast h.last.1 ha
          exact ⟨congrArg C h5, hw₀' _ h5, congrArg e₀ h5⟩
        · rw [hone]
          intro a ha
          have h5 : a = p (τ i) := hlast (h.last.2 _) ha
          exact ⟨congrArg C₁ h5, hw₁' _ _ h5, congrArg e₁ h5⟩ }
  obtain ⟨K', J, hJ, hprod⟩ := hb.exists_order
  let l : BranchIndex p₀ (fun i => p (τ i)) (fun i => k' (τ i)) → Z :=
    Sum.elim (fun j => l₀ j) (Sum.elim (fun j => l₁ j) fun x => l' (τ x.1) x.2)
  have h5 : List.ofFn e = List.ofFn fun i => l (J i) := by
    refine FreeMonoid.ofList.injective ?_
    rw [← hw, ← prod_ofFn_of]
    exact (hprod (fun i => .of (l i)) (Function.update (fun j => .of (l₀ j)) p₀ (List.ofFn v).prod)
      v (Function.update_self ..) (fun i => Function.update_of_ne i.2 ..)
        (fun i => (hv _).trans (prod_ofFn_of _).symm) fun j => hv' j.1 (hrange ▸ j.2)).symm
  obtain ⟨rfl, h6⟩ := Sigma.mk.inj (List.ofFn_inj'.1 h5)
  have he := congrFun (eq_of_heq h6)
  have hself (s : ℝ) (hs : 0 < s) (hs₁ : S = ⊥ → s = 1) (y : Phase) (hy : y.2 ≠ 0) :
      F.MatchesAt L F s y := by
    obtain ⟨h7, -⟩ | ⟨-, h7, -⟩ := hS
    · exact hs₁ h7 ▸ F.matchesAt_one L y
    · exact h7.matchesAt hs hy
  let f (a) : Σ i, Fin (W i).arity := branchSource p₀ (fun i => p (τ i)) (J a)
  have hf (a) : (W (f a).1).ends (f a).2 = z (e a) ∧ cons C C₁ C' (f a).1 (f a).2 = op (e a) := by
    rw [he]
    simp only [f]
    rcases J a with j | j | j
    exacts [h₀ j.1 j.2, h₁ j.1 (hrange ▸ j.2), h' _ _]
  have key : F.Directs S A (fun x u => IsEndDisc T L R V x c (fun a => (W (f a).1).ends (f a).2) u)
      r n₀ C₀ (fun a => cons C C₁ C' (f a).1 (f a).2) κ := by
    simpa only [hf] using hdir
  refine (congrArg _ ?_).mp (hW.isBranchDirection hb (hS.imp And.symm And.left) rfl
    (fun i => (hs' _).1) hF hTF (hS.imp And.left fun h7 => h7.2.2) J hJ
      (Fin.cases (fun _ => hself) (Fin.cases (fun h7 => (h7 rfl).elim) fun _ _ => hself))
        (hlow.imp_right fun h7 => ⟨h7.1, by simp [h7.2.1], hrange.symm ▸ h7.2.2.1, h7.2.2.2⟩) hA hκ
          key)
  rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
  simp only [branchRow, Fin.cons_succ, Fin.cons_zero, ← mul_assoc, τ.prod_comp τ']
  rfl

end KnotContact

end
