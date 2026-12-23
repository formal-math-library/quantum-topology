/-
The words of discs near branches.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.BranchLimits
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.StarOrder
import Canon.Lemmas.FurtherProofs.KnotContact.Limits.ChainWords

/-!
# Words of discs near branches

The word of a disc near a branch is that of the first disc with the words of the next discs put in,
for all values of the letters in monoids.

## Main results

* `KnotContact.Gluing.IsBranch.exists_order`: the order of the punctures.
* `KnotContact.Gluing.IsBranch.eventually_arcWord_eq`: the words of discs near a branch.
-/

open Set Filter Topology
open Multiplicative (ofAdd)

noncomputable section

namespace KnotContact.Gluing

open Compactness (Target Cylinders IsFramedSetting IsEndDisc ChainLimit)

variable {K₀ : SpaceKnot} {q₀ : Space} {S : LinkCoordinates K₀ q₀} {𝒯 : Set Target} {L : Set Phase}
  {R : ℝ} {ι ν : Type} {V : Cylinders ν} {F : ν → S.FramedChord} {N : Phase → Phase}
  {k₀ k₁ n₀ n₁ : ℕ} {k' n' : ι → ℕ} {D₀ : MarkedDisc k₀ n₀} {D₁ : MarkedDisc k₁ n₁}
  {E : ∀ i, MarkedDisc (k' i) (n' i)} {p₀ : Fin k₀} {p : ι → Fin k₁} {c : ν} {e₀ : Fin k₀ → ν}
  {e₁ : Fin k₁ → ν} {e' : ∀ i, Fin (k' i) → ν} {σ : ℝ} {T : Target}

/-- **The order of the punctures of a branch.**  If the values where discs hang are the products of
the values on these discs, the product of all values in this order is that for the first disc. -/
theorem IsBranch.exists_order (h : IsBranch 𝒯 L R V N D₀ D₁ E p₀ p c e₀ e₁ e' σ T) :
    ∃ (K : ℕ) (j : Fin K ≃ BranchIndex p₀ p k'),
      (∀ x y, x < y → branchLevel p₀ p k' (j x) < branchLevel p₀ p k' (j y) ∨
        branchLevel p₀ p k' (j x) = branchLevel p₀ p k' (j y) ∧
          branchPoint D₀ D₁ E p₀ p (j x) < branchPoint D₀ D₁ E p₀ p (j y)) ∧
      ∀ {W : Type} [Monoid W] (l : BranchIndex p₀ p k' → W) (v₀ : Fin k₀ → W) (v₁ : Fin k₁ → W),
        v₀ p₀ = (List.ofFn v₁).prod → (∀ i : {j // j ≠ p₀}, v₀ i = l (.inl i)) →
        (∀ i, v₁ (p i) = (List.ofFn fun x => l (.inr (.inr ⟨i, x⟩))).prod) →
        (∀ i : {j // j ∉ range p}, v₁ i = l (.inr (.inl i))) →
          (List.ofFn fun x => l (j x)).prod = (List.ofFn v₀).prod := by
  obtain ⟨K, j, hj, hprod⟩ := Gluing.exists_order (k' := k') h.injective h.strictMono.2.2
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (Fin.pos p₀).ne'
  obtain rfl : Fin.last k = p₀ := le_antisymm (h.last.1 _) (Fin.le_last _)
  let J : Fin (k + K) ≃ BranchIndex (Fin.last k) p k' :=
    finSumFinEquiv.symm.trans ((finSuccAboveEquiv (Fin.last k)).sumCongr j)
  have hJ (i : Fin k) : J (i.castAdd K) = .inl ⟨i.castSucc, i.castSucc_lt_last.ne⟩ := by
    simp [J, finSuccAboveEquiv_apply]
  have hJ' (i : Fin K) : J (i.natAdd k) = .inr (j i) := by
    simp [J]
  refine ⟨k + K, J, fun x y hxy => ?_, fun l v₀ v₁ h1 h2 h3 h4 => ?_⟩
  · induction x using Fin.addCases with
    | left x =>
      rw [hJ]
      induction y using Fin.addCases with
      | left y =>
        rw [hJ]
        exact .inr ⟨rfl, h.strictMono.1 hxy⟩
      | right y =>
        rw [hJ']
        refine .inl ?_
        rcases j y with y | y <;> simp [branchLevel]
    | right x =>
      rw [hJ']
      induction y using Fin.addCases with
      | left y =>
        rw [Fin.lt_def, Fin.val_natAdd, Fin.val_castAdd] at hxy
        exact absurd y.isLt (by lia)
      | right y =>
        rw [hJ']
        have h1 := hj x y (by simpa using hxy)
        generalize j x = z, j y = z' at h1
        rcases z with i | ⟨i, i'⟩ <;> rcases z' with l | ⟨l, l'⟩
        · exact .inr ⟨rfl, h.strictMono.2.1 (h1.resolve_right fun h1 => lt_irrefl _ h1.2)⟩
        · exact .inl (by simp [branchLevel])
        · exact (h1.elim (h.last.2 i l).not_gt fun h1 => l.2 ⟨i, h1.1⟩).elim
        · exact .inr ⟨rfl, (h1.resolve_left (h.last.2 i _).not_gt).2⟩
  · have h5 : (List.ofFn fun x => l (J x)) = (List.ofFn fun i : Fin k => l (J (i.castAdd K))) ++
        List.ofFn fun i => l (J (i.natAdd k)) := List.ofFn_add
    rw [h5, List.ofFn_succ' v₀, List.concat_eq_append, List.prod_append, List.prod_append,
      List.prod_singleton, h1, ← hprod (fun z => l (.inr z)) v₁ h3 h4]
    simp only [hJ, hJ', fun i : Fin k => h2 ⟨i.castSucc, i.castSucc_lt_last.ne⟩]

/-- **The words of discs near a branch** are that of the first disc with that of the middle one put
in, and in this that of the last one. -/
theorem IsBranch.eventually_arcWord_eq (h : IsBranch 𝒯 L R V N D₀ D₁ E p₀ p c e₀ e₁ e' σ T)
    (hV : IsFramedSetting 𝒯 L R V F) {A₀ : Fin (k₀ + 1) → Fin 3 → ℤ}
    (hA₀ : S.HasClasses D₀.map D₀.point (fun i => F (e₀ i)) (F c) A₀)
    {A₁ : Fin (k₁ + 1) → Fin 3 → ℤ}
    (hA₁ : S.HasClasses D₁.map D₁.point (fun i => F (e₁ i)) (F (e₀ p₀)) A₁)
    {A' : ∀ i, Fin (k' i + 1) → Fin 3 → ℤ} (hA' : ∀ i, S.HasClasses (E i).map (E i).point
      (fun x => F (e' i x)) (F (e₁ (p i))) (A' i)) {S₀ : Subgroup ℝˣ}
    (hS : S₀ = ⊥ ∨ ∀ s : ℝ, 0 < s → (T.scale s).IsSame T)
    {K : ℕ} {e : Fin K → ν} (j : Fin K ≃ BranchIndex p₀ p k')
    (he : ∀ x, e x = branchEnds p₀ p e₀ e₁ e' (j x))
    (hj : ∀ x y, x < y → branchLevel p₀ p k' (j x) < branchLevel p₀ p k' (j y) ∨
      branchLevel p₀ p k' (j x) = branchLevel p₀ p k' (j y) ∧
        branchPoint D₀ D₁ E p₀ p (j x) < branchPoint D₀ D₁ E p₀ p (j y))
    {v : ℕ → HalfMap} {y : ℕ → Fin K → ℝ} {w : ℕ → ℂ → Phase} (hy : ∀ m, StrictMono (y m))
    (hw : ∀ m, IsEndDisc T L R V (y m) c e (w m)) (hvw : ∀ m, ∀ z : UpperHalfPlane, v m z = w m z)
    (hv : TendstoBranch D₀ D₁ E p₀ p S₀ σ v) {B : ℕ → Fin (K + 1) → Fin 3 → ℤ}
    (hB : ∀ m, S.HasClasses (w m) (y m) (fun x => F (e x)) (F c) (B m)) :
    ∀ᶠ m in atTop, ∀ {W : Type} [Monoid W] (κ : Multiplicative (Fin 3 → ℤ) →* W),
      (∀ (n : ℤ) (w : W), Commute (κ (ofAdd ![0, 0, n])) w) →
      ((∀ n : ℤ, κ (ofAdd ![0, 0, n]) = 1) ∨ ∀ t : ℝ, (∀ x, t ≠ y m x) → (w m t).1 ≠ q₀) →
      ∀ (l : BranchIndex p₀ p k' → W) (u₀ : Fin k₀ → W) (u₁ : Fin k₁ → W),
        u₀ p₀ = arcWord κ A₁ u₁ → (∀ i : {j // j ≠ p₀}, u₀ i = l (.inl i)) →
        (∀ i, u₁ (p i) = arcWord κ (A' i) fun x => l (.inr (.inr ⟨i, x⟩))) →
        (∀ i : {j // j ∉ range p}, u₁ i = l (.inr (.inl i))) →
          arcWord κ (B m) (fun x => l (j x)) = arcWord κ A₀ u₀ := by
  obtain rfl := funext he
  obtain ⟨n, hn, ⟨τ⟩⟩ := h.exists_equiv
  obtain ⟨r, c', a₀, b₀, a₁, b₁, a', b', hr, hc, hD₀, hD₁, hE, ha, hb, hab⟩ := hv
  have hc : (∀ m, c' m = 0) ∨ ∀ s : ℝ, 0 < s → (T.scale s).IsSame T := hS.imp_left hc
  -- the order of the punctures
  have hord (m x x') (hx : branchLevel p₀ p k' (j x) < branchLevel p₀ p k' (j x') ∨
      branchLevel p₀ p k' (j x) = branchLevel p₀ p k' (j x') ∧
        branchPoint D₀ D₁ E p₀ p (j x) < branchPoint D₀ D₁ E p₀ p (j x')) : y m x < y m x' := by
    refine hy m (lt_of_not_ge fun h1 => ?_)
    obtain rfl | h1 := h1.eq_or_lt
    · exact hx.elim (lt_irrefl _) fun h2 => lt_irrefl _ h2.2
    · rcases hx with hx | hx <;> rcases hj _ _ h1 with h2 | h2
      · exact hx.asymm h2
      · exact hx.ne' h2.1
      · exact h2.ne' hx.1
      · exact hx.2.asymm h2.2
  obtain ⟨ρ, hρ⟩ := h.exists_tendstoChain hV.toIsSetting hn τ j (fun _ => rfl) hw hord hr hc
    (hD₀.congr fun m z hz => moved_eq (hvw m) _ _ _ hz)
    (hD₁.congr fun m z hz => moved_eq (hvw m) _ _ _ hz)
    (fun i => (hE i).congr fun m z hz => moved_eq (hvw m) _ _ _ hz) ha hb hab
  -- the discs as a chain
  let s : ChainLimit 𝒯 L R V (n + 1) (fun _ => T) y w c fun x => branchEnds p₀ p e₀ e₁ e' (j x) :=
    { index := id
      strictMono_index := strictMono_id
      level := fun x => branchDisc τ p₀ p k' (j x)
      monotone_level := fun x x' hx => by
        rw [Fin.le_def, val_branchDisc hn, val_branchDisc hn]
        obtain rfl | hx := hx.eq_or_lt
        · exact le_rfl
        · exact (hj _ _ hx).elim le_of_lt fun h1 => h1.1.le
      point := fun x => branchPoint D₀ D₁ E p₀ p (j x)
      joint := branchJoint τ p₀ p D₀.point D₁.point
      point_lt := fun i x => h.branchPoint_lt hn
      chord := branchJoint τ p₀ p e₀ e₁
      target := branchRow τ D₀.target D₁.target fun i => (E i).target
      mem_target := fun l => (h.isEndDisc_row hn τ j l).1
      map := branchRow τ D₀.map D₁.map fun i => (E i).map
      isEndDisc := fun l => (h.isEndDisc_row hn τ j l).2
      place := _
      unit := _
      factor := _
      radius := ρ
      tendsto_target := h.tendstoTarget_row τ hr hc
      tendstoChain := hρ }
  have h1 (l : Fin (n + 1 + 1)) : ∃ (M : ℕ)
      (ψ : Fin M ≃ {x // s.level x = l} ⊕ {i : Fin (n + 1) // i.castSucc = l})
      (C : Fin (M + 1) → Fin 3 → ℤ), StrictMono (fun i => s.ends s.point s.joint l (ψ i)) ∧
      S.HasClasses (s.map l) (fun i => s.ends s.point s.joint l (ψ i))
        (fun i => F (s.ends (fun x => branchEnds p₀ p e₀ e₁ e' (j x)) s.chord l (ψ i)))
        (F ((Fin.cons c s.chord : Fin (n + 1 + 1) → ν) l)) C ∧
      ∀ {W : Type} [Monoid W] (κ : Multiplicative (Fin 3 → ℤ) →* W) (z : BranchIndex p₀ p k' → W)
        (u₀ : Fin k₀ → W) (u₁ : Fin k₁ → W), u₀ p₀ = arcWord κ A₁ u₁ →
        (∀ i : {j // j ≠ p₀}, u₀ i = z (.inl i)) →
        (∀ i, u₁ (p i) = arcWord κ (A' i) fun x => z (.inr (.inr ⟨i, x⟩))) →
        (∀ i : {j // j ∉ range p}, u₁ i = z (.inr (.inl i))) →
          (Fin.cons (arcWord κ A₀ u₀) (branchJoint τ p₀ p u₀ u₁) : Fin (n + 1 + 1) → W) l =
            arcWord κ C fun i => s.ends (fun x => z (j x)) (branchJoint τ p₀ p u₀ u₁) l (ψ i) := by
    refine Fin.cases ?_ (Fin.cases ?_ fun l => ?_) l
    · obtain ⟨ψ, hψ⟩ := exists_ends_first (τ := τ) j
      have h2 : (fun i => s.ends s.point s.joint 0 (ψ i)) = D₀.point :=
        funext (hψ _ _ _ rfl fun i => by simp [s, branchPoint])
      have h3 : (fun i => F (s.ends (fun x => branchEnds p₀ p e₀ e₁ e' (j x)) s.chord 0 (ψ i))) =
          fun i => F (e₀ i) :=
        funext fun i => congrArg F (hψ (fun x => branchEnds p₀ p e₀ e₁ e' (j x))
          (branchJoint τ p₀ p e₀ e₁) e₀ rfl (fun i => by simp [branchEnds]) i)
      refine ⟨k₀, ψ, A₀, h2.symm ▸ h.strictMono.1, ?_, fun κ z u₀ u₁ h4 h5 h6 h7 => ?_⟩
      · rw [h2, h3]
        exact hA₀
      · exact congrArg (arcWord κ A₀) (funext fun i =>
          (hψ (fun x => z (j x)) _ u₀ rfl (fun i => by simp [h5]) i).symm)
    · obtain ⟨ψ, hψ⟩ := exists_ends_middle (τ := τ) j h.injective hn
      have h2 : (fun i => s.ends s.point s.joint 1 (ψ i)) = D₁.point :=
        funext (hψ _ _ _ (fun _ => rfl) fun i => by simp [s, branchPoint])
      have h3 : (fun i => F (s.ends (fun x => branchEnds p₀ p e₀ e₁ e' (j x)) s.chord 1 (ψ i))) =
          fun i => F (e₁ i) :=
        funext fun i => congrArg F (hψ (fun x => branchEnds p₀ p e₀ e₁ e' (j x))
          (branchJoint τ p₀ p e₀ e₁) e₁ (fun _ => rfl) (fun i => by simp [branchEnds]) i)
      refine ⟨k₁, ψ, A₁, h2.symm ▸ h.strictMono.2.1, ?_, fun κ z u₀ u₁ h4 h5 h6 h7 => ?_⟩
      · change S.HasClasses _ (fun i => s.ends s.point s.joint 1 (ψ i)) (fun i => F (s.ends
          (fun x => branchEnds p₀ p e₀ e₁ e' (j x)) s.chord 1 (ψ i))) _ _
        rw [h2, h3]
        exact hA₁
      · exact h4.trans (congrArg (arcWord κ A₁) (funext fun i =>
          (hψ (fun x => z (j x)) _ u₁ (fun _ => rfl) (fun i => by simp [h7]) i).symm))
    · obtain ⟨ψ, hψ⟩ := exists_ends_last (τ := τ) j hn l
      have h2 : (fun i => s.ends s.point s.joint l.succ.succ (ψ i)) = (E (τ l)).point :=
        funext (hψ _ _ _ fun i => by simp [s, branchPoint])
      have h3 : (fun i => F (s.ends (fun x => branchEnds p₀ p e₀ e₁ e' (j x)) s.chord l.succ.succ
          (ψ i))) = fun i => F (e' (τ l) i) :=
        funext fun i => congrArg F (hψ (fun x => branchEnds p₀ p e₀ e₁ e' (j x))
          (branchJoint τ p₀ p e₀ e₁) (e' (τ l)) (fun i => by simp [branchEnds]) i)
      refine ⟨k' (τ l), ψ, A' (τ l), h2.symm ▸ h.strictMono.2.2 _, ?_,
        fun κ z u₀ u₁ h4 h5 h6 h7 => ?_⟩
      · rw [h2, h3]
        exact hA' (τ l)
      · exact (h6 (τ l)).trans (congrArg (arcWord κ (A' (τ l))) (funext fun i =>
          (hψ (fun x => z (j x)) (branchJoint τ p₀ p u₀ u₁)
            (fun i => z (.inr (.inr ⟨τ l, i⟩))) (fun i => by simp) i).symm))
  choose M ψ C hψ hC hword using h1
  filter_upwards [hV.carries_chain s hw ψ hψ hC] with m hm W _ κ hκ hq z u₀ u₁ h1 h2 h3 h4
  exact (hB m).arcWord_eq (hy m) (hV.isFramedDisc (hw m)) (Equiv.refl _) (fun _ => rfl)
    (e := fun x => F (branchEnds p₀ p e₀ e₁ e' (j x))) (letter := fun x => z (j x))
    (fun _ => rfl) hκ hq (hm.mono fun r hr => hr κ (fun x => z (j x))
      (Fin.cons (arcWord κ A₀ u₀) (branchJoint τ p₀ p u₀ u₁))
        fun l => hword l κ z u₀ u₁ h1 h2 h3 h4).frequently

end KnotContact.Gluing

end
