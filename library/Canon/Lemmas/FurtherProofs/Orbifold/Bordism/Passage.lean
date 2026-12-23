/-
Bordisms over orbifolds with two necks in different places.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Seen

/-!
# Homology which passes through a slice

A bordism from two slices `H` and `A` to themselves is cut at a slice `B`, and in another place at a
slice `K`.  The second cut leaves a part at `A`, and it becomes a cylinder over `H` if the neck is
closed.  Then all classes of `A` which the part sees together with one class of `K` are seen in `B`.

## Main result

* `FurtherProofs.Orbifold.exists_passage`: **the passage**.
-/

open Function Matrix Finset

noncomputable section

namespace FurtherProofs.Orbifold

/-- **The passage.** -/
theorem exists_passage {A H K B : FloerSlice}
    {W : Bordism (Sum.elim (Sum.elim (fun _ : Unit => H) fun _ : Unit => A) noSlice)
      (Sum.elim noSlice fun _ : Unit => B)}
    {W' : Bordism (Sum.elim noSlice fun _ : Unit => B)
      (Sum.elim (Sum.elim (fun _ : Unit => H) fun _ : Unit => A) noSlice)}
    {V₁ : Bordism (Sum.elim (Sum.elim (fun _ : Unit => H) fun _ : Unit => A) noSlice)
      (Sum.elim noSlice (Sum.elim (fun _ : Unit => H) fun _ : Unit => A))}
    {L L₁ : Bordism (Sum.elim (fun _ : Unit => H) noSlice)
      (Sum.elim (fun _ : Unit => H) fun _ : Unit => K)}
    {R : Bordism (Sum.elim (fun _ : Unit => A) fun _ : Unit => K)
      (Sum.elim (fun _ : Unit => A) noSlice)}
    {V₂ : Bordism (Sum.elim (fun _ : Unit => H) fun _ : Unit => A)
      (Sum.elim (fun _ : Unit => H) fun _ : Unit => A)}
    {C : Bordism (Sum.elim noSlice fun _ : Unit => K) (Sum.elim noSlice noSlice)}
    {Z : Bordism (Sum.elim (fun _ : Unit => H) noSlice) (Sum.elim (fun _ : Unit => H) noSlice)}
    {Y : Bordism (fun _ : Unit => H) fun _ : Unit => H} [Nonempty W.Space] [Nonempty W'.Space]
    [Nonempty L.Space] [Nonempty L₁.Space] [Nonempty R.Space] [Nonempty C.Space]
    {l₁ l₂ l₃ r₁ r₂ r₃ e₁ e₂ e₃ e₁' e₂' e₃' j₁ j₂ j₃ U₁ U₂ U₃}
    (h₁ : V₁.IsComposite W W' l₁ r₁ e₁ e₁') (h₂ : V₂.IsComposite L R l₂ r₂ e₂ e₂')
    (h₃ : Z.IsComposite L₁ C l₃ r₃ e₃ e₃') (hL : L₁.IsIsomorphism L j₁ U₁)
    (hV : (V₁.reindex (Equiv.sumEmpty _ _).symm (Equiv.emptySum _ _).symm).IsIsomorphism V₂ j₂ U₂)
    (hZ : (Z.reindex (Equiv.sumEmpty _ _).symm (Equiv.sumEmpty _ _).symm).IsIsomorphism Y j₃ U₃)
    (hY : Y.IsCylinder) {χ η : H.Generator → ℂ} {p q : ZMod 2} (hχ : H.IsCycle p χ)
    (hη : H.IsCocycle q η) (hH : ∑ s, χ s * η s ≠ 0) :
    ∃ (u : K.Generator → ℂ) (s t : ZMod 2) (f : (A.Generator → ℂ) →ₗ[ℂ] B.Generator → ℂ),
      K.IsCycle s u ∧ (∀ b, u ≠ b ᵥ* K.complexDifferential) ∧ ∀ p α, A.IsCycle p α →
        B.IsCycle (p + t) (f α) ∧ ∀ q φ, A.IsCocycle q φ →
          R.IsSeen (Sum.rec (fun _ => α) fun _ => u) (Sum.rec (fun _ => φ) isEmptyElim) →
            ∀ b, f α ≠ b ᵥ* B.complexDifferential := by
  obtain ⟨r, hr⟩ := Countable.exists_injective_nat (Unit ⊕ Empty)
  have hr' : Injective (Sum.elim (fun _ : Unit => 0) fun _ : Unit => 1) := by
    rintro (_ | _) (_ | _) h <;> simp_all
  obtain ⟨l, hl⟩ := L.exists_isCount hr hr'
  obtain ⟨t, ht⟩ := hl.exists_degree
  have hχ' : ∀ i, (Sum.elim (fun _ : Unit => H) noSlice i).IsCycle
      (Sum.elim (fun _ => p) isEmptyElim i) ((Sum.rec (fun _ => χ) isEmptyElim :
        ∀ i, (Sum.elim (fun _ : Unit => H) noSlice i).Generator → ℂ) i) :=
    Sum.rec (fun _ => hχ) isEmptyElim
  obtain ⟨s, hs⟩ : ∃ s, K.IsCycle s (l.rest (Sum.rec (fun _ => χ) isEmptyElim) fun _ => η) :=
    ⟨_, hl.isCycle_rest (fun _ => zero_lt_one) ht hχ' (q := fun _ => q) fun _ => hη⟩
  have hu (b) : l.rest (Sum.rec (fun _ => χ) isEmptyElim) (fun _ => η) ≠
      b ᵥ* K.complexDifferential := by
    intro hb
    obtain ⟨l', hl'⟩ := L₁.exists_isCount hr hr'
    obtain ⟨t', ht'⟩ := hl'.exists_degree
    obtain ⟨s', hs'⟩ : ∃ s, K.IsCycle s (l'.rest (Sum.rec (fun _ => χ) isEmptyElim) fun _ => η) :=
      ⟨_, hl'.isCycle_rest (fun _ => zero_lt_one) ht' hχ' (q := fun _ => q) fun _ => hη⟩
    have h4 : Y.IsSeen (fun _ => χ) fun _ => η := (hY.isSeen_iff hχ hη).2 hH
    have h5 := (hZ.isSeen_iff (a := fun _ => χ) (φ := fun _ => η) (p := fun _ => p)
      (q := fun _ => q) (fun _ => hχ) fun _ => hη).2 h4
    have h6 : Z.IsSeen (Sum.rec (fun _ => χ) isEmptyElim) (Sum.rec (fun _ => η) isEmptyElim) :=
      (Bordism.isSeen_reindex (Equiv.sumEmpty _ _).symm (Equiv.sumEmpty _ _).symm hχ'
        (q := Sum.elim (fun _ => q) isEmptyElim) (Sum.rec (fun _ => hη) isEmptyElim)).1 h5
    have h7 := (h₃.isSeen_iff hl' (fun _ => zero_lt_one) (a₁ := fun _ => χ) (a₂ := isEmptyElim)
      (φ₁ := fun _ => η) (φ₂ := isEmptyElim) (p₁ := fun _ => p) (p₂ := isEmptyElim)
      (q₁ := fun _ => q) (q₂ := isEmptyElim) (fun _ => hχ) isEmptyElim (fun _ => hη)
      isEmptyElim).1 h6
    obtain ⟨b', hb'⟩ := (hl'.exists_rest_eq_vecMul_iff hχ' (q := fun _ => q) fun _ => hη).2
      fun q' ψ hψ h => (hl.exists_rest_eq_vecMul_iff hχ' (q := fun _ => q) fun _ => hη).1 ⟨b, hb⟩
        q' ψ hψ ((hL.isSeen_iff hχ' (q := Sum.elim (fun _ => q) fun _ => q')
          (Sum.rec (fun _ => hη) fun _ => hψ)).1 h)
    generalize l'.rest (Sum.rec (fun _ => χ) isEmptyElim) (fun _ => η) = u at hs' hb' h7
    exact Bordism.not_isSeen (i := .inr ()) hb' (p := Sum.elim isEmptyElim fun _ => s')
      (q := Sum.elim isEmptyElim isEmptyElim) (Sum.rec isEmptyElim fun _ => hs')
      (Sum.rec isEmptyElim isEmptyElim) h7
  obtain ⟨r, hr⟩ := Countable.exists_injective_nat ((Unit ⊕ Unit) ⊕ Empty)
  obtain ⟨r', hr'⟩ := Countable.exists_injective_nat (Empty ⊕ Unit)
  obtain ⟨w, hw⟩ := W.exists_isCount hr hr'
  obtain ⟨t', ht'⟩ := hw.exists_degree
  obtain ⟨f, hf⟩ := w.exists_linearMap_rest (Sum.rec (Sum.rec (fun _ => χ) fun _ => 0) isEmptyElim)
    isEmptyElim (.inl (.inr ()))
  have hm (α : A.Generator → ℂ) : f α =
      w.rest (Sum.rec (Sum.rec (fun _ => χ) fun _ => α) isEmptyElim) isEmptyElim := by
    refine (hf α).trans (congrArg (fun a => w.rest a isEmptyElim) (funext fun i => ?_))
    rcases i with (_ | _) | i
    exacts [update_of_ne (by simp) _ _, update_self _ _ _, i.elim]
  have hfα {p' α} (hα : A.IsCycle p' α) : B.IsCycle (p' + (p + t')) (f α) := by
    have h4 := hw.isCycle_rest (fun k => k.elim) ht' (q := isEmptyElim) (φ := isEmptyElim)
      (p := Sum.elim (Sum.elim (fun _ => p) fun _ => p') isEmptyElim)
      (a := Sum.rec (Sum.rec (fun _ => χ) fun _ => α) isEmptyElim)
      (Sum.rec (Sum.rec (fun _ => hχ) fun _ => hα) isEmptyElim) isEmptyElim
    rw [← hm] at h4
    convert h4 using 1
    simp
    ring
  refine ⟨_, s, p + t', f, hs, hu, fun p' α hα => ⟨hfα hα, fun q' φ hφ hR b hb => ?_⟩⟩
  have h4 : V₂.IsSeen (Sum.rec (fun _ => χ) fun _ => α) (Sum.rec (fun _ => η) fun _ => φ) :=
    (h₂.isSeen_iff hl (fun _ => zero_lt_one) (p₁ := fun _ => p) (p₂ := fun _ => p')
      (q₁ := fun _ => q) (q₂ := fun _ => q') (fun _ => hχ) (fun _ => hα) (fun _ => hη)
      fun _ => hφ).2 hR
  have hα' : ∀ i, (Sum.elim (fun _ : Unit => H) (fun _ : Unit => A) i).IsCycle
      (Sum.elim (fun _ => p) (fun _ => p') i) ((Sum.rec (fun _ => χ) fun _ => α :
        ∀ i, (Sum.elim (fun _ : Unit => H) (fun _ : Unit => A) i).Generator → ℂ) i) :=
    Sum.rec (fun _ => hχ) fun _ => hα
  have hφ' : ∀ i, (Sum.elim (fun _ : Unit => H) (fun _ : Unit => A) i).IsCocycle
      (Sum.elim (fun _ => q) (fun _ => q') i) ((Sum.rec (fun _ => η) fun _ => φ :
        ∀ i, (Sum.elim (fun _ : Unit => H) (fun _ : Unit => A) i).Generator → ℂ) i) :=
    Sum.rec (fun _ => hη) fun _ => hφ
  have h5 := (hV.isSeen_iff hα' hφ').2 h4
  have h6 : V₁.IsSeen (Sum.rec (Sum.rec (fun _ => χ) fun _ => α) isEmptyElim)
      (Sum.rec isEmptyElim (Sum.rec (fun _ => η) fun _ => φ)) :=
    (Bordism.isSeen_reindex (Equiv.sumEmpty _ _).symm (Equiv.emptySum _ _).symm
      (p := Sum.elim (Sum.elim (fun _ => p) (fun _ => p')) isEmptyElim)
      (q := Sum.elim isEmptyElim (Sum.elim (fun _ => q) (fun _ => q')))
      (Sum.rec hα' isEmptyElim) (Sum.rec isEmptyElim hφ')).1 h5
  have h7 : W'.IsSeen (Sum.rec isEmptyElim fun _ => f α)
      (Sum.rec (Sum.rec (fun _ => η) fun _ => φ) isEmptyElim) :=
    (congrArg (fun u => W'.IsSeen (Sum.rec isEmptyElim fun _ => u)
      (Sum.rec (Sum.rec (fun _ => η) fun _ => φ) isEmptyElim)) (hm α)).mpr
        ((h₁.isSeen_iff hw (fun k => k.elim) (p₂ := isEmptyElim) (q₁ := isEmptyElim)
          hα' isEmptyElim isEmptyElim hφ').1 h6)
  have h8 := hfα hα
  exact Bordism.not_isSeen (i := .inr ()) hb (p := Sum.elim isEmptyElim fun _ => p' + (p + t'))
    (q := Sum.elim (Sum.elim (fun _ => q) (fun _ => q')) isEmptyElim)
    (Sum.rec isEmptyElim fun _ => h8) (Sum.rec hφ' isEmptyElim) h7

end FurtherProofs.Orbifold
