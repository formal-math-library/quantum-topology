import Canon.Lemmas.Jacobi.JoinEmb
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# Gluing a family of legs on both sides

Let the legs `L₂` be glued to legs in `L₃` along an injection `ψ`, and let the legs in `L₃` that
stayed free be glued to legs in `L₄` along an injection `χ`. Then every leg in `L₃` is glued,
either to a leg in `L₂` or to a leg in `L₄`: this is the injection
`Jacobi.Diagram.chainEmb ψ χ` of `L₃` into `L₂ ⊕ L₄`. The injections of `L₃` into `L₂ ⊕ L₄`
that arise in this way are those that reach every leg in `L₂`, and each arises once
(`Jacobi.Diagram.sum_chainEmb`). The legs left free at the end are the same in both descriptions
(`Jacobi.Diagram.chainLegEquiv`).
-/

namespace Jacobi

namespace Diagram

variable {L₂ L₃ L₄ : Type*} [Fintype L₂] [DecidableEq L₃]

/-- Gluing the legs `L₂` to legs in `L₃` along `ψ`, and then the legs in `L₃` that stayed free
to legs in `L₄` along `χ`, glues every leg in `L₃`: a leg `ψ w` to the leg `w` in `L₂`, and a
leg `l` outside the image of `ψ` to the leg in `L₄` to which `χ` sends it. -/
def chainEmb (ψ : L₂ ↪ L₃) (χ : {x : L₂ ⊕ L₃ // matching ψ x = x} ↪ L₄) : L₃ ↪ L₂ ⊕ L₄ where
  toFun l :=
    if h : ∃ w, ψ w = l then Sum.inl (ψ.invOfMemRange ⟨l, h⟩)
    else Sum.inr (χ ⟨Sum.inr l, matching_inr_of_not_exists ψ h⟩)
  inj' := by
    intro a b hab
    by_cases ha : ∃ w, ψ w = a <;> by_cases hb : ∃ w, ψ w = b
    · simp only [dif_pos ha, dif_pos hb] at hab
      have h1 := congrArg ψ (Sum.inl_injective hab)
      rw [ψ.left_inv_of_invOfMemRange ⟨a, ha⟩, ψ.left_inv_of_invOfMemRange ⟨b, hb⟩] at h1
      exact h1
    · simp only [dif_pos ha, dif_neg hb] at hab
      exact absurd hab Sum.inl_ne_inr
    · simp only [dif_neg ha, dif_pos hb] at hab
      exact absurd hab Sum.inr_ne_inl
    · simp only [dif_neg ha, dif_neg hb] at hab
      exact Sum.inr_injective (congrArg Subtype.val (χ.injective (Sum.inr_injective hab)))

/-- A leg in the image of `ψ` is glued to the leg of `L₂` that `ψ` sends to it. -/
theorem chainEmb_apply (ψ : L₂ ↪ L₃) (χ : {x : L₂ ⊕ L₃ // matching ψ x = x} ↪ L₄) (w : L₂) :
    chainEmb ψ χ (ψ w) = Sum.inl w := by
  have h : ∃ w', ψ w' = ψ w := ⟨w, rfl⟩
  change (if h : ∃ w', ψ w' = ψ w then Sum.inl (ψ.invOfMemRange ⟨ψ w, h⟩)
    else Sum.inr (χ ⟨Sum.inr (ψ w), matching_inr_of_not_exists ψ h⟩)) = _
  rw [dif_pos h]
  exact congrArg Sum.inl (ψ.right_inv_of_invOfMemRange w)

/-- A leg of `L₃` that stayed free is glued to the leg of `L₄` to which `χ` sends it. -/
theorem chainEmb_freeLeg (ψ : L₂ ↪ L₃) (χ : {x : L₂ ⊕ L₃ // matching ψ x = x} ↪ L₄)
    (x : {x : L₂ ⊕ L₃ // matching ψ x = x}) : chainEmb ψ χ (freeLeg ψ x) = Sum.inr (χ x) := by
  have h : ¬ ∃ w, ψ w = freeLeg ψ x := fun ⟨w, hw⟩ => freeLeg_ne ψ x w hw
  change (if h : ∃ w, ψ w = freeLeg ψ x then Sum.inl (ψ.invOfMemRange ⟨freeLeg ψ x, h⟩)
    else Sum.inr (χ ⟨Sum.inr (freeLeg ψ x), matching_inr_of_not_exists ψ h⟩)) = _
  rw [dif_neg h]
  exact congrArg (fun y => Sum.inr (χ y)) (Subtype.ext (inr_freeLeg ψ x))

/-- A leg of `L₃` is glued to the leg `w` of `L₂` exactly when it is `ψ w`. -/
theorem chainEmb_eq_inl_iff (ψ : L₂ ↪ L₃) (χ : {x : L₂ ⊕ L₃ // matching ψ x = x} ↪ L₄)
    (l : L₃) (w : L₂) : chainEmb ψ χ l = Sum.inl w ↔ ψ w = l := by
  constructor
  · intro h
    apply (chainEmb ψ χ).injective
    rw [chainEmb_apply, h]
  · rintro rfl
    exact chainEmb_apply ψ χ w

/-- A leg of `L₃` that is glued to a leg `y` of `L₄` stayed free in the first stage, and `χ`
sends it to `y`. -/
theorem exists_of_chainEmb_eq_inr (ψ : L₂ ↪ L₃) (χ : {x : L₂ ⊕ L₃ // matching ψ x = x} ↪ L₄)
    {l : L₃} {y : L₄} (h : chainEmb ψ χ l = Sum.inr y) :
    ∃ x, freeLeg ψ x = l ∧ χ x = y := by
  by_cases hl : ∃ w, ψ w = l
  · obtain ⟨w, rfl⟩ := hl
    rw [chainEmb_apply] at h
    exact absurd h Sum.inl_ne_inr
  · refine ⟨⟨Sum.inr l, matching_inr_of_not_exists ψ hl⟩, rfl, ?_⟩
    have h2 := chainEmb_freeLeg ψ χ ⟨Sum.inr l, matching_inr_of_not_exists ψ hl⟩
    exact Sum.inr_injective (h2.symm.trans h)

/-- The two stages of a gluing are determined by the gluing at once. -/
theorem chainEmb_injective :
    Function.Injective fun p : (Σ ψ : L₂ ↪ L₃, {x : L₂ ⊕ L₃ // matching ψ x = x} ↪ L₄) =>
      chainEmb p.1 p.2 := by
  rintro ⟨ψ, χ⟩ ⟨ψ', χ'⟩ h
  have h1 : ψ = ψ' := by
    ext w
    have h2 : chainEmb ψ' χ' (ψ w) = Sum.inl w := by
      rw [← chainEmb_apply ψ χ w]
      exact (DFunLike.congr_fun h (ψ w)).symm
    exact ((chainEmb_eq_inl_iff ψ' χ' _ _).mp h2).symm
  subst h1
  have h2 : χ = χ' := by
    ext x
    have h3 := DFunLike.congr_fun h (freeLeg ψ x)
    simp only at h3
    rw [chainEmb_freeLeg, chainEmb_freeLeg] at h3
    exact Sum.inr_injective h3
  subst h2
  rfl

/-- An injection of `L₃` into `L₂ ⊕ L₄` that reaches every leg in `L₂` is the gluing at once of
a gluing in two stages. -/
theorem exists_chainEmb_eq (φ : L₃ ↪ L₂ ⊕ L₄) (hφ : ∀ w, ∃ l, φ l = Sum.inl w) :
    ∃ p : (Σ ψ : L₂ ↪ L₃, {x : L₂ ⊕ L₃ // matching ψ x = x} ↪ L₄), chainEmb p.1 p.2 = φ := by
  choose f hf using hφ
  have hinj : Function.Injective f := fun a b hab =>
    Sum.inl_injective (by rw [← hf a, ← hf b, hab])
  have hright : ∀ x : {x : L₂ ⊕ L₃ // matching (⟨f, hinj⟩ : L₂ ↪ L₃) x = x},
      ∃ y, φ (freeLeg (⟨f, hinj⟩ : L₂ ↪ L₃) x) = Sum.inr y := by
    intro x
    rcases hx : φ (freeLeg (⟨f, hinj⟩ : L₂ ↪ L₃) x) with w | y
    · exact absurd (φ.injective ((hf w).trans hx.symm)) (freeLeg_ne ⟨f, hinj⟩ x w)
    · exact ⟨y, rfl⟩
  choose g hg using hright
  have hginj : Function.Injective g := fun a b hab =>
    freeLeg_injective _ (φ.injective (by rw [hg a, hg b, hab]))
  refine ⟨⟨⟨f, hinj⟩, ⟨g, hginj⟩⟩, ?_⟩
  ext l
  by_cases hl : ∃ w, (⟨f, hinj⟩ : L₂ ↪ L₃) w = l
  · obtain ⟨w, rfl⟩ := hl
    rw [chainEmb_apply]
    exact (hf w).symm
  · have h2 := chainEmb_freeLeg ⟨f, hinj⟩ ⟨g, hginj⟩
      ⟨Sum.inr l, matching_inr_of_not_exists _ hl⟩
    exact h2.trans (hg _).symm

/-- The legs left free by the two stages are the legs left free by the gluing at once: the legs
in `L₄` outside the image of `χ`. -/
noncomputable def chainLegEquiv [DecidableEq L₂] [DecidableEq L₄] [Fintype L₃] (ψ : L₂ ↪ L₃)
    (χ : {x : L₂ ⊕ L₃ // matching ψ x = x} ↪ L₄) :
    {y : {x : L₂ ⊕ L₃ // matching ψ x = x} ⊕ L₄ // matching χ y = y} ≃
      {x : L₃ ⊕ (L₂ ⊕ L₄) // matching (chainEmb ψ χ) x = x} :=
  Equiv.ofBijective
    (fun y => ⟨Sum.inr (Sum.inr (freeLeg χ y)), matching_inr_of_not_exists _ (by
      rintro ⟨l, hl⟩
      obtain ⟨x, -, hx⟩ := exists_of_chainEmb_eq_inr ψ χ hl
      exact freeLeg_ne χ y x hx)⟩)
    ⟨fun a b hab => freeLeg_injective χ
        (Sum.inr_injective (Sum.inr_injective (congrArg Subtype.val hab))),
      fun x => by
        obtain ⟨z, hz, hz'⟩ := (matching_eq_self_iff (chainEmb ψ χ) x.1).mp x.2
        rcases z with w | y
        · exact absurd ⟨ψ w, chainEmb_apply ψ χ w⟩ hz'
        · have hy : ¬ ∃ x', χ x' = y := fun ⟨x', hx'⟩ =>
            hz' ⟨freeLeg ψ x', (chainEmb_freeLeg ψ χ x').trans (congrArg Sum.inr hx')⟩
          exact ⟨⟨Sum.inr y, matching_inr_of_not_exists χ hy⟩, Subtype.ext hz.symm⟩⟩

variable [Fintype L₃] [DecidableEq L₂] [Fintype L₄] [DecidableEq L₄]

/-- A sum over the ways of gluing the legs `L₃` to distinct legs in `L₂ ⊕ L₄`, whose terms
vanish when a leg in `L₂` is not reached, is the sum over the ways of gluing `L₂` to legs in
`L₃` and then the legs of `L₃` that stayed free to legs in `L₄`. -/
theorem sum_chainEmb {A : Type*} [AddCommMonoid A] (T : (L₃ ↪ L₂ ⊕ L₄) → A)
    (h0 : ∀ φ : L₃ ↪ L₂ ⊕ L₄, (∃ w, ∀ l, φ l ≠ Sum.inl w) → T φ = 0) :
    ∑ φ : L₃ ↪ L₂ ⊕ L₄, T φ
      = ∑ ψ : L₂ ↪ L₃, ∑ χ : {x : L₂ ⊕ L₃ // matching ψ x = x} ↪ L₄, T (chainEmb ψ χ) := by
  rw [← Fintype.sum_sigma
    (f := fun p : (Σ ψ : L₂ ↪ L₃, {x : L₂ ⊕ L₃ // matching ψ x = x} ↪ L₄) =>
      T (chainEmb p.1 p.2))]
  refine (Fintype.sum_of_injective _ chainEmb_injective _ _ (fun φ hφ => h0 φ ?_)
    fun _ => rfl).symm
  by_contra hall
  refine hφ (exists_chainEmb_eq φ fun w => ?_)
  by_contra hw
  exact hall ⟨w, fun l hl => hw ⟨l, hl⟩⟩

end Diagram

end Jacobi
