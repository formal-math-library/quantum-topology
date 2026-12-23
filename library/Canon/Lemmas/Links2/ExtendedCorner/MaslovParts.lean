/-
The Maslov index of subspaces that split over two orthogonal subspaces.
-/
import Canon.LinearAlgebra.MaslovIndex
import Canon.Lemmas.Goeritz.Signature

/-!
# The Maslov index of split subspaces

## Main statement

* `Published2.maslovIndexB_sup`: for subspaces of two orthogonal and disjoint subspaces `P` and `P'`
  the Maslov index of the three sums is the sum of the Maslov indices.
-/

open LinearMap.BilinForm QuadraticMap

namespace Published2

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The pairs of vectors for three sums `Lᵢ + Lᵢ'`, with `Lᵢ` in `P` and `Lᵢ'` in a disjoint
subspace `P'`, are the sums of the pairs for the `Lᵢ` and of those for the `Lᵢ'`. -/
theorem bijective_maslovDomain_sup {P P' : Submodule ℝ V} (hP : Disjoint P P')
    {L₁ L₂ L₃ L₁' L₂' L₃' : Submodule ℝ V} (h₁ : L₁ ≤ P) (h₂ : L₂ ≤ P) (h₃ : L₃ ≤ P)
    (h₁' : L₁' ≤ P') (h₂' : L₂' ≤ P') (h₃' : L₃' ≤ P') :
    ∃ e : (maslovDomain L₁ L₂ L₃ × maslovDomain L₁' L₂' L₃') ≃ₗ[ℝ]
      maslovDomain (L₁ ⊔ L₁') (L₂ ⊔ L₂') (L₃ ⊔ L₃'), ∀ x, (e x : V × V) = x.1.1 + x.2.1 := by
  have hmem (x : maslovDomain L₁ L₂ L₃ × maslovDomain L₁' L₂' L₃') :
      (x.1.1 + x.2.1 : V × V) ∈ maslovDomain (L₁ ⊔ L₁') (L₂ ⊔ L₂') (L₃ ⊔ L₃') := by
    obtain ⟨⟨x, ⟨hx₁, hx₂⟩, hx₃⟩, ⟨y, ⟨hy₁, hy₂⟩, hy₃⟩⟩ := x
    refine ⟨⟨Submodule.add_mem_sup hx₁ hy₁, Submodule.add_mem_sup hx₂ hy₂⟩, ?_⟩
    have h := Submodule.add_mem_sup (S := L₃) (T := L₃') hx₃ hy₃
    rwa [← map_add] at h
  let f : (maslovDomain L₁ L₂ L₃ × maslovDomain L₁' L₂' L₃') →ₗ[ℝ]
      maslovDomain (L₁ ⊔ L₁') (L₂ ⊔ L₂') (L₃ ⊔ L₃') :=
    LinearMap.codRestrict _ ((Submodule.subtype _).coprod (Submodule.subtype _)) hmem
  have hf (x) : (f x : V × V) = x.1.1 + x.2.1 := rfl
  have h0 {a b : V} (ha : a ∈ P) (hb : b ∈ P') (hab : a + b = 0) : a = 0 ∧ b = 0 := by
    have ha' : a = 0 := Submodule.disjoint_def.1 hP a ha
      (eq_neg_of_add_eq_zero_left hab ▸ P'.neg_mem hb)
    exact ⟨ha', by rwa [ha', zero_add] at hab⟩
  refine ⟨LinearEquiv.ofBijective f ⟨(injective_iff_map_eq_zero f).2 ?_, ?_⟩, fun x => rfl⟩
  · rintro ⟨⟨⟨x₁, x₂⟩, ⟨hx₁, hx₂⟩, hx₃⟩, ⟨⟨y₁, y₂⟩, ⟨hy₁, hy₂⟩, hy₃⟩⟩ h
    have h' : ((x₁, x₂) + (y₁, y₂) : V × V) = 0 := congrArg Subtype.val h
    obtain ⟨e₁, e₁'⟩ := h0 (h₁ hx₁) (h₁' hy₁) (congrArg Prod.fst h')
    obtain ⟨e₂, e₂'⟩ := h0 (h₂ hx₂) (h₂' hy₂) (congrArg Prod.snd h')
    exact Prod.ext (Subtype.ext (Prod.ext e₁ e₂)) (Subtype.ext (Prod.ext e₁' e₂'))
  · rintro ⟨⟨u, v⟩, ⟨hu, hv⟩, hw⟩
    obtain ⟨x₁, hx₁, y₁, hy₁, rfl⟩ := Submodule.mem_sup.1 hu
    obtain ⟨x₂, hx₂, y₂, hy₂, rfl⟩ := Submodule.mem_sup.1 hv
    obtain ⟨x₃, hx₃, y₃, hy₃, e⟩ :=
      Submodule.mem_sup.1 (show x₁ + y₁ + (x₂ + y₂) ∈ L₃ ⊔ L₃' from hw)
    obtain ⟨e₁, e₂⟩ := h0 (a := x₁ + x₂ - x₃) (b := y₁ + y₂ - y₃)
      (sub_mem (add_mem (h₁ hx₁) (h₂ hx₂)) (h₃ hx₃))
      (sub_mem (add_mem (h₁' hy₁) (h₂' hy₂)) (h₃' hy₃))
      (by rw [← sub_eq_zero.2 e.symm]; abel)
    exact ⟨⟨⟨(x₁, x₂), ⟨hx₁, hx₂⟩, (sub_eq_zero.1 e₁ ▸ hx₃ : x₁ + x₂ ∈ L₃)⟩,
      ⟨(y₁, y₂), ⟨hy₁, hy₂⟩, (sub_eq_zero.1 e₂ ▸ hy₃ : y₁ + y₂ ∈ L₃')⟩⟩, rfl⟩

/-- **The Maslov index of split subspaces.**  Let `P` and `P'` be disjoint subspaces that are
orthogonal for the form `B`.  For subspaces `Lᵢ` of `P` and `Lᵢ'` of `P'` the Maslov index of the
sums `Lᵢ + Lᵢ'` is the sum of the two Maslov indices. -/
theorem maslovIndexB_sup [FiniteDimensional ℝ V] {B : LinearMap.BilinForm ℝ V}
    {P P' : Submodule ℝ V} (hP : Disjoint P P')
    (hB : ∀ x ∈ P, ∀ y ∈ P', B x y = 0 ∧ B y x = 0) {L₁ L₂ L₃ L₁' L₂' L₃' : Submodule ℝ V}
    (h₁ : L₁ ≤ P) (h₂ : L₂ ≤ P) (h₃ : L₃ ≤ P) (h₁' : L₁' ≤ P') (h₂' : L₂' ≤ P') (h₃' : L₃' ≤ P') :
    B.maslovIndexB (L₁ ⊔ L₁') (L₂ ⊔ L₂') (L₃ ⊔ L₃') =
      B.maslovIndexB L₁ L₂ L₃ + B.maslovIndexB L₁' L₂' L₃' := by
  obtain ⟨e, he⟩ := bijective_maslovDomain_sup hP h₁ h₂ h₃ h₁' h₂' h₃'
  have h : Equivalent ((maslovForm B L₁ L₂ L₃).prod (maslovForm B L₁' L₂' L₃'))
      (maslovForm B (L₁ ⊔ L₁') (L₂ ⊔ L₂') (L₃ ⊔ L₃')) := ⟨{ e with
    map_app' := fun x => by
      have h0 (w) : maslovForm B (L₁ ⊔ L₁') (L₂ ⊔ L₂') (L₃ ⊔ L₃') w =
        B w.1.2 (w.1.1 + w.1.2) := rfl
      refine (h0 (e x)).trans ?_
      rw [he]
      obtain ⟨⟨⟨x₁, x₂⟩, ⟨hx₁, hx₂⟩, hx₃⟩, ⟨⟨y₁, y₂⟩, ⟨hy₁, hy₂⟩, hy₃⟩⟩ := x
      show B (x₂ + y₂) (x₁ + y₁ + (x₂ + y₂)) = B x₂ (x₁ + x₂) + B y₂ (y₁ + y₂)
      simp only [map_add, LinearMap.add_apply]
      rw [(hB _ (h₂ hx₂) _ (h₁' hy₁)).1, (hB _ (h₂ hx₂) _ (h₂' hy₂)).1,
        (hB _ (h₁ hx₁) _ (h₂' hy₂)).2, (hB _ (h₂ hx₂) _ (h₂' hy₂)).2]
      ring }⟩
  unfold maslovIndexB
  rw [← h.sigPos_eq, ← h.sigNeg_eq, Goeritz.sigPos_prod, Goeritz.sigNeg_prod]
  push_cast
  ring

end Published2
