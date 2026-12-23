/-
Values of isotopies of links of space that do not see the point at infinity.
-/
import Canon.Knot.IsotopyTrack
import Canon.Lemmas.Lasagna.DiffeoIsotopy.Rotation

/-!
# Values that do not see the point at infinity

When the values of isotopies in space depend only on the isotopies in the sphere, families in
space that are seen in one family of links of the sphere have values that depend only on their
ends there.

## Main definitions and results

* `Lasagna.SphereBlind`;
* `Lasagna.SphereBlind.segTo_comp_eq`, `Lasagna.SphereBlind.segTo_comp`,
  `Lasagna.SphereBlind.segTo_eq`.
-/

open scoped Manifold ContDiff
open Metric Knot CategoryTheory

noncomputable section

namespace Lasagna

variable {n : ℕ} {C : Type*} [Category C]

/-- Isotopies in space that are isotopic in the sphere have one value. -/
def SphereBlind (Ψ : Link.IsotopyFunctor (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n C) : Prop :=
  ∀ {M M' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} (f g : M.Isotopy M'),
    f.toSphere.IsIsotopic g.toSphere → Ψ.map f = Ψ.map g

theorem associatedSphereLink_eq (M : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) :
    M.associatedSphereLink = M.toSphere :=
  Link.ext fun i t => (Link.Isotopy.associatedSphereLink_coe M i t).trans
    (Link.toSphere_apply M i t).symm

variable {Ψ : Link.IsotopyFunctor (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n C} (hΨ : SphereBlind Ψ)
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {U : P → Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} (hU : Link.IsLinkFamily U)
  {A B B' D : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
  {Q₁ Q₂ Q₃ Q₄ : ℝ → Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} (h₁ : Link.IsLinkFamily Q₁)
  (h₂ : Link.IsLinkFamily Q₂) (h₃ : Link.IsLinkFamily Q₃) (h₄ : Link.IsLinkFamily Q₄)
  {w₁ w₂ w₃ w₄ : ℝ → P}

include hΨ hU

/-- **Broken lines seen in one family of the sphere with common ends have one value.** -/
theorem SphereBlind.segTo_comp_eq (d₁ : ContDiff ℝ ∞ w₁) (d₂ : ContDiff ℝ ∞ w₂)
    (d₃ : ContDiff ℝ ∞ w₃) (d₄ : ContDiff ℝ ∞ w₄)
    (e₁ : ∀ s ∈ Set.Icc (0 : ℝ) 1, (Q₁ s).toSphere = U (w₁ s))
    (e₂ : ∀ s ∈ Set.Icc (0 : ℝ) 1, (Q₂ s).toSphere = U (w₂ s))
    (e₃ : ∀ s ∈ Set.Icc (0 : ℝ) 1, (Q₃ s).toSphere = U (w₃ s))
    (e₄ : ∀ s ∈ Set.Icc (0 : ℝ) 1, (Q₄ s).toSphere = U (w₄ s))
    (h₁₂ : w₁ 1 = w₂ 0) (h₃₄ : w₃ 1 = w₄ 0) (hstart : w₁ 0 = w₃ 0) (hfinish : w₂ 1 = w₄ 1)
    (a₁ : Q₁ 0 = A) (b₁ : Q₁ 1 = B) (a₂ : Q₂ 0 = B) (b₂ : Q₂ 1 = D) (a₃ : Q₃ 0 = A)
    (b₃ : Q₃ 1 = B') (a₄ : Q₄ 0 = B') (b₄ : Q₄ 1 = D) :
    Ψ.segTo h₁ 0 1 a₁ b₁ ≫ Ψ.segTo h₂ 0 1 a₂ b₂ =
      Ψ.segTo h₃ 0 1 a₃ b₃ ≫ Ψ.segTo h₄ 0 1 a₄ b₄ := by
  simp only [Ψ.segTo_eq_map, ← Ψ.map_trans]
  refine hΨ _ _ (Link.Isotopy.isIsotopic_of_paths hU (a := w₁ 0) (b := w₂ 1) (η := 1 / 6)
    (by norm_num)
    (Link.Isotopy.contDiff_twoPath d₁ d₂) (Link.Isotopy.contDiff_twoPath d₃ d₄)
    (fun t => Link.Isotopy.twoPath_start)
    (fun t ht => (Link.Isotopy.twoPath_start ht).trans hstart.symm)
    (fun t ht => Link.Isotopy.twoPath_finish h₁₂ (by linarith))
    (fun t ht => (Link.Isotopy.twoPath_finish h₃₄ (by linarith)).trans hfinish.symm) ?_ ?_)
  all_goals intro t
  all_goals show ((Link.Isotopy.trans _ _).toFun t).associatedSphereLink = _
  all_goals rw [associatedSphereLink_eq]
  all_goals rw [Link.Isotopy.trans_toFun_eq (Q := id) (Link.Isotopy.alongTo_apply_one _ _ _)
    (W := fun t => if t ≤ 1 / 2 then _ else _) (fun t ht => by rw [if_pos ht]; rfl)
    (fun t ht => by rw [if_neg (not_le.2 ht)]; rfl) t]
  all_goals by_cases ht : t ≤ 1 / 2
  all_goals simp only [id, if_pos, if_neg, ht, not_false_eq_true, Link.Isotopy.alongTo_apply,
    sub_zero, smul_eq_mul, mul_one, zero_add]
  · rw [e₁ _ (Link.Isotopy.profile_mem_Icc _), Link.Isotopy.twoPath_of_le ht]
  · rw [e₂ _ (Link.Isotopy.profile_mem_Icc _),
      Link.Isotopy.twoPath_of_ge h₁₂ (not_le.1 ht).le]
  · rw [e₃ _ (Link.Isotopy.profile_mem_Icc _), Link.Isotopy.twoPath_of_le ht]
  · rw [e₄ _ (Link.Isotopy.profile_mem_Icc _),
      Link.Isotopy.twoPath_of_ge h₃₄ (not_le.1 ht).le]

/-- A broken line and a segment seen in one family with common ends have one value. -/
theorem SphereBlind.segTo_comp (d₁ : ContDiff ℝ ∞ w₁) (d₂ : ContDiff ℝ ∞ w₂)
    (d₃ : ContDiff ℝ ∞ w₃)
    (e₁ : ∀ s ∈ Set.Icc (0 : ℝ) 1, (Q₁ s).toSphere = U (w₁ s))
    (e₂ : ∀ s ∈ Set.Icc (0 : ℝ) 1, (Q₂ s).toSphere = U (w₂ s))
    (e₃ : ∀ s ∈ Set.Icc (0 : ℝ) 1, (Q₃ s).toSphere = U (w₃ s))
    (h₁₂ : w₁ 1 = w₂ 0) (hstart : w₁ 0 = w₃ 0) (hfinish : w₂ 1 = w₃ 1)
    (a₁ : Q₁ 0 = A) (b₁ : Q₁ 1 = B) (a₂ : Q₂ 0 = B) (b₂ : Q₂ 1 = D) (a₃ : Q₃ 0 = A)
    (b₃ : Q₃ 1 = D) :
    Ψ.segTo h₁ 0 1 a₁ b₁ ≫ Ψ.segTo h₂ 0 1 a₂ b₂ = Ψ.segTo h₃ 0 1 a₃ b₃ := by
  have hD : Link.IsLinkFamily fun _ : ℝ => D := fun i => (D.contMDiff i).comp contMDiff_snd
  rw [hΨ.segTo_comp_eq hU h₁ h₂ h₃ hD d₁ d₂ d₃ (w₄ := fun _ => w₃ 1) contDiff_const e₁ e₂ e₃
      (fun s _ => by rw [← e₃ 1 ⟨zero_le_one, le_rfl⟩, b₃]) h₁₂ rfl hstart hfinish a₁ b₁ a₂ b₂ a₃
      b₃ rfl rfl,
    Ψ.segTo_const hD fun _ => rfl, Category.comp_id]

/-- Segments seen in one family with common ends have one value. -/
theorem SphereBlind.segTo_eq (d₁ : ContDiff ℝ ∞ w₁) (d₂ : ContDiff ℝ ∞ w₂)
    (e₁ : ∀ s ∈ Set.Icc (0 : ℝ) 1, (Q₁ s).toSphere = U (w₁ s))
    (e₂ : ∀ s ∈ Set.Icc (0 : ℝ) 1, (Q₂ s).toSphere = U (w₂ s))
    (hstart : w₁ 0 = w₂ 0) (hfinish : w₁ 1 = w₂ 1)
    (a₁ : Q₁ 0 = A) (b₁ : Q₁ 1 = D) (a₂ : Q₂ 0 = A) (b₂ : Q₂ 1 = D) :
    Ψ.segTo h₁ 0 1 a₁ b₁ = Ψ.segTo h₂ 0 1 a₂ b₂ := by
  have hD : Link.IsLinkFamily fun _ : ℝ => D := fun i => (D.contMDiff i).comp contMDiff_snd
  rw [← hΨ.segTo_comp hU h₁ hD h₂ d₁ (w₂ := fun _ => w₁ 1) contDiff_const d₂ e₁
      (fun s _ => by rw [← e₁ 1 ⟨zero_le_one, le_rfl⟩, b₁]) e₂ rfl hstart hfinish a₁ b₁ rfl rfl a₂
      b₂,
    Ψ.segTo_const hD fun _ => rfl, Category.comp_id]

end Lasagna

end
