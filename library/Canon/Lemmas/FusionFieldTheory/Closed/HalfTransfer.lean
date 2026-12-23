/-
The halves of a gluing seen in gluings with the same pieces.
-/
import Canon.Bordism.Reverse
import Canon.Lemmas.Bordism.GluingUnique
import Canon.Lemmas.CGP.GluingExists.Seam
import Canon.Lemmas.FusionFieldTheory.Closed.SeamOrientation

/-!
# The halves of a gluing

Two gluings with the same first piece agree on that piece and on the bicollar: a map carries
this part of the one to the other, is a local diffeomorphism there, also at the seam, and
preserves orientation; likewise for a second piece. So a gluing is covered by the lower half of
the double of its first piece and the upper half of the double of its second piece, and these
meet in the band of the seam only.

## Main results

* `FusionFieldTheory.exists_transfer_left`, `FusionFieldTheory.exists_transfer_right`: the maps.
* `FusionFieldTheory.exists_halves`: the two halves.
-/

open Set Function BordismB Manifold
open scoped Manifold ContDiff

noncomputable section

namespace FusionFieldTheory

variable {M N P P' M' : ClosedOrientedManifold 2} {W₁ : BordismB M N} {W₂ : BordismB N P}
  {X : BordismB M P} {j₁ : W₁.carrier → X.carrier} {j₂ : W₂.carrier → X.carrier}

/-- A map that takes the bicollar of one gluing to that of another is a local diffeomorphism on
it and preserves orientation. -/
theorem transfer_on_bicollar (h : IsGluing W₁ W₂ X j₁ j₂) {W₁' : BordismB M' N}
    {W₂' : BordismB N P'} {X' : BordismB M' P'} {j₁' : W₁'.carrier → X'.carrier}
    {j₂' : W₂'.carrier → X'.carrier} (h' : IsGluing W₁' W₂' X' j₁' j₂')
    {T : X'.carrier → X.carrier}
    (hT : ∀ p, T (bicollar W₁' W₂' j₁' j₂' p) = bicollar W₁ W₂ j₁ j₂ p) (p : ℝ × N.carrier) :
    IsLocalDiffeomorphAt (𝓡∂ 3) (𝓡∂ 3) ∞ T (bicollar W₁' W₂' j₁' j₂' p) ∧
      X'.orientation.PreservesAt X.orientation T (bicollar W₁' W₂' j₁' j₂' p) := by
  have hc : T ∘ bicollar W₁' W₂' j₁' j₂' = bicollar W₁ W₂ j₁ j₂ := funext hT
  have hd : IsLocalDiffeomorphAt (𝓡∂ 3) (𝓡∂ 3) ∞ T (bicollar W₁' W₂' j₁' j₂' p) :=
    Manifold.isLocalDiffeomorphAt_of_comp_right (h'.isLocalDiffeomorph_bicollar p)
      (hc ▸ h.isLocalDiffeomorph_bicollar p)
  refine ⟨hd, Manifold.Orientation.PreservesAt.of_comp_right
    (Manifold.Orientation.preserves_iff_forall_preservesAt.1 (preserves_bicollar h') p)
    (hc ▸ Manifold.Orientation.preserves_iff_forall_preservesAt.1 (preserves_bicollar h) p)
    (hd.mdifferentiableAt (by simp))
    ((h'.isLocalDiffeomorph_bicollar p).mdifferentiableAt (by simp))⟩

/-- **The first half carried over.** -/
theorem exists_transfer_left (h : IsGluing W₁ W₂ X j₁ j₂) {W₂' : BordismB N P'}
    {X' : BordismB M P'} {j₁' : W₁.carrier → X'.carrier} {j₂' : W₂'.carrier → X'.carrier}
    (h' : IsGluing W₁ W₂' X' j₁' j₂') (hne : Nonempty X'.carrier → Nonempty X.carrier) :
    ∃ T : X'.carrier → X.carrier, (∀ w, T (j₁' w) = j₁ w) ∧
      (∀ p, T (bicollar W₁ W₂' j₁' j₂' p) = bicollar W₁ W₂ j₁ j₂ p) ∧
      ∀ x ∈ range j₁' ∪ range (bicollar W₁ W₂' j₁' j₂'),
        IsLocalDiffeomorphAt (𝓡∂ 3) (𝓡∂ 3) ∞ T x ∧
          X'.orientation.PreservesAt X.orientation T x := by
  classical
  let T : X'.carrier → X.carrier := fun x =>
    if hx : ∃ w, j₁' w = x then j₁ hx.choose
    else if hx' : ∃ p, bicollar W₁ W₂' j₁' j₂' p = x then bicollar W₁ W₂ j₁ j₂ hx'.choose
    else (hne ⟨x⟩).some
  have hT₁ : ∀ w, T (j₁' w) = j₁ w := fun w => by
    have hx : ∃ w', j₁' w' = j₁' w := ⟨w, rfl⟩
    simp only [T, dif_pos hx, h'.injective_left hx.choose_spec]
  have hTβ : ∀ p, T (bicollar W₁ W₂' j₁' j₂' p) = bicollar W₁ W₂ j₁ j₂ p := by
    rintro ⟨s, y⟩
    rcases le_or_gt s 0 with hs | hs
    · rw [BordismB.bicollar_of_nonpos hs, BordismB.bicollar_of_nonpos hs, hT₁]
    · have hno : ¬∃ w, j₁' w = bicollar W₁ W₂' j₁' j₂' (s, y) := fun hx =>
        not_le.2 hs ((h'.bicollar_mem_range_left_iff (s, y)).1 hx)
      have hx' : ∃ p, bicollar W₁ W₂' j₁' j₂' p = bicollar W₁ W₂' j₁' j₂' (s, y) := ⟨_, rfl⟩
      simp only [T, dif_neg hno, dif_pos hx', h'.injective_bicollar hx'.choose_spec]
  refine ⟨T, hT₁, hTβ, fun x hx => ?_⟩
  rcases hx with ⟨w, rfl⟩ | ⟨p, rfl⟩
  · by_cases hw : w ∈ W₁.outCollar '' {p | p.1.1 0 = 0}
    · obtain ⟨y, rfl⟩ := (IsGluing.mem_outSeam_iff W₁ w).1 hw
      rw [← h'.bicollar_zero y]
      exact transfer_on_bicollar h h' hTβ (0, y)
    · have hc : T ∘ j₁' = j₁ := funext hT₁
      have hd : IsLocalDiffeomorphAt (𝓡∂ 3) (𝓡∂ 3) ∞ T (j₁' w) :=
        Manifold.isLocalDiffeomorphAt_of_comp_right (h'.isLocalDiffeomorphAt_left w hw)
          (hc ▸ h.isLocalDiffeomorphAt_left w hw)
      exact ⟨hd, Manifold.Orientation.PreservesAt.of_comp_right (h'.preservesAt_left w hw)
        (hc ▸ h.preservesAt_left w hw) (hd.mdifferentiableAt (by simp))
        ((h'.isLocalDiffeomorphAt_left w hw).mdifferentiableAt (by simp))⟩
  · exact transfer_on_bicollar h h' hTβ p

/-- **The second half carried over.** -/
theorem exists_transfer_right (h : IsGluing W₁ W₂ X j₁ j₂) {W₁' : BordismB M' N}
    {X' : BordismB M' P} {j₁' : W₁'.carrier → X'.carrier} {j₂' : W₂.carrier → X'.carrier}
    (h' : IsGluing W₁' W₂ X' j₁' j₂') (hne : Nonempty X'.carrier → Nonempty X.carrier) :
    ∃ T : X'.carrier → X.carrier, (∀ w, T (j₂' w) = j₂ w) ∧
      (∀ p, T (bicollar W₁' W₂ j₁' j₂' p) = bicollar W₁ W₂ j₁ j₂ p) ∧
      ∀ x ∈ range j₂' ∪ range (bicollar W₁' W₂ j₁' j₂'),
        IsLocalDiffeomorphAt (𝓡∂ 3) (𝓡∂ 3) ∞ T x ∧
          X'.orientation.PreservesAt X.orientation T x := by
  classical
  let T : X'.carrier → X.carrier := fun x =>
    if hx : ∃ w, j₂' w = x then j₂ hx.choose
    else if hx' : ∃ p, bicollar W₁' W₂ j₁' j₂' p = x then bicollar W₁ W₂ j₁ j₂ hx'.choose
    else (hne ⟨x⟩).some
  have hT₂ : ∀ w, T (j₂' w) = j₂ w := fun w => by
    have hx : ∃ w', j₂' w' = j₂' w := ⟨w, rfl⟩
    simp only [T, dif_pos hx, h'.injective_right hx.choose_spec]
  have hTβ : ∀ p, T (bicollar W₁' W₂ j₁' j₂' p) = bicollar W₁ W₂ j₁ j₂ p := by
    rintro ⟨s, y⟩
    rcases le_or_gt 0 s with hs | hs
    · rw [h'.bicollar_of_nonneg hs, h.bicollar_of_nonneg hs, hT₂]
    · have hno : ¬∃ w, j₂' w = bicollar W₁' W₂ j₁' j₂' (s, y) := fun hx =>
        not_le.2 hs ((h'.bicollar_mem_range_right_iff (s, y)).1 hx)
      have hx' : ∃ p, bicollar W₁' W₂ j₁' j₂' p = bicollar W₁' W₂ j₁' j₂' (s, y) := ⟨_, rfl⟩
      simp only [T, dif_neg hno, dif_pos hx', h'.injective_bicollar hx'.choose_spec]
  refine ⟨T, hT₂, hTβ, fun x hx => ?_⟩
  rcases hx with ⟨w, rfl⟩ | ⟨p, rfl⟩
  · by_cases hw : w ∈ W₂.inCollar '' {p | p.1.1 0 = 0}
    · obtain ⟨y, rfl⟩ := (IsGluing.mem_inSeam_iff W₂ w).1 hw
      rw [← h'.bicollar_of_nonneg le_rfl y]
      exact transfer_on_bicollar h h' hTβ (0, y)
    · have hc : T ∘ j₂' = j₂ := funext hT₂
      have hd : IsLocalDiffeomorphAt (𝓡∂ 3) (𝓡∂ 3) ∞ T (j₂' w) :=
        Manifold.isLocalDiffeomorphAt_of_comp_right (h'.isLocalDiffeomorphAt_right w hw)
          (hc ▸ h.isLocalDiffeomorphAt_right w hw)
      exact ⟨hd, Manifold.Orientation.PreservesAt.of_comp_right (h'.preservesAt_right w hw)
        (hc ▸ h.preservesAt_right w hw) (hd.mdifferentiableAt (by simp))
        ((h'.isLocalDiffeomorphAt_right w hw).mdifferentiableAt (by simp))⟩
  · exact transfer_on_bicollar h h' hTβ p

/-- A point of a gluing of which a height is small is in the first piece or on the positive part
of the band of the seam. -/
theorem mem_left_or_band {f : X.carrier → ℝ}
    (h₁ : range j₁ = {x | f x ≤ 0})
    (hband : ∀ p : ℝ × N.carrier, |p.1| ≤ 1 → f (bicollar W₁ W₂ j₁ j₂ p) = p.1)
    (honly : ∀ x, |f x| < 1 → ∃ p : ℝ × N.carrier, |p.1| < 1 ∧ bicollar W₁ W₂ j₁ j₂ p = x)
    {x : X.carrier} (hx : f x < 1 / 2) :
    x ∈ range j₁ ∨ ∃ p : ℝ × N.carrier, (0 < p.1 ∧ p.1 < 1 / 2) ∧
      bicollar W₁ W₂ j₁ j₂ p = x := by
  rcases le_or_gt (f x) 0 with hle | hlt
  · exact Or.inl (h₁.superset hle)
  · obtain ⟨p, hp, rfl⟩ := honly x (abs_lt.2 ⟨by linarith, by linarith⟩)
    rw [hband p hp.le] at hlt hx
    exact Or.inr ⟨p, ⟨hlt, hx⟩, rfl⟩

/-- A point of a gluing of which a height is not very negative is in the second piece or on the
negative part of the band of the seam. -/
theorem mem_right_or_band {f : X.carrier → ℝ}
    (h₂ : range j₂ = {x | 0 ≤ f x})
    (hband : ∀ p : ℝ × N.carrier, |p.1| ≤ 1 → f (bicollar W₁ W₂ j₁ j₂ p) = p.1)
    (honly : ∀ x, |f x| < 1 → ∃ p : ℝ × N.carrier, |p.1| < 1 ∧ bicollar W₁ W₂ j₁ j₂ p = x)
    {x : X.carrier} (hx : -(1 / 2) < f x) :
    x ∈ range j₂ ∨ ∃ p : ℝ × N.carrier, (-(1 / 2) < p.1 ∧ p.1 < 0) ∧
      bicollar W₁ W₂ j₁ j₂ p = x := by
  rcases le_or_gt 0 (f x) with hle | hlt
  · exact Or.inl (h₂.superset hle)
  · obtain ⟨p, hp, rfl⟩ := honly x (abs_lt.2 ⟨by linarith, by linarith⟩)
    rw [hband p hp.le] at hlt hx
    exact Or.inr ⟨p, ⟨hx, hlt⟩, rfl⟩

/-- **The two halves of a gluing.** The lower half of the double of the first piece and the upper
half of the double of the second piece go into the gluing injectively, by local diffeomorphisms
which preserve orientation; they cover it and meet only in the band of the seam. -/
theorem exists_halves (h : IsGluing W₁ W₂ X j₁ j₂)
    {A : BordismB M M} {a₁ : W₁.carrier → A.carrier} {a₂ : W₁.reverse.carrier → A.carrier}
    (hA : IsGluing W₁ W₁.reverse A a₁ a₂)
    {B : BordismB P P} {b₁ : W₂.reverse.carrier → B.carrier} {b₂ : W₂.carrier → B.carrier}
    (hB : IsGluing W₂.reverse W₂ B b₁ b₂) {f : A.carrier → ℝ} {f' : B.carrier → ℝ}
    (hf₁ : range a₁ = {x | f x ≤ 0})
    (hfb : ∀ p : ℝ × N.carrier, |p.1| ≤ 1 → f (bicollar W₁ W₁.reverse a₁ a₂ p) = p.1)
    (hfo : ∀ x, |f x| < 1 →
      ∃ p : ℝ × N.carrier, |p.1| < 1 ∧ bicollar W₁ W₁.reverse a₁ a₂ p = x)
    (hg₂ : range b₂ = {x | 0 ≤ f' x})
    (hgb : ∀ p : ℝ × N.carrier, |p.1| ≤ 1 → f' (bicollar W₂.reverse W₂ b₁ b₂ p) = p.1)
    (hgo : ∀ x, |f' x| < 1 →
      ∃ p : ℝ × N.carrier, |p.1| < 1 ∧ bicollar W₂.reverse W₂ b₁ b₂ p = x) :
    ∃ (S : A.carrier → X.carrier) (T : B.carrier → X.carrier),
      (∀ x, f x < 1 / 2 → IsLocalDiffeomorphAt (𝓡∂ 3) (𝓡∂ 3) ∞ S x ∧
        A.orientation.PreservesAt X.orientation S x) ∧
      (∀ y, -(1 / 2) < f' y → IsLocalDiffeomorphAt (𝓡∂ 3) (𝓡∂ 3) ∞ T y ∧
        B.orientation.PreservesAt X.orientation T y) ∧
      InjOn S {x | f x < 1 / 2} ∧ InjOn T {y | -(1 / 2) < f' y} ∧
      (∀ z, (∃ x, f x < 1 / 2 ∧ S x = z) ∨ ∃ y, -(1 / 2) < f' y ∧ T y = z) ∧
      ∀ x y, f x < 1 / 2 → -(1 / 2) < f' y → (S x = T y ↔ ∃ p : ℝ × N.carrier, |p.1| < 1 / 2 ∧
        bicollar W₁ W₁.reverse a₁ a₂ p = x ∧ bicollar W₂.reverse W₂ b₁ b₂ p = y) := by
  have hneA : Nonempty A.carrier → Nonempty X.carrier := fun ⟨x⟩ =>
    (hA.exists_eq x).elim (fun ⟨w, _⟩ => ⟨j₁ w⟩) fun ⟨w, _⟩ => ⟨j₁ w⟩
  have hneB : Nonempty B.carrier → Nonempty X.carrier := fun ⟨x⟩ =>
    (hB.exists_eq x).elim (fun ⟨w, _⟩ => ⟨j₂ w⟩) fun ⟨w, _⟩ => ⟨j₂ w⟩
  obtain ⟨S, hS₁, hSβ, hSd⟩ := exists_transfer_left h hA hneA
  obtain ⟨T, hT₂, hTβ, hTd⟩ := exists_transfer_right h hB hneB
  have hl := fun {x} (hx : f x < 1 / 2) => mem_left_or_band hf₁ hfb hfo hx
  have hr := fun {y} (hy : -(1 / 2) < f' y) => mem_right_or_band hg₂ hgb hgo hy
  refine ⟨S, T, fun x hx => hSd x ?_, fun y hy => hTd y ?_, ?_, ?_, fun z => ?_,
    fun x y hx hy => ⟨fun hST => ?_, ?_⟩⟩
  · exact (hl hx).imp id fun ⟨p, _, hp⟩ => ⟨p, hp⟩
  · exact (hr hy).imp id fun ⟨p, _, hp⟩ => ⟨p, hp⟩
  · intro x hx x' hx' he
    rcases hl hx with ⟨w, rfl⟩ | ⟨p, hp, rfl⟩ <;> rcases hl hx' with ⟨w', rfl⟩ | ⟨q, hq, rfl⟩
    · rw [hS₁, hS₁] at he
      exact congrArg a₁ (h.injective_left he)
    · rw [hS₁, hSβ] at he
      exact absurd ((h.bicollar_mem_range_left_iff q).1 ⟨w, he⟩) (not_le.2 hq.1)
    · rw [hS₁, hSβ] at he
      exact absurd ((h.bicollar_mem_range_left_iff p).1 ⟨w', he.symm⟩) (not_le.2 hp.1)
    · rw [hSβ, hSβ] at he
      rw [h.injective_bicollar he]
  · intro y hy y' hy' he
    rcases hr hy with ⟨w, rfl⟩ | ⟨p, hp, rfl⟩ <;> rcases hr hy' with ⟨w', rfl⟩ | ⟨q, hq, rfl⟩
    · rw [hT₂, hT₂] at he
      exact congrArg b₂ (h.injective_right he)
    · rw [hT₂, hTβ] at he
      exact absurd ((h.bicollar_mem_range_right_iff q).1 ⟨w, he⟩) (not_le.2 hq.2)
    · rw [hT₂, hTβ] at he
      exact absurd ((h.bicollar_mem_range_right_iff p).1 ⟨w', he.symm⟩) (not_le.2 hp.2)
    · rw [hTβ, hTβ] at he
      rw [h.injective_bicollar he]
  · rcases h.exists_eq z with ⟨w, rfl⟩ | ⟨w, rfl⟩
    · exact Or.inl ⟨a₁ w, lt_of_le_of_lt (hf₁.subset (mem_range_self w)) (by norm_num), hS₁ w⟩
    · exact Or.inr ⟨b₂ w, lt_of_lt_of_le (by norm_num) (hg₂.subset (mem_range_self w)), hT₂ w⟩
  · rcases hl hx with ⟨w, rfl⟩ | ⟨p, hp, rfl⟩ <;> rcases hr hy with ⟨w', rfl⟩ | ⟨q, hq, rfl⟩
    · rw [hS₁, hT₂] at hST
      obtain ⟨v, rfl, rfl⟩ := (h.eq_iff w w').1 hST
      exact ⟨(0, v), by norm_num, hA.bicollar_zero v, hB.bicollar_of_nonneg le_rfl v⟩
    · rw [hS₁, hTβ] at hST
      refine ⟨q, abs_lt.2 ⟨hq.1, by linarith [hq.2]⟩, ?_, rfl⟩
      obtain ⟨s, v⟩ := q
      rw [BordismB.bicollar_of_nonpos hq.2.le] at hST ⊢
      exact congrArg a₁ (h.injective_left hST).symm
    · rw [hSβ, hT₂] at hST
      refine ⟨p, abs_lt.2 ⟨by linarith [hp.1], hp.2⟩, rfl, ?_⟩
      obtain ⟨s, v⟩ := p
      rw [h.bicollar_of_nonneg hp.1.le] at hST
      rw [hB.bicollar_of_nonneg hp.1.le, h.injective_right hST]
    · rw [hSβ, hTβ] at hST
      exact absurd (h.injective_bicollar hST ▸ hp.1) (not_lt.2 hq.2.le)
  · rintro ⟨p, -, rfl, rfl⟩
    rw [hSβ, hTβ]

end FusionFieldTheory
