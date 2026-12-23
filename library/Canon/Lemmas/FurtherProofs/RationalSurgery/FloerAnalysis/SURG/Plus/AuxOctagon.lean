/-
Half planes and an octagon of the squeezed torus for the auxiliary quadruple.
-/
import Canon.Lemmas.FloerAnalysis.ISO.SideIndicator

/-!
# The auxiliary quadruple in coordinates

In a band the four families are four waves, in the squeezed coordinates of the torus four lines
and their translates.  An octagon in the square about the origin maps injectively and meets each
of the lines in one segment.  A function that is constant on connected sets off the families and
zero off the inner part is zero at the points of the hexagon next to the outside.

## Main results

* `FloerAnalysis.Surgery.isSideIndicator_halfPlane`: half planes in injective coordinates.
-/

open Set Filter Topology Function Manifold3 FloerAnalysis.Isotopy
open scoped ContDiff Real

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.Surgery

/-- **A half plane is a side of its line** in open injective coordinates. -/
theorem isSideIndicator_halfPlane {S : Type*} [TopologicalSpace S] {P : ℝ × ℝ → S}
    {A : Set (ℝ × ℝ)} (hA : IsOpen A) (hinj : InjOn P A)
    (hopen : ∀ U, IsOpen U → U ⊆ A → IsOpen (P '' U)) (hcont : ∀ x ∈ A, ContinuousAt P x)
    {C : Set S} {α β a : ℝ} {e : ℝ × ℝ} (he : α * e.1 + β * e.2 = 1)
    (hC : ∀ x ∈ A, P x ∈ C ↔ α * x.1 + β * x.2 = a) :
    IsSideIndicator (P '' A) C ((P '' {x ∈ A | α * x.1 + β * x.2 < a}).indicator 1) := by
  set ℓ : ℝ × ℝ → ℝ := fun x => α * x.1 + β * x.2 with hℓ
  have hℓc : Continuous ℓ := by fun_prop
  set g := (P '' {x ∈ A | ℓ x < a}).indicator (1 : S → ℤ) with hg
  have happ : ∀ x ∈ A, g (P x) = if ℓ x < a then 1 else 0 := fun x hx => by
    by_cases h : ℓ x < a
    · rw [hg, indicator_of_mem (mem_image_of_mem P (show x ∈ {x ∈ A | ℓ x < a} from ⟨hx, h⟩)),
        if_pos h, Pi.one_apply]
    · rw [hg, indicator_of_notMem, if_neg h]
      rintro ⟨y, ⟨hy, hy'⟩, e'⟩
      exact h (hinj hy hx e' ▸ hy')
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro _ ⟨⟨x, hx, rfl⟩, hxC⟩
    have hne : ℓ x ≠ a := fun h => hxC ((hC x hx).2 h)
    have hev : ∀ᶠ y in 𝓝 x, y ∈ A ∧ (ℓ y < a ↔ ℓ x < a) := by
      refine (hA.eventually_mem hx).and ?_
      rcases hne.lt_or_gt with h | h
      · exact ((isOpen_lt hℓc continuous_const).eventually_mem h).mono fun y hy => iff_of_true hy h
      · exact ((isOpen_lt continuous_const hℓc).eventually_mem h).mono fun y hy =>
          iff_of_false (lt_asymm hy) (lt_asymm h)
    obtain ⟨W, hW, hWo, hxW⟩ := _root_.eventually_nhds_iff.1 hev
    refine (continuousWithinAt_const (b := g (P x))).congr_of_eventuallyEq ?_ rfl
    filter_upwards [nhdsWithin_le_nhds
      ((hopen W hWo fun y hy => (hW y hy).1).mem_nhds (mem_image_of_mem P hxW))]
    rintro _ ⟨y, hy, rfl⟩
    rw [happ y (hW y hy).1, happ x hx, if_congr (hW y hy).2 rfl rfl]
  · rintro _ ⟨⟨x, hx, rfl⟩, -⟩
    rw [happ x hx]
    split_ifs <;> simp
  all_goals
    rintro _ ⟨hxC, ⟨x, hx, rfl⟩⟩
    have hℓx : ℓ x = a := (hC x hx).1 hxC
    have hmove : ∀ s : ℝ, ℓ (x.1 + s * e.1, x.2 + s * e.2) = a + s := fun s => by
      simp only [hℓ] at hℓx ⊢
      linear_combination hℓx + s * he
    have hc : ContinuousAt (fun s : ℝ => (x.1 + s * e.1, x.2 + s * e.2)) 0 := by fun_prop
    have hlim : Tendsto (fun s : ℝ => (x.1 + s * e.1, x.2 + s * e.2)) (𝓝 0) (𝓝 x) := by
      simpa [ContinuousAt] using hc
    have ht : Tendsto (fun s : ℝ => P (x.1 + s * e.1, x.2 + s * e.2)) (𝓝 0) (𝓝 (P x)) :=
      (hcont x hx).tendsto.comp hlim
    have hev : ∀ᶠ s : ℝ in 𝓝 0, (x.1 + s * e.1, x.2 + s * e.2) ∈ A :=
      hlim.eventually (hA.mem_nhds hx)
    have hmem : ∀ s : ℝ, s ≠ 0 → (x.1 + s * e.1, x.2 + s * e.2) ∈ A →
        P (x.1 + s * e.1, x.2 + s * e.2) ∈ P '' A \ C := fun s hs h =>
      ⟨mem_image_of_mem P h, fun h' => hs (by have := (hC _ h).1 h'; linarith [hmove s])⟩
  · refine mem_closure_of_tendsto (ht.mono_left (nhdsWithin_le_nhds (s := Iio 0))) ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hev] with s hs h
    exact ⟨hmem s (ne_of_lt hs) h, by
      rw [happ _ h, if_pos (by rw [hmove]; linarith [show s < 0 from hs])]⟩
  · refine mem_closure_of_tendsto (ht.mono_left (nhdsWithin_le_nhds (s := Ioi 0))) ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hev] with s hs h
    exact ⟨hmem s (ne_of_gt hs) h, by
      rw [happ _ h, if_neg (by rw [hmove]; linarith [show (0 : ℝ) < s from hs])]⟩

end FurtherProofs.RationalSurgery.FloerAnalysis.Surgery

end
