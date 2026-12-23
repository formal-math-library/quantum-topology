/-
Strip systems about families of arcs of a page.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.HalfTwist.ArcStrip
import Canon.Lemmas.FurtherProofs.ContactClass.HalfTwist.Thin
import Canon.Lemmas.FurtherProofs.ContactClass.Straight.StraightEnds

/-!
# Strip systems about arcs

Disjoint arcs of a page with straight ends are the middles of a system of strips.

## Main results

* `FarFloer.Contact.IsStripSystem.of_unit`: single disjoint strips form a system.
* `FurtherProofs.ContactClass.exists_isStripSystem_of_arcs`: the strips about disjoint arcs.
-/

open Set Function FarFloer.Contact
open scoped Manifold ContDiff

noncomputable section

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
  {L : Knot.Link (𝓡 3) M n} {κ : Type*} {π : M → ℂ} {T : Knot.Tube L} {δ : ℝ} {F : κ → ℝ × ℝ → M}

namespace FarFloer.Contact.IsStripSystem

/-- Disjoint strips with straight parts of one length form a system. -/
theorem of_unit (hδ : 0 < δ) (hδ' : δ ≤ 1 / 4) (h : ∀ i, IsStripSystem π T δ fun _ : Unit => F i)
    (hdisj : Pairwise fun i j =>
      Disjoint (F i '' (Icc 0 1 ×ˢ Icc (-1) 1)) (F j '' (Icc 0 1 ×ˢ Icc (-1) 1))) :
    IsStripSystem π T δ F where
  pos := hδ
  le_quarter := hδ'
  continuousOn i := (h i).continuousOn ()
  injOn i := (h i).injOn ()
  disjoint := hdisj
  mem_page i := (h i).mem_page ()
  contMDiffOn i := (h i).contMDiffOn ()
  mfderiv_injective i := (h i).mfderiv_injective ()
  exists_end_one i := (h i).exists_end_one ()
  exists_end_zero i := (h i).exists_end_zero ()

/-- **Thinner strips.** -/
theorem thin_all (h : IsStripSystem π T δ F) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    IsStripSystem π T δ fun i z => F i (z.1, r * z.2) := by
  have hsub : ∀ i, (fun z : ℝ × ℝ => F i (z.1, r * z.2)) '' (Icc 0 1 ×ˢ Icc (-1) 1) ⊆
      F i '' (Icc 0 1 ×ˢ Icc (-1) 1) := by
    rintro i _ ⟨z, hz, rfl⟩
    exact ⟨(z.1, r * z.2), ⟨hz.1, by nlinarith [hz.2.1, hz.2.2],
        (mul_le_of_le_one_right hr.le hz.2.2).trans hr1⟩, rfl⟩
  exact of_unit h.pos h.le_quarter (fun i => h.thin i h.pos le_rfl hr hr1) fun i j hij =>
    (h.disjoint hij).mono (hsub i) (hsub j)

end FarFloer.Contact.IsStripSystem

namespace FurtherProofs.ContactClass

/-- The arc `c` runs along radii of the tubes on the intervals of length `δ` at its ends. -/
def HasStraightEnds (T : Knot.Tube L) (δ : ℝ) (c : ℝ → M) : Prop :=
  ∃ (k₁ k₀ t₁ t₀ : ℝ) (j₁ j₀ : Fin n), k₁ ∈ Ioc (0 : ℝ) 1 ∧ k₀ ∈ Ioc (0 : ℝ) 1 ∧
    (∀ s ∈ Icc (1 - δ) 1, c s = T j₁ (t₁, ((-(k₁ * (1 - s)) : ℝ) : ℂ))) ∧
    ∀ s ∈ Icc 0 δ, c s = T j₀ (t₀, ((-(k₀ * s) : ℝ) : ℂ))

/-- The straight parts may be shortened. -/
theorem HasStraightEnds.mono {c : ℝ → M} {δ' : ℝ} (h : HasStraightEnds T δ c) (hδ : δ' ≤ δ) :
    HasStraightEnds T δ' c := by
  obtain ⟨k₁, k₀, t₁, t₀, j₁, j₀, hk₁, hk₀, h1, h0⟩ := h
  exact ⟨k₁, k₀, t₁, t₀, j₁, j₀, hk₁, hk₀, fun s hs => h1 s
      ⟨(sub_le_sub (by norm_num) hδ).trans hs.1, hs.2⟩,
    fun s hs => h0 s ⟨hs.1, hs.2.trans hδ⟩⟩

variable [T2Space M] [CompactSpace M] [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

/-- **Strips about disjoint arcs.** -/
theorem exists_isStripSystem_of_arcs [Finite κ] (hT : T.PreservesOrientation o)
    (hsm : ∀ x ∉ ⋃ i, range (L i), ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ π x ∧ ‖π x‖ = 1 ∧
      mfderiv (𝓡 3) 𝓘(ℝ, ℂ) π x ≠ 0)
    (hπ : ∀ i t (w : ℂ), w ≠ 0 → π (T i (t, w)) = w / (‖w‖ : ℂ)) {c : κ → ℝ → M}
    (hc : ∀ i, IsPageArc L π (c i)) (hend : ∀ i, ∃ δ > 0, HasStraightEnds T δ (c i))
    {W : κ → Set M} (hW : ∀ i, IsOpen (W i)) (hcW : ∀ i, c i '' Icc 0 1 ⊆ W i)
    (hdisj : Pairwise fun i j => Disjoint (W i) (W j)) :
    ∃ (δ : ℝ) (F : κ → ℝ × ℝ → M), IsStripSystem π T δ F ∧
      (∀ i, ∀ s ∈ Icc (0 : ℝ) 1, F i (s, 0) = c i s) ∧
      ∀ i, F i '' (Icc 0 1 ×ˢ Icc (-1) 1) ⊆ W i := by
  choose δ₀ hδ₀ hδ₀c using hend
  obtain ⟨δ, ⟨hδ, hδ'⟩, hδi⟩ := (Filter.Eventually.and
    (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 4 by norm_num))
    (Filter.eventually_all.2 fun i => Ioo_mem_nhdsGT (hδ₀ i))).exists
  have h : ∀ i, ∃ F : ℝ × ℝ → M, IsStripSystem π T δ (fun _ : Unit => F) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, F (s, 0) = c i s) ∧ F '' (Icc 0 1 ×ˢ Icc (-1) 1) ⊆ W i := fun i => by
    obtain ⟨k₁, k₀, t₁, t₀, j₁, j₀, hk₁, hk₀, h1, h0⟩ := (hδ₀c i).mono (hδi i).2.le
    exact exists_isStripSystem_of_arc hT hsm hπ hδ hδ'.le (hc i).contMDiffOn (hc i).injective_mfderiv
      (hc i).injOn (hc i).mem_page hk₁ hk₀ h1 h0 (hW i) (hcW i)
  choose F hF hFc hFW using h
  exact ⟨δ, F, .of_unit hδ hδ'.le hF fun i j hij => (hdisj hij).mono (hFW i) (hFW j), hFc, hFW⟩

end FurtherProofs.ContactClass
