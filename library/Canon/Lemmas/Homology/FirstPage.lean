/-
The first page of a differential that is homogeneous up to higher steps of a degree filtration.
-/
import Canon.Lemmas.Homology.DegreeRefine
import Canon.Lemmas.Homology.PageComputation
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.Abel

/-!
# The first page for a homogeneous differential plus a perturbation

Let `q` be a degree on a finite type `ι` with all values congruent to `m` modulo two, and filter
the functions on `ι` by the steps `q - m ≤ -2p`.  For a differential `d₀ + d₁` in which `d₀` keeps
the degree and `d₁` raises the step, the first page is the homology of `d₀` degree by degree.

## Main results

* `FilteredComplex.nonempty_page_one_equiv_piece`: the term `E_1^p` is the homology of `d₀` in
  the degree `m - 2p`.
* `FilteredComplex.nonempty_page_one_equiv_bidegrees`: it is the direct sum of the homologies of
  `d₀` in the bidegrees `(i, m - 2p)`.
* `FilteredComplex.nonempty_directSum_page_one_equiv`: the terms of the first page together are
  the direct sum of the homologies in all bidegrees.
-/

open scoped DirectSum

namespace DegreeTotal

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] {h q : ι → ℤ}
  {A B : ℤ → Submodule R (ι → R)} (hA : ∀ i f, f ∈ A i ↔ ∀ x, f x ≠ 0 → h x = i)
  (hB : ∀ j f, f ∈ B j ↔ ∀ x, f x ≠ 0 → q x = j) {d : (ι → R) →ₗ[R] (ι → R)}
  (hdA : ∀ i, ∀ f ∈ A i, d f ∈ A (i + 1))

/-- The inclusion of the homology in the degrees `i` and `j` into the homology in the degree `j`
of the degree that the differential keeps. -/
def keptTo (A B : ℤ → Submodule R (ι → R)) (d : (ι → R) →ₗ[R] (ι → R)) (j i : ℤ) :
    (↥(LinearMap.ker d ⊓ (A i ⊓ B j)) ⧸
        ((A (i - 1) ⊓ B j).map d).comap (LinearMap.ker d ⊓ (A i ⊓ B j)).subtype) →ₗ[R]
      (↥(LinearMap.ker d ⊓ B j) ⧸ ((B j).map d).comap (LinearMap.ker d ⊓ B j).subtype) :=
  Submodule.mapQ _ _ (Submodule.inclusion (inf_le_inf_left _ inf_le_right)) (by
    rintro z ⟨w, hw, hwz⟩
    exact ⟨w, hw.2, hwz⟩)

include hA hB hdA in
/-- **The homology in a kept degree is the direct sum over the degree raised by one.**  Let `d`
raise the degree `h` by one.  Then the homology in a degree `j` of `q` is the direct sum over `i`
of the homologies in the degrees `i` of `h` and `j` of `q`. -/
theorem nonempty_kept_equiv_directSum (j : ℤ) :
    Nonempty ((⨁ i : ℤ, (↥(LinearMap.ker d ⊓ (A i ⊓ B j)) ⧸
        ((A (i - 1) ⊓ B j).map d).comap (LinearMap.ker d ⊓ (A i ⊓ B j)).subtype)) ≃ₗ[R]
      (↥(LinearMap.ker d ⊓ B j) ⧸ ((B j).map d).comap (LinearMap.ker d ⊓ B j).subtype)) := by
  classical
  have hrestr : ∀ (i : ℤ) (f : ι → R), f ∈ B j → restr R h i f ∈ B j := fun i f hf =>
    restr_mem_of_mem hB hf i
  have hcomm : ∀ (i : ℤ) (f : ι → R), restr R h (i + 1) (d f) = d (restr R h i f) :=
    restr_map (e := Equiv.addRight (1 : ℤ)) hA hdA
  -- the part in the degree `i` of a cycle
  let part : ∀ i, ↥(LinearMap.ker d ⊓ B j) →ₗ[R] ↥(LinearMap.ker d ⊓ (A i ⊓ B j)) := fun i =>
    LinearMap.codRestrict _ (restr R h i ∘ₗ (LinearMap.ker d ⊓ B j).subtype) fun z => by
      refine ⟨LinearMap.mem_ker.2 ?_, restr_mem hA i _, hrestr i _ z.2.2⟩
      rw [LinearMap.comp_apply, Submodule.subtype_apply, ← hcomm i,
        LinearMap.mem_ker.1 z.2.1, map_zero]
  let back : ∀ i, (↥(LinearMap.ker d ⊓ B j) ⧸ ((B j).map d).comap
      (LinearMap.ker d ⊓ B j).subtype) →ₗ[R] (↥(LinearMap.ker d ⊓ (A i ⊓ B j)) ⧸
        ((A (i - 1) ⊓ B j).map d).comap (LinearMap.ker d ⊓ (A i ⊓ B j)).subtype) := fun i =>
    Submodule.mapQ _ _ (part i) (by
      rintro z ⟨w, hw, hwz⟩
      refine ⟨restr R h (i - 1) w, ⟨restr_mem hA _ w, hrestr _ w hw⟩, ?_⟩
      rw [← hcomm, sub_add_cancel, hwz]
      rfl)
  have hback : ∀ i k u, back k (keptTo A B d j i u) =
      if hik : k = i then hik ▸ u else 0 := by
    intro i k u
    obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective _ u
    split_ifs with hik
    · subst hik
      exact congrArg (Submodule.mkQ _) (Subtype.ext (restr_of_mem hA z.2.2.1))
    · have h0 : part k (Submodule.inclusion (inf_le_inf_left _ inf_le_right) z) = 0 :=
        Subtype.ext (restr_of_mem_ne hA z.2.2.1 hik)
      show Submodule.mkQ _ (part k (Submodule.inclusion (inf_le_inf_left _ inf_le_right) z)) = 0
      rw [h0, map_zero]
  refine ⟨LinearEquiv.ofBijective (DirectSum.toModule R ℤ _ (keptTo A B d j)) ⟨?_, ?_⟩⟩
  · -- the parts of the image give back the summands
    have hleft : ∀ k, back k ∘ₗ DirectSum.toModule R ℤ _ (keptTo A B d j) =
        DirectSum.component R ℤ _ k := fun k => by
      refine DirectSum.linearMap_ext R fun i => LinearMap.ext fun u => ?_
      simp only [LinearMap.comp_apply, DirectSum.toModule_lof, hback]
      rcases eq_or_ne k i with rfl | hki
      · rw [dif_pos rfl, DirectSum.component.lof_self]
      · rw [dif_neg hki, DirectSum.component.of, dif_neg (Ne.symm hki)]
    intro u v huv
    refine DirectSum.ext_component R fun k => ?_
    rw [← hleft k, LinearMap.comp_apply, LinearMap.comp_apply, huv]
  · intro u
    obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective _ u
    refine ⟨∑ i ∈ Finset.univ.image h, DirectSum.lof R ℤ _ i (Submodule.mkQ _ (part i z)), ?_⟩
    simp only [map_sum, DirectSum.toModule_lof]
    have h1 : ∀ i, keptTo A B d j i (Submodule.mkQ _ (part i z)) =
        Submodule.mkQ _ (Submodule.inclusion (inf_le_inf_left _ inf_le_right) (part i z)) :=
      fun i => rfl
    simp only [h1]
    rw [← map_sum]
    refine congrArg (Submodule.mkQ _) (Subtype.ext ?_)
    rw [Submodule.coe_sum]
    exact sum_restr h _ (fun x => Finset.mem_image_of_mem h (Finset.mem_univ x)) _

end DegreeTotal

namespace FilteredComplex

open DegreeTotal

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] {h q : ι → ℤ} {m : ℤ}
  {A B G : ℤ → Submodule R (ι → R)}
  (hA : ∀ i f, f ∈ A i ↔ ∀ x, f x ≠ 0 → h x = i)
  (hB : ∀ j f, f ∈ B j ↔ ∀ x, f x ≠ 0 → q x = j)
  (hG : ∀ p f, f ∈ G p ↔ ∀ x, f x ≠ 0 → q x - m ≤ -2 * p)
  (hq : ∀ x, Even (q x - m)) {d₀ d₁ : (ι → R) →ₗ[R] (ι → R)}
  (hdA : ∀ i, ∀ f ∈ A i, d₀ f ∈ A (i + 1)) (hdB : ∀ j, ∀ f ∈ B j, d₀ f ∈ B j)
  (hd₁ : ∀ p, ∀ f ∈ G p, d₁ f ∈ G (p + 1))

include hB hG hq hdB hd₁ in
/-- **The first page.**  The term `E_1^p` of the differential `d₀ + d₁` is the homology of `d₀`
in the degree `m - 2p`. -/
theorem nonempty_page_one_equiv_piece (p : ℤ) :
    Nonempty (page (d₀ + d₁) (d₀ + d₁) G G G 1 p ≃ₗ[R]
      (↥(LinearMap.ker d₀ ⊓ B (m - 2 * p)) ⧸
        ((B (m - 2 * p)).map d₀).comap (LinearMap.ker d₀ ⊓ B (m - 2 * p)).subtype)) := by
  have hBG : B (m - 2 * p) ≤ G p := fun f hf => (hG p f).2 fun x hx => by
    have := (hB _ f).1 hf x hx
    omega
  have hres : ∀ f ∈ G (p + 1), restr R q (m - 2 * p) f = 0 := fun f hf => by
    funext x
    rw [restr_apply]
    split_ifs with hx
    · by_contra hne
      have := (hG _ f).1 hf x hne
      omega
    · rfl
  have hrest : ∀ f ∈ G p, f - restr R q (m - 2 * p) f ∈ G (p + 1) := fun f hf =>
    (hG _ _).2 fun x hx => by
      rw [Pi.sub_apply, restr_apply] at hx
      split_ifs at hx with hxq
      · simp at hx
      · rw [sub_zero] at hx
        have := (hG p f).1 hf x hx
        obtain ⟨k, hk⟩ := hq x
        omega
  have hcomm : ∀ f, restr R q (m - 2 * p) (d₀ f) = d₀ (restr R q (m - 2 * p) f) :=
    restr_map (e := Equiv.refl ℤ) hB hdB (m - 2 * p)
  have hkeep : ∀ f ∈ G (p + 1), d₀ f ∈ G (p + 1) := fun f hf => by
    classical
    rw [← sum_restr q _ (fun x => Finset.mem_image_of_mem q (Finset.mem_univ x)) f, map_sum]
    refine sum_mem fun j _ => (hG _ _).2 fun x hx => ?_
    have hj : ∃ y, f y ≠ 0 ∧ q y = j := by
      by_contra hno
      refine hx ?_
      have h0 : restr R q j f = 0 := funext fun y => by
        rw [restr_apply]
        split_ifs with hy
        · by_contra hne
          exact hno ⟨y, hne, hy⟩
        · rfl
      rw [h0, map_zero]
      rfl
    obtain ⟨y, hy, rfl⟩ := hj
    rw [(hB _ _).1 (hdB _ _ (restr_mem hB _ f)) x hx]
    exact (hG _ f).1 hf y hy
  let ψ : ↥(LinearMap.ker d₀ ⊓ B (m - 2 * p)) →ₗ[R] ↥(cycles (d₀ + d₁) G G 1 p) :=
    Submodule.inclusion fun z hz => mem_cycles.2 ⟨hBG hz.2, by
      rw [LinearMap.add_apply, LinearMap.mem_ker.1 hz.1, zero_add]
      exact hd₁ p z (hBG hz.2)⟩
  refine ⟨(LinearEquiv.ofBijective (Submodule.mapQ _ _ ψ ?_) ⟨?_, ?_⟩).symm⟩
  · rintro z ⟨w, hw, hwz⟩
    change (z : ι → R) ∈ boundaries (d₀ + d₁) (d₀ + d₁) G G G 1 p
    refine mem_boundaries.2 ⟨-d₁ w, w, neg_mem (hd₁ p w (hBG hw)), ?_, ?_, ?_, ?_⟩
    · rw [map_neg]
      refine neg_mem ?_
      rw [LinearMap.add_apply]
      exact add_mem (hkeep _ (hd₁ p w (hBG hw)))
        ((hG _ _).2 fun x hx => by
          have := (hG _ _).1 (hd₁ (p + 1) _ (hd₁ p w (hBG hw))) x hx
          omega)
    · rw [sub_add_cancel]
      exact hBG hw
    · rw [LinearMap.add_apply]
      refine add_mem (hBG (hdB _ w hw)) ((hG _ _).2 fun x hx => ?_)
      have := (hG _ _).1 (hd₁ p w (hBG hw)) x hx
      omega
    · rw [LinearMap.add_apply, hwz]
      simp only [Submodule.subtype_apply]
      abel
  · rw [injective_iff_map_eq_zero]
    intro u hu
    obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective _ u
    rw [Submodule.mkQ_apply, Submodule.mapQ_apply, Submodule.Quotient.mk_eq_zero] at hu
    change (z : ι → R) ∈ boundaries (d₀ + d₁) (d₀ + d₁) G G G 1 p at hu
    obtain ⟨a, b, ha, -, hb, -, hzab⟩ := mem_boundaries.1 hu
    rw [sub_add_cancel] at hb
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    refine ⟨restr R q (m - 2 * p) b, restr_mem hB _ b, ?_⟩
    have h2 := congrArg (restr R q (m - 2 * p)) hzab
    rw [restr_of_mem hB z.2.2, LinearMap.add_apply, map_add, map_add, hres a ha,
      hres _ (hd₁ p b hb), zero_add, add_zero, hcomm] at h2
    exact h2.symm
  · intro u
    obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective _ u
    obtain ⟨hz, hdz⟩ := mem_cycles.1 z.2
    rw [LinearMap.add_apply] at hdz
    have h0 : d₀ (z : ι → R) ∈ G (p + 1) := by
      have := sub_mem hdz (hd₁ p _ hz)
      rwa [add_sub_cancel_right] at this
    refine ⟨Submodule.mkQ _ ⟨restr R q (m - 2 * p) z,
      LinearMap.mem_ker.2 (by rw [← hcomm, hres _ h0]), restr_mem hB _ _⟩, ?_⟩
    rw [Submodule.mkQ_apply, Submodule.mapQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
    change restr R q (m - 2 * p) (z : ι → R) - (z : ι → R) ∈
      boundaries (d₀ + d₁) (d₀ + d₁) G G G 1 p
    have ha : restr R q (m - 2 * p) (z : ι → R) - (z : ι → R) ∈ G (p + 1) := by
      rw [← neg_sub]
      exact neg_mem (hrest _ hz)
    refine mem_boundaries.2 ⟨_, 0, ha, ?_, zero_mem _, by simp, by simp⟩
    rw [LinearMap.add_apply]
    exact add_mem (hkeep _ ha) ((hG _ _).2 fun x hx => by
      have := (hG _ _).1 (hd₁ _ _ ha) x hx
      omega)

include hA hB hG hq hdA hdB hd₁ in
/-- The term `E_1^p` is the direct sum of the homologies of `d₀` in the bidegrees
`(i, m - 2p)`. -/
theorem nonempty_page_one_equiv_bidegrees (p : ℤ) :
    Nonempty (page (d₀ + d₁) (d₀ + d₁) G G G 1 p ≃ₗ[R]
      ⨁ i : ℤ, (↥(LinearMap.ker d₀ ⊓ (A i ⊓ B (m - 2 * p))) ⧸
        ((A (i - 1) ⊓ B (m - 2 * p)).map d₀).comap
          (LinearMap.ker d₀ ⊓ (A i ⊓ B (m - 2 * p))).subtype)) := by
  obtain ⟨e₁⟩ := nonempty_page_one_equiv_piece hB hG hq hdB hd₁ p
  obtain ⟨e₂⟩ := nonempty_kept_equiv_directSum hA hB hdA (m - 2 * p)
  exact ⟨e₁.trans e₂.symm⟩

include hA hB hG hq hdA hdB hd₁ in
/-- **The whole first page** is the direct sum of the homologies of `d₀` in all bidegrees. -/
theorem nonempty_directSum_page_one_equiv :
    Nonempty ((⨁ p : ℤ, page (d₀ + d₁) (d₀ + d₁) G G G 1 p) ≃ₗ[R]
      ⨁ b : ℤ × ℤ, (↥(LinearMap.ker d₀ ⊓ (A b.1 ⊓ B b.2)) ⧸
        ((A (b.1 - 1) ⊓ B b.2).map d₀).comap (LinearMap.ker d₀ ⊓ (A b.1 ⊓ B b.2)).subtype)) := by
  classical
  have hS : ∀ p f, f ∈ B (m - 2 * p) ↔ ∀ x, f x ≠ 0 → (m - q x) / 2 = p := by
    intro p f
    rw [hB]
    refine forall_congr' fun x => imp_congr_right fun _ => ?_
    obtain ⟨k, hk⟩ := hq x
    omega
  have hAB : ∀ (b : ℤ × ℤ) (f : ι → R), f ∈ A b.1 ⊓ B b.2 ↔ ∀ x, f x ≠ 0 → (h x, q x) = b := by
    intro b f
    rw [Submodule.mem_inf, hA, hB]
    exact ⟨fun H x hx => Prod.ext (H.1 x hx) (H.2 x hx),
      fun H => ⟨fun x hx => congrArg Prod.fst (H x hx), fun x hx => congrArg Prod.snd (H x hx)⟩⟩
  let e₁ := DFinsupp.mapRange.linearEquiv fun p =>
    (nonempty_page_one_equiv_piece hB hG hq hdB hd₁ p).some
  let e₂ := piecesEquiv (e := Equiv.refl ℤ) (P := fun p => B (m - 2 * p)) hS
    fun p f hf => hdB _ f hf
  let e₃ := piecesEquiv (deg := fun x => (h x, q x)) (P := fun b : ℤ × ℤ => A b.1 ⊓ B b.2)
    (e := (Equiv.addRight (1 : ℤ)).prodCongr (Equiv.refl ℤ)) hAB
    fun b f hf => ⟨hdA _ f hf.1, hdB _ f hf.2⟩
  refine ⟨e₁.trans (e₂.trans (e₃.symm.trans (DFinsupp.mapRange.linearEquiv fun b => ?_)))⟩
  exact subquotientCongr d₀ rfl rfl

end FilteredComplex
