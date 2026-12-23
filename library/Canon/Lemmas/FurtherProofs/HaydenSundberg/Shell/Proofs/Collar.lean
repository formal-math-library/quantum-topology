/-
Subsets of the four-ball that are products near the sphere.
-/
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Shell.Attach
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Shell.Proofs.Bend

/-!
# Collars

A subset of the ball is collared if it is, up to a homeomorphism that fixes the sphere, a product
in a shell with a cap inside.  Such a set absorbs a further collar, and every surface in the shell
that begins with a product is collared.

## Main definitions and results

* `FurtherProofs.HaydenSundberg.IsCollared K T`: the set `T` is collared and meets the sphere
  in `K`.
* `FurtherProofs.HaydenSundberg.IsCollared.carries`: absorption of a collar.
* `FurtherProofs.HaydenSundberg.isCollared_attach`: surfaces that begin with a product.
-/

open Set Metric Function Topology

noncomputable section

namespace FurtherProofs.HaydenSundberg

private abbrev E4 := EuclideanSpace ℝ (Fin 4)
private abbrev S3 := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
private abbrev B4 := closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1

variable {β γ : S3 ≃ₜ S3} {A : Set (S3 × ℝ)} {K : Set S3} {T T' : Set B4}

theorem Carries.congr (h : Carries β T T') (hβ : ∀ u, β u = γ u) : Carries γ T T' :=
  (Homeomorph.ext hβ : β = γ) ▸ h

/-- The caps may be replaced. -/
theorem Carries.attach_right (h : Carries (Homeomorph.refl S3) T T') (A : Set (S3 × ℝ)) :
    Carries (Homeomorph.refl S3) (HaydenSundberg.attach A T) (HaydenSundberg.attach A T') :=
  h.attach (Homeomorph.refl _) (fun _ => rfl) (fun _ => rfl) fun _ => Iff.rfl

/-- Every homeomorphism of the sphere extends to the ball. -/
theorem exists_carries (β : S3 ≃ₜ S3) (T : Set B4) : ∃ T', Carries β T T' := by
  obtain ⟨R, hR⟩ := exists_rayMap (β.prodCongr (Homeomorph.refl _)) fun _ => Iff.rfl
  refine ⟨R '' T, R, fun u => ?_, fun x => R.injective.mem_set_image.symm⟩
  rw [← rayPoint_one, hR, ← rayPoint_one]
  rfl

/-- The set `T` is a product near the sphere, which it meets in `K`. -/
def IsCollared (K : Set S3) (T : Set B4) : Prop :=
  ∃ T', Carries (Homeomorph.refl S3) (attach (K ×ˢ univ) T') T

/-- Where a collared set meets the sphere. -/
theorem IsCollared.spherePoint_mem (h : IsCollared K T) {u : S3} : spherePoint u ∈ T ↔ u ∈ K := by
  obtain ⟨T', H, hH, hT⟩ := h
  have h1 := hT (spherePoint u)
  rw [hH, spherePoint_mem_attach, mem_prod, and_iff_left (mem_univ _)] at h1
  exact h1.symm

theorem IsCollared.inter_sphere (h : IsCollared K T) :
    Subtype.val '' T ∩ sphere (0 : E4) 1 = Subtype.val '' K := by
  ext x
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, h1⟩
    exact ⟨⟨x, h1⟩, h.spherePoint_mem.1 hx, rfl⟩
  · rintro ⟨u, hu, rfl⟩
    exact ⟨⟨_, h.spherePoint_mem.2 hu, rfl⟩, u.2⟩

/-- **Absorption.**  A further collar does not change a collared set. -/
theorem IsCollared.carries (h : IsCollared K T) :
    Carries (Homeomorph.refl S3) (attach (K ×ˢ univ) T) T := by
  obtain ⟨T', h⟩ := h
  have h1 := carries_attach_stackSet (K ×ˢ univ) (K ×ˢ univ) T'
  rw [show stackSet (K ×ˢ univ) (K ×ˢ univ) = K ×ˢ univ by
    ext ⟨u, t⟩
    simp only [stackSet, mem_union, mem_ofPred_eq, mem_prod, mem_univ, and_true, ← or_and_right]
    exact and_iff_right (le_total t (1 / 2))] at h1
  exact ((h.symm.attach_right _).trans h1.symm).trans h

theorem IsCollared.of_carries (h : IsCollared K T) (hT : Carries β T T') :
    IsCollared (β '' K) T' := by
  obtain ⟨T₀, h⟩ := h
  obtain ⟨T₁, h₁⟩ := exists_carries β T₀
  refine ⟨T₁, Carries.congr ((Carries.symm (h₁.attach (β := β) (A := K ×ˢ univ)
    (A' := (β '' K) ×ˢ univ) (β.prodCongr (Homeomorph.refl _)) (fun _ => rfl) (fun _ => rfl)
    fun p => ?_)).trans (h.trans hT)) fun u => β.apply_symm_apply u⟩
  exact and_congr_left' β.injective.mem_set_image.symm

/-- **Surfaces that begin with a product** are collared, with any cap. -/
theorem isCollared_attach {ε : ℝ} (hε : 0 < ε)
    (h : ∀ u, ∀ t < ε, (u, t) ∈ A ↔ u ∈ K) (T : Set B4) : IsCollared K (attach A T) := by
  obtain ⟨δ, hδ0, hδε, hδ1⟩ : ∃ δ : ℝ, 0 < δ ∧ δ < ε ∧ δ < 1 :=
    ⟨min (ε / 2) (1 / 2), by positivity, (min_le_left _ _).trans_lt (by linarith),
      (min_le_right _ _).trans_lt (by norm_num)⟩
  have hb : IsBend 0 1 δ δ (1 / 2) (1 / 2) :=
    isBend_of_mem_Ioo ⟨hδ0, hδ1⟩ ⟨by norm_num, by norm_num⟩
  let B : Set (S3 × ℝ) := {p | (p.1, bend 0 1 (1 / 2) (1 / 2) δ δ ((1 + p.2) / 2)) ∈ A}
  have h1 : Carries (Homeomorph.refl S3) (attach A T) (attach (stackSet (K ×ˢ univ) B) T) :=
    (Carries.refl T).attach ((Homeomorph.refl S3).prodCongr hb.homeomorph)
      (fun u => Prod.ext rfl hb.homeomorph_zero) (fun u => Prod.ext rfl hb.homeomorph_one)
      fun ⟨u, t⟩ => by
        show (u, (t : ℝ)) ∈ A ↔ bend 0 1 δ δ (1 / 2) (1 / 2) t ≤ 1 / 2 ∧
            (u, 2 * bend 0 1 δ δ (1 / 2) (1 / 2) t) ∈ K ×ˢ univ ∨
          1 / 2 ≤ bend 0 1 δ δ (1 / 2) (1 / 2) t ∧ (u, bend 0 1 (1 / 2) (1 / 2) δ δ
            ((1 + (2 * bend 0 1 δ δ (1 / 2) (1 / 2) t - 1)) / 2)) ∈ A
        rw [mem_prod, and_iff_left (mem_univ _), add_sub_cancel, mul_div_cancel_left₀ _ two_ne_zero,
          hb.bend_bend, hb.le_fst_iff, hb.fst_le_iff]
        constructor
        · intro hu
          rcases le_total (t : ℝ) δ with ht | ht
          exacts [.inl ⟨ht, (h u t (ht.trans_lt hδε)).1 hu⟩, .inr ⟨ht, hu⟩]
        · rintro (⟨ht, hu⟩ | ⟨-, hu⟩)
          exacts [(h u t (ht.trans_lt hδε)).2 hu, hu]
  exact ⟨attach B T, ((carries_attach_stackSet _ _ _).symm.trans h1.symm)⟩

end FurtherProofs.HaydenSundberg
