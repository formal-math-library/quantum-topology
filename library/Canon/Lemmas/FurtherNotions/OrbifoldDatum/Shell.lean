import Canon.DefectTQFT.TrivialRT.PointStates
import Canon.Lemmas.FurtherNotions.OrbifoldDatum.Collar
import Canon.Lemmas.FieldTheoryResults.RTDefect.PrismCollar

/-!
# A shell is a collar of both its ends

## Main results

* `FurtherNotions.OrbifoldDatum.isCollar_of_isShell`.
-/

open Finset DefectTQFT DefectTQFT.StratifiedComplex DefectTQFT.Prebordism FurtherTheory.RTDefect
  FieldTheoryResults.RTDefect

noncomputable section

universe u

namespace FurtherNotions.OrbifoldDatum

/-- The simplex of a point with coordinates carried along. -/
theorem support_eq_image {n c d : ℕ} {L : Fin (n + 1) → Type u} {K : StratifiedComplex L c}
    {M : StratifiedComplex L d} {f : ℕ → ℕ} (hf : Set.InjOn f M.vertices) {a : K.Space}
    {y : M.Space} (h : a.1 = markPoint f M.vertexFinset y.1) :
    K.support a.1 = (M.support y.1).image f := by
  ext p
  rw [← K.ne_zero_iff_mem_support, h]
  refine ⟨fun hp => ?_, fun hp => ?_⟩
  · by_cases hV : p ∈ M.vertexFinset.image f
    · obtain ⟨v, hv, rfl⟩ := mem_image.1 hV
      rw [markPoint_apply hf hv] at hp
      exact mem_image_of_mem f ((M.ne_zero_iff_mem_support y v).1 hp)
    · exact absurd (markPoint_eq_zero hV _) hp
  · obtain ⟨v, hv, rfl⟩ := mem_image.1 hp
    rw [markPoint_apply hf (mem_filter.1 hv).1]
    exact (M.ne_zero_iff_mem_support y v).2 hv

variable {D : DefectData.{u} 3} {S' S : DefectObj D} {W : DefectBordism S' S}

/-- A bordism that is a prism on one of its ends is a collar of the other object there. -/
theorem isCollar_of_isAlong {R : DefectObj D} {m : ℕ → ℕ} (hm : Marks R.complex W.complex m)
    (g : Iso R.complex S.complex) (Φ : Iso W.complex (prism S.complex)) {m' : ℕ → ℕ}
    (hΦ : IsAlong Φ m m' g.toHomeomorph) {τ : Set.Icc (0 : ℝ) 2}
    (hτ : ∀ z, ((prismSpace S.complex).symm (z, τ)).1 = markPoint m' S.complex.vertexFinset z.1) :
    IsCollar W.complex R.complex m := by
  let H := Φ.toHomeomorph.trans (prismSpace S.complex)
  refine ⟨H.trans (g.toHomeomorph.symm.prodCongr (Homeomorph.refl _)), τ, fun z => ?_, fun y => ?_⟩
  · have h1 := labelAt_prismSpace_symm (H z)
    have h2 : (prismSpace S.complex).symm (H z) = Φ.toHomeomorph z :=
      (prismSpace S.complex).symm_apply_apply _
    rw [h2, Φ.labelAt_eq] at h1
    exact ((g.symm.labelAt_eq _).trans h1.symm)
  · obtain ⟨a, ha⟩ := hm.exists_point y
    refine (congrArg W.complex.support (congrArg Subtype.val (?_ : _ = a))).trans
      (support_eq_image hm.injOn ha)
    have h1 : H a = (g.toHomeomorph y, τ) := by
      refine (congrArg _ (Subtype.ext ((hΦ y a ha).trans (hτ _).symm))).trans
        ((prismSpace S.complex).apply_symm_apply _)
    refine (Homeomorph.symm_apply_eq _).2 (Eq.symm ?_)
    change (g.toHomeomorph.symm (H a).1, (H a).2) = _
    rw [h1, g.toHomeomorph.symm_apply_apply]

/-- **A shell is a collar of both its ends.** -/
theorem isCollar_of_isShell (hW : IsShell W) : IsCollar W.complex S'.complex W.inMap ∧
    IsCollar W.complex S.complex W.outMap := by
  obtain ⟨e, Φ, hi, ho⟩ := hW
  have h := isProduct_prism (M := S.complex) two_pos
  have hz (q : S.complex.Space × Set.Icc (0 : ℝ) 2) :
      evalAt (prism S.complex) (prismPlace 0 2) ((prismSpace S.complex).symm q) =
        (q.1.1, (q.2 : ℝ)) := by
    have h := (prismSpace S.complex).apply_symm_apply q
    exact Prod.ext (congrArg (fun p : S.complex.Space × Set.Icc (0 : ℝ) 2 => p.1.1) h)
      (congrArg (fun p : S.complex.Space × Set.Icc (0 : ℝ) 2 => (p.2 : ℝ)) h)
  refine ⟨isCollar_of_isAlong (τ := ⟨0, by norm_num⟩) ⟨W.injOn_in, fun s hs => ?_⟩ e Φ hi
    fun z => funext fun p => ?_, isCollar_of_isAlong (τ := ⟨2, by norm_num⟩)
      ⟨W.injOn_out, fun s hs => ?_⟩ (.refl _) Φ ho fun z => funext fun p => ?_⟩
  · rw [mem_faces, W.label_in s hs]
    exact hs
  · rw [IsProduct.apply_of_snd_eq h.left_apply h.exists_left h.left_side _ (by rw [hz]) p, hz]
    rfl
  · rw [mem_faces, W.label_out s hs]
    exact hs
  · rw [IsProduct.apply_of_snd_eq h.right_apply h.exists_right h.right_side _ (by rw [hz]) p, hz]
    rfl

end FurtherNotions.OrbifoldDatum
