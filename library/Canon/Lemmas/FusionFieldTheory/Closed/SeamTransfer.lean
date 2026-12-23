/-
The lower parts of two gluings of diffeomorphic first pieces.
-/
import Canon.Bordism.OfDiffeo
import Canon.Bordism.Reverse
import Canon.Lemmas.CGP.GluingExists.Seam
import Canon.Lemmas.FusionFieldTheory.Closed.CollarStretch
import Canon.Lemmas.FusionFieldTheory.Closed.SeamOrientation

/-!
# Carrying the lower part of a gluing to another

A bordism composed with a diffeomorphism of its outgoing end is diffeomorphic to a representative
of the composite, respecting the collars up to the distance one. So the part of a gluing below
the height seven eighths goes to that of a gluing of the representative, preserving orientation,
and moves the band of the seam along the diffeomorphism.

## Main results

* `FusionFieldTheory.exists_diffeomorph_of_comp_ofDiffeo`: the diffeomorphism of the pieces.
* `FusionFieldTheory.exists_seamTransfer`: the map of the lower parts.
-/

open Set Function BordismB Manifold CategoryTheory Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace FusionFieldTheory

variable {M M' N N' P P' : ClosedOrientedManifold 2} {W : BordismB M N} {W' : BordismB M N'}
  {φ : N.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ N'.carrier}

/-- A representative of a class composed with the class of a diffeomorphism is diffeomorphic to
one of the class, along the diffeomorphism on the outgoing collars up to one. -/
theorem exists_diffeomorph_of_comp_ofDiffeo (hφ : N.orientation.Preserves N'.orientation φ)
    (h : (Hom.mk W : M ⟶ N) ≫ (ClosedOrientedManifold.isoOfDiffeo φ hφ).hom = Hom.mk W') :
    ∃ ψ : W.carrier ≃ₘ^∞⟮𝓡∂ 3, 𝓡∂ 3⟯ W'.carrier,
      W.orientation.Preserves W'.orientation ψ ∧
        ∀ p : EuclideanHalfSpace 1 × N.carrier, halfLineCoord p.1 ≤ 1 →
          ψ (W.outCollar p) = W'.outCollar (p.1, φ p.2) := by
  have e : (Hom.mk W).comp (Hom.mk (ofDiffeo φ hφ)) = Hom.mk (W.relabelOut φ hφ) :=
    Hom.mk_comp_mk_ofDiffeo φ hφ W
  obtain ⟨ψ, hψ, hc⟩ := exists_diffeomorph_outCollar (Hom.mk_eq_mk_iff.1 (e.symm.trans h))
  refine ⟨ψ, hψ, fun p hp => ?_⟩
  have := hc (p.1, φ p.2) hp
  rwa [show (W.relabelOut φ hφ).outCollar (p.1, φ p.2) = W.outCollar p from
    congrArg (fun y => W.outCollar (p.1, y)) (φ.symm_apply_apply p.2)] at this

variable {W : BordismB M N} {W₂ : BordismB N P} {A : BordismB M P}
  {a₁ : W.carrier → A.carrier} {a₂ : W₂.carrier → A.carrier}
  {W' : BordismB M' N'} {W₂' : BordismB N' P'} {A' : BordismB M' P'}
  {a₁' : W'.carrier → A'.carrier} {a₂' : W₂'.carrier → A'.carrier}
  {f : A.carrier → ℝ} {f' : A'.carrier → ℝ}

/-- **The lower part of a gluing carried along a diffeomorphism of the first pieces.** -/
theorem exists_seamTransfer (hA : IsGluing W W₂ A a₁ a₂) (hA' : IsGluing W' W₂' A' a₁' a₂')
    (hne : Nonempty A.carrier → Nonempty A'.carrier)
    (hφ : N.orientation.Preserves N'.orientation φ)
    (ψ : W.carrier ≃ₘ^∞⟮𝓡∂ 3, 𝓡∂ 3⟯ W'.carrier) (hψ : W.orientation.Preserves W'.orientation ψ)
    (hcol : ∀ p : EuclideanHalfSpace 1 × N.carrier, halfLineCoord p.1 ≤ 1 →
      ψ (W.outCollar p) = W'.outCollar (p.1, φ p.2))
    (hf₁ : range a₁ = {x | f x ≤ 0})
    (hfb : ∀ p : ℝ × N.carrier, |p.1| ≤ 1 → f (bicollar W W₂ a₁ a₂ p) = p.1)
    (hfo : ∀ x, |f x| < 1 → ∃ p : ℝ × N.carrier, |p.1| < 1 ∧ bicollar W W₂ a₁ a₂ p = x)
    (hg₁ : range a₁' = {x | f' x ≤ 0})
    (hgb : ∀ p : ℝ × N'.carrier, |p.1| ≤ 1 → f' (bicollar W' W₂' a₁' a₂' p) = p.1)
    (hgo : ∀ x, |f' x| < 1 → ∃ p : ℝ × N'.carrier, |p.1| < 1 ∧ bicollar W' W₂' a₁' a₂' p = x) :
    ∃ T : A.carrier → A'.carrier,
      (∀ x, f x < 7 / 8 → IsLocalDiffeomorphAt (𝓡∂ 3) (𝓡∂ 3) ∞ T x ∧
        A.orientation.PreservesAt A'.orientation T x) ∧
      InjOn T {x | f x < 7 / 8} ∧
      (∀ z, f' z < 7 / 8 → ∃ x, f x < 7 / 8 ∧ T x = z) ∧
      (∀ p : ℝ × N.carrier, -1 ≤ p.1 →
        T (bicollar W W₂ a₁ a₂ p) = bicollar W' W₂' a₁' a₂' (p.1, φ p.2)) ∧
      (∀ x, |f x| < 7 / 8 → f' (T x) = f x) ∧ ∀ x, f x ≤ -1 → f' (T x) ≤ -1 := by
  classical
  set β := bicollar W W₂ a₁ a₂ with hβ
  set β' := bicollar W' W₂' a₁' a₂' with hβ'
  let T : A.carrier → A'.carrier := fun x =>
    if hx : ∃ w, a₁ w = x then a₁' (ψ hx.choose)
    else if hx' : ∃ p, β p = x then β' (hx'.choose.1, φ hx'.choose.2)
    else (hne ⟨x⟩).some
  have hT₁ : ∀ w, T (a₁ w) = a₁' (ψ w) := fun w => by
    have hx : ∃ w', a₁ w' = a₁ w := ⟨w, rfl⟩
    simp only [T, dif_pos hx, hA.injective_left hx.choose_spec]
  have hTβ : ∀ p : ℝ × N.carrier, -1 ≤ p.1 → T (β p) = β' (p.1, φ p.2) := by
    rintro ⟨s, y⟩ hs
    rcases le_or_gt s 0 with hs0 | hs0
    · rw [hβ, hβ', BordismB.bicollar_of_nonpos hs0, BordismB.bicollar_of_nonpos hs0, hT₁,
        hcol _ (by rw [halfLineCoord_mk_of_nonneg (by linarith)]; linarith)]
    · have hno : ¬∃ w, a₁ w = β (s, y) := fun hx =>
        not_le.2 hs0 ((hA.bicollar_mem_range_left_iff (s, y)).1 hx)
      have hx' : ∃ p, β p = β (s, y) := ⟨_, rfl⟩
      simp only [T, dif_neg hno, dif_pos hx', hA.injective_bicollar hx'.choose_spec]
  -- the points below seven eighths
  have hlow : ∀ {x}, f x < 7 / 8 → x ∈ range a₁ ∨
      ∃ p : ℝ × N.carrier, (0 < p.1 ∧ p.1 < 7 / 8) ∧ β p = x := fun {x} hx => by
    rcases le_or_gt (f x) 0 with hle | hlt
    · exact Or.inl (hf₁.superset hle)
    · obtain ⟨p, hp, rfl⟩ := hfo x (abs_lt.2 ⟨by linarith, by linarith⟩)
      rw [hfb p hp.le] at hlt hx
      exact Or.inr ⟨p, ⟨hlt, hx⟩, rfl⟩
  have hlow' : ∀ {z}, f' z < 7 / 8 → z ∈ range a₁' ∨
      ∃ p : ℝ × N'.carrier, (0 < p.1 ∧ p.1 < 7 / 8) ∧ β' p = z := fun {z} hz => by
    rcases le_or_gt (f' z) 0 with hle | hlt
    · exact Or.inl (hg₁.superset hle)
    · obtain ⟨p, hp, rfl⟩ := hgo z (abs_lt.2 ⟨by linarith, by linarith⟩)
      rw [hgb p hp.le] at hlt hz
      exact Or.inr ⟨p, ⟨hlt, hz⟩, rfl⟩
  have hband : ∀ p : ℝ × N.carrier, -1 < p.1 →
      IsLocalDiffeomorphAt (𝓡∂ 3) (𝓡∂ 3) ∞ T (β p) ∧
        A.orientation.PreservesAt A'.orientation T (β p) := fun p hp => by
    let φ' : (ℝ × N.carrier) ≃ₘ^∞⟮𝓘(ℝ, ℝ).prod (𝓡 2), 𝓘(ℝ, ℝ).prod (𝓡 2)⟯ (ℝ × N'.carrier) :=
      (Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).prodCongr φ
    have hc : T ∘ β =ᶠ[𝓝 p] β' ∘ φ' := by
      filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds hp] with q hq
      exact hTβ q (le_of_lt hq)
    have hd' : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ 3) ∞ (β' ∘ φ') p :=
      (φ'.isLocalDiffeomorph p).comp (𝓡∂ 3) A'.carrier (hA'.isLocalDiffeomorph_bicollar (φ' p))
    have hTd : IsLocalDiffeomorphAt (𝓡∂ 3) (𝓡∂ 3) ∞ T (β p) :=
      Manifold.isLocalDiffeomorphAt_of_comp_right (hA.isLocalDiffeomorph_bicollar p)
        (Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq hd' hc.symm)
    have hφ' : (upwardLine.prod N.orientation).PreservesAt
        (upwardLine.prod N'.orientation) φ' p := by
      exact Manifold.Orientation.preserves_iff_forall_preservesAt.1
        (Manifold.Orientation.Preserves.prodMap (f := id)
          (Manifold.Orientation.preserves_iff_forall_preservesAt.2 upwardLine.preservesAt_id) hφ
          mdifferentiable_id (φ.mdifferentiable (by simp))) p
    refine ⟨hTd, Manifold.Orientation.PreservesAt.of_comp_right
      (Manifold.Orientation.preserves_iff_forall_preservesAt.1 (preserves_bicollar hA) p)
      ?_ (hTd.mdifferentiableAt (by simp))
      ((hA.isLocalDiffeomorph_bicollar p).mdifferentiableAt (by simp))⟩
    exact (Manifold.Orientation.PreservesAt.comp
      (Manifold.Orientation.preserves_iff_forall_preservesAt.1 (preserves_bicollar hA') (φ' p))
      hφ' ((hA'.isLocalDiffeomorph_bicollar _).mdifferentiableAt (by simp))
      (φ'.mdifferentiable (by simp) p)).congr_of_eventuallyEq hc.symm
  refine ⟨T, fun x hx => ?_, fun x hx x' hx' he => ?_, fun z hz => ?_, hTβ, fun x hx => ?_,
    fun x hx => ?_⟩
  · rcases hlow hx with ⟨w, rfl⟩ | ⟨p, hp, rfl⟩
    · by_cases hw : w ∈ W.outCollar '' {p | p.1.1 0 = 0}
      · obtain ⟨y, rfl⟩ := (IsGluing.mem_outSeam_iff W w).1 hw
        rw [← hA.bicollar_zero y]
        exact hband (0, y) (by norm_num)
      · have hw' : ψ w ∉ W'.outCollar '' {p | p.1.1 0 = 0} := by
          rintro ⟨q, hq, hqe⟩
          refine hw ⟨(q.1, φ.symm q.2), hq, ψ.injective ?_⟩
          change ψ _ = ψ w
          rw [hcol (q.1, φ.symm q.2) (le_of_eq_of_le hq zero_le_one), φ.apply_symm_apply]
          exact hqe
        have hc : T ∘ a₁ = a₁' ∘ ψ := funext hT₁
        have hd' : IsLocalDiffeomorphAt (𝓡∂ 3) (𝓡∂ 3) ∞ (a₁' ∘ ψ) w :=
          (ψ.isLocalDiffeomorph w).comp (𝓡∂ 3) A'.carrier (hA'.isLocalDiffeomorphAt_left _ hw')
        have hd : IsLocalDiffeomorphAt (𝓡∂ 3) (𝓡∂ 3) ∞ T (a₁ w) :=
          Manifold.isLocalDiffeomorphAt_of_comp_right (hA.isLocalDiffeomorphAt_left w hw)
            (hc ▸ hd')
        refine ⟨hd, Manifold.Orientation.PreservesAt.of_comp_right (hA.preservesAt_left w hw) ?_
          (hd.mdifferentiableAt (by simp))
          ((hA.isLocalDiffeomorphAt_left w hw).mdifferentiableAt (by simp))⟩
        rw [hc]
        exact Manifold.Orientation.PreservesAt.comp (hA'.preservesAt_left _ hw') (hψ w)
          ((hA'.isLocalDiffeomorphAt_left _ hw').mdifferentiableAt (by simp))
          (ψ.mdifferentiable (by simp) w)
    · exact hband p (by linarith [hp.1])
  · rcases hlow hx with ⟨w, rfl⟩ | ⟨p, hp, rfl⟩ <;> rcases hlow hx' with ⟨w', rfl⟩ | ⟨q, hq, rfl⟩
    · rw [hT₁, hT₁] at he
      exact congrArg a₁ (ψ.injective (hA'.injective_left he))
    · rw [hT₁, hTβ q (by linarith [hq.1])] at he
      exact absurd ((hA'.bicollar_mem_range_left_iff (q.1, φ q.2)).1 ⟨_, he⟩) (not_le.2 hq.1)
    · rw [hT₁, hTβ p (by linarith [hp.1])] at he
      exact absurd ((hA'.bicollar_mem_range_left_iff (p.1, φ p.2)).1 ⟨_, he.symm⟩) (not_le.2 hp.1)
    · rw [hTβ p (by linarith [hp.1]), hTβ q (by linarith [hq.1])] at he
      have := hA'.injective_bicollar he
      rw [Prod.mk.injEq] at this
      rw [Prod.ext this.1 (φ.injective this.2)]
  · rcases hlow' hz with ⟨w', rfl⟩ | ⟨p, hp, rfl⟩
    · refine ⟨a₁ (ψ.symm w'), ?_, by rw [hT₁, ψ.apply_symm_apply]⟩
      exact lt_of_le_of_lt (hf₁.subset (mem_range_self (ψ.symm w'))) (by norm_num)
    · refine ⟨β (p.1, φ.symm p.2), ?_, ?_⟩
      · rw [hfb (p.1, φ.symm p.2) (abs_le.2 ⟨by linarith [hp.1], by linarith [hp.2]⟩)]
        exact hp.2
      · rw [hTβ _ (show (-1 : ℝ) ≤ p.1 by linarith [hp.1]), φ.apply_symm_apply]
  · obtain ⟨p, hp, rfl⟩ := hfo x (hx.trans (by norm_num))
    rw [hTβ p (abs_le.1 hp.le).1, hgb (p.1, φ p.2) hp.le, hfb p hp.le]
  · obtain ⟨w, rfl⟩ := hf₁.superset (show f x ≤ 0 by linarith)
    rw [hT₁]
    by_contra hlt
    have h0 : f' (a₁' (ψ w)) ≤ 0 := hg₁.subset (mem_range_self (ψ w))
    obtain ⟨q, hq, hqe⟩ := hgo (a₁' (ψ w)) (abs_lt.2 ⟨not_le.1 hlt, by linarith⟩)
    rw [← hqe, hgb q hq.le] at h0
    have he : T (β (q.1, φ.symm q.2)) = a₁' (ψ w) := by
      rw [hTβ (q.1, φ.symm q.2) (abs_le.1 hq.le).1, φ.apply_symm_apply]
      exact hqe
    have hw : β (q.1, φ.symm q.2) = a₁ w := by
      obtain ⟨v, hv⟩ := (hA.bicollar_mem_range_left_iff (q.1, φ.symm q.2)).2 h0
      change a₁ v = β (q.1, φ.symm q.2) at hv
      rw [← hv] at he ⊢
      rw [hT₁] at he
      exact congrArg a₁ (ψ.injective (hA'.injective_left he))
    rw [← hw, hfb (q.1, φ.symm q.2) hq.le] at hx
    exact absurd hx (not_le.2 (abs_lt.1 hq).1)

end FusionFieldTheory
