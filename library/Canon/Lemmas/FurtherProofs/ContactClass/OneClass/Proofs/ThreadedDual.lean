/-
Dual loops of a second open book are threaded through a first one.
-/
import Canon.Lemmas.Knot.CarrierComponents
import Canon.Lemmas.FurtherProofs.ContactClass.Fingers.LegFoot
import Canon.Lemmas.FurtherProofs.ContactClass.OneClass.PageVelocity
import Canon.Lemmas.FurtherProofs.ContactClass.OneClass.Proofs.DualLoops
import Canon.Lemmas.FurtherProofs.ContactClass.OneClass.Proofs.ForwardLoops
import Canon.Lemmas.FurtherProofs.ContactClass.OneClass.Proofs.FreeLeg
import Canon.Lemmas.FurtherProofs.ContactClass.OneClass.Proofs.GenericLoops
import Canon.Lemmas.FurtherProofs.ContactClass.OneClass.Proofs.LoopIsotopy
import Canon.Lemmas.FurtherProofs.ContactClass.OneClass.Proofs.LoopsThreaded
import Canon.Lemmas.FurtherProofs.ContactClass.OneClass.Proofs.MovedStrips
import Canon.Lemmas.FurtherProofs.ContactClass.OneClass.Proofs.Realisation
import Canon.Lemmas.FurtherProofs.ContactClass.Threaded.LoopChange
import Canon.Lemmas.FurtherProofs.ContactClass.TwistArc.CrossStrips

/-!
# Dual loops threaded through another open book

Let two open books support one contact structure.  An isotopy carries loops dual to the strips of
the second one to loops that are threaded through the first one, with a field along them that moves
them forward and turns the pages of the second book.

## Main result

* `FurtherProofs.ContactClass.exists_isThreadedLoops_of_isSupportingOpenBook`.
-/

open Set Filter ContactClass
open Manifold3 FloerTheory.AbsoluteGrading
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {n n' : ℕ} {L : Knot.Link (𝓡 3) M n} {L' : Knot.Link (𝓡 3) M n'} {T : Knot.Tube L}
  {T' : Knot.Tube L'} {π π' : M → ℂ} {δ δ' : ℝ} {w : M}

/-- **Dual loops are threaded through another open book** of the same contact structure. -/
theorem exists_isThreadedLoops_of_isSupportingOpenBook (hsup : IsSupportingOpenBook o α L π)
    {A : Set M} (hA : IsClosed A) (hAP : A ⊆ openPage L π ∪ L.carrier)
    (hAL : (A ∩ L.carrier).Finite) (hwA : w ∈ openPage L π \ A)
    (hconn : IsPreconnected (openPage L π \ A)) (hsup' : IsSupportingOpenBook o α L' π') {d' : ℕ}
    (hd' : 0 < d') {F' : Fin d' → ℝ × ℝ → M} (hB' : IsStripBook o T' π' δ' F')
    (hw' : w ∈ openPage L' π') (hwF' : ∀ i, w ∉ F' i '' (Icc 0 1 ×ˢ Icc (-1) 1)) :
    ∃ (ψ : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M) (g : Fin d' → ℝ → M) (V N : (x : M) → TangentSpace (𝓡 3) x)
      (a b : Fin d' → ℝ) (θ : M → ℝ) (S : Finset ℤ) (c : ℤ → ℝ → M) (τ : ℤ → ℝ),
      Manifold.IsCompactlySupportedIsotopy (𝓡 3) ψ ∧ (∀ t, ψ t w = w) ∧
      IsDualLoops π' L' F' w g ∧ IsTurningField L.carrier π V ∧
      IsThreadedLoops L.carrier π V w (fun i => ψ 1 ∘ g i) a b θ S c τ ∧
      IsForward o L.carrier π (⋃ i, ψ 1 ∘ g i '' Icc 0 1) θ N ∧
      (∀ x ∈ ⋃ i, ψ 1 ∘ g i '' Icc 0 1,
        0 < rate (fun y => -((π' ∘ (ψ 1).symm) y).im) x (N x)) ∧
      ∀ i, Disjoint (ψ 1 ∘ g i '' Icc 0 1) A := by
  have : Nonempty (Fin d') := Fin.pos_iff_nonempty.1 hd'
  obtain ⟨T, H, P, _, _, _, _, _, _, j, d, e, Y, _, _, _, _, B, lam, φ, hpage, hwpage, p, y, v₀, hp,
    hpB, hpy, hy, hfree⟩ := exists_isBookPage_of_notMem hsup.2.1 hsup.1 hA
      (fun h => L.infinite_carrier ⟨0, hsup.1⟩ (hAL.subset fun x hx => ⟨h hx, hx⟩)) hconn hwA
  have : Nonempty P := ⟨p⟩
  -- Legendrian loops for a form adapted to the second book
  obtain ⟨hn', -, α', hα', hα''⟩ := id hsup'
  have hαc : IsContactForm o α' := by
    obtain ⟨-, -, A, -, hA, -, h1⟩ := hα'
    exact h1 ▸ hA 1
  obtain ⟨Q, q, hQ⟩ := hB'.exists_isPageCut
  obtain ⟨g₀, hg₀⟩ := exists_isDualLoops o hB'.isOpenBook hB'.apply_tube hB'.isStripSystem hQ
    (w := w) ⟨hw', fun h => by
      obtain ⟨i, h⟩ := mem_iUnion.1 h
      exact hwF' i h⟩
  obtain ⟨β, g, hβ, hβ', hg, -, hgβ, hβw⟩ := exists_isAdapted_isLegendrianCurve hB'.isOpenBook hαc
    hα'' hB'.preservesOrientation hB'.apply_tube hB'.isStripSystem hg₀
  have hsupβ : IsSupportingOpenBook o β L π :=
    (FloerTheory.ContactIsotopy.isSupportingOpenBook_iff (isContactIsotopic_of_isSupportingOpenBook
      hsup' ⟨hn', hB'.isOpenBook, β,
        isContactIsotopic_of_isAdapted hB'.isOpenBook hβ hβ' hβ hβ', hβ'⟩) L π).1 hsup
  have hwL : w ∉ ⋃ i, range (L i) := hwA.1.2
  -- they are pushed near the page of the first book
  obtain ⟨α₁, C, ψ₁, hα₁, hα₁', hslab, hψ₁, hψ₁w, hψ₁r, hψ₁g, η, hη, hsys⟩ :=
    hpage.exists_isGenericSystem hsupβ hg hgβ hwpage (by
      rwa [← hp, pageCoord_page hpage (hp ▸ hwL)]) one_pos
  -- the angle of the second book increases along the turning field of the first one
  obtain ⟨V, hV, hHV, hVα⟩ := exists_isTurningField_of_isBookPage hpage
  have hinv : ∀ x, (mfderiv (𝓡 3) (𝓡 3) (ψ₁ 1) x).IsInvertible := fun x =>
    ⟨(ψ₁ 1).mfderivToContinuousLinearEquiv (by simp) x, rfl⟩
  let V₀ := VectorField.mpullback (𝓡 3) (𝓡 3) (ψ₁ 1) V
  have hV₀ : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, V₀ x⟩ : TangentBundle (𝓡 3) M) :=
    hV.contMDiff.mpullback_vectorField (ψ₁ 1).contMDiff hinv (by simp)
  have hV₀ψ : ∀ x, mfderiv (𝓡 3) (𝓡 3) (ψ₁ 1) x (V₀ x) = V (ψ₁ 1 x) := fun x =>
    (hinv x).self_apply_inverse _
  have hβV : ∀ x ∈ ⋃ i, g i '' Icc 0 1, 0 < β x ![V₀ x] := fun x hx => by
    obtain ⟨i, u, hu, rfl⟩ := mem_iUnion.1 hx
    obtain ⟨r, hr, h⟩ := hψ₁r (g i u)
    have h1 := hVα α₁ C _ hslab (ψ₁ 1 (g i u)) ⟨(hψ₁g i u hu).1,
      (hψ₁g i u hu).2.trans_le (min_le_right _ _)⟩
    rw [← hV₀ψ, h] at h1
    exact (mul_pos_iff_of_pos_left hr).1 h1
  obtain ⟨ψ₂, hψ₂, hψ₂g, hψ₂V⟩ :=
    hg.exists_isotopy_of_isLegendrianCurve hB'.isOpenBook hβ hβ' hgβ hβw hV₀ hβV
  -- threaded loops; the isotopy `ψ₂` moves the angle of the second book, not the loops
  have hg₁ := hg.mapDiffeo (ψ₁ 1)
  rw [hψ₁w 1] at hg₁
  have hmem : ∀ i, ∀ u ∈ Icc (0 : ℝ) 1, g i u ∈ ⋃ i, g i '' Icc 0 1 := fun i u hu =>
    mem_iUnion.2 ⟨i, u, hu, rfl⟩
  have hψ₂s : ∀ i, ∀ u ∈ Icc (0 : ℝ) 1, (ψ₂ 1).symm (g i u) = g i u := fun i u hu =>
    (ψ₂ 1).toEquiv.symm_apply_eq.2 (hψ₂g 1 _ (hmem i u hu)).symm
  have hf₀ : ∀ x, (ψ₂ 1).symm x ∉ ⋃ i, range (L' i) →
      ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ (fun y => -(π' ((ψ₂ 1).symm y)).im) x := fun x hx =>
    (Complex.imCLM.contDiff.neg.contMDiff (n := ∞)).contMDiffAt.comp x
      ((hB'.isOpenBook.1 _ hx).1.comp x (ψ₂ 1).symm.contMDiff.contMDiffAt)
  have hVw : dC (π' ∘ (ψ₁ 1).symm) w (V w) ≠ 0 := fun h0 => by
    have h1 := mfderiv_comp_apply w (g := π' ∘ (ψ₁ 1).symm) (I'' := 𝓘(ℝ, ℂ))
      (MDifferentiableAt.comp (g := π') (ψ₁ 1 w) (by
        rw [(ψ₁ 1).symm_apply_apply]
        exact (hB'.isOpenBook.1 w hw'.2).1.mdifferentiableAt (by simp))
        ((ψ₁ 1).symm.contMDiff.mdifferentiable (by simp) _))
      ((ψ₁ 1).contMDiff.mdifferentiable (by simp) w) (V₀ w)
    rw [show (π' ∘ (ψ₁ 1).symm) ∘ ψ₁ 1 = π' from
      funext fun y => congrArg π' ((ψ₁ 1).symm_apply_apply y), hV₀ψ, hψ₁w] at h1
    have h2 : w ∈ ⋃ i, g i '' Icc 0 1 := by
      rw [← hg.apply_zero ⟨0, hd'⟩]
      exact mem_iUnion.2 ⟨_, 0, by simp, rfl⟩
    exact (hβV w h2).ne' (hβw (V₀ w) (h1.trans h0))
  obtain ⟨ψ₃, a, b, θ, S, c, τ, N, hψ₃, hψ₃w, hthr, hfor, hfN, hroot, hbind⟩ :=
    exists_isThreadedLoops hpage hg₁ hslab.pos hη (fun i u hu =>
      ⟨(hψ₁g i u hu).1, (hψ₁g i u hu).2.trans_le (min_le_right _ _)⟩) hsys hp hpy hy hA hAL hfree hV
      hHV hVw (f := (fun y => -(π' ((ψ₂ 1).symm y)).im) ∘ (ψ₁ 1).symm) (by
        have h1 : IsOpen {x | (ψ₂ 1).symm ((ψ₁ 1).symm x) ∉ ⋃ i, range (L' i)} :=
          L'.isClosed_carrier.isOpen_compl.preimage
            ((ψ₂ 1).symm.continuous.comp (ψ₁ 1).symm.continuous)
        refine Eventually.mono (h1.mem_nhdsSet.2 fun x hx => ?_) fun x hx =>
          (hf₀ _ hx).comp x (ψ₁ 1).symm.contMDiff.contMDiffAt
        obtain ⟨i, u, hu, rfl⟩ := mem_iUnion.1 hx
        show (ψ₂ 1).symm ((ψ₁ 1).symm (ψ₁ 1 (g i u))) ∉ _
        rw [(ψ₁ 1).symm_apply_apply, hψ₂s i u hu]
        exact (hg.mem_page i u).2) (fun x hx => by
        obtain ⟨i, u, hu, rfl⟩ := mem_iUnion.1 hx
        show 0 < rate _ (ψ₁ 1 (g i u)) (V (ψ₁ 1 (g i u)))
        rw [← hV₀ψ, rate_comp_symm]
        · exact hψ₂V _ (hmem i u hu)
        · exact (hf₀ _ (by
            rw [hψ₂s i u hu]
            exact (hg.mem_page i u).2)).mdifferentiableAt (by simp))
  have hψw : ∀ t, ψ₃ t (ψ₁ t (ψ₂ t w)) = w := fun t => by
    rw [hψ₂g t w (by
      rw [← hg.apply_zero ⟨0, hd'⟩]
      exact hmem _ 0 (by simp)), hψ₁w, hψ₃w]
  have hψg : ∀ i, ∀ u ∈ Icc (0 : ℝ) 1, ψ₃ 1 (ψ₁ 1 (ψ₂ 1 (g i u))) = ψ₃ 1 (ψ₁ 1 (g i u)) :=
    fun i u hu => by rw [hψ₂g 1 _ (hmem i u hu)]
  let ψ : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M := fun t => (ψ₂ t).trans ((ψ₁ t).trans (ψ₃ t))
  have hg₂ := hg.mapDiffeo (ψ 1)
  have hΓ : ⋃ i, ψ 1 ∘ g i '' Icc 0 1 = ⋃ i, (fun u => ψ₃ 1 (ψ₁ 1 (g i u))) '' Icc 0 1 :=
    iUnion_congr fun i => image_congr (hψg i)
  have hthr' : IsThreadedLoops L.carrier π V w (fun i => ψ 1 ∘ g i) a b θ S c τ :=
    hthr.congr hg₂.contMDiff (fun i u _ h0 => hg₂.mfderiv_ne_zero i u (by rw [h0]; rfl)) hψg
  refine ⟨ψ, g, V, N, a, b, θ, S, c, τ, isotopy_trans hψ₂ (isotopy_trans hψ₁ hψ₃), hψw, hg, hV,
    hthr', hΓ ▸ hfor, hΓ ▸ hfN, hthr'.disjoint (fun x hx => ?_) (fun i u hu => ?_)
      fun i u hu hL => ?_⟩
  · exact (hAP hx).symm.imp_right fun h => h.1
  · obtain ⟨h1, h2, h3⟩ := hthr.lt i
    have hu' : u ∈ Icc (0 : ℝ) 1 :=
      hu.elim (fun h => ⟨h.1, by linarith [h.2]⟩) fun h => ⟨by linarith [h.1], h.2⟩
    exact fun hm => hroot i u hu (hψg i u hu' ▸ hm)
  · exact fun hm => hbind i u hu (hψg i u hu ▸ hL) (hψg i u hu ▸ hm)

end FurtherProofs.ContactClass
