/-
Split unions of framed links and split unions of links.
-/
import Canon.Bridge.Proofs.Surgery.VectorFramed
import Canon.Knot.SplitUnion
import Canon.Lemmas.Knot.SplitUnionUnique
import Canon.Other.Proofs.Lemmas.Knot.BlowUpDiagram
import Canon.Other.Proofs.Lemmas.Knot.SplitUnion.Basic
import Canon.Other.Proofs.Lemmas.Knot.Tangle.NumberedDiagram

/-!
# Split unions of framed links and split unions of links

The official split union `Knot.Link.IsSplitUnion` is one of oriented links with numbered components.
The proofs use split unions of framed links, `Canon.SpatialFramedLink.IsSplitUnion`, whose
components carry no numbers. A framed link is a split union of two others exactly when, with some
numbering, its link is an official split union of their links and every component has the framing
number that it has in its part.

## Main results

* `Published3.Links.FramedSplitUnion.isSplitUnion_iff_framingNumber`
-/

noncomputable section

open scoped Manifold ContDiff
open Real Set Metric

namespace Published3.Links.FramedSplitUnion

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- Finitely many closed curves in an open half-space lie in a closed ball in this half-space. -/
theorem exists_closedBall_halfSpace {ι : Type*} [Finite ι] {c : ι → ℝ → E}
    (hc : ∀ i, Continuous (c i)) (hp : ∀ i, Function.Periodic (c i) 1) {ε : ℝ} (hε : ε * ε = 1)
    (h : ∀ i t, 0 < ε * c i t 0) :
    ∃ p r, (∀ i t, c i t ∈ closedBall p r) ∧ ∀ x ∈ closedBall p r, 0 < ε * x 0 := by
  have hK : IsCompact (⋃ i, c i '' Icc 0 1) :=
    isCompact_iUnion fun i => isCompact_Icc.image (hc i)
  have hmem : ∀ i t, c i t ∈ ⋃ i, c i '' Icc 0 1 := fun i t => by
    obtain ⟨s, hs, hst⟩ := (hp i).exists_mem_Ico₀ one_pos t
    exact mem_iUnion.2 ⟨i, s, Ico_subset_Icc_self hs, hst.symm⟩
  obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
  obtain ⟨δ, hδ, hδK⟩ : ∃ δ > 0, ∀ x ∈ ⋃ i, c i '' Icc 0 1, δ ≤ ε * x 0 := by
    rcases (⋃ i, c i '' Icc 0 1).eq_empty_or_nonempty with h0 | h0
    · exact ⟨1, one_pos, by simp [h0]⟩
    · obtain ⟨x, hx, hmin⟩ := hK.exists_isMinOn h0
        (f := fun x : E => ε * x 0) (by fun_prop)
      obtain ⟨i, t, -, rfl⟩ := mem_iUnion.1 hx
      exact ⟨_, h i t, fun y hy => hmin hy⟩
  set s := R ^ 2 / δ + δ
  have hs : s * δ = R ^ 2 + δ ^ 2 := by simp only [s]; field_simp
  have hs0 : 0 < s := by positivity
  refine ⟨EuclideanSpace.single 0 (ε * s), s - δ / 2, fun i t => ?_, fun x hx => ?_⟩
  · have hx := hδK _ (hmem i t)
    have hn := hR _ (hmem i t)
    rw [mem_closedBall, dist_eq_norm]
    have h1 := mul_le_mul_of_nonneg_left hx hs0.le
    have h2 := pow_le_pow_left₀ (norm_nonneg _) hn 2
    have h3 : (|ε| * |s|) ^ 2 = s ^ 2 := by rw [← abs_mul, sq_abs]; linear_combination s ^ 2 * hε
    refine abs_le_of_sq_le_sq' ?_ ?_ |>.2
    · rw [norm_sub_sq_real, EuclideanSpace.inner_single_right]
      simp only [conj_trivial, PiLp.norm_single, norm_mul, norm_eq_abs, h3]
      nlinarith
    · nlinarith [div_nonneg (sq_nonneg R) hδ.le]
  · rw [mem_closedBall, dist_eq_norm] at hx
    have h1 := (PiLp.norm_apply_le (p := 2) (x - EuclideanSpace.single 0 (ε * s)) 0).trans hx
    simp only [PiLp.sub_apply, PiLp.single_apply, if_true, norm_eq_abs, abs_le] at h1
    rcases mul_self_eq_one_iff.1 hε with rfl | rfl <;> linarith [h1.1, h1.2]

/-- Isotopic links are carried to each other by an ambient isotopy that keeps the parameters. -/
theorem exists_ambientIsotopy_of_isotopicB {n : ℕ} {L L' : Knot.Link (𝓡 3) E n}
    (h : L.IsotopicB L') : ∃ ψ : Canon.AmbientIsotopy, ∀ i t, ψ.toFun 1 (L i t) = L' i t := by
  obtain ⟨F, hF, h0, h1⟩ := h
  have hF' : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => F p.1 i (2 * π * p.2) := fun i => by
    have h := hF i
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
    exact h.contDiff.comp (contDiff_fst.prodMk (contDiff_const.mul contDiff_snd))
  obtain ⟨ψ, hψ⟩ := Canon.Link.exists_ambientIsotopy_of_family
    (H := fun i u t => F u i (2 * π * t)) hF' (a := 0) (b := 1)
    fun u _ => ⟨(F u).toPeriodOne, Equiv.refl _, fun i => rfl⟩
  simp only [h0, h1] at hψ
  refine ⟨ψ, fun i t => ?_⟩
  have := hψ i (t / (2 * π))
  rwa [mul_div_cancel₀ t (by positivity)] at this

/-- The official link of a framed link of the proofs, with a numbering of its components. -/
abbrev officialLink {n : ℕ} (F : Canon.SpatialFramedLink) (e : Fin n ≃ Fin F.numComponents) :
    Knot.Link (𝓡 3) E n :=
  Knot.Link.ofPeriodOne F.toLink e

/-- An isotopy of framed links is one of the official links, with the numbers carried along. -/
theorem isotopicB_officialLink {n : ℕ} {F G : Canon.SpatialFramedLink}
    {e : Fin F.numComponents ≃ Fin G.numComponents} (h : F.IsIsotopicVia G e)
    (a : Fin n ≃ Fin F.numComponents) :
    (officialLink F a).IsotopicB (officialLink G (a.trans e)) := by
  obtain ⟨ψ, r, H, -⟩ := h
  refine Knot.Link.isotopicB_ofPeriodOne (a.trans e) ψ (fun i => r (a i)) fun i t => ?_
  change ψ.toFun 1 (F.curve (a i) ((2 * π)⁻¹ * (2 * π * t))) = _
  rw [inv_mul_cancel_left₀ (by positivity)]
  exact H _ _

/-- Framed links whose official links are isotopic and whose components have the same framing
numbers are isotopic. -/
theorem isIsotopic_of_isotopicB_officialLink {n : ℕ} {F G : Canon.SpatialFramedLink}
    (a : Fin n ≃ Fin F.numComponents) (b : Fin n ≃ Fin G.numComponents)
    (h : (officialLink F a).IsotopicB (officialLink G b))
    (hn : ∀ i, G.framingNumber (b i) = F.framingNumber (a i)) : F.IsIsotopic G := by
  obtain ⟨ψ, hψ⟩ := exists_ambientIsotopy_of_isotopicB h
  refine ⟨_, Canon.SpatialFramedLink.isIsotopicVia_of_framingNumber_eq (a.symm.trans b) ψ
    (fun _ => .id) (fun i t => ?_) fun i => ?_⟩
  · have := hψ (a.symm i) (2 * π * t)
    rwa [Knot.Link.ofPeriodOne_apply, Knot.Link.ofPeriodOne_apply,
      inv_mul_cancel_left₀ (by positivity), Equiv.apply_symm_apply] at this
  · simpa using hn (a.symm i)

/-- A split union of framed links is, with some numbering, an official split union of the links, and
each component has the framing number that it has in its part. -/
theorem exists_isSplitUnion_officialLink {A B L : Canon.SpatialFramedLink}
    (h : A.IsSplitUnion B L) :
    ∃ e : Fin (A.numComponents + B.numComponents) ≃ Fin L.numComponents,
      (officialLink A (Equiv.refl _)).IsSplitUnion (officialLink B (Equiv.refl _))
        (officialLink L e) ∧
      (∀ i, L.framingNumber (e (Fin.castAdd _ i)) = A.framingNumber i) ∧
      ∀ j, L.framingNumber (e (Fin.natAdd _ j)) = B.framingNumber j := by
  obtain ⟨A', B', hd, ⟨eA, hA⟩, ⟨eB, hB⟩, hA0, hB0, eL, hL⟩ := h
  let e' : Fin (A.numComponents + B.numComponents) ≃ Fin (A'.join B' hd).numComponents :=
    finSumFinEquiv.symm.trans ((eA.sumCongr eB).trans finSumFinEquiv)
  have h1 : ∀ i, e' (Fin.castAdd _ i) = Fin.castAdd _ (eA i) := fun i =>
    congrArg (fun x => finSumFinEquiv (Sum.map eA eB x)) (finSumFinEquiv_symm_apply_castAdd i)
  have h2 : ∀ j, e' (Fin.natAdd _ j) = Fin.natAdd _ (eB j) := fun j =>
    congrArg (fun x => finSumFinEquiv (Sum.map eA eB x)) (finSumFinEquiv_symm_apply_natAdd j)
  have hc1 : ∀ i, (A'.join B' hd).curve (e' (Fin.castAdd _ i)) = A'.curve (eA i) := fun i => by
    rw [h1]; exact A'.join_curve_left hd _
  have hc2 : ∀ j, (A'.join B' hd).curve (e' (Fin.natAdd _ j)) = B'.curve (eB j) := fun j => by
    rw [h2]; exact A'.join_curve_right hd _
  obtain ⟨p, r, hr, hr0⟩ := exists_closedBall_halfSpace (ε := -1)
    (fun i => (A'.smooth i).continuous) A'.periodic (by norm_num) fun i t => by linarith [hA0 i t]
  obtain ⟨q, s, hs, hs0⟩ := exists_closedBall_halfSpace (ε := 1)
    (fun i => (B'.smooth i).continuous) B'.periodic (by norm_num) fun i t => by linarith [hB0 i t]
  have hL' := isotopicB_officialLink hL (e'.trans eL.symm)
  rw [show (e'.trans eL.symm).trans eL = e' by ext; simp] at hL'
  refine ⟨e'.trans eL.symm, ⟨officialLink (A'.join B' hd) e', p, q, r, s, hL', ?_, ⟨?_, ?_⟩, ?_,
    ?_⟩, fun i => ?_, fun j => ?_⟩
  · exact Set.disjoint_left.2 fun x hx hx' => by linarith [hr0 x hx, hs0 x hx']
  · rw [show (officialLink (A'.join B' hd) e').sublink (Fin.castAddEmb B.numComponents) =
      officialLink A' eA from Knot.Link.ext fun i t => congrFun (hc1 i) ((2 * π)⁻¹ * t)]
    exact (isotopicB_officialLink hA (Equiv.refl _)).symm
  · intro i t
    change (A'.join B' hd).curve (e' (Fin.castAdd _ i)) _ ∈ _
    rw [hc1]
    exact hr _ _
  · rw [show (officialLink (A'.join B' hd) e').sublink (Fin.natAddEmb A.numComponents) =
      officialLink B' eB from Knot.Link.ext fun j t => congrFun (hc2 j) ((2 * π)⁻¹ * t)]
    exact (isotopicB_officialLink hB (Equiv.refl _)).symm
  · intro j t
    change (A'.join B' hd).curve (e' (Fin.natAdd _ j)) _ ∈ _
    rw [hc2]
    exact hs _ _
  · rw [← hL.framingNumber_eq, ← hA.framingNumber_eq, Equiv.trans_apply, Equiv.apply_symm_apply, h1]
    exact Canon.SpatialFramedLink.framingNumber_join_left hd _
  · rw [← hL.framingNumber_eq, ← hB.framingNumber_eq, Equiv.trans_apply, Equiv.apply_symm_apply, h2]
    exact Canon.SpatialFramedLink.framingNumber_join_right hd _

/-- **Split unions of framed links.** A framed link `L` is a split union of the framed links `A` and
`B` in the sense of the proofs exactly when its components can be numbered so that the link is an
official split union of the links of `A` and `B` and every component has the framing number that it
has in `A` or in `B`. -/
theorem isSplitUnion_iff_framingNumber (A B L : Canon.SpatialFramedLink) :
    A.IsSplitUnion B L ↔ ∃ e : Fin (A.numComponents + B.numComponents) ≃ Fin L.numComponents,
      (officialLink A (Equiv.refl _)).IsSplitUnion (officialLink B (Equiv.refl _))
        (officialLink L e) ∧
      (∀ i, L.framingNumber (e (Fin.castAdd _ i)) = A.framingNumber i) ∧
      ∀ j, L.framingNumber (e (Fin.natAdd _ j)) = B.framingNumber j := by
  refine ⟨exists_isSplitUnion_officialLink, fun ⟨e, h, hA, hB⟩ => ?_⟩
  obtain ⟨S, hS⟩ := A.exists_isSplitUnion B
  obtain ⟨e', h', hA', hB'⟩ := exists_isSplitUnion_officialLink hS
  obtain ⟨P, p₁, p₂, r₁, r₂, hLP, hd, ⟨hP₁, hPb₁⟩, hP₂, hPb₂⟩ := h
  obtain ⟨Q, q₁, q₂, s₁, s₂, hSQ, hd', ⟨hQ₁, hQb₁⟩, hQ₂, hQb₂⟩ := h'
  have hLS := hLP.trans ((Knot.Link.isotopicB_of_groups_in_disjoint_balls hd hP₁ hPb₁ hP₂ hPb₂ hd'
    hQ₁ hQb₁ hQ₂ hQb₂).trans hSQ.symm)
  refine hS.congr A.isIsotopic_refl B.isIsotopic_refl
    (isIsotopic_of_isotopicB_officialLink e e' hLS fun i => ?_)
  induction i using Fin.addCases with
  | left i => rw [hA, hA']
  | right j => rw [hB, hB']

end Published3.Links.FramedSplitUnion

end
