/-
From the normal form of a homeomorphism of the fibre to a lift along which heights rise.
-/
import Canon.Lemmas.FurtherTheorems.FibredClass.ExtendIsotopy
import Canon.Lemmas.FurtherTheorems.FibredClass.Proofs.BaerBoundary
import Canon.Lemmas.FurtherTheorems.FibredClass.Proofs.CutPieces
import Canon.Lemmas.FurtherTheorems.FibredClass.Proofs.NormalFormClass
import Canon.Lemmas.FurtherTheorems.FibredClass.Proofs.PieceModel
import Canon.Lemmas.Surface.CompletionType

/-!
# A lift along which heights rise

A homeomorphism of a compact surface in normal form permutes the pieces left by its curves.  On each
piece it is isotopic to one whose first return has finite order or stretches a pair of foliations.
If heights on a covering of the surface rise over such pieces under the lifts of the homeomorphism,
then it has an isotopic lift along which heights rise everywhere after a fixed number of steps.

## Main results

* `FurtherTheorems.FibredClass.IsCut.exists_isPieceModel`: the first return to a piece.
* `FurtherTheorems.FibredClass.exists_rising_lift`
-/

open Set Function Topology Surface
open scoped Manifold ContDiff NNReal
open Homeomorph (IsotopicThrough)

namespace FurtherTheorems.FibredClass

/-- The first return to a set that comes back. -/
theorem exists_homeomorph_iterate {S : Type*} [TopologicalSpace S] (p : S ≃ₜ S) {A : Set S} {n : ℕ}
    (h : p^[n] '' A = A) : ∃ g : A ≃ₜ A, ∀ x, (g x : S) = p^[n] x := by
  have hp : ∀ n : ℕ, ⇑(p ^ n) = p^[n] := fun n => by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ, iterate_succ, ← ih]
      rfl
  rw [← hp] at h ⊢
  exact ⟨((p ^ n).image A).trans (.setCongr h), fun x => rfl⟩

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [T2Space S] [CompactSpace S]

/-- **The model of a first return.**  The first return to a piece is isotopic to a homeomorphism of
finite order or to a stretched map with circles of directions at the punctures. -/
theorem IsCut.exists_isPieceModel {g n m : ℕ} {γ : Fin m → ℝ → S} {p : S ≃ₜ S}
    (hred : IsReduced γ p) (o : Manifold.Orientation (𝓡∂ 2) S) (hS : IsOfType S g n 0)
    (hgn : 2 < 2 * g + n) (hp : o.HomeomorphPreserves o p)
    {κ : Fin m → unitInterval × Circle → S} {Q : Piece γ → Set S} {j : S → S}
    (hcut : IsCut γ κ Q j) {σ : Equiv.Perm (Piece γ)} (hσ : ∀ k, (σ k : Set S) = p '' k)
    {p' : S ≃ₜ S} (hj : ∀ k : Piece γ, ∀ x ∈ k.1, p' (j x) = j (p x)) (k : Piece γ)
    (hk : 0 < minimalPeriod σ k) {ρ : Q k ≃ₜ Q k}
    (hρ : ∀ x, (ρ x : S) = p'^[minimalPeriod σ k] x) :
    ∃ r : Q k ≃ₜ Q k, IsotopicThrough ⊤ r ρ ∧
      IsPieceModel ((hcut.mapsTo k).restrict j k.1 (Q k)) r := by
  have hit : ∀ i, (σ^[i] k : Set S) = p^[i] '' k := fun i => by
    induction i with
    | zero => simp
    | succ i ih => rw [iterate_succ_apply', hσ, ih, iterate_succ', image_comp]
  have hret : p^[minimalPeriod σ k] '' k = (k : Set S) := by
    rw [← hit, iterate_minimalPeriod]
  obtain ⟨ψ, hψ⟩ := exists_homeomorph_iterate p hret
  obtain ⟨a, b, T, _, _, _, oT, ι, e, φ, hι, hab, hφ, hirr⟩ :=
    hred.exists_not_isReducibleClass o hS hgn hp k.2 hk (fun i hi hik h => by
      rw [← hit] at h
      exact not_isPeriodicPt_of_pos_of_lt_minimalPeriod hi.ne' hik (Subtype.ext h)) hψ
  obtain ⟨l, c, hc, -⟩ := hcut.exists_completion k
  set J := (hcut.mapsTo k).restrict j k.1 (Q k) with hJ
  have hF : IsCircleCompletion (J ∘ e.symm) c :=
    ⟨hc.interior.comp e.symm.isOpenEmbedding, hc.collar, fun x => by
      rw [e.symm.surjective.range_comp]
      exact hc.mem_range_iff x⟩
  have hjit : ∀ i, ∀ x ∈ k.1, p'^[i] (j x) = j (p^[i] x) := fun i x hx => by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [iterate_succ_apply', iterate_succ_apply', ih]
      exact hj (σ^[i] k) _ (hit i ▸ ⟨x, hx, rfl⟩)
  have : CompactSpace (Q k) := isCompact_iff_compactSpace.1 (hcut.isClosed k).isCompact
  obtain ⟨r, hr, hmodel⟩ := exists_pieceModel hι hab hF hirr (φ := ρ) fun s => by
    obtain ⟨x, rfl⟩ := e.surjective s
    refine Subtype.ext ?_
    rw [hρ, hφ]
    simp only [comp_apply, e.symm_apply_apply]
    exact (hjit _ x x.2).trans (congrArg j (hψ x).symm)
  refine ⟨r, (hF.isOfType hι.isOfType).isotopicThrough_of_homotopic
    (by omega) hr, a, b, T, _, inferInstance, inferInstance, inferInstance, ι, hι, hab,
    hmodel.imp_right ?_⟩
  rintro ⟨d, A, M, ψ', k', c', h1, h2, h3, h4, h5⟩
  exact ⟨d, A, M, ψ', k', c', h1, h2, h3, h4.trans (e.symm.surjective.range_comp J), h5⟩

/-- **From the normal form to a lift that rises.**  Let `P` be an equivariant lift of a
homeomorphism in normal form to a covering of the surface with a height.  If heights rise over the
pieces whenever the first returns have one of the two models, then `P` is isotopic, through
equivariant homeomorphisms, to a lift along which all points are higher after `n` steps. -/
theorem exists_rising_lift (o : Manifold.Orientation (𝓡∂ 2) S) {g n m : ℕ}
    (hS : IsOfType S g n 0) (hgn : 2 < 2 * g + n) {γ : Fin m → ℝ → S} {p : S ≃ₜ S}
    (hred : IsReduced γ p) (hpo : o.HomeomorphPreserves o p) {E Γ : Type*} [TopologicalSpace E]
    [Group Γ] [MulAction Γ E] {q : E → S} (hq : IsQuotientCoveringMap q Γ) {P : E ≃ₜ E}
    (hP : P ∈ equivariantHomeo Γ E)
    (hPq : ∀ x, q (P x) = p (q x)) {h : E → ℝ} (hh : Continuous h) {u : Γ → ℝ}
    (hu : ∀ γ x, h (γ • x) = h x + u γ)
    (hgrow : ∀ (κ : Fin m → unitInterval × Circle → S) (Q : Piece γ → Set S) (j : S → S)
      (hcut : IsCut γ κ Q j) (p' : S ≃ₜ S) (P' : E ≃ₜ E),
      IsotopicThrough (equivariantHomeo Γ E) P P' → (∀ x, q (P' x) = p' (q x)) →
      ∀ (k : Piece γ) (r : Q k ≃ₜ Q k), IsPieceModel ((hcut.mapsTo k).restrict j k.1 (Q k)) r →
        ∀ s : ℕ, 0 < s → (∀ x : Q k, p'^[s] x = r x) →
          ∃ c > 0, ∃ C, ∀ x, q x ∈ Q k → ∀ n : ℕ, h x + c * n ≤ h (P'^[n] x) + C) :
    ∃ P' : E ≃ₜ E, IsotopicThrough (equivariantHomeo Γ E) P P' ∧
      ∃ n : ℕ, ∀ x, h x < h (P'^[n] x) := by
  obtain ⟨ρ, hρ⟩ := hred.exists_perm
  obtain ⟨p', κ, Q, j, τ, σ, _, hpp, hcut, hτ, hlev, hσ, hmaps, hj⟩ :=
    exists_isCut o hred.isCurveSystem p hρ
  have := (𝓡∂ 2).secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 2) S
  obtain ⟨P₂, hP₂, hq₂⟩ := exists_isotopicThrough_lift hq hpp hP hPq
  have himage : ∀ k, p' '' Q k = Q (σ k) := fun k => by
    refine (hmaps k).image_subset.antisymm fun y hy => ?_
    have h1 : p'.symm y ∈ ⋃ k, Q k := by
      rw [hcut.iUnion_eq]
      intro h1
      obtain ⟨i, ⟨s, z⟩, ⟨hs, -⟩, hz⟩ := mem_iUnion.1 h1
      obtain ⟨⟨s', w⟩, ⟨rfl, -⟩, hw⟩ := (hlev i s).subset ⟨_, ⟨(s, z), ⟨rfl, mem_univ _⟩, rfl⟩, rfl⟩
      rw [hz, p'.apply_symm_apply] at hw
      refine (hcut.iUnion_eq ▸ mem_iUnion_of_mem (σ k) hy : y ∈ (⋃ i, κ i '' (Ioo 0 1 ×ˢ univ))ᶜ)
        (mem_iUnion.2 ⟨ρ i, (τ i s, w), ⟨?_, mem_univ _⟩, hw⟩)
      rcases hτ i with h | h <;> rw [h]
      · exact hs
      · exact ⟨unitInterval.pos_iff_ne_zero.2 (by simpa using hs.2.ne),
          unitInterval.lt_one_iff_ne_one.2 (by simpa using hs.1.ne')⟩
    obtain ⟨l, hl⟩ := mem_iUnion.1 h1
    have h2 := hmaps l hl
    rw [p'.apply_symm_apply] at h2
    have h3 : σ l = σ k := by_contra fun hne => disjoint_left.1 (hcut.disjoint hne) h2 hy
    exact ⟨_, σ.injective h3 ▸ hl, p'.apply_symm_apply y⟩
  have hper : ∀ k, 0 < minimalPeriod σ k := fun k =>
    minimalPeriod_pos_of_mem_periodicPts (σ.injective.mem_periodicPts k)
  have hret : ∀ k, p'^[minimalPeriod σ k] '' Q k = Q k := fun k => by
    have h1 : ∀ i, p'^[i] '' Q k = Q (σ^[i] k) := fun i => by
      induction i with
      | zero => simp
      | succ i ih => rw [iterate_succ', image_comp, ih, himage, iterate_succ_apply']
    rw [h1, iterate_minimalPeriod]
  choose G hG using fun k => exists_homeomorph_iterate p' (hret k)
  choose r hr hmodel using fun k =>
    hcut.exists_isPieceModel hred o hS hgn hpo hσ hj k (hper k) (hG k)
  obtain ⟨P₃, hP₃, n, hn⟩ := exists_forall_lt_iterate hcut.isCollarFamily hcut.isClosed
    hcut.disjoint (fun x hx => mem_iUnion.1 (hcut.iUnion_eq ▸ fun h => by
      obtain ⟨j, hj⟩ := mem_iUnion.1 h
      exact hx j hj)) hq hP₂.mem_right hq₂ hmaps hτ hlev
    (fun e he => hcut.isCollarFamily.exists_extension .of_chartedSpace
      (fun i z => TopManifold.boundary_eq_modelBoundary (n := 2) (X := S) ▸
        hcut.notMem_boundary i z) hcut.iUnion_eq he) hG hr hh hu
    fun p'' P'' h1 h2 h3 k h4 => hgrow κ Q j hcut p'' P'' (hP₂.trans h1) h2 k (r k) (hmodel k) _
      (hper k) h4
  exact ⟨P₃, hP₂.trans hP₃, n, hn⟩

end FurtherTheorems.FibredClass
