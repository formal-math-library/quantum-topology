/-
Closures of larger genus on one manifold with parallel copies of the surface.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.CopiesDual
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Floors
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.HeightDual
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Spiral
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Proofs.ClosureBand

/-!
# Multiples of the surface of a closure

A closure is cut along its surface and glued again so that a band of the bottom matches its copy at
the top.  The result is cut along several parallel copies of the surface as well.  Joined in a
spiral round a torus, the copies are one surface, and cut along it the manifold is a closure of
larger genus, cut and glued again.

## Main result

* `InstantonKnot.exists_isReglued_multiple`
-/

open Set Topology Function
open scoped Manifold ContDiff
open Sutured (SuturedManifold)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {M Y Y' Z S S' : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] {oY : Manifold.Orientation (𝓡 3) Y}
  [TopologicalSpace Y'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y'] [IsManifold (𝓡 3) ∞ Y']
  [T2Space Y'] {oY' : Manifold.Orientation (𝓡 3) Y'} [TopologicalSpace Z] [T2Space Z]
  [TopologicalSpace S] [CompactSpace S] [T2Space S]
  [TopologicalSpace S'] [CompactSpace S'] [ConnectedSpace S']
  {f : M → ℝ} {g : ℝ → ℝ} {m : ℕ}

/-- **Several copies of the surface of a closure** make up the surface of a closure of larger
genus. -/
theorem exists_isReglued_multiple (h : IsHeight γ f g) (hg : ∀ t ∈ Icc (-1 : ℝ) 1, g t = t)
    (hf : ∀ x, f x ≤ 1) (i : Fin γ.numAnnuli) (C : γ.Closure oY) {u : S × ℝ → Y}
    (hu : IsSplit (piecesHeight f g) (pieces C (.refl C.T)) u) {j j' : C.T → S}
    {κ κ' : Fin γ.numAnnuli → Circle × ℝ → S} (hF : HasFaces C u j j' κ κ')
    {b : Circle × ℝ → S} (hb : IsOpenEmbedding b)
    (hbj : range b ⊆ j '' (TopManifold.boundary 2 C.T)ᶜ) {v : S × ℝ → Z} {φ : S ≃ₜ S} {Ψ : Y ≃ Z}
    (hr : IsReglued u v φ Ψ) (hφ : ∀ y, j y ∈ range b → φ (j' y) = j y) (hm : 0 < m)
    (C' : γ.Closure oY') {u' : S' × ℝ → Y'} (hu' : IsOpenEmbedding u') (hd' : IsDual C'.dual u')
    (τ : stairs (m + 1) b (range j) ≃ₜ C'.T)
    (hτ : ∀ i z q, q.1 = (j (C.edge i z), 1) → τ q = C'.edge i z) :
    ∃ (w : (Circle × Circle) × ℝ → Z) (v' : S' × ℝ → Z) (φ' : S' ≃ₜ S') (Ψ' : Y' ≃ Z)
      (θ θ' : C(Z, Circle)), IsOpenEmbedding w ∧ IsReglued u' v' φ' Ψ' ∧
        IsDual (fun z => (θ z : ℂ)) v ∧ IsDual (fun z => (θ' z : ℂ)) v' ∧
        (∀ z, θ z ^ (m + 1) = wind w z * θ' z) ∧ (∀ p, wind w (v (p, 0)) = wind b p) ∧
        ∀ x, f x ≠ -1 → Ψ' (C'.inclM x) =
          copies (piecesHeight f g) (pieces C (.refl C.T)) u v φ Ψ m (.inl (.inl x)) := by
  have : CompactSpace C.T := C.isOfType.compactSpace
  have hk := m.succ_pos
  have he := continuous_piecesHeight (T := C.T) h
  have hq := isFolding_pieces h C (.refl C.T)
  have hbe : ∀ i z, j (C.edge i z) ∉ range b := fun i z hz => by
    obtain ⟨y, hy, hyz⟩ := hbj hz
    exact hy (hF.isEmbedding_top.injective hyz ▸ C.boundary_eq ▸
      mem_iUnion_of_mem i (mem_range_self z))
  have hbA : range b ⊆ range j := hbj.trans (image_subset_range _ _)
  -- the gluing along the annuli
  let E : M → Icc (-1 : ℝ) 1 × C.T → Prop := fun x p =>
    ∃ i z, p.2 = C.edge i z ∧ x = γ.collar i (z, (p.1 : ℝ))
  have hE : ∀ y y', piecesHeight f g y = piecesHeight f g y' →
      (pieces C (.refl C.T) y = pieces C (.refl C.T) y' ↔ GluedBy E y y') := fun y y' hy => by
    rw [pieces_eq_iff h C (.refl C.T) hy]
    rcases y with x | p <;> rcases y' with x' | p' <;> rfl
  have hst := hu.isStack he hq hE hr hm hg hF.isEmbedding_top.continuous
    hF.isEmbedding_top.injective (fun y => (hF.apply_top y).symm)
    (fun y => (hF.apply_bottom y).symm) hφ fun x p ⟨i, z, hp, _⟩ => hp ▸ hbe i z
  obtain ⟨w, hw⟩ := hst.exists_isTorusRound hk hb hbA hg
  obtain ⟨r', hr'⟩ := hst.exists_isSpiral w hb.injective
  have hfold := hr'.isFolding hst hw hk hb hbA hg
  -- the closure of larger genus is glued at the same places
  have hQ := isFolding_pieces h C' τ
  have key : ∀ x (t : Icc (-1 : ℝ) 1) q, (∃ i z, τ q = C'.edge i z ∧ x = γ.collar i (z, (t : ℝ))) ↔
      ∃ p, floors j m p = q.1 ∧ ∃ y, p = .inl y ∧ E x (t, y) := fun x t q => by
    constructor
    · rintro ⟨i, z, h1, h2⟩
      let q' : stairs (m + 1) b (range j) := ⟨(j (C.edge i z), 1),
        (one_pow _).trans (wind_of_notMem (hbe i z)).symm, .inl (mem_range_self _)⟩
      obtain rfl : q = q' := τ.injective (h1.trans (hτ i z q' rfl).symm)
      exact ⟨.inl (C.edge i z), rfl, _, rfl, i, z, rfl, h2⟩
    · rintro ⟨_, h1, y, rfl, i, z, rfl, h2⟩
      exact ⟨i, z, hτ i z q h1.symm, h2⟩
  have hQr : ∀ y y', piecesHeight f g y = piecesHeight f g y' →
      (pieces C' τ y = pieces C' τ y' ↔ r' y = r' y') := fun y y' hy => by
    rw [pieces_eq_iff h C' τ hy, hr'.apply_eq_iff hst hw hk hg hy]
    rcases y with x | ⟨t, q⟩ <;> rcases y' with x' | ⟨t', q'⟩
    exacts [Iff.rfl, key x t' q', key x' t q, Iff.rfl]
  obtain ⟨hneg, hpos⟩ := eventually_sides h i C' τ hu' hd'
  have hu0 : range (fun p => u' (p, 0)) = pieces C' τ '' {x | piecesHeight f g x = 1} :=
    hd'.range_eq_surface.trans (image_pieces_top h C' τ).symm
  have he' := continuous_piecesHeight (T := stairs (m + 1) b (range j)) h
  have hlt : ∀ {T : Type} (x : M ⊕ Icc (-1 : ℝ) 1 × T), piecesHeight f g x ∈ Icc (-1 : ℝ) 1 := by
    rintro T (x | ⟨t, q⟩)
    exacts [⟨h.neg_one_le x, hf x⟩, (hg t t.2).symm.subst (motive := (· ∈ Icc (-1 : ℝ) 1)) t.2]
  have : CompactSpace (stairs (m + 1) b (range j)) :=
    have := C'.isOfType.compactSpace
    τ.symm.compactSpace
  obtain ⟨v', φ', Ψ', hR, hΨ'⟩ := hQ.exists_isReglued he' hfold hQr hu' hu0 hneg hpos
  obtain ⟨θ', hθ', hθe'⟩ := hQ.exists_isDual he' hlt hfold hR hΨ' hu0 hneg hpos
  obtain ⟨θ, hθ, hθe⟩ := hu.exists_isDual he hq hr hm hlt
  refine ⟨w, v', φ', Ψ', θ, θ', hw.isOpenEmbedding, hR, hθ, hθ', fun z => ?_, fun p => ?_,
    fun x hx => ?_⟩
  · obtain ⟨y, rfl⟩ := hst.isFolding.surjective z
    obtain ⟨y', hy⟩ := hfold.surjective ((copies _ _ u v φ Ψ m ∘ regroup) y)
    have h1 := hr'.exp_height hst hw hk hb.injective hg hy.symm
    rw [← hθe', hy] at h1
    rw [← h1, comp_apply, hθe]
    rcases y with x | ⟨t, y | y⟩
    · rfl
    · rfl
    · simp only [regroup_inr_inr, copiesHeight, piecesHeight, Sum.elim_inr, id, hg t t.2]
  · let y : C.T ⊕ Fin m × S := .inr (⟨0, hm⟩, p)
    have h1 : (copies (piecesHeight f g) (pieces C (.refl C.T)) u v φ Ψ m ∘ regroup)
        (.inr (⟨-1, by norm_num⟩, y)) = v (p, 0) :=
      congrArg v (Prod.ext rfl (by norm_num))
    by_cases hp : p ∈ range b
    · obtain ⟨⟨z, s⟩, rfl⟩ := hp
      rw [← h1, hw.apply_eq _ y z s rfl, wind, hw.isOpenEmbedding.injective.extend_apply, wind,
        hb.injective.extend_apply]
    · rw [wind_of_notMem hp, wind_of_notMem fun h2 => hp ?_]
      obtain ⟨t, x, hx, h3⟩ := hw.exists_of_mem _ (h1 ▸ h2)
      obtain rfl : y = x := congrArg Prod.snd (Sum.inr.inj hx)
      exact h3
  · exact (hΨ' (.inl x) hx).trans (hr'.apply_inl x)

end FurtherProofs.InstantonKnot
