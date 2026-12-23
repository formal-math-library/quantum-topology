/-
Isotopies of space with compact support are made of small diffeomorphisms.
-/
import Canon.Bridge.Proofs.Export.Manifold.RegularIsotopy
import Canon.Manifold3.Waldhausen.Proofs

/-!
# Small steps of an isotopy of space

A homeomorphism of space with compact support is close to a diffeomorphism with support in a given
larger compact set.  So a diffeomorphism that ends an isotopy of the identity through homeomorphisms
supported in a compact set is a composite of diffeomorphisms supported in the larger set which move
no point far.

## Main results

* `FurtherProofs.SmoothIsotopy.exists_diffeomorph_near_rel`;
* `FurtherProofs.SmoothIsotopy.induction_of_isIsotopicToIdRel`.
-/

noncomputable section

open Set Function Metric Topology Filter
open scoped Manifold ContDiff unitInterval Uniformity

namespace FurtherProofs.SmoothIsotopy

open Canon (IsIsotopicToIdRel)
open Canon.Smoothing (regularSet exists_regular_near_rel handleStraightens)

/-- Euclidean 3-space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- A homeomorphism of space which, with room, is a local diffeomorphism at the points of a set that
covers all but a compact part of space is close to a diffeomorphism that agrees with it there. -/
theorem exists_diffeomorph_near_rel (f : E3 ≃ₜ E3) {D F : Set E3} (hD : IsCompact D)
    (hDF : D ∪ F = univ) {r : ℝ} (hr : 0 < r) (hF : ∀ y ∈ F, closedBall y r ⊆ regularSet f)
    {η : ℝ} (hη : 0 < η) :
    ∃ g : E3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ E3, EqOn g f F ∧ ∀ x, dist (g x) (f x) ≤ η := by
  obtain ⟨ε, hε, huc⟩ := Metric.mem_uniformity_dist.1 (hD.uniformContinuousAt_of_continuousAt f
    (fun x _ => f.continuous.continuousAt) (Metric.dist_mem_uniformity hη))
  obtain ⟨τ, -, hτ, hτF, hreg⟩ := exists_regular_near_rel handleStraightens
    f.toOpenPartialHomeomorph hD (subset_univ D) (half_pos hε) hr hF
  have hloc : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (τ.trans f) := fun x =>
    (hDF.superset (mem_univ x)).elim (fun hx => hreg hx) fun hx => (hτF x hx).2
  refine ⟨hloc.diffeomorphOfBijective (τ.trans f).bijective, fun x hx => congrArg f (hτF x hx).1,
    fun x => ?_⟩
  change dist (f (τ x)) (f x) ≤ η
  rcases hDF.superset (mem_univ x) with hx | hx
  · rw [dist_comm]
    exact (huc (by rw [dist_comm]; exact (hτ x).trans_lt (half_lt_self hε)) hx).le
  · rw [(hτF x hx).1, dist_self]
    exact hη.le

/-- A homeomorphism of space that moves only points of a compact set is close to a diffeomorphism
that moves only points of a given larger compact set. -/
theorem exists_diffeomorph_near (f : E3 ≃ₜ E3) {C D : Set E3} (hC : IsCompact C)
    (hD : IsCompact D) (hCD : C ⊆ interior D) (hf : ∀ x ∉ C, f x = x) {η : ℝ} (hη : 0 < η) :
    ∃ g : E3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ E3, (∀ x ∉ D, g x = x) ∧ ∀ x, dist (g x) (f x) ≤ η := by
  obtain ⟨r, hr, hrD⟩ := hC.exists_cthickening_subset_open isOpen_interior hCD
  obtain ⟨g, hg, hgf⟩ := exists_diffeomorph_near_rel f (F := Dᶜ) hD (union_compl_self D) hr
    (fun y hy z hz => Canon.Smoothing.mem_regularSet_of_eqOn hC.isClosed (f := id)
      (fun x hx => hf x hx) ((Diffeomorph.refl (𝓡 3) E3 ∞).isLocalDiffeomorph z) fun hzC =>
        hy (interior_subset (hrD (mem_cthickening_of_dist_le y z r C hzC
          (by rw [dist_comm]; exact hz))))) hη
  exact ⟨g, fun x hx => (hg hx).trans (hf x fun h => hx (interior_subset (hCD h))), hgf⟩

/-- **Small steps.** A property of diffeomorphisms of space that passes to composites and holds for
those which move no point far, and none outside a compact set, holds for the end of an isotopy of
the identity through homeomorphisms that move only points inside that set. -/
theorem induction_of_isIsotopicToIdRel {C D : Set E3} (hC : IsCompact C) (hD : IsCompact D)
    (hCD : C ⊆ interior D) {η : ℝ} (hη : 0 < η) {P : (E3 → E3) → Prop}
    (hcomp : ∀ g h : E3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ E3, P g → P h → P (g ∘ h))
    (hsmall : ∀ d : E3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ E3, (∀ x ∉ D, d x = x) → (∀ x, dist (d x) x ≤ η) → P d)
    (f : E3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ E3) (hf : IsIsotopicToIdRel Cᶜ f.toHomeomorph) : P f := by
  obtain ⟨F, hF, hF0, hF1, hFC⟩ := hf
  have hFs : ∀ p, (F.symm p).1 = p.1 := fun p => by rw [← hF (F.symm p), F.apply_symm_apply]
  let φ : I → E3 ≃ₜ E3 := fun s =>
    { toFun := fun x => (F (s, x)).2
      invFun := fun x => (F.symm (s, x)).2
      left_inv := fun x => by
        change (F.symm (s, (F (s, x)).2)).2 = x
        rw [show (s, (F (s, x)).2) = F (s, x) from Prod.ext (hF (s, x)).symm rfl,
          F.symm_apply_apply]
      right_inv := fun x => by
        change (F (s, (F.symm (s, x)).2)).2 = x
        rw [show (s, (F.symm (s, x)).2) = F.symm (s, x) from Prod.ext (hFs (s, x)).symm rfl,
          F.apply_symm_apply]
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hφC : ∀ s, ∀ x ∉ C, φ s x = x := fun s x hx => congrArg Prod.snd (hFC s x hx)
  -- near times give near maps
  obtain ⟨δ, hδ, huc⟩ : ∃ δ > 0, ∀ s t : I, dist s t < δ → ∀ x, dist (φ s x) (φ t x) ≤ η / 3 := by
    obtain ⟨δ, hδ, huc⟩ := Metric.mem_uniformity_dist.1
      ((isCompact_univ.prod hC).uniformContinuousAt_of_continuousAt (fun p : I × E3 => (F p).2)
        (fun p _ => (continuous_snd.comp F.continuous).continuousAt)
        (Metric.dist_mem_uniformity (show 0 < η / 3 by positivity)))
    refine ⟨δ, hδ, fun s t hst x => ?_⟩
    by_cases hx : x ∈ C
    · exact (huc (a := (s, x)) (b := (t, x)) (by simpa [Prod.dist_eq, hδ] using hst)
        ⟨mem_univ s, hx⟩).le
    · rw [hφC s x hx, hφC t x hx, dist_self]
      positivity
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
  let s : ℕ → I := fun i => projIcc 0 1 zero_le_one (i / (n + 1 : ℝ))
  have hs : ∀ i, dist (s (i + 1)) (s i) < δ := fun i => by
    refine lt_of_le_of_lt ((LipschitzWith.projIcc zero_le_one).dist_le_mul _ _) ?_
    rw [NNReal.coe_one, one_mul, Real.dist_eq, ← sub_div, Nat.cast_add, Nat.cast_one,
      add_sub_cancel_left, abs_of_pos (by positivity)]
    exact hn
  have key : ∀ i, ∀ g : E3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ E3, (∀ x ∉ D, g x = x) →
      (∀ x, dist (g x) (φ (s i) x) ≤ η / 3) → P g := by
    intro i
    induction i with
    | zero =>
      intro g hgD hg
      refine hsmall g hgD fun x => (hg x).trans' ?_ |>.trans (by linarith)
      have : φ (s 0) x = x := by
        have h0 : s 0 = 0 := by simp [s]
        rw [h0]
        exact congrArg Prod.snd (hF0 x)
      rw [this]
    | succ i ih =>
      intro g hgD hg
      obtain ⟨g', hg'D, hg'⟩ := exists_diffeomorph_near (φ (s i)) hC hD hCD (hφC _)
        (show 0 < η / 3 by positivity)
      have hd : P (g'.symm.trans g) := hsmall _ (fun x hx => by
          change g (g'.symm x) = x
          rw [show g'.symm x = x from g'.symm_apply_eq.2 (hg'D x hx).symm, hgD x hx]) fun x => by
        obtain ⟨y, rfl⟩ := g'.surjective x
        change dist (g (g'.symm (g' y))) (g' y) ≤ η
        rw [g'.symm_apply_apply]
        calc dist (g y) (g' y)
            ≤ dist (g y) (φ (s (i + 1)) y) + dist (φ (s (i + 1)) y) (φ (s i) y) +
              dist (φ (s i) y) (g' y) := dist_triangle4 _ _ _ _
          _ ≤ η / 3 + η / 3 + η / 3 := by
            gcongr
            exacts [hg y, huc _ _ (hs i) y, by rw [dist_comm]; exact hg' y]
          _ = η := by ring
      have := hcomp _ _ hd (ih g' hg'D hg')
      rwa [show ⇑(g'.symm.trans g) ∘ ⇑g' = g from funext fun x => by
        change g (g'.symm (g' x)) = g x
        rw [g'.symm_apply_apply]] at this
  have h1 : s (n + 1) = 1 := by
    simp only [s]
    rw [Nat.cast_add, Nat.cast_one, div_self (by positivity), projIcc_right]
    rfl
  have hφ1 : ∀ x, φ (s (n + 1)) x = f x := fun x => by
    rw [h1]
    exact congrArg Prod.snd (hF1 x)
  refine key (n + 1) f (fun x hx => ?_) fun x => ?_
  · rw [← hφ1]
    exact hφC _ x fun h => hx (interior_subset (hCD h))
  · rw [hφ1, dist_self]
    positivity

end FurtherProofs.SmoothIsotopy

end
