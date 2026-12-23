/-
Sector tubes from three regions meeting along a surface.
-/
import Canon.Lemmas.HandleCalculus.Corner.PieceMap
import Canon.Lemmas.HandleCalculus.Corner.Smoothed

/-!
# From three wedges to three sectors

A wedge tube for three regions is a product neighbourhood of their common surface in which they
are the quadrants `[0, π/2]`, `[π/2, π]` and the half plane `[π, 2π]`, as when a domain with
smooth boundary and the two halves of the rest, cut by a transversal hypersurface, meet.  Bendings
act on such tubes through their values on the rays, and smoothings of one wedge are diffeomorphic.

* `HandleCalculus.IsWedgeTube`: the property.
* `HandleCalculus.tubeBend_image_eq`: bendings that agree on two rays have the same image of the
  wedge between them.
* `HandleCalculus.exists_diffeomorph_smoothing`: smoothings of a wedge are diffeomorphic.
-/

open Set Function Topology Metric
open scoped Manifold ContDiff Real

noncomputable section

namespace HandleCalculus

/-- The wedge of the plane between the angles `a` and `b`. -/
def arcCone (a b : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {w | ∃ r θ : ℝ, 0 ≤ r ∧ a ≤ θ ∧ θ ≤ b ∧ w = Trisection.polar r θ}

theorem sector_eq_arcCone (c : Fin 3) :
    Trisection.sector c = arcCone (2 * π * (c : ℝ) / 3) (2 * π * ((c : ℝ) + 1) / 3) := rfl

/-- A bending carries a wedge to the wedge between the new angles of its two rays. -/
theorem bendPlane_mem_arcCone {P : AngleFamily} {a b a' b' : ℝ}
    {w : EuclideanSpace ℝ (Fin 2)} (ha : P (Real.log ‖w‖, a) = a') (hb : P (Real.log ‖w‖, b) = b') :
    P.bendPlane w ∈ arcCone a' b' ↔ w ∈ arcCone a b := by
  have hmap : ∀ (Q : AngleFamily) {v : EuclideanSpace ℝ (Fin 2)} {p q p' q' : ℝ},
      Q (Real.log ‖v‖, p) = p' → Q (Real.log ‖v‖, q) = q' → v ∈ arcCone p q →
        Q.bendPlane v ∈ arcCone p' q' := by
    rintro Q v p q p' q' hp hq ⟨r, θ, hr, h1, h2, rfl⟩
    have hn : ‖Trisection.polar r θ‖ = r := norm_polar hr θ
    rw [hn] at hp hq
    rw [Q.bendPlane_polar hr]
    exact ⟨r, _, hr, hp ▸ (Q.strictMono _).monotone h1, hq ▸ (Q.strictMono _).monotone h2, rfl⟩
  refine ⟨fun h => ?_, hmap P ha hb⟩
  have hw := hmap P.symm (v := P.bendPlane w) (p' := a) (q' := b)
    (by rw [P.norm_bendPlane, ← ha, AngleFamily.symm_apply_apply])
    (by rw [P.norm_bendPlane, ← hb, AngleFamily.symm_apply_apply]) h
  rwa [P.symm_bendPlane_bendPlane] at hw

/-- The three regions of a wedge tube in the plane. -/
def wedge (c : Fin 3) : Set (EuclideanSpace ℝ (Fin 2)) :=
  ![arcCone 0 (π / 2), arcCone (π / 2) π, arcCone π (2 * π)] c

section General

variable {S X : Type*} {Φ : S × EuclideanSpace ℝ (Fin 2) → X}

/-- The image of a set under a bending is its preimage under the inverse bending. -/
theorem tubeBend_image (hΦ : Injective Φ) (P : AngleFamily) (R : Set X) :
    tubeBend Φ P '' R = tubeBend Φ P.symm ⁻¹' R :=
  congrFun (image_eq_preimage_of_inverse (symm_tubeBend_tubeBend P hΦ)
    (tubeBend_symm_tubeBend P hΦ)) R

/-- Bendings which agree on two rays have the same image of a set that is the wedge between them
in the tube. -/
theorem tubeBend_image_eq (hΦ : Injective Φ) {R : Set X} {a b : ℝ}
    (hR : Φ ⁻¹' R = univ ×ˢ arcCone a b) {P Q : AngleFamily}
    (ha : ∀ s, P (s, a) = Q (s, a)) (hb : ∀ s, P (s, b) = Q (s, b)) :
    tubeBend Φ P '' R = tubeBend Φ Q '' R := by
  have hiff : ∀ (P : AngleFamily) (y : S) (w : EuclideanSpace ℝ (Fin 2)),
      Φ (y, w) ∈ tubeBend Φ P '' R ↔
        w ∈ arcCone (P (Real.log ‖w‖, a)) (P (Real.log ‖w‖, b)) := by
    intro P y w
    have hn : ‖P.symm.bendPlane w‖ = ‖w‖ := P.symm.norm_bendPlane w
    rw [tubeBend_image hΦ, mem_preimage, tubeBend_apply _ hΦ, ← mem_preimage, hR,
      show ((y, w).1, P.symm.bendPlane w) ∈ univ ×ˢ arcCone a b ↔
        P.symm.bendPlane w ∈ arcCone a b by simp,
      ← bendPlane_mem_arcCone (P := P) (a' := P (Real.log ‖w‖, a))
        (b' := P (Real.log ‖w‖, b)) (by rw [hn]) (by rw [hn]), P.bendPlane_symm_bendPlane]
  ext x
  by_cases hx : x ∈ range Φ
  · obtain ⟨⟨y, w⟩, rfl⟩ := hx
    rw [hiff, hiff, ha, hb]
  · rw [tubeBend_image hΦ, tubeBend_image hΦ, mem_preimage, mem_preimage,
      tubeBend_of_notMem _ hx, tubeBend_of_notMem _ hx]

end General

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [CompactSpace S] {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] {R : Fin 3 → Set M}
  {Φ : S × EuclideanSpace ℝ (Fin 2) → M}

/-- **Smoothings of a wedge are diffeomorphic.**  If two bendings carry, for small radius, the two
rays of the wedge to rays which differ by one turn, their images of the wedge correspond by a
diffeomorphism of the manifold. -/
theorem exists_diffeomorph_smoothing (hΦ : IsOpenEmbedding Φ)
    (hΦ' : IsLocalDiffeomorph ((𝓡 2).prod (𝓡 2)) (𝓡 4) ∞ Φ) {A : Set M} {a b : ℝ}
    (hA : Φ ⁻¹' A = univ ×ˢ arcCone a b) {P Q : AngleFamily} {d s₀ : ℝ}
    (ha : ∀ s < s₀, P (s, a) = Q (s, a) + d) (hb : ∀ s < s₀, P (s, b) = Q (s, b) + d) :
    ∃ h : M ≃ₘ⟮𝓡 4, 𝓡 4⟯ M, h '' (tubeBend Φ Q '' A) = tubeBend Φ P '' A := by
  set H := (Q.symm.trans P).turned d (s₀ - 1) with hH
  have hray : ∀ e, (∀ s < s₀, P (s, e) = Q (s, e) + d) → ∀ s, Q.trans H (s, e) = P (s, e) := by
    intro e he s
    rw [AngleFamily.trans_apply, hH, AngleFamily.turned_eq]
    · simp [AngleFamily.trans_apply]
    · intro hs
      simp [AngleFamily.trans_apply, he s (by simpa using hs)]
  refine ⟨tubeDiffeomorph hΦ hΦ' H (a := s₀ - 1) (d := d)
    (fun s hs θ => AngleFamily.turned_of_le _ hs θ), ?_⟩
  rw [coe_tubeDiffeomorph, image_image]
  simp only [tubeBend_tubeBend Q H hΦ.injective]
  exact tubeBend_image_eq hΦ.injective hA (hray a ha) (hray b hb)

/-- `Φ` is a product neighbourhood of the common surface of the three regions in which they are
the two upper quadrants and the lower half plane. -/
structure IsWedgeTube (R : Fin 3 → Set M) (Φ : S × EuclideanSpace ℝ (Fin 2) → M) : Prop where
  /-- The tube is an open embedding. -/
  isOpenEmbedding : IsOpenEmbedding Φ
  /-- The tube is a local diffeomorphism. -/
  isLocalDiffeomorph : IsLocalDiffeomorph ((𝓡 2).prod (𝓡 2)) (𝓡 4) ∞ Φ
  /-- In the tube the regions are the wedges. -/
  preimage_eq : ∀ c, Φ ⁻¹' R c = univ ×ˢ wedge c
  /-- The common part is the core. -/
  iInter_eq : ⋂ c, R c = Φ '' (univ ×ˢ {0})

end HandleCalculus

end
