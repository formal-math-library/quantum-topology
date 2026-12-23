/-
Systems of frames given by lifts of the simplices to a simply connected covering.
-/
import Canon.Lemmas.Gauge.MilnorTorsion.CoverPotentials
import Canon.Lemmas.Gauge.MilnorTorsion.Frames

/-!
# The frames of lifted simplices

Let `p : X → M` be a simply connected covering of a triangulated manifold and `H` the potential on
`X` of the transport of a flat connection of a compact group `G`.  A choice of one lift to `X` for
every simplex and an orthonormal basis `v` of the Lie algebra give a system of frames: on the lifted
simplex its functions are `H⁻¹ v_j H`.  If the `i`-th face of the lift of a simplex is `γ` times the
lift of this face, the transition matrix from the face to the simplex is the adjoint matrix of
`H(γ e₀)`.

## Main result

* `Gauge.IsUnitTransport.exists_isFrameSystem_lift`
-/

open scoped Manifold ContDiff Topology Matrix.Norms.L2Operator
open Set AlgebraicTopology Gauge.IsReidemeisterTorsion

set_option maxSynthPendingDepth 3

noncomputable section

namespace Gauge

universe u

variable {n r : ℕ} {G : Submonoid (Matrix (Fin n) (Fin n) ℂ)}
  {B : LinearMap.BilinForm ℝ (Matrix (Fin n) (Fin n) ℂ)}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H' : Type*} [TopologicalSpace H'] {I : ModelWithCorners ℝ E H'} [I.Boundaryless]
  {M X : Type u} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I ∞ M] [TopologicalSpace X]
  {A : Connection I M G} {τ : PathTransport M G.units} {p : X → M} {Γ : Type*} [Group Γ]
  [MulAction Γ X]

/-- **The frames of lifted simplices.** -/
theorem IsUnitTransport.exists_isFrameSystem_lift [PathConnectedSpace X]
    (hτ : IsUnitTransport A (τ.map G.units.subtype)) (hG : G ≤ Matrix.unitaryGroup (Fin n) ℂ)
    (hc : IsCompact (G : Set (Matrix (Fin n) (Fin n) ℂ))) (hB : IsInvariantInnerProduct G B)
    (hA : A.IsFlat) {v : Module.Basis (Fin r) ℝ (Submodule.span ℝ (lieAlgebra G))}
    (hv : ∀ i j, B (v i) (v j) = if i = j then 1 else 0) (hp : IsQuotientCoveringMap p Γ)
    {H : X → G.units} {e₀ : X} (h1 : H e₀ = 1)
    (hH : ∀ {a b : X} (c : Path a b), τ.toFun (c.map hp.continuous) = (H a)⁻¹ * H b)
    {T : TriangulationB M} {L : ∀ q, T.Simplex q → C(stdSimplex ℝ (Fin (q + 1)), X)}
    (hL : ∀ q s x, p (L q s x) = s.toSingular x) :
    ∃ (e : Finset (Fin T.numVertices) → Fin r → M → Matrix (Fin n) (Fin n) ℂ)
      (g : Finset (Fin T.numVertices) → Finset (Fin T.numVertices) → Matrix (Fin r) (Fin r) ℝ),
      IsFrameSystem A B T e g ∧
      (∀ q (s : T.Simplex q) (x : stdSimplex ℝ (Fin (q + 1))), (∀ i, x i ≠ 0) → ∀ j,
        e s.1 j (s.toSingular x) = (H (L q s x)).1⁻¹.1 * v j * (H (L q s x)).1.1) ∧
      ∀ q (s : T.Simplex (q + 1)) i (γ : Γ),
        (∀ x, L (q + 1) s (stdFace i x) = γ • L q (s.face i) x) →
          g (s.face i).1 s.1 = Matrix.of fun i j =>
            B (v i) ((H (γ • e₀)).1.1 * v j * (H (γ • e₀)).1⁻¹.1) := by
  classical
  have key : ∀ t : Finset (Fin T.numVertices), ∃ h : M → G.units, ∀ q (s : T.Simplex q), s.1 = t →
      τ.IsPotentialOn (openStarB T s.1) h ∧
        ∀ x : stdSimplex ℝ (Fin (q + 1)), (∀ i, x i ≠ 0) → h (s.toSingular x) = H (L q s x) := by
    intro t
    by_cases ht : t ∈ T.complex.faces
    · obtain ⟨q, hq⟩ : ∃ q, t.card = q + 1 :=
        Nat.exists_eq_succ_of_ne_zero (Finset.card_pos.2 (T.nonempty_of_mem t ht)).ne'
      obtain ⟨h, hh⟩ := PathTransport.exists_liftPotential hp.continuous hH
        (⟨t, ht, hq⟩ : T.Simplex q) (hL q _)
      refine ⟨h, fun q' s hs => ?_⟩
      obtain rfl : q' = q := Nat.succ.inj (s.2.2.symm.trans ((congrArg Finset.card hs).trans hq))
      obtain rfl : s = ⟨t, ht, hq⟩ := Subtype.ext hs
      exact hh
    · exact ⟨1, fun q s hs => absurd (hs ▸ s.2.1) ht⟩
  choose h hh using key
  have : LocallyPathConnectedSpace M :=
    T.toHomeomorph.symm.isOpenEmbedding.locallyPathConnectedSpace
      (X := T.complex.stdRealization)
  have hcard : ∀ t ∈ faces T, ∃ q, ∃ s : T.Simplex q, s.1 = t := fun t ht => by
    obtain ⟨q, hq⟩ : ∃ q, t.card = q + 1 :=
      Nat.exists_eq_succ_of_ne_zero (Finset.card_pos.2 (T.nonempty_of_mem t (mem_faces.1 ht))).ne'
    exact ⟨q, ⟨t, mem_faces.1 ht, hq⟩, rfl⟩
  have hpot : ∀ t ∈ faces T, τ.IsPotentialOn (openStarB T t) (h t) := fun t ht => by
    obtain ⟨q, s, rfl⟩ := hcard t ht
    exact (hh _ q s rfl).1
  have hk : ∀ t t' : Finset (Fin T.numVertices), ∃ k : G.units, t ∈ faces T → t' ∈ faces T →
      t ⊆ t' → ∀ x ∈ openStarB T t', h t' x = k * h t x := fun t t' => by
    by_cases htt : t ∈ faces T ∧ t' ∈ faces T ∧ t ⊆ t'
    · obtain ⟨ht, ht', hsub⟩ := htt
      obtain ⟨k, hk⟩ := ((hpot t ht).mono (openStar_anti T hsub)).exists_const_mul (hpot t' ht')
        ((isOpen_openStar T _).isConnected_iff_isPathConnected.1
          ⟨openStar_nonempty T ht', isPreconnected_openStar T ht'⟩)
      exact ⟨k, fun _ _ _ => hk⟩
    · exact ⟨1, fun h1 h2 h3 => absurd ⟨h1, h2, h3⟩ htt⟩
  choose k hk using hk
  refine ⟨_, _, isFrameSystem_of_isUnitPrimitiveOn hG hB hv T (fun t ht =>
    hτ.isUnitPrimitiveOn_of_isPotentialOn hG hc hA (isOpen_openStar T t) (hpot t ht))
    (k := k) fun t ht t' ht' hsub => hk t t' ht ht' hsub, fun q s x hx j => ?_,
    fun q s i γ hγ => ?_⟩
  · rw [indicator_of_mem (s.toSingular_mem_openStarB subset_rfl fun i _ => hx i),
      (hh _ q s rfl).2 x hx]
  · have hs : s.1 ∈ faces T := mem_faces.2 s.2.1
    obtain ⟨y, hy⟩ := openStar_nonempty T hs
    have h2 := PathTransport.liftPotential_eq_mul hp hH h1 s (hL _ s) i hγ (hh _ q (s.face i) rfl).1
      (hh _ q (s.face i) rfl).2 (hh _ _ s rfl).1 (hh _ _ s rfl).2 hy
    rw [hk _ _ (mem_faces.2 (s.face i).2.1) hs (Finset.erase_subset _ _) y hy] at h2
    rw [mul_right_cancel h2]

end Gauge
