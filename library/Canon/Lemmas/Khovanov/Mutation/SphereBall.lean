/-
Links in the 3-sphere that differ by a half turn of a ball.
-/
import Canon.Lemmas.Khovanov.Mutation.BallTurn
import Canon.Lemmas.Knot.StereographicEquivalence
import Canon.Lemmas.Knot.SphereRotation
import Canon.Lemmas.Analysis.SphereGeneralPosition

/-!
# A turned ball in the 3-sphere

Two links of the 3-sphere that agree outside a smooth ball and differ inside by a half turn are
rotated so that the pole of the stereographic projection is off the ball and off the links.  The
result in `ℝ³` then makes them isotopic to the images of a turned pair.

## Main result

* `Knot.Link.KeepsSphereDirections`: the directions of the second link agree with those of the
  first outside the ball and, up to one common sign, with the turned ones inside.
* `Knot.Link.exists_turnedPair_of_sphereBall`.
-/

open scoped Manifold ContDiff Topology EuclideanSpace
open Set Filter Function Metric

noncomputable section

namespace Knot

namespace Link

local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

variable {n n' : ℕ} {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
  {L' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n'}
  {φ : EuclideanSpace ℝ (Fin 3) → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
  {W : Set (EuclideanSpace ℝ (Fin 3))}

/-- A point off a compact ball in the sphere and off a link, which is not the antipode of the
pole. -/
theorem exists_notMem_ball_carrier
    (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (hW : IsOpen W)
    (hDW : closedBall 0 1 ⊆ W) (hφ : ContinuousOn φ W) (hinj : InjOn φ W) :
    ∃ p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, p ∉ φ '' closedBall 0 1 ∧ p ∉ L.carrier ∧
      (p : EuclideanSpace ℝ (Fin 4)) ≠ -(spherePole : EuclideanSpace ℝ (Fin 4)) := by
  have hK : IsClosed (φ '' closedBall 0 1) :=
    ((isCompact_closedBall _ _).image_of_continuousOn (hφ.mono hDW)).isClosed
  obtain ⟨x, hx⟩ : ∃ x, x ∉ φ '' closedBall 0 1 := by
    by_contra! h
    have hWD : W = closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
      refine Subset.antisymm (fun x hx => ?_) hDW
      obtain ⟨y, hy, e⟩ := h (φ x)
      exact hinj (hDW hy) hx e ▸ hy
    rcases isClopen_iff.1 ⟨hWD ▸ isClosed_closedBall, hW⟩ with h' | h'
    · rw [hWD] at h'
      exact (nonempty_closedBall.2 zero_le_one).ne_empty h'
    · exact NormedSpace.unbounded_univ ℝ (EuclideanSpace ℝ (Fin 3))
        (h' ▸ hWD ▸ isBounded_closedBall)
  obtain ⟨η, hη, hηK⟩ := Metric.isOpen_iff.1 hK.isOpen_compl x hx
  let G : Option (Fin n) → ℝ → EuclideanSpace ℝ (Fin 4) := fun i t =>
    i.elim (-(spherePole : EuclideanSpace ℝ (Fin 4))) fun i => (L i t : EuclideanSpace ℝ (Fin 4))
  obtain ⟨p, hp1, hpx, hp⟩ := GeneralPosition.exists_mem_sphere_notMem_range (G := G)
    (fun i => by
      cases i
      · exact contDiff_const
      · exact (L.contDiff_coe_sphere _).of_le (by simp))
    (by simp) (x := (x : EuclideanSpace ℝ (Fin 4))) (by simp) hη
  refine ⟨⟨p, mem_sphere_zero_iff_norm.2 hp1⟩,
    hηK (mem_ball.2 (by simpa [Subtype.dist_eq] using hpx)),
    fun h => ?_, fun h => hp none ⟨0, h.symm⟩⟩
  obtain ⟨i, t, e⟩ := mem_carrier.1 h
  exact hp (some i) ⟨t, congrArg Subtype.val e⟩

/-- The second link has the directions of the first outside the ball `φ` and, up to one common
sign, those of the turned first inside it, velocities being taken in `ℝ⁴`. -/
def KeepsSphereDirections
    (φ : EuclideanSpace ℝ (Fin 3) → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (a : Fin 3)
    (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (L' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n') : Prop :=
  (∀ i s j u, L' j u = L i s → L i s ∉ φ '' closedBall 0 1 →
    ∃ c : ℝ, 0 < c ∧ deriv (fun t => (L' j t : EuclideanSpace ℝ (Fin 4))) u =
      c • deriv (fun t => (L i t : EuclideanSpace ℝ (Fin 4))) s) ∧
  ∃ b : Bool, ∀ i s j u x, ‖x‖ < 1 → L i s = φ x → L' j u = φ (axisTurn a x) →
    ∃ (v : EuclideanSpace ℝ (Fin 3)) (c : ℝ), 0 < c ∧
      deriv (fun t => (L i t : EuclideanSpace ℝ (Fin 4))) s =
        fderiv ℝ (fun y => (φ y : EuclideanSpace ℝ (Fin 4))) x v ∧
      deriv (fun t => (L' j t : EuclideanSpace ℝ (Fin 4))) u = (if b then -c else c) •
        fderiv ℝ (fun y => (φ y : EuclideanSpace ℝ (Fin 4))) (axisTurn a x) (axisTurn a v)

/-- **A turned ball in the sphere.**  Two links of the 3-sphere that agree outside an embedded
ball and differ inside by a half turn, the first radial near the boundary, are isotopic to the
images of the links of a turned pair, the second after a choice of directions. -/
theorem exists_turnedPair_of_sphereBall {a : Fin 3} (hW : IsOpen W) (hDW : closedBall 0 1 ⊆ W)
    (hφ : ContMDiffOn (𝓡 3) (𝓡 3) ∞ φ W) (hinj : InjOn φ W)
    (hbij : ∀ x ∈ W, Bijective (mfderiv (𝓡 3) (𝓡 3) φ x))
    (hshell : ∃ ε > 0, ∀ x, |‖x‖ - 1| ≤ ε → (φ x ∈ L.carrier ↔ ∃ k, x = ‖x‖ • wallPoint k))
    (hin : ∀ x, ‖x‖ < 1 → (φ x ∈ L'.carrier ↔ φ (axisTurn a x) ∈ L.carrier))
    (hout : ∀ z, z ∉ φ '' ball 0 1 → (z ∈ L'.carrier ↔ z ∈ L.carrier)) :
    ∃ (M : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)
      (M' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n') (e : Fin n' → Bool),
      L.IsotopicB (M.map stereoInv contMDiff_stereoInv stereoInv_injective
        mfderiv_stereoInv_injective) ∧
      L'.IsotopicB (M'.map stereoInv contMDiff_stereoInv stereoInv_injective
        mfderiv_stereoInv_injective) ∧
      Nonempty (TurnedPair M (M'.reorient e)) ∧
      (KeepsSphereDirections φ a L L' → ∀ j, e j = false) := by
  obtain ⟨p, hpK, hpL, hpN⟩ := exists_notMem_ball_carrier L hW hDW hφ.continuousOn hinj
  have hpL' : p ∉ L'.carrier := fun h =>
    hpL ((hout p fun h' => hpK (image_mono ball_subset_closedBall h')).1 h)
  obtain ⟨R, hR0, hR1, hRs, -, -⟩ := InnerProductGeometry.exists_rotation_path
    (N := (spherePole : EuclideanSpace ℝ (Fin 4))) (p := p) (norm_eq_of_mem_sphere spherePole)
    (norm_eq_of_mem_sphere p) hpN
  set A := Manifold.sphereEquiv (R 1) with hA
  have hAp : A p = spherePole := Subtype.ext hR1
  have hσ := contMDiffOn_stereoProj_coe
  set σ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 3) :=
    fun y => stereoProj y with hσdef
  have hισ : ∀ y, y ≠ spherePole → stereoInv (σ y) = y :=
    fun y hy => stereoInv_stereoProj_of_ne_spherePole hy
  have hσinj : InjOn σ {spherePole}ᶜ := fun x hx y hy e => by
    rw [← hισ x hx, ← hισ y hy, e]
  have hσd := injective_mfderiv_of_rightInverse contMDiff_stereoInv hσ hισ
  have hne : ∀ z, z ≠ p → A z ≠ spherePole := fun z hz h => hz (A.injective (h.trans hAp.symm))
  -- the two links in space
  have hdown : ∀ {m : ℕ} (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m),
      p ∉ K.carrier → ∃ k : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m,
        K.IsotopicB (k.map stereoInv contMDiff_stereoInv stereoInv_injective
          mfderiv_stereoInv_injective) ∧
        (∀ z, z ≠ p → (σ (A z) ∈ k.carrier ↔ z ∈ K.carrier)) ∧
        ∀ i t, k i t = σ (A (K i t)) := by
    intro m K hK
    have hmiss : ∀ i t, K.rotate (R 1) i t ≠ spherePole := fun i t =>
      hne _ fun h => hK (h ▸ apply_mem_carrier K i t)
    obtain ⟨k, -, hk⟩ := exists_isSmoothFamily_comp hσ hσinj hσd
      (isSmoothFamily_const (K.rotate (R 1))) fun _ => hmiss
    have hkA : ∀ i t, k 0 i t = σ (A (K i t)) := hk 0
    refine ⟨k 0, ?_, fun z hz => ?_, hkA⟩
    · have h := isotopic_of_isSmoothFamily ((isSmoothFamily_const K).rotate hRs) 0 1
      simp only [hR0, rotate_refl] at h
      have he : (k 0).map stereoInv contMDiff_stereoInv stereoInv_injective
          mfderiv_stereoInv_injective = K.rotate (R 1) := by
        ext i t
        rw [map_apply, hk, hισ _ (hmiss i t)]
      rw [he]
      exact h
    · simp only [mem_carrier, hkA]
      exact ⟨fun ⟨i, t, e⟩ => ⟨i, t, A.injective (hσinj (hmiss i t) (hne z hz) e)⟩,
        fun ⟨i, t, e⟩ => ⟨i, t, by rw [e]⟩⟩
  obtain ⟨k, hLk, hk, hkval⟩ := hdown L hpL
  obtain ⟨k', hLk', hk', hkval'⟩ := hdown L' hpL'
  -- the ball in space
  set W' := W ∩ φ ⁻¹' {p}ᶜ with hW'
  have hW'o : IsOpen W' := hφ.continuousOn.isOpen_inter_preimage hW isOpen_compl_singleton
  have hDW' : closedBall 0 1 ⊆ W' := fun x hx =>
    ⟨hDW hx, fun h => hpK ⟨x, hx, h⟩⟩
  set ψ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun x => σ (A (φ x)) with hψdef
  have hA' : ContMDiff (𝓡 3) (𝓡 3) ∞ A := (Manifold.contMDiff_sphereEquiv (R 1)).of_le le_top
  have hAφ : ContMDiffOn (𝓡 3) (𝓡 3) ∞ (fun x => A (φ x)) W' :=
    hA'.comp_contMDiffOn (hφ.mono inter_subset_left)
  have hψ : ContMDiffOn (𝓡 3) (𝓡 3) ∞ ψ W' := hσ.comp hAφ fun x hx => hne _ hx.2
  have hψbij : ∀ x ∈ W', Bijective (fderiv ℝ ψ x) := by
    intro x hx
    have h1 : MDifferentiableAt (𝓡 3) (𝓡 3) φ x :=
      (hφ.contMDiffAt (hW.mem_nhds hx.1)).mdifferentiableAt (by simp)
    have h2 : MDifferentiableAt (𝓡 3) (𝓡 3) A (φ x) := hA'.mdifferentiableAt (by simp)
    have h3 : MDifferentiableAt (𝓡 3) (𝓡 3) σ (A (φ x)) :=
      (hσ.contMDiffAt (isOpen_compl_singleton.mem_nhds (hne _ hx.2))).mdifferentiableAt (by simp)
    have e : mfderiv (𝓡 3) (𝓡 3) ψ x = (mfderiv (𝓡 3) (𝓡 3) σ (A (φ x))).comp
        ((mfderiv (𝓡 3) (𝓡 3) A (φ x)).comp (mfderiv (𝓡 3) (𝓡 3) φ x)) :=
      (mfderiv_comp x (f := fun y => A (φ y)) (g := σ) h3 (h2.comp x h1)).trans
        (congrArg _ (mfderiv_comp x h2 h1))
    rw [mfderiv_eq_fderiv] at e
    have hi : Injective (fderiv ℝ ψ x) := by
      rw [e]
      exact (hσd _ (hne _ hx.2)).comp
        ((injective_mfderiv_sphereEquiv (R 1) (φ x)).comp (hbij x hx.1).1)
    exact ⟨hi, (LinearMap.injective_iff_surjective
      (f := (fderiv ℝ ψ x).toLinearMap)).1 hi⟩
  obtain ⟨ε, hε, hsh⟩ := hshell
  obtain ⟨δ, hδ, hδW⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1).exists_cthickening_subset_open hW'o
      hDW'
  rw [cthickening_closedBall hδ.le zero_le_one] at hδW
  obtain ⟨M, M', e, h1, h2, h3, h4⟩ := exists_turnedPair_of_ball (L := k) (L' := k') (a := a)
    (ψ := ψ) hW'o hDW' (contMDiffOn_iff_contDiffOn.1 hψ)
    (fun x hx y hy e => hinj hx.1 hy.1 (A.injective (hσinj (hne _ hx.2) (hne _ hy.2) e)))
    hψbij ⟨min ε δ, lt_min hε hδ, fun x hx => by
      have hxW : x ∈ W' := hδW (mem_closedBall_zero_iff.2 (by
        linarith [(abs_le.1 (hx.trans (min_le_right _ _))).2]))
      rw [hk _ hxW.2, hsh x (hx.trans (min_le_left _ _))]⟩
    (fun x hx => by
      rw [hk' _ (hDW' (mem_closedBall_zero_iff.2 hx.le)).2,
        hk _ (hDW' (mem_closedBall_zero_iff.2 (by rw [norm_axisTurn]; exact hx.le))).2, hin x hx])
    (fun y hy => by
      have hz : A.symm (stereoInv y) ≠ p := fun h =>
        stereoInv_ne_spherePole y (by rw [← hAp, ← h, Equiv.apply_symm_apply])
      have hy' : σ (A (A.symm (stereoInv y))) = y := by
        rw [Equiv.apply_symm_apply]; exact stereoProj_stereoInv y
      conv_lhs => rw [← hy', hk' _ hz]
      conv_rhs => rw [← hy', hk _ hz]
      exact hout _ fun ⟨w, hw, e⟩ => hy ⟨w, hw, by rw [hψdef]; simp only [e]; exact hy'⟩)
  refine ⟨M, M', e, hLk.trans (h1.map _ _ _ _), hLk'.trans (h2.map _ _ _ _), h3,
    fun ⟨hO, b, hI⟩ => h4 ⟨?_, b, ?_⟩⟩
  -- the projection after the rotation, as a map of `ℝ⁴`
  all_goals
    have hP : ∀ z, z ≠ p → DifferentiableAt ℝ (fun y => stereoProj (R 1 y))
        (z : EuclideanSpace ℝ (Fin 4)) := fun z hz =>
      (differentiableAt_stereoProj (apply_three_ne_one_of_ne_spherePole (hne z hz))).comp
        (f := fun y => R 1 y) (z : EuclideanSpace ℝ (Fin 4)) (R 1).differentiableAt
    have hder : ∀ {m : ℕ} (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m)
        (k₁ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m), p ∉ K.carrier →
        (∀ i t, k₁ i t = σ (A (K i t))) → ∀ i t, deriv (k₁ i) t =
          fderiv ℝ (fun y => stereoProj (R 1 y)) (K i t : EuclideanSpace ℝ (Fin 4))
            (deriv (fun r => (K i r : EuclideanSpace ℝ (Fin 4))) t) := by
      intro m K k₁ hK hval i t
      rw [show k₁.toFun i = fun r => stereoProj (R 1 (K i r : EuclideanSpace ℝ (Fin 4))) from
        funext (hval i)]
      exact (HasFDerivAt.comp_hasDerivAt (f := fun r => (K i r : EuclideanSpace ℝ (Fin 4)))
        (l := fun y => stereoProj (R 1 y)) t
        (hP _ fun h => hK (h ▸ apply_mem_carrier K i t)).hasFDerivAt
        ((K.contDiff_coe_sphere i).differentiable (by simp) t).hasDerivAt).deriv
    have hne' : ∀ {m : ℕ} {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m},
        p ∉ K.carrier → ∀ i t, K i t ≠ p := fun hK i t h => hK (h ▸ apply_mem_carrier _ i t)
  · intro i s j u he hy
    rw [hkval, hkval'] at he
    have he' : L' j u = L i s :=
      A.injective (hσinj (hne _ (hne' hpL' j u)) (hne _ (hne' hpL i s)) he)
    obtain ⟨c, hc, hd⟩ := hO i s j u he' fun ⟨w, hw, hw'⟩ => hy ⟨w, hw, by rw [hkval, ← hw']⟩
    refine ⟨c, hc, ?_⟩
    rw [hder L' k' hpL' hkval', hd, map_smul, hder L k hpL hkval, he']
  · intro i s j u x hx hi hj
    have hxW : ∀ y : EuclideanSpace ℝ (Fin 3), ‖y‖ < 1 → y ∈ W' := fun y hy =>
      hDW' (mem_closedBall_zero_iff.2 hy.le)
    have hTx : ‖axisTurn a x‖ < 1 := by rwa [norm_axisTurn]
    have hψd : ∀ y, ‖y‖ < 1 → fderiv ℝ ψ y =
        (fderiv ℝ (fun y => stereoProj (R 1 y)) (φ y : EuclideanSpace ℝ (Fin 4))).comp
          (fderiv ℝ (fun y => (φ y : EuclideanSpace ℝ (Fin 4))) y) := fun y hy => by
      have h1 : DifferentiableAt ℝ (fun y => (φ y : EuclideanSpace ℝ (Fin 4))) y := by
        have h := (contMDiff_coe_sphere (n := 3) (m := ∞)
          (E := EuclideanSpace ℝ (Fin 4)) (φ y)).comp y
          (hφ.contMDiffAt (hW.mem_nhds (hxW y hy).1))
        exact (contMDiffAt_iff_contDiffAt.1 h).differentiableAt (by simp)
      exact fderiv_comp (f := fun y => (φ y : EuclideanSpace ℝ (Fin 4)))
        (g := fun y => stereoProj (R 1 y)) y (hP _ (hxW y hy).2) h1
    rw [hkval] at hi
    rw [hkval'] at hj
    have hi' : L i s = φ x := A.injective
      (hσinj (hne _ (hne' hpL i s)) (hne _ (hxW x hx).2) hi)
    have hj' : L' j u = φ (axisTurn a x) := A.injective
      (hσinj (hne _ (hne' hpL' j u)) (hne _ (hxW _ hTx).2) hj)
    obtain ⟨v, c, hc, hv, hd⟩ := hI i s j u x hx hi' hj'
    refine ⟨v, c, hc, ?_, ?_⟩
    · rw [hder L k hpL hkval, hv, hψd x hx, hi']; rfl
    · rw [hder L' k' hpL' hkval', hd, map_smul, hψd _ hTx, hj']; rfl

end Link

end Knot
