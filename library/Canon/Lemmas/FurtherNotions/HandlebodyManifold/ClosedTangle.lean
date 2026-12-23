/-
The total space of a framed link in the slab is the 2-handlebody of this framed link.
-/
import Canon.Lemmas.Knot.HeightIsotopy
import Canon.Lemmas.Knot.LinkingNumber
import Canon.Lemmas.Knot.StereographicParallel
import Canon.Lemmas.Kontsevich.Combinatorial.LinkBox
import Canon.Lemmas.FurtherNotions.HandlebodyManifold.ClosedHandlebody
import Canon.Lemmas.FurtherNotions.HandlebodyManifold.Existence
import Canon.Lemmas.FurtherNotions.RelativeHandlebody.ClosedTangle
import Canon.Lemmas.Tangle.SelfLinking

/-!
# The 4-manifold of a framed tangle without arcs

A framed tangle without arcs gives a relative 2-handlebody without 1-handles.  Its total space is
the 2-handlebody of a framed link in the 3-sphere, without a point of its boundary.  This framed
link is the tangle itself, with its self-linking numbers as framings.

## Main results

* `FurtherNotions.RelativeHandlebody.exists_isTwoHandlebody_of_closed`: the 2-handlebody.
-/

open Set Function Metric Kontsevich
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.RelativeHandlebody

variable {n c : ℕ} {h : ℝ}

/-- The link in the sphere that is drawn in the slab by the curves `γ` is the image of the link of
space with these curves. -/
theorem exists_isotopicB_toSphere (hh : 0 < h)
    (N : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) {γ : Fin n → ℝ → ℝ × ℝ × ℝ}
    (hγ : ∀ i t, boxPoint (γ i t) ∈ slab h)
    (hN : ∀ i t, N i t = Knot.stereoInv (stretch h (boxPoint (γ i t)))) :
    ∃ Q : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n, N.IsotopicB Q.toSphere ∧
      ∀ i t, Q i t = ofBoxSpace (γ i t) := by
  obtain ⟨K, hK, hK'⟩ := N.exists_toSphere_eq fun i t => by
    rw [hN]
    exact Knot.stereoInv_ne_spherePole _
  let g (z : ℝ) : ℝ := h * (Real.arctan z / Real.pi + 1 / 2) - 1
  have hgd (z : ℝ) : HasDerivAt g (h * (1 / (1 + z ^ 2) / Real.pi)) z :=
    ((((Real.hasDerivAt_arctan z).div_const Real.pi).add_const (1 / 2)).const_mul h).sub_const 1
  obtain ⟨Q, hQ, hQ'⟩ := K.exists_isotopicB_heights (g := g)
    ((contDiff_const.mul ((Real.contDiff_arctan.div_const _).add contDiff_const)).sub
      contDiff_const) fun z => by
        rw [(hgd z).deriv]
        positivity
  refine ⟨Q, hK ▸ hQ.toSphere, fun i t => ?_⟩
  have h1 := unstretch_stretch (hγ i t)
  have h2 : K i t = stretch h (boxPoint (γ i t)) := by
    rw [hK', hN, Knot.stereoProj_stereoInv]
  rw [hQ', h2, ofBoxSpace_apply]
  have h3 (j : Fin 3) := congrArg (fun p : Space => p j) h1
  ext j
  fin_cases j
  · exact h3 0
  · exact h3 1
  · have h4 : h * (Real.arctan (stretch h (boxPoint (γ i t)) 2) / Real.pi + 1 / 2) =
        (γ i t).2.2 + 1 := h3 2
    show h * (Real.arctan (stretch h (boxPoint (γ i t)) 2) / Real.pi + 1 / 2) - 1 = (γ i t).2.2
    rw [h4, add_sub_cancel_right]

/-- **The 4-manifold of a framed tangle without arcs** is the 2-handlebody of its framed link. -/
theorem exists_isTwoHandlebody_of_closed (S : FramedTangleB 0 c) (k : ℕ → ℕ) :
    ∃ (W : Handlebody 0 0) (X : Type) (_ : TopologicalSpace X)
      (_ : ChartedSpace (EuclideanHalfSpace 4) X) (_ : IsManifold (𝓡∂ 4) ∞ X)
      (_ : IsManifold (𝓡∂ 4) 1 X) (_ : T2Space X)
      (oX : Manifold.Orientation (𝓡∂ 4) X)
      (T : Fin c → Circle × EuclideanHalfSpace 3 → W.region.Body) (f : W.region.Body → X)
      (h : Fin c → ℂ × Kirby.UnknotZeroTrace.Disc → X)
      (Y : Type) (_ : TopologicalSpace Y) (_ : ChartedSpace (EuclideanHalfSpace 4) Y)
      (_ : IsManifold (𝓡∂ 4) 1 Y) (oY : Manifold.Orientation (𝓡∂ 4) Y)
      (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) c) (g : X → Y)
      (y : Y),
      W.IsBuiltFrom 0 k S ∧ W.IsTotalSpace oX T f h ∧ Kirby.IsTwoHandlebody L Y oY ∧
      L.toLink.IsotopicB (circleLink3 S.toTangleB).toSphere ∧
      (∀ j, S.selfLinking j = L.framing j) ∧
      IsLocalDiffeomorph (𝓡∂ 4) (𝓡∂ 4) ∞ g ∧ Injective g ∧ range g = {y}ᶜ ∧
      (𝓡∂ 4).IsBoundaryPoint y ∧ oX.Preserves oY g := by
  obtain ⟨W, b, ε, hW, hε, hb, hWb, hbp⟩ := exists_isBuiltFrom_bands S k
  have hWh : W.handles = ∅ := by
    rw [hW.handles_eq]
    exact eq_empty_of_forall_notMem fun φ ⟨i, hi, _⟩ => absurd hi (by simp)
  obtain ⟨X, _, _, _, _, _, o, T, f, h, hX, hT⟩ := W.exists_isTotalSpace_of_bands hb hWb
  obtain ⟨Y, _, _, _, oY, L, U, g, y, hY, hL, hU, hg, hgi, hgr, hy, hgo⟩ :=
    hX.exists_isTwoHandlebody hWh
  have hh : 0 < W.height := one_pos.trans_le W.one_le_height
  have hbox (j : Fin c) (x r : ℝ) (hr : |r| ≤ 1) :
      boxPoint (S.circle j x + (ε * r) • S.circleFrame j x) ∈ slab W.height := by
    obtain ⟨p, -, hp⟩ := hbp j x r hr
    rw [← hp]
    exact p.2.1
  -- the tube runs along the bands
  have key (j : Fin c) (t r : ℝ) (hr : |r| ≤ 1) : U j (t, r) = Knot.stereoInv (stretch W.height
      (boxPoint (S.circle j (t / (2 * Real.pi)) +
        (ε * r) • S.circleFrame j (t / (2 * Real.pi))))) := by
    obtain ⟨p, hp, hp'⟩ := hbp j (t / (2 * Real.pi)) r hr
    have h1 := hT j (t / (2 * Real.pi)) r hr
    rw [mul_div_cancel₀ _ (by positivity), ← hp] at h1
    rw [← hp', ← hU j _ r p h1, U.apply_arg_exp]
  refine ⟨W, X, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, o, T, f,
    h, Y, inferInstance, inferInstance, inferInstance, oY, L, g, y, hW, hX, hY, ?_, fun j => ?_, hg,
    hgi, hgr, hy, hgo⟩
  · obtain ⟨Q, hQ, hQ'⟩ := exists_isotopicB_toSphere hh L.toLink
      (γ := fun j t => S.circle j (t / (2 * Real.pi)))
      (fun j t => by simpa using hbox j (t / (2 * Real.pi)) 0 (by simp)) fun j t => by
        rw [← U.core]
        simpa using key j t 0 (by simp)
    rwa [show Q = circleLink3 S.toTangleB from Knot.Link.ext hQ'] at hQ
  · have hi (i : Fin 2) : |((i : ℕ) : ℝ)| ≤ 1 := by fin_cases i <;> simp
    obtain ⟨Q, hQ, hQ'⟩ := exists_isotopicB_toSphere hh (U.corePair j)
      (γ := fun i t => S.circle j (t / (2 * Real.pi)) +
        (ε * ((i : ℕ) : ℝ)) • S.circleFrame j (t / (2 * Real.pi)))
      (fun i t => hbox j _ _ (hi i)) fun i t => by
        have := key j t ((i : ℕ) : ℝ) (hi i)
        simpa [Knot.Tube.corePair] using this
    rw [S.selfLinking_eq_pushOffLinking j hε.pos fun δ hδ s t e => ?_, ← hL,
      Knot.Link.sphereLinkingNumber_eq_of_isotopic_toSphere hQ, Q.linkingNumber_cast (by decide)]
    · have hπ : 2 * Real.pi ≠ 0 := by positivity
      have h1 := GaussLinking.gaussLinking_comp_mul_left hπ (2 * Real.pi)
        (fun s => Knot.coords3 (Q 0 s)) fun t => Knot.coords3 (Q 1 t)
      rw [div_self hπ] at h1
      rw [FramedTangleB.pushOffLinking, Knot.linkingIntegral, ← h1]
      have h2 (q : ℝ × ℝ × ℝ) : Knot.coords3 (ofBoxSpace q) = q := by
        rw [ofBoxSpace_apply]
        rfl
      simp only [hQ', h2, mul_div_cancel_left₀ _ hπ, Fin.val_zero, Fin.val_one, Nat.cast_zero,
        Nat.cast_one, mul_zero, mul_one, zero_smul, add_zero]
    · have h1 := (hε.injective _ (S.mem_framing_circle j s) _ (S.mem_framing_circle j t) 0 δ
        (by simpa using hε.pos.le) (by rw [abs_of_pos hδ.1]; exact hδ.2)
        (by rw [zero_smul, add_zero]; exact e)).2
      exact hδ.1.ne h1

end FurtherNotions.RelativeHandlebody

end
