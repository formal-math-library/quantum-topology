/-
Monopole Floer groups vanish above the top degree of a surface.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.DualCollar
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Bordism.EmptyNeck
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Floer.EmptyData
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Reduction.Homology
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Trace.Caps
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Trace.Isomorphism
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Trace.Parallel
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Trace.Proofs.Exists
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Trace.Proofs.OuterDegrees
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Trace.Proofs.Parts

/-!
# Above the top degree of a surface

Two parallel copies of a surface have tubes in the cylinder over a three-manifold.  Their boundaries
are products of the surface and the circle, which have data without critical points if the first
Chern class is larger on the surface than the genus allows.  So the cylinder, whose map is the
identity, belongs to the zero map.

## Main result

* `FurtherProofs.MonopoleKnot.Values.subsingleton_of_lt_abs`
-/

open scoped Manifold ContDiff Polynomial
open Set Manifold Topology Function MonopoleFloer SeibergWitten
open Manifold3 (realLine)
open FurtherProofs.PropertyP (IsCircleMap exists_isCollar)

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot InstantonKnot.Join

/-- A map which is dual to a surface in a collar has the class of a map which is dual to a parallel
copy of the surface. -/
private theorem exists_isDual_parallel {S Y : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [CompactSpace S] [TopologicalSpace Y] [T2Space Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] {w : S × ℝ → Y} (hw : IsOpenEmbedding w)
    (hw' : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ w) {θ : Y → ℂ} (hθ : IsDual θ w)
    {a : ℝ → ℝ} (ha : Continuous a) (hm : StrictMono a) (h0 : a 0 = 0) {c : ℝ} (hc : |c| ≤ 1) :
    ∃ D : Y → ℂ, IsCircleMap D ∧ IsDual D (fun p : S × ℝ => w (p.1, a p.2 + c)) ∧
      SameClassOn univ θ D := by
  have h1 : IsOpenEmbedding fun p : S × ℝ => w (p.1, p.2 + c) :=
    hw.comp ((Homeomorph.refl S).prodCongr (Homeomorph.addRight c)).isOpenEmbedding
  obtain ⟨D, hD, hD', -⟩ := exists_isDual h1 (isLocalDiffeomorph_comp_stretch hw' (.refl (𝓡 2) S ∞)
    (contDiff_id.add contDiff_const) fun t => by simp) one_pos
  refine ⟨D, hD', ⟨hD.continuous, hD.norm_eq_one, fun y => ?_, fun p => ?_, fun p => ?_⟩, ?_⟩
  · simpa only [h0] using hD.eq_one_iff y
  · have h := (ha.continuousWithinAt (s := Ioi 0) (x := 0)).tendsto_nhdsWithin (t := Ioi 0)
      fun t ht => h0 ▸ hm ht
    rw [h0] at h
    exact h.eventually (hD.im_pos p)
  · have h := (ha.continuousWithinAt (s := Iio 0) (x := 0)).tendsto_nhdsWithin (t := Iio 0)
      fun t ht => h0 ▸ hm ht
    rw [h0] at h
    exact h.eventually (hD.im_neg p)
  -- both have the class of a map which goes round once along the collar
  let h (x : ℝ) : ℝ := Real.pi * (1 + max (-1) (min 1 x))
  have h2 : Continuous h := by fun_prop
  have h3 (x : ℝ) (hx : x ≤ -1) : h x = 0 := by
    simp [h, min_eq_right (show x ≤ 1 by linarith), max_eq_left hx]
  have h4 (x : ℝ) (hx : 1 ≤ x) : h x = 2 * Real.pi := by
    simp only [h, min_eq_left hx, max_eq_right (show (-1 : ℝ) ≤ 1 by norm_num)]
    ring
  obtain ⟨hc1, hc2⟩ := abs_le.1 hc
  refine (sameClassOn_extend_collar hw hθ h2 le_rfl h3 h4).trans (.symm ?_)
  convert sameClassOn_extend_collar h1 hD (h := fun x => h (x + c)) (by fun_prop)
    (T := 2) one_le_two (fun x hx => h3 _ (by linarith)) fun x hx => h4 _ (by linarith) using 1
  ext1 y
  by_cases hy : y ∈ range w
  · obtain ⟨p, rfl⟩ := hy
    have h5 := h1.injective.extend_apply (fun x : S × ℝ => Complex.exp (h (x.2 + c) * Complex.I))
      (fun _ => 1) (p.1, p.2 - c)
    simp only [sub_add_cancel] at h5
    rw [hw.injective.extend_apply, h5]
  · rw [extend_apply' _ _ _ hy, extend_apply' _ _ _ fun ⟨p, hp⟩ => hy ⟨_, hp⟩]

/-- **The monopole Floer groups vanish** where the first Chern class is larger on a surface than its
genus allows. -/
theorem Values.subsingleton_of_lt_abs (V : Values) {Y : Type} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
    [ConnectedSpace Y] (o : Manifold.Orientation (𝓡 3) Y) {s : Manifold.VectorFieldClass (𝓡 3) Y}
    {θ : Y → ℂ} {h : ℕ} {k : ℤ} (hF : Surface.IsOfType {y | θ y = 1} h 0 0) (hh : 1 ≤ h)
    (hreg : ∀ y, θ y = 1 → mfderiv (𝓡 3) 𝓘(ℝ, ℂ) θ y ≠ 0) (hs : HasChernValue o s θ k)
    (hk : 2 * h - 2 < |k|) {A : ModuleCat.{0} ℤ[X]} (hA : IsCheckHomology o s A) :
    Subsingleton A := by
  obtain ⟨-, -, -, -, -, -, -, hθ, h1, -⟩ := id hs
  have hk0 : k ≠ 0 := by
    rintro rfl
    simp at hk
    omega
  obtain ⟨e, he, N, m, ho, ⟨hv, hvs⟩, -, ⟨f⟩⟩ := exists_floerData hk0 hs hA
  suffices Subsingleton (Homology (boundary fun _ : Fin 1 => N)) from
    have := subsingleton_matrixModuleHomology (v := m)
      N.nonempty_homology_equiv.some.symm.toEquiv.subsingleton
    f.symm.toEquiv.subsingleton
  -- the surface and two parallel copies
  have := hF.connectedSpace
  obtain ⟨S, _, _, _, _, _, _, J, ρ, hJ, hρ⟩ :=
    exists_isCollar hθ h1 hreg (isConnected_iff_connectedSpace.2 ‹_›)
  obtain ⟨hw, hw', hθw⟩ := hJ.exists_openCollar hρ hθ.continuous h1
  obtain ⟨oS, hoS⟩ := exists_orientation_of_collar o hw
  have hS : Surface.IsOfType S h 0 0 := hF.of_homeomorph hJ.nonempty_homeomorph.some.symm
  obtain ⟨Y', _, _, _, _, o', u, v, Ψ, a, hΨ, ha, hm, ha0, hu⟩ :=
    exists_isCrossing_parallel hw' hw hoS
  -- the tubes
  obtain ⟨K, oK, q, c, η, hK, hq, hc, hη, hηq, hemp⟩ := exists_emptyData oS hS hh
  obtain ⟨t⟩ := nonempty_tubeCut hΨ hK hq hc
  have hY : (FramedSlice.mk Y e he).metric.IsOriented o :=
    ⟨finrank_euclideanSpace_fin, fun x => if_pos ⟨_, funext fun i => by
      rw [Module.Basis.reindex_apply, IsLocalFrameOn.toBasisAt_coe]
      rfl, ho x⟩⟩
  have hd : IsDivision (N := fun _ : Fin 1 => FramedSlice.mk Y e he) o fun _ y => y :=
    ⟨fun _ => (Diffeomorph.refl (𝓡 3) Y ∞).isLocalDiffeomorph, fun _ => ⟨o, hY, o.preservesAt_id⟩,
      fun p p' h => Sigma.ext (Subsingleton.elim _ _) (heq_of_eq h), fun y => ⟨⟨0, y⟩, rfl⟩⟩
  obtain ⟨L, hL⟩ := t.exists_isOuter hΨ hd
  obtain ⟨C, R, l, l', g, hC, hC'⟩ := TubeCut.exists_isClosure_inner hΨ hd hL
  obtain ⟨X, b, g', hX, hX'⟩ := hd.exists_isCylinder t.isOriented (b := far + 2)
    (add_pos (Real.exp_pos _) two_pos)
  refine V.subsingleton_homology hX hC (hX'.isDiffeomorphism hC'
    (fun i => ⟨0, le_rfl, fun p _ => Prod.ext (by dsimp only; ring) rfl⟩)
    fun i => ⟨0, le_rfl, fun p _ => Prod.ext (by dsimp only; ring) rfl⟩) (N := fun _ => N)
    fun B hB z hz => ?_
  -- the values on the boundaries of the tubes
  obtain ⟨b, hz⟩ : ∃ b : Bool, B.bundle.HasField (Y := K)
      (bif b then (L.incoming 0).map else (L.outgoing 0).map) z :=
    hz.elim (fun h => ⟨false, h⟩) fun h => ⟨true, h⟩
  obtain ⟨D, hD, hDu, hθD⟩ := exists_isDual_parallel hw' hw hθw ha hm ha0
    (c := bif b then 0 else 1) (by cases b <;> simp)
  have h2 := hL.sum_degree_eq hΨ hK hc hd (fun _ => hY) hB hD (by simpa only [hu] using hDu) hη hηq
    hz
  rw [Fin.sum_univ_one] at h2
  have h3 := hasChernValue_eq_degree hs he ho hv hvs N.contMDiff_field
  rw [FramedSlice.degree_congr (Y := FramedSlice.mk Y e he) hY N.contMDiff_field N.field_ne_zero
    ⟨hθ, h1⟩ hD hθD, h2] at h3
  obtain ⟨E, rfl, hE⟩ := hemp z hz.1 hz.2.1 (by
    have h4 : (2 * h - 2 : ℝ) < |(k : ℝ)| := by exact_mod_cast hk
    rw [h3, abs_mul, abs_two] at h4
    linarith)
  exact ⟨E, .of_isRelativeVectorField ⟨hz.1.continuous, hz.2.1, fun x hx => by
    simp [ModelWithCorners.Boundaryless.boundary_eq_empty] at hx⟩, hE⟩

end FurtherProofs.MonopoleKnot
