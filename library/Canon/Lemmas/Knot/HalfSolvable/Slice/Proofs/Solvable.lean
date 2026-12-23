/-
Knots with a Seifert matrix that has a suitable symplectic frame are solvable.
-/
import Canon.Lemmas.Knot.HalfSolvable.Slice.Band
import Canon.Lemmas.Knot.HalfSolvable.Slice.Entry
import Canon.Lemmas.Knot.HalfSolvable.Slice.HandlebodyProd
import Canon.Lemmas.Knot.HalfSolvable.Slice.MeridianTubes
import Canon.Lemmas.Knot.HalfSolvable.Slice.Model
import Canon.Lemmas.Knot.HalfSolvable.Slice.Proofs.CutModel
import Canon.Lemmas.Knot.HalfSolvable.Slice.Surfaces
import Canon.Lemmas.Knot.Solvable.SurfaceLagrangian

/-!
# Knots with a symplectic frame and algebraically slice knots are solvable

The meridians of the cut standard surface are carried onto half of a symplectic frame of a Seifert
surface.  The four-ball and the standard solid times the circle, glued along a band about the
surface, are then a four-manifold bounded by the zero surgery.  If the meridians have no framing,
their pushed Seifert surfaces, capped by meridian discs, are framed and duals of the tori over the
cores of the solid, which make it a `(0)`-solution.  If the meridians do not link, the capped
surfaces are disjoint, so that their classes make it a `(0.5)`-solution.

Route: `Knot.exists_homeomorph_carrier_of_frame`, `Knot.HalfSolvable.exists_model`,
`Knot.HalfSolvable.exists_surfaces_of_tubes`, `TopManifold.isSolution_of_dualSurfaces`.

## Main results

* `Knot.HalfSolvable.exists_carrierBand`: the band in the coordinates of the cut surface.
* `Knot.HalfSolvable.isSolvable_toSphere_of_frame`: the solutions.
* `Knot.IsAlgebraicallySlice.isSolvable_one`: algebraically slice knots.
-/

open Set Metric Topology CategoryTheory AlgebraicTopology
open scoped Manifold ContDiff Matrix

noncomputable section

namespace Knot

open SliceBoundary (arcPoint)
open Surface (StandardCut.carrier)
open Surface.StandardSolid (bandWidth meridianPoint meridianPoint_mem)

namespace HalfSolvable

/-- The rim of a cut model is the circle of the parameter of the knot. -/
theorem exists_rimHomeomorph {k : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    {F : Set (EuclideanSpace ℝ (Fin 3))} (hkF : k.carrier ⊆ F) {g : ℕ}
    (e : StandardCut.carrier g ≃ₜ F)
    (he : ∀ x : StandardCut.carrier g, (e x : EuclideanSpace ℝ (Fin 3)) ∈ k.carrier ↔
      (x : EuclideanSpace ℝ (Fin 3)) 0 = Surface.StandardCut.level g) :
    ∃ r : TopManifold.boundary 2 (StandardCut.carrier g) ≃ₜ Circle,
      ∀ z, (e z.1 : EuclideanSpace ℝ (Fin 3)) = k 0 (Complex.arg (r z : ℂ)) := by
  have hmem : ∀ t, k 0 t ∈ k.carrier := fun t => mem_iUnion.2 ⟨0, mem_range_self t⟩
  obtain ⟨T⟩ := Tube.nonempty k
  have hc : Continuous fun z : Circle => k 0 (Complex.arg (z : ℂ)) := by
    simpa only [Function.comp_def, id_eq, T.core] using T.isOpenEmbedding_apply_arg.continuous.comp
      (continuous_id.prodMk (continuous_const (y := (0 : ℂ))))
  let f : Circle → TopManifold.boundary 2 (StandardCut.carrier g) := fun z =>
    ⟨e.symm ⟨_, hkF (hmem (Complex.arg (z : ℂ)))⟩,
      mem_boundary_cutCarrier.2 ((he _).1 (by rw [e.apply_symm_apply]; exact hmem _))⟩
  have hf : Continuous f := (e.symm.continuous.comp (hc.subtype_mk _)).subtype_mk _
  have hfe : ∀ z, (e (f z).1 : EuclideanSpace ℝ (Fin 3)) = k 0 (Complex.arg (z : ℂ)) := fun z =>
    congrArg Subtype.val (e.apply_symm_apply _)
  have hinj : Function.Injective f := fun z z' h => by
    have h' : k 0 (Complex.arg (z : ℂ)) = k 0 (Complex.arg (z' : ℂ)) := by rw [← hfe, ← hfe, h]
    obtain ⟨-, m, hm⟩ := k.injective h'
    rw [← Circle.exp_arg z, ← Circle.exp_arg z']
    exact Circle.exp_eq_exp.2 ⟨m, by linarith⟩
  have hsur : Function.Surjective f := fun x => by
    obtain ⟨i, t, ht⟩ := mem_iUnion.1 ((he x.1).2 (mem_boundary_cutCarrier.1 x.2))
    obtain rfl : i = 0 := Subsingleton.elim _ _
    refine ⟨Circle.exp t, Subtype.ext (e.injective (Subtype.ext ?_))⟩
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp t))
    rw [hfe, ← ht, hm]
    exact (k.periodic 0).int_mul m t
  let r := hf.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨hinj, hsur⟩)
  exact ⟨r.symm, fun z => by rw [← hfe, show f (r.symm z) = z from r.apply_symm_apply z]⟩

/-- **The band in the coordinates of the cut surface.**  It ends on the tube in the arc, and over
the bands of meridians it is the normal push, which is thus one-to-one there. -/
theorem exists_carrierBand {k : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    {F : Set (EuclideanSpace ℝ (Fin 3))} {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hor : IsSeifertMatrix.IsOrientedSurface k F ν) {g : ℕ} (e : StandardCut.carrier g ≃ₜ F)
    (he : ∀ x : StandardCut.carrier g, (e x : EuclideanSpace ℝ (Fin 3)) ∈ k.carrier ↔
      (x : EuclideanSpace ℝ (Fin 3)) 0 = Surface.StandardCut.level g)
    {σ : Fin g → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hσ : ∀ i t w (hw : |w| < bandWidth g),
      σ i (t, w) = e ⟨meridianPoint i t w, meridianPoint_mem i t hw.le⟩ ∧
      ContDiffAt ℝ ∞ (σ i) (t, w) ∧ Function.Injective (fderiv ℝ (σ i) (t, w)) ∧
      σ i (t, w) ∉ k.carrier) :
    ∃ (T : Tube k.toSphere) (δ : ℝ) (β : C(StandardCut.carrier g × ℝ, T.exterior))
      (r : TopManifold.boundary 2 (StandardCut.carrier g) ≃ₜ Circle),
      T.IsZeroFramed ∧ 0 < δ ∧ IsOpenEmbedding β ∧
      (∀ z s, β (z.1, s) = T.framingTorus (r z, arcPoint s)) ∧
      (∀ q, β q ∈ range T.framingTorus →
        q.1 ∈ TopManifold.boundary 2 (StandardCut.carrier g)) ∧
      (∀ x s, (e x : EuclideanSpace ℝ (Fin 3)) ∈ meridianBands σ → (β (x, s)).1 =
        stereoInv ((e x : EuclideanSpace ℝ (Fin 3)) + (δ * (s / (1 + |s|))) • ν (e x))) ∧
      ∀ p q : F, (p : EuclideanSpace ℝ (Fin 3)) ∈ meridianBands σ →
        (q : EuclideanSpace ℝ (Fin 3)) ∈ meridianBands σ → ∀ u v : ℝ, |u| < δ → |v| < δ →
        (p : EuclideanSpace ℝ (Fin 3)) + u • ν p = q + v • ν q → p = q ∧ u = v := by
  obtain ⟨hQc, hQk, -⟩ := isCompact_meridianBands e hσ
  obtain ⟨T, δ, β, hT, hδ, -, hβ, -, hrim, htor, hQ⟩ := hor.exists_band hQc hQk one_pos
  have hkF : k.carrier ⊆ F := fun p hp => IsSurfaceWithEdgeAt.mem (hor.2.2.1 p hp) hp
  obtain ⟨r, hr⟩ := exists_rimHomeomorph hkF e he
  have heo : IsOpenEmbedding fun q : StandardCut.carrier g × ℝ => (e q.1, q.2) :=
    (e.prodCongr (Homeomorph.refl ℝ)).isOpenEmbedding
  refine ⟨T, δ, β.comp ⟨_, heo.continuous⟩, r, hT, hδ, hβ.comp heo, fun z s => Subtype.ext ?_,
    fun q hq => ?_, fun x s hx => hQ _ s hx, fun p q hp hq u v hu hv h => ?_⟩
  · have h1 := hrim (e z.1) _ s (hr z)
    have h2 := T.framingTorus_exp (Complex.arg (r z : ℂ)) (arcPoint s)
    rw [Circle.exp_arg] at h2
    rw [h2]
    exact h1.trans (by rw [arcPoint, Circle.coe_exp])
  · rw [Tube.range_framingTorus] at hq
    exact mem_boundary_cutCarrier.2 ((he _).1 (htor (e q.1) q.2 hq))
  · have key : ∀ x : ℝ, |x| < δ → δ * (x / (δ - |x|) / (1 + |x / (δ - |x|)|)) = x := fun x hx => by
      have hp : 0 < δ - |x| := by linarith
      rw [abs_div, abs_of_pos hp]
      field_simp
      ring
    have h1 : β (p, u / (δ - |u|)) = β (q, v / (δ - |v|)) :=
      Subtype.ext (by rw [hQ _ _ hp, hQ _ _ hq, key u hu, key v hv, h])
    obtain ⟨h2, h3⟩ := Prod.ext_iff.1 (hβ.injective h1)
    have h3' : u / (δ - |u|) = v / (δ - |v|) := h3
    exact ⟨h2, by rw [← key u hu, ← key v hv, h3']⟩

/-- **The solutions of a knot with a symplectic frame** of a Seifert matrix.  If the second half of
the frame has no squares, the knot is `(0)`-solvable, and if the matrix vanishes on it, the knot is
`(0.5)`-solvable. -/
theorem isSolvable_toSphere_of_frame {k : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    {F : Set (EuclideanSpace ℝ (Fin 3))} {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hor : IsSeifertMatrix.IsOrientedSurface k F ν) {g : ℕ} (hg : Surface.IsOfType F g 1 0)
    {n : ℕ} {S : Matrix (Fin n) (Fin n) ℤ} (hon : IsSeifertMatrix.OnSurface F ν S)
    (R : Matrix (Fin n) (Fin g ⊕ Fin g) ℤ)
    (hR : Rᵀ * (S - Sᵀ) * R = Matrix.fromBlocks 0 1 (-1) 0)
    (h₀ : ∀ i, (Rᵀ * S * R).toBlocks₂₂ i i = 0) :
    IsSolvable 0 k.toSphere ∧ ((Rᵀ * S * R).toBlocks₂₂ = 0 → IsSolvable 1 k.toSphere) := by
  obtain ⟨e, σ, he, hσ, hlk⟩ := exists_homeomorph_carrier_of_frame hor hg hon R hR
  obtain ⟨T, δ, β, r, hT, hδ, hβ, hrim, htor, hQ, hpush⟩ := exists_carrierBand hor e he hσ
  obtain ⟨K, Tk, ρ, τ, ⟨hρ, hρ0, hρb⟩, ⟨hτ, hτ0, hτb⟩, htube, hdisj, hpar, hlkK⟩ :=
    exists_meridianTubes hor e hσ hlk hδ hpush
  obtain ⟨W, _, j, j₂, ⟨hj, hj₂, hcov⟩, hglue, hmeet, ⟨hWc, hWman, hWconn, hWor⟩, hH1, ⟨e2⟩, i,
    hi, hirange, hisur⟩ :=
      exists_model (Surface.StandardSolid.nonempty_orientation_prodCircle g) β hβ r hrim htor
  have : T2Space W := hWman.2.1
  have hρb' : ∀ (_ : Fin g) x, ρ x ∈ Ioo (-bandWidth g) (bandWidth g) := fun a x => abs_lt.1
    ((hρb a x).trans (half_lt_self (Surface.StandardSolid.bandWidth_pos a)))
  obtain ⟨L, C, hL, hC, hLC, hd, hLL⟩ := exists_surfaces_of_tubes β hj hj₂ hcov
    (fun x y hxy => by
      obtain ⟨a, s, ha, hb, -⟩ := hmeet x y hxy
      exact ⟨by rw [ha]; exact mem_sphere_zero_iff_norm.1 (β (a, (s : ℝ))).1.2,
        by rw [hb]; exact a.2.1⟩)
    (fun a s hs => hglue a ⟨s, abs_le.1 hs⟩) K Tk (fun a => by rw [hpar, h₀]; simp)
    (fun a x => ⟨ρ x, hρb' a x⟩)
    (fun a => (isOpen_Ioo.isOpenEmbedding_subtypeVal.of_comp_iff _).1 hρ) (fun _ => hρ0)
    (fun _ y => ⟨τ y, abs_lt.1 (hτb y)⟩)
    (fun _ => (isOpen_Ioo.isOpenEmbedding_subtypeVal.of_comp_iff _).1 hτ) (fun _ => hτ0)
    (fun a t z => by
      have hw : |ρ z.re| < bandWidth g := abs_lt.2 (hρb' a z.re)
      have hm := mem_meridianBands e hσ a t (hρb a z.re).le
      rw [htube, (hσ a t _ hw).1]
      rw [(hσ a t _ hw).1] at hm
      exact (hQ _ _ hm).symm)
  have hbij := bijective_zeroSurgery_of_surjective hT i hH1 hisur
  have : Module.Free ℤ ((singularChainComplexB ℤ W).homology 1) :=
    Module.Free.of_equiv hH1.some.symm
  have hH2 : Nonempty ((singularChainComplexB ℤ W).homology 2 ≃ₗ[ℤ] (Fin g ⊕ Fin g → ℤ)) :=
    ⟨e2.trans (LinearEquiv.funCongrLeft ℤ ℤ (finSumFinEquiv.trans (finCongr (two_mul g).symm)))⟩
  refine ⟨⟨T, T.ZeroSurgerySpace, inferInstance, W, inferInstance, i, hT,
    T.isDehnSurgery_zeroSurgerySpace, TopManifold.isSolution_of_dualSurfaces i hWman hWor hi hirange
      hbij hC (fun a => hL a _) (fun a => (hLC a).symm)
      (fun a b h => ⟨(hd a b h).2, (hd b a h.symm).1.symm⟩) hH2⟩,
    fun h => ⟨T, T.ZeroSurgerySpace, inferInstance, W, inferInstance, i, hT,
      T.isDehnSurgery_zeroSurgerySpace, TopManifold.isSolution_of_dualSurfaces i hWman hWor hi
        hirange hbij (fun a => hL a _) hC hLC (fun a b hab => ⟨hLL (fun a b hab =>
          ⟨hdisj a b hab, by rw [hlkK a b hab, h]; simp⟩) a b hab, (hd a b hab).1⟩) hH2⟩⟩

end HalfSolvable

/-- **Algebraically slice knots are `(0.5)`-solvable.** -/
theorem IsAlgebraicallySlice.isSolvable_one
    {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (h : IsAlgebraicallySlice K) :
    IsSolvable 1 K := by
  obtain ⟨k, F, ν, g, S, P, hKk, hor, hg, hon, hP, h₀⟩ := h.exists_seifert_frame
  obtain ⟨R, hR, -, h22, -⟩ := Matrix.exists_symplectic_of_isotropic S P hP h₀
  exact ((HalfSolvable.isSolvable_toSphere_of_frame hor hg hon R hR fun i => by
    rw [h22, Matrix.zero_apply]).2 h22).of_isotopicB hKk

end Knot
