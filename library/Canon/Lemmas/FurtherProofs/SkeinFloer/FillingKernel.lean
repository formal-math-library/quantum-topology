/-
The relations of a filling, carried from the surgered manifold to the complement of the knot.
-/
import Canon.Lemmas.Manifold.Orientation.OpensMap
import Canon.Lemmas.Skein.CollarActionLevel
import Canon.Lemmas.Skein.SurgeryFilling.Data

/-!
# The relations of a filling

Let `c` be the core of a tube `N` in an oriented 3-manifold `M`.  A skein of the thin shell of the
tube that vanishes in the solid torus, united with a link off the tube, vanishes in `M`: these are
the relations of the filling, elements of the skein module of `M - c`.  If `M` is a surgery of a
knot of the 3-sphere, the relations of the filling are the images of the skeins `x · v` of the
complement of the knot, `x` in the ideal of the boundary torus that dies in the new solid torus.

## Main definitions and results

* `Skein.tubeShell`: the shell of a thin tube.
* `Skein.fillingRelations`: the span of the relations of the filling.
* `Skein.IsGluedTube.fillingRelations_le_map`: the relations of the filling of a surgery come from
  the complement of the knot.
* `Skein.exists_fillingMap_of_ker_le`: the kernel of the filling map, if the relations of the
  filling are all the relations.
-/

open Set Function Metric
open scoped Manifold ContDiff

noncomputable section

namespace Skein

open QuantumTorus

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {L : Knot.Link (𝓡 3) M 1}

/-- The shell of the tube of radius `exp (-ℓ)`, in the complement of the core. -/
def tubeShell (N : Knot.Tube L) (ℓ : ℝ) (x : (Circle × Circle) × ℝ) : L.complement :=
  ⟨tubeFill N (Real.exp (-ℓ)) (Lens.shell x), by
    obtain ⟨⟨a, b⟩, t⟩ := x
    obtain ⟨α, rfl⟩ := Circle.exp_surjective a
    obtain ⟨β, rfl⟩ := Circle.exp_surjective b
    show _ ∉ L.carrier
    rw [Lens.shell_exp, tubeFill_exp, N.apply_mem_carrier_iff]
    intro h
    have hc := discPoint_inverse (Real.exp_pos (-ℓ)) (Real.exp t * Real.cos β)
      (-(Real.exp t * Real.sin β))
    rw [h, smul_zero] at hc
    have h1 : Real.exp t * Real.cos β = 0 := (congrArg Complex.re hc).symm
    have h2 : -(Real.exp t * Real.sin β) = 0 := (congrArg Complex.im hc).symm
    have h3 : Real.exp t ^ 2 * (Real.sin β ^ 2 + Real.cos β ^ 2) = 0 := by
      linear_combination Real.exp t * Real.cos β * h1 - Real.exp t * Real.sin β * h2
    rw [Real.sin_sq_add_cos_sq, mul_one] at h3
    exact (pow_pos (Real.exp_pos t) 2).ne' h3⟩

/-- The shell of a tube is smooth. -/
theorem contMDiff_tubeShell (N : Knot.Tube L) (ℓ : ℝ) :
    ContMDiff (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ (tubeShell N ℓ) :=
  Manifold.contMDiff_opens_iff.2 ((contMDiff_tubeFill N _).comp Lens.contMDiff_shell)

/-- The shell of a tube is injective. -/
theorem injective_tubeShell (N : Knot.Tube L) (ℓ : ℝ) : Injective (tubeShell N ℓ) :=
  fun _ _ h => Lens.injective_shell (injective_tubeFill N (Real.exp_pos _) (congrArg Subtype.val h))

variable [IsManifold (𝓡 3) ∞ M] (oM : Manifold.Orientation (𝓡 3) M)

/-- The relations of the filling of a tube: the unions of the links off a thin tube with the
skeins of its shell that vanish in the solid torus. -/
def fillingRelations (N : Knot.Tube L) (R : Type*) [CommRing R] (A : Rˣ) :
    Submodule R (SkeinModule (oM.restrictOpens L.complement) R A) :=
  Submodule.span R {y | ∃ (ℓ : ℝ) (v : FramedLink (𝓡 3) L.complement)
    (x : SkeinAlgebra Surface.torusOrientation R A),
    Disjoint (range (tubeShell N ℓ)) (v : Set L.complement) ∧ solidTorusPush R A x = 0 ∧
    SkeinModule.unionRight (thickenedOrientation Surface.torusOrientation)
      (oM.restrictOpens L.complement) R A (tubeShell N ℓ) v x = y}

variable {oM} {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  {T : Knot.Tube K} {N : Knot.Tube L} {e : K.complement → M} {p : ℕ} {q r s : ℤ}

/-- The embedding of the complement of a knot in a surgery, as a map to the complement of the
new core. -/
def toCoreComplement (hr : range e = (L.complement : Set M)) (y : K.complement) : L.complement :=
  ⟨e y, hr.le (mem_range_self y)⟩

/-- The embedding, as a map onto the complement of the core, induces an isomorphism of skein
modules. -/
theorem bijective_map_toCoreComplement (hr : range e = (L.complement : Set M))
    (he : ContMDiff (𝓡 3) (𝓡 3) ∞ e) (hei : Injective e)
    (heo : ((Manifold.sphereOrientation 3).restrictOpens K.complement).Preserves oM e)
    (R : Type*) [CommRing R] (A : Rˣ) :
    ContMDiff (𝓡 3) (𝓡 3) ∞ (toCoreComplement hr) ∧ Injective (toCoreComplement hr) ∧
      ((Manifold.sphereOrientation 3).restrictOpens K.complement).Preserves
        (oM.restrictOpens L.complement) (toCoreComplement hr) ∧
      Bijective (SkeinModule.map ((Manifold.sphereOrientation 3).restrictOpens K.complement)
        (oM.restrictOpens L.complement) R A (toCoreComplement hr)) := by
  have hs : ContMDiff (𝓡 3) (𝓡 3) ∞ (toCoreComplement hr) := Manifold.contMDiff_opens_iff.2 he
  have hi : Injective (toCoreComplement hr) := fun _ _ h => hei (congrArg Subtype.val h)
  have ho : ((Manifold.sphereOrientation 3).restrictOpens K.complement).Preserves
      (oM.restrictOpens L.complement) (toCoreComplement hr) := fun x =>
    Manifold.Orientation.PreservesAt.of_comp_left (g := (Subtype.val : L.complement → M))
      (oM.restrictOpens_preserves L.complement _) (heo x)
      ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)
      (hs.mdifferentiableAt (by simp))
  refine ⟨hs, hi, ho, ?_⟩
  have hloc : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (toCoreComplement hr) := fun x =>
    Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint (Filter.Eventually.of_forall hs)
      ⟨injective_mfderiv_of_preservesAt (ho x), surjective_mfderiv_of_preservesAt (ho x)⟩
  exact (SkeinModule.mapEquiv (R := R) (A := A) (hloc.diffeomorphOfBijective
    ⟨hi, fun y => (hr.ge y.2).imp fun _ hx => Subtype.ext hx⟩) ho).bijective

namespace IsGluedTube

variable (h : IsCollarOfEnd Surface.torusOrientation
    ((Manifold.sphereOrientation 3).restrictOpens K.complement) (tubeCollar T.conj))
  (he : ContMDiff (𝓡 3) (𝓡 3) ∞ e)
  (heo : ((Manifold.sphereOrientation 3).restrictOpens K.complement).Preserves oM e)

include h he heo in
/-- The shell of the new tube preserves orientation. -/
theorem preserves_tubeShell (hg : IsGluedTube T N e p q r s) (ℓ : ℝ) :
    (thickenedOrientation Surface.torusOrientation).Preserves (oM.restrictOpens L.complement)
      (tubeShell N.conj ℓ) := fun x =>
  Manifold.Orientation.PreservesAt.of_comp_left (g := (Subtype.val : L.complement → M))
    (oM.restrictOpens_preserves L.complement _)
    ((hg.preserves_tubeFill h he heo ℓ _).comp (Lens.preserves_shell x)
      ((contMDiff_tubeFill _ _).mdifferentiableAt (by simp))
      (Lens.contMDiff_shell.mdifferentiableAt (by simp)))
    ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)
    ((contMDiff_tubeShell _ _).mdifferentiableAt (by simp))

include he heo in
/-- The union of a link off the new tube with a skein of its shell is the image of the action of
the boundary torus. -/
theorem unionRight_eq_map_collarAction (hg : IsGluedTube T N e p q r s)
    (hr : range e = (L.complement : Set M)) (hei : Injective e) (R : Type*) [CommRing R] (A : Rˣ)
    {ℓ : ℝ} {v : FramedLink (𝓡 3) L.complement} {v' : FramedLink (𝓡 3) K.complement}
    (hv : (v : Set L.complement) = toCoreComplement hr '' (v' : Set K.complement))
    (hd : Disjoint (range (tubeShell N.conj ℓ)) (v : Set L.complement))
    (x : SkeinAlgebra Surface.torusOrientation R A) :
    SkeinModule.unionRight (thickenedOrientation Surface.torusOrientation)
        (oM.restrictOpens L.complement) R A (tubeShell N.conj ℓ) v
        (SkeinModule.map (thickenedOrientation Surface.torusOrientation)
          (thickenedOrientation Surface.torusOrientation) R A (Lens.gluing q s p r) x) =
      SkeinModule.map ((Manifold.sphereOrientation 3).restrictOpens K.complement)
        (oM.restrictOpens L.complement) R A (toCoreComplement hr)
        (collarAction h R A x
          (SkeinModule.mk ((Manifold.sphereOrientation 3).restrictOpens K.complement) R A v')) := by
  set col := tubeCollar T.conj with hcol
  have hsh : ∀ w, tubeShell N.conj ℓ (Lens.gluing q s p r w) =
      toCoreComplement hr (col (w.1, fillHeight ℓ w.2)) :=
    fun w => Subtype.ext (hg.tubeFill_shell_gluing ℓ w)
  have hoff : Disjoint (col '' {w | w.2 ∈ Ioi ℓ}) (v' : Set K.complement) := by
    refine disjoint_left.2 ?_
    rintro _ ⟨⟨w, τ⟩, hτ, rfl⟩ hw
    have hpos : 0 < Real.exp (2 * (τ - ℓ)) - 1 :=
      sub_pos.2 (Real.one_lt_exp_iff.2 (by linarith [show ℓ < τ from hτ]))
    have hτ' : fillHeight ℓ (Real.log (Real.exp (2 * (τ - ℓ)) - 1) / 2) = τ := by
      rw [fillHeight, mul_div_cancel₀ _ (two_ne_zero), Real.exp_log hpos, sub_add_cancel,
        Real.log_exp]
      ring
    refine disjoint_left.1 hd (mem_range_self (Lens.gluing q s p r
      (w, Real.log (Real.exp (2 * (τ - ℓ)) - 1) / 2))) ?_
    rw [hsh, hv]
    simp only [hτ']
    exact mem_image_of_mem _ hw
  induction x using SkeinModule.induction_on with
  | hadd y z hy hz => simp only [map_add, LinearMap.add_apply, hy, hz]
  | hsmul c y hy => simp only [map_smul, LinearMap.smul_apply, hy]
  | hmk L₁ =>
    obtain ⟨hs, hi, ho, -⟩ := bijective_map_toCoreComplement hr he hei heo R A
    obtain ⟨L', hL', hact⟩ := h.exists_collarAction_mk_level R A (c := max 1 (ℓ + 1))
      (le_max_left _ _) L₁ (L₂ := v') (hoff.mono_left (image_mono fun w hw =>
        (lt_add_one ℓ).trans_le ((le_max_right 1 (ℓ + 1)).trans hw)))
    have hlc := Collar.contMDiff_level h.1.contMDiff (contDiff_fillHeight ℓ)
    have hli := Collar.injective_level h.2.1 (deriv_fillHeight_pos ℓ)
    have hlo := Collar.preserves_level h.1.contMDiff h.2.2.1 (contDiff_fillHeight ℓ)
      (deriv_fillHeight_pos ℓ)
    set L'' := (L₁.map fun w => col (w.1, fillHeight ℓ w.2)).union v'
    have hL'' : (L'' : Set K.complement) =
        (fun w => col (w.1, fillHeight ℓ w.2)) '' (L₁ : Set ((Circle × Circle) × ℝ)) ∪
          (v' : Set K.complement) :=
      FramedLink.coe_map_union hlc hli hlo L₁ (hoff.mono_left
        (Collar.range_level_subset (S := Ioi ℓ) (lt_fillHeight ℓ)))
    rw [hact, Collar.mk_eq_of_level_family R A h.1.contMDiff h.2.1 h.2.2.1
      (Collar.contDiff_lift_add _) (contDiff_fillHeight ℓ) (Collar.deriv_lift_add_pos _)
      (deriv_fillHeight_pos ℓ) (S := Ioi ℓ) (fun u t => ?_) hoff L₁ hL' hL'']
    · rw [SkeinModule.map_mk (Lens.contMDiff_gluing q s p r) (Lens.injective_gluing hg.det_gluing)
        (Lens.preserves_gluing hg.det_gluing), SkeinModule.map_mk hs hi ho]
      refine SkeinModule.unionRight_mk_of_coe_eq (contMDiff_tubeShell _ _)
        (injective_tubeShell _ _) (hg.preserves_tubeShell h he heo ℓ) hd ?_
      rw [FramedLink.coe_map hs hi ho, hL'', image_union, hv,
        FramedLink.coe_map (Lens.contMDiff_gluing q s p r) (Lens.injective_gluing hg.det_gluing)
          (Lens.preserves_gluing hg.det_gluing), image_image, image_image]
      simp only [hsh]
    · have hlt := Height.lt_mix (h₀ := fun t => Collar.lift t + max 1 (ℓ + 1)) (h₁ := fillHeight ℓ)
        (show ℓ < Collar.lift t + max 1 (ℓ + 1) by
          linarith [Collar.one_lt_lift t, le_max_right 1 (ℓ + 1)]) (lt_fillHeight ℓ t) u
      show ℓ < _
      linarith

include he heo in
/-- The relations of the filling are the images of the skeins `x · v` of the complement of the
knot with `x` in the ideal of the boundary torus that dies in the new solid torus. -/
theorem fillingRelations_le_map (hg : IsGluedTube T N e p q r s)
    (hr : range e = (L.complement : Set M)) (hei : Injective e) (R : Type*) [CommRing R] (A : Rˣ) :
    fillingRelations oM N.conj R A ≤ (Submodule.span R {y : KnotSkeinModule K R A | ∃ x v,
        solidTorusClass R A (torusGluing R A q s p r x) = 0 ∧
          peripheralAction h R A x v = y}).map
      (SkeinModule.map ((Manifold.sphereOrientation 3).restrictOpens K.complement)
        (oM.restrictOpens L.complement) R A (toCoreComplement hr)) := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨ℓ, v, x, hd, hx, rfl⟩
  obtain ⟨hs, -, ho, -⟩ := bijective_map_toCoreComplement hr he hei heo R A
  obtain ⟨n, b, hb, hbv⟩ := v.exists_bands
  obtain ⟨v', hv'⟩ := hb.exists_framedLink_image_eq hs (fun _ _ h => hei (congrArg Subtype.val h))
    (fun y => ⟨injective_mfderiv_of_preservesAt (ho y), surjective_mfderiv_of_preservesAt (ho y)⟩)
    fun y _ => (hr.ge y.2).imp fun _ hx => Subtype.ext hx
  have hdet : -r * -q - s * (p : ℤ) = -1 := by linarith [hg.det]
  have hinv : Lens.gluing q s p r ∘ Lens.gluing (-r) s p (-q) = id := funext fun w => by
    have := Lens.gluing_gluing hdet w
    rwa [neg_neg, neg_neg] at this
  set x' := SkeinModule.map (thickenedOrientation Surface.torusOrientation)
    (thickenedOrientation Surface.torusOrientation) R A (Lens.gluing (-r) s p (-q)) x with hx'
  have hxx : SkeinModule.map (thickenedOrientation Surface.torusOrientation)
      (thickenedOrientation Surface.torusOrientation) R A (Lens.gluing q s p r) x' = x := by
    rw [hx', ← LinearMap.comp_apply, ← SkeinModule.map_comp (Lens.contMDiff_gluing q s p r)
      (Lens.injective_gluing hg.det_gluing) (Lens.preserves_gluing hg.det_gluing)
      (Lens.contMDiff_gluing (-r) s p (-q)) (Lens.injective_gluing hdet)
      (Lens.preserves_gluing hdet), hinv, SkeinModule.map_id]
    rfl
  refine ⟨_, Submodule.subset_span
    ⟨torusIdentification R A x', SkeinModule.mk _ R A v', ?_, rfl⟩, ?_⟩
  · obtain ⟨Φ, hΦ⟩ := Lens.exists_linearEquiv_solidTorusSkein R A (torusIdentification R A)
      (torusIdentification_torusThreaded R A)
    rw [← Φ.map_eq_zero_iff, solidTorusClass_apply, ← torusIdentification_map_gluing R A
      hg.det_gluing, hΦ, hxx]
    exact hx
  · rw [← hxx, hg.unionRight_eq_map_collarAction h he heo hr hei R A (hbv.trans hv'.symm) hd]
    show SkeinModule.map _ _ R A _ (collarAction h R A ((torusIdentification R A).symm
      (torusIdentification R A x')) _) = _
    rw [(torusIdentification R A).symm_apply_apply]

end IsGluedTube

/-- **The kernel of the filling map.**  If the relations of the filling are all the relations in
a surgery of a knot, then the kernel of the filling map is spanned by the skeins `x · v` with `x`
in the ideal of the boundary torus that dies in the new solid torus. -/
theorem exists_fillingMap_of_ker_le
    (hM : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T ![(p : ℤ)] ![q] oM)
    (R : Type*) [CommRing R] (A : Rˣ)
    (hker : ∀ (L : Knot.Link (𝓡 3) M 1) (N : Knot.Tube L),
      (∀ ℓ, (thickenedOrientation annulusOrientation).Preserves oM (tubeFill N (Real.exp (-ℓ)))) →
        LinearMap.ker (SkeinModule.map (oM.restrictOpens L.complement) oM R A Subtype.val) ≤
          fillingRelations oM N R A) :
    ∃ (h : IsCollarOfEnd Surface.torusOrientation
        ((Manifold.sphereOrientation 3).restrictOpens K.complement) (tubeCollar T.conj))
      (ε : KnotSkeinModule K R A →ₗ[R] SkeinModule oM R A) (r s : ℤ),
      s * p - q * r = 1 ∧ Surjective ε ∧
      LinearMap.ker ε ≤ Submodule.span R {y | ∃ x v,
        solidTorusClass R A (torusGluing R A q s p r x) = 0 ∧ peripheralAction h R A x v = y} := by
  obtain ⟨e, L, N, r, s, hg, he, hei, heo, hr⟩ := hM.exists_gluedTube
  have h := T.isCollarOfEnd_tubeCollar_conj hM.2.1
  refine ⟨h, SkeinModule.map _ oM R A e, r, s, hg.det,
    SkeinModule.surjective_map_of_range_eq_complement N he hei heo hr R A, fun v hv => ?_⟩
  obtain ⟨hs, hi, ho, hb⟩ := bijective_map_toCoreComplement hr he hei heo R A
  have hc : SkeinModule.map ((Manifold.sphereOrientation 3).restrictOpens K.complement) oM R A e =
      (SkeinModule.map (oM.restrictOpens L.complement) oM R A Subtype.val).comp
        (SkeinModule.map ((Manifold.sphereOrientation 3).restrictOpens K.complement)
          (oM.restrictOpens L.complement) R A (toCoreComplement hr)) :=
    SkeinModule.map_comp contMDiff_subtype_val Subtype.val_injective
      (oM.restrictOpens_preserves L.complement) hs hi ho
  obtain ⟨w, hw, hwv⟩ := hg.fillingRelations_le_map h he heo hr hei R A
    (hker L N.conj (hg.preserves_tubeFill h he heo)
      (LinearMap.mem_ker.2 ((LinearMap.congr_fun hc v).symm.trans hv)))
  exact hb.1 hwv ▸ hw

end Skein

end
