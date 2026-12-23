/-
The complement of the figure-eight knot as a gluing of two ideal tetrahedra.
-/
import Canon.Geometry.Hyperbolic.FigureEight
import Canon.Lemmas.Links2.HyperbolicGluing

/-!
# The complement of the figure-eight knot as a gluing of ideal tetrahedra

Two positive ideal tetrahedra can be glued by isometries as in the complement of the figure-eight
knot. Two places of the tetrahedra are used as examples.

## Main statements

* `Published2.HyperbolicGluing.exists_figureEight_shapes`: a gluing of two tetrahedra with arbitrary
  edge invariants.
* `Published2.HyperbolicGluing.exists_figureEight_placed`: a gluing of two regular tetrahedra that
  are laid side by side. -/

namespace Published2.HyperbolicGluing

open Hyperbolic IdealTetrahedron
open scoped OnePoint

/-- Two positive ideal tetrahedra can be glued by isometries as in the complement of the
figure-eight knot. -/
theorem exists_gluing_figureEight {v : Fin 2 → Fin 4 → OnePoint ℂ}
    (hv : ∀ t, Function.Injective (v t)) (h : ∀ t, 0 < (Hyperbolic.shapeParameter (v t)).im) :
    ∃ G : HyperbolicGluing (Fin 2),
      G.toTetrahedralGluing = FigureEightKnot.gluing ∧ G.idealVertex = v := by
  refine exists_hyperbolicGluing _ hv (fun t => (h t).ne') fun f => ?_
  have : Equiv.Perm.sign (FigureEightKnot.gluing.vertexMap f) = -1 := by
    revert f
    decide
  simp [this, h]

/-- The tetrahedra can have any edge invariants `z` and `w` with positive imaginary part. -/
theorem exists_figureEight_shapes {z w : ℂ} (hz : 0 < z.im) (hw : 0 < w.im) :
    ∃ G : HyperbolicGluing (Fin 2), G.toTetrahedralGluing = FigureEightKnot.gluing ∧
      G.idealVertex = ![![∞, (0 : ℂ), (1 : ℂ), z], ![∞, (1 : ℂ), w, (0 : ℂ)]] := by
  have hw1 : 1 - w ≠ 0 := fun h => by simp [← sub_eq_zero.1 h] at hw
  have hv := injective_vertices hw.ne'
  refine exists_gluing_figureEight (fun t => ?_) fun t => ?_
  · fin_cases t
    · exact injective_vertices hz.ne'
    · intro i j h
      have e : ∀ i, ![∞, ((1 : ℂ) : OnePoint ℂ), (w : OnePoint ℂ), ((0 : ℂ) : OnePoint ℂ)] i =
          ![∞, ((0 : ℂ) : OnePoint ℂ), ((1 : ℂ) : OnePoint ℂ), (w : OnePoint ℂ)]
            (![0, 2, 3, 1] i) := by
        intro i
        fin_cases i <;> rfl
      have := hv ((e i).symm.trans (h.trans (e j)))
      clear h
      revert i j
      decide
  · fin_cases t
    · exact (congrArg Complex.im (shapeParameter_infty_zero_one z)).symm ▸ hz
    · refine (congrArg Complex.im (shapeParameter_infty 1 w 0)).symm ▸ ?_
      rw [zero_sub, ← neg_sub 1 w, neg_div_neg_eq, one_div, Complex.inv_im]
      simpa using div_pos hw (Complex.normSq_pos.2 hw1)

/-- The dihedral angles of the two tetrahedra are `π / 3` if their edge invariants are `ω`. -/
theorem dihedralAngle_omega (t : Fin 2) {a b : Fin 4} (hab : a ≠ b) :
    dihedralAngle ((![![∞, ((0 : ℂ) : OnePoint ℂ), ((1 : ℂ) : OnePoint ℂ),
      ((⟨1 / 2, √3 / 2⟩ : ℂ) : OnePoint ℂ)], ![∞, ((1 : ℂ) : OnePoint ℂ),
      ((⟨1 / 2, √3 / 2⟩ : ℂ) : OnePoint ℂ), ((0 : ℂ) : OnePoint ℂ)]] :
        Fin 2 → Fin 4 → OnePoint ℂ) t) a b = Real.pi / 3 := by
  have hω : 0 < (⟨1 / 2, √3 / 2⟩ : ℂ).im := by positivity
  have key : ∀ {a b : Fin 4}, a ≠ b → edgeInvariant ![∞, ((0 : ℂ) : OnePoint ℂ),
      ((1 : ℂ) : OnePoint ℂ), ((⟨1 / 2, √3 / 2⟩ : ℂ) : OnePoint ℂ)] a b = ⟨1 / 2, √3 / 2⟩ :=
    fun hab => (edgeInvariant_infty_zero_one hω hab).trans (edgeParameters_omega _)
  rw [← arg_omega, dihedralAngle]
  refine congrArg _ ?_
  fin_cases t
  · exact key hab
  · let σ : Equiv.Perm (Fin 4) := ⟨![0, 2, 3, 1], ![0, 3, 1, 2], by decide, by decide⟩
    have e : ![∞, ((1 : ℂ) : OnePoint ℂ), ((⟨1 / 2, √3 / 2⟩ : ℂ) : OnePoint ℂ),
        ((0 : ℂ) : OnePoint ℂ)] = ![∞, ((0 : ℂ) : OnePoint ℂ), ((1 : ℂ) : OnePoint ℂ),
          ((⟨1 / 2, √3 / 2⟩ : ℂ) : OnePoint ℂ)] ∘ σ := by
      funext i
      fin_cases i <;> rfl
    change edgeInvariant ![∞, ((1 : ℂ) : OnePoint ℂ), ((⟨1 / 2, √3 / 2⟩ : ℂ) : OnePoint ℂ),
        ((0 : ℂ) : OnePoint ℂ)] a b = _
    rw [e, edgeInvariant_comp_perm ((isIdealTetrahedron_iff_im_ne_zero _).2
      ⟨injective_vertices hω.ne', by rw [shapeParameter_infty_zero_one]; exact hω.ne'⟩) σ hab]
    exact key (σ.injective.ne hab)

/-- The two tetrahedra can be regular ones that are laid side by side, with the vertices `∞`, `0`,
`1`, `ω` and `∞`, `1`, `ω`, `ω + 1`. -/
theorem exists_figureEight_placed {ω : ℂ} (hω : ω = ⟨1 / 2, √3 / 2⟩) :
    ∃ G : HyperbolicGluing (Fin 2), G.toTetrahedralGluing = FigureEightKnot.gluing ∧
      G.idealVertex = ![![∞, (1 : ℂ), ω, (0 : ℂ)], ![ω, ∞, (ω + 1 : ℂ), (1 : ℂ)]] := by
  have h2 : ω * (ω - 1) = -1 := hω ▸ omega_mul
  have hpos : 0 < ω.im := by
    rw [hω]
    positivity
  have h0 : ω ≠ 0 := by
    rintro rfl
    simp at hpos
  have h1 : ω ≠ 1 := by
    rintro rfl
    simp at hpos
  have h3 : -1 / (ω - 1) = ω := (div_eq_iff (sub_ne_zero.2 h1)).2 h2.symm
  refine exists_gluing_figureEight (fun t => ?_) fun t => ?_
  · fin_cases t
    · intro i j h
      fin_cases i <;> fin_cases j <;> simp [h0, h0.symm, h1, h1.symm] at h ⊢
    · intro i j h
      fin_cases i <;> fin_cases j <;> simp [h0, h1, h1.symm] at h ⊢
  · have key : ∀ t, Hyperbolic.shapeParameter ((![![∞, ((1 : ℂ) : OnePoint ℂ), (ω : OnePoint ℂ),
        ((0 : ℂ) : OnePoint ℂ)], ![(ω : OnePoint ℂ), ∞, ((ω + 1 : ℂ) : OnePoint ℂ),
        ((1 : ℂ) : OnePoint ℂ)]] : Fin 2 → Fin 4 → OnePoint ℂ) t) = ω := by
      intro t
      fin_cases t <;> simp [Hyperbolic.shapeParameter]
      · rwa [← neg_sub ω 1, ← one_div, one_div_neg_eq_neg_one_div, ← neg_div]
      · exact h3
    rw [key]
    exact hpos

/-- The point of height `1` over `1 / 2` is on the face with the vertices `∞`, `0`, `1` only. -/
theorem mem_face_placed_iff {ω : ℂ} (hω : 0 < ω.im) (b : Fin 4) :
    Hyperbolic.UpperHalfSpace.mk (1 / 2) 1 one_pos ∈
      face ![∞, ((1 : ℂ) : OnePoint ℂ), (ω : OnePoint ℂ), ((0 : ℂ) : OnePoint ℂ)] b ↔ b = 2 := by
  constructor
  · rintro ⟨c, -, hb, e⟩
    have h1 := congrArg Complex.im (congrFun (congrFun e 0) 1)
    have h2 := congrArg Complex.re (congrFun (congrFun e 0) 1)
    have h3 := congrArg Complex.re (congrFun (congrFun e 1) 1)
    have h4 := congrArg Complex.re (congrFun (congrFun e 0) 0)
    simp [HalfSpaceAux.herm, Fin.sum_univ_four, idealPointMatrix, hω.ne'] at h1 h2 h3 h4
    rw [h1] at h2 h3 h4
    norm_num at h2 h3 h4
    have : ∀ i, c i = 0 → i = 2 := by
      intro i hi
      fin_cases i
      · exact absurd hi (by simp; linarith)
      · exact absurd hi (by simp; linarith)
      · rfl
      · exact absurd hi (by simp; linarith)
    exact this b hb
  · rintro rfl
    refine ⟨![3 / 4, 1 / 2, 0, 1 / 2], fun i => by fin_cases i <;> norm_num, rfl, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [HalfSpaceAux.herm, Fin.sum_univ_four, idealPointMatrix, Complex.conj_ofNat] <;> norm_num

end Published2.HyperbolicGluing
