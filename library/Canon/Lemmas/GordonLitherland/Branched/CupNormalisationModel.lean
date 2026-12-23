/-
The cup product of the coboundaries of two winding cochains on the cube of dimension four.
-/
import Canon.Lemmas.AlgebraicTopology.BoxChain
import Canon.Lemmas.GordonLitherland.Branched.CupNormalisationWinding

/-!
# The model of the cup product of two winding cochains

In `ℝ⁴ = ℂ × ℂ` let `a` be a `1`-cochain which is a cocycle off the plane over the point
`4/5 + 3/5 i` of the first factor and winds once around it, and let `b` come from a cochain of
the second factor which is a cocycle off `2/5 + 1/5 i` and winds once around that point.  Then
`δa ∪ δb` takes the value `1` on the unit cube.

## Main results

* `Knot.GordonLitherland.coboundary_triangle_eq_of_circle`: a cochain of the punctured plane is
  determined there by its value on a circle.
* `Knot.GordonLitherland.linearCombination_cup_boxChain_eq_one`: the model computation.
-/

open CategoryTheory Simplicial Opposite SingularSimplex AlgebraicTopology Set

noncomputable section

namespace Knot.GordonLitherland

/-- The first complex coordinate of `ℝ⁴`. -/
def firstPair : C(EuclideanSpace ℝ (Fin 4), ℂ) where
  toFun q := (q 0 : ℂ) + q 1 * Complex.I

/-- The second complex coordinate of `ℝ⁴`. -/
def secondPair : C(EuclideanSpace ℝ (Fin 4), ℂ) where
  toFun q := (q 2 : ℂ) + q 3 * Complex.I

/-- The plane as the complex numbers. -/
def planeComplex : C(EuclideanSpace ℝ (Fin 2), ℂ) where
  toFun u := (u 0 : ℂ) + u 1 * Complex.I

/-- The point over `v` with the second coordinate `2/5 + 1/5 i`. -/
def sliceMap : C(ℂ, EuclideanSpace ℝ (Fin 4)) where
  toFun v := !₂[v.re, v.im, 2 / 5, 1 / 5]
  continuous_toFun := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i <;> simp <;> fun_prop

/-- The first coordinate of a point of the slice. -/
theorem firstPair_sliceMap (v : ℂ) : firstPair (sliceMap v) = v := by
  apply Complex.ext <;> simp [firstPair, sliceMap]

/-- The plane map is injective. -/
theorem planeComplex_injective : Function.Injective planeComplex := fun u v h => by
  ext i
  fin_cases i
  · simpa [planeComplex] using congrArg Complex.re h
  · simpa [planeComplex] using congrArg Complex.im h

/-- A circle in the plane as a map of the circle. -/
def circleMapAround (z₀ : ℂ) (δ : ℝ) : C(Circle, ℂ) where
  toFun w := z₀ + δ * (w : ℂ)

/-- The circle around `z₀` as a loop. -/
def circlePath (z₀ : ℂ) (δ : ℝ) :
    Path (circleMapAround z₀ δ (Circle.exp 0)) (circleMapAround z₀ δ (Circle.exp 0)) :=
  (Circle.loop 0 1).map (circleMapAround z₀ δ).continuous

/-- The points of the circle around `z₀`. -/
theorem circlePath_apply (z₀ : ℂ) (δ : ℝ) (t : unitInterval) :
    circlePath z₀ δ t = z₀ + δ * Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I) := by
  change z₀ + (δ : ℂ) * (Circle.exp (0 + (1 : ℤ) * t * (2 * Real.pi)) : ℂ) = _
  rw [Circle.coe_exp, Int.cast_one, zero_add, one_mul, mul_comm (t : ℝ)]

/-- **A cocycle of the punctured plane is determined by one circle.**  If `δψ` vanishes off `z₀`,
where `0 < Im z₀ < Re z₀ < 1`, and `ψ` takes the value `k` on a circle around `z₀`, then `δψ`
takes the value `k` on the triangle `0, 1, 1 + i`. -/
theorem coboundary_triangle_eq_of_circle {z₀ : ℂ} (h0 : 0 < z₀.im) (h1 : z₀.im < z₀.re)
    (h2 : z₀.re < 1) {ψ : singularCochain ℂ ℤ 1}
    (hψ : IsVanishingOn (singularCoboundary ℤ ℂ ℤ 1 ψ) {z₀}ᶜ) {δ : ℝ} (hδ : 0 < δ) {k : ℤ}
    (hk : ψ (ofPath (circlePath z₀ δ)) = k) :
    singularCoboundary ℤ ℂ ℤ 1 ψ (SingularSimplex.tri (ContinuousMap.id ℂ) 0 1 (1 + Complex.I)) =
      k := by
  set φ := ψ - k • argCochain z₀ with hφdef
  have hφ : IsVanishingOn (singularCoboundary ℤ ℂ ℤ 1 φ) {z₀}ᶜ := by
    rw [map_sub, map_zsmul]
    exact hψ.sub ((isVanishingOn_coboundary_argCochain z₀).smul k)
  have hcirc : ∀ w, circleMapAround z₀ δ w ∈ ({z₀}ᶜ : Set ℂ) := fun w h => by
    change z₀ + (δ : ℂ) * (w : ℂ) = z₀ at h
    rw [add_eq_left, mul_eq_zero] at h
    exact h.elim (Complex.ofReal_ne_zero.2 hδ.ne') (Circle.coe_ne_zero w)
  have hgen : φ (ofPath (circlePath z₀ δ)) = 0 := by
    rw [hφdef, Pi.sub_apply, Pi.smul_apply, hk,
      argCochain_ofPath_circle z₀ hδ _ (circlePath_apply z₀ δ), smul_eq_mul, mul_one, sub_self]
  obtain ⟨χ, hχ⟩ := exists_isVanishingOn_sub_coboundary_of_loops hφ fun x γ hγ => by
    have hn : ∀ s : unitInterval, ‖γ s - z₀‖ ≠ 0 := fun s =>
      norm_ne_zero_iff.2 (sub_ne_zero.2 (hγ s))
    have hmem : ∀ s : unitInterval, (γ s - z₀) / (‖γ s - z₀‖ : ℂ) ∈ Submonoid.unitSphere ℂ :=
      fun s => mem_sphere_zero_iff_norm.2 (by
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _), div_self (hn s)])
    have hsub : Continuous fun s : unitInterval => γ s - z₀ :=
      γ.continuous.sub continuous_const
    let η : C(unitInterval, Circle) :=
      ⟨fun s => ⟨(γ s - z₀) / (‖γ s - z₀‖ : ℂ), hmem s⟩,
        Continuous.subtype_mk (hsub.div (Complex.continuous_ofReal.comp hsub.norm) fun s =>
          Complex.ofReal_ne_zero.2 (hn s)) hmem⟩
    have hη : η 0 = η 1 := Subtype.ext
      (show (γ 0 - z₀) / (‖γ 0 - z₀‖ : ℂ) = (γ 1 - z₀) / (‖γ 1 - z₀‖ : ℂ) by
        rw [γ.source, γ.target])
    let ηp : Path (η 0) (η 0) := ⟨η, rfl, hη.symm⟩
    let H : C(unitInterval × unitInterval, ℂ) :=
      ⟨fun q => z₀ + ((1 - (q.1 : ℝ)) + (q.1 : ℝ) * δ / ‖γ q.2 - z₀‖) • (γ q.2 - z₀), by
        have h1 : Continuous fun q : unitInterval × unitInterval => (q.1 : ℝ) :=
          continuous_subtype_val.comp continuous_fst
        have h2 : Continuous fun q : unitInterval × unitInterval => γ q.2 - z₀ :=
          (γ.continuous.comp continuous_snd).sub continuous_const
        exact continuous_const.add (((continuous_const.sub h1).add
          ((h1.mul continuous_const).div h2.norm fun q => hn q.2)).smul h2)⟩
    rw [apply_ofPath_eq_of_freeHomotopy_of_isVanishingOn hφ H (fun q h => ?_) (fun r => ?_) γ
      (ηp.map (circleMapAround z₀ δ).continuous) (fun s => ?_) fun s => ?_]
    · exact apply_ofPath_map_circle_eq_zero hφ (circleMapAround z₀ δ) hcirc hgen ηp
    · change z₀ + _ • (γ q.2 - z₀) = z₀ at h
      rw [add_eq_left, smul_eq_zero] at h
      refine h.elim (fun h' => ?_) fun h' => hn q.2 (by rw [h', norm_zero])
      have h3 : 0 < δ / ‖γ q.2 - z₀‖ :=
        div_pos hδ (lt_of_le_of_ne (norm_nonneg _) (hn q.2).symm)
      rw [mul_div_assoc] at h'
      rcases q.1.2.2.lt_or_eq with h4 | h4
      · nlinarith [mul_nonneg q.1.2.1 h3.le]
      · rw [h4] at h'
        linarith
    · simp [H, γ.source, γ.target]
    · simp [H]
    · change z₀ + (δ : ℂ) * ((γ s - z₀) / (‖γ s - z₀‖ : ℂ)) =
        z₀ + ((1 - ((1 : unitInterval) : ℝ)) +
          ((1 : unitInterval) : ℝ) * δ / ‖γ s - z₀‖) • (γ s - z₀)
      rw [Icc.coe_one, sub_self, zero_add, one_mul, Complex.real_smul, Complex.ofReal_div]
      ring
  -- the three edges miss the centre
  have hedge : ∀ P Q : ℂ, (∀ t : unitInterval, segmentPath P Q t ≠ z₀) →
      (φ - singularCoboundary ℤ ℂ ℤ 0 χ) (SingularSimplex.seg (ContinuousMap.id ℂ) P Q) = 0 :=
    fun P Q h => hχ _ fun t => by
      rw [seg_id_eq_ofPath_segmentPath, toMap_ofPath]
      exact h _
  have hne : ∀ t : unitInterval,
      segmentPath 1 (1 + Complex.I) t ≠ z₀ ∧ segmentPath 0 (1 + Complex.I) t ≠ z₀ ∧
        segmentPath 0 1 t ≠ z₀ := fun t => by
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> rw [← h] at h0 h1 h2 <;>
      simp [segmentPath] at h0 h1 h2
  have hzero : singularCoboundary ℤ ℂ ℤ 1 φ
      (SingularSimplex.tri (ContinuousMap.id ℂ) 0 1 (1 + Complex.I)) = 0 := by
    have e : singularCoboundary ℤ ℂ ℤ 1 (φ - singularCoboundary ℤ ℂ ℤ 0 χ) =
        singularCoboundary ℤ ℂ ℤ 1 φ := by
      rw [map_sub, singularCoboundary_singularCoboundary, sub_zero]
    rw [← e, singularCoboundary_apply, Fin.sum_univ_three, SingularSimplex.δ_zero_tri,
      SingularSimplex.δ_one_tri, SingularSimplex.δ_two_tri,
      hedge _ _ fun t => (hne t).1, hedge _ _ fun t => (hne t).2.1,
      hedge _ _ fun t => (hne t).2.2]
    simp
  rw [hφdef, map_sub, map_zsmul, Pi.sub_apply, Pi.smul_apply,
    coboundary_argCochain_triangle h0 h1 h2, smul_eq_mul, mul_one, sub_eq_zero] at hzero
  exact hzero

/-- The standard triangle of the plane, read in the complex numbers. -/
theorem map_planeComplex_triangle :
    (TopCat.toSSet.map (TopCat.ofHom planeComplex)).app (op ⦋2⦌)
        (SingularSimplex.affineSimplex (ContinuousMap.id (EuclideanSpace ℝ (Fin 2)))
          ![!₂[0, 0], !₂[1, 0], !₂[1, 1]]) =
      SingularSimplex.tri (ContinuousMap.id ℂ) 0 1 (1 + Complex.I) := by
  refine ext_toMap fun s => ?_
  rw [toMap_toSSet_map, SingularSimplex.tri, SingularSimplex.affineSimplex,
    SingularSimplex.affineSimplex, toMap_ofMap, toMap_ofMap]
  change planeComplex (SingularSimplex.affine _ s) = SingularSimplex.affine _ s
  apply Complex.ext <;>
    simp [planeComplex, SingularSimplex.affine_apply, Fin.sum_univ_three]

/-- **The model computation.**  In `ℝ⁴ = ℂ × ℂ` let `δa` vanish off the plane over
`4/5 + 3/5 i`, with `a` equal to `1` on a circle of a slice around that point, and let `ψ` be a
cochain of the second factor with `δψ` vanishing off `2/5 + 1/5 i` and `1` on the triangle
`0, 1, 1 + i`.  The value of `δa ∪ δ(pr^* ψ)` on the unit cube is `1`. -/
theorem linearCombination_cup_boxChain_eq_one
    {a : singularCochain (EuclideanSpace ℝ (Fin 4)) ℤ 1}
    (ha : IsVanishingOn (singularCoboundary ℤ (EuclideanSpace ℝ (Fin 4)) ℤ 1 a)
      (firstPair ⁻¹' {⟨4 / 5, 3 / 5⟩})ᶜ) {δ : ℝ} (hδ : 0 < δ)
    (ha1 : a (ofPath ((circlePath ⟨4 / 5, 3 / 5⟩ δ).map sliceMap.continuous)) = 1)
    {ψ : singularCochain ℂ ℤ 1}
    (hψ : IsVanishingOn (singularCoboundary ℤ ℂ ℤ 1 ψ) {⟨2 / 5, 1 / 5⟩}ᶜ)
    (hψ1 : singularCoboundary ℤ ℂ ℤ 1 ψ
      (SingularSimplex.tri (ContinuousMap.id ℂ) 0 1 (1 + Complex.I)) = 1) :
    Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℤ ℤ) 2 2
      (singularCoboundary ℤ (EuclideanSpace ℝ (Fin 4)) ℤ 1 a)
      (singularCoboundary ℤ (EuclideanSpace ℝ (Fin 4)) ℤ 1
        (singularCochainMap ℤ ℤ 1 secondPair ψ)))
      (boxChain (ContinuousMap.id (EuclideanSpace ℝ (Fin 4)))) = 1 := by
  set c₁ : ℂ := ⟨4 / 5, 3 / 5⟩ with hc₁
  set c₂ : ℂ := ⟨2 / 5, 1 / 5⟩ with hc₂
  set ψ₁ := singularCochainMap ℤ ℤ 1 sliceMap a with hψ₁def
  set a' := singularCochainMap ℤ ℤ 1 firstPair ψ₁ with ha'def
  have hψ₁ : IsVanishingOn (singularCoboundary ℤ ℂ ℤ 1 ψ₁) {c₁}ᶜ := by
    rw [hψ₁def, ← singularCochainMap_singularCoboundary]
    refine (ha.singularCochainMap ℤ sliceMap).mono fun v hv h => hv ?_
    have h' : firstPair (sliceMap v) = c₁ := h
    rwa [firstPair_sliceMap] at h'
  have hT₁ : singularCoboundary ℤ ℂ ℤ 1 ψ₁
      (SingularSimplex.tri (ContinuousMap.id ℂ) 0 1 (1 + Complex.I)) = 1 :=
    coboundary_triangle_eq_of_circle (by norm_num [hc₁]) (by norm_num [hc₁])
      (by norm_num [hc₁]) hψ₁ hδ (by
        rw [hψ₁def, singularCochainMap_apply, SingularSimplex.toSSet_map_ofPath, ha1])
  -- off the plane over `c₁` the cochain `a` differs from `a'` by a coboundary
  have ha' : IsVanishingOn (singularCoboundary ℤ (EuclideanSpace ℝ (Fin 4)) ℤ 1 (a - a'))
      (firstPair ⁻¹' {c₁})ᶜ := by
    rw [map_sub]
    refine ha.sub ?_
    rw [ha'def, ← singularCochainMap_singularCoboundary]
    exact hψ₁.singularCochainMap ℤ firstPair
  obtain ⟨χ, hχ⟩ := exists_isVanishingOn_sub_coboundary_of_loops ha' fun x γ hγ => by
    have hfp : ∀ (s : ℝ) (q : EuclideanSpace ℝ (Fin 4)),
        firstPair ((1 - s) • q + s • sliceMap (firstPair q)) = firstPair q := fun s q => by
      apply Complex.ext <;> simp [firstPair, sliceMap] <;> ring
    let H : C(unitInterval × unitInterval, EuclideanSpace ℝ (Fin 4)) :=
      ⟨fun q => (1 - (q.1 : ℝ)) • γ q.2 + (q.1 : ℝ) • sliceMap (firstPair (γ q.2)),
        by fun_prop⟩
    have h1 := apply_ofPath_eq_of_freeHomotopy_of_isVanishingOn ha H
      (fun q h => hγ q.2 (Eq.trans (hfp q.1 _).symm h))
      (fun r => by simp [H, γ.source, γ.target]) γ
      ((γ.map firstPair.continuous).map sliceMap.continuous) (fun s => by simp [H])
      fun s => by simp [H]
    rw [Pi.sub_apply, h1, ha'def, hψ₁def, singularCochainMap_apply, singularCochainMap_apply,
      SingularSimplex.toSSet_map_ofPath, SingularSimplex.toSSet_map_ofPath, sub_self]
  have hB : IsVanishingOn (singularCoboundary ℤ (EuclideanSpace ℝ (Fin 4)) ℤ 1
      (singularCochainMap ℤ ℤ 1 secondPair ψ)) (secondPair ⁻¹' {c₂})ᶜ := by
    rw [← singularCochainMap_singularCoboundary]
    exact hψ.singularCochainMap ℤ secondPair
  have hwalls := singularChainBoundary_boxChain_mem
    (ContinuousMap.id (EuclideanSpace ℝ (Fin 4)))
    (A := (firstPair ⁻¹' {c₁})ᶜ) (B := (secondPair ⁻¹' {c₂})ᶜ)
    (fun q hq h => by
      have h0 := congrArg Complex.re (show firstPair q = c₁ from h)
      have h1 := congrArg Complex.im (show firstPair q = c₁ from h)
      simp [firstPair, hc₁] at h0 h1
      rcases hq with e | e | e | e <;> linarith)
    (fun q hq h => by
      have h0 := congrArg Complex.re (show secondPair q = c₂ from h)
      have h1 := congrArg Complex.im (show secondPair q = c₂ from h)
      simp [secondPair, hc₂] at h0 h1
      rcases hq with e | e | e | e <;> linarith)
  have hzero := linearCombination_cup_coboundaries_eq_zero_left hχ hB hwalls
  rw [map_sub (singularCoboundary ℤ (EuclideanSpace ℝ (Fin 4)) ℤ 1) a a', map_sub,
    LinearMap.sub_apply, linearCombination_sub_cochain, sub_eq_zero] at hzero
  rw [hzero]
  -- the product cochains, read in the real numbers
  have hR := intCast_linearCombination_cochainCup (p := 2) (q := 2)
    (singularCoboundary ℤ (EuclideanSpace ℝ (Fin 4)) ℤ 1 a')
    (singularCoboundary ℤ (EuclideanSpace ℝ (Fin 4)) ℤ 1
      (singularCochainMap ℤ ℤ 1 secondPair ψ))
    (boxChain (ContinuousMap.id (EuclideanSpace ℝ (Fin 4))))
  refine Int.cast_injective (α := ℝ) (hR.trans ?_)
  rw [ha'def, ← singularCochainMap_singularCoboundary ℤ ℤ 1 firstPair ψ₁,
    ← singularCochainMap_singularCoboundary ℤ ℤ 1 secondPair ψ]
  let α : singularCochain (EuclideanSpace ℝ (Fin 2)) ℝ 2 := fun τ =>
    (singularCochainMap ℤ ℤ 2 planeComplex (singularCoboundary ℤ ℂ ℤ 1 ψ₁) τ : ℝ)
  let β : singularCochain (EuclideanSpace ℝ (Fin 2)) ℝ 2 := fun τ =>
    (singularCochainMap ℤ ℤ 2 planeComplex (singularCoboundary ℤ ℂ ℤ 1 ψ) τ : ℝ)
  let p₁ : C(EuclideanSpace ℝ (Fin 4), EuclideanSpace ℝ (Fin 2)) :=
    ⟨fun q => !₂[q 0, q 1], (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
      fin_cases i <;> simp <;> fun_prop)⟩
  let p₂ : C(EuclideanSpace ℝ (Fin 4), EuclideanSpace ℝ (Fin 2)) :=
    ⟨fun q => !₂[q 2, q 3], (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
      fin_cases i <;> simp <;> fun_prop)⟩
  have e₁ : (fun τ => (singularCochainMap ℤ ℤ (1 + 1) firstPair
      (singularCoboundary ℤ ℂ ℤ 1 ψ₁) τ : ℝ)) = singularCochainMap ℝ ℝ 2 p₁ α := by
    have e : planeComplex.comp p₁ = firstPair := ContinuousMap.ext fun q => by
      simp [planeComplex, p₁, firstPair]
    rw [← e]
    funext τ
    rfl
  have e₂ : (fun τ => (singularCochainMap ℤ ℤ (1 + 1) secondPair
      (singularCoboundary ℤ ℂ ℤ 1 ψ) τ : ℝ)) = singularCochainMap ℝ ℝ 2 p₂ β := by
    have e : planeComplex.comp p₂ = secondPair := ContinuousMap.ext fun q => by
      simp [planeComplex, p₂, secondPair]
    rw [← e]
    funext τ
    rfl
  have hα : IsVanishingOn α {(!₂[4 / 5, 3 / 5] : EuclideanSpace ℝ (Fin 2))}ᶜ := fun τ hτ => by
    have h := (hψ₁.singularCochainMap ℤ planeComplex) τ fun t h => hτ t
      (planeComplex_injective (Eq.trans h (by apply Complex.ext <;> simp [planeComplex, hc₁])))
    simp only [α, h, Int.cast_zero]
  have hβ : IsVanishingOn β {(!₂[2 / 5, 1 / 5] : EuclideanSpace ℝ (Fin 2))}ᶜ := fun τ hτ => by
    have h := (hψ.singularCochainMap ℤ planeComplex) τ fun t h => hτ t
      (planeComplex_injective (Eq.trans h (by apply Complex.ext <;> simp [planeComplex, hc₂])))
    simp only [β, h, Int.cast_zero]
  rw [e₁, e₂, (linearCombination_cochainCup_boxChain
    (ContinuousMap.id (EuclideanSpace ℝ (Fin 4))) p₁ p₂ (ContinuousMap.id _)
    (ContinuousMap.id _) (fun _ => rfl) (fun _ => rfl) (fun _ h => h) (fun _ h => h) hα hβ).1]
  simp only [α, β, singularCochainMap_apply, map_planeComplex_triangle, hT₁, hψ1, Int.cast_one,
    mul_one]

end Knot.GordonLitherland
