/-
The index of a class of triangles from the angles of a gauge.
-/
import Canon.Lemmas.FurtherNotions.TriangleIndex.CornerAngle
import Canon.Lemmas.FurtherNotions.TriangleIndex.GaugeDet

/-!
# The index of a triangle in a gauge

Along the edges a gauge is a frame of the tori, so the turns of the tori in a trivialisation are
those of its determinant.  The index of the class is the sum of the jumps of the argument of this
determinant at the corners and of the corner angles, over `π`: the number of half turns in the
angles at the outgoing corner, less those at the two incoming corners, less `d`.

## Main results

* `FurtherNotions.TriangleIndex.triangleIndex_eq_floor`: the index.
-/

open Set Filter HeegaardFloer HeegaardFloer.ClassMaslov HeegaardFloer.CurveFamily
open FloerAnalysis hiding triangleStrip
open FloerAnalysis.Polygon FloerAnalysis.Orientation
open FloerAnalysis.IndexBridge (toComplex toComplex_apply torusVector)
open FarFloer.ContactIndependence (triangleStrip IsOverTriangle)
open FarFloer.Signs
open scoped Manifold ContDiff Real

noncomputable section

namespace FurtherNotions.TriangleIndex

variable {d : ℕ}

/-- A complex linear map that carries the real vectors to real ones has a real determinant. -/
theorem exists_det_eq_ofReal {R : (Fin d → ℂ) →ₗ[ℂ] (Fin d → ℂ)}
    (hR : ∀ v ∈ realVectors d, R v ∈ realVectors d) : ∃ r : ℝ, LinearMap.det R = r := by
  classical
  refine ⟨(Matrix.of fun i k => (R (Pi.single k 1) i).re).det, ?_⟩
  rw [← LinearMap.det_toMatrix', ← Complex.ofRealHom_eq_coe, RingHom.map_det]
  congr 1
  ext i k
  have h := hR (Pi.single k 1) (fun j => by
    by_cases hj : j = k
    · subst hj; simp
    · simp [hj]) i
  rw [LinearMap.toMatrix'_apply]
  exact Complex.ext (by simp) (by simpa using h)

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {c : Fin d → Circle → S} [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ (SymmetricProductSpace S d)]

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ (SymmetricProductSpace S d)] in
/-- The turn of the determinant of the velocities in a frame is that of every complex frame that
carries the real vectors onto the tangent space of the torus. -/
theorem turn_frameDet_eq_det (hc : IsCurveFamily c)
    (hcs : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => c k (Circle.exp θ)) (σ : Fin d → Circle)
    (A : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)) {B : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)}
    (hB : Function.Bijective B) (hT : B '' realVectors d =
      tangentVectors (torus (range ∘ c)) (SymmetricProductSpace.mk fun k => c k (σ k))) :
    turn (frameDet SymmetricProductSpace.mk c σ A) = turn (A.det * B.det) := by
  classical
  rw [tangentVectors_torus hc hcs] at hT
  set V := torusFrame c σ 1 with hV
  have hVv : ∀ v, V v = torusVector SymmetricProductSpace.mk c σ v := fun v => by
    rw [hV, torusFrame_apply]
    simp
  let Be : (Fin d → ℂ) ≃ₗ[ℂ] (Fin d → ℂ) := LinearEquiv.ofBijective B.toLinearMap hB
  have hVb : Function.Bijective V := bijective_torusFrame hc σ (by simp)
  set R : (Fin d → ℂ) →ₗ[ℂ] (Fin d → ℂ) := Be.symm.toLinearMap ∘ₗ V.toLinearMap with hR
  have hBR : ∀ v, B (R v) = V v := fun v => Be.apply_symm_apply (V v)
  obtain ⟨r, hr⟩ := exists_det_eq_ofReal (R := R) fun v hv => by
    have h : V v ∈ B '' realVectors d := by
      rw [hT]
      refine ⟨fun k => (v k).re, ?_⟩
      rw [hVv]
      exact congrArg (torusVector SymmetricProductSpace.mk c σ)
        (funext fun k => Complex.ext (by simp) (by simp [hv k]))
    obtain ⟨w, hw, hwe⟩ := h
    rwa [← hB.1 (hwe.trans (hBR v).symm)]
  have hdet : V.det = r * B.det := by
    rw [← hr, mul_comm]
    exact (congrArg LinearMap.det (LinearMap.ext fun v => (hBR v).symm)).trans
      (LinearMap.det_comp B.toLinearMap R)
  have hr0 : r ≠ 0 := fun h => by
    have h0 : V.det ≠ 0 := (LinearEquiv.ofBijective V.toLinearMap hVb).isUnit_det'.ne_zero
    exact h0 (by rw [hdet, h]; simp)
  have hfd : frameDet SymmetricProductSpace.mk c σ A = A.det * V.det := by
    rw [frameDet_eq, hV, torusFrame]
    congr 1
    refine (Eq.trans (LinearMap.det_comp _ _) (congrArg (_ * ·) ?_)).symm
    rw [LinearMap.coe_toContinuousLinearMap, LinearMap.det_toLin']
    simp
  rw [hfd, hdet, mul_left_comm, Index.turn_real_mul hr0]

variable {r : StripRep d (SymmetricProductSpace S d)} {G : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
  {Ψ : ℂ → (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)}

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ (SymmetricProductSpace S d)] in
/-- Where a gauge is a frame of a torus, its determinant has the turn of the torus. -/
theorem turn_gaugeDet (hc : IsCurveFamily c)
    (hcs : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => c k (Circle.exp θ)) {p : ℝ × ℝ}
    {B : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)} (hB : Function.Bijective B)
    (hT : B '' realVectors d = tangentVectors (torus (range ∘ c)) (r.map p))
    (hGB : ∀ w, r.frame p (G p w) = B w) {σ : Fin d → Circle}
    (hσ : SymmetricProductSpace.mk (fun k => c k (σ k)) = r.map p) :
    ClassMaslov.turn (gaugeDet Ψ r G p) =
      ClassMaslov.turn
        (frameDet SymmetricProductSpace.mk c σ (Ψ (HeegaardFloer.stripPoint p))) := by
  have h : toComplex (r.frame p * G p) = B := ContinuousLinearMap.ext fun w => by
    rw [toComplex_apply fun w => ?_]
    · exact hGB w
    · exact (hGB _).trans ((map_smul B _ w).trans (congrArg _ (hGB w).symm))
  rw [turn_frameDet_eq_det hc hcs σ _ hB (hσ ▸ hT), gaugeDet, h]

variable {a b : Fin d → Circle → S} {x y v : SymmetricProductSpace S d} {k : ℤ}
  {K : FloerAnalysis.EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
  {ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y v}
  {F : FramedTriple (d := d) (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c))}

/-- **The count of half turns in a gauge.** -/
theorem triangleIndex_eq_floor (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (hc : IsCurveFamily c) (hab : Crosses a b) (hbc : Crosses b c) (hac : Crosses a c)
    (has : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => a k (Circle.exp θ))
    (hbs : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => b k (Circle.exp θ))
    (hcs : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => c k (Circle.exp θ))
    (hr : IsOverTriangle r K ψ) (hK : IsComplexFamily K) (hG : IsTriangleGauge F r x y v k G)
    {μ : ℤ} (hμ : IsTriangleIndex (range ∘ a) (range ∘ b) (range ∘ c) ψ μ) :
    μ = ∑ i, ⌊shiftEnd k (F.ac.angle v) i / π⌋ - ∑ i, ⌊F.ab.angle x i / π⌋ -
      ∑ i, ⌊F.bc.angle y i / π⌋ - d := by
  obtain ⟨⟨u, huw, huψ, hu⟩, -⟩ := id hr
  obtain ⟨u', huw', huψ', hμ'⟩ := hμ
  obtain ⟨ν, hν, hν'⟩ := exists_triangleIndex_family SymmetricProductSpace.contMDiff_mk
    SymmetricProductSpace.mk_eq_mk_iff (fun p hp => SymmetricProductSpace.bijective_mfderiv_mk hp)
    ha hb hc hab hbc hac ((triangleClass_mk_eq_iff ⟨u, huw⟩ ⟨u', huw'⟩).1 (huψ.trans huψ'.symm))
  obtain rfl := hν' μ hμ'
  obtain ⟨Ψ, -, -, -, Θx, Θy, Θv, hΨ, -, -, -, hΘx, hΘy, hΘv, -⟩ := id hν
  obtain ⟨φ, hφ, hφG⟩ := exists_argument_gaugeDet hΨ hr hG hu
  obtain ⟨⟨Lx, hLx⟩, ⟨Ly, hLy⟩, Lv, hLv⟩ := exists_jumps hΨ hr hK hG huw hu hφ hφG
  obtain ⟨mx, my, mv⟩ := mem_inter_of_isOverTriangle hr
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have hmem : ∀ w ∈ puncturedStrip, (w.re, w.im) ∈ triangleStrip ∧
      HeegaardFloer.stripPoint (w.re, w.im) = stripMap w := fun w hw =>
    ⟨⟨⟨hw.1, mem_univ _⟩, fun h => hw.2 (by simpa [Complex.ext_iff] using h)⟩, by
      simp [stripPoint_eq_stripMap]⟩
  have hread : ∀ s t : ℝ, holoMap (cornerInv 0) (s, t) =
      ((cornerInv 0 (s + t * Complex.I)).re, (cornerInv 0 (s + t * Complex.I)).im) := fun s t => by
    simp [holoMap, Complex.equivRealProdCLM_apply, Complex.equivRealProdCLM_symm_apply]
  have htor : ∀ (e : Fin d → Circle → S) (σ : Fin d → Circle) {q : SymmetricProductSpace S d},
      SymmetricProductSpace.mk (fun k => e k (σ k)) = q → q ∈ torus (range ∘ e) := fun e σ q hq =>
    ⟨fun k => e k (σ k), fun k => ⟨σ k, rfl⟩, hq⟩
  have key := pi_mul_triangleIndex_eq SymmetricProductSpace.contMDiff_mk
    SymmetricProductSpace.mk_eq_mk_iff (fun p hp => SymmetricProductSpace.bijective_mfderiv_mk hp)
    ha hb hc hab hbc hac huw hΘx hΘy hΘv hν hΨ (φ := fun w => φ (w.re, w.im))
    (hφ.comp (by fun_prop) fun w hw => (hmem w hw).1)
    (fun w hw hre σ hσ => by
      obtain ⟨hp, hz⟩ := hmem w hw
      rw [hφG _ hp, ← hz]
      rw [← hz, ← hu _ hp] at hσ
      have hT := htor a σ hσ
      rw [hre] at hσ hT ⊢
      exact turn_gaugeDet ha has (F.ab.bijective_α _ hT) (F.ab.image_α _ hT) (hG.edge_one _) hσ)
    (fun w hw hre him σ hσ => by
      obtain ⟨hp, hz⟩ := hmem w hw
      rw [hφG _ hp, ← hz]
      rw [← hz, ← hu _ hp] at hσ
      have hT := htor c σ hσ
      rw [hre] at hσ hT ⊢
      exact turn_gaugeDet hc hcs (F.ac.bijective_β _ hT) (F.ac.image_β _ hT)
        (hG.edge_upper _ him) hσ)
    (fun w hw hre him σ hσ => by
      obtain ⟨hp, hz⟩ := hmem w hw
      rw [hφG _ hp, ← hz]
      rw [← hz, ← hu _ hp] at hσ
      have hT := htor b σ hσ
      rw [hre] at hσ hT ⊢
      exact turn_gaugeDet hb hbs (F.ab.bijective_β _ hT) (F.ab.image_β _ hT)
        (hG.edge_lower _ him) hσ)
    (o₀ := Lv) (o₁ := ∑ i, shiftEnd k (F.ac.angle v) i + Lv)
    (x₀ := Lx) (x₁ := ∑ i, F.ab.angle x i + Lx)
    (y₀ := Ly) (y₁ := ∑ i, F.bc.angle y i + Ly)
    (by simpa using hLv 0 h0) (by simpa using hLv 1 h1) (by simpa using hLx 0 h0)
    (by simpa using hLx 1 h1) (by simpa [hread] using hLy 0 h0)
    (by simpa [hread] using hLy 1 h1)
  have ex := sum_angle_add_cornerAngle ha hb hab has hbs F.ab mx hΘx
  have ey := sum_angle_add_cornerAngle hb hc hbc hbs hcs F.bc my hΘy
  have ev := sum_angle_add_cornerAngle ha hc hac has hcs (shiftAngle F.ac k) mv hΘv
  simp only [shiftAngle] at ev
  have h : π * μ = π * ((∑ i, ⌊shiftEnd k (F.ac.angle v) i / π⌋ - ∑ i, ⌊F.ab.angle x i / π⌋ -
      ∑ i, ⌊F.bc.angle y i / π⌋ - d : ℤ) : ℝ) := by
    push_cast at ex ey ev ⊢
    linear_combination key + ev - ex - ey
  exact_mod_cast mul_left_cancel₀ Real.pi_ne_zero h

end FurtherNotions.TriangleIndex
