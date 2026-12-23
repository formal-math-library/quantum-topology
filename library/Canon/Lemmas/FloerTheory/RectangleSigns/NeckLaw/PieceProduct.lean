/-
The sign of a strip near two pieces along a neck is the product of the orientations of these.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.Neck.NormalSign
import Canon.Lemmas.FloerTheory.RectangleSigns.NeckLaw.FramedNeck
import Canon.Lemmas.FloerTheory.RectangleSigns.NeckLaw.NearOperator
import Canon.Lemmas.FloerTheory.RectangleSigns.NeckLaw.PiecePath

/-!
# The sign near two pieces

Two tamed families on triangles in gauges give framed strips with one puncture.  If the rigid
orientation of the rectangles has the sign of gluing one and the empty borders frame both
triangles, then for long necks the empty border frames every framed strip with two punctures
whose fields tend to those of the pieces where they are seen, against the scale for the terms,
and its sign is the product of the orientations of the two triangles.

## Main results

* `FloerTheory.RectangleSigns.eventually_rectangleFramedSign_near_pieces`: the product.
-/

open scoped Manifold ContDiff Topology Real ENNReal
open MeasureTheory Set Filter SingularInstanton HeegaardFloer
open FloerAnalysis hiding triangleStrip
open FloerAnalysis.Orientation FloerAnalysis.Punctured
open FarFloer.Signs hiding scaledFamily
open FarFloer.ContactIndependence (IsOverTriangle triangleOperator triangleSections
  triangleTargets triangleForms)

noncomputable section

namespace FloerTheory.RectangleSigns

variable {d : ℕ}

/-- Two lead maps of the same fields are equal. -/
theorem eq_of_isLeadMap {C : Finset ℝ} {hC : IsSpaced C} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {A B : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    {L L' : PuncturedSections d hC p →L[ℝ] Lp (Fin d → ℂ) p (puncturedMeasure C)}
    (h : IsLeadMap A B L) (h' : IsLeadMap A B L') : L = L' :=
  ContinuousLinearMap.ext fun η => Lp.ext ((h η).trans (h' η).symm)

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X]
  {Ta Tb Tc Td : Set X} {x y w z v : X} {r₁ r₂ : StripRep d X}
  {K₁ K₂ : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X}
  {ψ₁ : FloerAnalysis.TriangleClass Ta Tb Tc x y w}
  {ψ₂ : FloerAnalysis.TriangleClass Ta Tc Td w z v}
  {F₁ : FramedTriple (d := d) Ta Tb Tc} {F₂ : FramedTriple (d := d) Ta Tc Td} {k₁ k₂ : ℤ}
  {G₁ G₂ : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
  {sgn : (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ) →
    (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → StripBorder d → ℤ}
  {sgnR : ∀ h : ℝ, ∀ hh : 1 / 5 ≤ h,
    (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → RectangleBorder d hh → ℤ}

/-- **The sign near two pieces.** With the sign of gluing one, for long necks the empty border
frames every strip with fields near those of the pieces and its sign is the product of the
orientations of the two triangles. -/
theorem eventually_rectangleFramedSign_near_pieces (hK₁ : IsSettledTriangleFamily Ta Tb Tc K₁)
    (hK₂ : IsSettledTriangleFamily Ta Tc Td K₂) (hr₁ : IsOverTriangle r₁ K₁ ψ₁)
    (hr₂ : IsOverTriangle r₂ K₂ ψ₂) (hF₁ : F₁.ExtendsLocally) (hF₂ : F₂.ExtendsLocally)
    (hG₁ : IsTriangleGauge F₁ (scaledTriangleRep r₁ K₁ 0) x y w k₁ G₁)
    (hG₂ : IsTriangleGauge F₂ (scaledTriangleRep r₂ K₂ 0) w z v k₂ G₂)
    (hφ : F₂.ab.angle w = shiftEnd k₁ (F₁.ac.angle w))
    (hsgn : IsTriangleModelSigns sgn)
    (hsR : ∀ h hh, IsRectangleModelSign hh ![F₁.ab.angle x, F₁.bc.angle y, F₂.bc.angle z,
      shiftEnd k₂ (F₂.ac.angle v)] (sgnR h hh))
    (hone : IsNeckSign (F₁.ab.angle x) (F₁.bc.angle y) (shiftEnd k₁ (F₁.ac.angle w))
      (F₂.bc.angle z) (shiftEnd k₂ (F₂.ac.angle v))
      (sgn (F₁.ab.angle x) (F₁.bc.angle y) (shiftEnd k₁ (F₁.ac.angle w)))
      (sgn (shiftEnd k₁ (F₁.ac.angle w)) (F₂.bc.angle z) (shiftEnd k₂ (F₂.ac.angle v)))
      (fun T => sgnR (2 * (T : ℝ)) (neckHeight_le T)) fun _ => 1)
    (hb₁ : (noBorder d).IsFraming (triangleOperator r₁ K₁) (triangleSections d)
      (triangleTargets d) (triangleForms d))
    (hb₂ : (noBorder d).IsFraming (triangleOperator r₂ K₂) (triangleSections d)
      (triangleTargets d) (triangleForms d))
    {Kg : ℝ → ℝ × ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    {Bg : ℝ → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hG : ∀ᶠ T in atTop, IsFramedStrip ({0, 2 * T} : Finset ℝ) (Kg T) (Bg T)
      (shiftEnd k₂ (F₂.ac.angle v)) (F₁.ab.angle x)
      (cornerEnds (2 * T) ![F₁.ab.angle x, F₁.bc.angle y, F₂.bc.angle z,
        shiftEnd k₂ (F₂.ac.angle v)]))
    (hclose : ∀ ε > (0 : ℝ), ∀ᶠ T in atTop, ∀ k,
      ∀ᵐ q ∂puncturedMeasure ({0, 2 * T} : Finset ℝ), q.2 ∈ neckSide T k →
        (∀ τ ∈ Icc (0 : ℝ) 1, ‖Kg T (τ, q) -
          cond k (pieceFamily r₂ K₂ G₂) (pieceFamily r₁ K₁ G₁)
            (τ, moveTime (glueShift T k) q)‖ ≤ ε) ∧
        scale ({0, 2 * T} : Finset ℝ) q * ‖Bg T q -
          cond k (pieceTerm r₂ K₂ G₂) (pieceTerm r₁ K₁ G₁) (moveTime (glueShift T k) q)‖ ≤ ε) :
    ∀ᶠ T in atTop, ∀ hh : 1 / 5 ≤ 2 * T,
      IsRectangleFraming emptyColumns (rectangleFramedMap hh (Kg T) (Bg T) 1) ∧
        rectangleFramedSign hh (sgnR (2 * T) hh) (Kg T) (Bg T) emptyColumns =
          triangleOrientationSign sgn F₁ x y w K₁ r₁ (noBorder d) *
            triangleOrientationSign sgn F₂ w z v K₂ r₂ (noBorder d) := by
  set a := F₁.ab.angle x
  set b := F₁.bc.angle y
  set m := shiftEnd k₁ (F₁.ac.angle w)
  set c := F₂.bc.angle z
  set e := shiftEnd k₂ (F₂.ac.angle v)
  have m0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  obtain ⟨ha, hb, hm⟩ := isGeneric_corners (F := F₁) hr₁ k₁
  obtain ⟨-, hcg, he⟩ := isGeneric_corners (F := F₂) hr₂ k₂
  have hφg : IsGenericEnds ![a, b, c, e] := isGenericEnds_vec ha hb hcg he
  have h₁ : IsFramedStrip ({0} : Finset ℝ) (pieceFamily r₁ K₁ G₁) (pieceTerm r₁ K₁ G₁) m a
      fun _ => b := isFramedStrip_piece hK₁ hr₁ hG₁
  have h₂ : IsFramedStrip ({0} : Finset ℝ) (pieceFamily r₂ K₂ G₂) (pieceTerm r₂ K₂ G₂) e m
      fun _ => c := hφ ▸ isFramedStrip_piece hK₂ hr₂ hG₂
  obtain ⟨hS₁, -⟩ := isTrianglePotential_piece hK₁ hr₁ hG₁
  obtain ⟨hS₂, -⟩ := isTrianglePotential_piece hK₂ hr₂ hG₂
  obtain ⟨o₁, ho₁, ho₁0, ho₁1⟩ := exists_isPathSign_piece hK₁ hr₁ hG₁ hF₁ hsgn
  obtain ⟨o₂, ho₂, ho₂0, ho₂1⟩ := exists_isPathSign_piece hK₂ hr₂ hG₂ hF₂ hsgn
  rw [hφ] at hS₂ ho₂0
  set S₁ := pieceSquare r₁ K₁ G₁ (0, 0)
  set S₂ := pieceSquare r₂ K₂ G₂ (0, 0)
  set Kp : Bool → ℝ × ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
    fun k => cond k (pieceFamily r₂ K₂ G₂) (pieceFamily r₁ K₁ G₁)
  set L : Bool → ℝ → TriangleW d →L[ℝ] TriangleE d := fun k τ =>
    cond k (pieceMap r₂ K₂ G₂ (τ, 0)) (pieceMap r₁ K₁ G₁ (τ, 0))
  have hL : ∀ k, ∀ τ ∈ Icc (0 : ℝ) 1, IsLeadMap (fun p => Kp k (τ, p))
      (scaledTerm ({0} : Finset ℝ) (Kp k)
        (cond k (pieceTerm r₂ K₂ G₂) (pieceTerm r₁ K₁ G₁)) τ) (L k τ) := fun k τ hτ => by
    cases k
    · exact pieceSquare_zero r₁ K₁ G₁ τ ▸ isLeadMap_pieceMap hK₁ hr₁ hG₁ (z := (τ, 0)) hτ
    · exact pieceSquare_zero r₂ K₂ G₂ τ ▸ isLeadMap_pieceMap hK₂ hr₂ hG₂ (z := (τ, 0)) hτ
  have hLc : ∀ k, ContinuousOn (L k) (Icc 0 1) := fun k => by
    cases k
    exacts [continuousOn_pieceMap_zero hK₁ hr₁ hG₁, continuousOn_pieceMap_zero hK₂ hr₂ hG₂]
  -- at the parameter zero the pieces are normal forms
  have hD₁ : triangleFieldOperator (fun p => pieceFamily r₁ K₁ G₁ (0, p)) S₁ =
      triangleModelOperator S₁ := by
    simp only [h₁.start, triangleFieldOperator_mulI]
  have hD₂ : triangleFieldOperator (fun p => pieceFamily r₂ K₂ G₂ (0, p)) S₂ =
      triangleModelOperator S₂ := by
    simp only [h₂.start, triangleFieldOperator_mulI]
  have hmodel : ∀ {a' b' c' : Fin d → ℝ} {S}, IsTrianglePotential a' b' c' S →
      IsLeadMap (fun _ => Gauge.mulI d) S (triangleModelMap d S) := fun hS η =>
    FarFloer.Signs.coeFn_triangleModelMap hS η
  have hL0₁ : L false 0 = triangleModelMap d S₁ := by
    refine eq_of_isLeadMap (isLeadMap_pieceMap hK₁ hr₁ hG₁ (z := (0, 0)) m0) ?_
    simpa only [h₁.start] using hmodel hS₁
  have hL0₂ : L true 0 = triangleModelMap d S₂ := by
    refine eq_of_isLeadMap (isLeadMap_pieceMap hK₂ hr₂ hG₂ (z := (0, 0)) m0) ?_
    simpa only [h₂.start] using hmodel hS₂
  obtain ⟨f, hf⟩ := FarFloer.Signs.exists_isTriangleFraming ha hb hm hS₁
  obtain ⟨f', hf'⟩ := FarFloer.Signs.exists_isTriangleFraming hm hcg he hS₂
  obtain ⟨ρ, ℓ, hw, hℓ⟩ := hasWindows_triangleSpaces.exists_isSeenWithin hf.2.1
  obtain ⟨ρ', ℓ', hw', hℓ'⟩ := hasWindows_triangleSpaces.exists_isSeenWithin hf'.2.1
  replace hw := fun i => (hw i).mono (le_max_left ρ ρ')
  replace hw' := fun i => (hw' i).mono (le_max_right ρ ρ')
  obtain ⟨C, hC⟩ := exists_isPatched_of_fields_near (P := Kp)
    (S := fun k => cond k (pieceTerm r₂ K₂ G₂) (pieceTerm r₁ K₁ G₁)) (φ := ![a, b, c, e])
    h₁ h₂ hG hclose
  -- the normalisation
  set B : NeckLength → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun T =>
    scaledTerm ({0, 2 * (T : ℝ)} : Finset ℝ) (Kg T) (Bg T) 0
  have hstrip := tendsto_neckLength.eventually hG
  have hB : IsGluedPotential a b c e S₁ S₂ B := by
    refine ⟨hstrip.mono fun T hT => isRectanglePotential_scaledTerm (φ := ![a, b, c, e]) hT
      (neckHeight_le T), ?_⟩
    refine ⟨C, fun ε hε => ?_⟩
    filter_upwards [tendsto_neckLength.eventually (hC ε hε), hstrip] with T hT hG
    have key := hT (neckHeight_le T) (isLongNeck_neckLength T) 0 m0 (fun k => L k 0)
      fun k => hL k 0 m0
    rw [hL0₁, hL0₂] at key
    rw [show rectangleModelMap (neckHeight_le T) (B T) =
      rectangleFramedMap (neckHeight_le T) (Kg T) (Bg T) 0 from
      (rectangleFramedMap_zero (φ := ![a, b, c, e]) hG).symm]
    exact key
  have hκ := hone S₁ S₂ B hS₁ hS₂ hB f f' hf hf' ℓ ℓ' _ hℓ hℓ' hw hw'
  have hnorm := (eventually_comap.1 (show ∀ᶠ T : NeckLength in comap Subtype.val atTop, _ from
    atTop_Ioi_eq (4 : ℝ) ▸ hκ)).and (eventually_gt_atTop (4 : ℝ))
  have hempty : ∀ {G : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)},
      changeBorder G (fun p => Ring.inverse (G p)) (noBorder d) = noBorder d := fun {G} =>
    eq_noBorder rfl rfl
  obtain ⟨hfr₁, he₁⟩ := ho₁1 _ hb₁
  obtain ⟨hfr₂, he₂⟩ := ho₂1 _ hb₂
  rw [hempty] at hfr₁ he₁ hfr₂ he₂
  rw [← he₁, ← he₂]
  refine eventually_rectangleFramedSign_patched (φ := ![a, b, c, e]) (L := L)
    (R₁ := triangleSpaces d) (R₂ := triangleSpaces d) hφg hsR hLc
    (fun τ hτ => ⟨realises_pieceMap hK₁ hr₁ hG₁ (z := (τ, 0)) hτ,
      isFredholm_pieceMap hK₁ hr₁ hG₁ (z := (τ, 0)) hτ⟩)
    (fun τ hτ => ⟨realises_pieceMap hK₂ hr₂ hG₂ (z := (τ, 0)) hτ,
      isFredholm_pieceMap hK₂ hr₂ hG₂ (z := (τ, 0)) hτ⟩)
    hasWindows_triangleSpaces hasWindows_triangleSpaces zero_mem_triangleForms
    zero_mem_triangleForms ho₁ ho₂ (f := f) (f' := f') (hD₁.symm ▸ hf) (hD₂.symm ▸ hf') hℓ hℓ' hw
    hw' hG ⟨C, fun ε hε => (hC ε hε).mono fun T hT hh hN τ hτ =>
      hT hh hN τ hτ (fun k => L k τ) fun k => hL k τ hτ⟩ (hnorm.mono ?_) rfl rfl hfr₁ hfr₂
  rintro T ⟨hT, h4⟩ hh hN
  have h := hT ⟨T, h4⟩ rfl
  simp only [neckValue, pieceValue] at h ⊢
  rw [ho₁0 f hf, ho₂0 f' hf']
  exact h

end FloerTheory.RectangleSigns

end
