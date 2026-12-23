/-
The sign of the border at the spliced sections of the first end.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.NormalForm.TurnGlue
import Canon.Lemmas.FloerTheory.RectangleSigns.VertexEnds.Readings
import Canon.Lemmas.FloerTheory.RectangleSigns.VertexLaw.FirstPieces
import Canon.Lemmas.FloerTheory.RectangleSigns.VertexLaw.FirstValue
import Canon.Lemmas.FloerTheory.RectangleSigns.VertexLaw.SplicedFraming
import Canon.Lemmas.FloerTheory.RectangleSigns.VertexLaw.Proofs.DiscPieceData

/-!
# The law at the first end

A rigid rectangle and a regular disc of index one at its first end are spliced to rectangles whose
border by the height column and the form at the point of the disc has minus the sign `κ` of gluing
the potentials times the sign of the rectangle times minus that of the orbit of the disc.  The
column may be replaced by one that vanishes late and the sections by late cuts glued, whose gauge
glues the gauges of the pieces (Ozsváth and Szabó, proof of Theorem 8.16, with signs).

## Main results

* `FloerTheory.RectangleSigns.exists_first_cut_value`: the sign at the glued cuts.
* `FloerTheory.RectangleSigns.isVertexSign_first_of_parity`: the sign of gluing for all shifts.
* `FloerTheory.RectangleSigns.hasVertexSign_first`: **the law at the first end**.
-/

open scoped Manifold ContDiff Topology ENNReal Real
open Set Metric Filter MeasureTheory HeegaardFloer SingularInstanton
open FloerAnalysis FloerAnalysis.Orientation FloerAnalysis.Punctured
open FloerAnalysis.Continuation (evalBorder)
open FarFloer.Signs

noncomputable section

namespace FloerTheory.RectangleSigns

/-- The inverse move of a column is the move back. -/
theorem moveFields_bandBack_eq_symm {d : ℕ} {h c₀ : ℝ} {hh : 1 / 5 ≤ h}
    (hc : |c₀| < bandRadius h) (hH : 1 / 5 ≤ h + c₀) (colb : RectangleE d h) :
    moveFields (isHeightMove_bandBack hh hc) hH hh colb =
      (moveFields (isHeightMove_band hh hc) hh hH).symm colb := by
  have hb := moveBorder_bandBack_eq_push (hh := hh) hc hH
    (⟨1, 0, fun _ => colb, fun _ => Fin.elim0, 0⟩ : RectangleBorder d hh)
  have h₂ := eq_of_heq (Sigma.mk.inj hb).2
  exact congrFun (congrArg Prod.fst (eq_of_heq (Sigma.mk.inj h₂).2)) (0 : Fin 1)

/-- **The sign of gluing at the first end does not see whole turns**: where it is the parity of
the indices for all generic angles, it is one number for all shifts. -/
theorem isVertexSign_first_of_parity {d : ℕ} {X : Type*} [TopologicalSpace X]
    [ChartedSpace (Fin d → ℂ) X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Ta Tb Tc Td : Set X}
    (F : FramedQuadruple (d := d) Ta Tb Tc Td) {x y z v w : X} (hx : x ∈ Ta ∩ Tb)
    (hy : y ∈ Tb ∩ Tc) (hz : z ∈ Tc ∩ Td) (hv : v ∈ Ta ∩ Td) (hw : w ∈ Ta ∩ Tb)
    {s : (Fin d → ℝ) → (Fin d → ℝ) → SignFunction d}
    {sgn : (Fin 4 → Fin d → ℝ) → ∀ H : ℝ, ∀ hH : 1 / 5 ≤ H,
      (ℝ × ℝ → RealLinearMaps d) → RectangleBorder d hH → ℤ}
    (hfirst : ∀ (a' a b c e : Fin d → ℝ), IsGeneric a' → IsGeneric a → IsGeneric b → IsGeneric c →
      IsGeneric e → ∀ H (hH : 1 / 5 ≤ H), IsVertexSign (-1) hH ![a, b, c, e] ![a', b, c, e] a' a
        (s a' a) (sgn ![a, b, c, e] H hH) (sgn ![a', b, c, e] H hH)
        ((-1) ^ ((endParity a + endParity b + endParity c + endParity e) *
          (endParity a' + endParity a)).val))
    (k n : ℤ) (H : ℝ) (hH : 1 / 5 ≤ H) :
    IsVertexSign (-1) hH ((F.shifted n).angles x y z v k) (F.angles w y z v k)
      (F.abc.ab.angle w) (shiftEnd n (F.abc.ab.angle x))
      (s (F.abc.ab.angle w) (shiftEnd n (F.abc.ab.angle x)))
      (sgn ((F.shifted n).angles x y z v k) H hH) (sgn (F.angles w y z v k) H hH)
      ((-1) ^ ((endParity (F.abc.ab.angle x) + endParity (F.abc.bc.angle y) +
          endParity (F.acd.bc.angle z) + endParity (F.acd.ac.angle v)) *
        (endParity (F.abc.ab.angle w) + endParity (F.abc.ab.angle x))).val) := by
  have key := hfirst _ _ _ _ _ (F.abc.ab.isGeneric w hw)
    (isGeneric_shiftEnd n (F.abc.ab.isGeneric x hx)) (F.abc.bc.isGeneric y hy)
    (F.acd.bc.isGeneric z hz) (isGeneric_shiftEnd k (F.acd.ac.isGeneric v hv)) H hH
  simp only [endParity_shiftEnd] at key
  exact key

open FloerAnalysis.MultiAnalyticData

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D) {i j l o : Fin N}
  (hij : i ≠ j) (hjl : j ≠ l) (hlo : l ≠ o) (hio : i ≠ o)
  {P : Fin 4 → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  (hP : ∀ m, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (P m))
  {σ : Fin 4 → ℝ → ℝ} {J : RectangleFields D.Surface D.d}
  (hJ : IsMovedRectangleFamily Δ.nearDiagonal Δ.metric P σ J)
  {W' : Type*} [MetricSpace W'] {f₀ : SymmetricProductSpace D.Surface D.d → W'}
  (hemb : Topology.IsEmbedding f₀)
  {x₀ w₀ : D.Generator i j} {y z v : SymmetricProductSpace D.Surface D.d}
  (hy : y ∈ torus (range ∘ D.curve j) ∩ torus (range ∘ D.curve l))
  (hz : z ∈ torus (range ∘ D.curve l) ∩ torus (range ∘ D.curve o))
  (hv : v ∈ torus (range ∘ D.curve i) ∩ torus (range ∘ D.curve o))
  {M M₀ : Set (ℝ × C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d))}
  (hS : IsRectangleSpace (D.curve i) (D.curve j) (D.curve l) (D.curve o) J w₀.1 y z v M)
  (hS₀ : IsRectangleSpace (D.curve i) (D.curve j) (D.curve l) (D.curve o) J x₀.1 y z v M₀)
  (hM₀ : ∀ q ∈ M₀, 1 / 5 ≤ q.1)
  {q : ℝ × C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)} (hq : q ∈ M₀)
  (hq₅ : 1 / 5 < q.1)
  {F : FramedQuadruple (d := D.d) (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
    (torus (range ∘ D.curve l)) (torus (range ∘ D.curve o))} (hF : F.ExtendsLocally)
  {s : (Fin D.d → ℝ) → (Fin D.d → ℝ) → SignFunction D.d}
  (hsys : IsSignSystem s) (hins : IsNormalised s)
  {sgn : (Fin 4 → Fin D.d → ℝ) → ∀ H : ℝ, ∀ hH : 1 / 5 ≤ H,
    (ℝ × ℝ → RealLinearMaps D.d) → RectangleBorder D.d hH → ℤ}
  (hsgn : ∀ φ, IsGenericEnds φ → IsRectangleSignSystem φ (sgn φ))
  (hrot : ∀ φ, IsGenericEnds φ → ∀ (m : ℤ) (H : ℝ) (hH : 1 / 5 ≤ H) (B : ℝ × ℝ → _)
    (f : RectangleBorder D.d hH),
    IsRectanglePotential H φ B → IsRectangleFraming f (rectangleModelMap hH B) →
    sgn (rotatedEnds m φ) H hH (rotatedTerm m B)
      (gaugeBorder hH (isInvertibleGauge_rotationField H D.d m) f) = sgn φ H hH B f)
  {κ : ℤ}
  (hκ : ∀ (k n : ℤ) (H : ℝ) (hH : 1 / 5 ≤ H), IsVertexSign (-1) hH
    ((F.shifted n).angles x₀.1 y z v k) (F.angles w₀.1 y z v k) (F.abc.ab.angle w₀.1)
    (shiftEnd n (F.abc.ab.angle x₀.1))
    (s (F.abc.ab.angle w₀.1) (shiftEnd n (F.abc.ab.angle x₀.1)))
    (sgn ((F.shifted n).angles x₀.1 y z v k) H hH) (sgn (F.angles w₀.1 y z v k) H hH) κ)
  {φu : D.DiscClass w₀ x₀}
  (hμ : IsMaslovIndex (range ∘ D.curve i) (range ∘ D.curve j) φu 1)
  {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
  (hu : u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) (P 0) (torus (range ∘ D.curve i))
    (torus (range ∘ D.curve j)) w₀.1 x₀.1 φu)
  (hreg : TR.IsRegularDisc 4 (P 0) (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j)) w₀.1
    x₀.1 u)
  {O : Set C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
  (hO : O ∈ unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) (P 0) (torus (range ∘ D.curve i))
    (torus (range ∘ D.curve j)) w₀.1 x₀.1 φu) (huO : u ∈ O)
  {ε₁ ε₂ : ℤ}
  (hε₁ : rigidRectangleSign (D.curve i) (D.curve j) (D.curve l) (D.curve o) J
    (rectangleOrientation J F sgn x₀.1 y z v) q = ε₁)
  (hε₂ : -(orientationOfSigns hsys hins hF.1.1
      fun _ hJ => FarFloer.Signs.isTamedPath_of_isPath (A := Δ.pairData i j hij) hJ :
      CoherentOrientation {Q : D.PathOn | (Δ.pairData i j hij).IsPath Q}
        (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))).diskSign
      (x := w₀) (y := x₀) (P 0) φu O = ε₂)

include Δ hP hJ hF hS₀ hsgn hrot hy hz hv in
/-- The turned piece of the rectangle, with the column moved back. -/
theorem first_rectangle_piece {h c₀ ρ R : ℝ} {hh : 1 / 5 ≤ h}
    {Φ : (ℝ × ℝ) × (Fin D.d → ℂ) → SymmetricProductSpace D.Surface D.d}
    {Ψ : (ℝ × ℝ) × SymmetricProductSpace D.Surface D.d → Fin D.d → ℂ}
    {V : Set ((ℝ × ℝ) × (Fin D.d → ℂ))}
    {W : Set ((ℝ × ℝ) × SymmetricProductSpace D.Surface D.d)}
    (hc₁ : IsRectangleChart (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) (torus (range ∘ D.curve o)) h x₀.1 y z v Φ Ψ V W ρ R)
    {η₁ : RectangleW D.d hh} (hη₁ : IsDecayingSection hh ρ η₁) {k : ℤ}
    {G : ℝ × ℝ → RealLinearMaps D.d} (hG : IsGaugedReading F x₀.1 y z v hh Φ c₀ η₁ k G)
    {colb : RectangleE D.d h} (hb : IsRectangleFraming ⟨1, 0, fun _ => colb, fun _ => Fin.elim0, 0⟩
      (sliceLinearization J hh Φ c₀ η₁))
    {e : ℤ}
    (he : rectangleFramedSign hG.le_height (sgn (F.angles x₀.1 y z v k) (h + c₀) hG.le_height)
        (gaugedStructure J (h + c₀) (moveChart (bandBack h c₀) Φ)
          (rep η₁ ∘ movePoint (bandBack h c₀)) G)
        (gaugedTerm J (h + c₀) (moveChart (bandBack h c₀) Φ)
          (rep η₁ ∘ movePoint (bandBack h c₀)) G)
        ⟨1, 0, fun _ => (gaugeFields hG.le_height hG.invertible).symm
          ((moveFields (isHeightMove_band hh hG.abs_lt) hh hG.le_height).symm colb),
          fun _ => Fin.elim0, 0⟩ = e) (n : ℤ) :
    let G₁ := fun p => G p * rotationField D.d (-n) p
    let K₁ := gaugedStructure J (h + c₀) (moveChart (bandBack h c₀) Φ)
      (rep η₁ ∘ movePoint (bandBack h c₀)) G₁
    let B₁ := gaugedTerm J (h + c₀) (moveChart (bandBack h c₀) Φ)
      (rep η₁ ∘ movePoint (bandBack h c₀)) G₁
    let φ₁ := (F.shifted n).angles x₀.1 y z v (k + n)
    IsGenericEnds φ₁ ∧
      IsFramedStrip ({0, h + c₀} : Finset ℝ) K₁ B₁ (φ₁ 3) (φ₁ 0) (cornerEnds (h + c₀) φ₁) ∧
      ∃ hI : IsInvertibleGauge (h + c₀) G₁,
        IsRectangleFraming ⟨1, 0, fun _ => (gaugeFields hG.le_height hI).symm
            (moveFields (isHeightMove_bandBack hh hG.abs_lt) hG.le_height hh colb),
            fun _ => Fin.elim0, 0⟩ (rectangleFramedMap hG.le_height K₁ B₁ 1) ∧
        rectangleFramedSign hG.le_height (sgn φ₁ (h + c₀) hG.le_height) K₁ B₁
          ⟨1, 0, fun _ => (gaugeFields hG.le_height hI).symm
            (moveFields (isHeightMove_bandBack hh hG.abs_lt) hG.le_height hh colb),
            fun _ => Fin.elim0, 0⟩ = e := by
  intro G₁ K₁ B₁ φ₁
  have hφk := FramedQuadruple.isGenericEnds_angles F x₀.2 hy hz hv k
  obtain ⟨hfr, heq⟩ := hG.turned_column_sign Δ hP hJ hF hc₁ hη₁ (-n) hS₀ hsgn hrot hφk hb
  have hG' := hG.mul_turns Δ hP hJ hF hc₁ hη₁ (-n)
  have hK := (hG'.framed Δ hP hJ hS₀ hc₁ hη₁
    (FramedQuadruple.ExtendsLocally.shifted hF (- -n))).1
  have e₀ := angles_shifted_rotated F x₀.1 y z v k (-n)
  have hφ₁ := isGenericEnds_rotatedEnds (-n) hφk
  rw [← e₀] at hφ₁
  simp only [neg_neg, sub_neg_eq_add] at hφ₁ hK heq
  rw [← moveFields_bandBack_eq_symm (hh := hh) hG.abs_lt hG.le_height] at hfr heq
  exact ⟨hφ₁, hK, hG'.invertible, hfr, heq.trans (by
    rw [moveFields_bandBack_eq_symm (hh := hh) hG.abs_lt hG.le_height]; exact he)⟩

include Δ hij hjl hlo hio hP hJ hy hz hv hS₀ hM₀ hq hF hsgn hε₁ in
/-- The section of the rigid piece and the sign of a column near its height column. -/
theorem exists_rigid_column {h c₀ ρ R : ℝ} (hh : 1 / 5 ≤ h)
    {Φ : (ℝ × ℝ) × (Fin D.d → ℂ) → SymmetricProductSpace D.Surface D.d}
    {Ψ : (ℝ × ℝ) × SymmetricProductSpace D.Surface D.d → Fin D.d → ℂ}
    {V : Set ((ℝ × ℝ) × (Fin D.d → ℂ))}
    {W : Set ((ℝ × ℝ) × SymmetricProductSpace D.Surface D.d)}
    (hc₁ : IsRectangleChart (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) (torus (range ∘ D.curve o)) h x₀.1 y z v Φ Ψ V W ρ R)
    (hqh : q.1 = h + c₀) (hc₀ : |c₀| < bandRadius h) {C₀ : Finset ℝ} {hC : IsSpaced C₀}
    (hC₀ : C₀ = {0, h}) {ξ : PuncturedSections D.d hC 4}
    (hsec : IsBandSection h Φ ρ c₀ (rep ξ) q.2)
    (hzero : heightMap (heightLead h Φ J) (heightZero h Φ J) (deriv (rectangleBandWeight h))
      (c₀, ξ) = 0)
    (hbij : Function.Bijective (fderiv ℝ (heightMap (hC := hC) (p := 4) (heightLead h Φ J)
      (heightZero h Φ J) (deriv (rectangleBandWeight h))) (c₀, ξ))) :
    ∃ ξ₀ : RectangleW D.d hh, rep ξ₀ = rep ξ ∧ IsDecayingSection hh ρ ξ₀ ∧
      ∃ η > 0, ∀ colb : RectangleE D.d h,
        ‖colb - heightLinearization J hh Φ c₀ ξ₀ (1, 0)‖ ≤ η →
        ∀ η₁ : RectangleW D.d hh, IsDecayingSection hh ρ η₁ → ‖η₁ - ξ₀‖ ≤ η →
        IsRectangleFraming ⟨1, 0, fun _ => colb, fun _ => Fin.elim0, 0⟩
            (sliceLinearization J hh Φ c₀ η₁) ∧
          ∀ (k : ℤ) (G : ℝ × ℝ → RealLinearMaps D.d)
            (hG : IsGaugedReading F x₀.1 y z v hh Φ c₀ η₁ k G),
            rectangleFramedSign hG.le_height (sgn (F.angles x₀.1 y z v k) (h + c₀) hG.le_height)
              (gaugedStructure J (h + c₀) (moveChart (bandBack h c₀) Φ)
                (rep η₁ ∘ movePoint (bandBack h c₀)) G)
              (gaugedTerm J (h + c₀) (moveChart (bandBack h c₀) Φ)
                (rep η₁ ∘ movePoint (bandBack h c₀)) G)
              ⟨1, 0, fun _ => (gaugeFields hG.le_height hG.invertible).symm
                ((moveFields (isHeightMove_band hh hG.abs_lt) hh hG.le_height).symm colb),
                fun _ => Fin.elim0, 0⟩ = ε₁ := by
  obtain ⟨ξ₀, hξ₀, hsec₀, hr, hb⟩ := exists_rigidReading (a := D.curve i) (b := D.curve j)
    (c := D.curve l) (e := D.curve o) (hS₀.smooth q hq) hh hc₁ hqh hc₀ hC₀ hsec hzero hbij
  obtain ⟨r₀, hr₀, hle₀⟩ := hsec₀.exists_norm_le
  obtain ⟨_, _, _, _, -, -, hξd⟩ :=
    hS₀.isDecayingSection Δ hij hjl hlo hio hP hJ hq hr (hqh ▸ hM₀ q hq)
  obtain ⟨η, hη, hV4⟩ := exists_rigidPiece_sign Δ hij hjl hlo hio hP hJ hS₀ hM₀ hF
    (fun k => hsgn _ (FramedQuadruple.isGenericEnds_angles F x₀.2 hy hz hv k)) x₀.2 hy hz hv hq
    hc₁ hr hsec₀ hb
  exact ⟨ξ₀, hξ₀, ⟨hξd.smooth, ⟨r₀, hr₀, hle₀⟩, hξd.decay⟩, η, hη, fun colb hcol η₁ hd hn =>
    ⟨(hV4 colb hcol η₁ hd hn).1, fun k G hG => ((hV4 colb hcol η₁ hd hn).2 k G hG).2.trans hε₁⟩⟩

include Δ hij hjl hlo hio hP hJ hemb hy hz hv hS hS₀ hM₀ hq hF hsys hins hsgn hrot hκ hμ hu hreg hO
  huO hε₁ hε₂ in
/-- **The sign at the glued cuts.** -/
theorem exists_first_cut_value :
    letI : MetricSpace (SymmetricProductSpace D.Surface D.d) := hemb.comapMetricSpace f₀
    ∀ {h c₀ ρ R : ℝ} (hh : 1 / 5 ≤ h)
      {Φ : Bool → (ℝ × ℝ) × (Fin D.d → ℂ) → SymmetricProductSpace D.Surface D.d}
      {Ψ : Bool → (ℝ × ℝ) × SymmetricProductSpace D.Surface D.d → Fin D.d → ℂ}
      {V : Bool → Set ((ℝ × ℝ) × (Fin D.d → ℂ))}
      {W : Bool → Set ((ℝ × ℝ) × SymmetricProductSpace D.Surface D.d)}
      {C : Bool → Finset ℝ} {hC : ∀ b, IsSpaced (C b)} {m : Bool → ℕ}
      {P' : ∀ b, PuncturedPiece (CR.realSubspace D.d) (hC b) 4 (Fin (m b) → ℝ)} {p₀ : ℝ × ℝ}
      {ℓ : (Fin D.d → ℂ) →L[ℝ] ℝ},
      IsVertexData true (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
        (torus (range ∘ D.curve l)) (torus (range ∘ D.curve o)) x₀.1 y z v w₀.1 q u J (P 0)
        h c₀ ρ R Φ Ψ V W P' p₀ ℓ →
      ∃ ξ₀ : RectangleW D.d hh, rep ξ₀ = rep (P' true).sol ∧ IsDecayingSection hh ρ ξ₀ ∧
      ∃ η > 0, ∃ N₀ : ℝ, ∀ n ≥ N₀, ∀ η₁ : RectangleW D.d hh, IsDecayingSection hh ρ η₁ →
        rep η₁ = cutField n (rep (P' true).sol) → ‖η₁ - ξ₀‖ ≤ η →
        Continuation.IsDecayingSection ρ (cutField n (rep (P' false).sol)) →
        ∀ (colb : RectangleE D.d h) (w₁ : ℝ),
          ‖colb - heightLinearization J hh (Φ true) c₀ ξ₀ (1, 0)‖ ≤ η →
          (∀ᵐ e ∂puncturedMeasure ({0, h} : Finset ℝ), w₁ < |e.2| → colb e = 0) →
          (∀ᶠ T in atTop, ∃ ξT : RectangleW D.d hh, IsDecayingSection hh ρ ξT ∧
            rep ξT = glueStart T (cutField n (rep (P' true).sol))
              (cutField n (rep (P' false).sol))) →
          ∀ᶠ T in atTop, ∀ ξT : RectangleW D.d hh, IsDecayingSection hh ρ ξT →
            rep ξT = glueStart T (cutField n (rep (P' true).sol))
              (cutField n (rep (P' false).sol)) →
            IsRectangleFraming ⟨1, 1, fun _ => colb,
                fun e _ => (ℓ.comp (rectangleEval hh (p₀ + (0, 2 * GLUA.pieceShift T true)))) e,
                fun _ _ => 0⟩ (sliceLinearization J hh (glueVertex true T Φ) c₀ ξT) →
            rectangleOrientation J F sgn w₀.1 y z v h hh (glueVertex true T Φ) c₀ ξT
              ⟨1, 1, fun _ => colb,
                fun e _ => (ℓ.comp (rectangleEval hh (p₀ + (0, 2 * GLUA.pieceShift T true)))) e,
                fun _ _ => 0⟩ = -(κ * (ε₁ * ε₂)) := by
  let : MetricSpace (SymmetricProductSpace D.Surface D.d) := hemb.comapMetricSpace f₀
  intro h c₀ ρ R hh Φ Ψ V W C hC m P' p₀ ℓ H
  have hc₁ : IsRectangleChart (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) (torus (range ∘ D.curve o)) h x₀.1 y z v (Φ true) (Ψ true)
      (V true) (W true) ρ R := H.joined.rectangle
  have hc₂ : TR.IsDiscChart (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j)) w₀.1 x₀.1
      (Φ false) (Ψ false) (V false) (W false) ρ R := H.joined.disc
  have hc₀ := H.abs_lt
  have hH : 1 / 5 ≤ h + c₀ := H.height_eq ▸ hM₀ q hq
  obtain ⟨-, hsec, hzero, hbij⟩ := H.bijective_sol (by norm_num) (by norm_num)
  obtain ⟨ξ₀, hξ₀, hξd, η, hη, hV4⟩ := exists_rigid_column Δ hij hjl hlo hio hP hJ hy hz hv hS₀
    hM₀ hq hF hsgn hε₁ hh hc₁ H.height_eq hc₀ H.punctures hsec hzero hbij
  refine ⟨ξ₀, hξ₀, hξd, ?_⟩
  have hK : (Δ.pairData i j hij).IsPath (P 0) := hP 0
  have hSJ := isStraightJoining_const (Δ.pairData i j hij).toNearlySymmetricData hK 0
  obtain ⟨Na, hNa⟩ := exists_cut_disc_sign_of_isRegularDisc Δ hij two_lt_four four_ne_top
    (𝒥 := {Q : D.PathOn | (Δ.pairData i j hij).IsPath Q}) (fun _ h => h) hF.1.1
    (orientationOfSigns hsys hins hF.1.1
      fun _ hJ => FarFloer.Signs.isTamedPath_of_isPath (A := Δ.pairData i j hij) hJ)
    hK hμ hu hreg hO huO hemb H hc₂ 1 one_pos
  obtain ⟨Nb, hNb⟩ := exists_discPieceData Δ hij two_lt_four four_ne_top hsys hins hF.1.1 hK hμ hu
    hreg hO huO hemb H hc₂
  refine ⟨η, hη, max Na Nb, fun n hn η₁ hη₁ hrep₁ hnear hf₂ colb w₁ hcol hcolz hex => ?_⟩
  obtain ⟨hf₁, hG₁⟩ := hV4 colb hcol η₁ hη₁ hnear
  obtain ⟨-, -, -, -, -, -, hover, -⟩ :=
    hNa n ((le_max_left _ _).trans hn) (cutField n (rep (P' false).sol)) fun _ _ => rfl
  have h₁z : ∀ p : ℝ × ℝ, n + 1 ≤ |p.2| → rep η₁ p = 0 := fun p hp => by
    rw [hrep₁, cutField_eq_zero _ hp]
  have h₂z : ∀ p : ℝ × ℝ, n + 1 ≤ |p.2| →
      cutField n (rep (P' false).sol) p = 0 := fun p hp => cutField_eq_zero _ hp
  have hnR : n + 1 < max (n + 2) (R + 1) :=
    (by linarith : n + 1 < n + 2).trans_le (le_max_left _ _)
  obtain ⟨k, k₂, G, G₂, MM, hG, hG₂, hst, hMM, hov, hread, hglue⟩ :=
    exists_first_pieces Δ hP hJ hij hF hc₀ hH H.joined hSJ hη₁ hf₂ h₁z h₂z hover hnR
      (le_max_right _ _)
  obtain ⟨L₂, o₂, hK₂, hL₂, hR₂, hc₂', hL₀, hpot, ho₂, hs₂, hf₂', he₂⟩ :=
    hNb n ((le_max_right _ _).trans hn) (cutField n (rep (P' false).sol)) (fun _ _ => rfl) _ hnR
      (le_max_right _ _) 0 k₂ G₂ MM
      hG₂ hst
  simp only [shiftEnd_zero] at hpot hs₂
  simp only [cond_true, neg_one_mul] at he₂
  obtain ⟨hφ₁, hK₁, hI, hfr, heq⟩ := first_rectangle_piece Δ hP hJ hy hz hv hS₀ hF hsgn hrot hc₁
    hη₁ hG hf₁ (hG₁ k G hG) k₂
  have hw := w₀.2
  have hφ := FramedQuadruple.isGenericEnds_angles F hw hy hz hv (k + k₂)
  have : Nonempty (RectangleW D.d hh) := ⟨0⟩
  obtain ⟨ξc, hξc⟩ : ∃ ξc : ℝ → RectangleW D.d hh, ∀ T, (∃ ξ : RectangleW D.d hh,
      IsDecayingSection hh ρ ξ ∧ rep ξ = glueStart T (cutField n (rep (P' true).sol))
        (cutField n (rep (P' false).sol))) →
      IsDecayingSection hh ρ (ξc T) ∧ rep (ξc T) = glueStart T (cutField n (rep (P' true).sol))
        (cutField n (rep (P' false).sol)) := by
    exact ⟨fun T => Classical.epsilon _, fun T hT => Classical.epsilon_spec hT⟩
  have key := exists_value_glueStart Δ hP hJ hS hF (k := k + k₂) hφ (hsgn _ hφ) hc₀ hH
    (φm := F.abc.ab.angle w₀.1) (φp := shiftEnd k₂ (F.abc.ab.angle x₀.1))
    (G₁ := fun p => G p * rotationField D.d (-k₂) p) (G₂ := G₂) (colb := colb) (w₁ := w₁)
    (L₂ := L₂) (o₂ := o₂) (p₀ := p₀) (ℓ := ℓ) (ε₁ := ε₁) (ε₂ := ε₂) (κ := κ) (M := MM) (ρ := ρ)
    (ΦT := fun T => glueVertex true T Φ) (ξT := ξc)
    (K₂ := fun a => lead (gaugedRep (stillRep (Continuation.memberRep (Φ false) (fun _ => P 0)
      (cutField n (rep (P' false).sol))) (max (n + 2) (R + 1))) (P 0) G₂)
      (Scaling.scaledPath (fun _ _ => a.1) (P 0)) a.2)
    (B₂ := (gaugedRep (stillRep (Continuation.memberRep (Φ false) (fun _ => P 0)
      (cutField n (rep (P' false).sol))) (max (n + 2) (R + 1))) (P 0) G₂).potential)
    (D₂ := scalingOperator (gaugedRep (stillRep (Continuation.memberRep (Φ false) (fun _ => P 0)
      (cutField n (rep (P' false).sol))) (max (n + 2) (R + 1))) (P 0) G₂) (P 0))
    hφ₁ ((hsgn _ hφ₁).model _ hH) (hκ (k + k₂) k₂ (h + c₀) hH) hK₁ hI hMM hov hcolz hfr heq
    hK₂ hL₂ hR₂ hc₂' ho₂ hpot hL₀ hs₂ H.point hf₂' (he₂.trans hε₂) ?_ ?_
  · filter_upwards [key, hex, hread, eventually_ge_atTop (|h| + R + 1)]
      with T hT hexT hrd hTR ξT hξT hrepT hfrT
    obtain ⟨hdT, hrT⟩ := hξc T hexT
    obtain rfl : ξT = ξc T :=
      punctured_eq_of_rep_eq (by norm_num) (by norm_num) (hrepT.trans hrT.symm)
    have hgr := hrd _ hdT (by rw [hrT, hrep₁])
    rw [hgr.rectangleOrientation_eq Δ hP hJ hS hF (H.joined.isRectangleChart_glue hTR) hdT
      (fun k => hsgn _ (FramedQuadruple.isGenericEnds_angles F hw hy hz hv k))
      (fun k => FramedQuadruple.isGenericEnds_angles F hw hy hz hv k) hfrT]
    exact hT hgr
  · filter_upwards [hex, hread, eventually_ge_atTop (|h| + R + 1)] with T hexT hrd hTR
    obtain ⟨hdT, hrT⟩ := hξc T hexT
    exact ⟨_, _, _, _, H.joined.isRectangleChart_glue hTR, hdT,
      hrd _ hdT (by rw [hrT, hrep₁])⟩
  · intro e he
    filter_upwards [hglue e he, hex] with T hgl hexT
    exact hgl _ (by rw [(hξc T hexT).2, hrep₁])

include Δ hij hjl hlo hio hP hJ hemb hy hz hv hS hS₀ hM₀ hq hq₅ hF hsys hins hsgn hrot hκ hμ hu
  hreg hO huO hε₁ hε₂ in
/-- **The law at the first end**: the sign of the border at the spliced sections is minus `κ`
times the sign of the rectangle times minus that of the orbit of the disc. -/
theorem hasVertexSign_first :
    HasVertexSign (D.curve i) (D.curve j) (D.curve l) (D.curve o) true x₀.1 y z v w₀.1 q u J (P 0)
      hemb M (rectangleOrientation J F sgn w₀.1 y z v) (κ * (ε₁ * ε₂)) := by
  let : MetricSpace (SymmetricProductSpace D.Surface D.d) := hemb.comapMetricSpace f₀
  intro h c₀ ρ R hh Φ Ψ V W C hC hC₀ m P' p₀ ℓ H
  have hpos : 1 / 5 < h + c₀ := H.height_eq ▸ hq₅
  have hρ := H.joined.rectangle.radius_pos
  have hw := w₀.2
  have hφ := fun k => FramedQuadruple.isGenericEnds_angles F hw hy hz hv k
  have hK : (Δ.pairData i j hij).IsPath (P 0) := hP 0
  have hdisc := exists_bijective_eval_of_isRegularDisc Δ hij two_lt_four four_ne_top hK hμ hu hreg
    hemb H H.joined.disc
  have hdec₂ : Continuation.IsDecayingSection ρ (rep (P' false).sol) := by
    obtain ⟨hsm, hends⟩ := TR.hasSmoothDiscs (Δ.pairData i j hij) w₀ x₀ ⟨P 0, hK⟩ u
      (TR.mem_moduliSpace_iff_isDisc.1 hu).1
    exact H.isDecayingSection_disc (a := w₀) (b := x₀) H.joined.disc hsm hends
  obtain ⟨ξ₀, hξ₀, hdec₁, η, hη, N₀, hval⟩ := exists_first_cut_value Δ hij hjl hlo hio hP hJ hemb
    hy hz hv hS hS₀ hM₀ hq hF hsys hins hsgn hrot hκ hμ hu hreg hO huO hε₁ hε₂ hh H
  obtain ⟨colb, w₁, δ₁, hδ₁, hnear, hzero, hspl⟩ := exists_spliced_framing Δ hP hJ hemb (k := true)
    hS hF (fun k => hsgn _ (hφ k)) hφ hij hh hpos hC₀ H hdisc ξ₀ hξ₀ η hη
  obtain ⟨Nc, hNc⟩ := exists_cut_vertex P' hh H.punctures hC₀ hξ₀ hdec₁ hdec₂ hρ
    (lt_min hη hδ₁)
  obtain ⟨hn, hcuts, ⟨η₁, hrep₁, hd₁⟩, hd₂, hT⟩ := hNc (max N₀ Nc) (le_max_right _ _)
  have hdist : ‖η₁ - ξ₀‖ ≤ η := by
    obtain ⟨η', hrep', hle'⟩ := hcuts true
    rw [norm_sub_eq_of_rep_eq two_lt_four four_ne_top H.punctures (hrep₁.trans hrep'.symm) hξ₀]
    exact hle'.trans (min_le_left _ _)
  obtain ⟨Kf, hKf, hfrn⟩ := exists_norm_frameSections_le (d := D.d) (p := 4) (hC := hC) hC₀
  have hex : ∀ᶠ T in atTop, ∃ ξT : RectangleW D.d hh, IsDecayingSection hh ρ ξT ∧
      rep ξT = glueStart T (cutField (max N₀ Nc) (rep (P' true).sol))
        (cutField (max N₀ Nc) (rep (P' false).sol)) := by
    filter_upwards [hT, eventually_isLongNeck C] with T hT hL
    obtain ⟨ξ, ξ', he, hrep, -, hd⟩ := hT hL
    exact ⟨ξ', hd, he.trans hrep⟩
  have hv' := hval (max N₀ Nc) (le_max_left _ _) η₁ hd₁ hrep₁ hdist hd₂ colb w₁ hnear hzero hex
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.1
    (hspl.and (hT.and (hv'.and (eventually_ge_atTop (|h| + R + 1)))))
  refine ⟨min (min (δ₁ / (Kf + 1)) δ₁) (h + c₀ - 1 / 5),
    lt_min (lt_min (by positivity) hδ₁) (sub_pos.2 hpos), T₀,
    fun T hT' hL mb ζ ξ hm hζ hξ hr => ?_⟩
  obtain ⟨hsp, hcut, hvT, hTR⟩ := hT₀ T (le_of_lt hT')
  obtain ⟨ξc, ξc', hec, hrepc, hdistc, hdc⟩ := hcut hL
  have hH : 1 / 5 ≤ h + (mb.1.1 - h) := by
    have := (_root_.abs_le.1 (hm.trans (min_le_right _ _))).1
    linarith
  obtain ⟨V', W'', ρ', R', -, -, hξd⟩ :=
    hS.isDecayingSection Δ hij hjl hlo hio hP hJ mb.2 hr hH
  have hδ : |mb.1.1 - h - c₀| ≤ δ₁ := by
    rw [sub_sub]
    exact hm.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hζ' : ‖frameSections hC hC₀ hL (gluedSection P' hL + ζ) -
      frameSections hC hC₀ hL (gluedSection P' hL)‖ ≤ δ₁ := by
    rw [← map_sub, add_sub_cancel_left]
    refine (hfrn T hL ζ).1.trans ((mul_le_mul_of_nonneg_left
      (hζ.trans ((min_le_left _ _).trans (min_le_left _ _))) hKf).trans ?_)
    rw [mul_div, div_le_iff₀ (by linarith)]
    nlinarith
  obtain ⟨hfr, hfr', heq⟩ := hsp hL (mb.1.1 - h) c₀ _ ξc ξ ξc' hδ (by simpa using hδ₁.le) hζ'
    (hdistc.trans (min_le_right _ _)) hξ hec hξd hdc
  exact ⟨hfr, heq.trans (hvT ξc' hdc (hec.trans hrepc) hfr')⟩

end FloerTheory.RectangleSigns

end
