/-
Cylinders which are cut at other places or read backwards.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.CarriedPieces
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.KeptSigns
import Canon.Lemmas.FurtherProofs.InstantonKnot.Sobolev.WholeIdentification

/-!
# Translations of cylinders

It does not matter where a cylinder is cut, up to translations.  A cylinder which is read backwards
is cut in the same way, but the pieces change their places.

## Main definitions

* `FurtherProofs.InstantonKnot.MetricFrame.translations`: the translations of sections.
* `FurtherProofs.InstantonKnot.MetricFrame.linePieces`: the sections over a cylinder are cut.

## Main results

* `FurtherProofs.InstantonKnot.MetricFrame.areMoved_linePieces_neck`: other necks of the cylinder
  cut it in the same way.
* `FurtherProofs.InstantonKnot.MetricFrame.areMoved_linePieces`: the place of the first cut does
  not matter.
* `FurtherProofs.InstantonKnot.MetricFrame.areMoved_linePieces_neg`: **a cylinder which is read
  backwards** is cut in the same way.
-/

open scoped Manifold ContDiff Topology BoundedContinuousFunction
open Set Filter Manifold MeasureTheory UniformSpace
open FurtherProofs.PropertyP

noncomputable section

namespace FurtherProofs.InstantonKnot

section Whole

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold I' ∞ N] [MeasurableSpace N] [BorelSpace N] [BoundarylessManifold I' N]
  [SigmaCompactSpace N] [T2Space N] {n : ℕ} {T : MetricFrame I M n} {T' : MetricFrame I' N n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {F : MetricBundle T V} {F' : MetricBundle T' V} {j : OpenPartialHomeomorph N M}
  (W : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Sections are carried along an identification of two manifolds. -/
private theorem isCarriedAlong (h : F'.IsIdentification F j) (hs : j.source = univ)
    (ht : j.target = univ) : IsCarriedAlong (h.jetEquiv hs ht).toContinuousLinearEquiv
      (h.toIsIdentification.lpEquiv W hs ht).toContinuousLinearEquiv j (fun _ => .id ℝ V)
        fun _ => .id ℝ W where
  tendsto_ae p hp := (h.toIsIdentification.ae_comp hp).mono fun x hx => hx (hs ▸ mem_univ x)
  jetValue_eq u := by
    have h1 := h.toIsIdentification.coeFn_lpEquiv hs ht (F.jetValue u)
    rw [← h.jetValue_jetEquiv hs ht u] at h1
    exact h1
  apply_eq f := h.toIsIdentification.coeFn_lpEquiv hs ht f

end Whole

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [CompactSpace N] [T2Space N]

/-- The slices of an end carry the Borel sets. -/
local instance lineMeasurableSpace : MeasurableSpace N := borel N

/-- The slices of an end carry the Borel sets. -/
local instance lineBorelSpace : BorelSpace N := ⟨rfl⟩

variable {n : ℕ} {T : MetricFrame I N n} {V : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {F : MetricBundle T.cylinder V}
  (hF : ∀ c, F.IsIdentification F (translate N c)) (W : Type*) [NormedAddCommGroup W]
  [InnerProductSpace ℝ W]

namespace MetricFrame

/-- The translations of the sections over a cylinder. -/
def translations : Set ((F.jets ≃ₗᵢ[ℝ] F.jets) ×
    (Lp W 2 T.cylinder.volume ≃ₗᵢ[ℝ] Lp W 2 T.cylinder.volume)) :=
  range fun c => ((hF c).jetEquiv rfl rfl, (hF c).toIsIdentification.lpEquiv W rfl rfl)

variable (T) in
/-- The neck of a cylinder with times of the sign `ε`. -/
private def lineNeck {ε : ℝ} (hε : ε * ε = 1) (a : ℝ) {b : ℝ} (hb : 0 < b) :
    LongNeck T.cylinder (fun p : ℝ × N => ε * p.1 + 2 * a) T.cylinder (fun p : ℝ × N => -ε * p.1)
      T.cylinder b := (T.cylinderEnd ε hε).laterNeck a hb

variable {ε : ℝ} (hε : ε * ε = 1)

/-- The sections over a cylinder with times of the sign `ε` are cut. -/
def linePieces (a : ℝ) (r : Ioi (0 : ℝ)) : Pieces F.jets (Lp W 2 T.cylinder.volume)
    (F.jets × F.jets) (Lp W 2 T.cylinder.volume × Lp W 2 T.cylinder.volume) :=
  (lineNeck T hε a r.2).pieces W (F.isIdentification_ofSet _)
    ((hF _).restrOpen (isOpen_lt (by fun_prop) continuous_const))

private theorem isCarried_neck (a a' : ℝ) (r : Ioi (0 : ℝ)) {s : ℝ × N → ℝ}
    {X : LongNeck T.cylinder s T.cylinder (fun p : ℝ × N => -ε * p.1) T.cylinder r}
    {h₁ : F.IsIdentification F X.left} {h₂ : F.IsIdentification F X.right}
    (hs : ∀ p, neckLeft (s p / r - 1) = neckLeft ((ε * p.1 + 2 * a') / r - 1))
    (hl : ∀ p, X.left p = p) (hr : ∀ p, X.right p = (p.1 + ε * (2 * r - 2 * a'), p.2)) :
    (linePieces hF W hε a r).IsCarried (X.pieces W h₁ h₂)
      ((hF (ε * (2 * a' - 2 * a))).jetEquiv rfl rfl).toContinuousLinearEquiv
      ((hF (ε * (2 * a' - 2 * a))).toIsIdentification.lpEquiv W rfl rfl).toContinuousLinearEquiv
      (((hF (ε * (2 * a' - 2 * a))).jetEquiv rfl rfl).toContinuousLinearEquiv.prodCongr
        ((hF 0).jetEquiv rfl rfl).toContinuousLinearEquiv)
      (((hF (ε * (2 * a' - 2 * a))).toIsIdentification.lpEquiv W rfl rfl)
        |>.toContinuousLinearEquiv.prodCongr
          ((hF 0).toIsIdentification.lpEquiv W rfl rfl).toContinuousLinearEquiv) := by
  have h5 (c : ℝ) := isCarriedAlong W (hF c) rfl rfl
  refine LongNeck.isCarried_pieces (h5 _) (h5 _) (h5 _)
    (fun x => (hs x).trans (congrArg neckLeft ?_)) (fun x => congrArg neckLeft ?_)
      (fun x _ => ⟨congrArg (translate N _) (hl x), rfl, rfl⟩)
        fun x _ => ⟨(congrArg (translate N _) (hr x)).trans (Prod.ext ?_ rfl), rfl, rfl⟩
  · show (ε * x.1 + 2 * a') / r - 1 = (ε * (x.1 + ε * (2 * a' - 2 * a)) + 2 * a) / r - 1
    linear_combination ((2 * a - 2 * a') / r) * hε
  · show -ε * x.1 / r - 1 = -ε * (x.1 + 0) / r - 1
    rw [add_zero]
  · show x.1 + ε * (2 * r - 2 * a') + ε * (2 * a' - 2 * a) = x.1 + 0 + ε * (2 * r - 2 * a)
    ring

private theorem isCarried_swap (hε' : -ε * -ε = 1) (a : ℝ) {r : ℝ} (hr : 0 < r)
    (h1 : F.IsIdentification F (lineNeck T hε a hr).left)
    (h2 : F.IsIdentification F (lineNeck T hε a hr).right)
    (h3 : F.IsIdentification F (lineNeck T hε' a hr).left)
    (h4 : F.IsIdentification F (lineNeck T hε' a hr).right) :
    ((lineNeck T hε a hr).pieces W h1 h2).swap.IsCarried ((lineNeck T hε' a hr).pieces W h3 h4)
      ((hF (ε * (2 * r - 4 * a))).jetEquiv rfl rfl).toContinuousLinearEquiv
      ((hF (ε * (2 * r - 4 * a))).toIsIdentification.lpEquiv W rfl rfl).toContinuousLinearEquiv
      (((hF (-(2 * a * ε))).jetEquiv rfl rfl).toContinuousLinearEquiv.prodCongr
        ((hF (-(2 * a * ε))).jetEquiv rfl rfl).toContinuousLinearEquiv)
      (((hF (-(2 * a * ε))).toIsIdentification.lpEquiv W rfl rfl).toContinuousLinearEquiv.prodCongr
        ((hF (-(2 * a * ε))).toIsIdentification.lpEquiv W rfl rfl).toContinuousLinearEquiv) := by
  have h5 (c : ℝ) := isCarriedAlong W (hF c) rfl rfl
  rw [← LongNeck.pieces_swap]
  refine LongNeck.isCarried_pieces (h5 _) (h5 _) (h5 _) (fun x => congrArg neckLeft ?_)
    (fun x => congrArg neckLeft ?_) (fun x _ => ⟨Prod.ext ?_ rfl, rfl, rfl⟩)
      fun x _ => ⟨Prod.ext ?_ rfl, rfl, rfl⟩
  · show (-ε * x.1 + 2 * a) / r - 1 = -ε * (x.1 + -(2 * a * ε)) / r - 1
    linear_combination (-2 * a / r) * hε
  · show - -ε * x.1 / r - 1 = (ε * (x.1 + -(2 * a * ε)) + 2 * a) / r - 1
    linear_combination (2 * a / r) * hε
  · show x.1 + ε * (2 * r - 4 * a) = x.1 + -(2 * a * ε) + ε * (2 * r - 2 * a)
    ring
  · show x.1 + -ε * (2 * r - 2 * a) + ε * (2 * r - 4 * a) = x.1 + -(2 * a * ε)
    ring

/-- **Any neck of a cylinder** with the right cut-offs cuts it in the same way. -/
theorem areMoved_linePieces_neck (a a' : ℝ) {s : ℝ × N → ℝ} {X : ∀ r : Ioi (0 : ℝ),
      LongNeck T.cylinder s T.cylinder (fun p : ℝ × N => -ε * p.1) T.cylinder r}
    {h₁ : ∀ r, F.IsIdentification F (X r).left} {h₂ : ∀ r, F.IsIdentification F (X r).right}
    (hs : ∀ (r : Ioi (0 : ℝ)) p, neckLeft (s p / r - 1) = neckLeft ((ε * p.1 + 2 * a') / r - 1))
    (hl : ∀ r p, (X r).left p = p)
    (hr : ∀ r p, (X r).right p = (p.1 + ε * (2 * r - 2 * a'), p.2)) :
    AreMoved atTop (linePieces hF W hε a) (fun r => (X r).pieces W (h₁ r) (h₂ r))
      (translations hF W) :=
  ⟨_, mem_range_self _, _, mem_range_self _,
    .of_forall fun r => ⟨_, mem_range_self _, isCarried_neck hF W hε a a' r (hs r) (hl r) (hr r)⟩⟩

/-- **The place of the first cut** does not matter. -/
theorem areMoved_linePieces (a a' : ℝ) :
    AreMoved atTop (linePieces hF W hε a) (linePieces hF W hε a') (translations hF W) :=
  areMoved_linePieces_neck hF W hε a a' (fun _ _ => rfl) (fun _ _ => rfl) fun _ _ => rfl

/-- **A cylinder which is read backwards** is cut in the same way. -/
theorem areMoved_linePieces_neg (hε' : -ε * -ε = 1) (a : ℝ) :
    AreMoved atTop (fun r => (linePieces hF W hε a r).swap) (linePieces hF W hε' a)
      (translations hF W) :=
  ⟨_, mem_range_self _, _, mem_range_self _,
    .of_forall fun r => ⟨_, mem_range_self _, isCarried_swap hF W hε hε' a r.2 _ _ _ _⟩⟩

end MetricFrame

end FurtherProofs.InstantonKnot
