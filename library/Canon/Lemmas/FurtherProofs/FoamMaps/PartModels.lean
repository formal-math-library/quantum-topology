/-
Bifolds with cylindrical ends which are given ones over a part.
-/
import Canon.Lemmas.FurtherProofs.FoamMaps.PartBundle
import Canon.Lemmas.FurtherProofs.FoamMaps.PartLifts
import Canon.Lemmas.FurtherProofs.Orbifold.Official.ModelAlong

/-!
# Models over parts of bifolds

The model of a bifold with cylindrical ends as an orbifold may be chosen so that its bundle is a
given one over a part of the bifold, or a product over a piece.

## Main definitions

* `FurtherProofs.Orbifold.Official.BifoldEnds.Model.AgreesOn`: models which agree over an open
  set.
* `FurtherProofs.FoamMaps.IsPart.IsRestriction`: models which are given ones over a part.
* `FurtherProofs.Orbifold.Official.IsPiece.IsProduct`: models which are products over a piece.

## Main results

* `FurtherProofs.FoamMaps.IsPart.exists_isRestriction`
* `FurtherProofs.Orbifold.Official.IsPiece.exists_isProduct`
-/

open scoped Manifold Quaternion
open Set InstantonWeb
open FurtherProofs.Orbifold FurtherProofs.Orbifold.Official
open FurtherProofs.InstantonKnot.Official (quaternionTurn_mul)

noncomputable section

namespace FurtherProofs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [LindelofSpace W] [T2Space W] {R : Set W} {A : BifoldAtlas 4 I W R} {κ : Type*}
  {g : BifoldMetric A} {P : BifoldBundle A} {N : κ → BifoldSlice} {ε ρ : κ → ℝ}
  {D : BifoldEnds g P N ε ρ} {ho : A.IsOriented}
  {hA : ∀ i, Convex ℝ (A.domain i)} {S : ∀ e, SliceTerm (N e).quaternions} {δ : ℝ}
  {O : Set (Bifold A)}

/-- Over `O` the bundles and the sections of the two models are the same. -/
structure Orbifold.Official.BifoldEnds.Model.AgreesOn (m m' : D.Model ho hA S δ)
    (hO : IsOpen O) : Prop where
  agreesAlong : m.bundle.toMetricBundle.AgreesAlong m'.bundle.toMetricBundle (.ofSet O hO)
  readSection_eq {σ : FrameZeroForm A} {x : Bifold A} : P.IsZeroForm σ → x ∈ O →
    m'.readSection σ x = m.readSection σ x

variable {m m₁ : D.Model ho hA S δ} {hO : IsOpen O}

namespace FoamMaps.IsPart

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {W' : Type*} [TopologicalSpace W'] [ChartedSpace H' W']
  [LindelofSpace W'] [T2Space W'] [Nonempty W'] {R' : Set W'} {A' : BifoldAtlas 4 I' W' R'}
  {κ' : Type*} {g' : BifoldMetric A'} {P' : BifoldBundle A'} {N' : κ' → BifoldSlice}
  {ε' ρ' : κ' → ℝ} {D' : BifoldEnds g' P' N' ε' ρ'}
  {ho' : A'.IsOriented} {hA' : ∀ i, Convex ℝ (A'.domain i)}
  {S' : ∀ e, SliceTerm (N' e).quaternions} {δ' : ℝ} {m' : D'.Model ho' hA' S' δ'} {j : W' → W}
  {k : A'.Index → A.Index} {h : IsPart A' A j k}

/-- Over the part the bundle and the sections of the model `m` are those of the model `m'` of this
part. -/
structure IsRestriction (h : IsPart A' A j k) (m' : D'.Model ho' hA' S' δ')
    (m : D.Model ho hA S δ) : Prop where
  agreesAlong : m'.bundle.toMetricBundle.AgreesAlong m.bundle.toMetricBundle h.map
  readSection_map {σ : FrameZeroForm A} : P.IsZeroForm σ → ∀ x,
    m.readSection σ (h.map x) = m'.readSection (fun i => σ (k i)) x

theorem IsRestriction.of_agreesOn (h' : h.IsRestriction m' m) (hm : m.AgreesOn m₁ hO)
    (hjO : ∀ x, h.map x ∈ O) : h.IsRestriction m' m₁ where
  agreesAlong := (h'.agreesAlong.trans hm.agreesAlong).of_eqOn (fun x _ => ⟨trivial, hjO x⟩)
    fun _ _ => rfl
  readSection_map hσ x := (hm.readSection_eq hσ (hjO x)).trans (h'.readSection_map hσ x)

/-- **Models which are given ones** over a part of the bifold.  Nothing changes over `O`. -/
theorem exists_isRestriction (h : IsPart A' A j k)
    (hPQ : ∀ i l {x y : Coord 4}, A'.IsRegularPoint i x → A'.IsRegularPoint l y →
      A'.chart i x = A'.chart l y → P.transition (k i) (k l) x y = P'.transition i l x y)
    (m' : D'.Model ho' hA' S' δ') (m : D.Model ho hA S δ) (hO : IsOpen O)
    (hends : ∀ e, (m.ends.endAt e).map.target ⊆ O)
    (hc : m'.bundle.toMetricBundle.IsCovered m.bundle.toMetricBundle (h.map.trans (.ofSet O hO))
      fun _ => .refl ℝ ℍ[ℝ])
    (hs : ∀ σ, P.IsZeroForm σ → ∀ x, h.map x ∈ O →
      m.readSection σ (h.map x) = m'.readSection (fun i => σ (k i)) x) :
    ∃ m₁, h.IsRestriction m' m₁ ∧ m.AgreesOn m₁ hO := by
  have h1 (σ) (hσ : P.IsZeroForm σ) (x) : ((m'.turn x).trans (partTurn P k x)).symm
      (toSection σ (h.map x)) = m'.readSection (fun i => σ (k i)) x := by
    rw [h.toSection_eq hσ]
    exact congrArg (m'.turn x).symm ((partTurn P k x).symm_apply_apply _)
  have h2 := m'.isBundleMap.isCovered.trans (h.isCovered hPQ (g := g) ho hA ho' hA'
    m.isConnection m'.isConnection)
  rw [OpenPartialHomeomorph.refl_trans] at h2
  obtain ⟨m₁, h3, h4, h5⟩ := m.exists_isCovered (fun x p q => (congrArg (partTurn P k x)
    (m'.isBundleMap.map_mul x p q)).trans (quaternionTurn_mul _ _ _)) h2 hO hends hc
      fun σ hσ x _ hx => (hs σ hσ x hx).trans (h1 σ hσ x).symm
  refine ⟨m₁, ⟨⟨?_, h3⟩, fun hσ x => ((h5 _ hσ).2 x trivial).trans (h1 _ hσ x)⟩,
    h4, fun hσ => (h5 _ hσ).1 _⟩
  have h6 := m'.isIsometry.isPositive.trans ((h.isPositive g ho hA g' ho' hA').trans
    m₁.isIsometry.isPositive.symm)
  rwa [OpenPartialHomeomorph.refl_trans, OpenPartialHomeomorph.refl_symm,
    OpenPartialHomeomorph.trans_refl] at h6

end FoamMaps.IsPart

namespace Orbifold.Official.IsPiece

variable {N' : BifoldSlice} {T : Set ℝ} {c : ℝ × N'.Space → W} {k : N'.atlas.Index → A.Index}
  (h : IsPiece g N'.metric T c k)

/-- Over the piece the bundle of the model is that of the slice at all times, and the sections are
paths of sections on the slice. -/
structure IsProduct (m : D.Model ho hA S δ) : Prop where
  agreesAlong : N'.quaternions.toMetricBundle.cylinder.AgreesAlong m.bundle.toMetricBundle h.map
  readSection_map {σ : FrameZeroForm A} {q : ℝ × N'.Slice} : P.IsZeroForm σ → q.1 ∈ T →
    m.readSection σ (h.map q) = toSection (fun i x => σ (k i) (timeCons q.1 x)) q.2

/-- **Models which are products** over a piece of the bifold.  Nothing changes over `O`. -/
theorem exists_isProduct (hPQ : IsPullBack P N'.bundle T k) (m : D.Model ho hA S δ) (hO : IsOpen O)
    (hends : ∀ e, (m.ends.endAt e).map.target ⊆ O)
    (hc : N'.quaternions.toMetricBundle.cylinder.IsCovered m.bundle.toMetricBundle
      (h.map.trans (.ofSet O hO)) fun _ => .refl ℝ ℍ[ℝ])
    (hs : ∀ σ, P.IsZeroForm σ → ∀ q : ℝ × N'.Slice, q.1 ∈ T → h.map q ∈ O →
      m.readSection σ (h.map q) = toSection (fun i x => σ (k i) (timeCons q.1 x)) q.2) :
    ∃ m₁, h.IsProduct m₁ ∧ m.AgreesOn m₁ hO := by
  have h1 (σ) (hσ : P.IsZeroForm σ) (q : ℝ × N'.Slice) (hq : q.1 ∈ T) : (pieceTurn P k q).symm
      (toSection σ (h.map q)) = toSection (fun i x => σ (k i) (timeCons q.1 x)) q.2 := by
    rw [h.toSection_eq hσ hq]
    exact (pieceTurn P k q).symm_apply_apply _
  obtain ⟨m₁, h3, h4, h5⟩ := m.exists_isCovered (F' := N'.quaternions.cylinder)
    (fun _ => quaternionTurn_mul _) (h.isCovered hPQ ho hA N'.isOriented N'.convex_domain
      m.isConnection N'.isConnection) hO hends hc
        fun σ hσ q hq hqO => (hs σ hσ q hq.1 hqO).trans (h1 σ hσ q hq.1).symm
  refine ⟨m₁, ⟨⟨?_, h3⟩, fun {σ q} hσ hq => ((h5 σ hσ).2 q ⟨hq, mem_univ _⟩).trans (h1 σ hσ q hq)⟩,
    h4, fun hσ => (h5 _ hσ).1 _⟩
  have h6 := (h.isIsometry ho hA N'.isOriented N'.convex_domain).isPositive.trans
    m₁.isIsometry.isPositive.symm
  rwa [OpenPartialHomeomorph.refl_symm, OpenPartialHomeomorph.trans_refl] at h6

end Orbifold.Official.IsPiece

end FurtherProofs
