/-
Ends with given slices, and unions along long necks.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.JoinedTerms
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.UnionClasses

/-!
# Unions of manifolds whose ends have given slices

Some ends of two manifolds are joined in longer and longer necks, and the other ends are ends of the
union.  Here joined ends have literally the same slice.  Sections over the union are cut in the
middle of the neck and far out on the other ends, and sections over the halves are cut far out on
their ends.  Then the pieces do not depend on the order of the cuts.

## Main definitions

* `FurtherProofs.InstantonKnot.MetricSlice`: closed manifolds with a metric.
* `FurtherProofs.InstantonKnot.MetricSlice.Ends`: ends with given slices.
* `FurtherProofs.InstantonKnot.MetricSlice.IsUnion`: a manifold is the union of two others along a
  long neck.

## Main result

* `FurtherProofs.InstantonKnot.MetricSlice.areUnions`: **the places of the cuts**.
-/

open scoped Manifold ContDiff Topology
open Set Filter Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] {H₀ : Type*} [TopologicalSpace H₀]

/-- A closed manifold with a metric. -/
structure MetricSlice (J : ModelWithCorners ℝ E₀ H₀) (n : ℕ) where
  /-- The manifold. -/
  Slice : Type
  [topologicalSpace : TopologicalSpace Slice]
  [chartedSpace : ChartedSpace H₀ Slice]
  [isManifold : IsManifold J ∞ Slice]
  [compactSpace : CompactSpace Slice]
  [t2Space : T2Space Slice]
  /-- The metric. -/
  frame : MetricFrame J Slice n

namespace MetricSlice

variable {J : ModelWithCorners ℝ E₀ H₀} {n : ℕ}

section Instances

variable (S : MetricSlice J n)

instance : TopologicalSpace S.Slice := S.topologicalSpace

instance : ChartedSpace H₀ S.Slice := S.chartedSpace

instance : IsManifold J ∞ S.Slice := S.isManifold

instance : CompactSpace S.Slice := S.compactSpace

instance : T2Space S.Slice := S.t2Space

instance : MeasurableSpace S.Slice := borel _

instance : BorelSpace S.Slice := ⟨rfl⟩

end Instances

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {T : MetricFrame I M (n + 1)}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {L : Type*} [TopologicalSpace L] [ChartedSpace H' L]
  [IsManifold I' ∞ L] {T' : MetricFrame I' L (n + 1)}
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] {H'' : Type*} [TopologicalSpace H'']
  {I'' : ModelWithCorners ℝ E'' H''} {R : Type*} [TopologicalSpace R] [ChartedSpace H'' R]
  [IsManifold I'' ∞ R] {T'' : MetricFrame I'' R (n + 1)}

/-- The ends of a manifold, with the slices `N k` and the signs `ε k`. -/
structure Ends (T : MetricFrame I M (n + 1)) {κ : Type*} (N : κ → MetricSlice J n) (ε : κ → ℝ) where
  sign_mul_self (k : κ) : ε k * ε k = 1
  /-- The identifications of half cylinders with the ends. -/
  map (k : κ) : OpenPartialHomeomorph (ℝ × (N k).Slice) M
  mem_source_map (k : κ) (p : ℝ × (N k).Slice) : p ∈ (map k).source ↔ 0 < ε k * p.1
  isIdentification (k : κ) : (N k).frame.cylinder.IsIdentification T (map k)
  /-- The time on the ends, up to the sign, extended to the manifold. -/
  time : M → ℝ
  isEndSystem : IsEndSystem time fun k =>
    { Slice := (N k).Slice
      frame := (N k).frame
      sign := ε k
      sign_mul_self := sign_mul_self k
      map := map k
      mem_source_map := mem_source_map k
      isIdentification := isIdentification k : T.End J }

variable {𝒮 : Type*} {A : 𝒮 → MetricSlice J n} {s : L → ℝ} {s' : R → ℝ} {K κ κ' : Type*} {N : K → 𝒮}
  {N₁ : κ → 𝒮} {N₂ : κ' → 𝒮} {ε ε' : K → ℝ} {ε₁ : κ → ℝ} {ε₂ : κ' → ℝ}

/-- An end with its slice. -/
def Ends.toEnd {κ : Type*} {N : κ → MetricSlice J n} {ε : κ → ℝ} (W : Ends T N ε) (k : κ) :
    T.End J where
  Slice := (N k).Slice
  frame := (N k).frame
  sign := ε k
  sign_mul_self := W.sign_mul_self k
  map := W.map k
  mem_source_map := W.mem_source_map k
  isIdentification := W.isIdentification k

/-- The ends `.inl k` of `W'` and `W''` are joined in the neck `X`, and the others are the ends of
`W`. -/
structure IsUnion {r : ℝ} (X : LongNeck T' s T'' s' T r)
    (W' : Ends T' (fun k => A (Sum.elim N N₁ k)) (Sum.elim ε ε₁))
    (W'' : Ends T'' (fun k => A (Sum.elim N N₂ k)) (Sum.elim ε' ε₂))
    (W : Ends T (fun k => A (Sum.elim N₁ N₂ k)) (Sum.elim ε₁ ε₂)) : Prop where
  isEndTime_left : IsEndTime (fun k => W'.toEnd (.inl k)) s
  isEndTime_right : IsEndTime (fun k => W''.toEnd (.inl k)) s'
  sign_eq (k : K) : ε' k = -ε k
  apply_neck (k : K) (t : ℝ) (y : (A (N k)).Slice) : t ∈ Ioo 3 (2 * r + 3) →
    X.left (W'.map (.inl k) (ε k * t, y)) = X.right (W''.map (.inl k) (ε k * (t - (2 * r + 6)), y))
  apply_left (k : κ) (p : ℝ × (A (N₁ k)).Slice) : p ∈ (W.map (.inl k)).source →
    W.map (.inl k) p = X.left (W'.map (.inr k) p)
  apply_right (k : κ') (p : ℝ × (A (N₂ k)).Slice) : p ∈ (W.map (.inr k)).source →
    W.map (.inr k) p = X.right (W''.map (.inr k) p)

variable {W' : Ends T' (fun k => A (Sum.elim N N₁ k)) (Sum.elim ε ε₁)}
  {W'' : Ends T'' (fun k => A (Sum.elim N N₂ k)) (Sum.elim ε' ε₂)}

section Necks

variable {r : ℝ} {X : LongNeck T' s T'' s' T r}
  {W : Ends T (fun k => A (Sum.elim N₁ N₂ k)) (Sum.elim ε₁ ε₂)} {b : ℝ} (hb : 0 < b)

/-- The ends of the first half are ends of the whole manifold. -/
private theorem isLater_left (h : IsUnion X W' W'' W) (k : κ) :
    (W.isEndSystem.neck (.inl k) hb).IsLater X.swap (W'.isEndSystem.neck (.inr k) hb) :=
  W.isEndSystem.isLater_neck_of_half W'.isEndSystem (X := X.swap) (k := Sum.inl k) (f₂ := Sum.inl)
    (k₂ := Sum.inr k) h.isEndTime_left (by simp) Function.surjective_id rfl
      (fun p hp => h.apply_left k p ((W.mem_source_map _ p).2 hp)) hb
        (D := W'.isEndSystem.neck (.inr k) hb) ⟨fun _ => rfl, fun _ => rfl⟩ (fun _ => rfl)
          fun _ => rfl

/-- The ends of the second half are ends of the whole manifold. -/
private theorem isLater_right (h : IsUnion X W' W'' W) (k : κ') :
    (W.isEndSystem.neck (.inr k) hb).IsLater X (W''.isEndSystem.neck (.inr k) hb) :=
  W.isEndSystem.isLater_neck_of_half W''.isEndSystem (X := X) (k := Sum.inr k) (f₂ := Sum.inl)
    (k₂ := Sum.inr k) h.isEndTime_right (by simp) Function.surjective_id rfl
      (fun p hp => h.apply_right k p ((W.mem_source_map _ p).2 hp)) hb
        (D := W''.isEndSystem.neck (.inr k) hb) ⟨fun _ => rfl, fun _ => rfl⟩ (fun _ => rfl)
          fun _ => rfl

/-- Joined ends are joined in the neck. -/
private theorem IsUnion.apply_neck' (h : IsUnion X W' W'' W) (k : K) (p : ℝ × (A (N k)).Slice)
    (hp : ε k * p.1 ∈ Ioo 3 (2 * r + 3)) : X.left (W'.map (.inl k) p) =
      X.right (W''.map (.inl k) (p.1 - ε k * (2 * r + 6), p.2)) := by
  have h1 : ε k * (ε k * p.1) = p.1 := by
    rw [← mul_assoc, show ε k * ε k = 1 from W'.sign_mul_self (.inl k), one_mul]
  have h2 := h.apply_neck k (ε k * p.1) p.2 hp
  rw [mul_sub, h1] at h2
  exact h2

/-- Joined ends are the two sides of the neck. -/
private theorem isShared (h : IsUnion X W' W'' W) (k : K) (hbr : 3 * b ≤ r) :
    X.IsShared (W'.isEndSystem.neck (.inl k) hb) (W''.isEndSystem.neck (.inl k) X.pos)
      fun p => translate (A (N k)).Slice (ε k * b) (translate (A (N k)).Slice (ε k * b) p) :=
  W'.isEndSystem.isShared_neck W''.isEndSystem (f₁ := Sum.inl) (f₂ := Sum.inl) h.isEndTime_left
    h.isEndTime_right (k := k) (k' := k) (σ := id) (h.sign_eq k) (h.apply_neck' k) hb hbr
      (D := W''.isEndSystem.neck (.inl k) X.pos) ⟨fun _ => rfl, fun _ => rfl⟩ (fun _ => rfl)
        (fun _ => rfl) fun p => Prod.ext (by
          show p.1 + ε k * b + ε k * b = p.1 + ε k * (2 * b)
          ring) rfl

/-- The same for places which move away from both ends of the neck. -/
theorem IsUnion.areSides (h : IsUnion X W' W'' W) (k : K) (hbr : 3 * b ≤ r) :
    X.AreSides (W'.isEndSystem.neck (.inl k) hb) (W''.isEndSystem.neck (.inl k) hb)
      ((Homeomorph.addRight (ε k * (4 * b - 2 * r))).prodCongr (.refl (A (N k)).Slice)) :=
  W'.isEndSystem.areSides_neck W''.isEndSystem (f₁ := Sum.inl) (f₂ := Sum.inl) h.isEndTime_left
    h.isEndTime_right (k := k) (k' := k) (σ := id) (h.sign_eq k) (h.apply_neck' k) hb hbr
      (D := W''.isEndSystem.neck (.inl k) hb) (fun _ => rfl) (fun _ => rfl) fun _ => rfl

end Necks

variable [FiniteDimensional ℝ E₀] [MeasurableSpace E₀] [BorelSpace E₀] [J.Boundaryless]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] [MeasurableSpace L] [BorelSpace L]
  [BoundarylessManifold I' L] [SigmaCompactSpace L] [T2Space L]
  [FiniteDimensional ℝ E''] [MeasurableSpace E''] [BorelSpace E''] [MeasurableSpace R]
  [BorelSpace R] [BoundarylessManifold I'' R] [SigmaCompactSpace R] [T2Space R]

private theorem isTwoCuts_of_eq {E F E₁ F₁ E₂ F₂ E₃ F₃ : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup E₁]
    [NormedSpace ℝ E₁] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedAddCommGroup E₂]
    [NormedSpace ℝ E₂] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [NormedAddCommGroup E₃]
    [NormedSpace ℝ E₃] [NormedAddCommGroup F₃] [NormedSpace ℝ F₃] {A : Pieces E F (E × E₃) (F × F₃)}
    {B C : Pieces E F (E₁ × E₂) (F₁ × F₂)} {D : Pieces E₂ F₂ (E₂ × E₃) (F₂ × F₃)} (h : B = C)
    (hB : Pieces.IsTwoCuts A B B D) : Pieces.IsTwoCuts A C C D := h ▸ hB

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  (Y : Type*) [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {F : ∀ S, MetricBundle (A S).frame.cylinder V}
  (hF : ∀ S c, (F S).IsIdentification (F S) (translate (A S).Slice c))

/-- Sections over the bundle `G` are cut far out on the end `k`.  There `G` comes from one of the
bundles `F` over the cylinders. -/
def Ends.pieces {κ : Type*} {N : κ → 𝒮} {ε : κ → ℝ} (W : Ends T' (fun k => A (N k)) ε)
    {G : MetricBundle T' V} (hG : ∀ k, (F (N k)).IsIdentification G (W.map k)) (k : κ) :
    Ioi (0 : ℝ) → Pieces G.jets (Lp Y 2 T'.volume) (G.jets × (F (N k)).jets)
      (Lp Y 2 T'.volume × Lp Y 2 (A (N k)).frame.cylinder.volume) :=
  W.isEndSystem.pieces k Y (hF (N k)) (hG k)

variable {ι : Type*} {l : Filter ι} {M : ι → Type*}
  [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)] [∀ i, IsManifold I ∞ (M i)]
  [∀ i, MeasurableSpace (M i)] [∀ i, BorelSpace (M i)] [∀ i, BoundarylessManifold I (M i)]
  [∀ i, SigmaCompactSpace (M i)] [∀ i, T2Space (M i)] {T : ∀ i, MetricFrame I (M i) (n + 1)}
  {r : ι → ℝ} {X : ∀ i, LongNeck T' s T'' s' (T i) (r i)}
  {W : ∀ i, Ends (T i) (fun k => A (Sum.elim N₁ N₂ k)) (Sum.elim ε₁ ε₂)} {G' : MetricBundle T' V}
  {G'' : MetricBundle T'' V} {G : ∀ i, MetricBundle (T i) V}

/-- **The places where the manifolds and their halves are cut** are those of unions. -/
theorem areUnions (hr : Tendsto r l atTop) (hX : ∀ i, IsUnion (X i) W' W'' (W i))
    (hG' : ∀ k, (F (Sum.elim N N₁ k)).IsIdentification G' (W'.map k))
    (hG'' : ∀ k, (F (Sum.elim N N₂ k)).IsIdentification G'' (W''.map k))
    (hG : ∀ i k, (F (Sum.elim N₁ N₂ k)).IsIdentification (G i) ((W i).map k))
    (hl : ∀ i, G'.IsIdentification (G i) (X i).left)
    (hl' : ∀ i, G''.IsIdentification (G i) (X i).right) :
    AreUnions (E₀ := fun S => (F S).jets) (F₀ := fun S => Lp Y 2 (A S).frame.cylinder.volume) l
      atTop (fun i => (X i).pieces Y (hl i) (hl' i)) (W'.pieces Y hF hG') (W''.pieces Y hF hG'')
      (fun i => (W i).pieces Y hF (hG i)) (fun i => ⟨r i, (X i).pos⟩)
      (fun k a => (hF (N k) (ε k * a)).jetEquiv rfl rfl)
      fun k a => ((A (N k)).frame.isIdentification_translate (ε k * a)).lpEquiv Y rfl rfl where
  tendsto := tendsto_Ioi_atTop.2 hr
  exists_isBoundedBy := ⟨4, fun i k =>
    (Tendsto.eventually_ge_atTop (map_val_Ioi_atTop 0).le neckSlope).mono fun b hb =>
      LongNeck.isBoundedBy_pieces (X := (W i).isEndSystem.neck k b.2) hb⟩
  isTwoCuts_left i k b := isTwoCuts_of_eq (LongNeck.pieces_swap Y (X i) (hl i) (hl' i))
    ((isLater_left b.2 (hX i) k).isTwoCuts Y _ _ _ _ _ _)
  isTwoCuts_right i k b := (isLater_right b.2 (hX i) k).isTwoCuts _ _ _ _ _ _ _
  areJoined k := LongNeck.areJoined hl hl' _ _ _ _ (fun _ _ => rfl) _ _ _ hr fun a =>
    (hr.eventually_ge_atTop (3 * a)).mono fun i hi => isShared a.2 (hX i) k hi

end MetricSlice

end FurtherProofs.InstantonKnot
