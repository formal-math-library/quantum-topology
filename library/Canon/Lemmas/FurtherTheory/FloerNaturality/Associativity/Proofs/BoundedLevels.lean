/-
The equation of associativity for the counts of triangles and of bounded rectangles.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.Associativity.Antichain
import Canon.Lemmas.FurtherTheory.FloerNaturality.Associativity.Proofs.BoundedPieces
import Canon.Lemmas.FurtherTheory.FloerNaturality.Associativity.Proofs.Family
import Canon.Lemmas.FurtherProofs.LightFloer.FloerAnalysis.SURG.Plus.WeightedRectangles
import Canon.Lemmas.FurtherProofs.LightFloer.FloerAnalysis.SURG.Plus.WeightedSums

/-!
# Associativity up to a bound

Over a class of index zero the broken configurations of triangles, discs and rectangles are evenly
many.  So between four corners with an antichain of rectangle domains the numbers of triangles,
discs and bounded rectangles of each multiplicity at the basepoint satisfy the equation of
associativity, once the bound is large for the multiplicity (Ozsváth and Szabó, *Holomorphic disks
and topological invariants for closed three-manifolds*, Theorem 8.16).

## Main definitions

* `Associativity.discs`, `Associativity.triangles`: the numbers of
  discs and of triangles of each multiplicity.
* `Associativity.boundedRectangles`: the number of bounded rectangles.

## Main results

* `Associativity.exists_forall_convolve_assoc`: the equation.
-/

open Set HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
open FloerTheory.SignedRectangles (IsLevelledPair Configurations configurationSign
  levelEntries_of_configurations)
open FloerAnalysis.Degeneration (Disc)
open FloerAnalysis.FlavourLevels (convolve)
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FurtherTheory.FloerNaturality.Associativity

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D) {i j l o : Fin N}

/-- The number modulo two of the discs of index one of each multiplicity at a basepoint. -/
abbrev discs (m : Fin D.k) (P : D.PathOn) : D.Generator i j → D.Generator i j → ℤ → ZMod 2 :=
  DiscLevels.count (D.curve i) (D.curve j) (D.w m) P

/-- The number modulo two of the rigid triangles of each multiplicity at a basepoint. -/
abbrev triangles (m : Fin D.k) (K : D.FamilyOn) (x : D.Generator i j) (y : D.Generator j l)
    (v : D.Generator i l) : ℤ → ZMod 2 :=
  triangleLevelCount (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) (D.w m) K
    x.1 y.1 v.1

/-- The number modulo two of the rigid rectangles that wind at most `β` times about each marked
point, of each multiplicity at a basepoint. -/
def boundedRectangles (β : ℤ) (m : Fin D.k) (Jr : RectangleFields D.Surface D.d)
    (x : D.Generator i j) (y : D.Generator j l) (z : D.Generator l o) (v : D.Generator i o)
    (n : ℤ) : ZMod 2 :=
  Nat.card {t : {t : Weighted.Rectangle' (D.curve i) (D.curve j) (D.curve l) (D.curve o) Jr
    x y z v // WindsUpTo Δ β t.1.1} // HasRectangleWinding (D.w m) t.1.1.1 n}

/-- Values one count the points of each multiplicity. -/
theorem levelCount_one {T : Type*} (P : T → ℤ → Prop) :
    FloerTheory.SignedRectangles.levelCount (fun _ => (1 : ZMod 2)) P =
      fun n => (Nat.card {t // P t n} : ZMod 2) := by
  funext n
  rcases finite_or_infinite {t // P t n} with h | h
  · have := Fintype.ofFinite {t // P t n}
    rw [FloerTheory.SignedRectangles.levelCount, finsum_eq_sum_of_fintype]
    simp
  · rw [Nat.card_eq_zero_of_infinite, Nat.cast_zero]
    exact finsum_of_infinite_support (by simpa [Function.support] using infinite_univ)

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤) (hk : D.k = 1) (m : Fin D.k)
  {J : Fin N → Fin N → D.PathOn} (hpath : ∀ a b (h : a < b), Δ.IsRegularPath p a b h.ne (J a b))
  (hij : i < j) (hjl : j < l) (hlo : l < o) {K₁ K₂ K₃ K₄ : D.FamilyOn}
  (hK₁ : Δ.IsRegularFamily p J i j l K₁) (hK₂ : Δ.IsRegularFamily p J i l o K₂)
  (hK₃ : Δ.IsRegularFamily p J j l o K₃) (hK₄ : Δ.IsRegularFamily p J i j o K₄)

include hp hp' hk hpath hij hjl hlo hK₁ hK₂ hK₃ hK₄

/-- **The equation of associativity up to a bound.**  Between four corners with an antichain of
rectangle domains the triangles, discs and rectangles bounded by `β` satisfy the equation of
associativity in the multiplicity `n`, for all large `β`. -/
theorem exists_forall_convolve_assoc {x : D.Generator i j} {y : D.Generator j l}
    {z : D.Generator l o} {v : D.Generator i o} (hanti : HasRectangleAntichain x y z v) (n : ℤ) :
    ∃ M : ℕ, ∀ β : ℕ, M ≤ β → ∀ Jr,
      HasBoundedRectangles Δ i j l o (J i j) (J j l) (J l o) (J i o) K₁ K₂ K₃ K₄ β Jr →
      convolve (fun x (p : D.Generator i l) => triangles m K₁ x y p)
          (fun p v => triangles m K₂ p z v) x v n +
        convolve (fun y (q : D.Generator j o) => triangles m K₃ y z q)
          (fun q v => triangles m K₄ x q v) y v n +
        convolve (discs m (J i j)) (fun x' v => boundedRectangles Δ β m Jr x' y z v) x v n +
        convolve (discs m (J j l)) (fun y' v => boundedRectangles Δ β m Jr x y' z v) y v n +
        convolve (discs m (J l o)) (fun z' v => boundedRectangles Δ β m Jr x y z' v) z v n +
        convolve (fun x v' => boundedRectangles Δ β m Jr x y z v') (discs m (J i o)) x v n = 0 := by
  classical
  have : Subsingleton (Fin D.k) := by rw [hk]; infer_instance
  have hil := hij.trans hjl
  have hjo := hjl.trans hlo
  have hio := hil.trans hlo
  have hfm := fun e => D.isCurveFamily_curve e
  have hcr := fun e f (h : e < f) => D.transverse e f h.ne
  have := (D.pair i j hij.ne).finite_generator
  have := (D.pair j l hjl.ne).finite_generator
  have := (D.pair l o hlo.ne).finite_generator
  have := (D.pair i o hio.ne).finite_generator
  have := (D.pair i l hil.ne).finite_generator
  have := (D.pair j o hjo.ne).finite_generator
  have hwA := Δ.w_mem m
  have hw : ∀ {q}, q ∈ Δ.marked → ∀ e f, q ∉ range (D.curve e f) := fun hq e =>
    D.notMem_circle (Δ.marked_finite_and_off.2 _ hq) e
  have huR : ∀ k : D.RectClass x y z v, ∀ q ∈ Δ.marked, ∃! r, HasRectangleWinding q k r :=
    fun k q hq => existsUnique_winding Δ hq k
  -- the classes of index zero of each multiplicity are bounded
  have hbound : ∀ n, ∃ M : ℕ, ∀ k : D.RectClass x y z v,
      Polygon.IsRectangleClassIndex (D.curve i) (D.curve j) (D.curve l) (D.curve o) k 0 →
      (∀ q ∈ Δ.marked, ∀ r, HasRectangleWinding q k r → 0 ≤ r) →
      HasRectangleWinding (D.w m) k n → WindsUpTo Δ M k := fun n => by
    obtain ⟨M, hM⟩ := exists_winding_bound_of_antichain Δ hij.ne hjl.ne hlo.ne hio.ne hanti 0
      fun _ => n
    exact ⟨M, fun k hk h0 hn => hM k hk (fun m' => Subsingleton.elim m m' ▸ hn) h0⟩
  obtain ⟨M, hM⟩ := hbound n
  refine ⟨M, fun β hβ Jr hJr => ?_⟩
  let Rc := fun (x : D.Generator i j) (y : D.Generator j l) (z : D.Generator l o)
      (v : D.Generator i o) =>
    {t : Weighted.Rectangle' (D.curve i) (D.curve j) (D.curve l) (D.curve o) Jr x y z v //
      WindsUpTo Δ β t.1.1}
  have kR := fun (x : D.Generator i j) (y : D.Generator j l) (z : D.Generator l o)
      (v : D.Generator i o) => (⟨fun t q hq => existsUnique_winding Δ hq _, fun t q hq =>
    hJr.nonneg _ _ _ _ t q (Δ.marked_finite_and_off.2 q hq)⟩ : HasWindings Δ.marked
      fun (t : Weighted.Rectangle' (D.curve i) (D.curve j) (D.curve l) (D.curve o) Jr x y z v) q =>
        HasRectangleWinding q t.1.1)
  have kB : ∀ x y z v, IsFiniteUpTo Δ.marked fun (t : Rc x y z v) q =>
      HasRectangleWinding q t.1.1.1 := fun x y z v =>
    have : Finite (Rc x y z v) := (hJr.finite x y z v).to_subtype
    ⟨⟨fun t => (kR x y z v).unique t.1, fun t => (kR x y z v).nonneg t.1⟩, fun _ => toFinite _⟩
  have kD := fun e f (h : e < f) (x x' : D.Generator e f) =>
    isFiniteUpTo_discs Δ hp hp' h.ne hk (hpath e f h) x x'
  have kT := fun e f g (hef : e < f) (hfg : f < g) {K : D.FamilyOn}
      (hK : Δ.IsRegularFamily p J e f g K) (x : D.Generator e f) (y : D.Generator f g)
      (v : D.Generator e g) => isFiniteUpTo_triangles Δ hp hp' hef.ne hfg.ne (hef.trans hfg).ne hk
    (hpath e f hef) (hpath f g hfg) (hpath e g (hef.trans hfg)) hK x y v
  -- the windings of splices
  have a₁ := fun p (t : Weighted.Triangle' (D.curve i) (D.curve j) (D.curve l) K₁ x y p ×
      Weighted.Triangle' (D.curve i) (D.curve l) (D.curve o) K₂ p z v) q (hq : q ∈ Δ.marked) r s =>
    hasRectangleWinding_spliceFirstPair (hw hq i) (hw hq j) (hw hq l) (hw hq o) (ψ := t.1.1.1)
      (ψ' := t.2.1.1) (n := r) (k := s)
  have a₂ := fun p (t : Weighted.Triangle' (D.curve j) (D.curve l) (D.curve o) K₃ y z p ×
      Weighted.Triangle' (D.curve i) (D.curve j) (D.curve o) K₄ x p v) q (hq : q ∈ Δ.marked) r s =>
    hasRectangleWinding_spliceSecondPair (hw hq i) (hw hq j) (hw hq l) (hw hq o) (ψ := t.1.1.1)
      (ψ' := t.2.1.1) (n := r) (k := s)
  have a₃ := fun x' (t : Disc (D.curve i) (D.curve j) (J i j) x x' ×
      Weighted.Rectangle' (D.curve i) (D.curve j) (D.curve l) (D.curve o) Jr x' y z v) q
      (hq : q ∈ Δ.marked) r s => hasRectangleWinding_spliceRectangleFirst (hw hq i) (hw hq j)
    (hw hq l) (hw hq o) (φ := t.1.1.1) (R := t.2.1.1) (n := r) (k := s)
  have a₄ := fun y' (t : Disc (D.curve j) (D.curve l) (J j l) y y' ×
      Weighted.Rectangle' (D.curve i) (D.curve j) (D.curve l) (D.curve o) Jr x y' z v) q
      (hq : q ∈ Δ.marked) r s => hasRectangleWinding_spliceRectangleSecond (hw hq i) (hw hq j)
    (hw hq l) (hw hq o) (φ := t.1.1.1) (R := t.2.1.1) (n := r) (k := s)
  have a₅ := fun z' (t : Disc (D.curve l) (D.curve o) (J l o) z z' ×
      Weighted.Rectangle' (D.curve i) (D.curve j) (D.curve l) (D.curve o) Jr x y z' v) q
      (hq : q ∈ Δ.marked) r s => hasRectangleWinding_spliceRectangleThird (hw hq i) (hw hq j)
    (hw hq l) (hw hq o) (φ := t.1.1.1) (R := t.2.1.1) (n := r) (k := s)
  have a₆ := fun v' (t : Weighted.Rectangle' (D.curve i) (D.curve j) (D.curve l) (D.curve o) Jr
      x y z v' × Disc (D.curve i) (D.curve o) (J i o) v' v) q (hq : q ∈ Δ.marked) r s =>
    hasRectangleWinding_spliceRectangleLast (hw hq i) (hw hq j) (hw hq l) (hw hq o)
      (φ := t.2.1.1) (R := t.1.1.1) (k := r) (n := s)
  have b₁ := fun p => (kT i j l hij hjl hK₁ x y p).toHasWindings.le_splice
    (kT i l o hil hlo hK₂ p z v).toHasWindings huR (a₁ p)
  have b₂ := fun q => (kT j l o hjl hlo hK₃ y z q).toHasWindings.le_splice
    (kT i j o hij hjo hK₄ x q v).toHasWindings huR (a₂ q)
  have b₃ := fun x' => (kD i j hij x x').toHasWindings.le_splice (kR x' y z v) huR (a₃ x')
  have b₄ := fun y' => (kD j l hjl y y').toHasWindings.le_splice (kR x y' z v) huR (a₄ y')
  have b₅ := fun z' => (kD l o hlo z z').toHasWindings.le_splice (kR x y z' v) huR (a₅ z')
  have b₆ := fun v' => (kR x y z v').le_splice (kD i o hio v' v).toHasWindings huR (a₆ v')
  have h₁ := fun p => (kT i j l hij hjl hK₁ x y p).isLevelledPair (kT i l o hil hlo hK₂ p z v) huR
    (a₁ p) hwA fun n => (hbound n).imp fun M h t => h _
      (Polygon.isRectangleClassIndex_spliceFirstPair (hfm i) (hfm j) (hfm l) (hfm o)
        (hcr i j hij) (hcr j l hjl) (hcr i l hil) (hcr l o hlo) (hcr i o hio) t.1.1.2 t.2.1.2)
  have h₂ := fun q => (kT j l o hjl hlo hK₃ y z q).isLevelledPair (kT i j o hij hjo hK₄ x q v) huR
    (a₂ q) hwA fun n => (hbound n).imp fun M h t => h _
      (Polygon.isRectangleClassIndex_spliceSecondPair (hfm i) (hfm j) (hfm l) (hfm o)
        (hcr i j hij) (hcr j l hjl) (hcr j o hjo) (hcr l o hlo) (hcr i o hio) t.1.1.2 t.2.1.2)
  have h₃ := fun x' => (kD i j hij x x').isLevelledPair (kB x' y z v) huR
    (fun t => a₃ x' (t.1, t.2.1)) hwA fun n => (hbound n).imp fun M h t => h _
      ((add_neg_cancel (1 : ℤ)) ▸ Polygon.isRectangleClassIndex_spliceRectangleFirst (hfm i)
        (hfm j) (hcr i j hij) t.1.1.2 t.2.1.1.2)
  have h₄ := fun y' => (kD j l hjl y y').isLevelledPair (kB x y' z v) huR
    (fun t => a₄ y' (t.1, t.2.1)) hwA fun n => (hbound n).imp fun M h t => h _
      ((add_neg_cancel (1 : ℤ)) ▸ Polygon.isRectangleClassIndex_spliceRectangleSecond (hfm j)
        (hfm l) (hcr j l hjl) t.1.1.2 t.2.1.1.2)
  have h₅ := fun z' => (kD l o hlo z z').isLevelledPair (kB x y z' v) huR
    (fun t => a₅ z' (t.1, t.2.1)) hwA fun n => (hbound n).imp fun M h t => h _
      ((add_neg_cancel (1 : ℤ)) ▸ Polygon.isRectangleClassIndex_spliceRectangleThird (hfm l)
        (hfm o) (hcr l o hlo) t.1.1.2 t.2.1.1.2)
  have h₆ := fun v' => (kB x y z v').isLevelledPair (kD i o hio v' v) huR
    (fun t => a₆ v' (t.1.1, t.2)) hwA fun n => (hbound n).imp fun M h t => h _
      ((neg_add_cancel (1 : ℤ)) ▸ Polygon.isRectangleClassIndex_spliceRectangleLast (hfm i)
        (hfm o) (hcr i o hio) t.1.1.1.2 t.2.1.2)
  -- the configurations with bounded rectangles
  let φ : Configurations (Disc (D.curve i) (D.curve j) (J i j))
        (Disc (D.curve j) (D.curve l) (J j l)) (Disc (D.curve l) (D.curve o) (J l o))
        (Disc (D.curve i) (D.curve o) (J i o))
        (Weighted.Triangle' (D.curve i) (D.curve j) (D.curve l) K₁)
        (Weighted.Triangle' (D.curve i) (D.curve l) (D.curve o) K₂)
        (Weighted.Triangle' (D.curve j) (D.curve l) (D.curve o) K₃)
        (Weighted.Triangle' (D.curve i) (D.curve j) (D.curve o) K₄) Rc x y z v →
      Weighted.RectangleConfigurations' (D.curve i) (D.curve j) (D.curve l) (D.curve o)
        (J i j) (J j l) (J l o) (J i o) K₁ K₂ K₃ K₄ Jr x y z v := fun t => match t with
    | .inl (.inl (.inl (.inl t))) => .inl (.inl (.inl (.inl t)))
    | .inl (.inl (.inl (.inr t))) => .inl (.inl (.inl (.inr ⟨t.1, t.2.1, t.2.2.1⟩)))
    | .inl (.inl (.inr t)) => .inl (.inl (.inr ⟨t.1, t.2.1, t.2.2.1⟩))
    | .inl (.inr t) => .inl (.inr ⟨t.1, t.2.1, t.2.2.1⟩)
    | .inr t => .inr ⟨t.1, t.2.1.1, t.2.2⟩
  have hφ : Function.Injective φ := by
    rintro (((((t | t) | t) | t) | t) | t) (((((t' | t') | t') | t') | t') | t') h <;>
      simp only [φ, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at h <;>
      (obtain ⟨e, g₁, g₂⟩ := t; obtain ⟨e', g₁', g₂'⟩ := t'
       simp only [Sigma.mk.injEq] at h
       obtain ⟨rfl, h⟩ := h
       simp only [heq_eq_eq, Prod.mk.injEq, Subtype.val_inj] at h
       obtain ⟨rfl, rfl⟩ := h
       rfl)
  let full := fun t => Weighted.rectangleGlue' (D.curve i) (D.curve j) (D.curve l) (D.curve o)
    (J i j) (J j l) (J l o) (J i o) K₁ K₂ K₃ K₄ Jr (x := x) (y := y) (z := z) (v := v) t
  have key := levelEntries_of_configurations (R := ZMod 2) (K := D.RectClass x y z v)
    (glue := fun t => full (φ t)) (M := fun k => HasRectangleWinding (D.w m) k)
    (MA := fun _ _ e => IsClassMultiplicity (range ∘ D.curve i) (range ∘ D.curve j) (D.w m) e.1.1)
    (MB := fun _ _ e => IsClassMultiplicity (range ∘ D.curve j) (range ∘ D.curve l) (D.w m) e.1.1)
    (MC := fun _ _ e => IsClassMultiplicity (range ∘ D.curve l) (range ∘ D.curve o) (D.w m) e.1.1)
    (MV := fun _ _ e => IsClassMultiplicity (range ∘ D.curve i) (range ∘ D.curve o) (D.w m) e.1.1)
    (M₁ := fun _ _ _ e => IsTriangleMultiplicity (D.w m) e.1.1)
    (M₂ := fun _ _ _ e => IsTriangleMultiplicity (D.w m) e.1.1)
    (M₃ := fun _ _ _ e => IsTriangleMultiplicity (D.w m) e.1.1)
    (M₄ := fun _ _ _ e => IsTriangleMultiplicity (D.w m) e.1.1)
    (MR := fun x y z v (t : Rc x y z v) => HasRectangleWinding (D.w m) t.1.1.1)
    (a := fun _ _ _ => 1) (b := fun _ _ _ => 1) (c := fun _ _ _ => 1) (d := fun _ _ _ => 1)
    (s₁ := fun _ _ _ _ => 1) (s₂ := fun _ _ _ _ => 1) (s₃ := fun _ _ _ _ => 1)
    (s₄ := fun _ _ _ _ => 1) (r := fun _ _ _ _ _ => 1) (κ := fun _ => 1) (κ' := fun _ _ => 1)
    (μ := fun _ => 1) n h₁ h₂ h₃ h₄ h₅ h₆ fun k hkn hex hfin => ?_
  · simp only [one_mul, levelCount_one] at key
    have hT : ∀ {e f g : Fin N} (hef : e < f) (hfg : f < g) (K : D.FamilyOn) (a : D.Generator e f)
        (b : D.Generator f g) (c : D.Generator e g) (k : ℤ), triangles m K a b c k =
          Nat.card {t : Weighted.Triangle' (D.curve e) (D.curve f) (D.curve g) K a b c //
            IsTriangleMultiplicity (D.w m) t.1.1 k} := fun {e f g} hef hfg K a b c k =>
      MinusTriangle.triangleLevelCount_eq_natCard (hfm e) (hfm f) (hfm g) (hcr e f hef)
        (hcr f g hfg) (hcr e g (hef.trans hfg)) (fun k => ⟨hw hwA e k, hw hwA f k, hw hwA g k⟩)
        a b c k
    -- beside a rectangle there are finitely many discs
    have hD : ∀ {e f : Fin N} (h : e < f) (a b : D.Generator e f) (x y z v) (k k' : ℤ), 0 ≤ k →
        (Nonempty (Rc x y z v) → ∀ k, Finite {t : Disc (D.curve e) (D.curve f) (J e f) a b //
          IsClassMultiplicity (range ∘ D.curve e) (range ∘ D.curve f) (D.w m) t.1.1 k}) →
        discs m (J e f) a b k * boundedRectangles Δ β m Jr x y z v k' =
          Nat.card {t : Disc (D.curve e) (D.curve f) (J e f) a b //
            IsClassMultiplicity (range ∘ D.curve e) (range ∘ D.curve f) (D.w m) t.1.1 k} *
          boundedRectangles Δ β m Jr x y z v k' := fun {e f} h a b x y z v k k' h0 hfin => by
      rcases isEmpty_or_nonempty (Rc x y z v) with hR | hR
      · have : IsEmpty {t : Rc x y z v // HasRectangleWinding (D.w m) t.1.1.1 k'} :=
          ⟨fun t => hR.false t.1⟩
        have hz : boundedRectangles Δ β m Jr x y z v k' = 0 :=
          (congrArg Nat.cast Nat.card_of_isEmpty).trans Nat.cast_zero
        rw [hz, mul_zero, mul_zero]
      · exact congrArg (· * _) (DiscLevels.levelCount_eq_natCard (hfm e) (hfm f) (hcr e f h)
          ((D.pair e f h.ne).w_notMem m) h0 (hfin hR k))
    refine Eq.trans ?_ key
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·)
      (congrArg₂ (· + ·) ?_ ?_) ?_) ?_) ?_) ?_ <;> simp only [convolve] <;>
      refine finsum_congr fun p => Finset.sum_congr rfl fun k hk => ?_ <;>
      rw [Finset.mem_Icc] at hk
    · exact congrArg₂ (· * ·) (hT hij hjl K₁ x y p k) (hT hil hlo K₂ p z v (n - k))
    · exact congrArg₂ (· * ·) (hT hjl hlo K₃ y z p k) (hT hij hjo K₄ x p v (n - k))
    · exact hD hij x p p y z v k (n - k) hk.1 (h₃ p).finite_left
    · exact hD hjl y p x p z v k (n - k) hk.1 (h₄ p).finite_left
    · exact hD hlo z p x y p v k (n - k) hk.1 (h₅ p).finite_left
    · exact (mul_comm _ _).trans ((hD hio p v x y z p (n - k) k (by omega)
        (h₆ p).finite_right).trans (mul_comm _ _))
  -- one class
  · have hk0 : Polygon.IsRectangleClassIndex (D.curve i) (D.curve j) (D.curve l) (D.curve o) k
        0 ∧ ∀ q ∈ Δ.marked, ∀ r, HasRectangleWinding q k r → 0 ≤ r := by
      obtain ⟨t, rfl⟩ := hex
      rcases t with ((((t | t) | t) | t) | t) | t
      · exact ⟨Polygon.isRectangleClassIndex_spliceFirstPair (hfm i) (hfm j) (hfm l) (hfm o)
          (hcr i j hij) (hcr j l hjl) (hcr i l hil) (hcr l o hlo) (hcr i o hio) t.2.1.1.2 t.2.2.1.2,
          fun q hq r hr => (b₁ t.1 t.2 hq hr).1⟩
      · exact ⟨Polygon.isRectangleClassIndex_spliceSecondPair (hfm i) (hfm j) (hfm l) (hfm o)
          (hcr i j hij) (hcr j l hjl) (hcr j o hjo) (hcr l o hlo) (hcr i o hio) t.2.1.1.2 t.2.2.1.2,
          fun q hq r hr => (b₂ t.1 t.2 hq hr).1⟩
      · exact ⟨(add_neg_cancel (1 : ℤ)) ▸ Polygon.isRectangleClassIndex_spliceRectangleFirst (hfm i)
          (hfm j) (hcr i j hij) t.2.1.1.2 t.2.2.1.1.2,
          fun q hq r hr => (b₃ t.1 (t.2.1, t.2.2.1) hq hr).1⟩
      · exact ⟨(add_neg_cancel (1 : ℤ)) ▸ Polygon.isRectangleClassIndex_spliceRectangleSecond
          (hfm j) (hfm l) (hcr j l hjl) t.2.1.1.2 t.2.2.1.1.2,
          fun q hq r hr => (b₄ t.1 (t.2.1, t.2.2.1) hq hr).1⟩
      · exact ⟨(add_neg_cancel (1 : ℤ)) ▸ Polygon.isRectangleClassIndex_spliceRectangleThird (hfm l)
          (hfm o) (hcr l o hlo) t.2.1.1.2 t.2.2.1.1.2,
          fun q hq r hr => (b₅ t.1 (t.2.1, t.2.2.1) hq hr).1⟩
      · exact ⟨(neg_add_cancel (1 : ℤ)) ▸ Polygon.isRectangleClassIndex_spliceRectangleLast (hfm i)
          (hfm o) (hcr i o hio) t.2.1.1.1.2 t.2.2.1.2,
          fun q hq r hr => (b₆ t.1 (t.2.1.1, t.2.2) hq hr).1⟩
    have hkβ : WindsUpTo Δ β k := fun q hq r hr =>
      (hM k hk0.1 hk0.2 hkn q hq r hr).trans (Int.ofNat_le.2 hβ)
    have hlift : ∀ t, full t = k → ∃ t', φ t' = t := by
      intro t ht
      have hq : ∀ q ∈ Δ.marked, ∃ r ≤ (β : ℤ), HasRectangleWinding q (full t) r := fun q hq => by
        obtain ⟨r, hr, -⟩ := huR k q hq
        exact ⟨r, hkβ q hq r hr, ht.symm ▸ hr⟩
      clear ht
      rcases t with ((((t | t) | t) | t) | t) | t
      · exact ⟨.inl (.inl (.inl (.inl (.inl t)))), rfl⟩
      · exact ⟨.inl (.inl (.inl (.inl (.inr t)))), rfl⟩
      · refine ⟨.inl (.inl (.inl (.inr ⟨t.1, t.2.1, t.2.2, fun q hq' r hr => ?_⟩))), rfl⟩
        obtain ⟨n, hn, hn'⟩ := hq q hq'
        exact ((b₃ t.1 t.2 hq' hn').2.2 r hr).trans hn
      · refine ⟨.inl (.inl (.inr ⟨t.1, t.2.1, t.2.2, fun q hq' r hr => ?_⟩)), rfl⟩
        obtain ⟨n, hn, hn'⟩ := hq q hq'
        exact ((b₄ t.1 t.2 hq' hn').2.2 r hr).trans hn
      · refine ⟨.inl (.inr ⟨t.1, t.2.1, t.2.2, fun q hq' r hr => ?_⟩), rfl⟩
        obtain ⟨n, hn, hn'⟩ := hq q hq'
        exact ((b₅ t.1 t.2 hq' hn').2.2 r hr).trans hn
      · refine ⟨.inr ⟨t.1, ⟨t.2.1, fun q hq' r hr => ?_⟩, t.2.2⟩, rfl⟩
        obtain ⟨n, hn, hn'⟩ := hq q hq'
        exact ((b₆ t.1 t.2 hq' hn').2.1 r hr).trans hn
    let f : {t // full (φ t) = k} → {t // full t = k} := fun t => ⟨φ t.1, t.2⟩
    have hf : Function.Bijective f := by
      refine ⟨fun t t' h => Subtype.ext (hφ (congrArg Subtype.val h)), fun t => ?_⟩
      obtain ⟨t', e⟩ := hlift t.1 t.2
      exact ⟨⟨t', (congrArg _ e).trans t.2⟩, Subtype.ext e⟩
    have := Fintype.ofFinite {t // full (φ t) = k}
    refine Eq.trans ?_ (hJr.even x y z v k hk0.1 hkβ (Finite.of_equiv _ (Equiv.ofBijective f hf)))
    rw [← Nat.card_congr (Equiv.ofBijective f hf), finsum_eq_sum_of_fintype,
      Nat.card_eq_fintype_card, ← Finset.card_univ, Finset.cast_card]
    refine Finset.sum_congr rfl fun t _ => ?_
    obtain ⟨(((((t | t) | t) | t) | t) | t), ht⟩ := t <;> simp [configurationSign]

end FurtherTheory.FloerNaturality.Associativity
