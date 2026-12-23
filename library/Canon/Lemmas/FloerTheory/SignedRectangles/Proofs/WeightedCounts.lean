/-
Lemmas only: signed discs and triangles weighted by a label read at two points.
-/
import Canon.Lemmas.FloerTheory.SignedRectangles.JumpWeight
import Canon.Lemmas.FloerTheory.SignedRectangles.Proofs.LabelPotential
import Canon.Lemmas.FloerTheory.TriangleLevels.Proofs.SignedLeibniz

/-!
# Signed counts weighted by a label

Weight each signed disc and triangle by powers of units, the exponents being differences of its
multiplicities at pairs of points off the circles.  The weights multiply when pieces are glued, so
the weighted counts obey the Leibniz rule wherever the signed ones do.  Without periodic domains
those of discs are the signed ones in rescaled generators.

## Main definitions

* `FloerTheory.SignedRectangles.weightedDiscs`, `FloerTheory.SignedRectangles.weightedTriangles`: the
  weighted counts.

## Main results

* `FloerTheory.SignedRectangles.weightedLeibniz_of_levelEndsAt`: the weighted Leibniz rule.
* `FloerTheory.SignedRectangles.convolve_weightedTriangles_comm`: against a cycle a chain map.
* `FloerTheory.SignedRectangles.exists_weightedDiscs_eq`: the rescaling.
-/

open Set Metric HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis FloerAnalysis.Degeneration
open FarFloer.ContactIndependence (TriangleOrientation)
open FloerTheory.TriangleLevels
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FloerTheory.SignedRectangles

open FarFloer.Signs (configurationSign)

variable {N : ℕ} {D : MultiDiagram N} {R : Type*} [CommRing R] {ι : Type*} [Fintype ι]
  (u : ι → Rˣ) (P Q : ι → D.Surface)

section Counts

variable {i j l : Fin N}
  {𝒥ab 𝒥bc 𝒥ac : Set (EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))}
  {oab : CoherentOrientation 𝒥ab (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))}
  {obc : CoherentOrientation 𝒥bc (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l))}
  {oac : CoherentOrientation 𝒥ac (torus (range ∘ D.curve i)) (torus (range ∘ D.curve l))}
  {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {𝒦 : Set (EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))}
  {G : Set (D.Generator i j)}

/-- The weighted signed count of the discs of index one of multiplicity `k` at `p`. -/
def weightedDiscs {a b : Fin N}
    {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))}
    (os : CoherentOrientation 𝒥 (torus (range ∘ D.curve a)) (torus (range ∘ D.curve b)))
    (J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))
    (p : D.Surface) (x y : D.Generator a b) (k : ℤ) : R :=
  DiscLevels.weightCount (fun _ _ t : _ => t.1.1)
    (fun x y (t : Disc (D.curve a) (D.curve b) J x y) =>
      multiWeight u
          (fun e => IsClassMultiplicity (range ∘ D.curve a) (range ∘ D.curve b) (P e) t.1.1)
          (fun e => IsClassMultiplicity (range ∘ D.curve a) (range ∘ D.curve b) (Q e) t.1.1) *
        (os.diskSign (x := x) (y := y) J t.1.1 t.2.1 : R)) p x y k

/-- The weighted signed count of the rigid triangles of multiplicity `k` at `p`. -/
def weightedTriangles (o : TriangleOrientation oab obc oac Jab Jbc Jac 𝒦 G)
    (K : EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))
    (p : D.Surface) (x : D.Generator i j) (y : D.Generator j l) (v : D.Generator i l) (k : ℤ) :
    R :=
  triangleWeightCount (R := R) (α := D.curve i) (β := D.curve j) (γ := D.curve l) (K := K)
    (fun x y v A => multiWeight u (fun e => IsTriangleMultiplicity (P e) A.1.1)
        (fun e => IsTriangleMultiplicity (Q e) A.1.1) *
      (o.triangleSign (x := x) (y := y) (v := v) K A.1.1 A.2.1 : R)) p x y v k

end Counts

section Regular

variable (Δ : MultiAnalyticData D) {i j l : Fin N}
  {p : ℝ≥0∞} [Fact (1 ≤ p)] (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l) (hp : 2 < p) (hp' : p ≠ ⊤)
  {J : Fin N → Fin N → D.PathOn} (hJij : Δ.IsRegularPath p i j hij (J i j))
  (hJjl : Δ.IsRegularPath p j l hjl (J j l)) (hJil : Δ.IsRegularPath p i l hil (J i l))
  (gJij : Δ.IsGoodPath p i j hij (J i j)) (gJjl : Δ.IsGoodPath p j l hjl (J j l))
  (gJil : Δ.IsGoodPath p i l hil (J i l))
  {K : D.FamilyOn} (hK : Δ.IsRegularFamily p J i j l K) (hk : D.k = 1) (m : Fin D.k)
  {oab : CoherentOrientation {P | (Δ.pairData i j hij).IsPath P}
    (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))}
  {obc : CoherentOrientation {P | (Δ.pairData j l hjl).IsPath P}
    (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l))}
  {oac : CoherentOrientation {P | (Δ.pairData i l hil).IsPath P}
    (torus (range ∘ D.curve i)) (torus (range ∘ D.curve l))}
  {𝒦 : Set (EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))}
  {G : Set (D.Generator i j)} (o : TriangleOrientation oab obc oac (J i j) (J j l) (J i l) 𝒦 G)
  (hK𝒦 : K ∈ 𝒦) {P Q} (hP : ∀ e a k, P e ∉ range (D.curve a k))
  (hQ : ∀ e a k, Q e ∉ range (D.curve a k))
include hij hjl hil hp hp' hJij hJjl hJil hK hk hK𝒦 hP hQ

/-- **The weighted Leibniz rule at three corners.**  At regular paths and a regular family of a
diagram with one basepoint, where the levels about the corners are finite, the weighted counts of
discs and triangles obey the Leibniz rule. -/
theorem weightedLeibniz_of_levelEndsAt {x : D.Generator i j} {y : D.Generator j l}
    {v : D.Generator i l}
    (hat : LevelEndsAt (D.curve i) (D.curve j) (D.curve l) (D.w m) (J i j) (J j l) (J i l) K x y v)
    (n : ℤ) :
    FlavourLevels.convolve (weightedDiscs u P Q oab (J i j) (D.w m))
        (fun x' v => weightedTriangles u P Q o K (D.w m) x' y v) x v n +
      (-1) ^ (o.degree x).val * FlavourLevels.convolve (weightedDiscs u P Q obc (J j l) (D.w m))
        (fun y' v => weightedTriangles u P Q o K (D.w m) x y' v) y v n =
      FlavourLevels.convolve (fun x v' => weightedTriangles u P Q o K (D.w m) x y v')
        (weightedDiscs u P Q oac (J i l) (D.w m)) x v n := by
  have : Finite (D.Generator i j) := (D.pair i j hij).finite_generator
  have : Finite (D.Generator j l) := (D.pair j l hjl).finite_generator
  have : Finite (D.Generator i l) := (D.pair i l hil).finite_generator
  have huc : ∀ (a b : Fin N) {x y : D.Generator a b} (φ : D.DiscClass x y) (p : D.Surface),
      (∀ a k, p ∉ range (D.curve a k)) →
      ∃! n, IsClassMultiplicity (range ∘ D.curve a) (range ∘ D.curve b) p φ n :=
    fun a b _ _ φ _ h =>
    CLS.existsUnique_hasClassMultiplicity (h a) (h b) φ
  have hut : ∀ {x : D.Generator i j} {y : D.Generator j l} {v : D.Generator i l}
      (ψ : D.TriClass x y v) (p : D.Surface), (∀ a k, p ∉ range (D.curve a k)) →
      ∃! n, IsTriangleMultiplicity p ψ n := fun ψ _ h =>
    existsUnique_isTriangleMultiplicity (h i) (h j) (h l) ψ
  refine convolve_weightCounts (R := R) (D.isCurveFamily_curve i) (D.isCurveFamily_curve j)
    (D.isCurveFamily_curve l) (D.transverse i j hij) (D.transverse j l hjl) (D.transverse i l hil)
    (κ := fun x => (-1) ^ (o.degree x).val) hat n fun ψ hψ _ _ => ?_
  have hzero := finsum_signOf_eq_zero_of_isRegularFamily Δ hij hjl hil hp hp' hJij hJjl hJil hK hk
    o hK𝒦 hψ
  have := Fintype.ofFinite {t // MinusTriangle.glue (range ∘ D.curve i) (range ∘ D.curve j)
    (range ∘ D.curve l) (J i j) (J j l) (J i l) K x y v t = ψ}
  set W : R := multiWeight u (fun e => IsTriangleMultiplicity (P e) ψ)
    (fun e => IsTriangleMultiplicity (Q e) ψ)
  rw [finsum_congr (g := fun t => W * ((signOf o K t.1 : ℤ) : R)) ?_, finsum_eq_sum_of_fintype,
    ← Finset.mul_sum, ← Int.cast_sum, ← finsum_eq_sum_of_fintype, hzero, Int.cast_zero, mul_zero]
  rintro ⟨t, rfl⟩
  rcases t with ((⟨x', d, A⟩ | ⟨y', d, A⟩) | ⟨v', A, d⟩) <;>
    simp only [configurationSign, signOf, Int.cast_mul, Int.cast_neg, Int.cast_pow, Int.cast_one,
      W, MinusTriangle.glue, Sum.elim_inl, Sum.elim_inr]
  · rw [← multiWeight_mul u (fun e => huc i j d.1.1 (P e) (hP e))
      (fun e => huc i j d.1.1 (Q e) (hQ e)) (fun e => hut A.1.1 (P e) (hP e))
      (fun e => hut A.1.1 (Q e) (hQ e)) (fun e => hut _ (P e) (hP e))
      (fun e => hut _ (Q e) (hQ e))
      (fun e _ _ h h' => isTriangleMultiplicity_spliceFirst (hP e i) (hP e j) (hP e l) h h')
      fun e _ _ h h' => isTriangleMultiplicity_spliceFirst (hQ e i) (hQ e j) (hQ e l) h h']
    ring
  · rw [← multiWeight_mul u (fun e => huc j l d.1.1 (P e) (hP e))
      (fun e => huc j l d.1.1 (Q e) (hQ e)) (fun e => hut A.1.1 (P e) (hP e))
      (fun e => hut A.1.1 (Q e) (hQ e)) (fun e => hut _ (P e) (hP e))
      (fun e => hut _ (Q e) (hQ e))
      (fun e _ _ h h' => isTriangleMultiplicity_spliceSecond (hP e i) (hP e j) (hP e l) h h')
      fun e _ _ h h' => isTriangleMultiplicity_spliceSecond (hQ e i) (hQ e j) (hQ e l) h h']
    ring
  · rw [← multiWeight_mul u (fun e => hut A.1.1 (P e) (hP e))
      (fun e => hut A.1.1 (Q e) (hQ e)) (fun e => huc i l d.1.1 (P e) (hP e))
      (fun e => huc i l d.1.1 (Q e) (hQ e)) (fun e => hut _ (P e) (hP e))
      (fun e => hut _ (Q e) (hQ e))
      (fun e _ _ h h' => isTriangleMultiplicity_spliceThird (hP e i) (hP e j) (hP e l) h h')
      fun e _ _ h h' => isTriangleMultiplicity_spliceThird (hQ e i) (hQ e j) (hQ e l) h h']
    ring

omit hJij hJjl hJil
include gJij gJjl gJil

/-- **Against a cycle the weighted triangles are a chain map in every multiplicity.** -/
theorem convolve_weightedTriangles_comm (hadm : D.IsAdmissible) {θ : D.Generator j l}
    (hθ : ∀ (y : D.Generator j l) k, weightedDiscs u P Q obc (J j l) (D.w m) θ y k = 0) :
    FlavourLevels.convolve (weightedDiscs u P Q oab (J i j) (D.w m))
        (fun x' v => weightedTriangles u P Q o K (D.w m) x' θ v) =
      FlavourLevels.convolve (fun x v' => weightedTriangles u P Q o K (D.w m) x θ v')
        (weightedDiscs u P Q oac (J i l) (D.w m)) := by
  funext x v n
  have key := weightedLeibniz_of_levelEndsAt u Δ hij hjl hil hp hp' gJij.toIsRegularPath
    gJjl.toIsRegularPath gJil.toIsRegularPath hK hk m o hK𝒦 hP hQ
    (levelEndsAt (levelEnds_and_signedLeibniz Δ hij hjl hil hp hp' hK hk m o hK𝒦 gJij gJjl gJil
      hadm).1 x θ v) n
  rw [← key, left_eq_add]
  simp [FlavourLevels.convolve, hθ]

end Regular

variable {u P Q} in
/-- **Without periodic domains the weighted discs are the signed ones in rescaled generators**,
where the discs of each multiplicity are finitely many. -/
theorem exists_weightedDiscs_eq {a b : Fin N} (hab : a ≠ b) [Subsingleton (Fin D.k)] (m : Fin D.k)
    (hnull : ∀ f : D.Surface → ℤ, Manifold3.IsPeriodicDomain univ
      (Manifold3.circleSet (D.curve a)) (Manifold3.circleSet (D.curve b)) (range D.w) f →
        ∀ p ∉ Manifold3.circleSet (D.curve a) ∪ Manifold3.circleSet (D.curve b), f p = 0)
    (hP : ∀ e a k, P e ∉ range (D.curve a k)) (hQ : ∀ e a k, Q e ∉ range (D.curve a k))
    {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))}
    (os : CoherentOrientation 𝒥 (torus (range ∘ D.curve a)) (torus (range ∘ D.curve b)))
    {J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hfin : ∀ x y k, Finite (DiscLevels.LevelDisc (D.curve a) (D.curve b) (D.w m) J x y k)) :
    ∃ ρ : D.Generator a b → Rˣ, ∀ x y k, weightedDiscs u P Q os J (D.w m) x y k =
      (ρ y : R) * ↑(ρ x)⁻¹ * (signedDiscs os J (D.w m) x y k : R) := by
  have hoff : ∀ {p : D.Surface}, (∀ a k, p ∉ range (D.curve a k)) →
      p ∈ offCurves (range ∘ D.curve a) (range ∘ D.curve b) := fun {p} h => by
    simp only [offCurves, curveUnion, mem_compl_iff, mem_union, mem_iUnion, not_or, not_exists]
    exact ⟨h a, h b⟩
  have : Subsingleton (Fin (D.pair a b hab).k) := ‹Subsingleton (Fin D.k)›
  choose φ₀ hφ₀ using fun e => exists_labelPotential (D.pair a b hab) hnull m (P := P e) (Q := Q e)
    (hoff (hP e)) (hoff (hQ e))
  refine ⟨fun x => ∏ e, u e ^ φ₀ e x, fun x y k => ?_⟩
  let f : ∀ x y, Disc (D.curve a) (D.curve b) J x y → Cls (D.curve a) (D.curve b) x y :=
    fun _ _ t => t.1.1
  have : Finite (DiscLevels.Counted f (D.w m) x y k) := hfin x y k
  have := Fintype.ofFinite (DiscLevels.Counted f (D.w m) x y k)
  simp only [weightedDiscs, signedDiscs, DiscLevels.weightCount, finsum_eq_sum_of_fintype,
    Int.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  congr 1
  rw [← Units.val_mul, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib, Units.coe_prod]
  refine Finset.prod_congr rfl fun e _ => ?_
  have huP : ∃! n, IsClassMultiplicity (range ∘ D.curve a) (range ∘ D.curve b) (P e) t.1.1.1 n :=
    CLS.existsUnique_hasClassMultiplicity (hP e a) (hP e b) _
  have huQ : ∃! n, IsClassMultiplicity (range ∘ D.curve a) (range ∘ D.curve b) (Q e) t.1.1.1 n :=
    CLS.existsUnique_hasClassMultiplicity (hQ e a) (hQ e b) _
  obtain ⟨r, hr, -⟩ := id huP
  obtain ⟨s, hs, -⟩ := id huQ
  rw [jumpWeight_eq (u e) huP huQ hr hs, hφ₀ e x y t.1.1.1 r s hr hs, zpow_sub]

end FloerTheory.SignedRectangles

end
