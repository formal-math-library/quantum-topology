/-
Lemmas only: signed counts of the triangles of selected classes are chain maps over the integers.
-/
import Canon.Lemmas.FloerTheory.NegativeDefinite.Step.SelectedEnds
import Canon.Lemmas.FloerTheory.TriangleLevels.Proofs.SignedLeibniz

/-!
# Signed counts of selected triangles

A selection of classes of triangles that is invariant under splicing keeps or drops all the
configurations of a disc and a triangle over one class together.  So weights whose sums over every
class of index one vanish still do after the triangles of the other classes are given weight zero,
and with a cycle at the middle corner the selected weighted counts are a chain map.  For the signs
of a system for triangles these are the integral lifts of the maps of the `Spin^c` structures of a
cobordism: their reductions modulo two are the numbers of selected triangles.

## Main definitions

* `FloerTheory.NegativeDefinite.selectedWeights`, `selectedSignedTriangles`: the selected counts.

## Main results

* `FloerTheory.NegativeDefinite.convolve_selectedWeights_comm`: the chain map of weights.
* `FloerTheory.NegativeDefinite.convolve_selectedSignedTriangles_comm`: with signs.
* `FloerTheory.NegativeDefinite.cast_selectedSignedTriangles`: the reduction modulo two.
-/

open Set Metric HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis FloerAnalysis.Degeneration
open FloerAnalysis.MinusTriangle FloerAnalysis.BasepointChange FloerTheory.TriangleLevels
open FarFloer.ContactIndependence (TriangleOrientation)
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FloerTheory.NegativeDefinite

open FarFloer.Signs

section Weights

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {α β γ : Fin d → Circle → S} {p : S}
  {Jab Jbc Jac : ℝ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
  {K : ℂ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
  {R : Type*} [CommRing R]

open Classical in
/-- The weights of the rigid triangles of selected classes, zero on the others. -/
def selectedWeights
    (P : ∀ x y v : SymmetricProductSpace S d,
      TriangleClass (torus (range ∘ α)) (torus (range ∘ β)) (torus (range ∘ γ)) x y v → Prop)
    (s : ∀ (x : Gen α β) (y : Gen β γ) (v : Gen α γ),
      RigidTriangles (range ∘ α) (range ∘ β) (range ∘ γ) K x.1 y.1 v.1 → R)
    (x : Gen α β) (y : Gen β γ) (v : Gen α γ)
    (t : RigidTriangles (range ∘ α) (range ∘ β) (range ∘ γ) K x.1 y.1 v.1) : R :=
  if P x.1 y.1 v.1 t.1.1 then s x y v t else 0

variable (h : LevelEnds α β γ p Jab Jbc Jac K)
  (hα : IsCurveFamily α) (hβ : IsCurveFamily β) (hγ : IsCurveFamily γ)
  (hαβ : Crosses α β) (hβγ : Crosses β γ) (hαγ : Crosses α γ)
  [Finite (Gen α β)] [Finite (Gen β γ)] [Finite (Gen α γ)]
  {a : ∀ x x', Disc α β Jab x x' → R} {b : ∀ y y', Disc β γ Jbc y y' → R}
  {c : ∀ v v', Disc α γ Jac v v' → R}
  {s : ∀ (x : Gen α β) (y : Gen β γ) (v : Gen α γ),
    RigidTriangles (range ∘ α) (range ∘ β) (range ∘ γ) K x.1 y.1 v.1 → R}
  {κ : Gen α β → R}
  (P : ∀ x y v : SymmetricProductSpace S d,
    TriangleClass (torus (range ∘ α)) (torus (range ∘ β)) (torus (range ∘ γ)) x y v → Prop)
  (hfirst : ∀ (x x' : Gen α β) (y : Gen β γ) (v : Gen α γ)
    (φ : WhitneyClass (torus (range ∘ α)) (torus (range ∘ β)) x.1 x'.1)
    (ψ : TriangleClass _ _ _ x'.1 y.1 v.1), P _ _ _ (spliceFirst φ ψ) ↔ P _ _ _ ψ)
  (hsecond : ∀ (x : Gen α β) (y y' : Gen β γ) (v : Gen α γ)
    (φ : WhitneyClass (torus (range ∘ β)) (torus (range ∘ γ)) y.1 y'.1)
    (ψ : TriangleClass _ _ _ x.1 y'.1 v.1), P _ _ _ (spliceSecond φ ψ) ↔ P _ _ _ ψ)
  (hthird : ∀ (x : Gen α β) (y : Gen β γ) (v' v : Gen α γ)
    (ψ : TriangleClass _ _ _ x.1 y.1 v'.1)
    (φ : WhitneyClass (torus (range ∘ α)) (torus (range ∘ γ)) v'.1 v.1),
    P _ _ _ (spliceThird ψ φ) ↔ P _ _ _ ψ)

include h hα hβ hγ hαβ hβγ hαγ hfirst hsecond hthird

/-- **The chain map of selected weights.**  Weights that add up to zero over every class of index
one give, for classes selected invariantly under splicing and a cycle at the middle corner, counts
that commute with those of the discs. -/
theorem convolve_selectedWeights_comm
    (hsum : ∀ (x : Gen α β) (y : Gen β γ) (v : Gen α γ) (n : ℤ) ψ,
      IsTriangleIndex (range ∘ α) (range ∘ β) (range ∘ γ) ψ 1 → IsTriangleMultiplicity p ψ n →
      Finite {t // glue (range ∘ α) (range ∘ β) (range ∘ γ) Jab Jbc Jac K x y v t = ψ} →
      ∑ᶠ t : {t // glue (range ∘ α) (range ∘ β) (range ∘ γ) Jab Jbc Jac K x y v t = ψ},
        configurationSign a b c s κ x y v t.1 = 0)
    (θ : Gen β γ)
    (hθ : ∀ y k, DiscLevels.weightCount (fun _ _ t : _ => t.1.1) b p θ y k = 0) :
    FlavourLevels.convolve (DiscLevels.weightCount (fun _ _ t : _ => t.1.1) a p)
        (fun x v => triangleWeightCount (selectedWeights P s) p x θ v) =
      FlavourLevels.convolve (fun x v => triangleWeightCount (selectedWeights P s) p x θ v)
        (DiscLevels.weightCount (fun _ _ t : _ => t.1.1) c p) := by
  classical
  funext x v n
  have := convolve_weightCounts (s := selectedWeights P s) (a := a) (b := b) (c := c) (κ := κ)
    hα hβ hγ hαβ hβγ hαγ (levelEndsAt h x θ v) n fun ψ hψ hn hfin => by
    have hglue : ∀ t, configurationSign a b c (selectedWeights P s) κ x θ v t =
        if P _ _ _ (glue (range ∘ α) (range ∘ β) (range ∘ γ) Jab Jbc Jac K x θ v t) then
          configurationSign a b c s κ x θ v t else 0 := by
      rintro ((⟨q, O, A⟩ | ⟨q, O, A⟩) | ⟨q, A, O⟩)
      · change a x q O * selectedWeights P s q θ v A = _
        simp only [selectedWeights, mul_ite, mul_zero]
        exact if_congr (hfirst x q θ v O.1.1 A.1.1).symm rfl rfl
      · change κ x * (b θ q O * selectedWeights P s x q v A) = _
        simp only [selectedWeights, mul_ite, mul_zero]
        exact if_congr (hsecond x θ q v O.1.1 A.1.1).symm rfl rfl
      · change -(selectedWeights P s x θ q A * c q v O) = _
        simp only [selectedWeights, ite_mul, zero_mul, neg_ite, neg_zero]
        exact if_congr (hthird x θ q v A.1.1 O.1.1).symm rfl rfl
    by_cases hP : P _ _ _ ψ
    · refine Eq.trans (finsum_congr fun t => ?_) (hsum x θ v n ψ hψ hn hfin)
      rw [hglue]
      exact if_pos (t.2.symm ▸ hP)
    · refine finsum_eq_zero_of_forall_eq_zero fun t => ?_
      rw [hglue]
      exact if_neg (t.2.symm ▸ hP)
  simpa [FlavourLevels.convolve, hθ] using this

omit [Finite (Gen α β)] [Finite (Gen β γ)] [Finite (Gen α γ)] hfirst hsecond hthird in
/-- Weights that are units reduce to the numbers of selected triangles. -/
theorem cast_selectedWeights
    {s : ∀ (x : Gen α β) (y : Gen β γ) (v : Gen α γ),
      RigidTriangles (range ∘ α) (range ∘ β) (range ∘ γ) K x.1 y.1 v.1 → ℤ}
    (hs : ∀ x y v t, IsUnit (s x y v t)) (x : Gen α β) (y : Gen β γ) (v : Gen α γ) (n : ℤ) :
    ((triangleWeightCount (R := ℤ) (selectedWeights (R := ℤ) (K := K) P s) p x y v n : ℤ) :
      ZMod 2) =
      selectedLevelCount (range ∘ α) (range ∘ β) (range ∘ γ) p (θ := y.1)
        (fun x' v' ψ => P x' y.1 v' ψ) K x.1 v.1 n := by
  classical
  have := h.finite x y v n
  have := Fintype.ofFinite (LevelTriangle α β γ p K x y v n)
  rw [selectedLevelCount_eq_natCard hα hβ hγ hαβ hβγ hαγ P h.off,
    Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter
      (fun t : RigidTriangles (range ∘ α) (range ∘ β) (range ∘ γ) K x.1 y.1 v.1 =>
        IsTriangleMultiplicity p t.1.1 n) fun t => P _ _ _ t.1.1).symm,
    Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp only [triangleWeightCount, finsum_eq_sum_of_fintype, selectedWeights, Int.cast_sum,
    apply_ite (Int.cast : ℤ → ZMod 2), Int.cast_zero]
  rw [← Finset.sum_filter]
  refine (Finset.sum_congr rfl fun t _ => ?_).trans ((Finset.sum_const 1).trans (nsmul_one _))
  rcases Int.isUnit_iff.1 (hs x y v t.1) with e | e <;> rw [e] <;> decide

end Weights

section Signs

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D) {i j l : Fin N}
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {hij : i ≠ j} {hjl : j ≠ l} {hil : i ≠ l} (hp : 2 < p) (hp' : p ≠ ⊤)
  {J : Fin N → Fin N → D.PathOn} (hJij : Δ.IsRegularPath p i j hij (J i j))
  (hJjl : Δ.IsRegularPath p j l hjl (J j l)) (hJil : Δ.IsRegularPath p i l hil (J i l))
  {K : D.FamilyOn} (hK : Δ.IsRegularFamily p J i j l K) (hk : D.k = 1) (m : Fin D.k)
  {oab : CoherentOrientation {P | (Δ.pairData i j hij).IsPath P}
    (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))}
  {obc : CoherentOrientation {P | (Δ.pairData j l hjl).IsPath P}
    (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l))}
  {oac : CoherentOrientation {P | (Δ.pairData i l hil).IsPath P}
    (torus (range ∘ D.curve i)) (torus (range ∘ D.curve l))}
  {𝒦 : Set (EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))}
  {G : Set (D.Generator i j)} (o : TriangleOrientation oab obc oac (J i j) (J j l) (J i l) 𝒦 G)
  (hK𝒦 : K ∈ 𝒦)
  (P : ∀ x y v : SymmetricProductSpace D.Surface D.d,
    TriangleClass (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) x y v → Prop)

/-- The signed count of the rigid triangles of multiplicity `k` at `q` of the selected classes. -/
def selectedSignedTriangles (o : TriangleOrientation oab obc oac (J i j) (J j l) (J i l) 𝒦 G)
    (K : EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))
    (q : D.Surface) (x : D.Generator i j) (y : D.Generator j l) (v : D.Generator i l) (k : ℤ) : ℤ :=
  triangleWeightCount (R := ℤ) (α := D.curve i) (β := D.curve j) (γ := D.curve l) (K := K)
    (selectedWeights P fun x y v A => o.triangleSign (x := x) (y := y) (v := v) K A.1.1 A.2.1)
    q x y v k

include hp hp' hJij hJjl hJil hK hk hK𝒦

/-- **The signed counts of selected triangles are a chain map** in every multiplicity, for classes
selected invariantly under splicing and a signed cycle at the middle corner. -/
theorem convolve_selectedSignedTriangles_comm
    (hends : LevelEnds (D.curve i) (D.curve j) (D.curve l) (D.w m) (J i j) (J j l) (J i l) K)
    (hfirst : ∀ (x x' : D.Generator i j) (y : D.Generator j l) (v : D.Generator i l)
      (φ : WhitneyClass (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j)) x.1 x'.1)
      (ψ : TriangleClass _ _ _ x'.1 y.1 v.1), P _ _ _ (spliceFirst φ ψ) ↔ P _ _ _ ψ)
    (hsecond : ∀ (x : D.Generator i j) (y y' : D.Generator j l) (v : D.Generator i l)
      (φ : WhitneyClass (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l)) y.1 y'.1)
      (ψ : TriangleClass _ _ _ x.1 y'.1 v.1), P _ _ _ (spliceSecond φ ψ) ↔ P _ _ _ ψ)
    (hthird : ∀ (x : D.Generator i j) (y : D.Generator j l) (v' v : D.Generator i l)
      (ψ : TriangleClass _ _ _ x.1 y.1 v'.1)
      (φ : WhitneyClass (torus (range ∘ D.curve i)) (torus (range ∘ D.curve l)) v'.1 v.1),
      P _ _ _ (spliceThird ψ φ) ↔ P _ _ _ ψ)
    {θ : D.Generator j l}
    (hθ : ∀ (y : D.Generator j l) k, signedDiscs obc (J j l) (D.w m) θ y k = 0) :
    FlavourLevels.convolve (signedDiscs oab (J i j) (D.w m))
        (fun x v => selectedSignedTriangles Δ P o K (D.w m) x θ v) =
      FlavourLevels.convolve (fun x v => selectedSignedTriangles Δ P o K (D.w m) x θ v)
        (signedDiscs oac (J i l) (D.w m)) := by
  classical
  have hindex := fun T (_ : (1 : ℝ) ≤ T) =>
    Δ.hasTriangleFredholmIndex hij hjl hil hJij.path hJjl.path hJil.path hp hp' T
  have : Subsingleton (Fin D.k) := by rw [hk]; infer_instance
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  obtain ⟨g⟩ := exists_riemannianMetric (M := SymmetricProductSpace D.Surface D.d)
    (E := Fin D.d → ℂ)
  obtain ⟨q, e, he⟩ := Δ.exists_isStripTarget
  have hcharts := Δ.hasBoundedCharts_of_isRegularFamily m hij hjl hil hp hp' hJij
    hJjl hJil hindex hK g he le_rfl
  obtain ⟨-, T, -, hfam⟩ := id hK
  have : Finite (D.Generator i j) := (D.pair i j hij).finite_generator
  have : Finite (D.Generator j l) := (D.pair j l hjl).finite_generator
  have : Finite (D.Generator i l) := (D.pair i l hil).finite_generator
  refine convolve_selectedWeights_comm (R := ℤ) hends (D.isCurveFamily_curve i)
    (D.isCurveFamily_curve j) (D.isCurveFamily_curve l) (D.transverse i j hij)
    (D.transverse j l hjl) (D.transverse i l hil) (κ := fun x => (-1) ^ (o.degree x).val) P
    hfirst hsecond hthird (fun x y v n ψ hψ hn _ => ?_) θ hθ
  obtain ⟨C, hC⟩ := Δ.exists_energy_bound_class hij hjl hil hJij.path hJjl.path hJil.path hfam g ψ
  have hb : ∀ m' r, IsTriangleMultiplicity (D.w m') ψ r → r ≤ (n.toNat : ℤ) := fun m' r hr => by
    obtain rfl := Subsingleton.elim m' m
    exact ((existsUnique_isTriangleMultiplicity (D.w_notMem_circle' _ i) (D.w_notMem_circle' _ j)
      (D.w_notMem_circle' _ l) ψ).unique hr hn).trans_le (Int.self_le_toNat n)
  exact finsum_signOf_eq_zero Δ hij hjl hil hp hp' hJij hJjl
    hJil hK he o hK𝒦 hψ fun u hu =>
      hcharts x y v (fun _ => ψ) u n.toNat C hu (fun _ => ⟨1, le_rfl, hψ⟩) (fun _ => hb)
        fun a => hC (u a) (hu a)

omit hk in
/-- **The reduction modulo two** of the signed counts of selected triangles is their number. -/
theorem cast_selectedSignedTriangles
    (hends : LevelEnds (D.curve i) (D.curve j) (D.curve l) (D.w m) (J i j) (J j l) (J i l) K)
    (x : D.Generator i j) (y : D.Generator j l) (v : D.Generator i l) (n : ℤ) :
    (selectedSignedTriangles Δ P o K (D.w m) x y v n : ZMod 2) =
      selectedLevelCount (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) (D.w m)
        (θ := y.1) (fun x' v' ψ => P x' y.1 v' ψ) K x.1 v.1 n :=
  cast_selectedWeights hends (D.isCurveFamily_curve i) (D.isCurveFamily_curve j)
    (D.isCurveFamily_curve l) (D.transverse i j hij) (D.transverse j l hjl) (D.transverse i l hil)
    P (fun _ _ _ A => Int.isUnit_iff.2 (triangleSign_eq_one_or o
      (exists_hasTriangleSign_of_isRegularFamily Δ hij hjl hil hp hp' hJij
        hJjl hJil hK o hK𝒦 A.1.2 A.2.2))) x y v n

end Signs

end FloerTheory.NegativeDefinite

end
