/-
Lemmas only: signed counts of discs and triangles of each multiplicity obey the Leibniz rule.
-/
import Canon.Lemmas.FloerTheory.TriangleLevels.Proofs.SignedBreakings
import Canon.Lemmas.FloerTheory.TriangleLevels.Proofs.WeightedLeibniz
import Canon.Lemmas.FloerTheory.TriangleLevels.WeightedFibres
import Canon.Lemmas.FloerAnalysis.Flavours.SignedPairCounts
import Canon.Lemmas.FloerAnalysis.MINUS.Triangle.Proofs.HasLevelEnds

/-!
# The signed Leibniz rule at every multiplicity

Weight the discs and the rigid triangles of each multiplicity at a point.  When the weights of
the configurations over each class of index one add up to zero, the weighted counts obey the
Leibniz rule with the multiplicities adding up, and against a cycle at the middle corner the
counts of triangles commute with those of the discs.  At good paths and a regular family of an
admissible diagram with one basepoint the signs are such weights (Ozsváth and Szabó,
Theorem 8.12, with signs).

## Main definitions

* `FloerTheory.TriangleLevels.signedDiscs`, `FloerTheory.TriangleLevels.signedTriangles`: the signed
  counts.

## Main results

* `FloerTheory.TriangleLevels.signedLeibniz_of_levelEndsAt`: the rule at good paths and families
  where the levels about the corners are finite.
* `FloerTheory.TriangleLevels.levelEnds_and_signedLeibniz`: the rule on admissible diagrams.
-/

open Set Metric HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis FloerAnalysis.Degeneration
open FarFloer.ContactIndependence (TriangleOrientation)
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FloerTheory.TriangleLevels

open FarFloer.Signs

section Weights

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {α β γ : Fin d → Circle → S} {p : S}
  {Jab Jbc Jac : ℝ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
  {K : ℂ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
  {R : Type*} [CommRing R]

variable (h : MinusTriangle.LevelEnds α β γ p Jab Jbc Jac K)
  {s : ∀ (x : Gen α β) (y : Gen β γ) (v : Gen α γ),
    MinusTriangle.RigidTriangles (range ∘ α) (range ∘ β) (range ∘ γ) K x.1 y.1 v.1 → R}

include h in
/-- The weighted triangle counts vanish in negative multiplicities. -/
theorem triangleWeightCount_of_neg (x : Gen α β) (y : Gen β γ) (v : Gen α γ) {n : ℤ} (hn : n < 0) :
    triangleWeightCount s p x y v n = 0 := by
  have : IsEmpty (MinusTriangle.LevelTriangle α β γ p K x y v n) :=
    ⟨fun t => hn.not_ge (h.nonneg x y v t.1 n t.2)⟩
  exact finsum_of_isEmpty _

include h in
/-- The ends of all corners give those at three. -/
theorem levelEndsAt (x : Gen α β) (y : Gen β γ) (v : Gen α γ) :
    LevelEndsAt α β γ p Jab Jbc Jac K x y v :=
  ⟨h.off, h.nonneg_ab, h.nonneg_bc, h.nonneg_ac, h.nonneg, h.finite_ab x, h.finite_bc y,
    fun v' => h.finite_ac v' v, fun x' _ => h.finite x' y v, fun y' _ => h.finite x y' v,
    fun v' _ => h.finite x y v'⟩

end Weights

section Signs

variable {n : ℕ} {D : MultiDiagram n} {i j l : Fin n}
  {𝒥ab 𝒥bc 𝒥ac : Set (EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))}
  {oab : CoherentOrientation 𝒥ab (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))}
  {obc : CoherentOrientation 𝒥bc (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l))}
  {oac : CoherentOrientation 𝒥ac (torus (range ∘ D.curve i)) (torus (range ∘ D.curve l))}
  {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {𝒦 : Set (EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))}
  {G : Set (D.Generator i j)}

/-- The signed count of the discs of index one of multiplicity `k` at `p` of a pair. -/
def signedDiscs {a b : Fin n}
    {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))}
    (os : CoherentOrientation 𝒥 (torus (range ∘ D.curve a)) (torus (range ∘ D.curve b)))
    (P : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))
    (p : D.Surface) (x y : D.Generator a b) (k : ℤ) : ℤ :=
  DiscLevels.weightCount (fun _ _ t : _ => t.1.1)
    (fun x y (t : Disc (D.curve a) (D.curve b) P x y) =>
      os.diskSign (x := x) (y := y) P t.1.1 t.2.1) p x y k

/-- The signed count of the rigid triangles of multiplicity `k` at `p`. -/
def signedTriangles (o : TriangleOrientation oab obc oac Jab Jbc Jac 𝒦 G)
    (K : EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))
    (p : D.Surface) (x : D.Generator i j) (y : D.Generator j l) (v : D.Generator i l) (k : ℤ) :
    ℤ :=
  triangleWeightCount (R := ℤ) (α := D.curve i) (β := D.curve j) (γ := D.curve l) (K := K)
    (fun x y v A => o.triangleSign (x := x) (y := y) (v := v) K A.1.1 A.2.1) p x y v k

end Signs

section Regular

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D) {i j l : Fin N}
  {p : ℝ≥0∞} [Fact (1 ≤ p)] (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l) (hp : 2 < p) (hp' : p ≠ ⊤)
  {J : Fin N → Fin N → D.PathOn} (hJij : Δ.IsRegularPath p i j hij (J i j))
  (hJjl : Δ.IsRegularPath p j l hjl (J j l)) (hJil : Δ.IsRegularPath p i l hil (J i l))
  {K : D.FamilyOn} (hK : Δ.IsRegularFamily p J i j l K) (hk : D.k = 1)
  (m : Fin D.k)
  {oab : CoherentOrientation {P | (Δ.pairData i j hij).IsPath P}
    (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))}
  {obc : CoherentOrientation {P | (Δ.pairData j l hjl).IsPath P}
    (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l))}
  {oac : CoherentOrientation {P | (Δ.pairData i l hil).IsPath P}
    (torus (range ∘ D.curve i)) (torus (range ∘ D.curve l))}
  {𝒦 : Set (EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))}
  {G : Set (D.Generator i j)} (o : TriangleOrientation oab obc oac (J i j) (J j l) (J i l) 𝒦 G)
  (hK𝒦 : K ∈ 𝒦)

include hij hjl hil hp hp' hJij hJjl hJil hK hk hK𝒦

/-- **Over each class of index one the signs of the broken triangles cancel**, at regular paths and
a regular family of a diagram with one basepoint: the triangles of the class have bounded energy. -/
theorem finsum_signOf_eq_zero_of_isRegularFamily {x : D.Generator i j} {y : D.Generator j l}
    {v : D.Generator i l} {ψ : D.TriClass x y v}
    (hψ : IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ 1)
    [Finite {t // MinusTriangle.glue (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
      (J i j) (J j l) (J i l) K x y v t = ψ}] :
    ∑ᶠ t : {t // MinusTriangle.glue (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
      (J i j) (J j l) (J i l) K x y v t = ψ}, signOf o K t.1 = 0 := by
  have hindex := fun T (_ : (1 : ℝ) ≤ T) =>
    Δ.hasTriangleFredholmIndex hij hjl hil hJij.path hJjl.path hJil.path hp hp' T
  have : Subsingleton (Fin D.k) := by rw [hk]; infer_instance
  have m : Fin D.k := ⟨0, hk ▸ one_pos⟩
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  obtain ⟨g⟩ := exists_riemannianMetric (M := SymmetricProductSpace D.Surface D.d)
    (E := Fin D.d → ℂ)
  obtain ⟨q, e, he⟩ := Δ.exists_isStripTarget
  obtain ⟨-, T, -, hfam⟩ := id hK
  obtain ⟨C, hC⟩ := Δ.exists_energy_bound_class hij hjl hil hJij.path hJjl.path hJil.path hfam g ψ
  obtain ⟨n, -, hn⟩ := existsUnique_isTriangleMultiplicity (D.w_notMem_circle' m i)
    (D.w_notMem_circle' m j) (D.w_notMem_circle' m l) ψ
  exact finsum_signOf_eq_zero Δ hij hjl hil hp hp' hJij hJjl hJil hK he o hK𝒦 hψ fun u hu =>
    Δ.hasBoundedCharts_of_isRegularFamily m hij hjl hil hp hp' hJij hJjl hJil hindex hK g he le_rfl
      x y v (fun _ => ψ) u n.toNat C hu (fun _ => ⟨1, le_rfl, hψ⟩)
      (fun _ m' r hr => (hn r (Subsingleton.elim m' m ▸ hr)).trans_le (Int.self_le_toNat n))
      fun a => hC (u a) (hu a)

/-- **The signed Leibniz rule at three corners.**  At regular paths and a regular family of a
diagram with one basepoint, where the levels about the corners are finite, the signed counts of
discs and triangles obey the Leibniz rule. -/
theorem signedLeibniz_of_levelEndsAt {x : D.Generator i j} {y : D.Generator j l}
    {v : D.Generator i l}
    (hat : LevelEndsAt (D.curve i) (D.curve j) (D.curve l) (D.w m) (J i j) (J j l) (J i l) K x y v)
    (n : ℤ) :
    FlavourLevels.convolve (signedDiscs oab (J i j) (D.w m))
        (fun x' v => signedTriangles o K (D.w m) x' y v) x v n +
      (-1) ^ (o.degree x).val * FlavourLevels.convolve (signedDiscs obc (J j l) (D.w m))
        (fun y' v => signedTriangles o K (D.w m) x y' v) y v n =
      FlavourLevels.convolve (fun x v' => signedTriangles o K (D.w m) x y v')
        (signedDiscs oac (J i l) (D.w m)) x v n := by
  have : Finite (D.Generator i j) := (D.pair i j hij).finite_generator
  have : Finite (D.Generator j l) := (D.pair j l hjl).finite_generator
  have : Finite (D.Generator i l) := (D.pair i l hil).finite_generator
  exact convolve_weightCounts (R := ℤ) (D.isCurveFamily_curve i) (D.isCurveFamily_curve j)
    (D.isCurveFamily_curve l) (D.transverse i j hij) (D.transverse j l hjl) (D.transverse i l hil)
    (κ := fun x => (-1) ^ (o.degree x).val) hat n fun ψ hψ _ _ =>
      finsum_signOf_eq_zero_of_isRegularFamily Δ hij hjl hil hp hp' hJij hJjl hJil hK hk o hK𝒦 hψ

omit hJij hJjl hJil
variable (gJij : Δ.IsGoodPath p i j hij (J i j)) (gJjl : Δ.IsGoodPath p j l hjl (J j l))
  (gJil : Δ.IsGoodPath p i l hil (J i l))
include gJij gJjl gJil

/-- **The signed Leibniz rule.**  At good paths and a regular family of an admissible diagram with
one basepoint the discs and triangles of each multiplicity have their ends, and their signed
counts obey the Leibniz rule. -/
theorem levelEnds_and_signedLeibniz (hadm : D.IsAdmissible) :
    MinusTriangle.LevelEnds (D.curve i) (D.curve j) (D.curve l) (D.w m) (J i j) (J j l) (J i l)
        K ∧
      ∀ (x : D.Generator i j) (y : D.Generator j l) (v : D.Generator i l) (n : ℤ),
        FlavourLevels.convolve (signedDiscs oab (J i j) (D.w m))
            (fun x' v => signedTriangles o K (D.w m) x' y v) x v n +
          (-1) ^ (o.degree x).val * FlavourLevels.convolve (signedDiscs obc (J j l) (D.w m))
            (fun y' v => signedTriangles o K (D.w m) x y' v) y v n =
          FlavourLevels.convolve (fun x v' => signedTriangles o K (D.w m) x y v')
            (signedDiscs oac (J i l) (D.w m)) x v n := by
  have hfred := fun T (_ : (1 : ℝ) ≤ T) =>
    Δ.hasTriangleFredholm hij hjl hil gJij.path gJjl.path gJil.path hp hp' T
  have hindex := fun T (_ : (1 : ℝ) ≤ T) =>
    Δ.hasTriangleFredholmIndex hij hjl hil gJij.path gJjl.path gJil.path hp hp' T
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  have : Subsingleton (Fin D.k) := by rw [hk]; infer_instance
  obtain ⟨g⟩ := exists_riemannianMetric (M := SymmetricProductSpace D.Surface D.d)
    (E := Fin D.d → ℂ)
  obtain ⟨q, e, he⟩ := Δ.exists_isStripTarget
  have hends := Δ.levelEnds_of_charts hij hjl hil hp hp' gJij gJjl gJil hfred hindex hK hk m hadm
    g he (Δ.hasBoundedCharts_of_isRegularFamily m hij hjl hil hp hp' gJij.toIsRegularPath
      gJjl.toIsRegularPath gJil.toIsRegularPath hindex hK g he le_rfl)
  exact ⟨hends, fun x y v n => signedLeibniz_of_levelEndsAt Δ hij hjl hil hp hp'
    gJij.toIsRegularPath
    gJjl.toIsRegularPath gJil.toIsRegularPath hK
    hk m o hK𝒦 (levelEndsAt hends x y v) n⟩

end Regular

end FloerTheory.TriangleLevels

end
