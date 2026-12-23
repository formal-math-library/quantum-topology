/-
The inputs of the degeneration parity at regular paths and a regular family.
-/
import Mathlib.CategoryTheory.Sites.Sheafification
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.Proofs.DualMaps
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.Triangle.Proofs.ClassParity

/-!
# The inputs of a regular family

In a diagram with one basepoint take regular paths and a regular family of triangles, and let `w`
list the marked points.  The multiplicities at them bound the energy, so as soon as bounded energy
gives bounded charts for classes of index at most one, each exponent has finitely many triangles,
the configurations over a class are finitely many and over a class of index one evenly many.  No
admissibility is needed (Ozsváth and Szabó, Theorem 8.12).

## Main results

* `FloerAnalysis.MultiAnalyticData.triangleInputs_of_charts`: the inputs.
-/

open Set Metric Filter HeegaardFloer
open scoped Manifold ContDiff Topology ENNReal NNReal

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.MultiAnalyticData

open _root_.FloerAnalysis
open FurtherProofs.RationalSurgery

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D) {i j l : Fin N}
  {p : ℝ≥0∞} [Fact (1 ≤ p)]
  (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l) (hp : 2 < p) (hp' : p ≠ ⊤)
  {J : Fin N → Fin N → D.PathOn} (hJij : Δ.IsRegularPath p i j hij (J i j))
  (hJjl : Δ.IsRegularPath p j l hjl (J j l)) (hJil : Δ.IsRegularPath p i l hil (J i l))
  (hfred : ∀ T, 1 ≤ T → HasTriangleFredholm (range ∘ D.curve i) (range ∘ D.curve j)
    (range ∘ D.curve l) Δ.marked Δ.nearDiagonal Δ.metric (J i j) (J j l) (J i l) T p)
  (hindex : ∀ T, 1 ≤ T → HasTriangleFredholmIndex (range ∘ D.curve i) (range ∘ D.curve j)
    (range ∘ D.curve l) Δ.marked Δ.nearDiagonal Δ.metric (J i j) (J j l) (J i l) T p)
  {K : D.FamilyOn} (hK : Δ.IsRegularFamily p J i j l K)

include hij hjl hil hp hp' hJij hJjl hJil hfred hindex hK

/-- **The inputs.**  At regular paths and a regular family of a diagram with one basepoint, where
bounded energy gives bounded charts for classes of index at most one, the triangles have the
inputs of the degeneration parity at the marked points. -/
theorem triangleInputs_of_charts (hk : D.k = 1) {m : ℕ} {w : Fin m → D.Surface}
    (hw : range w = Δ.marked)
    (G : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, Fin D.d → ℂ) ∞ (Fin D.d → ℂ)
      fun q : SymmetricProductSpace D.Surface D.d => TangentSpace 𝓘(ℝ, Fin D.d → ℂ) q)
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {e : SymmetricProductSpace D.Surface D.d → W}
    (he : ∀ a b, a ≠ b → IsStripTarget (E := Fin D.d → ℂ) (torus (range ∘ D.curve b))
      (torus (range ∘ D.curve a)) e)
    (hcharts : D.HasBoundedCharts i j l G e (J i j) (J j l) (J i l) K 1) :
    Degeneration.TriangleInputs (D.curve i) (D.curve j) (D.curve l) w (J i j) (J j l) (J i l)
      K := by
  classical
  obtain ⟨hreg, T, hT, hfam⟩ := id hK
  have hoff := Δ.marked_finite_and_off
  have hwm : ∀ a, w a ∈ Δ.marked := fun a => hw ▸ mem_range_self a
  have hwA : ∀ a k, w a ∉ (range ∘ D.curve i) k := fun a => D.notMem_circle (hoff.2 _ (hwm a)) i
  have hwB : ∀ a k, w a ∉ (range ∘ D.curve j) k := fun a => D.notMem_circle (hoff.2 _ (hwm a)) j
  have hwC : ∀ a k, w a ∉ (range ∘ D.curve l) k := fun a => D.notMem_circle (hoff.2 _ (hwm a)) l
  have uT : ∀ (x : D.Generator i j) (y : D.Generator j l) (v : D.Generator i l)
      (ψ : D.TriClass x y v) a, ∃! n, IsTriangleMultiplicity (w a) ψ n := fun _ _ _ ψ a =>
    existsUnique_isTriangleMultiplicity (hwA a) (hwB a) (hwC a) ψ
  have h0 : ∀ (x : D.Generator i j) (y : D.Generator j l) (v : D.Generator i l)
      (ψ : D.TriClass x y v) (μ : ℤ), (triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K ψ).Nonempty →
      IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ μ → 0 ≤ μ :=
    fun _ _ _ _ _ hne hμ =>
      Δ.index_nonneg_of_mem_regular hij hjl hil hindex hK hJij hJjl hJil hne hμ
  have hnonneg : ∀ (x : D.Generator i j) (y : D.Generator j l) (v : D.Generator i l)
      (ψ : D.TriClass x y v), (triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K ψ).Nonempty →
      ∀ a n, IsTriangleMultiplicity (w a) ψ n → 0 ≤ n := fun x y v ψ ⟨u, hu⟩ a n hn =>
    (Δ.multiplicity_nonneg_of_triangle hfam hu (hoff.2 _ (hwm a)) hn).1
  -- the exponent bounds the multiplicities
  have hexp : ∀ {x : D.Generator i j} {y : D.Generator j l} {v : D.Generator i l}
      {ψ : D.TriClass x y v} {a n}, IsTriangleMultiplicity (w a) ψ n →
      Degeneration.triangleExponent (D.curve i) (D.curve j) (D.curve l) w ψ a = n.toNat :=
    fun {x y v ψ a n} hn => by
      choose f hf hfu using uT x y v ψ
      rw [Degeneration.triangleExponent, Degeneration.exponentOf_eq (n := f)
        fun b r => ⟨hfu b r, fun h => h ▸ hf b⟩, hfu a n hn]
  have hbound : ∀ {x : D.Generator i j} {y : D.Generator j l} {v : D.Generator i l}
      {ψ : D.TriClass x y v} {k : Fin m →₀ ℕ},
      Degeneration.triangleExponent (D.curve i) (D.curve j) (D.curve l) w ψ = k →
      ∀ z ∈ Δ.marked, ∀ n, IsTriangleMultiplicity z ψ n → n ≤ ((∑ a, k a : ℕ) : ℤ) :=
    fun {x y v ψ k} he' z hz n hn => by
      obtain ⟨a, rfl⟩ := hw.superset hz
      refine (Int.self_le_toNat n).trans (Int.ofNat_le.2 ?_)
      rw [← hexp hn, he']
      exact Finset.single_le_sum (fun b _ => Nat.zero_le (k b)) (Finset.mem_univ a)
  have h1ab := hJij.hasPositiveIndex hp hp'
  have h1bc := hJjl.hasPositiveIndex hp hp'
  have h1ac := hJil.hasPositiveIndex hp hp'
  obtain ⟨C, hC⟩ := Δ.exists_energy_le_triangle G hJij.path hJjl.path hJil.path hfam
  have hfin : ∀ (x : D.Generator i j) (y : D.Generator j l) (v : D.Generator i l)
      (k : Fin m →₀ ℕ), Finite {t : Degeneration.Triangle (D.curve i) (D.curve j) (D.curve l) K
        x y v // Degeneration.triangleExponent (D.curve i) (D.curve j) (D.curve l) w t.1.1 = k} :=
    fun x y v k => Δ.finite_rigidTriangles_of_energy hij hjl hil hJij.path hJjl.path hJil.path
      hfam G he hcharts h1ab h1bc h1ac h0 zero_le_one x y v
      (fun ψ => Degeneration.triangleExponent (D.curve i) (D.curve j) (D.curve l) w ψ = k)
      (∑ a, k a) (C * ((∑ a, k a : ℕ) : ℝ≥0))
      (fun _ _ _ hψ m' n hn => hbound hψ _ (Δ.w_mem m') n hn)
      (fun ψ _ hψ u hu => by
        rw [ENNReal.coe_mul, ENNReal.coe_natCast]
        exact hC x y v ψ u hu
          (Δ.triangle_energy_ne_top G hij hjl hil hJij.path hJjl.path hJil.path hfam hu) _
          (hbound hψ))
      fun ψ hψ => Δ.discreteTopology_triangleModuli (J := ⟨K, hfam⟩) hij hjl hil hJij.path
        hJjl.path hJil.path he hp hp' (Δ.hasTriangleCoefficients hij hjl _ _ _ T) (hfred T hT)
        (hindex T hT) hreg hψ
  refine ⟨hfin, hnonneg, fun x y v ψ hψ => ?_⟩
  -- the configurations over one class
  have hab := (Δ.pairData i j hij).squareInputs hp hp' hJij.path hJij.isMinusRegular hk hw
  have hbc := (Δ.pairData j l hjl).squareInputs hp hp' hJjl.path hJjl.isMinusRegular hk hw
  have hac := (Δ.pairData i l hil).squareInputs hp hp' hJil.path hJil.isMinusRegular hk hw
  have : Finite (D.Generator i j) := (D.pair i j hij).finite_generator
  have : Finite (D.Generator j l) := (D.pair j l hjl).finite_generator
  have : Finite (D.Generator i l) := (D.pair i l hil).finite_generator
  set E := Degeneration.triangleExponent (D.curve i) (D.curve j) (D.curve l) w ψ
  have ht : ∀ (x' : D.Generator i j) (y' : D.Generator j l) (v' : D.Generator i l),
      {t : Degeneration.Triangle (D.curve i) (D.curve j) (D.curve l) K x' y' v' |
        Degeneration.triangleExponent (D.curve i) (D.curve j) (D.curve l) w t.1.1 ≤ E}.Finite :=
    fun x' y' v' => ((finite_Iic E).biUnion fun k _ => finite_coe_iff.1 (hfin x' y' v' k)).subset
      fun t ht => mem_biUnion ht rfl
  have hd₁ : ∀ x' : D.Generator i j,
      {t : Degeneration.Disc (D.curve i) (D.curve j) (J i j) x x' |
        Degeneration.exponent (D.curve i) (D.curve j) w t.1.1 ≤ E}.Finite :=
    fun x' => ((finite_Iic E).biUnion fun k _ => finite_coe_iff.1 (hab.finite x x' k)).subset
      fun t ht => mem_biUnion ht rfl
  have hd₂ : ∀ y' : D.Generator j l,
      {t : Degeneration.Disc (D.curve j) (D.curve l) (J j l) y y' |
        Degeneration.exponent (D.curve j) (D.curve l) w t.1.1 ≤ E}.Finite :=
    fun y' => ((finite_Iic E).biUnion fun k _ => finite_coe_iff.1 (hbc.finite y y' k)).subset
      fun t ht => mem_biUnion ht rfl
  have hd₃ : ∀ v' : D.Generator i l,
      {t : Degeneration.Disc (D.curve i) (D.curve l) (J i l) v' v |
        Degeneration.exponent (D.curve i) (D.curve l) w t.1.1 ≤ E}.Finite :=
    fun v' => ((finite_Iic E).biUnion fun k _ => finite_coe_iff.1 (hac.finite v' v k)).subset
      fun t ht => mem_biUnion ht rfl
  have : Finite {t // MinusTriangle.glue (range ∘ D.curve i) (range ∘ D.curve j)
      (range ∘ D.curve l) (J i j) (J j l) (J i l) K x y v t = ψ} := by
    refine finite_coe_iff.2 (Set.Finite.subset (((finite_iUnion fun x' =>
      (((hd₁ x').prod (ht x' y v)).image fun q => Sum.inl (Sum.inl ⟨x', q⟩))).union
      (finite_iUnion fun y' =>
        (((hd₂ y').prod (ht x y' v)).image fun q => Sum.inl (Sum.inr ⟨y', q⟩)))).union
      (finite_iUnion fun v' => (((ht x y v').prod (hd₃ v')).image fun q => Sum.inr ⟨v', q⟩))) ?_)
    rintro ((⟨x', o, t⟩ | ⟨y', o, t⟩) | ⟨v', t, o⟩) (hglue : _ = ψ)
    · have hsum : E = Degeneration.exponent (D.curve i) (D.curve j) w o.1.1 +
          Degeneration.triangleExponent (D.curve i) (D.curve j) (D.curve l) w t.1.1 :=
        Degeneration.exponentOf_add (fun a => Degeneration.existsUnique_mult _ (hab.off a))
          (uT _ _ _ _) (uT _ _ _ _) (hab.nonneg _ _ _ ⟨_, o.2.2⟩) (hnonneg _ _ _ _ ⟨_, t.2.2⟩)
          fun a _ _ hn hn' => hglue ▸ isTriangleMultiplicity_spliceFirst (hwA a) (hwB a) (hwC a)
            hn hn'
      exact Or.inl (Or.inl (mem_iUnion.2 ⟨x', (o, t),
        ⟨le_self_add.trans hsum.ge, le_add_self.trans hsum.ge⟩, rfl⟩))
    · have hsum : E = Degeneration.exponent (D.curve j) (D.curve l) w o.1.1 +
          Degeneration.triangleExponent (D.curve i) (D.curve j) (D.curve l) w t.1.1 :=
        Degeneration.exponentOf_add (fun a => Degeneration.existsUnique_mult _ (hbc.off a))
          (uT _ _ _ _) (uT _ _ _ _) (hbc.nonneg _ _ _ ⟨_, o.2.2⟩) (hnonneg _ _ _ _ ⟨_, t.2.2⟩)
          fun a _ _ hn hn' => hglue ▸ isTriangleMultiplicity_spliceSecond (hwA a) (hwB a) (hwC a)
            hn hn'
      exact Or.inl (Or.inr (mem_iUnion.2 ⟨y', (o, t),
        ⟨le_self_add.trans hsum.ge, le_add_self.trans hsum.ge⟩, rfl⟩))
    · have hsum : E = Degeneration.triangleExponent (D.curve i) (D.curve j) (D.curve l) w t.1.1 +
          Degeneration.exponent (D.curve i) (D.curve l) w o.1.1 :=
        Degeneration.exponentOf_add (uT _ _ _ _)
          (fun a => Degeneration.existsUnique_mult _ (hac.off a))
          (uT _ _ _ _) (hnonneg _ _ _ _ ⟨_, t.2.2⟩) (hac.nonneg _ _ _ ⟨_, o.2.2⟩)
          fun a _ _ hn hn' => hglue ▸ isTriangleMultiplicity_spliceThird (hwA a) (hwB a) (hwC a)
            hn hn'
      exact Or.inr (mem_iUnion.2 ⟨v', (t, o),
        ⟨le_self_add.trans hsum.ge, le_add_self.trans hsum.ge⟩, rfl⟩)
  obtain ⟨A, hA⟩ := Δ.exists_energy_bound_class hij hjl hil hJij.path hJjl.path hJil.path hfam G ψ
  obtain ⟨f, -, -, hf⟩ := D.exists_triangleDomain_of_class hij hjl hil ψ
  refine Δ.natCast_card_glue_eq_zero hij hjl hil hp hp' hJij hJjl hJil hfred hindex hK he hψ
    fun u hu => hcharts x y v (fun _ => ψ) u (∑ m', (f (D.w m')).toNat) A hu
      (fun _ => ⟨1, le_rfl, hψ⟩) (fun _ m' k' hk' => ?_) fun a => hA (u a) (hu a)
  rw [(hf _ (hoff.2 _ (Δ.w_mem m')) k').1 hk']
  exact (Int.self_le_toNat _).trans (Int.ofNat_le.2 (Finset.single_le_sum
    (f := fun q => (f (D.w q)).toNat) (fun _ _ => Nat.zero_le _) (Finset.mem_univ m')))

end FurtherProofs.RationalSurgery.FloerAnalysis.MultiAnalyticData

end
