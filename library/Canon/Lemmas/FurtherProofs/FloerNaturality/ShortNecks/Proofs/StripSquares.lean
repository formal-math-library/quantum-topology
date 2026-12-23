/-
The squares off which a strip on a short neck is split and its torus point is confined.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.Proofs.NeckStrips
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.Proofs.UniformTaming
import Canon.Lemmas.FurtherProofs.FloerNaturality.Summand.Proofs.TorusSquares

/-!
# Squares of strips on short necks

Let the bands of a sequence of short necks shrink and let strips be given on them with edges on two
circles of the torus that confine strips to an open set.  Off boundedly many squares whose sides
tend to zero some of the strips are split and their points on the torus are in this set.  The
diagrams may vary.

## Main results

* `FurtherProofs.FloerNaturality.exists_strip_squares`: the squares.
* `FurtherProofs.FloerNaturality.exists_crossing_squares`: the coordinate circles.
-/

open MeasureTheory Set Metric Filter Function FloerAnalysis FloerAnalysis.Stab HeegaardFloer
open SymmetricProductSpace FloerAnalysis.PairBlend FurtherTheory.FloerNaturality
open scoped Manifold ContDiff Topology ENNReal NNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {κ : Type*} [TopologicalSpace κ] [CompactSpace κ] [SeqCompactSpace κ]
  {P : κ → EndomorphismField 𝓘(ℝ, ℂ) AngleTorus} (hP : Continuous P)
  (hstr : ∀ i, IsTorusStructure (P i)) {D : ℕ → PointedDiagram} {N : ∀ n, NeckPlace (D n)}
  {A : ∀ n, AnalyticData (D n)} {J : ∀ n, (D n).target.Path (D n).d} {U : Set AngleTorus} {K : ℝ≥0}
  {x y : ∀ n, (D n).Generator} {b : ℕ → ℝ} {i : ℕ → κ}
  {M : ∀ n, ShortNeck (N n) (A n) (J n) U K (b n) (P (i n))} {k B : ℕ}
  {v : ∀ n, ℝ × ℝ → SymmetricProductSpace (M n).marking.Carrier ((D n).d + 1)}

include hP hstr

section Confined

variable {δ₀ δ₁ : Circle → AngleTorus} {O : Set (ℝ × AngleTorus)}
  {R : AngleTorus → AngleTorus → Prop}
  (hO : HasConfinedStrips (fun i _ => P i) (range δ₁) (range δ₀) O R) {q r : AngleTorus}
  (hv : ∀ n, IsNeckStrip (M n) δ₀ δ₁ (x n) (y n) q r k B (v n))

include hO hv

/-- Squares off which strips are split contain smaller ones off which the point on the torus is in
the given set. -/
theorem exists_torusPoint_squares {ι : Type*} [Finite ι] {Z : ℕ → ι → ℝ × ℝ} {δ δ' : ℕ → ℝ}
    (hδ : Tendsto δ atTop (𝓝 0)) (hδ' : ∀ n, δ' n < δ n)
    (hZ : ∀ n, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), (∀ i, δ' n < dist z (Z n i)) →
      v n z ∈ (M n).split.target) :
    Relation.ReflTransGen R q r ∧ ∃ (ψ : ℕ → ℕ) (m : ℕ) (Z' : ℕ → Fin m → ℝ × ℝ) (ε : ℕ → ℝ),
      StrictMono ψ ∧ Tendsto ε atTop (𝓝 0) ∧
      ∀ n, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), (∀ i, ε n < dist z (Z' n i)) →
        v (ψ n) z ∈ (M (ψ n)).split.target ∧ (z.1, (M (ψ n)).torusPoint (v (ψ n) z)) ∈ O := by
  obtain ⟨c, hc, hpos⟩ := exists_forall_le_im hP hstr
  have hOpen : ∀ (n : ℕ), IsOpen {z : ℝ × ℝ | ∀ i, δ' n < dist z (Z n i)} := fun n => by
    rw [ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_id.dist
      continuous_const)
  have hsub : ∀ n, ∀ z ∉ ⋃ i, ball (Z n i) (δ n), ∀ i, δ' n < dist z (Z n i) := fun n z hz i =>
    (hδ' n).trans_le (not_lt.1 fun hlt => hz (mem_iUnion.2 ⟨i, hlt⟩))
  have hA : ∀ n, ∫⁻ z in Ioo (0 : ℝ) 1 ×ˢ univ \ ⋃ i, closedBall (Z n i) (δ n), ENNReal.ofReal
      (‖fderiv ℝ (torusEmbedding ∘ fun z => (M n).torusPoint (v n z)) z‖ ^ 2) ≤
        ENNReal.ofReal (4 * K / c * (K * B)) := fun n => by
    refine (hv n).lintegral_le (by positivity)
      (isClosed_iUnion_of_finite fun i => isClosed_closedBall).isOpen_compl fun w hw hwO hn => ?_
    exact ((M n).sq_norm_torusPoint_le hw ((hv n).isStripSolution) (mem_univ _)
      (hZ n _ ⟨by simpa using Ioo_subset_Icc_self hw, mem_univ _⟩ (hsub n _ fun h => hwO
        (iUnion_mono (fun i => ball_subset_closedBall) h))) hn hc (hpos (i n))).1
  obtain ⟨hqr, ψ, m, Z', ε, hψ, hε, H⟩ := hO.exists_squares (continuous_induced_rng.1 hP)
    (fun i => (hstr i).isAlmostComplexPath) (Z := Z) hδ (r := i)
    (D := fun n => {z | ∀ i, δ' n < dist z (Z n i)}) (v := fun n z => (M n).torusPoint (v n z))
    (fun n z hz => hsub n z hz.2) (fun n => (M n).isStripSolution_torusPoint (hv n).notMem_zero
      (hv n).notMem_one ((hv n).isStripSolution.mono (hOpen n) (subset_univ _))
      fun z hz => hZ n z hz.2 hz.1) hA (hv 0).mem_bot (hv 0).mem_top
    (fun n => (hv n).tendsto_parts.2.1) fun n => (hv n).tendsto_parts.2.2
  exact ⟨hqr, ψ, m, Z', ε, hψ, hε, fun n z hz hfar => ⟨hZ _ z hz fun i =>
    (hδ' _).trans ((H n z hz hfar).1 i), (H n z hz hfar).2⟩⟩

/-- **The squares of a sequence of strips** on short necks whose bands shrink. -/
theorem exists_strip_squares {d : ℕ} (hd : ∀ n, (D n).d = d) (hb : Tendsto b atTop (𝓝 0)) :
    Relation.ReflTransGen R q r ∧ ∃ (ψ : ℕ → ℕ) (m : ℕ) (Z : ℕ → Fin m → ℝ × ℝ) (ε : ℕ → ℝ),
      StrictMono ψ ∧ Tendsto ε atTop (𝓝 0) ∧
      ∀ n, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), (∀ i, ε n < dist z (Z n i)) →
        v (ψ n) z ∈ (M (ψ n)).split.target ∧ (z.1, (M (ψ n)).torusPoint (v (ψ n) z)) ∈ O := by
  choose b₀ hb₀ hsq using fun j : ℕ => exists_split_squares d k
    (ε := 1 / ((j : ℝ) + 1) / 2) (by positivity)
  obtain ⟨φ, hφ, hφb⟩ := extraction_forall_of_eventually fun j =>
    hb.eventually_lt_const (hb₀ j)
  choose Z hZ using fun j => hsq j (hv (φ j)) (hd _) (hφb j)
  obtain ⟨hqr, ψ, m, Z', ε, hψ, hε, H⟩ := exists_torusPoint_squares hP hstr hO (fun j => hv (φ j))
    tendsto_one_div_add_atTop_nhds_zero_nat (fun j => half_lt_self (by positivity)) hZ
  exact ⟨hqr, φ ∘ ψ, m, Z', ε, hφ.comp hψ, hε, H⟩

end Confined

/-- **The squares for the coordinate circles**, off which the paths are products of the given
ones. -/
theorem exists_crossing_squares (hv : ∀ n, IsNeckStrip (M n) torusLower torusUpper (x n) (y n)
      (AngleTorus.mk 1 1) (AngleTorus.mk 1 1) k B (v n)) (hU : U ∈ 𝓝 (AngleTorus.mk 1 1)) {d : ℕ}
    (hd : ∀ n, (D n).d = d) (hb : Tendsto b atTop (𝓝 0)) :
    ∃ (ψ : ℕ → ℕ) (m : ℕ) (Z : ℕ → Fin m → ℝ × ℝ) (ε : ℕ → ℝ),
      StrictMono ψ ∧ Tendsto ε atTop (𝓝 0) ∧
      ∀ n, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), (∀ i, ε n < dist z (Z n i)) →
        v (ψ n) z ∈ (M (ψ n)).split.target ∧ (M (ψ n)).IsProductAt (J (ψ n)) z.1 (v (ψ n) z) := by
  have hpos : ∀ i, ∀ s ∈ Ioo (0 : ℝ) 1, ∀ (y : AngleTorus) (u : ℂ), u ≠ 0 →
      0 < u.re * Complex.im (P i y u) - u.im * Complex.re (P i y u) := fun i s _ y u hu => by
    have h1 := (hstr i).pos y u hu
    rw [Complex.mul_im, Complex.conj_re, Complex.conj_im] at h1
    linarith
  obtain ⟨-, ψ, m, Z, ε, hψ, hε, H⟩ := exists_strip_squares hP hstr
    (hasConfinedStrips_coordinateCircles (continuous_induced_rng.1 hP)
      (fun i => (hstr i).isAlmostComplexPath) hpos (inter_mem hU
        ((newMap (M 0).small).open_source.mem_nhds
          ((M 0).mem_newMap_source (mk_notMem_torusCoord_source 1).1)))) hv hd hb
  refine ⟨ψ, m, Z, ε, hψ, hε, fun n z hz hfar => ?_⟩
  obtain ⟨h1, -, h2⟩ := H n z hz hfar
  obtain ⟨h3, h4⟩ := interior_subset h2
  refine ⟨h1, ((M (ψ n)).exists_isProductAt hz.1 h1).2 ⟨h3, ?_⟩⟩
  rwa [newMap_source _ (M 0).shrunk.target, ← newMap_source _ (M (ψ n)).shrunk.target] at h4

end FurtherProofs.FloerNaturality
