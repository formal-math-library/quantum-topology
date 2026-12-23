/-
Families over the triangle that are regular in the classes of small multiplicity.
-/
import Canon.Lemmas.FurtherTheory.TriangleLevels.Proofs.AntichainEnds
import Canon.Lemmas.FurtherProofs.FloerNaturality.Proofs.LowClasses

/-!
# Regularity up to a multiplicity

Let the triangles of a family that have index at most zero and multiplicity at most `b` at the
basepoints be regular.  Then those classes have index at least zero, in index zero their triangles
are isolated, and those of each multiplicity up to `b` are finitely many between corners with an
antichain of domains.

## Main results

* `FurtherProofs.FloerNaturality.IsRegularUpTo.index_nonneg`: no triangles of negative index.
* `FurtherProofs.FloerNaturality.IsRegularUpTo.discreteTopology`: isolated triangles.
* `FurtherProofs.FloerNaturality.IsRegularUpTo.finite_levelTriangle`: finitely many triangles.
-/

open Filter Set Metric HeegaardFloer FloerAnalysis FurtherTheory.TriangleLevels
open scoped Manifold ContDiff Topology NNReal ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {N : ℕ} {D : MultiDiagram N} {i j l : Fin N} {p : ℝ≥0∞} [Fact (1 ≤ p)]

variable (Δ : MultiAnalyticData D) (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
  {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  (hab : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jab)
  (hbc : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jbc)
  (hac : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jac)
  {T : ℝ} {K : D.FamilyOn}
  (hK : IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
    Δ.marked Δ.nearDiagonal Δ.metric Jab Jbc Jac T K)
  (hp : 2 < p) (hp' : p ≠ ⊤) {b : ℤ} (hreg : IsRegularUpTo p i j l b K)
  {x : D.Generator i j} {y : D.Generator j l} {v : D.Generator i l} {k : D.TriClass x y v}

include hij hjl hil hab hbc hac hK hp hp' hreg

/-- **No triangles of negative index** up to the multiplicity `b`. -/
theorem IsRegularUpTo.index_nonneg (hne : (triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K k).Nonempty)
    (hk : MultiplicityLE b k) {μ : ℤ}
    (hμ : IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) k μ) :
    0 ≤ μ := by
  by_contra hneg
  obtain ⟨u, hu⟩ := hne
  obtain ⟨Φ, Ψ, V₀, W₀, ρ, R, h, ξ, hξ, -, hsurj⟩ := hreg x y v k μ hμ (by omega) hk u hu
  have hsm := Δ.isSmoothTriangle_of_mem (J := ⟨K, hK⟩) hij hjl hil hab hbc hac hu
  obtain ⟨hW, hk', -⟩ := id hu
  subst hk'
  have := Δ.hasTriangleFredholmIndex hij hjl hil hab hbc hac hp hp' T ⟨K, hK⟩ x.1 y.1 v.1 u hsm hW
    μ hμ Φ Ψ V₀ W₀ ρ R h ξ hξ
  exact hneg (this ▸ index_nonneg_of_surjective hsurj)

/-- **Isolated triangles** in index zero up to the multiplicity `b`. -/
theorem IsRegularUpTo.discreteTopology (hk : MultiplicityLE b k)
    (h0 : IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) k 0) :
    DiscreteTopology (triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K k) := by
  refine discreteTopology_iff_isOpen_singleton.2 fun m => ?_
  obtain ⟨u, hu⟩ := m
  obtain ⟨q, e, he⟩ := Δ.exists_isStripTarget
  have hcoef := Δ.hasTriangleCoefficients hij hjl Jab Jbc Jac T
  have hfred := Δ.hasTriangleFredholm hij hjl hil hab hbc hac hp hp' T
  obtain ⟨Φ, Ψ, V₀, W₀, ρ, R, h, ξ, hξ, -, hsurj⟩ := hreg x y v k 0 h0 le_rfl hk u hu
  have hsm := Δ.isSmoothTriangle_of_mem (J := ⟨K, hK⟩) hij hjl hil hab hbc hac hu
  have hvert := hu.1.vertices_mem
  have hnear := fun w (hw : w ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K k) η hη O (hO : O ∈ 𝓝 η) =>
    Δ.eventually_exists_section (J := ⟨K, hK⟩) hij hjl hil hab hbc hac he hp hp' hcoef hfred h hw
      hη hO
  let : MetricSpace (SymmetricProductSpace D.Surface D.d) :=
    (he j i hij.symm).isClosedEmbedding.isEmbedding.comapMetricSpace e
  obtain ⟨R', hco⟩ := hcoef.exists_const h ⟨K, hK⟩ 0
  obtain ⟨Nc, hNo, hNd, hNc⟩ := D.exists_joinsCloseMaps (i := i) (j := j) (l := l)
  have hsq := Δ.sq_of_isTriangleFamily hK
  obtain ⟨c, hc⟩ := exists_chart_triangleModuli (n := 0) hp hp' h hco hNc hNo hNd ⟨u, hu⟩ hξ
    (fun w hw η hη => by
      obtain ⟨-, hwsm, hweq⟩ := Δ.isSmoothTriangle_of_mem (J := ⟨K, hK⟩) hij hjl hil hab hbc hac hw
      exact puncturedMap_eq_zero_of_section h hsq hwsm hweq hη)
    (by
      filter_upwards [(Punctured.isOpen_puncturedDomain hp hp' isOpen_univ ρ).mem_nhds
        (mem_puncturedDomain_of_isTriangleSection h.radius_pos
          (mem_univ (0 : EuclideanSpace ℝ (Fin 0))) hξ) |>
            (Continuous.prodMk_right _).continuousAt] with η hη h0
      obtain ⟨-, r, hr, hle⟩ := hη
      exact exists_triangle_of_zero hp hp' h hco hsq hvert.1 hvert.2.1 hvert.2.2 ⟨r, hr, hle⟩ h0)
    hnear hsurj (hfred ⟨K, hK⟩ x.1 y.1 v.1 u hsm Φ Ψ V₀ W₀ ρ R h ξ hξ) (by
      obtain ⟨hW, hk', -⟩ := id hu
      subst hk'
      exact_mod_cast Δ.hasTriangleFredholmIndex hij hjl hil hab hbc hac hp hp' T ⟨K, hK⟩ x.1 y.1 v.1
        u hsm hW 0 h0 Φ Ψ V₀ W₀ ρ R h ξ hξ)
  have : c.source = {⟨u, hu⟩} := eq_singleton_iff_unique_mem.2
    ⟨hc, fun _ hm' => c.injOn hm' hc (Subsingleton.elim _ _)⟩
  exact this ▸ c.open_source

omit hab hbc hac hK hreg

variable {J : Fin N → Fin N → D.PathOn} (hJij : Δ.IsRegularPath p i j hij (J i j))
  (hJjl : Δ.IsRegularPath p j l hjl (J j l)) (hJil : Δ.IsRegularPath p i l hil (J i l))

include hJij hJjl hJil

/-- **Finitely many triangles of each multiplicity** up to the bound, between corners with an
antichain of triangle domains. -/
theorem IsRegularUpTo.finite_levelTriangle [Subsingleton (Fin D.k)] (m : Fin D.k)
    (hK : IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
      Δ.marked Δ.nearDiagonal Δ.metric (J i j) (J j l) (J i l) T K) {b₀ : ℕ}
    (hreg : IsRegularUpTo p i j l (b₀ : ℤ) K) (hanti : HasTriangleAntichain ∅ x y v) {n : ℤ}
    (hn : n ≤ b₀) :
    Finite (MinusTriangle.LevelTriangle (D.curve i) (D.curve j) (D.curve l) (D.w m) K x y v n) := by
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  obtain ⟨G⟩ := exists_riemannianMetric (M := SymmetricProductSpace D.Surface D.d)
    (E := Fin D.d → ℂ)
  obtain ⟨q, e, he⟩ := Δ.exists_isStripTarget
  by_contra hinf
  rw [not_finite_iff_infinite] at hinf
  let f := Infinite.natEmbedding
    (MinusTriangle.LevelTriangle (D.curve i) (D.curve j) (D.curve l) (D.w m) K x y v n)
  have hle : ∀ ψ : D.TriClass x y v, IsTriangleMultiplicity (D.w m) ψ n → MultiplicityLE b₀ ψ :=
    fun ψ hψ m' k hk => by
      obtain rfl := Subsingleton.elim m' m
      exact ((existsUnique_isTriangleMultiplicity (D.w_notMem_circle' _ i)
        (D.w_notMem_circle' _ j) (D.w_notMem_circle' _ l) ψ).unique hk hψ).trans_le hn
  obtain ⟨M, hM⟩ := exists_multiplicity_bound_of_antichain Δ hij hjl hil hanti 0 fun _ => n
  obtain ⟨C, hC⟩ := Δ.exists_energy_le_triangle G hJij.path hJjl.path hJil.path hK
  obtain ⟨φ, c, U, hU, hφ, hev, hlim⟩ := exists_subseq_tendsto_of_index_le Δ hij hjl hil hJij.path
    hJjl.path hJil.path (K := fun _ => K) (fun _ => hK) hK tendsto_const_nhds he
    (hJij.hasPositiveIndex hp hp') (hJjl.hasPositiveIndex hp hp') (hJil.hasPositiveIndex hp hp')
    (μ₀ := 0) (b₀ := b₀) (fun x y v ψ μ hne hψ hμ => hreg.index_nonneg Δ hij hjl hil hJij.path
      hJjl.path hJil.path hK hp hp' hne hψ hμ) m G (ψ := fun n => (f n).1.1.1)
    (u := fun n => (f n).1.2.1) (fun n => (f n).1.2.2) (fun n => ⟨0, le_rfl, (f n).1.1.2⟩)
    (fun n => hle _ (f n).2) (A := C * M) fun a => by
      rw [ENNReal.coe_mul, ENNReal.coe_natCast]
      exact hC x y v _ _ (f a).1.2.2 (Δ.triangle_energy_ne_top G hij hjl hil hJij.path hJjl.path
        hJil.path hK (f a).1.2.2) M (hM _ (f a).1.1.2 (fun m' => Subsingleton.elim m m' ▸ (f a).2)
          fun z hz k hk' => (Δ.multiplicity_nonneg_of_triangle hK (f a).1.2.2
            (Δ.marked_finite_and_off.2 z hz) hk').1)
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 hev
  have hc : IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) c 0 ∧
      MultiplicityLE b₀ c := hn₀ n₀ le_rfl ▸ ⟨(f (φ n₀)).1.1.2, hle _ (f (φ n₀)).2⟩
  have := hreg.discreteTopology Δ hij hjl hil hJij.path hJjl.path hJil.path hK hp hp' hc.2 hc.1
  have hmem : ∀ n, (f (φ (n + n₀))).1.2.1 ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K c := fun n =>
    hn₀ (n + n₀) (Nat.le_add_left _ _) ▸ (f (φ (n + n₀))).1.2.2
  have ht : Tendsto (fun n => (⟨_, hmem n⟩ : triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K c)) atTop
      (𝓝 ⟨U, hU⟩) := tendsto_subtype_rng.2 (hlim.comp (tendsto_add_atTop_nat n₀))
  rw [nhds_discrete] at ht
  obtain ⟨n₁, hn₁⟩ := eventually_atTop.1 (tendsto_pure.1 ht)
  have key : ∀ s s' : MinusTriangle.LevelTriangle (D.curve i) (D.curve j) (D.curve l) (D.w m) K
      x y v n, s.1.2.1 = s'.1.2.1 → s = s' := by
    rintro ⟨⟨⟨ψ, hψ⟩, ⟨u, hu⟩⟩, hs⟩ ⟨⟨⟨ψ', hψ'⟩, ⟨u', hu'⟩⟩, hs'⟩ (rfl : u = u')
    obtain rfl : ψ = ψ' := hu.snd.1.symm.trans hu'.snd.1
    rfl
  exact (hφ (Nat.add_lt_add_right n₁.lt_succ_self n₀)).ne (f.injective (key _ _
    (congrArg Subtype.val ((hn₁ n₁ le_rfl).trans (hn₁ (n₁ + 1) n₁.le_succ).symm))))

end FurtherProofs.FloerNaturality
