/-
Gluing along a path of families at the three vertices with discs of regular paths.
-/
import Canon.Lemmas.FloerAnalysis.TRI.Proofs.HomotopyVertexGluing

/-!
# Gluing along a path at regular paths

A triangle of one time of a path of families, of index minus one and regular together with the
time, glues at each of its three vertices with a disc of index one of a regular path.  Here the
discs of the path need not be finitely many, as on diagrams that are admissible for one structure
only; for good paths these are `FloerAnalysis.MultiAnalyticData.isPathVertexGluable_third`,
`FloerAnalysis.MultiAnalyticData.isPathVertexGluable_second` and
`FloerAnalysis.MultiAnalyticData.isPathVertexGluable_first`.

## Main results

* `FurtherProofs.FloerNaturality.isPathVertexGluable_third`,
  `FurtherProofs.FloerNaturality.isPathVertexGluable_second`,
  `FurtherProofs.FloerNaturality.isPathVertexGluable_first`: gluing at the three vertices.
-/

open Set Metric Filter MeasureTheory HeegaardFloer FloerAnalysis HeegaardFloer.PathCoefficients
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D) {i j l : Fin N}
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {e : SymmetricProductSpace D.Surface D.d → W} {p : ℝ≥0∞} [Fact (1 ≤ p)]

variable (he : ∀ a b, a ≠ b → IsStripTarget (E := Fin D.d → ℂ) (torus (range ∘ D.curve b))
  (torus (range ∘ D.curve a)) e) (hp : 2 < p) (hp' : p ≠ ⊤)
  (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
  {J : Fin N → Fin N → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  (hJij : Δ.IsRegularPath p i j hij (J i j)) (hJjl : Δ.IsRegularPath p j l hjl (J j l))
  (hJil : Δ.IsRegularPath p i l hil (J i l)) {T : ℝ}
  {H : ℝ → EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  (hH : ∀ τ, IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
    Δ.marked Δ.nearDiagonal Δ.metric (J i j) (J j l) (J i l) T (H τ))
  (hHs : ∀ x₀, ContDiffOn ℝ ∞
    (fun q : ℝ × (ℂ × (Fin D.d → ℂ)) => coefficients (fun _ => H q.1 q.2.1) x₀ (0, q.2.2))
    (univ ×ˢ (puncturedTriangle ×ˢ (extChartAt 𝓘(ℝ, Fin D.d → ℂ) x₀).target)))
  (hfred : HasTriangleFredholm (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
    Δ.marked Δ.nearDiagonal Δ.metric (J i j) (J j l) (J i l) T p)
  (hindex : HasTriangleFredholmIndex (range ∘ D.curve i) (range ∘ D.curve j)
    (range ∘ D.curve l) Δ.marked Δ.nearDiagonal Δ.metric (J i j) (J j l) (J i l) T p)
  {x : D.Generator i j} {y : D.Generator j l} {v : D.Generator i l} {c : D.TriClass x y v}
  (hc : IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) c (-1))
  {τ₀ : ℝ} {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
  (hu : u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) (H τ₀) c)
  (hsurj : ∀ Φ Ψ V W' ρ R, IsTriangleChart (torus (range ∘ D.curve i))
      (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l)) x.1 y.1 v.1 Φ Ψ V W' ρ R →
    ∀ ξ : Punctured.PuncturedSections D.d isSpaced_zero p,
      IsTriangleSection Φ ρ (Punctured.rep ξ) u → Function.Surjective
        (fderiv ℝ (Punctured.puncturedMap (triangleLead Φ H) (triangleZero Φ H)) (τ₀, ξ)))
  {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}

include he hp hp' hij hjl hil hJij hJjl hJil hH hHs hfred hindex hc hu hsurj

/-- **Gluing along a path at `i`.**  A triangle of index minus one regular with the time and a
disc of index one of the path leaving it at the top vertex can be glued. -/
theorem isPathVertexGluable_third {z : D.Generator i l} {φ : D.DiscClass v z}
    (hφ : IsMaslovIndex (range ∘ D.curve i) (range ∘ D.curve l) φ 1)
    (hw : w ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) (J i l) (torus (range ∘ D.curve i))
      (torus (range ∘ D.curve l)) v.1 z.1 φ) :
    letI : MetricSpace (SymmetricProductSpace D.Surface D.d) :=
      (he i j hij).isClosedEmbedding.isEmbedding.comapMetricSpace e
    IsPathVertexGluable (pathModuli H (spliceThird c φ : D.TriClass x y z)) τ₀ 0 u w := by
  obtain ⟨hsm, K, hK, hpc⟩ := Δ.exists_isPieceTriangle_of_mem hij hjl hil hJij.path hJjl.path
    hJil.path (he i l hil) (hH τ₀) hu
  obtain ⟨-, hWw, hqw, hhol⟩ := id hw
  have htop : ∀ q ∈ triangleStrip, T < q.2 → H τ₀ (trianglePoint q) = J i l q.1 :=
      fun q hq hqT => by
    have hre : ((q.1 : ℂ) + q.2 * Complex.I).re ∈ Icc (0 : ℝ) 1 := by simpa using hq.1.1
    have hsc : stripCoordinate (trianglePoint q) = q.1 := by
      simpa [discChart, trianglePoint] using
        stripCoordinate_inv_mul_discChart (r := 1) norm_one hre
    rw [(hH τ₀).2.2.2.2 _ (trianglePoint_mem hq)
      (stripMap_mem_outgoingEnd hre (by simpa using hqT)), hsc]
  exact Δ.isPathVertexGluable_top hij hjl hil (he i l hil) hp hp' hJil.path
    (fun τ => Δ.sq_of_isTriangleFamily (hH τ)) (η := Prod.fst) (T₀ := T) continuousOn_fst
    (fun q hq _ => hq.1.1) htop (fun ε hε => ⟨T, fun q _ _ => by simpa using hε.le⟩)
    (Δ.exists_compact_constant_path hH τ₀)
    (fun _ _ _ _ _ _ _ _ _ h => Δ.exists_isPuncturedCoeff_path hij hjl hH hHs h)
    (fun τ _ _ _ _ _ _ _ _ _ h =>
      (Δ.hasTriangleCoefficients hij hjl _ _ _ T).exists_const h ⟨H τ, hH τ⟩ 0)
    hu hsm hK hpc
    (fun _ _ _ _ _ _ h ξ hξ => Δ.bijective_fderiv_path hij hjl hil hJij.path hJjl.path hJil.path
      hH hHs hp hp' hfred hindex hc hu h hξ (hsurj _ _ _ _ _ _ h ξ hξ))
    hφ hw
    (hJil.regular hJil.path v z w ⟨hWw, hhol⟩
      (GLUA.exists_ne_of_isMaslovIndex (D.isCurveFamily_curve i) (D.isCurveFamily_curve l)
        (D.transverse i l hil) v.2 hφ one_ne_zero hWw hqw))
    fun a ha => Δ.exists_isPieceTriangle_of_mem hij hjl hil hJij.path hJjl.path hJil.path
      (he i l hil) (hH a.1) ha

/-- In a chart family of the tori rotated once the derivative in time and section at the rotated
triangle is bijective. -/
theorem bijective_fderiv_path_rotate
    {Φ : (ℝ × ℝ) × (Fin D.d → ℂ) → SymmetricProductSpace D.Surface D.d}
    {Ψ : (ℝ × ℝ) × SymmetricProductSpace D.Surface D.d → Fin D.d → ℂ}
    {V : Set ((ℝ × ℝ) × (Fin D.d → ℂ))}
    {W' : Set ((ℝ × ℝ) × SymmetricProductSpace D.Surface D.d)} {ρ R : ℝ}
    (h : IsTriangleChart (torus (range ∘ D.curve l)) (torus (range ∘ D.curve i))
      (torus (range ∘ D.curve j)) v.1 x.1 y.1 Φ Ψ V W' ρ R)
    {ξ : Punctured.PuncturedSections D.d isSpaced_zero p}
    (hξ : IsTriangleSection Φ ρ (Punctured.rep ξ) (rotateTriangle u)) :
    Function.Bijective (fderiv ℝ (Punctured.puncturedMap
      (triangleLead Φ fun τ => rotateFamily (H τ))
      (triangleZero Φ fun τ => rotateFamily (H τ))) (τ₀, ξ)) := by
  obtain ⟨hsm, K, hK, hpc⟩ := Δ.exists_isPieceTriangle_of_mem hij hjl hil hJij.path hJjl.path
    hJil.path (he i l hil) (hH τ₀) hu
  obtain ⟨hW, -, husm, heq⟩ := id hu
  obtain ⟨Φ₀, Ψ₀, V₀, W₀, ρ₀, R₀, h₀, ξ₀, hξ₀, -⟩ :=
    Δ.exists_sectionChart_triangle hij hjl hil hJij.path (he i l hil) hp' hW hsm hK hpc
  obtain ⟨_, hab⟩ := Δ.exists_isPuncturedCoeff_path hij hjl hH hHs h₀
  obtain ⟨_, hab'⟩ := Δ.exists_isPuncturedCoeff_rotateFamily (F := fun τ => ⟨H τ, hH τ⟩) hij hjl h
    isOpen_univ hHs
  exact bijective_fderiv_path_rotateTriangle hp hp' h₀ h hab hab'
    (fun τ => Δ.sq_of_isTriangleFamily (hH τ)) husm hξ₀ hξ
    (puncturedMap_eq_zero_of_section h₀ (Δ.sq_of_isTriangleFamily (hH τ₀)) hsm heq hξ₀)
    (Δ.bijective_fderiv_path hij hjl hil hJij.path hJjl.path hJil.path hH hHs hp hp' hfred hindex
      hc hu h₀ hξ₀ (hsurj _ _ _ _ _ _ h₀ ξ₀ hξ₀))

/-- **Gluing along a path at `-1`.**  A triangle of index minus one regular with the time and a
disc of index one of the path that ends at its vertex `-1` can be glued. -/
theorem isPathVertexGluable_second {y₀ : D.Generator j l} {φ : D.DiscClass y₀ y}
    (hφ : IsMaslovIndex (range ∘ D.curve j) (range ∘ D.curve l) φ 1)
    (hw : w ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) (J j l) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) y₀.1 y.1 φ) :
    letI : MetricSpace (SymmetricProductSpace D.Surface D.d) :=
      (he i j hij).isClosedEmbedding.isEmbedding.comapMetricSpace e
    IsPathVertexGluable (pathModuli H (spliceSecond φ c : D.TriClass x y₀ v)) τ₀ 1 u
      (Duality.halfTurn w) := by
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  let : MetricSpace (SymmetricProductSpace D.Surface D.d) :=
    (he i j hij).isClosedEmbedding.isEmbedding.comapMetricSpace e
  have hsq := fun τ => Δ.sq_of_isTriangleFamily (hH τ)
  have hsq' : ∀ τ, ∀ z ∈ ball (0 : ℂ) 1, ∀ (q : SymmetricProductSpace D.Surface D.d)
      (t : TangentSpace 𝓘(ℝ, Fin D.d → ℂ) q),
      rotateFamily (H τ) z q (rotateFamily (H τ) z q t) = -t := fun τ z hz =>
    hsq τ _ (mem_ball_zero_iff.2 (norm_vertexShiftFun_lt (mem_ball_zero_iff.1 hz)))
  have he' := (he i j hij).contMDiff
  obtain ⟨Nc, hNo, hNd, hNc⟩ := D.exists_joinsCloseMaps (i := l) (j := i) (l := j)
  obtain ⟨hrev, hh, hμ', hreg⟩ := Δ.turnedDisc_spec hjl hJjl hφ hw
  obtain ⟨η, T₀, hηc, hηI, hηJ, hηlim⟩ := exists_rotateFamily_abscissa (hH τ₀).2.2.2.1
  obtain ⟨hsm, K, hK, hpc⟩ := Δ.exists_isPieceTriangle_of_mem hij hjl hil hJij.path hJjl.path
    hJil.path (he i l hil) (hH τ₀) hu
  obtain ⟨K₂, hK₂, hpc₂⟩ := hpc.exists_rotate he' hsm hK
  have hk : rotateClass (spliceSecond φ c) =
      spliceThird (rotateClass c) (Duality.classMap φ) :=
    rotateClass_spliceSecond hNc hNo hNd φ c
  have htop := Δ.isPathVertexGluable_top (i := l) (j := i) (l := j) hil.symm hij hjl.symm
    (he l j hjl.symm) hp hp' hrev (H := fun τ => rotateFamily (H τ)) hsq' hηc hηI hηJ hηlim
    (exists_compact_constant_rotateFamily (Δ.exists_compact_constant_path hH τ₀))
    (fun _ _ _ _ _ _ _ _ _ h =>
      Δ.exists_isPuncturedCoeff_rotateFamily (F := fun τ => ⟨H τ, hH τ⟩) hij hjl h isOpen_univ hHs)
    (fun τ _ _ _ _ _ _ _ _ _ h =>
      Δ.exists_isPuncturedCoeff_rotateFamily (F := fun _ => ⟨H τ, hH τ⟩) hij hjl h isOpen_univ
        fun x₀ => (contDiffOn_coefficients_family (hH τ).1 x₀).comp contDiff_snd.contDiffOn
          fun _ hq => hq.2)
    (v := ⟨y.1, y.2.2, y.2.1⟩) (z := ⟨y₀.1, y₀.2.2, y₀.2.1⟩)
    (rotateTriangle_mem_triangleModuli (hsq τ₀) hu) (contMDiffOn_rotateTriangle hsm) hK₂ hpc₂
    (fun _ _ _ _ _ _ h ξ hξ => bijective_fderiv_path_rotate Δ he hp hp' hij hjl hil hJij hJjl hJil
      hH hHs hfred hindex hc hu hsurj h hξ)
    hμ' hh hreg fun a ha => by
      obtain ⟨τ, b⟩ := a
      obtain ⟨b, rfl⟩ := rotateTriangle.surjective b
      have hb : b ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) (H τ) (spliceSecond φ c) :=
        (rotateTriangle_mem_triangleModuli_iff (hsq τ)).1 (hk.symm ▸ ha)
      obtain ⟨hbs, Kb, hKb, hpb⟩ := Δ.exists_isPieceTriangle_of_mem hij hjl hil hJij.path
        hJjl.path hJil.path (he i l hil) (hH τ) hb
      exact ⟨contMDiffOn_rotateTriangle hbs, hpb.exists_rotate he' hbs hKb⟩
  exact IsPathVertexGluable.of_rotate (k := 0) hsq hk htop

/-- **Gluing along a path at `-i`.**  A triangle of index minus one regular with the time and a
disc of index one of the path that ends at its vertex `-i` can be glued. -/
theorem isPathVertexGluable_first {x₀ : D.Generator i j} {φ : D.DiscClass x₀ x}
    (hφ : IsMaslovIndex (range ∘ D.curve i) (range ∘ D.curve j) φ 1)
    (hw : w ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) (J i j) (torus (range ∘ D.curve i))
      (torus (range ∘ D.curve j)) x₀.1 x.1 φ) :
    letI : MetricSpace (SymmetricProductSpace D.Surface D.d) :=
      (he i j hij).isClosedEmbedding.isEmbedding.comapMetricSpace e
    IsPathVertexGluable (pathModuli H (spliceFirst φ c : D.TriClass x₀ y v)) τ₀ 2 u
      (Duality.halfTurn w) := by
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  let : MetricSpace (SymmetricProductSpace D.Surface D.d) :=
    (he i j hij).isClosedEmbedding.isEmbedding.comapMetricSpace e
  have hsq := fun τ => Δ.sq_of_isTriangleFamily (hH τ)
  have hball : ∀ z ∈ ball (0 : ℂ) 1, vertexShiftFun z ∈ ball (0 : ℂ) 1 := fun z hz =>
    mem_ball_zero_iff.2 (norm_vertexShiftFun_lt (mem_ball_zero_iff.1 hz))
  have hsq' : ∀ τ, ∀ z ∈ ball (0 : ℂ) 1, ∀ (q : SymmetricProductSpace D.Surface D.d)
      (t : TangentSpace 𝓘(ℝ, Fin D.d → ℂ) q),
      rotateFamily (H τ) z q (rotateFamily (H τ) z q t) = -t := fun τ z hz => hsq τ _ (hball z hz)
  have he' := (he i j hij).contMDiff
  obtain ⟨Nc, hNo, hNd, hNc⟩ := D.exists_joinsCloseMaps (i := j) (j := l) (l := i)
  obtain ⟨hrev, hh, hμ', hreg⟩ := Δ.turnedDisc_spec hij hJij hφ hw
  obtain ⟨η, T₀, hηc, hηI, hηJ, hηlim⟩ := exists_rotateFamily_two_abscissa (hH τ₀).2.2.1
  obtain ⟨hsm, K, hK, hpc⟩ := Δ.exists_isPieceTriangle_of_mem hij hjl hil hJij.path hJjl.path
    hJil.path (he i l hil) (hH τ₀) hu
  obtain ⟨K₁, hK₁, hpc₁⟩ := hpc.exists_rotate he' hsm hK
  have hsm₁ := contMDiffOn_rotateTriangle hsm
  obtain ⟨K₂, hK₂, hpc₂⟩ := hpc₁.exists_rotate he' hsm₁ hK₁
  have hu₁ := rotateTriangle_mem_triangleModuli (hsq τ₀) hu
  obtain ⟨hW₁, -, husm₁, heq₁⟩ := id hu₁
  have hk : rotateClass (rotateClass (spliceFirst φ c)) =
      spliceThird (rotateClass (rotateClass c)) (Duality.classMap φ) :=
    rotateClass_rotateClass_spliceFirst hNc hNo hNd φ c
  have htop := Δ.isPathVertexGluable_top (i := j) (j := l) (l := i) hjl hil.symm hij.symm
    (he j i hij.symm) hp hp' hrev (H := fun τ => rotateFamily (rotateFamily (H τ)))
    (fun τ z hz => hsq' τ _ (hball z hz)) hηc hηI hηJ hηlim
    (exists_compact_constant_rotateFamily (H := fun τ => rotateFamily (H τ))
      (exists_compact_constant_rotateFamily (Δ.exists_compact_constant_path hH τ₀)))
    (fun _ _ _ _ _ _ _ _ _ h => Δ.exists_isPuncturedCoeff_rotateFamily_two
      (F := fun τ => ⟨H τ, hH τ⟩) hij hjl h isOpen_univ hHs)
    (fun τ _ _ _ _ _ _ _ _ _ h =>
      Δ.exists_isPuncturedCoeff_rotateFamily_two (F := fun _ => ⟨H τ, hH τ⟩) hij hjl h isOpen_univ
        fun x₀ => (contDiffOn_coefficients_family (hH τ).1 x₀).comp contDiff_snd.contDiffOn
          fun _ hq => hq.2)
    (v := ⟨x.1, x.2.2, x.2.1⟩) (z := ⟨x₀.1, x₀.2.2, x₀.2.1⟩)
    (rotateTriangle_mem_triangleModuli (hsq' τ₀) hu₁)
    (contMDiffOn_rotateTriangle hsm₁) hK₂ hpc₂
    (fun _ _ _ _ _ _ h ξ hξ => by
      obtain ⟨Φ₁, Ψ₁, V₁, W₁, ρ₁, R₁, h₁, ξ₁, hξ₁, -⟩ :=
        Δ.exists_sectionChart_triangle (i := l) (j := i) (l := j) hil.symm hij hjl.symm hJij.path
          (he l j hjl.symm) hp' hW₁ hsm₁ hK₁ hpc₁
      obtain ⟨_, hab⟩ := Δ.exists_isPuncturedCoeff_rotateFamily (F := fun τ => ⟨H τ, hH τ⟩) hij
        hjl h₁ isOpen_univ hHs
      obtain ⟨_, hab'⟩ := Δ.exists_isPuncturedCoeff_rotateFamily_two
        (F := fun τ => ⟨H τ, hH τ⟩) hij hjl h isOpen_univ hHs
      exact bijective_fderiv_path_rotateTriangle hp hp' h₁ h hab hab' hsq' husm₁ hξ₁ hξ
        (puncturedMap_eq_zero_of_section h₁ (hsq' τ₀) hsm₁ heq₁ hξ₁)
        (bijective_fderiv_path_rotate Δ he hp hp' hij hjl hil hJij hJjl hJil hH hHs hfred hindex
          hc hu hsurj h₁ hξ₁))
    hμ' hh hreg fun a ha => by
      obtain ⟨τ, b⟩ := a
      obtain ⟨b, rfl⟩ := rotateTriangle.surjective b
      obtain ⟨b, rfl⟩ := rotateTriangle.surjective b
      have hb : b ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) (H τ) (spliceFirst φ c) :=
        (rotateTriangle_mem_triangleModuli_iff (hsq τ)).1
          ((rotateTriangle_mem_triangleModuli_iff (hsq' τ)).1 (hk.symm ▸ ha))
      obtain ⟨hbs, Kb, hKb, hpb⟩ := Δ.exists_isPieceTriangle_of_mem hij hjl hil hJij.path
        hJjl.path hJil.path (he i l hil) (hH τ) hb
      obtain ⟨Kc, hKc, hpb'⟩ := hpb.exists_rotate he' hbs hKb
      exact ⟨contMDiffOn_rotateTriangle (contMDiffOn_rotateTriangle hbs),
        hpb'.exists_rotate he' (contMDiffOn_rotateTriangle hbs) hKc⟩
  exact IsPathVertexGluable.of_rotate (k := 1) hsq rfl
    (IsPathVertexGluable.of_rotate (k := 0) hsq' hk htop)

end FurtherProofs.FloerNaturality
