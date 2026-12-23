/-
Triangles of a family whose coordinates are moved deeper and deeper, as a sequence for compactness.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.AsymptoticEnds.Assembly
import Canon.Lemmas.FurtherProofs.FloerNaturality.CyclicSymmetry.TurnedStructures
import Canon.Lemmas.FurtherProofs.FloerNaturality.CyclicSymmetry.TurnedTriangles

/-!
# Sequences of triangles of families with moved coordinates

Let the coordinates of a family over the triangle be moved deeper and deeper in its ends.  Triangles
of the changed families with bounded multiplicities satisfy the hypotheses of compactness: the
families equal the given one on exhausting parts, and at each vertex they tend to its path.

## Main results

* `FurtherProofs.FloerNaturality.eventually_moveEnds_eq_self`: the exhausting parts.
* `FurtherProofs.FloerNaturality.isExhaustingSequence_moveEnds`: the triangles.
* `FurtherProofs.FloerNaturality.hasAsymptotics_moveEnds`: the three vertices.
-/

open Complex Filter Set Metric FloerAnalysis HeegaardFloer
open scoped Manifold Topology ContDiff ENNReal NNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

/-- On compact sets of the triangle without vertices nothing is changed when the coordinates are
moved only deep in the ends. -/
theorem eventually_moveEnds_eq_self {α : Type*} {P : Fin 3 → ℝ → α} {K : ℂ → α} {C : Set ℂ}
    (hC : C ⊆ puncturedTriangle) (hCc : IsCompact C) :
    ∀ᶠ T : ℝ in atTop, ∀ z ∈ C, moveEnds T P K z = K z := by
  have hbdd : ∃ B : ℝ, ∀ z ∈ C, ∀ k, vertexDepth k z ≤ B := by
    refine hCc.induction_on (p := fun s => ∃ B : ℝ, ∀ z ∈ s, ∀ k, vertexDepth k z ≤ B)
      ⟨0, fun z hz => hz.elim⟩ (fun s t hst ⟨B, hB⟩ => ⟨B, fun z hz => hB z (hst hz)⟩)
      (fun s t ⟨B, hB⟩ ⟨B', hB'⟩ => ⟨max B B', fun z hz k => hz.elim
        (fun h => (hB z h k).trans (le_max_left _ _))
        fun h => (hB' z h k).trans (le_max_right _ _)⟩) fun z hz => ?_
    set R : ℝ := ∑ k, |vertexDepth k z|
    have hR : ∀ k, vertexDepth k z ≤ R := fun k => (le_abs_self _).trans
      (Finset.single_le_sum (f := fun k => |vertexDepth k z|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ k))
    exact ⟨_, nhdsWithin_mono z hC (eventually_all.2 fun k => eventually_vertexDepth_le (hC hz)
      (Finset.sum_nonneg fun _ _ => abs_nonneg _) (lt_add_one R) (hR k)), R + 1, fun _ h => h⟩
  obtain ⟨B, hB⟩ := hbdd
  filter_upwards [eventually_ge_atTop B] with T hT z hz
  exact moveEnds_eq_self fun k => (hB z hz k).trans hT

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D)

/-- **One vertex.**  Let families converge uniformly to one that at a vertex is a path, and let them
be there this path with moved abscissas.  Then they tend to the path at the vertex, and solutions
have bounded derivatives where they carry little energy. -/
theorem hasAsymptotics_of_chartAbscissa {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] {e : SymmetricProductSpace D.Surface D.d → W} {a b : Fin N}
    (hne : a ≠ b) (he : IsStripTarget (E := Fin D.d → ℂ) (torus (range ∘ D.curve b))
      (torus (range ∘ D.curve a)) e)
    {P : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hP : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric P)
    {F : ℕ → EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    {K : EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hF : FurtherTheory.FloerNaturality.ComeTogether (atTop ×ˢ 𝓟 puncturedTriangle)
      (fun q => F q.1 q.2) fun q => K q.2)
    {r : ℂ} {σ R : ℝ} {T : ℕ → ℝ} (hT : ∀ n, 1 ≤ T n) (k : Fin 3) (lower : Bool)
    (hFP : ∀ n, ∀ p : ℝ × ℝ, p.1 ∈ Icc (0 : ℝ) 1 → R < σ * p.2 →
      F n (discChart r (p.1 + p.2 * I)) = P (chartAbscissa (T n) k lower p))
    (hKP : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t : ℝ, R < σ * t →
      discChart r (s + t * I) ∈ puncturedTriangle ∧ K (discChart r (s + t * I)) = P s)
    {u : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)} {O : Set (ℝ × ℝ)}
    (hO : {p : ℝ × ℝ | R < σ * p.2} ⊆ O)
    (hu : ∀ n, IsStripSolution (torus (range ∘ D.curve b)) (torus (range ∘ D.curve a))
      (fun p => F n (discChart r (p.1 + p.2 * I))) O (cornerForm r (diskExtension (u n)))) :
    HasAsymptotics Δ e a b r σ F u (fun (_ : Unit) z => P z.1) := by
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  refine ⟨?_, (Δ.pairData a b hne).toNearlySymmetricData.isStructureFamily_const hP Unit,
    fun _ z hz p hp w => hP.2.1 z.1 hz.1 p hp w,
    (tendstoPath_of_comeTogether hP.1 hF hKP).hasTranslateLimits⟩
  obtain ⟨q, hq, h⟩ := exists_quantum_deriv_bound_on he
    (isStructureFamily_chartAbscissa Δ hP hT k lower b a)
  refine ⟨R, q, hq, fun m s hs => (h m s hs).imp fun C hC n z hz => hC n _ _ ?_ z hz⟩
  exact ((hu n).mono (isOpen_lt continuous_const (continuous_const.mul continuous_snd))
    hO).congr_structure fun p hp => (hFP n p (Ioo_subset_Icc_self hp.2.1) hp.1).symm

variable {i j l : Fin N}
  (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
  {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  (hab : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jab)
  (hbc : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jbc)
  (hac : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jac)
  {K : EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)} {R : ℝ}
  (hK : IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
    Δ.marked Δ.nearDiagonal Δ.metric Jab Jbc Jac R K) (hR : 1 ≤ R)
  {T : ℕ → ℝ} (hT : ∀ n, R < T n) (hlim : Tendsto T atTop atTop)
  {x : D.Generator i j} {y : D.Generator j l} {v : D.Generator i l} {ψ : ℕ → D.TriClass x y v}
  {u : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
  (hu : ∀ n, u n ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ)
    (moveEnds (T n) (vertexPaths Jab Jbc Jac) K) (ψ n))

include hij hjl hil hab hbc hac hK hR hT hlim hu

/-- **The triangles** of bounded multiplicities are an exhausting sequence. -/
theorem isExhaustingSequence_moveEnds {M : ℕ}
    (hM : ∀ n, ∀ z ∈ Δ.marked, ∀ m, IsTriangleMultiplicity z (ψ n) m → m ≤ (M : ℤ)) :
    IsExhaustingSequence Δ K (fun n => moveEnds (T n) (vertexPaths Jab Jbc Jac) K) ψ u where
  sq n z hz := (isNearlySymmetric_moveEnds Δ hK hR (hT n).le
    (mem_puncturedTriangle_of_mem_ball hz)).1.1 0 (left_mem_Icc.2 zero_le_one)
  exhausts C hC hCc := hlim.eventually (eventually_moveEnds_eq_self hC hCc)
  mem := hu
  smooth n := by
    obtain ⟨_, e, he⟩ := Δ.exists_isStripTarget
    exact (exists_isPieceTriangle_moveEnds Δ hij hjl hil hab hbc hac hK hR (he l j hjl.symm) (hT n)
      (hu n)).1
  energy_le := by
    have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
      SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
    obtain ⟨G⟩ := exists_riemannianMetric (M := SymmetricProductSpace D.Surface D.d)
      (E := Fin D.d → ℂ)
    obtain ⟨C, hC⟩ := exists_energy_le_moveEnds Δ hij hjl hil hab hbc hac hK hR G
    exact ⟨G, C * M, fun n => by
      simpa using hC (T n) (hT n) x y v (ψ n) (u n) (hu n) M (hM n)⟩
  tamed := by
    obtain ⟨C, hC, h⟩ := exists_taming_cornerForm_moveEnds Δ hij hjl hil hab hbc hac hK hR
    exact ⟨C, hC, fun n r hr τ z hz => h (T n) (hT n) (hu n) hr τ z hz⟩

omit hu in
/-- **The three vertices.**  Towards the vertices the families tend to the paths there, and the
triangles have bounded derivatives where they carry little energy. -/
theorem hasAsymptotics_moveEnds {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] {e : SymmetricProductSpace D.Surface D.d → W}
    (he : ∀ a b, a ≠ b → IsStripTarget (E := Fin D.d → ℂ) (torus (range ∘ D.curve b))
      (torus (range ∘ D.curve a)) e)
    (H : IsExhaustingSequence Δ K (fun n => moveEnds (T n) (vertexPaths Jab Jbc Jac) K) ψ u) :
    HasAsymptotics Δ e i j 1 (-1) (fun n => moveEnds (T n) (vertexPaths Jab Jbc Jac) K) u
        (fun (_ : Unit) z => Jab z.1) ∧
      HasAsymptotics Δ e j l (-I) (-1) (fun n => moveEnds (T n) (vertexPaths Jab Jbc Jac) K) u
        (fun (_ : Unit) z => Jbc z.1) ∧
      HasAsymptotics Δ e i l 1 1 (fun n => moveEnds (T n) (vertexPaths Jab Jbc Jac) K) u
        (fun (_ : Unit) z => Jac z.1) := by
  have hR0 : (0 : ℝ) ≤ R := zero_le_one.trans hR
  have hends := eq_vertexPaths hR0 hK.2.2.1 hK.2.2.2.1 hK.2.2.2.2
  have hP : ∀ k, IsAlmostComplexPath 𝓘(ℝ, Fin D.d → ℂ) (vertexPaths Jab Jbc Jac k) := fun k => by
    fin_cases k
    exacts [hab.1, hbc.1, (isNearlySymmetricPathFor_reverse Δ hac).1]
  let F := fun n => moveEnds (T n) (vertexPaths Jab Jbc Jac) K
  have hcome : FurtherTheory.FloerNaturality.ComeTogether (atTop ×ˢ 𝓟 puncturedTriangle)
      (fun q => F q.1 q.2) fun q => K q.2 := comeTogether_moveEnds hR hP hends hlim
  have hT1 : ∀ n, 1 ≤ T n := fun n => hR.trans (hT n).le
  have hsol := fun n => H.isStripSolution n
  have hch := fun n (p : ℝ × ℝ) hp => moveEnds_discChart hR (hT n).le hends (p := p) hp
  have hpath := fun (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (t : ℝ) =>
    MultiAnalyticData.eq_path_of_mem_ends Δ hK (z := (s, t)) ⟨hs, mem_univ _⟩
  have hmem : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t : ℝ, t ≠ 0 → discChart 1 (s + t * I) ∈ puncturedTriangle :=
    fun s hs t ht => by
      have hre : ((s : ℂ) + t * I).re ∈ Icc (0 : ℝ) 1 := by simpa using hs
      refine ⟨mem_closedBall_zero_iff.2 (norm_discChart_le norm_one hre), ?_⟩
      rw [discChart, one_mul]
      exact stripMap_notMem_vertices hre fun h => ht (by simpa using congrArg Complex.im h)
  have hmem' : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t : ℝ, t < 0 →
      discChart (-I) (s + t * I) ∈ puncturedTriangle := fun s hs t ht => by
    have hre : ((s : ℂ) + t * I).re ∈ Icc (0 : ℝ) 1 := by simpa using hs
    exact ⟨mem_closedBall_zero_iff.2 (norm_discChart_le (by simp) hre),
      discChart_notMem_vertices hre (by simpa using ht)⟩
  exact ⟨hasAsymptotics_of_chartAbscissa Δ hij (he i j hij) hab (F := F) hcome hT1 0 true
      (fun n p hp h => (hch n p hp).1 (by linarith))
      (fun s hs t ht => ⟨hmem s hs t (by linarith), (hpath s hs t).1 (by linarith) (by linarith)⟩)
      (fun p (hp : R < -1 * p.2) => Or.inr (by linarith)) fun n => (hsol n).2.1,
    hasAsymptotics_of_chartAbscissa Δ hjl (he j l hjl) hbc (F := F) hcome hT1 1 true
      (fun n p hp h => (hch n p hp).2.1 (by linarith))
      (fun s hs t ht => ⟨hmem' s hs t (by linarith),
        (hpath s hs t).2.1 (by linarith) (by linarith)⟩)
      (fun p (hp : R < -1 * p.2) => show p.2 < 0 by linarith) fun n => (hsol n).2.2,
    hasAsymptotics_of_chartAbscissa Δ hil (he i l hil) hac (F := F) hcome hT1 2 false
      (fun n p hp h => (hch n p hp).2.2 (by linarith))
      (fun s hs t ht => ⟨hmem s hs t (by linarith), (hpath s hs t).2.2 (by linarith) (by linarith)⟩)
      (fun p (hp : R < 1 * p.2) => Or.inr (by linarith)) fun n => (hsol n).1⟩

end FurtherProofs.FloerNaturality
