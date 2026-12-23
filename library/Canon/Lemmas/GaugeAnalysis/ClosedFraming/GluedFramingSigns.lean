/-
The signs of framings of a path glued far from a switch.
-/
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.ComplexPathFraming
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.GluedFramings
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.ModelFramings
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.GluedRelSign
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.OrbitSign
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.PairSign
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.SignAlgebra

/-!
# Signs of glued framings

Two framings of a path, each put beside the framing of an end, frame the switch operators with the
switch far out.  For data near the path the solutions of the glued borders tend to those of the
path, so in the limit their relative sign is that of the two framings of the path; for two complex
framings it is one.

## Main results

* `FarTopology.InstantonClosed.eventually_relSign_append_of_near`: signs from solutions that tend
  to those of the piece.
* `FarTopology.InstantonClosed.eventually_relSign_early_of_models`: two framings, switch early.
* `FarTopology.InstantonClosed.eventually_relSign_late_of_models`: two complex framings, switch
  late.
-/

open Set Filter Topology UniformSpace InstantonFloer.Closed
open FarTopology.InstantonClosed.Cylinder
open SingularInstanton (Border relSign)
open scoped Manifold ContDiff RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

section Algebra

variable {U T : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup T] [Module ℝ T] {D : U → T}
  {U0 : Submodule ℝ U} {T0 : Submodule ℝ T} {Q0 : Set (U → ℝ)}

/-- A common border may change its side of two borders with levels of equal parities. -/
theorem relSign_append_flip (hD : IsLinearMap ℝ fun u : U0 => D u) {z g g' : Border U T}
    (hm : Even (g.m + g'.m)) (hn : Even (g.n + g'.n))
    (h : (z.append g).IsFraming D U0 T0 Q0) (h' : (z.append g').IsFraming D U0 T0 Q0) :
    relSign D (U0 : Set U) T0 Q0 (g.append z) (g'.append z) =
      relSign D (U0 : Set U) T0 Q0 (z.append g) (z.append g') := by
  obtain ⟨hf, hs⟩ := FloerAnalysis.Orientation.relSign_append_comm hD h (f := g)
  obtain ⟨hf', hs'⟩ := FloerAnalysis.Orientation.relSign_append_comm hD h' (f := g')
  rw [← SingularInstanton.relSign_mul hD hf h hf' (hf.index_eq hD h) (h.index_eq hD hf'),
    ← SingularInstanton.relSign_mul hD h h' hf' (h.index_eq hD h') (h'.index_eq hD hf'),
    SingularInstanton.relSign_comm hD (f := z.append g') (g := g'.append z), hs, hs',
    ← mul_assoc, mul_comm ((-1 : ℤ) ^ _) (relSign _ _ _ _ _ _), mul_assoc, ← pow_add,
    Even.neg_one_pow ?_, mul_one]
  obtain ⟨a, ha⟩ := hm
  obtain ⟨b, hb⟩ := hn
  exact ⟨a * z.m + b * z.n, by linear_combination z.m * ha + z.n * hb⟩

end Algebra

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  [ConnectedSpace M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  {n : ℕ} {d : ℝ} {F : ℝ → OrientedFrame o}

omit [ConnectedSpace M] in
/-- Combinations of the vectors of two borders have readings which vanish far out. -/
theorem exists_readingDatum {g g' : Border (PairPath M) (PairPath M)}
    {Ψ : (Fin g.m → ℝ) →L[ℝ] (ℝ →ᵇ Completion (PairFields e))}
    {Q : (ℝ →ᵇ Completion (PairFields e)) →L[ℝ] (Fin g.n → ℝ)}
    {Ψ' : (Fin g'.m → ℝ) →L[ℝ] (ℝ →ᵇ Completion (PairFields e))}
    {Q' : (ℝ →ᵇ Completion (PairFields e)) →L[ℝ] (Fin g'.n → ℝ)}
    (hr : IsBorderReading e F n d g Ψ Q) (hr' : IsBorderReading e F n d g' Ψ' Q')
    {w : PairPath M} (hw : w ∈ Submodule.span ℝ (range g.ψ ∪ range g'.ψ)) :
    ∃ (u : smoothPaths M) (f : ℝ →ᵇ Completion (PairFields e)), (u : PairPath M) = w ∧
      w ∈ orientationSubmodule e ∧ w ∈ weightedPaths e d d ∧ Tendsto f (cocompact ℝ) (𝓝 0) ∧
      ∀ t, f t = Real.exp (d * t) •
        (solvableOperator_extendedHessianEnd (e := e) isConnection_trivial).embed n
          (pathPairFields e F u t) := by
  rw [Submodule.span_union, Submodule.mem_sup] at hw
  obtain ⟨v, hv, v', hv', rfl⟩ := hw
  obtain ⟨p, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hv
  obtain ⟨p', rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hv'
  have hmem : ∀ {S : Submodule ℝ (PairPath M)}, (∀ j, g.ψ j ∈ S) → (∀ j, g'.ψ j ∈ S) →
      (∑ j, p j • g.ψ j) + ∑ j, p' j • g'.ψ j ∈ S := fun h h' => Submodule.add_mem _
    (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (h j))
    (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (h' j))
  let u : smoothPaths M := ⟨∑ j, p j • g.ψ j, Submodule.sum_mem _ fun j _ =>
    Submodule.smul_mem _ _ (orientationSubmodule_le_smoothPaths (hr.vec_mem j))⟩
  let u' : smoothPaths M := ⟨∑ j, p' j • g'.ψ j, Submodule.sum_mem _ fun j _ =>
    Submodule.smul_mem _ _ (orientationSubmodule_le_smoothPaths (hr'.vec_mem j))⟩
  refine ⟨u + u', Ψ p + Ψ' p', rfl, hmem hr.vec_mem hr'.vec_mem,
    hmem hr.vec_weighted hr'.vec_weighted,
    by simpa only [zero_add, Pi.add_def, BoundedContinuousFunction.coe_add] using
      (hr.tail p).add (hr'.tail p'),
    fun t => ?_⟩
  simp [hr.vec p u rfl, hr'.vec p' u' rfl, smul_add]

/-- An evaluation is a functional of the reading at its time. -/
theorem exists_readingEval (F : ℝ → OrientedFrame o) (hn : 2 ≤ n) (d : ℝ) {q : PairPath M → ℝ}
    (hq : q ∈ evalForms M) :
    ∃ (t : ℝ) (ℓ : Completion (PairFields e) →L[ℝ] ℝ), ∀ u : smoothPaths M,
      q u = ℓ (Real.exp (d * t) •
        (solvableOperator_extendedHessianEnd (e := e) isConnection_trivial).embed n
          (pathPairFields e F u t)) := by
  obtain ⟨t, x, φ, hφ⟩ := exists_evalForms_functional (e := e) hq
  obtain ⟨ℓ, hℓ⟩ := exists_evalFunctional (e := e) hn x
    ((Real.exp (-(d * t)) * (rootDensity e (F t) x)⁻¹) • φ)
  refine ⟨t, ℓ, fun u => ?_⟩
  rw [map_smul, hℓ, hφ u (smoothField e u t) (toPair_smoothField u _)]
  simp [pathPairFields_apply, smul_eq_mul, Real.exp_neg]
  field_simp [(rootDensity_pos e (F t) x).ne']

variable {X : Type*} {l : Filter X} {D : X → PairPath M → PairPath M}
  {D₁ : PairPath M → PairPath M}
  {B : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
  {P Y P' Y' : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] [NormedAddCommGroup P'] [NormedSpace ℝ P'] [NormedAddCommGroup Y']
  [NormedSpace ℝ Y'] {a b : ℕ} {φ : X → Fin a → PairPath M}
  {R : X → PairPath M → Fin b → ℝ} {N : X → Matrix (Fin b) (Fin a) ℝ}

/-- The piece `q` of `z` and then the border of `p` has the coordinates of `p` there and, for the
data `f`, `y`, solutions within `δ` of those of `p` up to the distance `ρ`. -/
structure GluingPiece.IsNearAppend {z g : Border (PairPath M) (PairPath M)}
    {B' : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
    (p : GluingPiece e n d F B g P Y)
    (q : GluingPiece e n d F B' (z.append g) (P' × P) (Y' × Y))
    (f : ℝ →ᵇ Completion (PairFields e)) (y : Y) (δ ρ : ℝ) : Prop where
  /-- The unknowns. -/
  unknowns_eq : ∀ (h : z.m + g.m = (z.append g).m) x, (q.unknowns x).2 =
    p.unknowns fun i => x (Fin.cast h (Fin.natAdd z.m i))
  /-- The equations. -/
  equations_eq : ∀ (h : (z.append g).n = z.n + g.n) y i,
    q.equations (0, y) i = Fin.append 0 (p.equations y) (Fin.cast h i)
  /-- The unknowns of the solutions. -/
  near_unknowns : ‖(q.sol (f, (0, y))).2.2 - (p.sol (f, y)).2‖ ≤ δ
  /-- The solutions. -/
  near : ∀ t, |t| ≤ ρ → ‖(q.sol (f, (0, y))).1 t - (p.sol (f, y)).1 t‖ ≤ δ

/-- **A piece after a common border solves.**  For data of the second border its solutions are
read by the piece, with the second coordinates those of the second border. -/
theorem exists_solve_append {Dx : PairPath M → PairPath M}
    {B' : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
    {z g : Border (PairPath M) (PairPath M)} {p : GluingPiece e n d F B g P Y}
    (q : GluingPiece e n d F B' (z.append g) (P' × P) (Y' × Y))
    (hq : IsReadOperator e F n d Dx B')
    (hqP : ∀ (h : z.m + g.m = (z.append g).m) x, (q.unknowns x).2 =
      p.unknowns fun i => x (Fin.cast h (Fin.natAdd z.m i)))
    (hqY : ∀ (h : (z.append g).n = z.n + g.n) y i,
      q.equations (0, y) i = Fin.append 0 (p.equations y) (Fin.cast h i))
    {w : smoothPaths M} (hw : (w : PairPath M) ∈ orientationSubmodule e)
    (hwd : (w : PairPath M) ∈ weightedPaths e d d) {f : ℝ →ᵇ Completion (PairFields e)}
    (hf : ∀ t, f t = Real.exp (d * t) •
      (solvableOperator_extendedHessianEnd (e := e) isConnection_trivial).embed n
        (pathPairFields e F w t)) (y : Fin g.n → ℝ) (hm : z.m + g.m = (z.append g).m)
    (hk : (z.append g).n = z.n + g.n) :
    ∃ u : smoothPaths M, (u : PairPath M) =
        (Border.solve Dx (orientationSubmodule e : Set (PairPath M)) (z.append g).ψ (z.append g).Q
          (z.append g).M ((w : PairPath M),
            fun i => Fin.append (0 : Fin z.n → ℝ) y (Fin.cast hk i))).1 ∧
      p.unknowns (fun j =>
        (Border.solve Dx (orientationSubmodule e : Set (PairPath M)) (z.append g).ψ (z.append g).Q
          (z.append g).M ((w : PairPath M), fun i => Fin.append (0 : Fin z.n → ℝ) y
            (Fin.cast hk i))).2 (Fin.cast hm (Fin.natAdd z.m j))) =
        (q.sol (f, (0, p.equations.symm y))).2.2 ∧
      ∀ t, (q.sol (f, (0, p.equations.symm y))).1 t = Real.exp (d * t) •
        (solvableOperator_extendedHessianEnd (e := e) isConnection_trivial).embed n
          (pathPairFields e F u t) := by
  obtain ⟨u, -, hu, hut⟩ := q.exists_solve hq w hw hwd hf
    fun i => Fin.append (0 : Fin z.n → ℝ) y (Fin.cast hk i)
  have hy : q.equations.symm (fun i => Fin.append (0 : Fin z.n → ℝ) y (Fin.cast hk i)) =
      (0, p.equations.symm y) := (ContinuousLinearEquiv.symm_apply_eq _).2 (funext fun i => by
    rw [hqY hk, ContinuousLinearEquiv.apply_symm_apply])
  rw [hu]
  rw [hy] at hut ⊢
  refine ⟨u, rfl, ?_, hut⟩
  rw [← hqP hm, ContinuousLinearEquiv.apply_symm_apply]

/-- **Signs from near solutions.**  If pieces of the borders after a common one have, for data
that vanish far out, solutions tending to those of a piece of the second border, the relative sign
of the two borders after the common one is in the end theirs. -/
theorem eventually_relSign_append_of_near (hn : 2 ≤ n)
    (hD : ∀ᶠ x in l, IsLinearMap ℝ fun u : orientationSubmodule e => D x u)
    (hD₁ : IsLinearMap ℝ fun u : orientationSubmodule e => D₁ u)
    {g g' : Border (PairPath M) (PairPath M)}
    {Ψ : (Fin g.m → ℝ) →L[ℝ] (ℝ →ᵇ Completion (PairFields e))}
    {Q : (ℝ →ᵇ Completion (PairFields e)) →L[ℝ] (Fin g.n → ℝ)}
    {Ψ' : (Fin g'.m → ℝ) →L[ℝ] (ℝ →ᵇ Completion (PairFields e))}
    {Q' : (ℝ →ᵇ Completion (PairFields e)) →L[ℝ] (Fin g'.n → ℝ)}
    (hr : IsBorderReading e F n d g Ψ Q) (hr' : IsBorderReading e F n d g' Ψ' Q')
    (hg : g.IsFraming D₁ (orientationSubmodule e) (orientationSubmodule e) (evalForms M))
    (hg' : g'.IsFraming D₁ (orientationSubmodule e) (orientationSubmodule e) (evalForms M))
    (h₁ : IsReadOperator e F n d D₁ B) (p : GluingPiece e n d F B g' P Y)
    (hglue : ∀ᶠ x in l, (Border.append ⟨a, b, φ x, R x, N x⟩ g).IsFraming (D x)
        (orientationSubmodule e) (orientationSubmodule e) (evalForms M) ∧
      (Border.append ⟨a, b, φ x, R x, N x⟩ g').IsFraming (D x) (orientationSubmodule e)
        (orientationSubmodule e) (evalForms M))
    (hnear : ∀ f : ℝ →ᵇ Completion (PairFields e), Tendsto f (cocompact ℝ) (𝓝 0) → ∀ y : Y,
      ∀ δ > (0 : ℝ), ∀ ρ : ℝ, ∀ᶠ x in l, ∃ B', IsReadOperator e F n d (D x) B' ∧
        ∃ q : GluingPiece e n d F B' (Border.append ⟨a, b, φ x, R x, N x⟩ g') (P' × P) (Y' × Y),
          p.IsNearAppend q f y δ ρ) :
    ∀ᶠ x in l, relSign (D x) (orientationSubmodule e : Set (PairPath M))
        (orientationSubmodule e) (evalForms M) (Border.append ⟨a, b, φ x, R x, N x⟩ g)
        (Border.append ⟨a, b, φ x, R x, N x⟩ g') =
      relSign D₁ (orientationSubmodule e : Set (PairPath M)) (orientationSubmodule e)
        (evalForms M) g g' := by
  obtain ⟨m, k, ψ, Qg, Mg⟩ := g
  obtain ⟨m', k', ψ', Qg', Mg'⟩ := g'
  refine eventually_relSign_append hD hD₁ (fun _ => LinearMap.id) (fun _ => id) hg hg'
    (hglue.mono fun x hx => ⟨hx.1, hx.2, fun w hw => hw⟩) fun w hw y => ?_
  intro s u₀
  obtain ⟨v, f, rfl, hvm, hvw, hf0, hf⟩ := exists_readingDatum hr hr' hw
  obtain ⟨v₀, -, hv₀, hv₀t⟩ := p.exists_solve h₁ v hvm hvw hf y
  have hu₀ : u₀ = ((v₀ : PairPath M), p.unknowns.symm (p.sol (f, p.equations.symm y)).2) := hv₀
  have key : ∀ δ > (0 : ℝ), ∀ ρ : ℝ, ∀ᶠ x in l, ∃ u : smoothPaths M, (u : PairPath M) = (s x).1 ∧
      ‖p.unknowns (fun j => (s x).2 (Fin.natAdd a j)) - (p.sol (f, p.equations.symm y)).2‖ ≤ δ ∧
      ∀ t, |t| ≤ ρ → ‖Real.exp (d * t) •
          (solvableOperator_extendedHessianEnd (e := e) isConnection_trivial).embed n
            (pathPairFields e F u t) - (p.sol (f, p.equations.symm y)).1 t‖ ≤ δ := by
    intro δ hδ ρ
    filter_upwards [hnear f hf0 (p.equations.symm y) δ hδ ρ] with x hx
    obtain ⟨B', hB', q, hqP, hqY, h2, h1⟩ := hx
    obtain ⟨u, hu, hup, hut⟩ := exists_solve_append q hB' hqP hqY hvm hvw hf y rfl rfl
    exact ⟨u, hu, le_of_eq_of_le (congrArg (‖· - _‖) hup) h2,
      fun t ht => le_of_eq_of_le (congrArg (‖· - _‖) (hut t).symm) (h1 t ht)⟩
  refine ⟨?_, fun r hr0 => ?_⟩
  · have h : Tendsto (fun x => p.unknowns fun j => (s x).2 (Fin.natAdd a j)) l
        (𝓝 (p.sol (f, p.equations.symm y)).2) := Metric.tendsto_nhds.2 fun ε hε =>
      (key (ε / 2) (half_pos hε) 0).mono fun x ⟨_, _, h, _⟩ => by
        rw [dist_eq_norm]
        exact h.trans_lt (half_lt_self hε)
    have h' := (p.unknowns.symm.continuous.tendsto _).comp h
    simp only [Function.comp_def, ContinuousLinearEquiv.symm_apply_apply] at h'
    rw [hu₀]
    exact h'
  · obtain ⟨t, ℓ, hℓ⟩ := exists_readingEval (e := e) F hn d hr0
    rw [hu₀]
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    have hc : 0 < ε / (‖ℓ‖ + 1) := by positivity
    filter_upwards [key _ hc |t|] with x hx
    obtain ⟨u, hu, -, h⟩ := hx
    show dist (r (s x).1) (r (v₀ : PairPath M)) < ε
    rw [← hu, hℓ u, hℓ v₀, ← hv₀t t, Real.dist_eq, ← map_sub]
    refine lt_of_le_of_lt ((Real.norm_eq_abs _).symm.le.trans
      ((ℓ.le_opNorm _).trans (mul_le_mul_of_nonneg_left (h t le_rfl) ℓ.opNorm_nonneg))) ?_
    rw [mul_div_assoc', div_lt_iff₀ (by positivity), mul_comm ε]
    linarith


section Path

variable {L : ℝ → Pair M → Pair M} {x x' y : Border (PairPath M) (PairPath M)}

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] [ConnectedSpace M] in
/-- The two operators of a locally framed path are linear. -/
theorem isLinearMap_pathOperator_of_locallyFramed (hL : IsLocallyFramed e L) :
    (IsLinearMap ℝ fun u : orientationSubmodule e => pathOperator L (fun _ => 0) u) ∧
      IsLinearMap ℝ fun u : orientationSubmodule e => pathOperator L (fun _ => 1) u := by
  have h0 : ∀ (u : PairPath M) t,
      switchOperator L (0, t) u t = pathOperator L (fun _ => 0) u t := fun u t => by
    simp [switchOperator, pathOperator]
  have h1 : ∀ (u : PairPath M) t,
      switchOperator L (0, t + 1) u t = pathOperator L (fun _ => 1) u t := fun u t => by
    simp [switchOperator, pathOperator]
  refine ⟨⟨fun u v => funext fun t => ?_, fun r u => funext fun t => ?_⟩,
    fun u v => funext fun t => ?_, fun r u => funext fun t => ?_⟩
  · simpa only [Pi.add_apply, h0] using congrFun ((hL (0, t)).1.map_add u v) t
  · simpa only [Pi.smul_apply, h0] using congrFun ((hL (0, t)).1.map_smul r u) t
  · simpa only [Pi.add_apply, h1] using congrFun ((hL (0, t + 1)).1.map_add u v) t
  · simpa only [Pi.smul_apply, h1] using congrFun ((hL (0, t + 1)).1.map_smul r u) t

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] [ConnectedSpace M] in
/-- The complex structure squares to minus one. -/
theorem pairI_pairI_eq (u : Pair M) : pairI (pairI u) = -u := by
  refine Prod.ext ?_ (funext fun a => ?_)
  · simp [pairI]
  · fin_cases a <;> simp [pairI]

/-- Two complex framings of a locally framed path give one orientation. -/
theorem relSign_isPathComplexFraming (hL : IsLocallyFramed e L)
    {c c' : Border (PairPath M) (PairPath M)} (hc : IsPathComplexFraming e L c)
    (hc' : IsPathComplexFraming e L c') :
    relSign (pathOperator L fun _ => 1) (orientationSubmodule e : Set (PairPath M))
      (orientationSubmodule e) (evalForms M) c c' = 1 := by
  obtain ⟨hlin₀, hlin₁⟩ := isLinearMap_pathOperator_of_locallyFramed hL
  refine relSign_eq_one_of_isComplexFraming hlin₁
    (fun u hu => pairI_mem_orientationSubmodule isConnection_trivial hu) (fun u hu => ?_)
    ⟨fun u v => funext fun t => pairI_add _ _, fun r u => funext fun t => pairI_smul r _⟩
    (fun u hu => pairI_mem_orientationSubmodule isConnection_trivial hu)
    (fun u _ => funext fun t => pairI_pairI_eq _) hc hc'
  funext t
  have h : pathOperator L (fun _ => 0) ((-1 : ℝ) • u) t =
      ((-1 : ℝ) • pathOperator L (fun _ => 0) u) t := congrFun (hlin₀.map_smul (-1) ⟨u, hu⟩) t
  simp only [pathOperator, deformedOperator, Pi.smul_apply] at h
  rw [timeDeriv_smul] at h
  simp only [Pi.smul_apply, zero_div, zero_smul, sub_zero, one_smul, zero_sub, add_zero, smul_add,
    add_right_inj, neg_one_smul, neg_neg] at h
  have hneg : L t (-u t) = -L t (u t) := by rw [← h, neg_neg]
  have hJn : ∀ v : Pair M, pairI (-v) = -pairI v := fun v => by
    rw [← neg_one_smul ℝ, pairI_smul, neg_one_smul]
  simp only [pathOperator, deformedOperator, timeDeriv_pairI, pairI_pairI_eq, hneg, one_smul,
    pairI_add, pairI_smul, hJn, sub_eq_add_neg]
  module

omit [MeasurableSpace M] [BorelSpace M] [T2Space M] [ConnectedSpace M] in
/-- Borders glued at the centre of the path and at the switch have the relative signs of those
glued at zero and at the switch relative to the centre. -/
theorem relSign_gluedBorder_translate (p : ℝ × ℝ) :
    relSign (switchOperator L p) (orientationSubmodule e : Set (PairPath M))
        (orientationSubmodule e) (evalForms M) (gluedBorder x y p) (gluedBorder x' y p) =
      relSign (switchOperator L (0, p.2 - p.1)) (orientationSubmodule e : Set (PairPath M))
        (orientationSubmodule e) (evalForms M)
        (x.append (y.transport (shift (p.2 - p.1)) (shift (-(p.2 - p.1)))))
        (x'.append (y.transport (shift (p.2 - p.1)) (shift (-(p.2 - p.1))))) := by
  rw [gluedBorder_centred x y p, gluedBorder_centred x' y p,
    relSign_transport_shift p.1 (switchOperator_shift L p)]
  simp only [gluedBorder, transport_shift_zero]

end Path

section Models

variable {L : ℝ → Pair M → Pair M} {Dm Dp : PairPath M → PairPath M} {r₀ : ℝ}
  {B : Fin 2 → ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
  {Xm Xp : Fin 2 → Completion (PairFields e) →L[ℝ] Completion (PairFields e)}

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] [ConnectedSpace M] in
/-- A path which vanishes far out is in the end small in any positive proportion. -/
theorem eventually_norm_le_mul {l' : Filter ℝ} {H : Type*} [NormedAddCommGroup H]
    {f : ℝ →ᵇ H} (hf : Tendsto f l' (𝓝 0)) {η k : ℝ} (hη : 0 < η) (hk : 0 ≤ k) :
    ∀ᶠ t in l', ‖f t‖ ≤ η * (‖f‖ + k) := by
  rcases (add_nonneg (norm_nonneg f) hk).lt_or_eq with h | h
  · exact hf.norm.eventually (ge_mem_nhds (by rw [norm_zero]; positivity))
  · have hf0 : f = 0 := norm_eq_zero.1 (by linarith [norm_nonneg f])
    exact Eventually.of_forall fun t => by simp [hf0, hk, mul_nonneg, hη.le]

/-- **A framing of the path with the early end glued far before.**  In the end the glued border is
a piece with solutions near those of the framing for data of the path. -/
theorem eventually_exists_piece_early [CompleteSpace P] [CompleteSpace Y] [CompleteSpace P']
    [CompleteSpace Y'] (hn : 2 ≤ n) (hm : IsSwitchModel e n d L Dm Dp F r₀ B Xm Xp)
    {z g : Border (PairPath M) (PairPath M)} (p : GluingPiece e n d F (B 0) g P Y)
    (hp : ∀ η > 0, ∃ T, 0 ≤ T ∧ p.IsTight ‖p.sol‖ η (-T) T)
    (p₀ : GluingPiece e n d (fun _ => F (-r₀))
      (switchTerm (BoundedContinuousFunction.const ℝ (Xm 0))
        (BoundedContinuousFunction.const ℝ (Xm 1)) 0) z P' Y')
    (hp₀ : ∀ η > 0, ∃ T, 0 ≤ T ∧ p₀.IsTight ‖p₀.sol‖ η (-T) T)
    (f : ℝ →ᵇ Completion (PairFields e)) (hf : Tendsto f (cocompact ℝ) (𝓝 0)) (y : Y)
    {δ : ℝ} (hδ : 0 < δ) (ρ : ℝ) :
    ∀ᶠ r in atBot, ∃ q : GluingPiece e n d F (switchTerm (B 0) (B 1) r)
        ((z.transport (shift r) (shift (-r))).append g) (P' × P) (Y' × Y),
      p.IsNearAppend q f y δ ρ := by
  obtain ⟨C, -, hC⟩ := exists_isFrameBound hm.rest hn
  have hδ' : 0 < δ / (‖f‖ + ‖y‖ + 1) := by positivity
  obtain ⟨Lg, ε, η, hLg, hε, hη, hglue⟩ := exists_glued_gluingPiece (e := e) (n := n) (d := d)
    (P := P') (P' := P) (Y := Y') (Y' := Y) (C := C) (c := max ‖p₀.sol‖ ‖p.sol‖)
    ((norm_nonneg _).trans (le_max_left _ _)) hδ'
  obtain ⟨T, hT0, hT⟩ := hp η hη
  obtain ⟨T₀, hT₀0, hT₀⟩ := hp₀ η hη
  rw [cocompact_eq_atBot_atTop, tendsto_sup] at hf
  obtain ⟨S, hS⟩ := eventually_atBot.1 ((eventually_norm_le_mul hf.1 hη (norm_nonneg y)).and
    (eventually_all.2 fun j => (hm.tendsto_atBot j).eventually
      (Metric.closedBall_mem_nhds (Xm j) hε)))
  filter_upwards [eventually_le_atBot (2 * (min S (min (-r₀) (min (-|ρ|) (-T))) - Lg - 1)),
    eventually_le_atBot (-(2 * (T₀ + Lg + 1)))] with r h1 h2
  obtain ⟨k, hk⟩ : ∃ k, k = min S (min (-r₀) (min (-|ρ|) (-T))) := ⟨_, rfl⟩
  rw [← hk] at h1
  have hkS : k ≤ S := hk ▸ min_le_left _ _
  have hkr : k ≤ -r₀ := hk ▸ (min_le_right _ _).trans (min_le_left _ _)
  have hkρ : k ≤ -|ρ| := hk ▸ ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hkT : k ≤ -T := hk ▸ ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
  obtain ⟨p₁, hp₁, -, -, -⟩ := p₀.exists_translate r
  have hnear : ∀ t, t ≤ r / 2 + Lg → ‖switchTerm (B 0) (B 1) r t -
      (switchTerm (BoundedContinuousFunction.const ℝ (Xm 0))
        (BoundedContinuousFunction.const ℝ (Xm 1)) 0).compContinuous
          (ContinuousMap.addRight (-r)) t‖ ≤ ε := fun t ht => by
    have hb := fun j => (dist_eq_norm (B j t) (Xm j)).symm.trans_le
      (Metric.mem_closedBall.1 ((hS t (by linarith)).2 j))
    exact norm_switchTerm_sub_le hb
  have hlate : ∀ t, r / 2 - Lg ≤ t → ‖switchTerm (B 0) (B 1) r t - B 0 t‖ ≤ ε := fun t ht => by
    rw [switchTerm_apply, Real.smoothTransition.zero_of_nonpos (by linarith), zero_smul, add_zero,
      sub_self, norm_zero]
    exact hε.le
  obtain ⟨q, q', -, -, hq⟩ := hglue p₁ p hn hm.rest (isRestingPath_const e _) hm.rest hC
    (fun _ => hC _) hC
    (hp₁ _ _ _ _ (hT₀.mono (le_max_left _ _) le_rfl le_rfl le_rfl))
    (hT.mono (le_max_right _ _) le_rfl le_rfl le_rfl) hη.le le_rfl
    (show T₀ + r + Lg < r / 2 by linarith) (show r / 2 + Lg < -T by linarith)
    (fun t ht => hm.rest.left t (by linarith)) (fun _ _ => rfl) hnear hlate
  obtain ⟨hq2, hq1⟩ := hq.near_right f y fun t ht => (hS t (by linarith)).1
  have hle : δ / (‖f‖ + ‖y‖ + 1) * (‖f‖ + ‖y‖) ≤ δ := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith
  refine ⟨q, fun h x => congrArg Prod.snd (hq.unknowns_eq h x),
    fun h y i => (hq.equations_eq h (0, y) i).trans (by rw [map_zero]), hq2.trans hle,
    fun t ht => (hq1 t (by linarith [(abs_le.1 ht).1, le_abs_self ρ])).trans hle⟩

/-- **A framing of the complex operator with the late end glued far after.**  In the end the glued
border is a piece with solutions near those of the framing for data of the path. -/
theorem eventually_exists_piece_late [CompleteSpace P] [CompleteSpace Y] [CompleteSpace P']
    [CompleteSpace Y'] (hn : 2 ≤ n) (hm : IsSwitchModel e n d L Dm Dp F r₀ B Xm Xp)
    {z g : Border (PairPath M) (PairPath M)} (p : GluingPiece e n d F (B 1) g P Y)
    (hp : ∀ η > 0, ∃ T, 0 ≤ T ∧ p.IsTight ‖p.sol‖ η (-T) T)
    (p₀ : GluingPiece e n d (fun _ => F r₀)
      (switchTerm (BoundedContinuousFunction.const ℝ (Xp 0))
        (BoundedContinuousFunction.const ℝ (Xp 1)) 0) z P' Y')
    (hp₀ : ∀ η > 0, ∃ T, 0 ≤ T ∧ p₀.IsTight ‖p₀.sol‖ η (-T) T)
    (f : ℝ →ᵇ Completion (PairFields e)) (hf : Tendsto f (cocompact ℝ) (𝓝 0)) (y : Y)
    {δ : ℝ} (hδ : 0 < δ) (ρ : ℝ) :
    ∀ᶠ r in atTop, ∃ q : GluingPiece e n d F (switchTerm (B 0) (B 1) r)
        ((z.transport (shift r) (shift (-r))).append g) (P' × P) (Y' × Y),
      p.IsNearAppend q f y δ ρ := by
  obtain ⟨C, -, hC⟩ := exists_isFrameBound hm.rest hn
  have hδ' : 0 < δ / (‖f‖ + ‖y‖ + 1) := by positivity
  obtain ⟨Lg, ε, η, hLg, hε, hη, hglue⟩ := exists_glued_gluingPiece (e := e) (n := n) (d := d)
    (P := P) (P' := P') (Y := Y) (Y' := Y') (C := C) (c := max ‖p₀.sol‖ ‖p.sol‖)
    ((norm_nonneg _).trans (le_max_left _ _)) hδ'
  obtain ⟨T, hT0, hT⟩ := hp η hη
  obtain ⟨T₀, hT₀0, hT₀⟩ := hp₀ η hη
  rw [cocompact_eq_atBot_atTop, tendsto_sup] at hf
  obtain ⟨S, hS⟩ := eventually_atTop.1 ((eventually_norm_le_mul hf.2 hη (norm_nonneg y)).and
    (eventually_all.2 fun j => (hm.tendsto_atTop j).eventually
      (Metric.closedBall_mem_nhds (Xp j) hε)))
  filter_upwards [eventually_ge_atTop (2 * (max S (max r₀ (max |ρ| T)) + Lg + 1)),
    eventually_ge_atTop (2 * (T₀ + Lg + 1))] with r h1 h2
  obtain ⟨k, hk⟩ : ∃ k, k = max S (max r₀ (max |ρ| T)) := ⟨_, rfl⟩
  rw [← hk] at h1
  have hkS : S ≤ k := hk ▸ le_max_left _ _
  have hkr : r₀ ≤ k := hk ▸ (le_max_left _ _).trans (le_max_right _ _)
  have hkρ : |ρ| ≤ k := hk ▸ ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hkT : T ≤ k := hk ▸ ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  obtain ⟨p₁, hp₁, -, -, -⟩ := p₀.exists_translate r
  have hnear : ∀ t, r / 2 - Lg ≤ t → ‖switchTerm (B 0) (B 1) r t -
      (switchTerm (BoundedContinuousFunction.const ℝ (Xp 0))
        (BoundedContinuousFunction.const ℝ (Xp 1)) 0).compContinuous
          (ContinuousMap.addRight (-r)) t‖ ≤ ε := fun t ht => by
    have hb := fun j => (dist_eq_norm (B j t) (Xp j)).symm.trans_le
      (Metric.mem_closedBall.1 ((hS t (by linarith)).2 j))
    exact norm_switchTerm_sub_le hb
  have hearly : ∀ t, t ≤ r / 2 + Lg → ‖switchTerm (B 0) (B 1) r t - B 1 t‖ ≤ ε := fun t ht => by
    rw [switchTerm_apply, Real.smoothTransition.one_of_one_le (by linarith), one_smul,
      add_sub_cancel, sub_self, norm_zero]
    exact hε.le
  obtain ⟨q', q, -, -, hq⟩ := hglue p p₁ hn hm.rest hm.rest (isRestingPath_const e _) hC hC
    (fun _ => hC _)
    (hT.mono (le_max_right _ _) le_rfl le_rfl le_rfl)
    (hp₁ _ _ _ _ (hT₀.mono (le_max_left _ _) le_rfl le_rfl le_rfl)) hη.le le_rfl
    (show T + Lg < r / 2 by linarith) (show r / 2 + Lg < -T₀ + r by linarith)
    (fun _ _ => rfl) (fun t ht => hm.rest.right t (by linarith)) hearly hnear
  obtain ⟨hq2, hq1⟩ := hq.near_left f y fun t ht => (hS t (by linarith)).1
  have hle : δ / (‖f‖ + ‖y‖ + 1) * (‖f‖ + ‖y‖) ≤ δ := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith
  refine ⟨q, fun h x => congrArg Prod.snd (hq.unknowns_eq' h x),
    fun h y i => (hq.equations_eq' h (0, y) i).trans (by rw [map_zero]), ?_, fun t ht => ?_⟩
  · rw [hq.swap]
    exact hq2.trans hle
  · rw [hq.swap]
    exact (hq1 t (by linarith [(abs_le.1 ht).2, le_abs_self ρ])).trans hle

end Models

section Signs

variable {L : ℝ → Pair M → Pair M} {Dm Dp : PairPath M → PairPath M}
  {b b' c c' fα fβ : Border (PairPath M) (PairPath M)}

/-- One order and one small weight read models and any three borders. -/
theorem exists_readings
    (hm : HasSwitchModels e L Dm Dp)
    {D D' D'' : PairPath M → PairPath M} {x x' z : Border (PairPath M) (PairPath M)}
    (hx : x.IsFraming D (orientationSubmodule e) (orientationSubmodule e) (evalForms M))
    (hx' : x'.IsFraming D' (orientationSubmodule e) (orientationSubmodule e) (evalForms M))
    (hz : z.IsFraming D'' (orientationSubmodule e) (orientationSubmodule e) (evalForms M)) :
    ∃ d F a B Xm Xp, IsSwitchModel e 2 d L Dm Dp F a B Xm Xp ∧
      (∃ Ψ Q, IsBorderReading e F 2 d x Ψ Q) ∧ (∃ Ψ Q, IsBorderReading e F 2 d x' Ψ Q) ∧
      (∃ Ψ Q, IsBorderReading e (fun _ => F (-a)) 2 d z Ψ Q) ∧
      ∃ Ψ Q, IsBorderReading e (fun _ => F a) 2 d z Ψ Q := by
  obtain ⟨d, ⟨F, a, B, Xm, Xp, h⟩, h₁, h₂, h₃⟩ := ((hm 2 le_rfl).and
    ((eventually_exists_isBorderReading le_rfl x hx.1 hx.2.1).and
      ((eventually_exists_isBorderReading le_rfl x' hx'.1 hx'.2.1).and
        (eventually_exists_isBorderReading le_rfl z hz.1 hz.2.1)))).exists
  have hc := isRestingPath_const (M := M) e
  exact ⟨d, F, a, B, Xm, Xp, h, h₁ F a h.rest, h₂ F a h.rest, h₃ _ 0 (hc _), h₃ _ 0 (hc _)⟩

/-- **Two framings with the switch early.**  Glued to a framing of the early end far before, two
framings of the path keep their relative sign. -/
theorem eventually_relSign_early_of_models (hL : IsLocallyFramed e L)
    (hm : HasSwitchModels e L Dm Dp)
    (hα : fα.IsFraming Dm (orientationSubmodule e) (orientationSubmodule e) (evalForms M))
    (hb : IsPathFraming e L b) (hb' : IsPathFraming e L b') :
    ∀ᶠ T : ℝ in atTop,
      relSign (switchOperator L (T, -T))
          (orientationSubmodule e : Set (PairPath M)) (orientationSubmodule e) (evalForms M)
          (gluedBorder b' fα (T, -T)) (gluedBorder b fα (T, -T)) =
        relSign (pathOperator L fun _ => 0)
          (orientationSubmodule e : Set (PairPath M)) (orientationSubmodule e) (evalForms M)
          b' b := by
  obtain ⟨d, F, a, B, Xm, Xp, h, ⟨Ψ', Q', hr'⟩, ⟨Ψ, Q, hr⟩, ⟨Ψ₀, Q₀, hr₀⟩, -⟩ :=
    exists_readings hm hb'.2 hb.2 hα
  obtain ⟨p', -, -, hp'⟩ := exists_gluingPiece h.linearised hr' hb'.2
  obtain ⟨p, -, -, hp⟩ := exists_gluingPiece h.linearised hr hb.2
  obtain ⟨p₀, -, -, hp₀⟩ := exists_gluingPiece h.early hr₀ hα
  simp only [relSign_gluedBorder_translate]
  obtain ⟨m, k, φ, R, N⟩ := fα
  have hlin := isLinearMap_pathOperator_of_locallyFramed hL
  have hglue : ∀ {g : Border (PairPath M) (PairPath M)}
      (p : GluingPiece e 2 d F (B 0) g (Fin g.m → ℝ) (Fin g.n → ℝ)),
      (∀ η > 0, ∃ T, 0 ≤ T ∧ p.IsTight ‖p.sol‖ η (-T) T) → ∀ᶠ r : ℝ in atBot,
      (Border.append ⟨m, k, fun j => shift r (φ j), fun u => R (shift (-r) u), N⟩ g).IsFraming
        (switchOperator L (0, r)) (orientationSubmodule e) (orientationSubmodule e)
        (evalForms M) := fun p hp =>
    (eventually_exists_piece_early le_rfl h p hp p₀ hp₀ 0 tendsto_const_nhds 0 one_pos 0).mono
      fun r ⟨q, _⟩ => q.isFraming (h.switched r)
  have hsign := eventually_relSign_append_of_near (φ := fun r j => shift r (φ j))
    (R := fun r u => R (shift (-r) u)) (N := fun _ => N) (l := atBot) le_rfl
    (Eventually.of_forall fun r => (hL (0, r)).1) hlin.1 hr' hr hb'.2 hb.2 h.linearised p
    ((hglue p' hp').and (hglue p hp)) fun f hf y δ hδ ρ =>
      (eventually_exists_piece_early le_rfl h p hp p₀ hp₀ f hf y hδ ρ).mono
        fun r ⟨q, hq⟩ => ⟨_, h.switched r, q, hq⟩
  have ht : Tendsto (fun T : ℝ => -T - T) atTop atBot := by
    simpa only [sub_eq_add_neg] using
      tendsto_neg_atTop_atBot.atBot_add_atBot (tendsto_neg_atTop_atBot (G := ℝ))
  filter_upwards [ht.eventually hsign, ht.eventually ((hglue p' hp').and (hglue p hp))] with T hT hF
  refine (relSign_append_flip (hL _).1 (hb'.1.add hb.1) ?_ hF.1 hF.2).trans hT
  obtain ⟨i, hi⟩ := hb'.1
  obtain ⟨j, hj⟩ := hb.1
  have := hb'.2.index_eq hlin.1 hb.2
  exact ⟨b.n + i - j, by omega⟩

/-- **Two complex framings with the switch late.**  Glued to a framing of the late end far after,
they have relative sign one. -/
theorem eventually_relSign_late_of_models (hL : IsLocallyFramed e L)
    (hm : HasSwitchModels e L Dm Dp)
    (hβ : fβ.IsFraming Dp (orientationSubmodule e) (orientationSubmodule e) (evalForms M))
    (hc : IsPathComplexFraming e L c) (hc' : IsPathComplexFraming e L c') :
    ∀ᶠ T : ℝ in atTop, relSign (switchOperator L (-T, T))
      (orientationSubmodule e : Set (PairPath M)) (orientationSubmodule e) (evalForms M)
      (gluedBorder c fβ (-T, T)) (gluedBorder c' fβ (-T, T)) = 1 := by
  have hone := relSign_isPathComplexFraming hL hc hc'
  obtain ⟨i, j, ψ, Qc, Mc, rfl, -, hcf⟩ := hc
  obtain ⟨i', j', ψ', Qc', Mc', rfl, -, hcf'⟩ := hc'
  obtain ⟨d, F, a, B, Xm, Xp, h, ⟨Ψ, Q, hr⟩, ⟨Ψ', Q', hr'⟩, -, ⟨Ψ₀, Q₀, hr₀⟩⟩ :=
    exists_readings hm hcf hcf' hβ
  obtain ⟨p, -, -, hp⟩ := exists_gluingPiece h.complexLinear hr hcf
  obtain ⟨p', -, -, hp'⟩ := exists_gluingPiece h.complexLinear hr' hcf'
  obtain ⟨p₀, -, -, hp₀⟩ := exists_gluingPiece h.late hr₀ hβ
  simp only [relSign_gluedBorder_translate]
  obtain ⟨m, k, φ, R, N⟩ := fβ
  have hlin := isLinearMap_pathOperator_of_locallyFramed hL
  have hglue : ∀ {g : Border (PairPath M) (PairPath M)}
      (p : GluingPiece e 2 d F (B 1) g (Fin g.m → ℝ) (Fin g.n → ℝ)),
      (∀ η > 0, ∃ T, 0 ≤ T ∧ p.IsTight ‖p.sol‖ η (-T) T) → ∀ᶠ r : ℝ in atTop,
      (Border.append ⟨m, k, fun j => shift r (φ j), fun u => R (shift (-r) u), N⟩ g).IsFraming
        (switchOperator L (0, r)) (orientationSubmodule e) (orientationSubmodule e)
        (evalForms M) := fun p hp =>
    (eventually_exists_piece_late le_rfl h p hp p₀ hp₀ 0 tendsto_const_nhds 0 one_pos 0).mono
      fun r ⟨q, _⟩ => q.isFraming (h.switched r)
  have hsign := eventually_relSign_append_of_near (φ := fun r j => shift r (φ j))
    (R := fun r u => R (shift (-r) u)) (N := fun _ => N) (l := atTop) le_rfl
    (Eventually.of_forall fun r => (hL (0, r)).1) hlin.2 hr hr' hcf hcf' h.complexLinear p'
    ((hglue p hp).and (hglue p' hp')) fun f hf y δ hδ ρ =>
      (eventually_exists_piece_late le_rfl h p' hp' p₀ hp₀ f hf y hδ ρ).mono
        fun r ⟨q, hq⟩ => ⟨_, h.switched r, q, hq⟩
  have ht : Tendsto (fun T : ℝ => T - -T) atTop atTop := by
    simpa only [sub_neg_eq_add, id_eq] using tendsto_id.atTop_add_atTop (l := atTop) tendsto_id
  filter_upwards [ht.eventually hsign, ht.eventually ((hglue p hp).and (hglue p' hp'))] with T hT hF
  exact ((relSign_append_flip (hL _).1 ⟨i + i', show i * 2 + i' * 2 = _ by omega⟩
    ⟨j + j', show j * 2 + j' * 2 = _ by omega⟩ hF.1 hF.2).trans hT).trans hone

end Signs

end FarTopology.InstantonClosed
