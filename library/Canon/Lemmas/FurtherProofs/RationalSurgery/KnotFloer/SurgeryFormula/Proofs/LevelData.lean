/-
One choice of data for all the diagrams of a level.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.SeamFamilies

/-!
# The data of a level

The twisted quadruples of a level, the quadruples of the steps of its bridge and of its seams and
the pairs of the knot and of the surgery lie on one surface.  Both points beside the meridian and
the far basepoint are off all of them, so they have common marked points, open set and metric:
the pairs that two of these diagrams share then have one space of paths.

Ozsváth and Szabó, *Holomorphic disks and topological invariants for closed three-manifolds*,
Section 8; *Knot Floer homology and integer surgeries*, Section 4.

## Main results

* `KnotFloer.SurgeryFormula.IsTwistedSystem.radius_notMem_families`: the points beside the
  meridian.
* `KnotFloer.SurgeryFormula.SurgeryGeometry.exists_levelData`: the common data.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function Metric Manifold3 Manifold3.TunnelFilling FloerAnalysis
  FloerAnalysis.Surgery FurtherProofs.RationalSurgery.FloerAnalysis.Surgery FloerAnalysis.Diag
  HeegaardFloer

noncomputable section

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

open FurtherProofs.RationalSurgery

namespace IsTwistedSystem

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace E3 Y] {K : Knot.Link (𝓡 3) Y 1}
  {t : ℕ} {T : Knot.Tube K} {φT : Fin t → E3 → Y} {S : Type} [TopologicalSpace S]
  [ChartedSpace ℂ S] [RiemannSurface S] {ι : S → Y} {F : WindingFrame S (t + 1)} {a₀ δ₀ : ℝ}
  {σ : ℝ × ℝ → ℝ} {q : ℕ} {n : ℤ} {m a : ℕ} {ε b c η φ : ℝ} {γ δ : Circle → S}
  (D : IsTwistedSystem T φT ι F a₀ δ₀ σ q n m a ε b c η φ γ δ)

include D

omit [RiemannSurface S] in
/-- The points beside the meridian are off the four families. -/
theorem radius_notMem_families {x : ℝ} (hx : |x| ≤ 1 / 4) (h0 : x ≠ 0) (i : Fin 4) :
    F.band F.μ (F.s₀, x) ∉ circleSet (families F φ γ δ i) := by
  fin_cases i
  exacts [fun h => D.segment_notMem hx (Or.inl (Or.inl h)),
    fun h => D.segment_notMem hx (Or.inl (Or.inr h)), fun h => D.segment_notMem hx (Or.inr h),
    F.notMem_core (hx.trans_lt (by norm_num)) h0]

end IsTwistedSystem

namespace SurgeryGeometry

variable {K₀ : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Knot.Tube K₀}
  {q : ℕ} {n : ℤ} (G : SurgeryGeometry T q n)

/-- **One choice of data for all the diagrams of a level**: twisted systems `hD`, steps `hS` off
the radius of the longitude, seams `h` and further diagrams `cκ` have common marked points, open
set and metric, with both points beside the meridian, the far basepoint and given points off all
of them marked, and these serve the pairs of the knot and of the surgery. -/
theorem exists_levelData {τ : Type*} [Finite τ] [Nonempty τ] {m a : τ → ℕ} {c : τ → ℝ}
    {δ : τ → Circle → G.S}
    (hD : ∀ k, IsTwistedSystem T G.φT (level G.collar ∘ G.Φ) G.F G.a₀ G.δ₀ G.σ q n (m k) (a k)
      G.ε G.b (c k) G.η G.φ G.γ (δ k))
    {β : Type*} [Finite β] {N : β → ℤ} {b' b : β → ℝ} {L' L : β → ℤ → ℝ → ℝ}
    {v' v : β → ℝ × ℝ} {γ' γ : β → Circle → G.S} {d r : β → ℤ} {l₁ h₁ l₂ h₂ : β → ℝ}
    (hS : ∀ k, IsStepSystem T G.φT (level G.collar ∘ G.Φ) G.F G.a₀ G.δ₀ G.σ q (N k) G.ε (b' k)
      (b k) G.η (L' k) (L k) (v' k) (v k) (γ' k) (γ k) (d k) (r k) (l₁ k) (h₁ k) (l₂ k) (h₂ k))
    (hfree' : ∀ k j (x : ℝ), |x| ≤ 1 / 4 → G.F.s₀ ≠ L' k j x)
    (hfree : ∀ k j (x : ℝ), |x| ≤ 1 / 4 → G.F.s₀ ≠ L k j x)
    {ι : Type*} [Finite ι] {ms : ℕ} {cs ξ : ℝ} {as : ι → ℕ} {rs : ι → ℤ}
    {vs : ι → ℕ → ℝ × ℝ} {γs : ι → ℕ → Circle → G.S} {bs : ι → ℕ → ℝ}
    {Ls : ι → ℕ → ℤ → ℝ → ℝ}
    (h : ∀ s, G.IsSeamChain ms (as s) cs ξ (rs s) (vs s) (γs s) (bs s) (Ls s))
    {κ : Type*} [Finite κ] {nκ : κ → ℕ} (cκ : ∀ k, Fin (nκ k) → Fin (G.t + 1) → Circle → G.S)
    (hcκ : ∀ k i, CurveFamily.IsCurveFamily (cκ k i))
    (hcover : ∀ k (p : G.S), ∃ U ∈ 𝓝 p, ∃ P : Bool × Bool → Set G.S,
      (∀ σ, IsPreconnected (P σ) ∧ P σ ⊆ (⋃ i, ⋃ j, range (cκ k i j))ᶜ) ∧
        U \ (⋃ i, ⋃ j, range (cκ k i j)) ⊆ ⋃ σ, P σ)
    (hpκ : ∀ k i, G.F.wPoint ∉ circleSet (cκ k i) ∧ G.F.zPoint ∉ circleSet (cκ k i) ∧
      G.p ∉ circleSet (cκ k i))
    {W : Set G.S} (hW : W.Finite)
    (hWD : ∀ x ∈ W, ∀ k i, x ∉ circleSet (IsTwistedSystem.families G.F G.φ G.γ (δ k) i))
    (hWS : ∀ x ∈ W, ∀ k i, x ∉ circleSet (stepFamilies G.F (v' k) (v k) (γ' k) (γ k) i))
    (hWseam : ∀ x ∈ W, ∀ s p, p ≤ as s * q → ∀ i,
      x ∉ circleSet (stepFamilies G.F (vs s (p + 1)) (vs s p) (γs s (p + 1)) (γs s p) i))
    (hWκ : ∀ x ∈ W, ∀ k i, x ∉ circleSet (cκ k i)) :
    ∃ (B : Set G.S) (V : Set (SymmetricProductSpace G.S (G.t + 1)))
      (g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : G.S => TangentSpace 𝓘(ℝ, ℂ) p),
      W ⊆ B ∧ G.F.wPoint ∈ B ∧ G.F.zPoint ∈ B ∧ G.p ∈ B ∧
      (∀ k (x : G.S) (hx : ∀ i,
          x ∉ circleSet (IsTwistedSystem.families G.F G.φ G.γ (δ k) i)),
        x ∈ B → ∃ Δ : MultiAnalyticData ((hD k).quadruple x hx),
          Δ.marked = B ∧ Δ.nearDiagonal = V ∧ Δ.metric = g) ∧
      (∀ k (x : G.S) (hx : ∀ i,
          x ∉ circleSet (stepFamilies G.F (v' k) (v k) (γ' k) (γ k) i)),
        x ∈ B → ∃ Δ : MultiAnalyticData ((hS k).quadruple x hx),
          Δ.marked = B ∧ Δ.nearDiagonal = V ∧ Δ.metric = g) ∧
      (∀ k (x : G.S) (hx : ∀ i,
          x ∉ circleSet (stepFamilies G.F (v k) (v' k) (γ k) (γ' k) i)),
        x ∈ B → ∃ Δ : MultiAnalyticData ((hS k).symm.quadruple x hx),
          Δ.marked = B ∧ Δ.nearDiagonal = V ∧ Δ.metric = g) ∧
      (∃ A₁ : AnalyticData G.knotPair, A₁.marked = B ∧ A₁.nearDiagonal = V ∧ A₁.metric = g) ∧
      (∃ A : AnalyticData G.surgeryPair, A.marked = B ∧ A.nearDiagonal = V ∧ A.metric = g) ∧
      (∀ s, ∀ p ≤ as s * q + 1, ∃ J, IsNearlySymmetric (range ∘ G.F.lower)
        (range ∘ waveFamily G.F (vs s p) (γs s p)) B V g J) ∧
      (∀ s, ∀ p ≤ as s * q + 1, ∃ J, IsNearlySymmetric
        (range ∘ waveFamily G.F (vs s p) (γs s p)) (range ∘ G.F.core) B V g J) ∧
      (∀ s p (hp : p ≤ as s * q) (x : G.S) (hx : ∀ i,
          x ∉ circleSet (stepFamilies G.F (vs s (p + 1)) (vs s p) (γs s (p + 1)) (γs s p) i)),
        x ∈ B → ∃ Δ : MultiAnalyticData (((h s).step p hp).quadruple x hx),
          Δ.marked = B ∧ Δ.nearDiagonal = V ∧ Δ.metric = g) ∧
      (∀ s p (hp : p ≤ as s * q) (x : G.S) (hx : ∀ i,
          x ∉ circleSet (stepFamilies G.F (vs s p) (vs s (p + 1)) (γs s p) (γs s (p + 1)) i)),
        x ∈ B → ∃ Δ : MultiAnalyticData (((h s).step p hp).symm.quadruple x hx),
          Δ.marked = B ∧ Δ.nearDiagonal = V ∧ Δ.metric = g) ∧
      (∀ k, ∀ p ∉ ⋃ i, ⋃ j, range (cκ k i j),
        ∃ z ∈ B, z ∈ connectedComponentIn (⋃ i, ⋃ j, range (cκ k i j))ᶜ p) ∧
      (∀ k i, Disjoint (closure V) (torus (range ∘ cκ k i))) ∧
      ∃ J, ∀ k i k' i', IsNearlySymmetric (range ∘ cκ k i) (range ∘ cκ k' i') B V g J := by
  have hbase : ∀ k i, G.p ∉ circleSet (IsTwistedSystem.families G.F G.φ G.γ (δ k) i) :=
    fun k => (hD k).base_notMem G.picture G.gap
  have hw : ∀ k i, G.F.wPoint ∉ circleSet (IsTwistedSystem.families G.F G.φ G.γ (δ k) i) :=
    fun k => (hD k).radius_notMem_families (by norm_num) (by norm_num)
  have hz : ∀ k i, G.F.zPoint ∉ circleSet (IsTwistedSystem.families G.F G.φ G.γ (δ k) i) :=
    fun k => (hD k).radius_notMem_families (by norm_num) (by norm_num)
  have hpS : ∀ k i, G.p ∉ circleSet (stepFamilies G.F (v' k) (v k) (γ' k) (γ k) i) :=
    fun k => (hS k).far_notMem G.picture G.gap G.picture.base_mem
  have hwS := fun k => (hS k).wPoint_notMem (hfree' k) (hfree k)
  have hzS := fun k => (hS k).zPoint_notMem (hfree' k) (hfree k)
  -- each step is entered in both directions
  let σ := τ ⊕ β ⊕ β
  let n' : σ ⊕ κ → ℕ := Sum.elim (fun _ => 4) nκ
  let cc : ∀ e : σ ⊕ κ, Fin (n' e) → Fin (G.t + 1) → Circle → G.S := fun e =>
    match e with
    | .inl (.inl k) => IsTwistedSystem.families G.F G.φ G.γ (δ k)
    | .inl (.inr (.inl k)) => stepFamilies G.F (v' k) (v k) (γ' k) (γ k)
    | .inl (.inr (.inr k)) => stepFamilies G.F (v k) (v' k) (γ k) (γ' k)
    | .inr k => cκ k
  have hflip : ∀ {x : G.S} {k}, (∀ i,
      x ∉ circleSet (stepFamilies G.F (v' k) (v k) (γ' k) (γ k) i)) →
      ∀ i, x ∉ circleSet (stepFamilies G.F (v k) (v' k) (γ k) (γ' k) i) :=
    fun hx i => by rw [IsStepSystem.stepFamilies_symm]; exact hx _
  obtain ⟨B, V, g, hWB, hwB, hzB, hlo, hco, -, hstep, hstep', hmeet, hcl, J, hJ⟩ :=
    G.exists_seamData h cc
      (fun e => match e with
        | .inl (.inl k) => (hD k).isCurveFamily
        | .inl (.inr (.inl k)) => (hS k).isCurveFamily
        | .inl (.inr (.inr k)) => (hS k).symm.isCurveFamily
        | .inr k => hcκ k)
      (fun e => match e with
        | .inl (.inl k) => ((hD k).quadruple G.p (hbase k)).exists_preconnected_cover
        | .inl (.inr (.inl k)) => ((hS k).quadruple G.p (hpS k)).exists_preconnected_cover
        | .inl (.inr (.inr k)) =>
          ((hS k).symm.quadruple G.p (hflip (hpS k))).exists_preconnected_cover
        | .inr k => hcover k)
      (hW.insert G.p)
      (fun x hx e => match e with
        | .inl (.inl k) => hx.elim (fun e' => e' ▸ hbase k) fun hx => hWD x hx k
        | .inl (.inr (.inl k)) => hx.elim (fun e' => e' ▸ hpS k) fun hx => hWS x hx k
        | .inl (.inr (.inr k)) =>
          hflip (hx.elim (fun e' => e' ▸ hpS k) fun hx => hWS x hx k)
        | .inr k => fun i => hx.elim (fun e' => e' ▸ (hpκ k i).2.2) fun hx => hWκ x hx k i)
      (fun x hx s p hp i => hx.elim (fun e' => e' ▸ (h s).base_notMem hp i)
        fun hx => hWseam x hx s p hp i)
      (fun e => match e with
        | .inl (.inl k) => fun i => ⟨hw k i, hz k i⟩
        | .inl (.inr (.inl k)) => fun i => ⟨hwS k i, hzS k i⟩
        | .inl (.inr (.inr k)) => fun i => ⟨hflip (hwS k) i, hflip (hzS k) i⟩
        | .inr k => fun i => ⟨(hpκ k i).1, (hpκ k i).2.1⟩)
  have hpB : G.p ∈ B := hWB (mem_insert _ _)
  -- the twisted quadruples have the pairs of the knot and of the surgery
  have hΔ : ∀ k (x : G.S) (hx : ∀ i,
      x ∉ circleSet (IsTwistedSystem.families G.F G.φ G.γ (δ k) i)), x ∈ B →
      ∃ Δ : MultiAnalyticData ((hD k).quadruple x hx),
        Δ.marked = B ∧ Δ.nearDiagonal = V ∧ Δ.metric = g := fun k x _ hxB =>
    ⟨⟨B, V, g, ⟨J, fun i j => hJ (.inl (.inl k)) i (.inl (.inl k)) j⟩,
      hmeet (.inl (.inl k)), fun _ => hxB, hcl (.inl (.inl k))⟩, rfl, rfl, rfl⟩
  obtain ⟨k₀⟩ := ‹Nonempty τ›
  obtain ⟨Δ, hΔB, hΔV, hΔg⟩ := hΔ k₀ G.p (hbase k₀) hpB
  let A := Δ.pairData (0 : Fin 4) 1 (by decide)
  let A₁ := Δ.pairData (0 : Fin 4) 3 (by decide)
  refine ⟨B, V, g, fun x hx => hWB (mem_insert_of_mem _ hx), hwB, hzB, hpB, hΔ,
    fun k x _ hxB => ⟨⟨B, V, g,
      ⟨J, fun i j => hJ (.inl (.inr (.inl k))) i (.inl (.inr (.inl k))) j⟩,
      hmeet (.inl (.inr (.inl k))), fun _ => hxB, hcl (.inl (.inr (.inl k)))⟩, rfl, rfl, rfl⟩,
    fun k x _ hxB => ⟨⟨B, V, g,
      ⟨J, fun i j => hJ (.inl (.inr (.inr k))) i (.inl (.inr (.inr k))) j⟩,
      hmeet (.inl (.inr (.inr k))), fun _ => hxB, hcl (.inl (.inr (.inr k)))⟩, rfl, rfl, rfl⟩,
    ⟨⟨⟨A₁.marked, A₁.nearDiagonal, A₁.metric, A₁.isData, A₁.meetsEveryRegion⟩,
      A₁.disjoint_closure, fun _ => (hΔB.symm.subset hwB : G.F.wPoint ∈ Δ.marked)⟩, hΔB, hΔV, hΔg⟩,
    ⟨A, hΔB, hΔV, hΔg⟩,
    hlo, hco, hstep, hstep', fun k => hmeet (.inr k), fun k => hcl (.inr k), J,
    fun k i k' i' => hJ (.inr k) i (.inr k') i'⟩

end SurgeryGeometry

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

end
