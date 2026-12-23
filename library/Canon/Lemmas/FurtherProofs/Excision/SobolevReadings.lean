/-
Forms of a Sobolev class over the orbifold of a cobordism.
-/
import Canon.Lemmas.FurtherProofs.Excision.SobolevEquation
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.SobolevBound
import Canon.Lemmas.FurtherProofs.Orbifold.Official.FormSpaces

/-!
# Convergence in Sobolev spaces over the orbifold of a cobordism

Smooth forms with compact support over a cobordism which tend to a form in `L²_k`, with `k ≥ 3`,
tend to it uniformly over its orbifold.  So the left hand side of the perturbed equation of
anti-self-duality tends to zero along all smooth connections with the same limit if it does so along
some of them.

## Main results

* `FarTopology.Excision.CobordismData.TendsToInSobolev.tendstoUniformly_read`: uniform convergence.
* `FarTopology.Excision.CobordismData.TendsToInSobolev.tendsto_leftSide`: the equation.
-/

open scoped Manifold ContDiff NNReal Topology
open Set Filter MeasureTheory InstantonWeb
open FurtherProofs.Orbifold FurtherProofs.Orbifold.Official
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FarTopology.Excision.CobordismData

/-- The members and the limit of a uniformly convergent sequence of bounded functions have one
bound. -/
private theorem exists_norm_le_of_tendstoUniformly {X V : Type*} [NormedAddCommGroup V]
    {f : ℕ → X → V} {g : X → V} (h : TendstoUniformly f g atTop)
    (hf : ∀ n, ∃ C, ∀ x, ‖f n x‖ ≤ C) : ∃ R : ℝ≥0, (∀ n x, ‖f n x‖ ≤ R) ∧ ∀ x, ‖g x‖ ≤ R := by
  choose C hC using hf
  obtain ⟨m, hm⟩ := eventually_atTop.1 (Metric.tendstoUniformly_iff.1 h 1 one_pos)
  obtain ⟨B, hB⟩ := ((finite_Iic m).image C).bddAbove
  have h1 {n : ℕ} (hn : n ≤ m) (x : X) : ‖f n x‖ ≤ B := (hC n x).trans (hB ⟨n, hn, rfl⟩)
  have h2 (x : X) : ‖g x‖ ≤ B + 1 := by
    linarith [norm_le_norm_add_norm_sub' (g x) (f m x), h1 le_rfl x,
      (dist_eq_norm (g x) (f m x)).symm.trans_lt (hm m le_rfl x)]
  have h3 := Real.le_coe_toNNReal (B + 2)
  refine ⟨(B + 2).toNNReal, fun n x => ?_, fun x => by linarith [h2 x]⟩
  rcases le_total n m with hn | hn
  · linarith [h1 hn x]
  · linarith [norm_le_norm_add_norm_sub (g x) (f n x), h2 x,
      (dist_eq_norm (g x) (f n x)).symm.trans_lt (hm n hn x)]

variable {X X' : TwistedLink} {φ : AddSubgroup (signClasses X.Y)}
  {φ' : AddSubgroup (signClasses X'.Y)} {W : Type} [TopologicalSpace W]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W] [T2Space W] [IsManifold (𝓡 4) ∞ W]
  {a : TwistedFloerData X φ} {b : TwistedFloerData X' φ'} {left : ℝ × X.Y → W}
  {right : ℝ × X'.Y → W} {S₄ w₄ : Set W} {φ₄ : AddSubgroup (signClasses W)}
  {E : CobordismData a b left right S₄ w₄ φ₄} {c : MarkedConnection E.atlas univ w₄} {k : ℕ}
  {ψ : ℕ → FrameOneForm E.atlas} {u : FrameOneForm E.atlas}

namespace TendsToInSobolev

/-- Sums of limits. -/
theorem add {ψ' : ℕ → FrameOneForm E.atlas} {u' : FrameOneForm E.atlas}
    (h : E.TendsToInSobolev c k ψ u) (h' : E.TendsToInSobolev c k ψ' u') :
    E.TendsToInSobolev c k (ψ + ψ') (u + u') :=
  ⟨fun n => ⟨GaugeAnalysis.isOneForm_add (h.1 n).1 (h'.1 n).1, (h.1 n).2.add (h'.1 n).2⟩,
    h.2.add (fun n => contDiffOn_of_isOneForm (h.1 n).1)
      (fun n => contDiffOn_of_isOneForm (h'.1 n).1) h'.2⟩

variable {i : E.atlas.Index} {D : Set (Coord 4)}

/-- Convergent sequences are Cauchy sequences. -/
theorem tendsto_normSq_sub (h : E.TendsToInSobolev c k ψ u)
    (hD : CovariantNorm.IsPart E.leftEnd E.rightEnd i D) :
    Tendsto (fun n : ℕ × ℕ => normSq 0 k D (ψ n.1 i - ψ n.2 i)) atTop (𝓝 0) :=
  match hD with
  | .compact h1 h2 => h.2.2.1 i _ h1 h2
  | .left h1 h2 => h.2.2.2.1 _ _ h1 h2
  | .right h1 h2 => h.2.2.2.2 _ _ h1 h2

/-- Smooth limits. -/
theorem tendsto_normSq (h : E.TendsToInSobolev c k ψ u) (hu : c.bundle.IsOneForm u)
    (hD : CovariantNorm.IsPart E.leftEnd E.rightEnd i D) :
    Tendsto (fun n => normSq 0 k D (ψ n i - u i)) atTop (𝓝 0) := by
  have h1 (n : ℕ × ℕ) : ψ n.1 i - u i - (ψ n.2 i - u i) = ψ n.1 i - ψ n.2 i :=
    sub_sub_sub_cancel_right _ _ _
  refine SobolevLimits.tendsto_normSq_zero (E.atlas.isOpen_domain i) hD.subset hD.measurableSet
    (fun n => (contDiffOn_of_isOneForm (h.1 n).1 i).sub (contDiffOn_of_isOneForm hu i))
      (fun z _ => ?_) (fun K hK hKc => ?_) ?_
  · simpa using (h.2.1 i z).sub_const (u i z)
  · simp only [h1]
    exact h.2.2.1 i K hK hKc
  · simp only [h1]
    exact h.tendsto_normSq_sub hD

variable [Nonempty X.Y] [Nonempty X'.Y] {α : MarkedConnection a.atlas univ X.curve}
  {β : MarkedConnection b.atlas univ X'.curve} {hα : E.leftEnd.IsAsymptotic c α (Iic (-2))}
  {hβ : E.rightEnd.IsAsymptotic c β (Ici 2)} {S : ∀ e, SliceTerm (E.slices α β e).quaternions}
  {δ : ℝ} [MeasurableSpace W] [BorelSpace W] [LindelofSpace W]
  {m : (E.bifoldEnds hα hβ).Model E.isOriented E.isConvex S δ} {Q : Perturbation m.bundle}

omit [MeasurableSpace W] [BorelSpace W] in
/-- Forms with compact support over the orbifold. -/
theorem hasCompactSupport_read (h : E.TendsToInSobolev c k ψ u) (n : ℕ) :
    HasCompactSupport (m.read (ψ n)) := by
  obtain ⟨h1, C, hC, h2⟩ := h.1 n
  refine .intro (K := (C : Set (Bifold E.atlas))) hC fun x hx => ?_
  obtain ⟨i, z, rfl, hz⟩ := m.exists_read_eq_zero x
  refine hz _ ?_
  by_cases h3 : z ∈ E.atlas.domain i
  exacts [h2 i z h3 hx, h1.2.1 i z h3]

/-- Convergent sequences over the orbifold. -/
theorem tendsto_orderSize (h : E.TendsToInSobolev c k ψ u) (hδ : 0 ≤ δ) {j : ℕ} (hj : j ≤ k) :
    Tendsto (fun n : ℕ × ℕ => ∫⁻ x, m.bundle.forms.orderSize j (m.read (ψ n.1) - m.read (ψ n.2)) x
      ^ 2 ∂m.frame.volume) atTop (𝓝 0) := by
  simp only [← m.read_sub]
  refine (tendsto_orderSize_iff hδ (m.isFamily_read hδ) j (l := atTop) (u := fun n : ℕ × ℕ =>
    ⟨ψ n.1 - ψ n.2, CovariantNorm.isOneForm_sub (h.1 n.1).1 (h.1 n.2).1⟩)).2 fun i D hD => ?_
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h.tendsto_normSq_sub hD)
    (fun _ => zero_le) fun n => CovariantNorm.normSq_mono hj _ _

/-- **Convergence in `L²_k` is uniform** for `k ≥ 3`. -/
theorem tendstoUniformly_read (h : E.TendsToInSobolev c k ψ u) (hk : 3 ≤ k) (hδ : 0 ≤ δ) :
    TendstoUniformly (fun n => m.read (ψ n)) (m.read u) atTop := by
  obtain ⟨v, hv⟩ := m.ends.exists_tendstoUniformly hk
    (fun n => (m.isConnection_read (h.1 n).1).1) (h.tendsto_orderSize hδ le_rfl)
  refine (funext fun x => tendsto_nhds_unique (hv.tendsto_at x) ?_ : v = m.read u) ▸ hv
  obtain ⟨i, z, -, hz⟩ := m.exists_read_eq_zero x
  let L : (Fin 4 → End3) →ₗ[ℝ] FormSpace := LinearMap.proj x ∘ₗ m.readMap ∘ₗ
    LinearMap.pi fun _ => LinearMap.pi fun _ => LinearMap.id
  have h1 (b : FrameOneForm E.atlas) : m.read b x = L (b i z) :=
    sub_eq_zero.1 ((congrFun (m.read_sub b fun _ _ => b i z) x).symm.trans (hz _ (sub_self _)))
  simp only [h1]
  exact (L.continuous_of_finiteDimensional.tendsto _).comp (h.2.1 i z)

/-- Convergent sequences and their limits have one bound. -/
theorem exists_norm_read_le (h : E.TendsToInSobolev c k ψ u) (hk : 3 ≤ k) (hδ : 0 ≤ δ) :
    ∃ R : ℝ≥0, (∀ n x, ‖m.read (ψ n) x‖ ≤ R) ∧ ∀ x, ‖m.read u x‖ ≤ R :=
  exists_norm_le_of_tendstoUniformly (h.tendstoUniformly_read hk hδ) fun n =>
    ((h.hasCompactSupport_read n).norm.exists_bound_of_continuous
      (m.isConnection_read (h.1 n).1).1.continuous_norm).imp fun _ hC x =>
        (norm_norm _).symm.trans_le (hC x)

/-- **The equation** at connections which are moved by forms that tend to zero. -/
theorem tendsto_leftSide (h : E.TendsToInSobolev c k ψ u) (hk : 3 ≤ k) (hδ : δ = 1)
    (hQ : m.IsTermOf Q.toFun (E.endTerm α β)) (hu : c.bundle.IsOneForm u)
    {B : ℕ → FrameOneForm E.atlas} (hB : ∀ n, c.bundle.IsConnection (B n)) {R : ℝ≥0}
    (hR : ∀ n x, ‖m.read (B n - m.form) x‖ ≤ R)
    (h0 : ∀ i D, CovariantNorm.IsPart E.leftEnd E.rightEnd i D →
      Tendsto (fun n => normSq 0 0 D (E.leftSide α β c (B n) i)) atTop (𝓝 0))
    (hD : CovariantNorm.IsPart E.leftEnd E.rightEnd i D) :
    Tendsto (fun n => normSq 0 0 D (E.leftSide α β c (B n + (ψ n - u)) i)) atTop (𝓝 0) := by
  obtain ⟨R', h1, h2⟩ := h.exists_norm_read_le (m := m) hk (hδ ▸ zero_le_one)
  refine tendsto_leftSide_congr hδ hQ hB (fun n =>
    GaugeAnalysis.isConnection_add (hB n) (CovariantNorm.isOneForm_sub (h.1 n).1 hu))
    (R := R + (R' + R')) (fun n x => (hR n x).trans (by simp)) (fun n x => ?_) (fun i D hD => ?_)
      h0 hD
  · rw [add_sub_cancel_left, m.read_sub, NNReal.coe_add, NNReal.coe_add]
    exact (norm_sub_le_of_le (h1 n x) (h2 x)).trans (by simp)
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h.tendsto_normSq hu hD)
      (fun _ => zero_le) fun n => ?_
    simp only [Pi.add_apply, Pi.sub_apply, add_sub_cancel_left]
    exact CovariantNorm.normSq_mono (by omega) _ _

end TendsToInSobolev

end FarTopology.Excision.CobordismData
