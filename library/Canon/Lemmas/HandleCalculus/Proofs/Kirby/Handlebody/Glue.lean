/-
Closed manifolds glued from two outward domains with homeomorphic frontiers.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Handlebody.Glue.Matching
import Canon.Lemmas.Manifold.LocalDiffeomorphAt
import Canon.Lemmas.Manifold.OpenGluing
import Canon.Lemmas.Manifold.Orientation.Neg
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.Manifold.Orientation.UniformSign
import Canon.Manifold.OrientedManifold

/-!
# Gluing two outward domains

The orbits that reach a compact outward domain form an open manifold.  Two such manifolds whose
domains have homeomorphic connected frontiers are glued along the crossed orbits, a time forwards
on one side being backwards on the other, to a closed connected oriented manifold with a flow
that extends the first flow and the second run backwards.

## Main results

* `HandleCalculus.exists_glued_flows`: the closed manifold.
-/

open Set Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus

/-- Four-dimensional Euclidean space. -/
private abbrev E4 := EuclideanSpace ℝ (Fin 4)

variable {M : Type} [TopologicalSpace M] [ChartedSpace E4 M] [IsManifold (𝓡 4) ∞ M]
  {φ : ℝ → M → M} {W : Set M}
  {M' : Type} [TopologicalSpace M'] [ChartedSpace E4 M'] [IsManifold (𝓡 4) ∞ M']
  {φ' : ℝ → M' → M'} {W' : Set M'}

omit [IsManifold (𝓡 4) ∞ M] in
/-- The orbits that reach a domain form an open invariant set, and a point of one of them off the
domain, or whose orbit is not in its interior all the time, is on a crossed orbit. -/
private theorem reach_spec (hc : ContMDiff (𝓘(ℝ).prod (𝓡 4)) (𝓡 4) ∞ fun p : ℝ × M => φ p.1 p.2)
    (h0 : ∀ x, φ 0 x = x) (hadd : ∀ s t x, φ (s + t) x = φ s (φ t x))
    (hW : IsOutwardDomain (𝓡 4) φ W) :
    IsOpen {x | ∃ t, φ t x ∈ W} ∧ (∀ x, (∃ t, φ t x ∈ W) → ∀ s, ∃ t, φ t (φ s x) ∈ W) ∧
      ∀ x, (∃ t, φ t x ∈ W) → x ∉ interior W → x ∈ exitReach φ W := by
  refine ⟨isOpen_iff_mem_nhds.2 fun x ⟨t, ht⟩ => ?_,
    fun x ⟨t, ht⟩ s => ⟨t - s, by rwa [← hadd, sub_add_cancel]⟩, fun x hx hno => ⟨hx, ?_⟩⟩
  · have hcont : Continuous fun y => φ (t - 1) y :=
      hc.continuous.comp (continuous_const.prodMk continuous_id)
    filter_upwards [(isOpen_interior.preimage hcont).mem_nhds
      (hW.flow_mem_interior_of_lt hc h0 hadd ht (by linarith))] with y hy
    exact ⟨t - 1, interior_subset hy⟩
  · by_contra hall
    push Not at hall
    exact hno (by simpa [h0] using hW.flow_mem_interior_of_lt hc h0 hadd (hall 1) zero_lt_one)

omit [IsManifold (𝓡 4) ∞ M'] in
/-- Crossing from one domain to the other along the matched orbits, the time being reversed. -/
private theorem crossing_spec
    (hc : ContMDiff (𝓘(ℝ).prod (𝓡 4)) (𝓡 4) ∞ fun p : ℝ × M => φ p.1 p.2)
    (h0 : ∀ x, φ 0 x = x) (hadd : ∀ s t x, φ (s + t) x = φ s (φ t x))
    (hW : IsOutwardDomain (𝓡 4) φ W)
    (hc' : ContMDiff (𝓘(ℝ).prod (𝓡 4)) (𝓡 4) ∞ fun p : ℝ × M' => φ' p.1 p.2)
    (h0' : ∀ x, φ' 0 x = x) (hadd' : ∀ s t x, φ' (s + t) x = φ' s (φ' t x))
    (hW' : IsOutwardDomain (𝓡 4) φ' W') {g : M → M'} {g' : M' → M}
    (hg : ∀ x ∈ exitReach φ W, g x ∈ frontier W' ∧ ContMDiffAt (𝓡 4) (𝓡 4) ∞ g x ∧
      (∀ t, g (φ t x) = g x) ∧ g' (g x) = φ (exitTime φ W x) x)
    (hg' : ∀ y ∈ exitReach φ' W', ∀ t, g' (φ' t y) = g' y) {x : M} (hx : x ∈ exitReach φ W) :
    φ' (exitTime φ W x) (g x) ∈ exitReach φ' W' ∧
      exitTime φ' W' (φ' (exitTime φ W x) (g x)) = -exitTime φ W x ∧
      φ (exitTime φ' W' (φ' (exitTime φ W x) (g x))) (g' (φ' (exitTime φ W x) (g x))) = x ∧
      ContMDiffAt (𝓡 4) (𝓡 4) ∞ (fun z => φ' (exitTime φ W z) (g z)) x ∧
      ∀ t, φ' (exitTime φ W (φ t x)) (g (φ t x)) = φ' (-t) (φ' (exitTime φ W x) (g x)) := by
  obtain ⟨hgf, hgs, hgc, hgi⟩ := hg x hx
  obtain ⟨hR, hz⟩ := hW'.mem_exitReach_of_mem_frontier hc' h0' hadd' hgf
  have ht : exitTime φ' W' (φ' (exitTime φ W x) (g x)) = -exitTime φ W x := by
    rw [hW'.exitTime_flow hc' h0' hadd' hR, hz, zero_sub]
  refine ⟨IsOutwardDomain.flow_mem_exitReach hadd' hR _, ht, ?_,
    hc'.contMDiffAt.comp x ((hW.contMDiffAt_exitTime hc h0 hadd hx).prodMk hgs), fun t => ?_⟩
  · rw [ht, hg' _ hR, hgi, ← hadd, neg_add_cancel, h0]
  · rw [hW.exitTime_flow hc h0 hadd hx, hgc, ← hadd']
    congr 1
    ring

/-- A map into an open subset is smooth where it is smooth into the manifold. -/
private theorem contMDiffAt_opens_mk {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
    [ChartedSpace H X] {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] {H₁ : Type*}
    [TopologicalSpace H₁] {J : ModelWithCorners ℝ E₁ H₁} {P : Type*} [TopologicalSpace P]
    [ChartedSpace H₁ P] {U : TopologicalSpace.Opens X} {f : P → U} {z : P}
    (h : ContMDiffAt J I ∞ (fun w => (f w : X)) z) : ContMDiffAt J I ∞ f z := by
  have hf : ContinuousAt f z := IsInducing.subtypeVal.continuousAt_iff.2 h.continuousAt
  have hi := Manifold.isLocalDiffeomorph_subtype_val (I := I) (n := ∞) U (f z)
  refine (ContMDiffAt.comp z hi.localInverse_contMDiffAt h).congr_of_eventuallyEq ?_
  exact (hi.localInverse_eventuallyEq_left.comp_tendsto hf).mono fun w hw => hw.symm

/-- A map of the glued space, followed along each inclusion, is smooth in the point and the
time. -/
private theorem contMDiffAt_glued {A B : Type} [TopologicalSpace A] [ChartedSpace E4 A]
    [TopologicalSpace B] [ChartedSpace E4 B] {i : A → B} {f : ℝ → A → A} {F : ℝ → B → B} {a : A}
    {t : ℝ} {s : ℝ → ℝ} (hi : ∀ a, IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ i a)
    (hf : ContMDiff (𝓘(ℝ).prod (𝓡 4)) (𝓡 4) ∞ fun p : ℝ × A => f p.1 p.2)
    (hs : ContDiff ℝ ∞ s) (h : ∀ t a, F t (i a) = i (f (s t) a)) :
    ContMDiffAt (𝓘(ℝ).prod (𝓡 4)) (𝓡 4) ∞ (fun p : ℝ × B => F p.1 p.2) (t, i a) := by
  have hl : (hi a).localInverse (i a) = a :=
    (hi a).localInverse_left_inv (hi a).localInverse_mem_target
  have hp : ContMDiffAt (𝓘(ℝ).prod (𝓡 4)) (𝓘(ℝ).prod (𝓡 4)) ∞
      (fun p : ℝ × B => (s p.1, (hi a).localInverse p.2)) (t, i a) :=
    (hs.contMDiff.contMDiffAt.comp _ contMDiffAt_fst).prodMk
      ((hi a).localInverse_contMDiffAt.comp (t, i a) contMDiffAt_snd)
  refine (((hi _).contMDiffAt.comp _ (hf.contMDiffAt.comp _ hp))).congr_of_eventuallyEq ?_
  have hev := (hi a).localInverse_eventuallyEq_right.comp_tendsto
    (continuous_snd.tendsto ((t, i a) : ℝ × B))
  refine hev.mono fun p hp => ?_
  show F p.1 p.2 = i (f (s p.1) ((hi a).localInverse p.2))
  rw [← h]
  exact congrArg (F p.1) hp.symm

/-- **Gluing two outward domains.** Two compact connected outward domains of oriented 4-manifolds
with homeomorphic connected frontiers make a closed connected oriented 4-manifold with a flow
that extends the first flow and the second run backwards. -/
theorem exists_glued_flows {X₁ X₂ : Manifold.OrientedManifold.{0} (𝓡 4)}
    {φ₁ : ℝ → X₁.carrier → X₁.carrier} {φ₂ : ℝ → X₂.carrier → X₂.carrier}
    (hc₁ : ContMDiff (𝓘(ℝ).prod (𝓡 4)) (𝓡 4) ∞ fun p : ℝ × X₁.carrier => φ₁ p.1 p.2)
    (h0₁ : ∀ x, φ₁ 0 x = x) (ha₁ : ∀ s t x, φ₁ (s + t) x = φ₁ s (φ₁ t x))
    (hc₂ : ContMDiff (𝓘(ℝ).prod (𝓡 4)) (𝓡 4) ∞ fun p : ℝ × X₂.carrier => φ₂ p.1 p.2)
    (h0₂ : ∀ x, φ₂ 0 x = x) (ha₂ : ∀ s t x, φ₂ (s + t) x = φ₂ s (φ₂ t x))
    {W₁ : Set X₁.carrier} {W₂ : Set X₂.carrier}
    (hK₁ : IsCompact W₁) (hW₁ : IsOutwardDomain (𝓡 4) φ₁ W₁)
    (hK₂ : IsCompact W₂) (hW₂ : IsOutwardDomain (𝓡 4) φ₂ W₂)
    (hn₁ : IsConnected W₁) (hn₂ : IsConnected W₂) (hF : IsConnected (frontier W₁))
    (h : ↥(frontier W₁) ≃ₜ ↥(frontier W₂)) :
    ∃ (X : Manifold.OrientedManifold.{0} (𝓡 4)) (Φ : ℝ → X.carrier → X.carrier)
      (i₁ : X₁.carrier → X.carrier) (i₂ : X₂.carrier → X.carrier),
      CompactSpace X.carrier ∧ ConnectedSpace X.carrier ∧
      ContMDiff (𝓘(ℝ).prod (𝓡 4)) (𝓡 4) ∞ (fun p : ℝ × X.carrier => Φ p.1 p.2) ∧
      (∀ x, Φ 0 x = x) ∧ (∀ s t x, Φ (s + t) x = Φ s (Φ t x)) ∧
      (∀ x, (∃ t, φ₁ t x ∈ W₁) → IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ i₁ x ∧
        X₁.orientation.PreservesAt X.orientation i₁ x ∧ ∀ t, i₁ (φ₁ t x) = Φ t (i₁ x)) ∧
      (∀ x, (∃ t, φ₂ t x ∈ W₂) → IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ i₂ x ∧
        ∀ t, i₂ (φ₂ t x) = Φ (-t) (i₂ x)) ∧
      InjOn i₁ {x | ∃ t, φ₁ t x ∈ W₁} ∧ InjOn i₂ {x | ∃ t, φ₂ t x ∈ W₂} ∧
      i₁ '' W₁ ∪ i₂ '' W₂ = univ ∧ i₁ '' W₁ ∩ i₂ '' W₂ = i₁ '' frontier W₁ := by
  classical
  obtain ⟨w₁, hw₁⟩ := hn₁.nonempty
  obtain ⟨w₂, hw₂⟩ := hn₂.nonempty
  have : Nonempty X₁.carrier := ⟨w₁⟩
  have : Nonempty X₂.carrier := ⟨w₂⟩
  obtain ⟨g, g', hg, hg'⟩ := exists_frontierMatching hc₁ h0₁ ha₁ hW₁ hc₂ h0₂ ha₂ hW₂ h
  have hcr := fun x (hx : x ∈ exitReach φ₁ W₁) =>
    crossing_spec hc₁ h0₁ ha₁ hW₁ hc₂ h0₂ ha₂ hW₂ hg (fun y hy => (hg' y hy).2.2.1) hx
  have hcr' := fun y (hy : y ∈ exitReach φ₂ W₂) =>
    crossing_spec hc₂ h0₂ ha₂ hW₂ hc₁ h0₁ ha₁ hW₁ hg' (fun x hx => (hg x hx).2.2.1) hy
  obtain ⟨ho₁, hinv₁, hout₁⟩ := reach_spec hc₁ h0₁ ha₁ hW₁
  obtain ⟨ho₂, hinv₂, hout₂⟩ := reach_spec hc₂ h0₂ ha₂ hW₂
  let O₁ : TopologicalSpace.Opens X₁.carrier := ⟨{x | ∃ t, φ₁ t x ∈ W₁}, ho₁⟩
  let O₂ : TopologicalSpace.Opens X₂.carrier := ⟨{x | ∃ t, φ₂ t x ∈ W₂}, ho₂⟩
  have hWO₁ : ∀ x ∈ W₁, x ∈ O₁ := fun x hx => ⟨0, by rwa [h0₁]⟩
  have hWO₂ : ∀ x ∈ W₂, x ∈ O₂ := fun x hx => ⟨0, by rwa [h0₂]⟩
  let σ : O₁ → O₂ := fun x => if hx : (x : X₁.carrier) ∈ exitReach φ₁ W₁ then
    ⟨φ₂ (exitTime φ₁ W₁ x) (g x), (hcr x hx).1.1⟩ else ⟨w₂, hWO₂ w₂ hw₂⟩
  let τ : O₂ → O₁ := fun y => if hy : (y : X₂.carrier) ∈ exitReach φ₂ W₂ then
    ⟨φ₁ (exitTime φ₂ W₂ y) (g' y), (hcr' y hy).1.1⟩ else ⟨w₁, hWO₁ w₁ hw₁⟩
  have hσ : ∀ (x : O₁), (x : X₁.carrier) ∈ exitReach φ₁ W₁ →
      (σ x : X₂.carrier) = φ₂ (exitTime φ₁ W₁ x) (g x) :=
    fun x hx => congrArg Subtype.val (dif_pos hx)
  have hτ : ∀ (y : O₂), (y : X₂.carrier) ∈ exitReach φ₂ W₂ →
      (τ y : X₁.carrier) = φ₁ (exitTime φ₂ W₂ y) (g' y) :=
    fun y hy => congrArg Subtype.val (dif_pos hy)
  have hU : IsOpen {x : O₁ | (x : X₁.carrier) ∈ exitReach φ₁ W₁} :=
    (hW₁.isOpen_exitReach hc₁ h0₁ ha₁).preimage continuous_subtype_val
  have hV : IsOpen {y : O₂ | (y : X₂.carrier) ∈ exitReach φ₂ W₂} :=
    (hW₂.isOpen_exitReach hc₂ h0₂ ha₂).preimage continuous_subtype_val
  have hσs : ∀ x : O₁, (x : X₁.carrier) ∈ exitReach φ₁ W₁ →
      ContMDiffAt (𝓡 4) (𝓡 4) ∞ σ x := fun x hx => by
    refine contMDiffAt_opens_mk (((hcr x hx).2.2.2.1.comp x
      (contMDiff_subtype_val x)).congr_of_eventuallyEq ?_)
    filter_upwards [hU.mem_nhds hx] with z hz using hσ z hz
  have hτs : ∀ y : O₂, (y : X₂.carrier) ∈ exitReach φ₂ W₂ →
      ContMDiffAt (𝓡 4) (𝓡 4) ∞ τ y := fun y hy => by
    refine contMDiffAt_opens_mk (((hcr' y hy).2.2.2.1.comp y
      (contMDiff_subtype_val y)).congr_of_eventuallyEq ?_)
    filter_upwards [hV.mem_nhds hy] with z hz using hτ z hz
  let D : Manifold.OpenGluing O₁ O₂ :=
    { U := ⟨_, hU⟩
      V := ⟨_, hV⟩
      σ := σ
      τ := τ
      σ_mem := fun x hx => by
        show (σ x : X₂.carrier) ∈ exitReach φ₂ W₂
        rw [hσ x hx]; exact (hcr x hx).1
      τ_mem := fun y hy => by
        show (τ y : X₁.carrier) ∈ exitReach φ₁ W₁
        rw [hτ y hy]; exact (hcr' y hy).1
      τ_σ := fun x hx => Subtype.ext (by
        rw [hτ _ (by rw [hσ x hx]; exact (hcr x hx).1), hσ x hx]; exact (hcr x hx).2.2.1)
      σ_τ := fun y hy => Subtype.ext (by
        rw [hσ _ (by rw [hτ y hy]; exact (hcr' y hy).1), hτ y hy]; exact (hcr' y hy).2.2.1)
      continuousOn_σ := fun x hx => (hσs x hx).continuousAt.continuousWithinAt
      continuousOn_τ := fun y hy => (hτs y hy).continuousAt.continuousWithinAt }
  have hD : D.IsSmooth (𝓡 4) ∞ := ⟨fun x hx => hσs x hx, fun y hy => hτs y hy⟩
  have hD1 : D.IsSmooth (𝓡 4) 1 :=
    ⟨fun x hx => (hσs x hx).of_le (by simp), fun y hy => (hτs y hy).of_le (by simp)⟩
  have hmani : IsManifold (𝓡 4) ∞ D.Space := Manifold.OpenGluing.isManifold hD
  have hmani1 : IsManifold (𝓡 4) 1 D.Space := IsManifold.of_le (n := ∞) (by simp)
  -- the crossed orbits are connected, so the crossing has one sign
  have hUc : IsPreconnected (D.U : Set O₁) := by
    have : PreconnectedSpace ↥(frontier W₁) := Subtype.preconnectedSpace hF.isPreconnected
    let o : ℝ × ↥(frontier W₁) → O₁ := fun p => ⟨φ₁ p.1 p.2,
      hinv₁ p.2 (hWO₁ _ (hW₁.isClosed.frontier_subset p.2.2)) p.1⟩
    have hoc : Continuous o := (hc₁.continuous.comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _
    convert isPreconnected_range hoc using 1
    ext x
    constructor
    · intro hx
      refine ⟨(-exitTime φ₁ W₁ x,
        ⟨_, hW₁.flow_exitTime_mem_frontier hc₁ h0₁ ha₁ hx⟩), Subtype.ext ?_⟩
      show φ₁ (-exitTime φ₁ W₁ x) (φ₁ (exitTime φ₁ W₁ x) x) = x
      rw [← ha₁, neg_add_cancel, h0₁]
    · rintro ⟨⟨t, p⟩, rfl⟩
      exact IsOutwardDomain.flow_mem_exitReach ha₁
        (hW₁.mem_exitReach_of_mem_frontier hc₁ h0₁ ha₁ p.2).1 t
  have hσl : ∀ x ∈ (D.U : Set O₁), IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ σ x := fun x hx =>
    ⟨{ toFun := σ
       invFun := τ
       source := D.U
       target := D.V
       map_source' := D.σ_mem
       map_target' := D.τ_mem
       left_inv' := D.τ_σ
       right_inv' := D.σ_τ
       open_source := D.U.isOpen
       open_target := D.V.isOpen
       contMDiffOn_toFun := fun z hz => (hσs z hz).contMDiffWithinAt
       contMDiffOn_invFun := fun z hz => (hτs z hz).contMDiffWithinAt }, hx, fun _ _ => rfl⟩
  obtain ⟨o₂, ho⟩ : ∃ o₂ : Manifold.Orientation (𝓡 4) O₂,
      ∀ x ∈ D.U, (X₁.orientation.restrictOpens O₁).PreservesAt o₂ D.σ x := by
    rcases Manifold.Orientation.forall_preservesAt_or_forall_neg
      (X₁.orientation.restrictOpens O₁) (X₂.orientation.restrictOpens O₂) (n := ∞) (by simp)
      hUc hσl with h | h
    · exact ⟨_, h⟩
    · exact ⟨_, h⟩
  obtain ⟨oS, hoS, -⟩ := Manifold.OpenGluing.exists_orientation hD1 _ o₂ ho
  -- sides of the domains on the glued orbits
  have hside : ∀ x : O₁, x ∈ D.U →
      (((x : X₁.carrier) ∈ W₁ ↔ 0 ≤ exitTime φ₁ W₁ x) ∧
        ((x : X₁.carrier) ∈ interior W₁ ↔ 0 < exitTime φ₁ W₁ x)) ∧
      (((σ x : X₂.carrier) ∈ W₂ ↔ exitTime φ₁ W₁ x ≤ 0) ∧
        ((σ x : X₂.carrier) ∈ interior W₂ ↔ exitTime φ₁ W₁ x < 0)) := fun x hx => by
    refine ⟨hW₁.mem_iff_nonneg hc₁ h0₁ ha₁ hx, ?_⟩
    have h := hW₂.mem_iff_nonneg hc₂ h0₂ ha₂ (hcr x hx).1
    rw [hσ x hx]
    rwa [(hcr x hx).2.1, neg_nonneg, Left.neg_pos_iff] at h
  have : T2Space D.Space := D.t2Space fun x y hx hy => by
    refine ⟨Subtype.val ⁻¹' interior W₁, Subtype.val ⁻¹' interior W₂,
      isOpen_interior.preimage continuous_subtype_val,
      isOpen_interior.preimage continuous_subtype_val,
      by_contra fun h => hx (hout₁ x x.2 h), by_contra fun h => hy (hout₂ y y.2 h),
      fun z hz hzU hσz => ?_⟩
    obtain ⟨⟨-, h1⟩, -, h2⟩ := hside z hzU
    linarith [h1.1 hz, h2.1 hσz]
  have hcover : ∀ x : O₁, (x : X₁.carrier) ∈ W₁ ∨ (x ∈ D.U ∧ (σ x : X₂.carrier) ∈ W₂) := fun x => by
    refine or_iff_not_imp_left.2 fun hx => ?_
    have hR : x ∈ D.U := hout₁ x x.2 fun h => hx (interior_subset h)
    exact ⟨hR, (hside x hR).2.1.2 (le_of_not_ge fun h => hx ((hside x hR).1.1.2 h))⟩
  have hcover' : ∀ y : O₂, (y : X₂.carrier) ∈ W₂ ∨ (y ∈ D.V ∧ (τ y : X₁.carrier) ∈ W₁) :=
    fun y => by
    refine or_iff_not_imp_left.2 fun hy => ?_
    have hR : y ∈ D.V := hout₂ y y.2 fun h => hy (interior_subset h)
    obtain ⟨⟨h1, -⟩, h2, -⟩ := hside (τ y) (D.τ_mem y hR)
    rw [show σ (τ y) = y from D.σ_τ y hR] at h2
    exact ⟨hR, h1.2 (le_of_not_ge fun h => hy (h2.2 h))⟩
  have hK : CompactSpace D.Space := D.compactSpace
    (K₁ := Subtype.val ⁻¹' W₁) (K₂ := Subtype.val ⁻¹' W₂)
    (IsInducing.subtypeVal.isCompact_preimage' hK₁ fun x hx => ⟨⟨x, hWO₁ x hx⟩, rfl⟩)
    (IsInducing.subtypeVal.isCompact_preimage' hK₂ fun x hx => ⟨⟨x, hWO₂ x hx⟩, rfl⟩)
    hcover hcover'
  have : SecondCountableTopology D.Space := ChartedSpace.secondCountable_of_sigmaCompact E4 _
  -- the flow
  let f₁ : ℝ → O₁ → O₁ := fun t x => ⟨φ₁ t x, hinv₁ x x.2 t⟩
  let f₂ : ℝ → O₂ → O₂ := fun t y => ⟨φ₂ t y, hinv₂ y y.2 t⟩
  have hf₁ : ContMDiff (𝓘(ℝ).prod (𝓡 4)) (𝓡 4) ∞ fun p : ℝ × O₁ => f₁ p.1 p.2 :=
    fun p => contMDiffAt_opens_mk (hc₁.contMDiffAt.comp p
      (contMDiffAt_fst.prodMk ((contMDiff_subtype_val p.2).comp p contMDiffAt_snd)))
  have hf₂ : ContMDiff (𝓘(ℝ).prod (𝓡 4)) (𝓡 4) ∞ fun p : ℝ × O₂ => f₂ p.1 p.2 :=
    fun p => contMDiffAt_opens_mk (hc₂.contMDiffAt.comp p
      (contMDiffAt_fst.prodMk ((contMDiff_subtype_val p.2).comp p contMDiffAt_snd)))
  let Φ : ℝ → D.Space → D.Space := fun t p =>
    p.val.elim (fun x => D.inl (f₁ t x)) fun y => D.inr (f₂ (-t) y.1)
  have hΦl : ∀ t x, Φ t (D.inl x) = D.inl (f₁ t x) := fun t x => rfl
  have hΦr : ∀ t y, Φ t (D.inr y) = D.inr (f₂ (-t) y) := fun t y => by
    by_cases hy : y ∈ D.V
    · have hx := D.τ_mem y hy
      have hy' : (f₂ (-t) y : O₂) = σ (f₁ t (τ y)) := Subtype.ext <| by
        rw [hσ _ (IsOutwardDomain.flow_mem_exitReach ha₁ hx t)]
        show φ₂ (-t) (y : X₂.carrier) =
          φ₂ (exitTime φ₁ W₁ (φ₁ t (τ y : X₁.carrier))) (g (φ₁ t (τ y : X₁.carrier)))
        rw [(hcr _ hx).2.2.2.2 t, ← hσ _ hx, show σ (τ y) = y from D.σ_τ y hy]
      rw [D.inr_of_mem hy, hΦl, hy']
      exact (D.inr_σ (IsOutwardDomain.flow_mem_exitReach ha₁ hx t)).symm
    · rw [D.inr_of_notMem hy]
      rfl
  have hΦs : ContMDiff (𝓘(ℝ).prod (𝓡 4)) (𝓡 4) ∞ fun p : ℝ × D.Space => Φ p.1 p.2 := by
    rintro ⟨t, p⟩
    obtain ⟨a | b, rfl⟩ := D.surjective_proj p
    · exact contMDiffAt_glued (i := D.inl) (a := a)
        (Manifold.OpenGluing.isLocalDiffeomorphAt_inl hD) hf₁ contDiff_id hΦl
    · exact contMDiffAt_glued (i := D.inr) (a := b)
        (Manifold.OpenGluing.isLocalDiffeomorphAt_inr hD) hf₂ contDiff_neg hΦr
  -- the two inclusions
  let i₁ : X₁.carrier → D.Space := fun x =>
    if hx : x ∈ O₁ then D.inl ⟨x, hx⟩ else D.inl ⟨w₁, hWO₁ w₁ hw₁⟩
  let i₂ : X₂.carrier → D.Space := fun y =>
    if hy : y ∈ O₂ then D.inr ⟨y, hy⟩ else D.inl ⟨w₁, hWO₁ w₁ hw₁⟩
  have hi₁ : ∀ x : O₁, i₁ x = D.inl x := fun x => dif_pos x.2
  have hi₂ : ∀ y : O₂, i₂ y = D.inr y := fun y => dif_pos y.2
  have hl₁ : ∀ x : O₁, IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ i₁ x := fun x =>
    Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq
      (Manifold.isLocalDiffeomorph_subtype_val (I := 𝓡 4) (n := ∞) O₁ x)
      (Manifold.OpenGluing.isLocalDiffeomorphAt_inl hD x) (Eventually.of_forall hi₁)
  have hl₂ : ∀ y : O₂, IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ i₂ y := fun y =>
    Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq
      (Manifold.isLocalDiffeomorph_subtype_val (I := 𝓡 4) (n := ∞) O₂ y)
      (Manifold.OpenGluing.isLocalDiffeomorphAt_inr hD y) (Eventually.of_forall hi₂)
  have hpres : ∀ x : O₁, X₁.orientation.PreservesAt oS i₁ x := fun x => by
    have hcomp : (X₁.orientation.restrictOpens O₁).PreservesAt oS (i₁ ∘ Subtype.val) x := by
      rw [show i₁ ∘ (Subtype.val : O₁ → X₁.carrier) = D.inl from funext hi₁]
      exact hoS x
    exact Manifold.Orientation.PreservesAt.of_comp_right
      (Manifold.Orientation.restrictOpens_preserves X₁.orientation O₁ x) hcomp
      ((hl₁ x).mdifferentiableAt (by simp))
      ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
  have hunion : i₁ '' W₁ ∪ i₂ '' W₂ = univ := eq_univ_of_forall fun p => by
    obtain ⟨a | b, rfl⟩ := D.surjective_proj p
    · rcases hcover a with ha | ⟨haU, ha⟩
      · exact Or.inl ⟨a, ha, hi₁ a⟩
      · exact Or.inr ⟨σ a, ha, (hi₂ _).trans (D.inr_σ haU)⟩
    · rcases hcover' b with hb | ⟨hbV, hb⟩
      · exact Or.inr ⟨b, hb, hi₂ b⟩
      · exact Or.inl ⟨τ b, hb, (hi₁ _).trans (D.inr_of_mem hbV).symm⟩
  have hfr : ∀ p ∈ frontier W₁, ∃ q ∈ W₂, i₂ q = i₁ p := fun p hp => by
    obtain ⟨hR, hz⟩ := hW₁.mem_exitReach_of_mem_frontier hc₁ h0₁ ha₁ hp
    let a : O₁ := ⟨p, hWO₁ p (hW₁.isClosed.frontier_subset hp)⟩
    exact ⟨σ a, (hside a hR).2.1.2 hz.le,
      (hi₂ _).trans ((D.inr_σ (x := a) hR).trans (hi₁ a).symm)⟩
  have hinter : i₁ '' W₁ ∩ i₂ '' W₂ = i₁ '' frontier W₁ := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨⟨x, hx, rfl⟩, ⟨y, hy, hyx⟩⟩
      have he : D.inl ⟨x, hWO₁ x hx⟩ = D.inr ⟨y, hWO₂ y hy⟩ :=
        ((hi₁ ⟨x, hWO₁ x hx⟩).symm.trans hyx.symm).trans (hi₂ ⟨y, hWO₂ y hy⟩)
      obtain ⟨hU', hσy⟩ := D.inl_eq_inr_iff.1 he
      obtain ⟨⟨h1, h1'⟩, h2, -⟩ := hside _ hU'
      rw [show σ ⟨x, hWO₁ x hx⟩ = ⟨y, hWO₂ y hy⟩ from hσy] at h2
      exact ⟨x, ⟨subset_closure hx, fun hi => absurd (h1'.1 hi) (not_lt.2 (h2.1 hy))⟩, rfl⟩
    · rintro _ ⟨p, hp, rfl⟩
      obtain ⟨q, hq, hqp⟩ := hfr p hp
      exact ⟨⟨p, hW₁.isClosed.frontier_subset hp, rfl⟩, q, hq, hqp⟩
  have hconn : IsConnected (i₁ '' W₁ ∪ i₂ '' W₂) := by
    refine IsConnected.union ?_
      (hn₁.image _ fun x hx => (hl₁ ⟨x, hWO₁ x hx⟩).contMDiffAt.continuousAt.continuousWithinAt)
      (hn₂.image _ fun y hy => (hl₂ ⟨y, hWO₂ y hy⟩).contMDiffAt.continuousAt.continuousWithinAt)
    rw [hinter]
    exact hF.nonempty.image _
  let X : Manifold.OrientedManifold.{0} (𝓡 4) := { carrier := D.Space, orientation := oS }
  refine ⟨X, Φ, i₁, i₂, hK, ?_, hΦs, fun p => ?_, fun s t p => ?_, fun x hx => ?_, fun y hy => ?_,
    fun x hx x' hx' e => ?_, fun y hy y' hy' e => ?_, hunion, hinter⟩
  · exact connectedSpace_iff_univ.2 (hunion ▸ hconn)
  · obtain ⟨a | b, rfl⟩ := D.surjective_proj p
    · exact (hΦl 0 a).trans (congrArg D.inl (Subtype.ext (h0₁ a)))
    · exact (hΦr 0 b).trans (congrArg D.inr (Subtype.ext (by
        show φ₂ (-0) (b : X₂.carrier) = b
        rw [neg_zero, h0₂])))
  · obtain ⟨a | b, rfl⟩ := D.surjective_proj p
    · show Φ (s + t) (D.inl a) = Φ s (Φ t (D.inl a))
      rw [hΦl, hΦl, hΦl]
      exact congrArg D.inl (Subtype.ext (ha₁ s t a))
    · show Φ (s + t) (D.inr b) = Φ s (Φ t (D.inr b))
      rw [hΦr, hΦr, hΦr]
      exact congrArg D.inr (Subtype.ext (by
        show φ₂ (-(s + t)) (b : X₂.carrier) = φ₂ (-s) (φ₂ (-t) b)
        rw [← ha₂, neg_add]))
  · exact ⟨hl₁ ⟨x, hx⟩, hpres ⟨x, hx⟩, fun t =>
      (hi₁ (f₁ t ⟨x, hx⟩)).trans ((hΦl t ⟨x, hx⟩).symm.trans (congrArg (Φ t) (hi₁ ⟨x, hx⟩).symm))⟩
  · refine ⟨hl₂ ⟨y, hy⟩, fun t => (hi₂ (f₂ t ⟨y, hy⟩)).trans ?_⟩
    rw [show i₂ y = D.inr ⟨y, hy⟩ from hi₂ ⟨y, hy⟩, hΦr, neg_neg]
  · exact congrArg Subtype.val
      (D.inl_injective ((hi₁ ⟨x, hx⟩).symm.trans (e.trans (hi₁ ⟨x', hx'⟩))))
  · exact congrArg Subtype.val
      (D.inr_injective ((hi₂ ⟨y, hy⟩).symm.trans (e.trans (hi₂ ⟨y', hy'⟩))))

end HandleCalculus

end
