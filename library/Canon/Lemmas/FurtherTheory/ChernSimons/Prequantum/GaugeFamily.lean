/-
Gauge transformations between smooth families of flat connections with equal classes.
-/
import Canon.Lemmas.FurtherTheory.ChernSimons.Prequantum.GaugeGluing
import Canon.Lemmas.LieGroup.ConjugatorFamily
import Canon.Lemmas.Manifold.LieGroupModel

/-!
# Families of gauge transformations

Two smooth families of flat connections that are gauge equivalent at every parameter are, near a
parameter where the stabiliser consists of the locally constant central gauge transformations,
gauge equivalent by a smooth family of gauge transformations: on a finite cover with horizontal
sections of both families the gauge transformations become constants, and these can be chosen
smoothly.

## Main results

* `ChernSimons.SurfaceBundle.exists_gaugeFamily`: the smooth family of gauge transformations.
-/

open Bundle MulOpposite Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace ChernSimons.SurfaceBundle

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [IsTopologicalGroup G] {P : SurfaceBundle I G}
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

variable [T2Space G] [CompactSpace G] [FiniteDimensional ℝ V]

omit [FiniteDimensional ℝ E] [T2Space G] [CompactSpace G] [FiniteDimensional ℝ V]
  [IsTopologicalGroup G] in
/-- The changes of a family of sections at a point are smooth in the parameter. -/
private theorem contMDiff_transition {U U' : Set P.surface.carrier}
    {s s' : V × P.surface.carrier → P.bundle.E}
    (hs : ContMDiffOn (𝓘(ℝ, V).prod (𝓡 2)) P.IQ ∞ s (univ ×ˢ U))
    (hs' : ContMDiffOn (𝓘(ℝ, V).prod (𝓡 2)) P.IQ ∞ s' (univ ×ˢ U'))
    {y : P.surface.carrier} (hy : y ∈ U) (hy' : y ∈ U') {g : V → G}
    (hg : ∀ v, op (g v) • s (v, y) = s' (v, y)) : ContMDiff 𝓘(ℝ, V) I ∞ g := fun v => by
  have hc : ∀ {W : Set P.surface.carrier} {t : V × P.surface.carrier → P.bundle.E},
      ContMDiffOn (𝓘(ℝ, V).prod (𝓡 2)) P.IQ ∞ t (univ ×ˢ W) → y ∈ W →
      ContMDiffWithinAt 𝓘(ℝ, V) P.IQ ∞ (fun u => t (u, y)) univ v := fun ht hyW =>
    (ht (v, y) (mk_mem_prod (mem_univ v) hyW)).comp v (f := fun u : V => (u, y))
      ((contMDiff_id.prodMk contMDiff_const).contMDiffAt.contMDiffWithinAt)
      fun u _ => mk_mem_prod (mem_univ u) hyW
  exact (contMDiffWithinAt_univ).1
    (contMDiffWithinAt_of_smul_eq (hc hs hy) (hc hs' hy') (mem_univ v) fun u _ => hg u)

/-- **Families of gauge transformations.** Smooth families of flat connections that are gauge
equivalent at every parameter are gauge equivalent by a smooth family near a parameter where the
stabiliser is the locally constant central gauge transformations. -/
theorem exists_gaugeFamily {γ γ' : V → P.Connection} (hγ : P.IsSmoothFamily γ)
    (hγ' : P.IsSmoothFamily γ')
    (hflat : ∀ v, (γ v).1 ∈ P.bundle.flatConnections I P.IQ P.isSmooth)
    (hflat' : ∀ v, (γ' v).1 ∈ P.bundle.flatConnections I P.IQ P.isSmooth)
    (hpull : ∀ v, ∃ φ : P.Gauge, P.IsPullback φ (γ' v) (γ v)) (v₀ : V)
    (hstab : ∀ φ : P.Gauge, P.IsPullback φ (γ' v₀) (γ' v₀) → P.IsLocallyConstantCentral φ) :
    ∃ O : Set V, IsOpen O ∧ v₀ ∈ O ∧ ∃ φ : V → P.Gauge,
      ContMDiffOn (𝓘(ℝ, V).prod P.IQ) P.IQ ∞
        (fun z : V × P.bundle.E => (φ z.1).toDiffeomorph z.2) (O ×ˢ univ) ∧
      ∀ v ∈ O, P.IsPullback (φ v) (γ' v) (γ v) := by
  classical
  -- a finite cover with horizontal sections of both families
  choose q hq using P.bundle.surjective_proj
  choose U hUo hxU hUc hsec using exists_horizontalFamily hγ hflat
  choose U' hU'o hxU' hU'c hsec' using exists_horizontalFamily hγ' hflat'
  choose s hs hs0 hsh using fun x => hsec x (q x) (hq x)
  choose s' hs' hs'0 hsh' using fun x => hsec' x (q x) (hq x)
  have : LocallyConnectedSpace P.surface.carrier :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) _
  let W : P.surface.carrier → Set P.surface.carrier := fun x => connectedComponentIn (U x ∩ U' x) x
  have hWo : ∀ x, IsOpen (W x) := fun x => ((hUo x).inter (hU'o x)).connectedComponentIn
  have hxW : ∀ x, x ∈ W x := fun x => mem_connectedComponentIn ⟨hxU x, hxU' x⟩
  have hWc : ∀ x, IsPreconnected (W x) := fun x => isPreconnected_connectedComponentIn
  have hWU : ∀ x, W x ⊆ U x ∩ U' x := fun x => connectedComponentIn_subset _ _
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover W hWo
    (fun x _ => mem_iUnion.2 ⟨x, hxW x⟩)
  have hcov : ∀ y, ∃ i : t, y ∈ W i := fun y => by
    obtain ⟨x, hx, hy⟩ := mem_iUnion₂.1 (ht (mem_univ y))
    exact ⟨⟨x, hx⟩, hy⟩
  have hT : ∀ (i : t), ContMDiffOn (𝓘(ℝ, V).prod (𝓡 2)) P.IQ ∞ (s i) (univ ×ˢ W i) := fun i =>
    (hs i).mono (prod_mono_right fun y hy => (hWU i hy).1)
  have hT' : ∀ (i : t), ContMDiffOn (𝓘(ℝ, V).prod (𝓡 2)) P.IQ ∞ (s' i) (univ ×ˢ W i) := fun i =>
    (hs' i).mono (prod_mono_right fun y hy => (hWU i hy).2)
  have hH : ∀ (i : t) v, P.IsHorizontalSection (γ v) (W i) fun y => s i (v, y) := fun i v =>
    (hsh i v).mono (fun y hy => (hWU i hy).1) (hWo i)
  have hH' : ∀ (i : t) v, P.IsHorizontalSection (γ' v) (W i) fun y => s' i (v, y) := fun i v =>
    (hsh' i v).mono (fun y hy => (hWU i hy).2) (hWo i)
  -- the changes of the sections
  let κ := {p : (t × t) × P.surface.carrier // p.2 ∈ W p.1.1 ∧ p.2 ∈ W p.1.2}
  choose g hg using fun (e : κ) (v : V) => P.bundle.exists_smul_eq
    (p := s e.1.1.1 (v, e.1.2)) (q := s e.1.1.2 (v, e.1.2))
    (((hH _ v).2.2.1 _ e.2.1).trans ((hH _ v).2.2.1 _ e.2.2).symm)
  choose g' hg' using fun (e : κ) (v : V) => P.bundle.exists_smul_eq
    (p := s' e.1.1.1 (v, e.1.2)) (q := s' e.1.1.2 (v, e.1.2))
    (((hH' _ v).2.2.1 _ e.2.1).trans ((hH' _ v).2.2.1 _ e.2.2).symm)
  have hgs : ∀ e, ContMDiff 𝓘(ℝ, V) I ∞ (g e) := fun e =>
    contMDiff_transition (hT e.1.1.1) (hT e.1.1.2) e.2.1 e.2.2 (hg e)
  have hgs' : ∀ e, ContMDiff 𝓘(ℝ, V) I ∞ (g' e) := fun e =>
    contMDiff_transition (hT' e.1.1.1) (hT' e.1.1.2) e.2.1 e.2.2 (hg' e)
  -- the constants of a gauge transformation
  have hex : ∀ v, ∃ k : t → G, ∀ e : κ,
      g e v * k e.1.1.2 = k e.1.1.1 * g' e v := fun v => by
    obtain ⟨φ, hφ⟩ := hpull v
    choose k hk using fun i : t => (hH i v).exists_smul_eq
      (hφ.isHorizontalSection_comp (hH' i v)) (hWc i) (subset_inter subset_rfl subset_rfl)
    refine ⟨k, fun e => P.bundle.smul_left_injective (s e.1.1.1 (v, e.1.2)) ?_⟩
    simp only []
    rw [op_mul, mul_smul, hg e v, ← hk _ _ e.2.2, ← hg' e v, φ.map_smul, hk _ _ e.2.1, op_mul,
      mul_smul]
  have hcent : ∀ k : t → G,
      (∀ e : κ, g' e v₀ * k e.1.1.2 = k e.1.1.1 * g' e v₀) →
      (∀ i, k i ∈ Subgroup.center G) ∧ ∀ e : κ, k e.1.1.2 = k e.1.1.1 := by
    intro k hk
    obtain ⟨ψ, -, hψ, hval⟩ := exists_gaugeFamily_of_sections
      (γ := fun _ : V => γ' v₀) (γ' := fun _ : V => γ' v₀) hcov
      (s := fun (i : t) z => s' i (v₀, z.2)) (s' := fun (i : t) z => s' i (v₀, z.2))
      (fun i => (hT' i).comp ((contMDiff_const (c := v₀)).prodMk contMDiff_snd).contMDiffOn
        fun z hz => ⟨trivial, hz.2⟩)
      (fun i _ => hH' i v₀)
      (fun i => (hT' i).comp ((contMDiff_const (c := v₀)).prodMk contMDiff_snd).contMDiffOn
        fun z hz => ⟨trivial, hz.2⟩)
      (fun i _ => hH' i v₀) isOpen_univ (k := fun _ => k) (fun i => contMDiffOn_const)
      fun _ _ i j y hy b hb => by
        have hb' : b = g' ⟨((i, j), y), hy⟩ v₀ := P.bundle.smul_left_injective (s' i (v₀, y))
          (hb.trans (hg' ⟨((i, j), y), hy⟩ v₀).symm)
        rw [hb', ← hk ⟨((i, j), y), hy⟩, op_mul, mul_smul]
        exact congrArg _ (hg' ⟨((i, j), y), hy⟩ v₀)
    obtain ⟨c, hc, hψc⟩ := hstab _ (hψ v₀ (mem_univ _))
    have hkc : ∀ (i : t), ∀ y ∈ W i, k i = c y := fun i y hy =>
      P.bundle.smul_left_injective (s' i (v₀, y)) (by
        simp only []
        rw [← hval v₀ (mem_univ _) i y hy, hψc, (hH' i v₀).2.2.1 y hy])
    exact ⟨fun i => hkc i _ (hxW i) ▸ hc _,
      fun e => (hkc _ _ e.2.2).trans (hkc _ _ e.2.1).symm⟩
  -- smooth constants
  obtain ⟨O, hO, hv₀, k, hk, hsol⟩ : ∃ O : Set V, IsOpen O ∧ v₀ ∈ O ∧ ∃ k : V → t → G,
      (∀ i, ContMDiffOn 𝓘(ℝ, V) I ∞ (fun v => k v i) O) ∧
      ∀ v ∈ O, ∀ e : κ, g e v * k v e.1.1.2 = k v e.1.1.1 * g' e v := by
    let := LieGroup.modelChartedSpace I G
    have := LieGroup.lieGroup_model I G
    obtain ⟨O, hO, hv₀, k, hk, hsol⟩ :=
      LieGroup.ChartCalculus.exists_contMDiffOn_conjugator 𝓘(ℝ, E)
        (src := fun e : κ => e.1.1.1) (tgt := fun e : κ => e.1.1.2)
        (fun e => (LieGroup.contMDiff_model_iff I G).2 (hgs e))
        (fun e => (LieGroup.contMDiff_model_iff I G).2 (hgs' e))
        (Eventually.of_forall hex) hcent
    exact ⟨O, hO, hv₀, k, fun i => (LieGroup.contMDiffOn_model_iff I G).1 (hk i), hsol⟩
  obtain ⟨φ, hφ, hpb, -⟩ := exists_gaugeFamily_of_sections hcov hT hH hT' hH' hO hk
    fun v hv i j y hy b hb => by
      have hb' : b = g' ⟨((i, j), y), hy⟩ v := P.bundle.smul_left_injective (s' i (v, y))
        (hb.trans (hg' ⟨((i, j), y), hy⟩ v).symm)
      rw [hb', ← hsol v hv ⟨((i, j), y), hy⟩, op_mul, mul_smul]
      exact congrArg _ (hg ⟨((i, j), y), hy⟩ v)
  exact ⟨O, hO, hv₀, φ, hφ, hpb⟩

end ChernSimons.SurfaceBundle
