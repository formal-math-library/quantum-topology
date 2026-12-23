/-
The class of a generic field along one step.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Morse.BirthNodes.Recut
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.Class.Existence
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.Class.GoodSide
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.Class.TubeChange

/-!
# The class of a generic field

The triples of a field are the pieces of the tubes of its nodes.  A generic field has one, and if
bends off a domain give stably equivalent pieces all of them are stably equivalent.  Along a family
of fields with moving tubes or with one slide some triples of the ends are carried into each other.

## Main definitions and results

* `HandleCalculus.Trisect.IsFieldTriple X T`: pieces of a node of the field.
* `HandleCalculus.Trisect.exists_isFieldTriple`: existence.
* `HandleCalculus.Trisect.IsFieldTriple.isStablyEquivalent`: one class.
* `HandleCalculus.Trisect.exists_isFieldTriple_family`: along a family.
-/

noncomputable section

open Set Filter Function Metric Canon HandleCalculus.Cerf
open scoped Manifold ContDiff Topology ComplexConjugate

namespace HandleCalculus.Trisect

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M]

/-- `T` are pieces of the tubes of a node of the field `X`. -/
def IsFieldTriple (X : M → EuclideanSpace ℝ (Fin 4)) (T : Fin 3 → Set M) : Prop :=
  ∃ (φ : ℝ → M → M) (N : Node M), IsFieldNode X φ N ∧ IsTubedTriple X φ N.cut N.tube T

variable [T2Space M] [CompactSpace M] [ConnectedSpace M] {o : Manifold.Orientation (𝓡 4) M}
  {X : M → EuclideanSpace ℝ (Fin 4)} {T T' : Fin 3 → Set M}

/-- A generic field has a triple. -/
theorem exists_isFieldTriple (o : ManifoldOrientation (𝓡 4) M) (hX : IsGenericField X) :
    ∃ T, IsFieldTriple X T :=
  let ⟨⟨_, hf, hfX⟩, φ, N, hN⟩ := hX
  let ⟨T, hT⟩ := exists_isTubedTriple o hf hfX hN
  ⟨T, φ, N, hN, hT⟩

omit [ConnectedSpace M] in
/-- The triples of a field are locally trisected. -/
theorem IsFieldTriple.isLocallyTrisected (hT : IsFieldTriple X T) : IsLocallyTrisected T :=
  let ⟨_, _, _, h⟩ := hT
  h.isLocallyTrisected

omit [ConnectedSpace M] in
/-- **The triples of a generic field form one class.** -/
theorem IsFieldTriple.isStablyEquivalent (hbend : BendsAreStable o) (hX : IsGenericField X)
    (hT : IsFieldTriple X T) (hT' : IsFieldTriple X T') : IsStablyEquivalent o T T' := by
  obtain ⟨f, hf, hfX⟩ := hX.1
  obtain ⟨φ, N, hN, hT⟩ := hT
  obtain ⟨φ', N', hN', hT'⟩ := hT'
  obtain rfl : φ' = φ := funext fun t => funext fun x =>
    hN.isFlow.eq_of_forall_eq hN'.isFlow hN.contMDiff_field (fun _ => rfl) t
  have hz : ∀ p, X p = 0 → (N'.cut p < 0 ↔ N.cut p < 0) := fun p hp =>
    let ⟨i, hi⟩ := hN.isLinearZero p hp
    (hN'.neg_iff p i hi).trans (hN.neg_iff p i hi).symm
  have hflow := isConvergentFlow_of_isPseudoGradient hf hfX hN.isFlow hN.isLinearZero
  obtain ⟨k, hk, hk2⟩ := exists_cut_two hf hfX hN
  have hN'' := hN.recut hf hfX hN'.isFlowCut hz
  obtain ⟨T₁, hT₁, hc₁⟩ := hT.exists_of_level hN'.isFlowCut hN'.neg_iff o
  obtain ⟨e, ε, σ, H, hεσ, hH, hHt, hcore, hH0, hH1⟩ := exists_reparam_isotopy hN'' hN' rfl
  have hσ : ∀ i, (∀ w, ‖σ i w‖ = ‖w‖) ∧ Surjective (σ i) := fun i => by
    rcases (hεσ i).2 with e | e
    · rw [e]
      exact ⟨fun _ => rfl, surjective_id⟩
    · rw [e]
      exact ⟨Complex.norm_conj, star_involutive.surjective⟩
  have hT₂ : IsTubedTriple X φ' N'.cut (H 0) T₁ :=
    hT₁.reparam (hHt 0) (Equiv.refl _) (a := fun _ => 0) (ε := ε) (fun i => (hεσ i).1)
      (fun i => (hσ i).1) (fun i => (hσ i).2) fun i s w => by
        rw [hH0, zero_add]
        rfl
  have hsub : ∀ u, twoSet X φ' N'.cut ⊆ ⋃ i, H u i '' (univ ×ˢ ball (0 : ℂ) (3 / 4)) := fun u =>
    (hcore u).trans (iUnion_mono fun i => image_mono (prod_mono Subset.rfl
      (singleton_subset_iff.2 (mem_ball_self (by norm_num)))))
  obtain ⟨T₃, hT₃, hc₃⟩ := IsTubedTriple.exists_moving (W := fun _ => X) (φ := fun _ => φ')
    (k := k) (hfX.contMDiff_field.comp contMDiff_snd) (fun _ _ => hflow)
    (fun _ _ => hN'.isFlowCut) (fun _ _ => hk) (fun _ _ _ _ => Iff.rfl)
    (fun p i hp => ⟨hN'.neg_iff p i hp, hk2 p i hp⟩) hH hHt (fun u _ => hsub u) hT₂ o
  have hT₄ : IsTubedTriple X φ' N'.cut N'.tube T₃ :=
    hT₃.reparam hN'.isTubeSystem e.symm (a := fun _ => 0) (ε := fun _ => 1) (τ := fun _ => id)
      (fun _ => .inl rfl) (fun _ _ => rfl) (fun _ => surjective_id) fun l s w => by
        simp [hH1]
  exact (IsStablyEquivalent.of_isCarried (hc₁.trans hc₃)).trans
    (hT₄.isStablyEquivalent hbend hT') hT₄.isLocallyTrisected

/-- **Along a family of fields some triples of the ends are carried into each other.** -/
theorem exists_isFieldTriple_family (o : Manifold.Orientation (𝓡 4) M)
    {W : ℝ → M → EuclideanSpace ℝ (Fin 4)} (hW : IsFieldFamily W) :
    ∃ T T', IsFieldTriple (W 0) T ∧ IsFieldTriple (W 1) T' ∧ IsCarried o T T' := by
  obtain ⟨φ, h, k, hWs, hφ, hmem, A, B, e, hA, hB, hAc, hBc, hbr⟩ := hW
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  obtain ⟨f₀, hf₀, hf₀X⟩ := (hmem 0 h0).1
  have hflow : ∀ u ∈ Icc (0 : ℝ) 1, IsConvergentFlow (W u) (φ u) := fun u hu =>
    let ⟨f, hf, hfX⟩ := (hmem u hu).1
    isConvergentFlow_of_isPseudoGradient hf hfX (hφ u) (hmem u hu).2.2.2.1
  have hh : ∀ u ∈ Icc (0 : ℝ) 1, IsFlowCut (W u) h := fun u hu => (hmem u hu).2.1
  have hk : ∀ u ∈ Icc (0 : ℝ) 1, IsFlowCut (W u) k := fun u hu => (hmem u hu).2.2.1
  have hzero : ∀ u ∈ Icc (0 : ℝ) 1, ∀ p i, IsLinearZero (W u) p i ↔ IsLinearZero (W 0) p i :=
    fun u hu p i => ((hmem u hu).2.2.2.2 p i).1
  have hneg : ∀ p i, IsLinearZero (W 0) p i → (h p < 0 ↔ i ≤ 1) ∧ (k p < 0 ↔ i ≤ 2) :=
    fun p i hp => ((hmem 0 h0).2.2.2.2 p i).2 hp
  have hAs : twoSet (W 0) (φ 0) h ⊆ ⋃ i, A.tube i '' (univ ×ˢ {0}) := hAc ▸ twoSet_subset_core hA
  have hBs : twoSet (W 1) (φ 1) h ⊆ ⋃ i, B.tube i '' (univ ×ˢ {0}) := hBc ▸ twoSet_subset_core hB
  have hball : ∀ {m : ℕ} (S : Fin m → ℝ × ℂ → M),
      (⋃ i, S i '' (univ ×ˢ {0})) ⊆ ⋃ i, S i '' (univ ×ˢ ball (0 : ℂ) (3 / 4)) := fun {m} S =>
    iUnion_mono fun i => image_mono (prod_mono Subset.rfl
      (singleton_subset_iff.2 (mem_ball_self (by norm_num))))
  rcases hbr with ⟨H, hH, hHt, hH0, hH1, hsub⟩ | ⟨i, j, Φ, C, r, hs, hC, hCd, hr, hsub⟩
  swap
  · obtain ⟨L, κ, hL, hκ⟩ := exists_connected_levelCopy o.toOther hf₀ hf₀X (hmem 0 h0).2.2.2.1
      (hh 0 h0) fun p i hp => (hneg p i hp).1
    obtain ⟨T, T', hT, hT', hc⟩ := exists_isTubedTriple_slide hWs hflow hh hk hzero hneg hκ hAc
      hBc hA.isTubeSystem hB.isTubeSystem hs hC hCd hr hsub (hAs.trans (hball _))
      (hBs.trans (hball _)) o
    exact ⟨T, T', ⟨φ 0, A, hA, hAc.symm ▸ hT⟩, ⟨φ 1, B, hB, hBc.symm ▸ hT'⟩, hc⟩
  -- moving tubes, widened in between so that they hold the orbits within the radius `3 / 4`
  obtain ⟨T, hT⟩ := exists_isTubedTriple o.toOther hf₀ hf₀X hA
  rw [hAc, ← hH0] at hT
  set χ := Real.smoothTransition
  set G : (ℝ → ℝ) → (ℝ → ℝ) → ℝ → Fin A.count → ℝ × ℂ → M :=
    fun a c u i p => H (a u) i (p.1, c u • p.2) with hG
  have hlev : ∀ u, IsTubeSystem {x | h x = 0} (H u) := fun u => by
    simpa only [Node.level, hAc] using hHt u
  have hGt : ∀ (a c : ℝ → ℝ), (∀ u, 0 < c u) → ∀ u, IsTubeSystem {x | h x = 0} (G a c u) :=
    fun a c hc u => (hlev (a u)).comp_normal (g := ⇑(c u • ContinuousLinearMap.id ℝ ℂ))
      (c u • ContinuousLinearMap.id ℝ ℂ).contDiff
      (smul_right_injective ℂ (hc u).ne') fun w => by
        rw [(c u • ContinuousLinearMap.id ℝ ℂ).fderiv]
        exact smul_right_injective ℂ (hc u).ne'
  have hGs : ∀ (a c : ℝ → ℝ), ContDiff ℝ ∞ a → ContDiff ℝ ∞ c → ∀ i,
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ))) (𝓡 4) ∞
        fun q : ℝ × ℝ × ℂ => G a c q.1 i q.2 := fun a c ha hc i =>
    (hH i).comp ((ha.contMDiff.comp contMDiff_fst).prodMk ((contMDiff_fst.comp contMDiff_snd).prodMk
      ((hc.contMDiff.comp contMDiff_fst).smul (contMDiff_snd.comp contMDiff_snd))))
  have hone : ∀ (a : ℝ → ℝ) {c : ℝ → ℝ} {u : ℝ}, c u = 1 → G a c u = H (a u) := fun a c u hc => by
    funext i p
    simp [hG, hc]
  have hcores : ∀ (a c : ℝ → ℝ) (u : ℝ) {S : Set M},
      S ⊆ (⋃ i, H (a u) i '' (univ ×ˢ {0})) →
      S ⊆ ⋃ i, G a c u i '' (univ ×ˢ ball (0 : ℂ) (3 / 4)) := fun a c u S hS x hx => by
    obtain ⟨i, ⟨s, w⟩, ⟨-, hw⟩, rfl⟩ := mem_iUnion.1 (hS hx)
    refine mem_iUnion.2 ⟨i, (s, 0), ⟨trivial, mem_ball_self (by norm_num)⟩, ?_⟩
    obtain rfl : w = 0 := hw
    simp [hG]
  have hχ0 : χ 0 = 0 := Real.smoothTransition.zero
  have hχ1 : χ 1 = 1 := Real.smoothTransition.one
  have hχs : ContDiff ℝ ∞ χ := Real.smoothTransition.contDiff
  set up : ℝ → ℝ := fun u => 1 + χ u / 3
  set down : ℝ → ℝ := fun u => 4 / 3 - χ u / 3
  set full : ℝ → ℝ := fun _ => 4 / 3
  have hpos : ∀ u, 0 < up u ∧ 0 < down u := fun u => by
    have := Real.smoothTransition.nonneg u
    have := Real.smoothTransition.le_one u
    constructor <;> simp only [up, down, χ] <;> linarith
  -- widen, move, narrow
  have hT₁ : IsTubedTriple (W 0) (φ 0) h (G (fun _ => 0) up 0) T := by
    rw [hone (fun _ : ℝ => (0 : ℝ)) (c := up) (u := 0) (by simp [up, hχ0])]
    exact hT
  obtain ⟨T₂, hT₂, hc₁⟩ := IsTubedTriple.exists_moving (W := fun _ => W 0) (φ := fun _ => φ 0)
    (k := k) (hf₀X.contMDiff_field.comp contMDiff_snd) (fun _ _ => hflow 0 h0)
    (fun _ _ => hh 0 h0) (fun _ _ => hk 0 h0) (fun _ _ _ _ => Iff.rfl) hneg
    (hGs _ up contDiff_const (contDiff_const.add (hχs.div_const 3)))
    (hGt _ _ fun u => (hpos u).1)
    (fun u _ => hcores (fun _ : ℝ => (0 : ℝ)) up u (by simpa only [hH0] using hAs)) hT₁ o
  have hfull : G (fun _ => (0 : ℝ)) up 1 = G id full 0 := by
    funext i p
    simp [hG, up, full, hχ1]
    norm_num
  rw [hfull] at hT₂
  obtain ⟨T₃, hT₃, hc₂⟩ := IsTubedTriple.exists_moving (k := k) hWs hflow hh hk hzero hneg
    (hGs id full contDiff_id contDiff_const) (hGt _ _ fun _ => by norm_num)
    (fun u hu x hx => by
      obtain ⟨i, ⟨s, w⟩, ⟨-, hw⟩, rfl⟩ := mem_iUnion.1 (hsub u hu hx)
      refine mem_iUnion.2 ⟨i, (s, (3 / 4 : ℝ) • w), ⟨trivial, ?_⟩, ?_⟩
      · rw [mem_ball_zero_iff, norm_smul]
        have := mem_ball_zero_iff.1 hw
        norm_num
        linarith
      · show H u i (s, (4 / 3 : ℝ) • ((3 / 4 : ℝ) • w)) = H u i (s, w)
        rw [smul_smul]
        norm_num) hT₂ o
  have hfull' : G id full 1 = G (fun _ => (1 : ℝ)) down 0 := by
    funext i p
    simp [hG, down, full, hχ0]
  rw [hfull'] at hT₃
  obtain ⟨f₁, hf₁, hf₁X⟩ := (hmem 1 h1).1
  obtain ⟨T₄, hT₄, hc₃⟩ := IsTubedTriple.exists_moving (W := fun _ => W 1) (φ := fun _ => φ 1)
    (k := k) (hf₁X.contMDiff_field.comp contMDiff_snd) (fun _ _ => hflow 1 h1)
    (fun _ _ => hh 1 h1) (fun _ _ => hk 1 h1) (fun _ _ _ _ => Iff.rfl)
    (fun p i hp => hneg p i ((hzero 1 h1 p i).1 hp))
    (hGs _ down contDiff_const (contDiff_const.sub (hχs.div_const 3)))
    (hGt _ _ fun u => (hpos u).2)
    (fun u _ => hcores (fun _ : ℝ => (1 : ℝ)) down u (fun x hx => by
      obtain ⟨l, p, hp, rfl⟩ := mem_iUnion.1 (hBs hx)
      exact mem_iUnion.2 ⟨e.symm l, p, hp, by simp [hH1]⟩)) hT₃ o
  rw [hone (fun _ : ℝ => (1 : ℝ)) (c := down) (u := 1) (by simp [down, hχ1]; norm_num)] at hT₄
  have hT₅ : IsTubedTriple (W 1) (φ 1) h B.tube T₄ :=
    hT₄.reparam (by simpa only [Node.level, hBc] using hB.isTubeSystem) e.symm (a := fun _ => 0)
      (ε := fun _ => 1) (τ := fun _ => id) (fun _ => .inl rfl) (fun _ _ => rfl)
      (fun _ => surjective_id) fun l s w => by simp [hH1]
  refine ⟨T, T₄, ⟨φ 0, A, hA, ?_⟩, ⟨φ 1, B, hB, hBc.symm ▸ hT₅⟩, (hc₁.trans hc₂).trans hc₃⟩
  rw [hAc, ← hH0]
  exact hT

end HandleCalculus.Trisect

end
