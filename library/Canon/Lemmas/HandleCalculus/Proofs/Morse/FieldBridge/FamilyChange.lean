/-
Changes of an ordered family off its boxes, and isolation of transverse connections.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Morse.FieldBridge.Confine
import Canon.Lemmas.HandleCalculus.Proofs.Morse.FieldBridge.CriticalValues
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Changes of ordered families

A change of the members of an ordered family supported away from the boxes and the critical
points gives an ordered family with the same boxes.  Small changes of a member without
connections are single steps between generic fields.  If every connection into one centre is
transverse and no lower centre has connections at the same time, the times with connections into
it are finitely many.

## Main results

* `HandleCalculus.Cerf.IsOrderedFamily.exists_add`: the changed family;
* `HandleCalculus.Cerf.IsOrderedFamily.eventually_isFieldStep_add`: small changes of one member;
* `HandleCalculus.Cerf.IsOrderedFamily.finite_connections_into`: finitely many times.
-/

noncomputable section

open Set Filter Metric Function Canon Canon.FlowHandle
open scoped Manifold ContDiff Topology

namespace HandleCalculus.GeneralPosition

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- The sum of two smooth families is smooth. -/
theorem IsSmoothFieldFamily.add {V V' : P → M → EuclideanSpace ℝ (Fin n)}
    (hV : IsSmoothFieldFamily V) (hV' : IsSmoothFieldFamily V') :
    IsSmoothFieldFamily fun u x => V u x + V' u x := by
  refine (ContMDiff.add_section hV hV').congr fun q => ?_
  congr 1
  show ((0 : P), V q.1 q.2 + V' q.1 q.2) = ((0 : P), V q.1 q.2) + ((0 : P), V' q.1 q.2)
  simp

/-- A smooth family pulled back by a smooth map of the parameters is one. -/
theorem IsSmoothFieldFamily.comp {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    {V : P → M → EuclideanSpace ℝ (Fin n)} (hV : IsSmoothFieldFamily V) {σ : Q → P}
    (hσ : ContDiff ℝ ∞ σ) : IsSmoothFieldFamily fun q => V (σ q) := by
  have hs : ContMDiff (𝓘(ℝ, Q).prod (𝓡 n)) (𝓘(ℝ, P).prod (𝓡 n)) ∞
      fun q : Q × M => (σ q.1, q.2) :=
    (hσ.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd
  have h : ContMDiff (𝓘(ℝ, Q).prod (𝓡 n)) (𝓡 n).tangent ∞
      fun q : Q × M => (⟨q.2, V (σ q.1) q.2⟩ : TangentBundle (𝓡 n) M) :=
    (contMDiff_snd.comp ((contMDiff_equivTangentBundleProd (I := 𝓘(ℝ, P)) (I' := 𝓡 n) (M := P)
      (M' := M) (n := ∞)).comp hV)).comp hs
  exact (contMDiff_equivTangentBundleProd_symm (I := 𝓘(ℝ, Q)) (I' := 𝓡 n) (M := Q) (M' := M)
    (n := ∞)).comp (((Bundle.contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ, Q) : Q → Type _)).comp
      contMDiff_fst).prodMk h)

/-- Smooth fields depending linearly on the parameter form a smooth family. -/
theorem isSmoothFieldFamily_linear [FiniteDimensional ℝ P]
    {Q : P →ₗ[ℝ] M → EuclideanSpace ℝ (Fin n)}
    (hQ : ∀ β, ContMDiff (𝓡 n) (𝓡 n).tangent ∞
      fun x => (⟨x, Q β x⟩ : TangentBundle (𝓡 n) M)) :
    IsSmoothFieldFamily fun β => Q β := by
  classical
  set B := Module.finBasis ℝ P
  have hB : ∀ i, ContDiff ℝ ∞ fun β => B.repr β i := fun i =>
    (LinearMap.toContinuousLinearMap (B.coord i)).contDiff
  refine (ContMDiff.sum_section (s := Finset.univ) fun i _ =>
    ((hB i).contMDiff.comp contMDiff_fst).smul_section
      (isSmoothFieldFamily_const (P := P) (hQ (B i)))).congr fun q => ?_
  congr 1
  have h : Q q.1 q.2 = ∑ i, B.repr q.1 i • Q (B i) q.2 := by
    conv_lhs => rw [← B.sum_repr q.1, map_sum]
    simp [Finset.sum_apply]
  show ((0 : P), Q q.1 q.2) = ∑ i, B.repr q.1 i • ((0 : P), Q (B i) q.2)
  rw [h]
  simp [Prod.ext_iff, Prod.fst_sum, Prod.snd_sum]

end HandleCalculus.GeneralPosition

namespace HandleCalculus.Cerf

open GeneralPosition

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M]

omit [IsManifold (𝓡 4) ∞ M] in
/-- A change of the field off the source keeps a linear chart. -/
theorem isLinearChart_of_eqOn {X Y : M → EuclideanSpace ℝ (Fin 4)} {p : M} {j : ℕ}
    {e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 4))} (he : IsLinearChart X p j e)
    (h : EqOn Y X e.source) : IsLinearChart Y p j e :=
  ⟨he.mem_atlas, he.mem_source, he.map_center, fun z hz l => by
    rw [h hz]; exact he.differential_apply z hz l⟩

variable [T2Space M] {g : M → ℝ} {a b : ℝ} {m : ℕ} {c : Fin m → ℂ × ℂ → M}
  {e : Fin m → OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 4))} {ρ : Fin m → ℝ} {K : Set M}

namespace IsOrderedFamily

/-- A change supported off the boxes and the critical points gives an ordered family with the
same boxes. -/
theorem exists_add {P Q : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup Q]
    [NormedSpace ℝ Q] {W : P → M → EuclideanSpace ℝ (Fin 4)} {ψ : P → ℝ → M → M}
    [CompactSpace M] (F : IsOrderedFamily g a b W ψ c) (hρ : ∀ k, 0 < ρ k)
    (hρt : ∀ k, coordBox (ρ k) ⊆ (e k).target)
    (hck : ∀ k q, c k q = (e k).symm (boxCoords ((ρ k / 2) • q)))
    (hc : ∀ u k, IsLinearChart (W u) (c k 0) 2 (e k)) (hK : IsClosed K)
    (hKe : ∀ k, Disjoint (e k).source K) (hKc : ∀ p, IsCriticalPoint (𝓡 4) g p → p ∉ K)
    {σ : Q → P} (hσ : ContDiff ℝ ∞ σ) {R : Q → M → EuclideanSpace ℝ (Fin 4)}
    (hR : IsSmoothFieldFamily R) (hR0 : ∀ q, ∀ x ∉ K, R q x = 0)
    (hpg : ∀ q, IsPseudoGradient g fun x => W (σ q) x + R q x) :
    ∃ ψ', IsOrderedFamily g a b (fun q x => W (σ q) x + R q x) ψ' c := by
  choose ψ' hψ' using fun q => exists_isFlowOf (hpg q).contMDiff_field
  have hev : ∀ p, IsCriticalPoint (𝓡 4) g p →
      ∀ᶠ x in 𝓝 p, ∀ q, W (σ q) x + R q x = W (σ 0) x := fun p hp =>
    ((F.eventuallyEq p hp).and (hK.isOpen_compl.mem_nhds (hKc p hp))).mono
      fun x ⟨h1, h2⟩ q => by rw [h1 (σ q), h1 (σ 0), hR0 q x h2, add_zero]
  refine ⟨ψ', F.isMorse, ((F.smooth.comp hσ).add hR), hψ', hpg, ?_, fun p hp => ?_,
    fun q k => ?_, F.disjoint, fun p => ?_⟩
  · obtain ⟨i, hi, hv⟩ := F.exists_index
    exact ⟨i, fun q p => (hi (σ 0) p).congr ((hev p.1 p.2).mono fun x hx => hx q), hv⟩
  · exact (hev p hp).mono fun x hx q => (hx q).trans (hx 0).symm
  · rw [show c k = fun z => (e k).symm (boxCoords ((ρ k / 2) • z)) from funext (hck k)]
    exact isFlowBox_chart (hpg q).contMDiff_field (hψ' q)
      (isLinearChart_of_eqOn (hc (σ q) k) fun x hx => by
        show W (σ q) x + R q x = W (σ q) x
        rw [hR0 q x ((hKe k).notMem_of_mem_left hx), add_zero]) (hρ k) (hρt k)
  · refine Iff.trans ⟨fun h => ?_, fun h => ?_⟩ (F.centre' (σ 0) p)
    · exact h.congr ((hev p ((hpg 0).eq_zero_iff.1 h.field_eq_zero)).mono fun x hx => (hx 0).symm)
    · exact h.congr ((hev p ((F.pseudo _).eq_zero_iff.1 h.field_eq_zero)).mono fun x hx => hx 0)

variable [CompactSpace M] {W : ℝ → M → EuclideanSpace ℝ (Fin 4)} {ψ : ℝ → ℝ → M → M}
  (F : IsOrderedFamily g a b W ψ c)
include F

/-- A small change of a member without connections has none and is one step from it. -/
theorem eventually_isFieldStep_add (hρ : ∀ k, 0 < ρ k)
    (hρt : ∀ k, coordBox (ρ k) ⊆ (e k).target)
    (hck : ∀ k q, c k q = (e k).symm (boxCoords ((ρ k / 2) • q)))
    (hc : ∀ u k, IsLinearChart (W u) (c k 0) 2 (e k)) (hK : IsClosed K)
    (hKe : ∀ k, Disjoint (e k).source K) (hKc : ∀ p, IsCriticalPoint (𝓡 4) g p → p ∉ K)
    {Q : Offset →ₗ[ℝ] M → EuclideanSpace ℝ (Fin 4)}
    (hQ : ∀ β, ContMDiff (𝓡 4) (𝓡 4).tangent ∞
      fun x => (⟨x, Q β x⟩ : TangentBundle (𝓡 4) M))
    (hQ0 : ∀ β, ∀ x ∉ K, Q β x = 0) {η : ℝ} (hη : 0 < η) {u₀ : ℝ}
    (hpg : ∀ β, ‖β‖ < η → IsPseudoGradient g fun x => W u₀ x + Q β x)
    (hno : ∀ l k v, ¬IsConnection (ψ u₀) (c l) (c k) v) :
    ∀ᶠ β in 𝓝 (0 : Offset), IsFieldStep (W u₀) (fun x => W u₀ x + Q β x) ∧
      ∀ φ, IsFlowOf φ (fun x => W u₀ x + Q β x) → ∀ l k v, ¬IsConnection φ (c l) (c k) v := by
  let χ : ContDiffBump (0 : Offset) := ⟨η / 4, η / 2, by linarith, by linarith⟩
  have hχ : ∀ β : Offset, ‖χ β • β‖ < η := fun β => by
    rw [norm_smul, Real.norm_of_nonneg χ.nonneg]
    by_cases hb : ‖β‖ < η / 2
    · exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) χ.le_one) (by linarith)
    · rw [χ.zero_of_le_dist (by rw [dist_zero_right]; exact not_lt.1 hb), zero_mul]
      exact hη
  obtain ⟨ψ', F'⟩ := F.exists_add hρ hρt hck hc hK hKe hKc (σ := fun _ : Offset => u₀)
    contDiff_const ((isSmoothFieldFamily_linear hQ).comp (χ.contDiff.smul contDiff_id))
    (fun β => hQ0 _) (fun β => hpg _ (hχ β))
  have hflow : ψ' 0 = ψ u₀ := by
    funext t x
    exact (F.isFlow u₀).eq_of_forall_eq (F'.isFlow 0) (F'.smooth.contMDiff_field 0) (fun s => by
      show W u₀ _ + Q _ _ = W u₀ _
      simp) t
  have hev := F'.eventually_no_connection (u₀ := 0) (hflow ▸ hno)
  obtain ⟨δ, hδ, hδno⟩ := Metric.eventually_nhds_iff.1
    (hev.and (Metric.ball_mem_nhds (0 : Offset) χ.rIn_pos))
  filter_upwards [Metric.ball_mem_nhds (0 : Offset) hδ] with β hβ
  have hone : ∀ β', dist β' (0 : Offset) < δ → χ β' • β' = β' := fun β' h => by
    rw [χ.one_of_mem_closedBall (ball_subset_closedBall (hδno h).2), one_smul]
  refine ⟨?_, fun φ hφ l k v hv => (hδno hβ).1 l k v ?_⟩
  · have hL : ∀ s, dist (Real.smoothTransition s • β) (0 : Offset) < δ := fun s => by
      rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (Real.smoothTransition.nonneg s)]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _)
        (Real.smoothTransition.le_one s)) (mem_ball_zero_iff.1 hβ)
    have h := (F'.comp (σ := fun s : ℝ => Real.smoothTransition s • β)
      (Real.smoothTransition.contDiff.smul contDiff_const)).isFieldStep
      fun u _ => (hδno (hL u)).1
    convert h using 2 with x
    · simp [Real.smoothTransition.zero]
    · show _ = W u₀ _ + Q (χ (Real.smoothTransition 1 • β) • (Real.smoothTransition 1 • β)) _
      rw [hone _ (hL 1), Real.smoothTransition.one, one_smul]
  · have : ψ' β = φ := by
      funext t x
      exact hφ.eq_of_forall_eq (F'.isFlow β) (F'.smooth.contMDiff_field β) (fun s => by
        show W u₀ _ + Q (χ β • β) _ = W u₀ _ + Q β _
        rw [hone β hβ]) t
    rw [this]
    exact hv

/-- If every connection into one centre is transverse, and at its times no lower centre has a
connection, these times are finitely many. -/
theorem finite_connections_into {k : Fin m}
    (hex : ∀ u ∈ Icc (0 : ℝ) 1, ∀ l v, IsConnection (ψ u) (c l) (c k) v →
      ∀ l' k' v', IsConnection (ψ u) (c l') (c k') v' → g (c k' 0) ≤ g (c k 0) → k' = k)
    (htr : ∀ u ∈ Icc (0 : ℝ) 1, ∀ l θ, IsConnection (ψ u) (c l) (c k) (Circle.exp θ : ℂ) →
      IsTransverseConnection ψ (c l) (c k) (u, θ)) :
    {u ∈ Icc (0 : ℝ) 1 | ∃ l v, IsConnection (ψ u) (c l) (c k) v}.Finite := by
  suffices h : ∀ l, {q : ℝ × Circle | q.1 ∈ Icc (0 : ℝ) 1 ∧
      IsConnection (ψ q.1) (c l) (c k) (q.2 : ℂ)}.Finite by
    refine (finite_iUnion fun l => (h l).image Prod.fst).subset ?_
    rintro u ⟨hu, l, v, hv⟩
    exact mem_iUnion.2 ⟨l, (u, ⟨v, mem_sphere_zero_iff_norm.2 hv.1⟩), ⟨hu, hv⟩, rfl⟩
  intro l
  set C := {q : ℝ × Circle | q.1 ∈ Icc (0 : ℝ) 1 ∧ IsConnection (ψ q.1) (c l) (c k) (q.2 : ℂ)}
  have hsub : C ⊆ Icc (0 : ℝ) 1 ×ˢ univ := fun q hq => ⟨hq.1, mem_univ _⟩
  have hcl : IsClosed C := isClosed_of_closure_subset fun q₀ hq₀ => by
    have hu₀ := (closure_minimal hsub (isClosed_Icc.prod isClosed_univ) hq₀).1
    have hv₀ := Circle.norm_coe q₀.2
    have hfr := mem_closure_iff_frequently.1 hq₀
    obtain ⟨l₁, v₁, h₁⟩ : ∃ l' v', IsConnection (ψ q₀.1) (c l') (c k) v' := by
      by_contra! hno
      exact hfr (((continuous_fst.tendsto q₀).eventually
        (F.eventually_no_connection_into hno)).mono fun q hq hqC => hq l _ hqC.2)
    set x := c l (0, (q₀.2 : ℂ))
    have hle : ∀ t, g (ψ q₀.1 t x) ≤ g (c k 0) := fun t => by
      by_contra! hlt
      have hd : ((0 : ℂ), (q₀.2 : ℂ)) ∈ boxDomain := ⟨by simp, hv₀.trans_lt one_lt_two⟩
      have hcont : ContinuousAt (fun q : ℝ × Circle => g (ψ q.1 t (c l (0, (q.2 : ℂ))))) q₀ := by
        refine F.isMorse.1.continuous.continuousAt.comp
          (((F.smooth.contMDiff_flow F.isFlow).continuous).continuousAt.comp
            (f := fun q : ℝ × Circle => (q.1, t, c l (0, (q.2 : ℂ)))) ?_)
        exact continuousAt_fst.prodMk (continuousAt_const.prodMk
          (((F.isFlowBox q₀.1 l).isLocalDiffeomorphAt _ hd).contMDiffAt.continuousAt.comp
            (f := fun q : ℝ × Circle => ((0 : ℂ), (q.2 : ℂ)))
            (continuous_const.prodMk (continuous_subtype_val.comp continuous_snd)).continuousAt))
      exact hfr ((hcont.eventually (eventually_gt_nhds hlt)).mono fun q hq hqC =>
        hq.not_ge (((F.pseudo q.1).monotone_height (F.isFlow q.1) F.isMorse.1 _).ge_of_tendsto
          ((F.isMorse.1.continuous.tendsto _).comp hqC.2.2) t))
    obtain ⟨-, p, hp, htop⟩ := exists_limits F.isMorse (F.pseudo q₀.1) (F.isFlow q₀.1) x
    have hpc := (F.pseudo q₀.1).eq_zero_iff.1 hp
    have hpk : g p ≤ g (c k 0) :=
      le_of_tendsto' ((F.isMorse.1.continuous.tendsto p).comp htop) hle
    have hx := F.not_critical_snd l hv₀
    have hpa : a < g p := (F.middle l).1.trans ((lt_of_tendsto_atBot F.isMorse.1 (F.pseudo q₀.1)
      (F.isFlow q₀.1) hx ((F.isFlowBox q₀.1 l).tendsto_snd (hv₀.trans_lt one_lt_two))).trans
      (lt_of_tendsto_atTop F.isMorse.1 (F.pseudo q₀.1) (F.isFlow q₀.1) hx htop))
    obtain ⟨k', rfl⟩ := F.exists_centre hpc hpa (hpk.trans_lt (F.middle k).2)
    obtain rfl := hex _ hu₀ l₁ v₁ h₁ l k' _ ⟨hv₀, htop⟩ hpk
    exact ⟨hu₀, hv₀, htop⟩
  have hcomp : IsCompact C :=
    (isCompact_Icc.prod isCompact_univ).of_isClosed_subset hcl hsub
  have hiso : ∀ q₀ ∈ C, ∃ U ∈ 𝓝 q₀, ∀ q ∈ U, q ∈ C → q = q₀ := by
    rintro ⟨u₀, z₀⟩ ⟨hu₀, hz₀⟩
    obtain ⟨θ₀, rfl⟩ := Circle.exp_surjective z₀
    have h : ∀ᶠ q in 𝓝 (u₀, Circle.exp θ₀),
        IsConnection (ψ q.1) (c l) (c k) (q.2 : ℂ) → q = (u₀, Circle.exp θ₀) := by
      rw [nhds_prod_eq, ← isLocalHomeomorph_circleExp.map_nhds_eq θ₀,
        ← Filter.map_id (f := 𝓝 u₀), prod_map_map_eq, eventually_map, ← nhds_prod_eq]
      exact (F.eventually_eq_of_transverse (htr u₀ hu₀ l θ₀ hz₀)).mono fun q hq hc =>
        congrArg (fun z : ℝ × ℝ => (z.1, Circle.exp z.2)) (hq hc)
    exact ⟨_, h, fun q hq hqC => hq hqC.2⟩
  choose! U hU hUsub using hiso
  obtain ⟨s, hsC, hs⟩ := hcomp.elim_nhds_subcover U hU
  refine s.finite_toSet.subset fun q hq => ?_
  obtain ⟨q₀, hq₀, hqU⟩ := mem_iUnion₂.1 (hs hq)
  exact (hUsub q₀ (hsC q₀ hq₀) q hqU hq).symm ▸ hq₀

end IsOrderedFamily

end HandleCalculus.Cerf

end
