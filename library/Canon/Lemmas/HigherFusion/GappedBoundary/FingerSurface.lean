import Canon.Lemmas.HigherFusion.GappedBoundary.FingerBump
import Canon.Lemmas.HigherFusion.GappedBoundary.FingerCell

/-!
# Pushing a closed manifold between its cuts

A nonempty framed manifold lying strictly between the cuts in all directions is compact and has a
margin from the cuts.  A small translation along its coordinates beside the box makes the box
directions coordinates near a given point.  When the pushed manifold stays between the cuts, only
the new last direction is cut.

## Main results

* `HigherFusion.exists_small_translation`: small translations with given injectivity.
* `HigherFusion.Push.exists_margin`: compactness and the margin.
* `HigherFusion.Push.isCell_last`: pushed products between the cuts are cells.
* `HigherFusion.Push.cell_eq_chartCell`: a pushed cell agrees with the cell of a chart when the
  points and frames agree in the half-space.
-/

open Bundle Filter Topology CategoryTheory Simplicial Opposite
open scoped ContDiff

noncomputable section

namespace HigherFusion

open HigherCat HigherBord CobordismProgram CobordismProgram.Fold

/-- For a subspace of `E × F` of the dimension of `F`, arbitrarily small maps `L : E → F` make
`v ↦ v.2 + L v.1` injective on it. -/
theorem exists_small_translation {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (V : Submodule ℝ (E × F)) (hV : Module.finrank ℝ V = Module.finrank ℝ F) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ L : E →L[ℝ] F, ‖L‖ ≤ ε ∧ ∀ v ∈ V, v.2 + L v.1 = 0 → v = 0 := by
  let g : V →ₗ[ℝ] F := (LinearMap.snd ℝ E F).comp V.subtype
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl (LinearMap.range g)
  let W : Submodule ℝ E := V.comap (LinearMap.inl ℝ E F)
  have hd : Module.finrank ℝ W = Module.finrank ℝ C := by
    let i : W →ₗ[ℝ] V :=
      ((LinearMap.inl ℝ E F).comp W.subtype).codRestrict V fun e => e.2
    have hi : LinearMap.range i = LinearMap.ker g := by
      ext v
      constructor
      · rintro ⟨e, rfl⟩
        rfl
      · intro hv
        have hv' : v.1.2 = 0 := hv
        exact ⟨⟨v.1.1, by simp [W, ← hv']⟩, Subtype.ext (Prod.ext rfl hv'.symm)⟩
    have hinj : Function.Injective i := fun e e' h =>
      Subtype.ext (congrArg (fun v : V => v.1.1) h)
    have h₁ := g.finrank_range_add_finrank_ker
    have h₂ := Submodule.finrank_add_eq_of_isCompl hC
    have h₃ := LinearMap.finrank_range_of_inj hinj
    rw [hi] at h₃
    omega
  let e := LinearEquiv.ofFinrankEq W C hd
  obtain ⟨q, hq⟩ := LinearMap.exists_leftInverse_of_injective W.subtype W.ker_subtype
  let L₀ : E →L[ℝ] F := LinearMap.toContinuousLinearMap ((C.subtype.comp e.toLinearMap).comp q)
  have hs : ε / (‖L₀‖ + 1) ≠ 0 := by positivity
  refine ⟨(ε / (‖L₀‖ + 1)) • L₀, ?_, fun v hv h0 => ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (by positivity)).trans
      (div_mul_cancel₀ ε (by positivity)).le
  · have hLC : L₀ v.1 ∈ C := (e (q v.1)).2
    have hg : v.2 = -((ε / (‖L₀‖ + 1)) • L₀ v.1) := eq_neg_of_add_eq_zero_left (by simpa using h0)
    have hg0 : v.2 = 0 := Submodule.disjoint_def.1 hC.disjoint _ ⟨⟨v, hv⟩, rfl⟩
      (hg ▸ C.neg_mem (C.smul_mem _ hLC))
    have hL : L₀ v.1 = 0 := by simpa [hg0, hs] using h0
    have hW : v.1 ∈ W := by simpa [W, ← hg0] using hv
    have hqv : q v.1 = ⟨v.1, hW⟩ := LinearMap.congr_fun hq ⟨v.1, hW⟩
    have he : e ⟨v.1, hW⟩ = 0 := Subtype.ext (hqv ▸ hL)
    exact Prod.ext (congrArg Subtype.val (e.map_eq_zero_iff.1 he) :) hg0

namespace Push

variable {n r l : ℕ} {K : Fin n → ℕ} {kk : Fin (n + 1) → ℕ} {P : Push n r} {c : ℝ}
  {σ : StrSimplex (EuclideanSpace ℝ (Fin n))
    (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) r n n K 0}

/-- A nonempty manifold strictly between the first and the last cut in all directions is compact
and keeps a distance from them. -/
theorem exists_margin (hne : σ.M.Nonempty)
    (h : ∀ x ∈ σ.M, ∀ i, (σ.I i).b 0 (ExtSimplex.vertex 0) < x.2.1 i ∧
      x.2.1 i < (σ.I i).a (Fin.last _) (ExtSimplex.vertex 0)) :
    IsCompact σ.M ∧ ∃ ε > 0, ∀ x ∈ σ.M, ∀ i,
      (σ.I i).b 0 (ExtSimplex.vertex 0) + ε ≤ x.2.1 i ∧
        x.2.1 i + ε ≤ (σ.I i).a (Fin.last _) (ExtSimplex.vertex 0) := by
  let Q : Set ((Fin n → ℝ) × ExtSimplex 0) :=
    (Set.univ.pi fun i => Set.Icc ((σ.I i).b 0 (ExtSimplex.vertex 0))
      ((σ.I i).a (Fin.last _) (ExtSimplex.vertex 0))) ×ˢ Set.univ
  have hQ : Q ⊆ boxFamily σ.I := fun q hq i => by
    obtain ⟨h₁, h₂⟩ := hq.1 i (Set.mem_univ i)
    rw [Subsingleton.elim q.2 (ExtSimplex.vertex 0)]
    exact ⟨((σ.I i).lt _ _).trans_le h₁, h₂.trans_lt ((σ.I i).lt _ _)⟩
  have hc : IsCompact σ.M := by
    have := σ.proper Q hQ ((isCompact_univ_pi fun _ => isCompact_Icc).prod
      Set.subsingleton_univ.isCompact)
    rwa [Set.inter_eq_left.2] at this
    exact fun x hx => ⟨fun i _ => ⟨(h x hx i).1.le, (h x hx i).2.le⟩, trivial⟩
  let g : Total r n 0 → Fin n → ℝ × ℝ := fun x i =>
    (x.2.1 i - (σ.I i).b 0 (ExtSimplex.vertex 0),
      (σ.I i).a (Fin.last _) (ExtSimplex.vertex 0) - x.2.1 i)
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i, ∀ x ∈ σ.M, ε ≤ (g x i).1 ∧ ε ≤ (g x i).2 := by
    refine eventually_all.2 fun i => ?_
    have hg₁ : Continuous fun x : Total r n 0 => (g x i).1 := by fun_prop
    have hg₂ : Continuous fun x : Total r n 0 => (g x i).2 := by fun_prop
    obtain ⟨x₁, hx₁, hm₁⟩ := hc.exists_isMinOn hne hg₁.continuousOn
    obtain ⟨x₂, hx₂, hm₂⟩ := hc.exists_isMinOn hne hg₂.continuousOn
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (sub_pos.2 (h x₁ hx₁ i).1)),
      nhdsWithin_le_nhds (Iio_mem_nhds (sub_pos.2 (h x₂ hx₂ i).2))] with ε e₁ e₂ x hx
    exact ⟨(le_of_lt e₁).trans (hm₁ hx), (le_of_lt e₂).trans (hm₂ hx)⟩
  obtain ⟨ε, hε, hpos⟩ := (hev.and self_mem_nhdsWithin).exists
  refine ⟨hc, ε, hpos, fun x hx i => ?_⟩
  obtain ⟨h₁, h₂⟩ := hε i x hx
  exact ⟨by simp only [g] at h₁; linarith, by simp only [g] at h₂; linarith⟩

/-- A pushed product whose translated points avoid the cuts of the old directions is a cell as
soon as it is cut transversally in the new last direction inside the hyperplane. -/
theorem isCell_last {T : Set ℝ} {J : ∀ i, IntSimplex (kk i) 0} (hT : T ⊆ Set.Icc (0 : ℝ) 1)
    (hR : ∃ C, ∀ y, atVertex y ∈ σ.M → |P.height y| ≤ C) (hcl : closure σ.M ⊆ σ.M)
    (hout : ∀ i : Fin n, ∀ j, ∀ τ ∈ T, ∀ y, atVertex y ∈ σ.M →
      (J i.castSucc).b j (ExtSimplex.vertex 0) < y.2 i + τ * P.shift y i ∨
        y.2 i + τ * P.shift y i < (J i.castSucc).a j (ExtSimplex.vertex 0))
    (hwall : ∀ j, ∀ τ ∈ T, ∀ y, atVertex y ∈ σ.M →
      (J (Fin.last n)).a j (ExtSimplex.vertex 0) ≤ c - τ * P.height y →
      c - τ * P.height y ≤ (J (Fin.last n)).b j (ExtSimplex.vertex 0) →
        ∃ v ∈ verticalSpace σ.M (atVertex y), τ * fderiv ℝ P.height y v ≠ 0) :
    P.IsCell (Fin.last n) c σ T J J := by
  have hkey : ∀ i : Fin n, ∀ j, ∀ τ ∈ T, ∀ y, atVertex y ∈ σ.M → ∀ a,
      BdryChart.intA J J τ i.castSucc j ≤ (P.pos (Fin.last n) c (τ, y, a)).2 i.castSucc →
      (P.pos (Fin.last n) c (τ, y, a)).2 i.castSucc ≤ BdryChart.intB J J τ i.castSucc j →
        False := by
    intro i j τ hτ y hy a h₁ h₂
    rw [BdryChart.intA_self] at h₁
    rw [BdryChart.intB_self] at h₂
    have e : (P.pos (Fin.last n) c (τ, y, a)).2 i.castSucc = y.2 i + τ * P.shift y i := by
      simp [pos, Fin.insertNth_last']
    rw [e] at h₁ h₂
    rcases hout i j τ hτ y hy with h | h <;> linarith
  refine ⟨hT, hR, fun τ _ y hy a _ => σ.subset_box _ (hcl hy), fun i j τ hτ y hy a _ h₁ h₂ t => ?_,
    fun i j τ hτ y hy a _ hx h₁ h₂ => ?_⟩
  · induction i using Fin.lastCases with
    | last =>
      refine ⟨0, Submodule.zero_mem _, t (Fin.last n), fun m hm => ?_⟩
      obtain rfl := Fin.last_le_iff.1 hm
      simp [deriv_apply]
    | cast i => exact (hkey i j τ hτ y hy a h₁ h₂).elim
  · induction i using Fin.lastCases with
    | last =>
      have hx' : a - c + τ * P.height y = 0 := by simpa [pos] using hx
      rw [BdryChart.intA_self] at h₁
      rw [BdryChart.intB_self] at h₂
      have e : (P.pos (Fin.last n) c (τ, y, a)).2 (Fin.last n) = c - τ * P.height y := by
        simp [pos]
        linarith
      rw [e] at h₁ h₂
      obtain ⟨v, hv, hne⟩ := hwall j τ hτ y hy h₁ h₂
      refine ⟨v, hv, 0, by simpa [deriv_apply] using hne, fun m hm => ?_⟩
      obtain rfl := Fin.last_le_iff.1 hm
      simp [deriv_apply]
    | cast i => exact (hkey i j τ hτ y hy a h₁ h₂).elim

/-- A pushed cell agrees with the cell of a chart when their intervals do and, in the box and the
half-space, each point of either is a point of the other with the same frame. -/
theorem cell_eq_chartCell {r' : ℕ} {k : Fin (n + 1)} {T : Set ℝ}
    {J J' I I' : ∀ i, IntSimplex (kk i) 0}
    {χ : BdryChart n r'} (h : P.IsCell k c σ T J J') (h' : χ.IsCell I I')
    (w w' : Fin (l + 1) → ℝ) (hw : ∀ s, ExtSimplex.stepTime w s ∈ T)
    (hI : BdryChart.moving J J' w = BdryChart.moving I I' w')
    (h₁ : ∀ (s : ExtSimplex l) (y : σ.M) (a : ℝ),
      (P.pos k c (ExtSimplex.stepTime w s, (y.1.1, y.1.2.1), a)).2 ∈
          BdryChart.box J J' (ExtSimplex.stepTime w s) →
      0 ≤ (P.pos k c (ExtSimplex.stepTime w s, (y.1.1, y.1.2.1), a)).1 0 →
        ∃ p, extendZeroProd (r' + 1) (n + 1) (χ.pos (ExtSimplex.stepTime w' s, p)) =
            extendZeroProd (r + 1) (n + 1)
              (P.pos k c (ExtSimplex.stepTime w s, (y.1.1, y.1.2.1), a)) ∧
          ∀ i, extendZeroProd (r' + 1) (n + 1) (χ.frame (ExtSimplex.stepTime w' s, p) i) =
            extendZeroProd (r + 1) (n + 1) (P.frame k c
              (ExtSimplex.stepTime w s, (y.1.1, y.1.2.1), a) (Fold.frame σ y) i))
    (h₂ : ∀ (s : ExtSimplex l) (p : Fin (n + 1) → ℝ),
      (χ.pos (ExtSimplex.stepTime w' s, p)).2 ∈ BdryChart.box I I' (ExtSimplex.stepTime w' s) →
      0 ≤ (χ.pos (ExtSimplex.stepTime w' s, p)).1 0 →
        ∃ (y : σ.M) (a : ℝ), extendZeroProd (r' + 1) (n + 1) (χ.pos (ExtSimplex.stepTime w' s, p)) =
            extendZeroProd (r + 1) (n + 1)
              (P.pos k c (ExtSimplex.stepTime w s, (y.1.1, y.1.2.1), a)) ∧
          ∀ i, extendZeroProd (r' + 1) (n + 1) (χ.frame (ExtSimplex.stepTime w' s, p) i) =
            extendZeroProd (r + 1) (n + 1) (P.frame k c
              (ExtSimplex.stepTime w s, (y.1.1, y.1.2.1), a) (Fold.frame σ y) i)) :
    cell h w hw = BdryChart.cell h' w' := by
  refine Subtype.ext (Subtype.ext (Prod.ext hI (funext fun _ => Set.ext fun z => ?_)))
  have hb : z.1.1.2.1 ∈ BdryChart.box J J' (ExtSimplex.stepTime w z.1.1.2.2) ↔
      z.1.1.2.1 ∈ BdryChart.box I I' (ExtSimplex.stepTime w' z.1.1.2.2) := by
    rw [← BdryChart.mem_boxFamily_moving (q := z.1.1.2), hI, BdryChart.mem_boxFamily_moving]
  constructor
  · rintro ⟨⟨hbox, y, a, hp, hv⟩, hhalf⟩
    have h0 : 0 ≤ (P.pos k c (ExtSimplex.stepTime w z.1.1.2.2, (y.1.1, y.1.2.1), a)).1 0 := by
      have hh : 0 ≤ z.1.1.1 0 := hhalf
      rw [(congrArg (fun u : (ℕ → ℝ) × (Fin (n + 1) → ℝ) => u.1) hp :)] at hh
      simpa [extendZeroProd, extendZero] using hh
    obtain ⟨p, e₁, e₂⟩ := h₁ z.1.1.2.2 y a ((congrArg Prod.snd hp :) ▸ hbox) h0
    refine ⟨⟨hb.1 hbox, p, hp.trans e₁.symm, ?_⟩, hhalf⟩
    rw [hv, map_sum, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, map_smul, e₂]
  · rintro ⟨⟨hbox, p, hp, hv⟩, hhalf⟩
    have h0 : 0 ≤ (χ.pos (ExtSimplex.stepTime w' z.1.1.2.2, p)).1 0 := by
      have hh : 0 ≤ z.1.1.1 0 := hhalf
      rw [(congrArg (fun u : (ℕ → ℝ) × (Fin (n + 1) → ℝ) => u.1) hp :)] at hh
      simpa [extendZeroProd, extendZero] using hh
    obtain ⟨y, a, e₁, e₂⟩ := h₂ z.1.1.2.2 p ((congrArg Prod.snd hp :) ▸ hbox) h0
    refine ⟨⟨hb.2 hbox, y, a, hp.trans e₁, ?_⟩, hhalf⟩
    rw [hv, map_sum, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, map_smul, e₂]

end Push

end HigherFusion

end
