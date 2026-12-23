/-
The leaves in a tube as a bilipschitz family of graphs.
-/
import Canon.Lemmas.FurtherProofs.TautFoliation.Source.Blend
import Canon.Lemmas.FurtherProofs.TautFoliation.Source.Glue
import Canon.Lemmas.FurtherProofs.TautFoliation.Source.Interpolation
import Canon.Lemmas.FurtherProofs.TautFoliation.Source.Tube

/-!
# Families of leaves

A tube about a leaf loop, cut open along a disc, is filled by leaves that are graphs.  Here they are
described in space by the pull-back of the form, and the holonomy is a map of the line.

## Main definitions

* `FurtherProofs.TautFoliation.IsLeafFamily a r ρ H g`: the graphs of `H` are leaves of the form
  `a`, with holonomy `g`.

## Main results

* `FurtherProofs.TautFoliation.IsTube.exists_isLeafFamily`: the leaves in a tube.
-/

open Set Filter
open scoped Manifold ContDiff Topology NNReal
open GaugeAnalysis.ContactExistence (Space3)

noncomputable section

namespace FurtherProofs.TautFoliation

/-- The graphs of the functions `H · l` are leaves of the one-form `a` on a part of space, on which
the form has period one in the first coordinate.  Near the planes on which this coordinate is an
integer the leaves are horizontal, and `g` is the holonomy between them. -/
structure IsLeafFamily (a : Space3 → Space3 [⋀^Fin 1]→L[ℝ] ℝ) (r ρ : ℝ) (H : ℝ × ℝ → ℝ → ℝ)
    (g : ℝ ≃o ℝ) : Prop where
  /-- The size in the first coordinate is positive. -/
  pos : 0 < r
  /-- The size in the first coordinate is small. -/
  le : r ≤ 1 / 8
  /-- The size in the other coordinates is positive. -/
  pos' : 0 < ρ
  /-- The form is one on the third direction. -/
  apply_single : ∀ z, a z (fun _ => EuclideanSpace.single 2 1) = 1
  /-- The form has period one. -/
  apply_add : ∀ t y s, a !₂[t + 1, y, s] = a !₂[t, y, s]
  /-- The heights are Lipschitz, and different leaves do not approach each other. -/
  isBilipschitzFamily : IsBilipschitzFamily H
  /-- The axis is in a leaf. -/
  apply_zero : ∀ t ∈ Ioo (-r) (1 + r), H (t, 0) 0 = 0
  /-- At the beginning the leaves are horizontal. -/
  eq_self : ∀ t ∈ Ioo (-r) (4 * r), ∀ y ∈ Ioo (-ρ) ρ, ∀ l, H (t, y) l = l
  /-- At the end the leaves are horizontal, at the heights given by the holonomy. -/
  eq_holonomy : ∀ t ∈ Ioo (-r) r, ∀ y ∈ Ioo (-ρ) ρ, ∀ l, H (t + 1, y) l = g l
  /-- The leaves are smooth. -/
  contDiffAt : ∀ t ∈ Ioo (-r) (1 + r), ∀ y ∈ Ioo (-ρ) ρ, ∀ l ∈ Ioo (-ρ) ρ,
    ContDiffAt ℝ ∞ (fun p => H p l) (t, y)
  /-- The form vanishes on the leaves. -/
  apply_eq_zero : ∀ t ∈ Ioo (-r) (1 + r), ∀ y ∈ Ioo (-ρ) ρ, ∀ l ∈ Ioo (-ρ) ρ, ∀ v : ℝ × ℝ,
    a !₂[t, y, H (t, y) l] (fun _ => !₂[v.1, v.2, fderiv ℝ (fun p => H p l) (t, y) v]) = 0
  /-- At the beginning the form is the differential of the third coordinate. -/
  apply_flat : ∀ t ∈ Ioo (-r) (4 * r), ∀ y ∈ Ioo (-ρ) ρ, ∀ s ∈ Ioo (-ρ) ρ,
    a !₂[t, y, s] = coordForm 2

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Space3 M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {Z : (x : M) → TangentSpace (𝓡 3) x}
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} {γ : ℝ → M} {ε : ℝ} {X : Space3 → M}

/-- The differential of a tube is periodic. -/
theorem IsTube.mfderiv_add (hX : IsTube o Z α γ ε X) (t y s : ℝ) (v : Space3) :
    (mfderiv (𝓡 3) (𝓡 3) X !₂[t + 1, y, s] v : Space3) = mfderiv (𝓡 3) (𝓡 3) X !₂[t, y, s] v := by
  let τ : Space3 → Space3 := fun z => z + EuclideanSpace.single 0 1
  have hτ : ∀ t y s, τ !₂[t, y, s] = !₂[t + 1, y, s] := fun t y s => by
    ext i
    fin_cases i <;> simp [τ]
  have h1 : X ∘ τ = X := funext fun z => by
    have : z = !₂[z 0, z 1, z 2] := by
      ext i
      fin_cases i <;> simp
    rw [this, Function.comp_apply, hτ, hX.apply_add]
  have h2 : HasFDerivAt τ (ContinuousLinearMap.id ℝ Space3) !₂[t, y, s] :=
    (hasFDerivAt_id _).add_const _
  have h3 := (((hX.contMDiff (τ !₂[t, y, s])).mdifferentiableAt (by simp)).hasMFDerivAt.comp _
    h2.hasMFDerivAt).mfderiv
  rw [h1] at h3
  rw [← hτ]
  exact (DFunLike.congr_fun h3 v).symm

/-- The pull-back of a form by a tube is periodic. -/
theorem IsTube.pullbackForm_add (hX : IsTube o Z α γ ε X) (t y s : ℝ) :
    pullbackForm X α !₂[t + 1, y, s] = pullbackForm X α !₂[t, y, s] := by
  have h : ∀ x x' : M, x = x' → ∀ u u' : Space3, u = u' →
      α x (fun _ => u) = α x' (fun _ => u') := by
    rintro x _ rfl u _ rfl
    rfl
  ext v
  have hv : v = fun _ => v 0 := funext fun i => by rw [Subsingleton.elim i 0]
  rw [hv]
  exact h _ _ (hX.apply_add t y s) _ _ (hX.mfderiv_add t y s (v 0))

/-- The leaves in a tube are a family of graphs. -/
theorem IsTube.exists_isLeafFamily (hX : IsTube o Z α γ ε X) (hε : 0 < ε)
    (hZ : ∀ x, α x (fun _ => Z x) = 1) {ρ : ℝ} {L : ℝ≥0} {w : ℝ → ℝ → ℝ → ℝ}
    (hw : IsLeafHeight α ε X ρ L w) :
    ∃ r ρ' H g, IsLeafFamily (pullbackForm X α) r ρ' H g ∧ r < ρ ∧ ρ' < ρ ∧ ρ' < ε ∧
      ∀ t ∈ Ioo (-r) (1 + r), ∀ y ∈ Ioo (-ρ') ρ', ∀ l ∈ Ioo (-ρ') ρ', H (t, y) l = w t y l := by
  set a := pullbackForm X α
  have hρ := hw.pos
  set κ := min ρ ε
  have hκ : 0 < κ := lt_min hρ hε
  have hκρ : κ ≤ ρ := min_le_left _ _
  have hκε : κ ≤ ε := min_le_right _ _
  set r := min (κ / 8) (1 / 8)
  have hr : 0 < r := by positivity
  have hrκ : r ≤ κ / 8 := min_le_left _ _
  have hr1 : r ≤ 1 / 8 := min_le_right _ _
  have hflat : ∀ t ∈ Ioo (-κ) κ, ∀ y ∈ Ioo (-κ) κ, ∀ s ∈ Ioo (-ε) ε,
      a !₂[t, y, s] = coordForm 2 := fun t ht y hy s hs => by
    ext v
    have hv : v = fun _ => v 0 := funext fun i => by rw [Subsingleton.elim i 0]
    rw [hv]
    exact hX.apply_flat t ⟨by linarith [ht.1], by linarith [ht.2]⟩ y
      ⟨by linarith [hy.1], by linarith [hy.2]⟩ s hs (v 0)
  -- at the end the leaves are horizontal
  have hend : ∀ l ∈ Ioo (-ρ) ρ, ∀ t ∈ Ioo (-κ) κ, ∀ y ∈ Ioo (-κ) κ, w (t + 1) y l = w 1 0 l := by
    intro l hl t ht y hy
    have h0 : ∀ p ∈ Ioo (1 - κ) (1 + κ) ×ˢ Ioo (-κ) κ,
        ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => w p.1 p.2 l) p ∧
          fderiv ℝ (fun p : ℝ × ℝ => w p.1 p.2 l) p = 0 := by
      rintro ⟨t, y⟩ ⟨ht, hy⟩
      have ht' : t ∈ Ioo (-ρ) (1 + ρ) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hy' : y ∈ Ioo (-ρ) ρ := ⟨by linarith [hy.1], by linarith [hy.2]⟩
      refine ⟨hw.contDiffAt t ht' y hy' l hl, ContinuousLinearMap.ext fun v => ?_⟩
      have h1 := hw.apply_eq_zero t ht' y hy' l hl v.1 v.2
      have h2 := hX.pullbackForm_add (α := α) (t - 1) y (w t y l)
      rw [sub_add_cancel] at h2
      have h3 := h2.trans (hflat _ ⟨by linarith [ht.1], by linarith [ht.2]⟩ y hy _
        (hw.mem t ht' y hy' l hl))
      exact (DFunLike.congr_fun h3 fun _ => !₂[v.1, v.2,
        fderiv ℝ (fun p : ℝ × ℝ => w p.1 p.2 l) (t, y) (v.1, v.2)]).symm.trans h1
    exact (isOpen_Ioo.prod isOpen_Ioo).is_const_of_fderiv_eq_zero (𝕜 := ℝ)
      (isPreconnected_Ioo.prod isPreconnected_Ioo)
      (fun p hp => ((h0 p hp).1.differentiableAt (by simp)).differentiableWithinAt)
      (fun p hp => (h0 p hp).2) (x := (t + 1, y)) (y := (1, 0))
      ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, hy⟩
      ⟨⟨by linarith, by linarith⟩, by linarith, hκ⟩
  have hbox : Icc (-r) (1 + r) ⊆ Ioo (-ρ) (1 + ρ) := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hbox' : Icc (-(κ / 2)) (κ / 2) ⊆ Ioo (-ρ) ρ := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  obtain ⟨H, d, hH, hd, hd', hHw⟩ := exists_isBilipschitzFamily (h := w) (a := -r) (b := 1 + r)
    (r := κ / 2) (by linarith) (by linarith)
    (hw.lipschitzOnWith.mono (prod_mono hbox (prod_mono hbox' hbox')))
    fun t ht y hy l hl l' hl' => hw.sub_le t (hbox ht) y (hbox' hy) l (hbox' hl) l' (hbox' hl')
  obtain ⟨V, hV, -, -⟩ := hH.exists_inverse
  have hHw' : ∀ t ∈ Ioo (-r) (1 + r), ∀ y ∈ Ioo (-(κ / 2)) (κ / 2),
      ∀ l ∈ Ioo (-(κ / 2)) (κ / 2), H (t, y) l = w t y l := fun t ht y hy l hl => by
    rw [hHw t (Ioo_subset_Icc_self ht) y (Ioo_subset_Icc_self hy), hd' l (Ioo_subset_Icc_self hl),
      sub_self, add_zero]
  have hHe : ∀ t ∈ Ioo (-r) (1 + r), ∀ y ∈ Ioo (-(κ / 2)) (κ / 2),
      ∀ l ∈ Ioo (-(κ / 2)) (κ / 2), (fun p => H p l) =ᶠ[𝓝 (t, y)] fun p => w p.1 p.2 l :=
    fun t ht y hy l hl => by
      filter_upwards [prod_mem_nhds (isOpen_Ioo.mem_nhds ht) (isOpen_Ioo.mem_nhds hy)] with p hp
      exact hHw' p.1 hp.1 p.2 hp.2 l hl
  have h0 : (0 : ℝ) ∈ Ioo (-(κ / 2)) (κ / 2) := ⟨by linarith, by linarith⟩
  refine ⟨r, κ / 2, H, (hH.strictMono (1, 0)).orderIsoOfSurjective _ fun s => ⟨V (1, 0) s, hV _ _⟩,
    ⟨hr, hr1, half_pos hκ, fun z => ?_, hX.pullbackForm_add, hH, fun t ht => ?_,
      fun t ht y hy l => ?_, fun t ht y hy l => ?_, fun t ht y hy l hl => ?_,
      fun t ht y hy l hl v => ?_, fun t ht y hy s hs => ?_⟩,
    by linarith, by linarith, by linarith, hHw'⟩
  · exact (congrArg (fun u => α (X z) fun _ => u) (hX.mfderiv_apply z)).trans (hZ _)
  · rw [hHw' t ht 0 h0 0 h0, hw.apply_zero t (hbox (Ioo_subset_Icc_self ht))]
  · rw [hHw t ⟨ht.1.le, by linarith [ht.2]⟩ y (Ioo_subset_Icc_self hy), hw.eq_self t
      ⟨by linarith [ht.1], by linarith [ht.2]⟩ y (hbox' (Ioo_subset_Icc_self hy)) _ (hbox' (hd l))]
    ring
  · rw [hHw (t + 1) ⟨by linarith [ht.1], by linarith [ht.2]⟩ y (Ioo_subset_Icc_self hy),
      hend _ (hbox' (hd l)) t ⟨by linarith [ht.1], by linarith [ht.2]⟩ y
        ⟨by linarith [hy.1], by linarith [hy.2]⟩]
    exact (hHw 1 ⟨by linarith, by linarith⟩ 0 (Ioo_subset_Icc_self h0) l).symm
  · exact (hw.contDiffAt t (hbox (Ioo_subset_Icc_self ht)) y (hbox' (Ioo_subset_Icc_self hy)) l
      (hbox' (Ioo_subset_Icc_self hl))).congr_of_eventuallyEq (hHe t ht y hy l hl)
  · rw [(hHe t ht y hy l hl).fderiv_eq, hHw' t ht y hy l hl]
    exact hw.apply_eq_zero t (hbox (Ioo_subset_Icc_self ht)) y (hbox' (Ioo_subset_Icc_self hy)) l
      (hbox' (Ioo_subset_Icc_self hl)) v.1 v.2
  · exact hflat t ⟨by linarith [ht.1], by linarith [ht.2]⟩ y
      ⟨by linarith [hy.1], by linarith [hy.2]⟩ s ⟨by linarith [hs.1], by linarith [hs.2]⟩

end FurtherProofs.TautFoliation
