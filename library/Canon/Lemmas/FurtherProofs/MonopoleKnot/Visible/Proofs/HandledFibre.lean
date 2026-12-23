/-
The capped Seifert surface in a closure with handles.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Proofs.KnotGenus
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.SeifertFibre
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# The capped Seifert surface in a closure with handles

A closure of a knot and the product of a torus with handles and the circle are glued crosswise along
a torus each.  The capped Seifert surface is cut along a circle, and an annulus is put in; so its
genus does not change.

## Main results

* `InstantonKnot.IsReglued.nonempty_homeomorph_fibre`: fibres into which a product is put.
* `InstantonKnot.IsSeifertMap.isOfType_fibre_handles`: the genus of the capped surface.
-/

noncomputable section

open Set Function Topology
open GaugeAnalysis GaugeAnalysis.KnotClosure
open Manifold (FlatTorus)
open scoped Manifold ContDiff

namespace FurtherProofs.InstantonKnot

attribute [local instance] finrank_real_complex_fact' Manifold.fact_finrank_euclideanSpace_succ

/-- **A product is put into a fibre.**  Two spaces are glued crosswise along collars, and functions
on them are constant along these.  If the fibre `B` of the second one is a product without the thick
collar, then the fibre of the gluing is that of the first space. -/
theorem IsReglued.nonempty_homeomorph_fibre {S Y₁ Y₂ Z : Type*} [TopologicalSpace S]
    [CompactSpace S] [TopologicalSpace Y₁] [T2Space Y₁] [TopologicalSpace Y₂] [TopologicalSpace Z]
    [T2Space Z]
    {u₁ : S × ℝ → Y₁} {u₂ : S × ℝ → Y₂} {v₁ v₂ : S × ℝ → Z} {Ψ : Y₁ ⊕ Y₂ ≃ Z}
    (X : IsReglued
      (fun q : (S ⊕ S) × ℝ => Sum.map (fun p => u₁ (p, q.2)) (fun p => u₂ (p, q.2)) q.1)
      (fun q => Sum.elim (fun p => v₁ (p, q.2)) (fun p => v₂ (p, q.2)) q.1)
      (Homeomorph.sumComm S S) Ψ) {s : ℝ} (hs : 0 < s) {A : Set Y₁} {B : Set Y₂} {C : Set S}
    (hA : IsCompact A) (hC : IsClosed C) (h₁ : ∀ p, u₁ p ∈ A ↔ p.1 ∈ C)
    (h₂ : ∀ p, u₂ p ∈ B ↔ p.1 ∈ C)
    {q : C × Icc (-s) s → Y₂} (hq : Continuous q) (hq' : Injective q)
    (hqB : range q = B \ u₂ '' (univ ×ˢ Ioo (-s) s))
    (hq₁ : ∀ p h, q (p, ⟨-s, h⟩) = u₂ (p, s)) (hq₂ : ∀ p h, q (p, ⟨s, h⟩) = u₂ (p, -s)) :
    Nonempty (A ≃ₜ {z | Sum.elim (· ∈ A) (· ∈ B) (Ψ.symm z)}) := by
  obtain ⟨δ, hδ, hδ', hcover, hmeet⟩ := exists_homeomorph_exchange_collars X hs
  have hu₁ : IsOpenEmbedding u₁ := .of_comp _ .inl
    (X.isOpenEmbedding_source.comp (IsOpenEmbedding.inl.prodMap .id))
  have hu₂ : IsOpenEmbedding u₂ := .of_comp _ .inr
    (X.isOpenEmbedding_source.comp (IsOpenEmbedding.inr.prodMap .id))
  have h0 : (0 : ℝ) ∈ Ioo (-s) s := ⟨neg_lt_zero.2 hs, hs⟩
  set E : Set Z := {z | Sum.elim (· ∈ A) (· ∈ B) (Ψ.symm z)}
  have hl (y) : Ψ (.inl y) ∈ E ↔ y ∈ A := by simp [E]
  have hr (y) : Ψ (.inr y) ∈ E ↔ y ∈ B := by simp [E]
  have hv (p) (t : ℝ) : (v₁ (p, t) ∈ E ↔ p ∈ C) ∧ (v₂ (p, t) ∈ E ↔ p ∈ C) := by
    obtain ht | ht := le_or_gt t 0
    · have e₁ : Ψ (.inl (u₁ (p, t))) = v₁ (p, t) := X.apply_of_nonpos (.inl p) t ht
      have e₂ : Ψ (.inr (u₂ (p, t))) = v₂ (p, t) := X.apply_of_nonpos (.inr p) t ht
      rw [← e₁, ← e₂, hl, hr]
      exact ⟨h₁ _, h₂ _⟩
    · have e₁ : Ψ (.inr (u₂ (p, t))) = v₁ (p, t) := X.apply_of_pos (.inr p) t ht
      have e₂ : Ψ (.inl (u₁ (p, t))) = v₂ (p, t) := X.apply_of_pos (.inl p) t ht
      rw [← e₁, ← e₂, hl, hr]
      exact ⟨h₂ _, h₁ _⟩
  have hδE (z) : δ z ∈ E ↔ z ∈ E := by
    obtain e | ⟨p, t, t', rfl, e⟩ | ⟨p, t, t', rfl, e⟩ := hδ z
    · rw [e]
    · rw [e, (hv _ _).1, (hv _ _).1]
    · rw [e, (hv _ _).2, (hv _ _).2]
  let D : Set Y₁ := A \ u₁ '' (univ ×ˢ Ioo (-s) s)
  have hD : CompactSpace D := isCompact_iff_compactSpace.1
    (hA.diff (hu₁.isOpenMap _ (isOpen_univ.prod isOpen_Ioo)))
  have := isCompact_iff_compactSpace.1 hC.isCompact
  have := isCompact_iff_compactSpace.1 hA
  have hqm (x) : q x ∈ B \ u₂ '' (univ ×ˢ Ioo (-s) s) := hqB ▸ mem_range_self x
  have hΨ : Continuous fun y : D => Ψ (.inl y) := continuous_iff_continuousAt.2 fun y => by
    refine ContinuousAt.comp (f := fun y : D => Sum.inl (y : Y₁)) (X.continuousAt _ ?_)
      (continuous_inl.comp continuous_subtype_val).continuousAt
    rintro ⟨p | p, h⟩
    · exact y.2.2 ⟨(p, 0), ⟨trivial, h0⟩, Sum.inl_injective h⟩
    · exact Sum.inr_ne_inl h
  have hΨ' : Continuous fun x => Ψ (.inr (q x)) := continuous_iff_continuousAt.2 fun x => by
    refine ContinuousAt.comp (f := fun x => Sum.inr (q x)) (X.continuousAt _ ?_)
      (continuous_inr.comp hq).continuousAt
    rintro ⟨p | p, h⟩
    · exact Sum.inl_ne_inr h
    · exact (hqm x).2 ⟨(p, 0), ⟨trivial, h0⟩, Sum.inr_injective h⟩
  let f : C(D ⊕ C × Icc (-s) s, A) :=
    ⟨Sum.elim (fun y => ⟨y, y.2.1⟩) fun x => ⟨u₁ (x.1, x.2), (h₁ _).2 x.1.2⟩, by fun_prop⟩
  let g : C(D ⊕ C × Icc (-s) s, E) :=
    ⟨Sum.elim (fun y => ⟨δ (Ψ (.inl y)), (hδE _).2 ((hl _).2 y.2.1)⟩)
      fun x => ⟨Ψ (.inr (q x)), (hr _).2 (hqm x).1⟩,
      ((δ.continuous.comp hΨ).subtype_mk _).sumElim (hΨ'.subtype_mk _)⟩
  have hf : IsQuotientMap f := .of_surjective_continuous (fun y => by
    by_cases hy : (y : Y₁) ∈ u₁ '' (univ ×ˢ Ioo (-s) s)
    · obtain ⟨⟨p, t⟩, ⟨-, ht⟩, hy⟩ := hy
      exact ⟨.inr (⟨p, (h₁ (p, t)).1 (hy ▸ y.2)⟩, ⟨t, Ioo_subset_Icc_self ht⟩), Subtype.ext hy⟩
    · exact ⟨.inl ⟨y, y.2, hy⟩, rfl⟩) f.continuous
  have hg : IsQuotientMap g := .of_surjective_continuous (fun z => by
    obtain ⟨y, hy, e⟩ | ⟨y, hy, e⟩ := hcover z
    · exact ⟨.inl ⟨y, (hl y).1 ((hδE _).1 (e ▸ z.2)), hy⟩, Subtype.ext e⟩
    · obtain ⟨x, rfl⟩ := hqB.ge ⟨(hr y).1 (e ▸ z.2), hy⟩
      exact ⟨.inr x, Subtype.ext e⟩) g.continuous
  have hc (y : D) (x : C × Icc (-s) s) : (y : Y₁) = u₁ (x.1, x.2) ↔
      δ (Ψ (.inl y)) = Ψ (.inr (q x)) := by
    obtain ⟨p, t, ht⟩ := x
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have h3 : ¬(-s < t ∧ t < s) := fun h3 => y.2.2 ⟨(p, t), ⟨trivial, h3⟩, h.symm⟩
      obtain rfl | rfl : t = -s ∨ t = s := by
        by_contra! h4
        exact h3 ⟨ht.1.lt_of_ne' h4.1, ht.2.lt_of_ne h4.2⟩
      · rw [h, (hδ' p).1, hq₁]
      · rw [h, (hδ' p).2, hq₂]
    · have hs' : -s ≤ s := neg_le_self hs.le
      obtain ⟨p', hp | hp⟩ := hmeet y y.2.2 _ (hqm _).2 h
      · have h3 : p' ∈ C := (h₂ (p', s)).1 (hp ▸ (hqm _).1)
        obtain ⟨rfl, h4⟩ := Prod.ext_iff.1 (hq' (hp.trans (hq₁ ⟨p', h3⟩ ⟨le_rfl, hs'⟩).symm))
        obtain rfl : t = -s := congrArg Subtype.val h4
        rw [hp, ← (hδ' p').1] at h
        exact Sum.inl_injective (Ψ.injective (δ.injective h))
      · have h3 : p' ∈ C := (h₂ (p', -s)).1 (hp ▸ (hqm _).1)
        obtain ⟨rfl, h4⟩ := Prod.ext_iff.1 (hq' (hp.trans (hq₂ ⟨p', h3⟩ ⟨hs', le_rfl⟩).symm))
        obtain rfl : t = s := congrArg Subtype.val h4
        rw [hp, ← (hδ' p').2] at h
        exact Sum.inl_injective (Ψ.injective (δ.injective h))
  have hfg : Setoid.ker f = Setoid.ker g := Setoid.ext fun a b => by
    rw [Setoid.ker_def, Setoid.ker_def]
    obtain y | x := a <;> obtain y' | x' := b
    · simp [f, g, Subtype.ext_iff]
    · exact ⟨fun h => Subtype.ext ((hc y x').1 (congrArg Subtype.val h)),
        fun h => Subtype.ext ((hc y x').2 (congrArg Subtype.val h))⟩
    · exact ⟨fun h => Subtype.ext ((hc y' x).1 (congrArg Subtype.val h.symm)).symm,
        fun h => Subtype.ext ((hc y' x).2 (congrArg Subtype.val h.symm)).symm⟩
    · simp [f, g, hu₁.injective.eq_iff, hq'.eq_iff, Prod.ext_iff, Subtype.ext_iff]
  exact ⟨hf.homeomorph.symm.trans (hfg ▸ hg.homeomorph)⟩

/-- The angles of the points of a circle away from `1`. -/
private theorem exists_exp_iff {a : ℝ} (h0 : 0 ≤ a) (ha : a ≤ Real.pi) (b : Circle) :
    (∃ ψ : ℝ, |ψ| ≤ Real.pi - a ∧ Circle.exp (Real.pi + ψ) = b) ↔ (b : ℂ).re ≤ Real.cos a := by
  have h1 (ψ : ℝ) (hψ : |ψ| ≤ Real.pi) : |ψ| ≤ Real.pi - a ↔ -Real.cos ψ ≤ Real.cos a := by
    rw [← Real.cos_abs ψ, neg_le, ← Real.cos_pi_sub, Real.strictAntiOn_cos.le_iff_ge
      ⟨sub_nonneg.2 ha, sub_le_self _ h0⟩ ⟨abs_nonneg ψ, hψ⟩]
  have h2 (ψ : ℝ) : (Circle.exp (Real.pi + ψ) : ℂ).re = -Real.cos ψ := by
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, add_comm, Real.cos_add_pi]
  refine ⟨?_, fun h => ?_⟩
  · rintro ⟨ψ, hψ, rfl⟩
    rw [h2]
    exact (h1 ψ (hψ.trans (sub_le_self _ h0))).1 hψ
  · obtain ⟨ψ, hψ, rfl⟩ : ∃ ψ : ℝ, |ψ| ≤ Real.pi ∧ Circle.exp (Real.pi + ψ) = b := by
      refine ⟨Complex.arg (b / Circle.exp Real.pi : Circle), Complex.abs_arg_le_pi _, ?_⟩
      rw [Circle.exp_add, Circle.exp_arg, mul_div_cancel]
    exact ⟨ψ, (h1 ψ hψ).2 (h2 ψ ▸ h), rfl⟩

/-- The torus over a circle of a torus with handles is an annulus without the thick collar. -/
private theorem IsHandledTorus.exists_annulus {F R : Type} [TopologicalSpace F]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [TopologicalSpace R]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) R] {g : ℕ} {N : Set (Circle × Circle)}
    {J : Circle × Circle → F} (hJ : IsHandledTorus g N J) {Q : F × Circle → R} (hQ : Bijective Q)
    (hQ' : IsLocalDiffeomorph ((𝓡 2).prod (𝓡 1)) (𝓡 3) ∞ Q) {B : Set R}
    (hB : ∀ x ∉ N, ∀ b, Q (J x, b) ∈ B ↔ x.1 = 1) (hB' : ∀ y ∉ J '' Nᶜ, ∀ b, Q (y, b) ∉ B) :
    ∃ q : {p : FlatTorus 2 | FlatTorus.piCircle p 0 = 1} × Icc (-thickness) thickness → R,
      Continuous q ∧ Injective q ∧
        range q = B \ handleCollar J Q '' (univ ×ˢ Ioo (-thickness) thickness) ∧
        (∀ p h, q (p, ⟨-thickness, h⟩) = handleCollar J Q (p, thickness)) ∧
        ∀ p h, q (p, ⟨thickness, h⟩) = handleCollar J Q (p, -thickness) := by
  have hN (b : Circle) : (1, b) ∉ N := fun hb => by
    have := (hJ.neg _ hb).1.1
    norm_num at this
  have hπ := Real.pi_pos
  have h0 := thickness_pos
  let φ (t : ℝ) : ℝ := Real.pi + (Real.pi - Real.pi / 10) * (t / thickness)
  have hφ (t : Icc (-thickness) thickness) :
      |(Real.pi - Real.pi / 10) * (t / thickness)| ≤ Real.pi - Real.pi / 10 := by
    rw [abs_mul, abs_div, abs_of_pos h0, abs_of_pos (show 0 < Real.pi - Real.pi / 10 from sub_pos.2
        (div_lt_self hπ (by norm_num)))]
    exact mul_le_of_le_one_right (sub_nonneg.2 (div_le_self hπ.le (by norm_num)))
        ((div_le_one h0).2 (abs_le.2 t.2))
  have hcos : 0 < Real.cos (Real.pi / 10) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  refine ⟨fun x => Q (J (1, Circle.exp (φ x.2)), FlatTorus.piCircle (x.1 : FlatTorus 2) 1),
    hQ'.contMDiff.continuous.comp (Continuous.prodMk (continuous_iff_continuousAt.2 fun x =>
      ContinuousAt.comp (f := fun x : {p : FlatTorus 2 | FlatTorus.piCircle p 0 = 1} ×
          Icc (-thickness) thickness => (1, Circle.exp (φ x.2)))
        (hJ.isLocalDiffeomorphAt _ (hN _)).contMDiffAt.continuousAt
        (Continuous.continuousAt (by fun_prop)))
      ((continuous_apply 1).comp (FlatTorus.piCircle.continuous.comp
        (continuous_subtype_val.comp continuous_fst)))), ?_, ?_, fun p h => ?_, fun p h => ?_⟩
  · rintro ⟨p, t⟩ ⟨p', t'⟩ e
    obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 (hQ.injective e)
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (congrArg Prod.snd (hJ.injOn (hN _) (hN _) e₁))
    refine Prod.ext (Subtype.ext (FlatTorus.piCircle.injective (funext (Fin.forall_fin_two.2
      ⟨p.2.trans p'.2.symm, e₂⟩)))) (Subtype.ext ?_)
    have h1 := abs_le.1 (hφ t)
    have h2 := abs_le.1 (hφ t')
    have h3 : (Real.pi - Real.pi / 10) * (t / thickness) =
        (Real.pi - Real.pi / 10) * (t' / thickness) + m * (2 * Real.pi) := by
      simp only [φ] at hm
      linarith
    obtain rfl : m = 0 := Int.abs_lt_one_iff.1 (by
      rify
      refine abs_lt.2 ⟨?_, ?_⟩ <;> nlinarith)
    rw [Int.cast_zero, zero_mul, add_zero] at h3
    exact (div_left_inj' h0.ne').1 (mul_left_cancel₀
        ((sub_pos.2 (div_lt_self hπ (by norm_num))).ne') h3)
  · ext y
    obtain ⟨⟨y, b⟩, rfl⟩ := hQ.surjective y
    rw [Set.mem_sdiff, apply_mem_image_handleCollar hQ.injective]
    refine ⟨?_, fun ⟨hy, hy'⟩ => ?_⟩
    · rintro ⟨⟨p, t⟩, e⟩
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (hQ.injective e)
      refine ⟨(hB _ (hN _) _).2 rfl, ?_⟩
      rintro ⟨x, hx, e'⟩
      rw [hJ.injOn (fun h' => ?_) (hN _) e'] at hx
      · exact hx.not_ge ((exists_exp_iff (by positivity) (div_le_self hπ.le (by norm_num)) _).1
          ⟨_, hφ t, rfl⟩)
      · exact (hcos.trans hx).not_gt (hJ.neg x h').2.1
    · obtain ⟨x, hx, rfl⟩ : y ∈ J '' Nᶜ := by_contra fun h => hB' y h b hy
      obtain ⟨ψ, hψ, e⟩ := (exists_exp_iff (by positivity) (div_le_self hπ.le (by norm_num)) x.2).2
        (not_lt.1 fun h' => hy' ⟨x, h', rfl⟩)
      have h1 : 0 < Real.pi - Real.pi / 10 := sub_pos.2 (div_lt_self hπ (by norm_num))
      have h2 : φ (thickness * (ψ / (Real.pi - Real.pi / 10))) = Real.pi + ψ := by
        simp only [φ]
        field_simp
      have h3 : |thickness * (ψ / (Real.pi - Real.pi / 10))| ≤ thickness := by
        rw [abs_mul, abs_div, abs_of_pos h0, abs_of_pos h1]
        exact mul_le_of_le_one_right h0.le ((div_le_one h1).2 hψ)
      refine ⟨(⟨FlatTorus.piCircle.symm ![1, b], by simp⟩, ⟨_, abs_le.1 h3⟩), ?_⟩
      simp [h2, e, ← (hB x hx b).1 hy]
  · rw [handleCollar, torusBand, arctan_thickness, show FlatTorus.piCircle (p : FlatTorus 2) 0 = 1
      from p.2, show (0 + 1 / 4 * (2 * Real.pi / 5) : ℝ) = φ (-thickness) by
        simp only [φ]
        rw [neg_div, div_self h0.ne']
        ring]
  · have h1 : Circle.exp (φ thickness) = Circle.exp (-(Real.pi / 10)) := by
      rw [show φ thickness = -(Real.pi / 10) + 2 * Real.pi by
        simp only [φ]
        rw [div_self h0.ne']
        ring, Circle.exp_add, Circle.exp_two_pi, mul_one]
    rw [handleCollar, torusBand, Real.arctan_neg, arctan_thickness,
      show FlatTorus.piCircle (p : FlatTorus 2) 0 = 1 from p.2,
      show (0 + 1 / 4 * -(2 * Real.pi / 5) : ℝ) = -(Real.pi / 10) by ring, ← h1]

/-- The Seifert surface capped off in a closure with handles has one more handle. -/
theorem IsSeifertMap.isOfType_fibre_handles
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Knot.Tube K}
    {S : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} {δ : ℝ}
    {θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ℂ} (h : IsSeifertMap T S δ θ) {n g : ℕ}
    (hS : Surface.IsOfType S n 1 0) {F R Z : Type} [TopologicalSpace F]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [TopologicalSpace R]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) R] [IsManifold (𝓡 3) ∞ R] [TopologicalSpace Z]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z] [IsManifold (𝓡 3) ∞ Z] [T2Space Z]
    {N : Set (Circle × Circle)} {J : Circle × Circle → F} (hJ : IsHandledTorus g N J)
    {Q : F × Circle → R} (hQ : Bijective Q)
    (hQ' : IsLocalDiffeomorph ((𝓡 2).prod (𝓡 1)) (𝓡 3) ∞ Q)
    {oY : Manifold.Orientation (𝓡 3) (Closed T)} {oR : Manifold.Orientation (𝓡 3) R}
    {oZ : Manifold.Orientation (𝓡 3) Z} {v₁ v₂ : FlatTorus 2 × ℝ → Z} {Ψ : Closed T ⊕ R ≃ Z}
    (X : IsCrossGluing oY oR oZ (middleCollar T) (handleCollar J Q) v₁ v₂ Ψ) {κ : R → ℂ}
    (hκ1 : ∀ x ∉ N, ∀ b, κ (Q (J x, b)) = collapse δ x.1)
    (hκ2 : ∀ y ∉ J '' Nᶜ, ∀ b, κ (Q (y, b)) = -1) :
    Surface.IsOfType {z | Sum.elim (cappedDual T δ θ) κ (Ψ.symm z) = 1} (n + 1) 0 0 := by
  have hcol (x : Circle) : collapse δ x = 1 ↔ x = 1 := by
    rw [collapse_eq_one_iff h.pos h.le_one (Circle.norm_coe _), Circle.coe_eq_one]
  have hA := h.isOfType_cappedDual hS
  obtain ⟨q, hq, hq', hqB, hq₁, hq₂⟩ := hJ.exists_annulus hQ hQ' (B := {y | κ y = 1})
    (fun x hx b => (hκ1 x hx b ▸ hcol x.1 :)) fun y hy b hb => by
      rw [mem_ofPred_eq, hκ2 y hy b] at hb
      norm_num at hb
  obtain ⟨e⟩ := X.isReglued.nonempty_homeomorph_fibre thickness_pos
    (A := {y | cappedDual T δ θ y = 1}) (isCompact_iff_compactSpace.2 hA.compactSpace)
    (isClosed_singleton.preimage ((continuous_apply 0).comp FlatTorus.piCircle.continuous))
    (fun p => (h.cappedDual_middleCollar p ▸ hcol _ :))
    (fun p => ((hκ1 _ (hJ.notMem_torusBand p) _) ▸ hcol _ :)) hq hq' hqB hq₁ hq₂
  refine hA.of_homeomorph (e.trans (Homeomorph.setCongr (Set.ext fun z => ?_)))
  simp only [mem_ofPred_eq]
  rcases Ψ.symm z with y | y <;> rfl

end FurtherProofs.InstantonKnot
