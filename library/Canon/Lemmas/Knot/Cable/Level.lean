/-
A Seifert surface of a torus curve meets the outer shell of the tube in a loop that runs along
the core.
-/
import Canon.Knot.Cable
import Canon.Lemmas.FundamentalGroup.Circle
import Canon.Lemmas.Knot.FibreSequence
import Canon.Lemmas.Knot.Seifert
import Canon.Lemmas.Knot.SeifertNullHomologous
import Canon.Lemmas.Knot.TubeTopology
import Canon.Lemmas.Topology.CircleLogOfLoops
import Mathlib.Topology.TietzeExtension

/-!
# The level lemma for Seifert surfaces of torus curves

Let `C` be a curve of type `(p, q)`, `q ≠ 0`, on the boundary torus of a tube `T` of a knot, and
`F` a Seifert surface of `C`.  Then some loop of `F` lies in the outer shell `‖w‖ > 1` of the
tube and runs a non-zero number of times along the core.

Otherwise the circle coordinate of the tube would have a real logarithm on the part of `F` in the
shell.  Tietze's theorem extends the logarithm from the level `‖w‖ = 2` over `F`, and the circle
coordinate inside that level and the exponential of the extension outside give a map of `F` to
the circle of degree `q` on the boundary `C`; but `C` is null-homologous in `F`.

## Main results

* `Knot.Tube.IsTorusCurve.exists_loop_seifertSurface`
-/

open scoped Manifold unitInterval Real
open Metric Set Topology

namespace Knot

variable {K C : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- A function on the image of an open map is continuous there as soon as its pull-back is. -/
theorem _root_.IsOpenMap.continuousOn_range_of_comp {X Y Z : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [TopologicalSpace Z] {T : X → Y} (hT : IsOpenMap T) {f : Y → Z}
    (hf : Continuous (f ∘ T)) : ContinuousOn f (Set.range T) := by
  rintro _ ⟨x, rfl⟩
  exact ((Filter.tendsto_map'_iff.2 hf.continuousAt).mono_left
    (hT.nhds_le x)).mono_left nhdsWithin_le_nhds

/-- **Level lemma.**  A Seifert surface of a curve of type `(p, q)`, `q ≠ 0`, on the boundary
torus of a tube contains a loop in the outer shell `‖w‖ > 1` of the tube that runs `k ≠ 0` times
along the core. -/
theorem Tube.IsTorusCurve.exists_loop_seifertSurface {T : Tube K} {p q : ℤ}
    (h : T.IsTorusCurve p q C) (hq : q ≠ 0)
    {F : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (hF : IsSeifertSurface C F) :
    ∃ x : C(I, ℝ × ℂ), (∀ s, 1 < ‖(x s).2‖ ∧ T 0 (x s) ∈ F) ∧ (x 1).2 = (x 0).2 ∧
      ∃ k : ℤ, k ≠ 0 ∧ (x 1).1 - (x 0).1 = k * (2 * π) := by
  classical
  by_contra hno
  -- the coordinates of the tube
  let θ₀ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → Circle := fun y =>
    Circle.exp (Function.invFun (T 0) y).1
  let w₀ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ℂ := fun y => (Function.invFun (T 0) y).2
  have hcoord : ∀ z : ℝ × ℂ, θ₀ (T 0 z) = Circle.exp z.1 ∧ w₀ (T 0 z) = z.2 := by
    rintro ⟨t, w⟩
    have hz : T 0 (Function.invFun (T 0) (T 0 (t, w))) = T 0 (t, w) :=
      Function.invFun_eq (f := T 0) ⟨(t, w), rfl⟩
    obtain ⟨-, h2, k, hk⟩ := T.injective
      (s := (Function.invFun (T 0) (T 0 (t, w))).1) (t := t)
      (w := (Function.invFun (T 0) (T 0 (t, w))).2) (w' := w) hz
    exact ⟨Circle.exp_eq_exp.2 ⟨k, by linarith⟩, h2⟩
  have hθ : ContinuousOn θ₀ (Set.range (T 0)) :=
    IsOpenMap.continuousOn_range_of_comp (T.isOpenMap 0) (by
      rw [show θ₀ ∘ T 0 = fun z => Circle.exp z.1 from funext fun z => (hcoord z).1]
      fun_prop)
  have hw : ContinuousOn w₀ (Set.range (T 0)) :=
    IsOpenMap.continuousOn_range_of_comp (T.isOpenMap 0) (by
      rw [show w₀ ∘ T 0 = fun z => z.2 from funext fun z => (hcoord z).2]
      fun_prop)
  have hback : ∀ y ∈ Set.range (T 0), ∀ r : ℝ, Circle.exp r = θ₀ y → T 0 (r, w₀ y) = y := by
    rintro _ ⟨⟨t, w⟩, rfl⟩ r hr
    rw [(hcoord (t, w)).1] at hr
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 hr
    rw [(hcoord (t, w)).2, hk, T.apply_add_int_mul]
  have hC : ∀ t, C 0 t = T 0 ((q : ℝ) * t, Complex.exp (((p : ℝ) * t : ℝ) * Complex.I)) := h
  -- the part of the surface in the shell misses the curve and is locally path connected
  set O : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    T 0 '' (univ ×ˢ {w : ℂ | 1 < ‖w‖}) with hO
  have hOopen : IsOpen O :=
    T.isOpenMap 0 _ (isOpen_univ.prod (isOpen_lt continuous_const continuous_norm))
  have hOC : ∀ y ∈ O, y ∉ C.carrier := by
    rintro _ ⟨⟨t, w⟩, ⟨-, hw'⟩, rfl⟩ hy
    obtain ⟨i, u, hu⟩ := mem_iUnion.1 hy
    obtain rfl : i = 0 := Subsingleton.elim _ _
    rw [hC] at hu
    rw [mem_ofPred_eq, ← (T.injective hu).2.1, Complex.norm_exp_ofReal_mul_I] at hw'
    exact lt_irrefl _ hw'
  have hlpc := hF.locallyPathConnectedSpace_diff
  let B : Set ↥(F \ C.carrier) := Subtype.val ⁻¹' O
  have hlpcB : LocallyPathConnectedSpace ↥B :=
    (hOopen.preimage continuous_subtype_val).locallyPathConnectedSpace
  have hBrange : ∀ b : ↥B, (b.1.1 : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈ Set.range (T 0) :=
    fun b => image_subset_range _ _ b.2
  let θB : C(↥B, Circle) :=
    ⟨fun b => θ₀ b.1.1, hθ.comp_continuous
      (continuous_subtype_val.comp continuous_subtype_val) hBrange⟩
  -- no loop in the shell winds along the core: there is a logarithm
  obtain ⟨G, hG⟩ := Circle.exists_log_of_forall_loop θB (fun b γ e e' hlift => by
    by_contra hne
    obtain ⟨Γ, h0, h1, hΓ⟩ := hlift
    have hγ : ∀ s, T 0 (Γ s, w₀ (γ s).1.1) = (γ s).1.1 := fun s =>
      hback _ (hBrange _) _ (hΓ s)
    have hwc : Continuous fun s => w₀ (γ s).1.1 :=
      hw.comp_continuous (by fun_prop) fun s => hBrange (γ s)
    refine hno ⟨⟨fun s => (Γ s, w₀ (γ s).1.1), Γ.continuous.prodMk hwc⟩, fun s => ?_, ?_, ?_⟩
    · refine ⟨?_, ?_⟩
      · obtain ⟨⟨t, w⟩, ⟨-, hw'⟩, hy⟩ := (γ s).2
        show 1 < ‖w₀ (γ s).1.1‖
        rw [← hy, (hcoord (t, w)).2]
        exact hw'
      · show T 0 (Γ s, w₀ (γ s).1.1) ∈ F
        rw [hγ s]
        exact (γ s).1.2.1
    · show w₀ (γ 1).1.1 = w₀ (γ 0).1.1
      rw [γ.source, γ.target]
    · have hexp : Circle.exp e' = Circle.exp e := by
        rw [← h0, ← h1, hΓ, hΓ, γ.source, γ.target]
      obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 hexp
      refine ⟨k, fun hk0 => hne (by simpa [hk0] using hk), ?_⟩
      show Γ 1 - Γ 0 = _
      rw [h0, h1, hk]
      ring)
  -- the two halves of the surface
  have : CompactSpace ↥F := isCompact_iff_compactSpace.1 hF.isCompact
  let Sin : Set ↥F := Subtype.val ⁻¹' (T 0 '' (Icc 0 (2 * π) ×ˢ closedBall 0 2))
  let Sout : Set ↥F := Subtype.val ⁻¹' (T 0 '' (univ ×ˢ ball 0 2))ᶜ
  have hin : IsClosed Sin :=
    (((isCompact_Icc.prod (isCompact_closedBall _ _)).image
      (T.continuous 0)).isClosed).preimage continuous_subtype_val
  have hout : IsClosed Sout :=
    ((T.isOpenMap 0 _ (isOpen_univ.prod isOpen_ball)).isClosed_compl).preimage
      continuous_subtype_val
  have hreduce : ∀ (t : ℝ) (w : ℂ), ‖w‖ ≤ 2 →
      T 0 (t, w) ∈ T 0 '' (Icc 0 (2 * π) ×ˢ closedBall 0 2) := by
    intro t w hw'
    refine ⟨(toIcoMod Real.two_pi_pos 0 t, w), ⟨⟨?_, ?_⟩, by simpa using hw'⟩, ?_⟩
    · simpa using (toIcoMod_mem_Ico Real.two_pi_pos 0 t).1
    · simpa using (toIcoMod_mem_Ico Real.two_pi_pos 0 t).2.le
    · exact T.apply_eq_iff.2 ⟨rfl, rfl, -toIcoDiv Real.two_pi_pos 0 t, by
        rw [toIcoMod_sub_self, zsmul_eq_mul]⟩
  have hcover : Sin ∪ Sout = univ := by
    refine eq_univ_of_forall fun y => or_iff_not_imp_right.2 fun hy => ?_
    obtain ⟨⟨t, w⟩, ⟨-, hw'⟩, hy'⟩ := notMem_compl_iff.1 hy
    rw [mem_preimage]
    rw [← hy']
    exact hreduce t w (by simpa using (mem_ball_zero_iff.1 hw').le)
  have hmid : ∀ y : ↥F, y ∈ Sin ∩ Sout → (y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈ O := by
    rintro y ⟨⟨⟨t, w⟩, ⟨-, hw'⟩, hy⟩, hy2⟩
    refine ⟨(t, w), ⟨mem_univ _, ?_⟩, hy⟩
    by_contra hlt
    rw [mem_ofPred_eq, not_lt] at hlt
    exact hy2 ⟨(t, w), ⟨mem_univ _, mem_ball_zero_iff.2 (hlt.trans_lt one_lt_two)⟩, hy⟩
  -- the logarithm on the level, extended over the surface
  let G₀ : C(↥(Sin ∩ Sout), ℝ) :=
    ⟨fun y => G ⟨⟨y.1.1, y.1.2, hOC _ (hmid y.1 y.2)⟩, hmid y.1 y.2⟩,
      G.continuous.comp (by fun_prop)⟩
  obtain ⟨G', hG'⟩ := ContinuousMap.exists_restrict_eq (hin.inter hout) G₀
  have hagree : ∀ y ∈ Sin ∩ Sout, Circle.exp (G' y) = θ₀ (y : _) := by
    intro y hy
    have h' : G' y = G₀ ⟨y, hy⟩ := DFunLike.congr_fun hG' (⟨y, hy⟩ : ↥(Sin ∩ Sout))
    rw [h']
    exact hG _
  let u₀ : ↥F → Circle := fun y => if y ∈ Sin then θ₀ y else Circle.exp (G' y)
  have huin : EqOn u₀ (fun y : ↥F => θ₀ y) Sin := fun y hy => if_pos hy
  have huout : EqOn u₀ (fun y : ↥F => Circle.exp (G' y)) Sout := by
    intro y hy
    show (if y ∈ Sin then θ₀ y else Circle.exp (G' y)) = _
    split_ifs with hy'
    exacts [(hagree y ⟨hy', hy⟩).symm, rfl]
  have hu : Continuous u₀ := by
    rw [← continuousOn_univ, ← hcover]
    refine ContinuousOn.union_of_isClosed ?_ ?_ hin hout
    · exact (hθ.comp continuous_subtype_val.continuousOn
        fun y hy => image_subset_range _ _ hy).congr huin
    · exact ((Circle.exp.continuous.comp G'.continuous).continuousOn).congr huout
  let u : C(↥F, Circle) := ⟨u₀, hu⟩
  -- the boundary would have degree q
  have hmemF : ∀ t, C 0 t ∈ F := fun t =>
    hF.carrier_subset (mem_iUnion.2 ⟨0, t, rfl⟩)
  have hmemSin : ∀ t, (⟨C 0 t, hmemF t⟩ : ↥F) ∈ Sin := fun t => by
    rw [mem_preimage]
    change C 0 t ∈ _
    rw [hC]
    exact hreduce _ _ (by rw [Complex.norm_exp_ofReal_mul_I]; norm_num)
  have hCcont : Continuous (C 0) := (C.contMDiff 0).continuous
  let ℓ : Path (⟨C 0 0, hmemF 0⟩ : ↥F) ⟨C 0 0, hmemF 0⟩ :=
    { toFun := fun s => ⟨C 0 (2 * π * s), hmemF _⟩
      continuous_toFun := (hCcont.comp (by fun_prop)).subtype_mk _
      source' := Subtype.ext (by simp)
      target' := Subtype.ext (by
        show C 0 (2 * π * ((1 : I) : ℝ)) = C 0 0
        simpa using C.periodic 0 0) }
  let Φ : FundamentalGroup ↥F ⟨C 0 0, hmemF 0⟩ →* Multiplicative ℤ :=
    (Circle.fundamentalGroupEquiv (u ⟨C 0 0, hmemF 0⟩)).toMonoidHom.comp
      (FundamentalGroup.map u ⟨C 0 0, hmemF 0⟩)
  have hnull : Φ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ℓ)) = 1 := by
    rw [← Abelianization.lift_apply_of Φ,
      hF.abelianization_eq_one ℓ fun s => mem_iUnion.2 ⟨0, _, rfl⟩, map_one]
  have hdeg : Φ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ℓ)) =
      Multiplicative.ofAdd q := by
    refine (Circle.fundamentalGroupEquiv_apply_eq_iff (ℓ.map u.continuous)
      ⟨fun s => (q : ℝ) * (2 * π * s), by fun_prop⟩ (fun s => ?_) q).2 (by simp)
    show Circle.exp ((q : ℝ) * (2 * π * s)) = u₀ ⟨C 0 (2 * π * s), hmemF _⟩
    rw [huin (hmemSin _)]
    show _ = θ₀ (C 0 (2 * π * s))
    rw [hC, (hcoord _).1]
  rw [hnull] at hdeg
  exact hq (ofAdd_eq_one.1 hdeg.symm)

end Knot
