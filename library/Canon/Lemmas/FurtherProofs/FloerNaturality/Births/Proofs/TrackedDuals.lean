/-
A push that carries one dual circle to another one, and its loop.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.NearDuals
import Mathlib.Topology.Subpath

/-!
# Pushing one dual circle to another one

Any dual circle of a cut is carried to any other one, up to isotopy, by a push of the second new
point along a loop. The two arcs say what this loop is, up to a short path near the first new point:
the first arc followed by the loop is homotopic to the second one, off the first new point.

Route: the dual circles are made straight, and then a push carries one arc to the other. The three
isotopies together carry the first arc to the second one.

## Main results

* `FurtherProofs.FloerNaturality.exists_homotopy_tracks`: a path that is carried by an isotopy;
* `FurtherProofs.FloerNaturality.Cut.Dual.exists_isFootPush`: the push and its loop.
-/

noncomputable section

open Set Filter Topology TopologicalSpace Canon
open scoped Manifold ContDiff unitInterval
open Homeomorph (fixing)
open Surface.DehnLickorish (continuous_symm_family)

namespace FurtherProofs.FloerNaturality

/-- An isotopy from the identity that rests off an open set carries a path there: the path followed
by the track of its end is homotopic to the track of its start followed by the image. -/
theorem exists_homotopy_tracks {X : Type*} [TopologicalSpace X] [T2Space X] {U : Opens X}
    {G : I → X ≃ₜ X} (hG : Continuous fun p : I × X => G p.1 p.2)
    (hGU : ∀ t, G t ∈ fixing (U : Set X)ᶜ) (hG0 : G 0 = 1) {x x' y : X} {a : Path x y}
    {τ : Path y y} {δ : Path x x'} {a' : Path x' y} (ha : ∀ t, a t ∈ U) (hτ : ∀ t, τ t = G t y)
    (hδ : ∀ t, δ t = G t x) (ha' : ∀ t, a' t = G 1 (a t)) :
    ∃ H : (a.trans τ).Homotopy (δ.trans a'), ∀ z, H z ∈ U := by
  let f : ∀ t, U ≃ₜ U := fun t => onOpens U ⟨G t, hGU t⟩
  have hf : Continuous fun p : I × U => f p.1 p.2 :=
    (hG.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _
  let A : (ContinuousMap.id U).Homotopy ⟨f 1, (f 1).continuous⟩ :=
    { toFun := fun z => f z.1 z.2
      continuous_toFun := hf
      map_zero_left := fun y => Subtype.ext (congrArg (fun g : X ≃ₜ X => g y) hG0)
      map_one_left := fun _ => rfl }
  let b : Path (⟨x, a.source ▸ ha 0⟩ : U) ⟨y, a.target ▸ ha 1⟩ :=
    ⟨⟨fun t => ⟨a t, ha t⟩, a.continuous.subtype_mk ha⟩, Subtype.ext a.source,
      Subtype.ext a.target⟩
  obtain ⟨H⟩ := Path.Homotopic.map_trans_evalAt A b
  have h0 : ∀ t, (H (0, t) : X) = (a.trans τ) t := fun t => by
    refine (congrArg Subtype.val ((H.apply_zero t).trans (Path.trans_apply _ _ t))).trans
      (Eq.trans ?_ (Path.trans_apply _ _ t).symm)
    split_ifs
    exacts [rfl, (hτ _).symm]
  have h1 : ∀ t, (H (1, t) : X) = (δ.trans a') t := fun t => by
    refine (congrArg Subtype.val ((H.apply_one t).trans (Path.trans_apply _ _ t))).trans
      (Eq.trans ?_ (Path.trans_apply _ _ t).symm)
    split_ifs
    exacts [(hδ _).symm, (ha' _).symm]
  exact ⟨{ toFun := fun z => H z
           continuous_toFun := continuous_subtype_val.comp H.continuous
           map_zero_left := h0
           map_one_left := h1
           prop' := fun t s hs => (congrArg Subtype.val (H.eq_fst t hs)).trans
             ((congrArg Subtype.val (H.apply_zero s)).symm.trans (h0 s)) }, fun z => (H z).2⟩

variable {F : BasedSurface} {K : Cut F}

open BasedSurface

/-- A smooth isotopy from the identity is a family of homeomorphisms. -/
theorem exists_family_of_isSmoothlyIsotopicToId {S : BasedSurface} {P : Set S} {h : S → S}
    (hh : IsSmoothlyIsotopicToId (𝓡 2) P h) :
    ∃ A : I → S ≃ₜ S, (Continuous fun p : I × S => A p.1 p.2) ∧ (∀ t, A t ∈ fixing P) ∧ A 0 = 1 ∧
      ∀ y, A 1 y = h y := by
  obtain ⟨A, B, hA, hB, hBA, hAB, hP, h0, h1⟩ := hh
  have hc : ∀ {C : ℝ × S → S}, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞ C → ∀ t : I,
      Continuous fun y => C (t, y) := fun hC t =>
    hC.continuous.comp (continuous_const.prodMk continuous_id)
  exact ⟨fun t => ⟨⟨fun y => A (t, y), fun y => B (t, y), hBA t, hAB t⟩, hc hA t, hc hB t⟩,
    hA.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd),
    fun t y hy => hP t y hy, Homeomorph.ext h0, h1⟩

/-- The arc of a dual circle joins the two new points. -/
theorem Cut.Dual.exists_path (e : K.Dual) :
    ∃ b : Path (K.cap.disc₁ 0 : K.base) (K.cap.disc₂ 0), Function.Injective b ∧
      ∀ t, b t ∈ e.arc := by
  obtain ⟨f, hf, hfi, hfe⟩ := exists_range_eq_arc (c := K.cap) e.isTransverse e.crossing
  obtain ⟨u, hu⟩ : K.cap.disc₁ 0 ∈ range f := hfe ▸ .inl (.inl rfl)
  obtain ⟨v, hv⟩ : K.cap.disc₂ 0 ∈ range f := hfe ▸ .inl (.inr rfl)
  have huv : (v : ℝ) - u ≠ 0 := fun h => by
    obtain rfl : v = u := Subtype.ext (sub_eq_zero.1 h)
    exact disjoint_left.1 K.cap.disjoint_discs ⟨0, rfl⟩ ⟨0, hv.symm.trans hu⟩
  refine ⟨((⟨⟨f, hf⟩, rfl, rfl⟩ : Path (f 0) (f 1)).subpath u v).cast hu.symm hv.symm,
    fun s t h => Subtype.ext ?_, fun t => hfe.subset ⟨Icc.convexComb u v t, rfl⟩⟩
  have h1 := congrArg Subtype.val (hfi (show f (Icc.convexComb u v s) = f (Icc.convexComb u v t)
    from h))
  simp only [Icc.coe_convexComb] at h1
  exact mul_right_cancel₀ huv (by linarith)

/-- **Pushing one dual circle to another one.** Some push `h` of the second new point carries the
dual circle `e` to one that no invariant relation tells from `e'`. Its loop `τ` is found from the
arcs without the first new point: from a start near that point the arc of `e` followed by `τ` is
homotopic to the arc of `e'`, after a short path `δ` between the two starts. -/
theorem Cut.Dual.exists_isFootPush (e e' : K.Dual) {O : Set K.base}
    (hO : O ∈ 𝓝 (K.cap.disc₁ 0 : K.base)) :
    ∃ (g : Diffeo F F) (h : Diffeo K.base K.base)
      (τ : Path (K.cap.disc₂ 0 : K.base) (K.cap.disc₂ 0)) (x x' : K.cap.surface.carrier)
      (a : Path x (K.cap.disc₂ 0)) (a' : Path x' (K.cap.disc₂ 0)) (δ : Path x x')
      (H : (a.trans τ).Homotopy (δ.trans a')), K.IsFootPush τ h ∧ K.Induces K g h ∧
        (∀ r, K.IsInvariantRel r → ∀ e₁ : K.Dual, g '' e.curve.range = e₁.curve.range → r e₁ e') ∧
          (∀ t, a t ∈ e.arc \ {K.cap.disc₁ 0}) ∧ (∀ t, a' t ∈ e'.arc \ {K.cap.disc₁ 0}) ∧
            (∀ t, δ t ∈ O \ {K.cap.disc₁ 0}) ∧ ∀ z, H z ∈ K.offFoot := by
  obtain ⟨g₁, h₁, e₁, hK₁, hg₁, hh₁, he₁, hs₁⟩ := e.exists_isStraight
  obtain ⟨g₂, h₂, e₂, hK₂, hg₂, hh₂, he₂, hs₂⟩ := e'.exists_isStraight
  obtain ⟨h₀, hh₀, ha₀, hi₀⟩ := Dual.exists_image_arc hs₁ hs₂
  obtain ⟨g₀, hK₀, hg₀⟩ := K.exists_induces_of_eventually_eq h₀ hh₀
  have he₀ := Dual.image_curve_of_image_arc hs₁ hs₂ hK₀ (fun x hx => (hg₀ x hx).self_of_nhds) ha₀
  obtain ⟨L, hL, hLU, hL0, hL1, τ₀, hτ₀⟩ := Surface.exists_track_of_isotopicThrough_one
    (G := fixing (K.offFoot : Set K.base)ᶜ) (x := (K.cap.disc₂ 0 : K.base))
    (f := h₀.toDiffeomorph.toHomeomorph) (by rw [compl_offFoot]; exact hi₀)
    (hh₀ _ (.inr rfl)).self_of_nhds
  obtain ⟨A₁, hA₁, hAP₁, hA₁0, hA₁1⟩ := exists_family_of_isSmoothlyIsotopicToId (S := K.base) hh₁
  obtain ⟨A₂, hA₂, hAP₂, hA₂0, hA₂1⟩ := exists_family_of_isSmoothlyIsotopicToId (S := K.base) hh₂
  have hP : ∀ {f : K.base ≃ₜ K.base}, f ∈ fixing (insert K.base.point K.cap.centres) →
      f ∈ fixing (K.offFoot : Set K.base)ᶜ := fun hf y hy => hf y (by
    rw [compl_offFoot] at hy
    exact hy.imp id .inl)
  have hmem : ∀ {f : K.base ≃ₜ K.base}, f ∈ fixing (K.offFoot : Set K.base)ᶜ → ∀ {y : K.base},
      y ∈ K.offFoot → f y ∈ K.offFoot := fun hf _ hy => (onOpens K.offFoot ⟨_, hf⟩ ⟨_, hy⟩).2
  have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) K.base
  have hA₂' := continuous_symm_family hA₂
  -- the isotopy from one arc to the other
  let G : I → K.base ≃ₜ K.base := fun t => (A₂ t)⁻¹ * L t * A₁ t
  have hG : Continuous fun p : I × K.base => G p.1 p.2 :=
    hA₂'.comp (continuous_fst.prodMk (hL.comp (continuous_fst.prodMk hA₁)))
  have hGU : ∀ t, G t ∈ fixing (K.offFoot : Set K.base)ᶜ := fun t =>
    mul_mem (mul_mem (inv_mem (hP (hAP₂ t))) (hLU t)) (hP (hAP₁ t))
  have hG0 : G 0 = 1 := by simp [G, hA₁0, hA₂0, hL0]
  have hG1 : ∀ y ∈ e.arc, G 1 y ∈ e'.arc := fun y hy => by
    have h1 : L 1 (A₁ 1 y) ∈ e₂.arc := by
      rw [hL1, ← ha₀]
      refine mem_image_of_mem h₀ ?_
      rw [hA₁1, ← Dual.image_arc hK₁ (fun z hz => (hA₁1 z).symm.trans (hAP₁ 1 z (.inr hz))) he₁]
      exact mem_image_of_mem _ hy
    rw [← Dual.image_arc hK₂ (fun z hz => (hA₂1 z).symm.trans (hAP₂ 1 z (.inr hz))) he₂] at h1
    obtain ⟨z, hz, hzy⟩ := h1
    exact ((A₂ 1).symm_apply_eq.2 (hzy.symm.trans (hA₂1 z).symm)) ▸ hz
  have hq : ∀ t, (A₂ t)⁻¹ (K.cap.disc₂ 0) = K.cap.disc₂ 0 := fun t =>
    inv_mem (hAP₂ t) _ (.inr (.inr rfl))
  have hLq : L 1 (K.cap.disc₂ 0) = K.cap.disc₂ 0 := (hτ₀ 1).symm.trans τ₀.target
  have hGq : ∀ t, G t (K.cap.disc₂ 0) = (A₂ t)⁻¹ (L t (K.cap.disc₂ 0)) := fun t =>
    congrArg (fun y => (A₂ t)⁻¹ (L t y)) (hAP₁ t _ (.inr (.inr rfl)))
  let τ : Path (K.cap.disc₂ 0 : K.base) (K.cap.disc₂ 0) :=
    ⟨⟨fun t => G t (K.cap.disc₂ 0), hG.comp (continuous_id.prodMk continuous_const)⟩,
      congrArg (fun f : K.base ≃ₜ K.base => f (K.cap.disc₂ 0)) hG0,
      (hGq 1).trans ((congrArg _ hLq).trans (hq 1))⟩
  let Hτ : τ₀.Homotopy τ :=
    { toFun := fun z => (A₂ (z.1 * z.2))⁻¹ (L z.2 (K.cap.disc₂ 0))
      continuous_toFun := hA₂'.comp ((continuous_fst.mul continuous_snd).prodMk
        (hL.comp (continuous_snd.prodMk continuous_const)))
      map_zero_left := fun t => by
        rw [zero_mul, hA₂0]
        exact (hτ₀ t).symm
      map_one_left := fun t => by
        rw [one_mul]
        exact (hGq t).symm
      prop' := by
        rintro s t (rfl | rfl)
        · exact (congrArg _ ((hτ₀ 0).symm.trans τ₀.source)).trans ((hq _).trans τ₀.source.symm)
        · exact (congrArg _ hLq).trans ((hq _).trans τ₀.target.symm) }
  have hpush : K.IsFootPush τ h₀ := ⟨hh₀, L, τ₀, Hτ, hL, hLU, hL0, fun y => by rw [hL1]; rfl, hτ₀,
    fun z => hmem (inv_mem (hP (hAP₂ _))) (hmem (hLU _) mem_offFoot)⟩
  -- the start of the path
  obtain ⟨b, hb, hbe⟩ := e.exists_path
  have hev : ∀ᶠ y in 𝓝 (K.cap.disc₁ 0 : K.base), ∀ t ∈ (univ : Set I), G t y ∈ O := by
    refine isCompact_univ.eventually_forall_of_forall_eventually fun t _ => ?_
    refine (hG.comp continuous_swap).continuousAt.eventually (?_ : O ∈ 𝓝 (G t (K.cap.disc₁ 0)))
    rwa [hGU t _ fun h => h.2 rfl]
  have : (𝓝[>] (0 : I)).NeBot := nhdsGT_neBot_of_exists_gt ⟨1, zero_lt_one⟩
  obtain ⟨u, hu, hu0⟩ := ((((b.continuous.tendsto' 0 _ b.source).eventually hev).filter_mono
    nhdsWithin_le_nhds).and (self_mem_nhdsWithin : Ioi (0 : I) ∈ 𝓝[>] 0)).exists
  have hbu : ∀ t, b (Icc.convexComb u 1 t) ≠ K.cap.disc₁ 0 := fun t h =>
    (hu0.trans_le (Icc.le_convexComb le_top t)).ne (hb (b.source.trans h.symm))
  have hne : ∀ t y, y ≠ K.cap.disc₁ 0 → G t y ≠ K.cap.disc₁ 0 := fun t y hy h =>
    hy ((G t).injective (h.trans (hGU t _ fun h => h.2 rfl).symm))
  let a : Path (b u : K.base) (K.cap.disc₂ 0) := (b.subpath u 1).cast rfl b.target.symm
  have ha : ∀ t, a t ∈ e.arc \ {K.cap.disc₁ 0} := fun t => ⟨hbe _, hbu t⟩
  let δ : Path (b u : K.base) (G 1 (b u)) :=
    ⟨⟨fun t => G t (b u), hG.comp (continuous_id.prodMk continuous_const)⟩,
      congrArg (fun f : K.base ≃ₜ K.base => f (b u)) hG0, rfl⟩
  let a' : Path (G 1 (b u)) (K.cap.disc₂ 0 : K.base) :=
    (a.map (G 1).continuous).cast rfl τ.target.symm
  obtain ⟨H, hH⟩ := exists_homotopy_tracks hG hGU hG0 (a := a) (τ := τ) (δ := δ) (a' := a')
    (fun t => ⟨fun h => e.point_notMem_arc (h ▸ (ha t).1), (ha t).2⟩) (fun _ => rfl) (fun _ => rfl)
    fun _ => rfl
  refine ⟨g₀, h₀, τ, b u, G 1 (b u), a, a', δ, H, hpush, hK₀, fun r hr e₃ he₃ => ?_, ha,
    fun t => ⟨hG1 _ (ha t).1, hne 1 _ (ha t).2⟩,
    fun t => ⟨hu t trivial, hne t _ fun h => hu0.ne (hb (b.source.trans h.symm))⟩, hH⟩
  refine hr.equivalence.trans (hr.of_isTrivial (hK₀.symm.trans (hK₁.trans hK₀)) (hg₁.conj g₀)
    (e' := e₂) ?_) (hr.equivalence.symm (hr.of_isTrivial hK₂ hg₂ he₂))
  rw [← he₃, ← he₀, ← he₁, image_image, image_image]
  exact image_congr fun y _ => congrArg (fun y => g₀ (g₁ y)) (g₀.toDiffeomorph.symm_apply_apply y)

end FurtherProofs.FloerNaturality

end
