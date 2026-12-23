/-
Unions of spin-c structures along necks.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Bordism.Composed
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Classes.Union

/-!
# Unions along necks

Two four-manifolds overlap in necks of a third one.  Spin-c structures on them which are exactly
those of the same data on the ends that overlap are joined by the identity of the spinors.

## Main definitions

* `FurtherProofs.MonopoleKnot.FramedSlice.EndOf.late`: an end from the time one on.
* `FurtherProofs.MonopoleKnot.SpincBundle.IsExactAt S N e`: the spin-c structure `S` is that of
  the datum `N` on the end `e`.
* `FurtherProofs.MonopoleKnot.SpincBundle.IsUnionOf S S₁ S₂ j j'`: unions.

## Main results

* `FurtherProofs.MonopoleKnot.HasNecks.exists_isUnionOf`: unions exist.
* `FurtherProofs.MonopoleKnot.HasNecks.exists_isIso_refl_of_isUnionOf`: isomorphic unions.
* `FurtherProofs.MonopoleKnot.HasNecks.exists_forall_isUnionOf`: structures with given
  restrictions are unions.
-/

open scoped Manifold ContDiff Topology Quaternion
open Set Manifold Function

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot Bordism

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T T' : MetricFrame I M 4} {S : SpincBundle T}
  {S' : SpincBundle T'} {V V' O O' : Set M} {hV : IsOpen V} {hV' : IsOpen V'} {A B η : M → ℂ}

/-- **Isomorphisms on two open sets** make up one if their ratio is deformed to one. -/
theorem SpincBundle.exists_isIso_refl_of_ofSet (h : T.IsIdentification T' (.refl M))
    (hA : S.IsIso S' (.ofSet V hV) A) (hB : S.IsIso S' (.ofSet V' hV') B) (hVV' : V ∪ V' = univ)
    (hη : ∀ x ∈ V ∩ V', ContMDiffAt I 𝓘(ℝ, ℂ) ∞ η x ∧ ‖η x‖ = 1) (hO : IsOpen O) (hVO : V \ V' ⊆ O)
    (hOA : ∀ x ∈ O ∩ (V ∩ V'), A x = η x * B x) (hO' : IsOpen O') (hVO' : V' \ V ⊆ O')
    (hOB : ∀ x ∈ O' ∩ (V ∩ V'), η x = 1) : ∃ g, S.IsIso S' (.refl M) g := by
  classical
  refine ⟨fun x => if x ∈ V ∩ V' then η x * B x else if x ∈ V then A x else B x,
    isIso_of_nhds h fun x _ => ?_⟩
  by_cases hx : x ∈ V ∩ V'
  · have h1 := (hB.restrOpen hV).mul (fun y hy => (hη y ⟨hy.2, hy.1⟩).1)
      fun y hy => (hη y ⟨hy.2, hy.1⟩).2
    refine ⟨(OpenPartialHomeomorph.ofSet V' hV').restrOpen V hV, _, hx.symm, h1, ?_⟩
    filter_upwards [(hV.inter hV').mem_nhds hx] with y hy using ⟨rfl, if_pos hy⟩
  rcases hVV'.ge (mem_univ x) with h1 | h1
  · refine ⟨_, _, h1, hA, ?_⟩
    filter_upwards [(hO.inter hV).mem_nhds ⟨hVO ⟨h1, fun h => hx ⟨h1, h⟩⟩, h1⟩] with y hy
    refine ⟨rfl, ?_⟩
    split_ifs with h2 h3
    exacts [(hOA y ⟨hy.1, h2⟩).symm, rfl, absurd hy.2 h3]
  · refine ⟨_, _, h1, hB, ?_⟩
    filter_upwards [(hO'.inter hV').mem_nhds ⟨hVO' ⟨h1, fun h => hx ⟨h, h1⟩⟩, h1⟩] with y hy
    refine ⟨rfl, ?_⟩
    split_ifs with h2 h3
    exacts [(congrArg (· * B y) (hOB y ⟨hy.1, h2⟩)).trans (one_mul _), absurd ⟨h3, hy.2⟩ h2, rfl]

end

variable {L R M : Type*} [TopologicalSpace L] [TopologicalSpace R] [TopologicalSpace M]
  [ChartedSpace (ModelProd ℝ (EuclideanSpace ℝ (Fin 3))) L]
  [ChartedSpace (ModelProd ℝ (EuclideanSpace ℝ (Fin 3))) R]
  [ChartedSpace (ModelProd ℝ (EuclideanSpace ℝ (Fin 3))) M]
  [IsManifold (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ L] [IsManifold (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ R]
  [IsManifold (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ M] {T₁ : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) L 4}
  {T₂ : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) R 4} {T : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) M 4}

/-- The end from the time one on. -/
def FramedSlice.EndOf.late {Y : FramedSlice} {ε : ℝ} (e : Y.EndOf T ε) :
    OpenPartialHomeomorph (ℝ × Y.Slice) M :=
  e.map.restrOpen {p | 1 < ε * p.1} (isOpen_lt continuous_const (by fun_prop))

/-- From the time one on the spin-c structure `S` is that of the datum `N` on the end `e`. -/
structure SpincBundle.IsExactAt {U : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) M 4} (S : SpincBundle U)
    {Y : FramedSlice} (N : Y.Datum) {ε : ℝ} (e : Y.EndOf T ε) : Prop where
  plus : N.toSliceDatum.spinc.plus.IsIdentification S.plus e.late
  minus : N.toSliceDatum.spinc.minus.IsIdentification S.minus e.late

/-- The spin-c structure `S` consists of `S₁` and `S₂`: one function carries both to it. -/
def SpincBundle.IsUnionOf {U : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) M 4}
    {U₁ : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) L 4} {U₂ : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) R 4}
    (S : SpincBundle U) (S₁ : SpincBundle U₁) (S₂ : SpincBundle U₂) (j : OpenPartialHomeomorph L M)
    (j' : OpenPartialHomeomorph R M) : Prop :=
  ∃ γ : M → ℂ, S₁.IsIso S j (fun x => γ (j x)) ∧ S₂.IsIso S j' fun x => γ (j' x)

section

variable {Y : FramedSlice} {N : Y.Datum} {ε : ℝ} {e : Y.EndOf T ε}
  {U : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) M 4} {S : SpincBundle U}

/-- An end of a model from the time one on. -/
theorem SpincBundle.isExactAt_of_map_eq {w : OpenPartialHomeomorph (ℝ × Y.Slice) M}
    (hp : N.toSliceDatum.spinc.plus.IsIdentification S.plus w)
    (hm : N.toSliceDatum.spinc.minus.IsIdentification S.minus w) (hε : ε * ε = 1)
    (hw : ∀ p : ℝ × Y.Slice, 0 < ε * p.1 → p ∈ w.source ∧ w p = e.map (p.1 + ε, p.2)) :
    S.IsExactAt N e := by
  have h (F : MetricBundle N.toSliceDatum.metric ℍ[ℝ]) {F' : MetricBundle U ℍ[ℝ]}
      (hF : F.cylinder.IsIdentification F' w) : F.cylinder.IsIdentification F' e.late := by
    have h1 {x : ℝ × Y.Slice} (hx : 1 < ε * x.1) :
        translate Y.Slice (-ε) x ∈ w.source ∧ w (translate Y.Slice (-ε) x) = e.map x := by
      have h2 := hw (translate Y.Slice (-ε) x) (by
        show 0 < ε * (x.1 + -ε)
        rw [mul_add, mul_neg, hε]
        linarith)
      exact ⟨h2.1, h2.2.trans (congrArg e.map (Prod.ext (neg_add_cancel_right x.1 ε) rfl))⟩
    refine .of_forall_exists fun x hx => ⟨_, (F.isIdentification_translate (-ε)).trans hF,
      ⟨trivial, (h1 hx.2).1⟩, ?_⟩
    filter_upwards [e.late.open_source.mem_nhds hx] with y hy using (h1 hy.2).2.symm
  exact ⟨h _ hp, h _ hm⟩

/-- An isomorphism between structures of the same datum is a smooth function on the end. -/
theorem SpincBundle.IsExactAt.contMDiffAt {U' : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) M 4}
    {S' : SpincBundle U'} (h : S.IsExactAt N e) (h' : S'.IsExactAt N e) {w : M → ℂ}
    (hw : S.IsIso S' (.refl M) w) {p : ℝ × Y.Slice} (hp : p ∈ e.late.source) :
    ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ (fun p => w (e.map p)) p := by
  have h1 : N.toSliceDatum.spinc.IsIso S' e.late fun p => 1 * w (e.map p) :=
    ((IsIso.of_isIdentification h.plus).trans hw).mono (fun p hp => ⟨hp, trivial⟩) fun _ _ => rfl
  refine (h1.contMDiffAt_div (.of_isIdentification h'.plus) hp).congr_of_eventuallyEq
    (.of_forall fun p => ?_)
  show w (e.map p) = 1 * w (e.map p) / 1
  rw [one_mul, div_one]

end

/-- Quotients of smooth functions. -/
private theorem contMDiffAt_div {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace X] [ChartedSpace H X]
    {f g : X → ℂ} {x : X} (hf : ContMDiffAt I 𝓘(ℝ, ℂ) ∞ f x) (hg : ContMDiffAt I 𝓘(ℝ, ℂ) ∞ g x)
    (h : g x ≠ 0) : ContMDiffAt I 𝓘(ℝ, ℂ) ∞ (fun x => f x / g x) x :=
  ContDiffAt.comp_contMDiffAt (g := fun z : ℂ × ℂ => z.1 / z.2) (f := fun x => (f x, g x))
    (contDiffAt_fst.mul ((contDiffAt_inv ℝ h).comp (f x, g x) contDiffAt_snd)) (hf.prodMk_space hg)

/-- Changes of the time. -/
private theorem contMDiffAt_comp_time {Y : FramedSlice} {f : ℝ × Y.Slice → ℂ} {θ : ℝ × ℝ → ℝ}
    (hθ : ContDiff ℝ ∞ θ) {s t : ℝ} {y : Y.Slice}
    (hf : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ f (θ (s, t), y)) :
    ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod (𝓡 3))) 𝓘(ℝ, ℂ) ∞
      (fun p : ℝ × ℝ × Y.Slice => f (θ (p.1, p.2.1), p.2.2)) (s, t, y) :=
  ContMDiffAt.comp (s, t, y) (f := fun p : ℝ × ℝ × Y.Slice => (θ (p.1, p.2.1), p.2.2)) hf
    (((hθ.contMDiff.comp (contMDiff_fst.prodMk_space (contMDiff_fst.comp contMDiff_snd))).prodMk
      (contMDiff_snd.comp contMDiff_snd)) _)

namespace HasNecks

variable {κ : Type*} {Z : κ → FramedSlice} {ε ε' : κ → ℝ} {e : ∀ k, (Z k).EndOf T₁ (ε k)}
  {e' : ∀ k, (Z k).EndOf T₂ (ε' k)} {j : OpenPartialHomeomorph L M} {j' : OpenPartialHomeomorph R M}
  {r : ℝ} (h : HasNecks e e' T j j' r)
include h

/-- Bundles on the parts which are those of cylinders from the time one on are identified on the
necks. -/
theorem isIdentification {U₁ : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) L 4}
    {U₂ : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) R 4} {F₁ : MetricBundle U₁ ℍ[ℝ]}
    {F₂ : MetricBundle U₂ ℍ[ℝ]} {C : ∀ k, MetricFrame (𝓡 3) (Z k).Slice 3}
    {B : ∀ k, MetricBundle (C k) ℍ[ℝ]} (h₁ : ∀ k, (B k).cylinder.IsIdentification F₁ (e k).late)
    (h₂ : ∀ k, (B k).cylinder.IsIdentification F₂ (e' k).late) :
    F₁.IsIdentification F₂ (j.trans j'.symm) := by
  have h' := h.symm
  have h3 (k : κ) {t : ℝ} (ht : t ∈ Ioo 3 r) (y : (Z k).Slice) :
      (e k).map (ε k * t, y) ∈ j.source ∧ (e k).map (ε k * t, y) ∈ ((e k).late.symm.trans
        ((translate (Z k).Slice (-(ε k * (r + 3)))).trans (e' k).late)).source ∧
      j'.symm (j ((e k).map (ε k * t, y))) =
        (e' k).late (translate (Z k).Slice (-(ε k * (r + 3)))
          ((e k).late.symm ((e k).map (ε k * t, y)))) := by
    have h4 := h.mem_source_trans (k := k) (y := y) (by linarith [ht.1] : 0 < t) ht.2
    have h5 := h'.mem_source_trans (k := k) (t := r + 3 - t) (y := y) (by linarith [ht.2])
      (by linarith [ht.1])
    have h6 : (ε k * t, y) ∈ (e k).late.source := ⟨h4.1, by
      show 1 < ε k * (ε k * t)
      rw [← mul_assoc, h.sign_mul_self, one_mul]
      linarith [ht.1]⟩
    have h7 : translate (Z k).Slice (-(ε k * (r + 3))) ((e k).late.symm ((e k).map (ε k * t, y))) =
        (ε' k * (r + 3 - t), y) := by
      refine (congrArg _ ((e k).late.left_inv h6)).trans (Prod.ext ?_ rfl)
      show ε k * t + -(ε k * (r + 3)) = _
      rw [h.sign_eq]
      ring
    refine ⟨h4.2, ⟨(e k).late.map_source h6, trivial, ?_⟩, ?_⟩
    · refine (congrArg (· ∈ (e' k).late.source) h7).mpr ⟨h5.1, ?_⟩
      show 1 < ε' k * (ε' k * (r + 3 - t))
      rw [← mul_assoc, h'.sign_mul_self, one_mul]
      linarith [ht.2]
    · exact (congrArg j'.symm (h.apply_eq k t (r + 3 - t) y ht.2 (by linarith [ht.1])
        (by ring))).trans ((j'.left_inv h5.2).trans (congrArg (e' k).late h7.symm))
  refine .of_forall_exists fun x hx => ?_
  obtain ⟨k, t, ht, y, h4⟩ := h.exists_apply_eq (j x) (j.map_source hx.1) hx.2
  obtain rfl : (e k).map (ε k * t, y) = x := j.injOn (h3 k ht y).1 hx.1 h4
  refine ⟨_, (h₁ k).symm.trans (((B k).isIdentification_translate (-(ε k * (r + 3)))).trans (h₂ k)),
    (h3 k ht y).2.1, ?_⟩
  filter_upwards [(e k).map.open_target.mem_nhds ((e k).map.map_source
    (h.mem_source_trans (by linarith [ht.1]) ht.2).1), (j.trans j'.symm).open_source.mem_nhds hx]
    with z hz hz'
  obtain ⟨l, u, hu, w, h4⟩ := h.exists_apply_eq (j z) (j.map_source hz'.1) hz'.2
  obtain rfl : (e l).map (ε l * u, w) = z := j.injOn (h3 l hu w).1 hz'.1 h4
  obtain rfl : l = k := by
    by_contra hl
    exact Set.disjoint_left.1 (h.disjoint_left hl) ((e l).map.map_source
      (h.mem_source_trans (by linarith [hu.1]) hu.2).1) hz
  exact (h3 l hu w).2.2

/-- **Unions exist**: structures on the parts which are those of data at the ends are joined by the
identity of the spinors on the necks. -/
theorem exists_isUnionOf {S₁ : SpincStructure T₁} {S₂ : SpincStructure T₂}
    {N : ∀ k, (Z k).Datum} (h₁ : ∀ k, S₁.bundle.IsExactAt (N k) (e k))
    (h₂ : ∀ k, S₂.bundle.IsExactAt (N k) (e' k)) :
    ∃ S : SpincStructure T, S.bundle.IsUnionOf S₁.bundle S₂.bundle j j' := by
  have hp : S₁.bundle.plus.IsIdentification S₂.bundle.plus (j.trans j'.symm) :=
    h.isIdentification (fun k => (h₁ k).plus) fun k => (h₂ k).plus
  have hm : S₁.bundle.minus.IsIdentification S₂.bundle.minus (j.trans j'.symm) :=
    h.isIdentification (fun k => (h₁ k).minus) fun k => (h₂ k).minus
  have h3 := h.isIdentification_left
  have h4 := h.isIdentification_right
  have hU : S₁.frame.IsUnion (𝓘(ℝ, ℝ).prod (𝓡 3)) S₂.frame j j' := ⟨h3.contMDiffOn,
    h3.contMDiffOn_symm, h4.contMDiffOn, h4.contMDiffOn_symm, h.union_target,
    hp.toIsIdentification⟩
  exact ⟨⟨hU.union, isIdentification_union hU (S₁.isIdentification_frame h3.symm).symm
    (S₂.isIdentification_frame h4.symm).symm, S₁.bundle.union hU S₂.bundle hp hm⟩, 1,
      SpincBundle.isIso_union_left hU hp hm, SpincBundle.isIso_union_right hU hp hm⟩

/-- Off a later part of the ends a part is open in the whole, and what is left belongs to the other
part. -/
theorem isOpen_and_diff_subset [Finite κ] [T2Space L] {t₀ : ℝ} (ht : t₀ ∈ Ioc 3 r) :
    IsOpen (j.target ∩ j.symm ⁻¹' (latePart e t₀)ᶜ) ∧
      j.target \ j'.target ⊆ j.target ∩ j.symm ⁻¹' (latePart e t₀)ᶜ ∧
      ∀ p ∈ j.target ∩ j.symm ⁻¹' (latePart e t₀)ᶜ ∩ (j.target ∩ j'.target),
        ∃ k, ∃ t ∈ Ioo 3 t₀, ∃ y, j ((e k).map (ε k * t, y)) = p := by
  have h0 : 0 < t₀ := by linarith [ht.1]
  refine ⟨j.symm.isOpen_inter_preimage (isClosed_latePart h.sign_mul_self h0 ht.2
    ⟨h.source_left ▸ j.open_source⟩).isOpen_compl, fun p hp => ⟨hp.1, ?_⟩, fun p hp => ?_⟩
  · rintro ⟨k, t, y, htt, hp'⟩
    have h1 := j.map_target hp.1
    rw [← hp', h.map_mem_iff ((map_mem_source_iff h.sign_mul_self).2 (h0.trans_le htt)),
      ← mul_assoc, h.sign_mul_self, one_mul] at h1
    refine hp.2 ?_
    rw [← j.right_inv hp.1, ← hp', h.apply_eq k t (r + 3 - t) y h1 (by linarith [ht.1]) (by ring)]
    exact j'.map_source (h.symm.mem_source_trans (by linarith) (by linarith [ht.1])).2
  · obtain ⟨k, t, htr, y, rfl⟩ := h.exists_apply_eq p hp.2.1 hp.2.2
    refine ⟨k, t, ⟨htr.1, not_le.1 fun h1 => hp.1.2 ⟨k, t, y, h1, ?_⟩⟩, y, rfl⟩
    exact (j.left_inv (h.mem_source_trans (by linarith [htr.1]) htr.2).2).symm

/-- **Isomorphisms on both parts** make up one if their ratio on each neck is homotopic to one. -/
theorem exists_isIso_refl_of_homotopy [Finite κ] [T2Space L] [T2Space R] {S S' : SpincStructure T}
    {U₁ : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) L 4} {U₂ : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) R 4}
    {S₁ : SpincBundle U₁} {S₂ : SpincBundle U₂} {a a' : L → ℂ} {b b' : R → ℂ}
    (ha : S₁.IsIso S.bundle j a) (ha' : S₁.IsIso S'.bundle j a') (hb : S₂.IsIso S.bundle j' b)
    (hb' : S₂.IsIso S'.bundle j' b') {q : ∀ k, ℝ × ℝ × (Z k).Slice → ℂ}
    (hq : ∀ k, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ioo 3 r, ∀ y,
      ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod (𝓡 3))) 𝓘(ℝ, ℂ) ∞ (q k) (s, t, y) ∧
        ‖q k (s, t, y)‖ = 1)
    (h0 : ∀ k, ∀ t ∈ Ioo 3 r, ∀ y,
      (a ((e k).map (ε k * t, y)))⁻¹ * a' ((e k).map (ε k * t, y)) = q k (0, t, y) *
        ((b ((e' k).map (ε' k * (r + 3 - t), y)))⁻¹ * b' ((e' k).map (ε' k * (r + 3 - t), y))))
    (h1 : ∀ k, ∀ t ∈ Ioo 3 r, ∀ y, q k (1, t, y) = 1) :
    ∃ g, S.bundle.IsIso S'.bundle (.refl M) g := by
  have hr := h.three_lt
  set m := (r - 3) / 3 with hm
  have hm' : 3 + m ∈ Ioc 3 r := ⟨by linarith, by linarith⟩
  have hmr : 3 + m < r - m := by linarith
  obtain ⟨hO, hO1, hO2⟩ := h.isOpen_and_diff_subset hm'
  obtain ⟨hO', hO1', hO2'⟩ := h.symm.isOpen_and_diff_subset hm'
  set V := fun k => (e k).map.trans j
  set η : ∀ k, ℝ × (Z k).Slice → ℂ := fun k p => q k (SmoothReparam.step (3 + m) (r - m) p.1, p)
  obtain ⟨f, hf, -⟩ := exists_eqOn_of_pairwise_disjoint (A := fun k => (V k).target)
    (fun k l hkl => Set.disjoint_left.2 fun p hp hp' =>
      Set.disjoint_left.1 (h.disjoint_left hkl) hp.2 hp'.2)
    (fun k p => η k (ε k * ((V k).symm p).1, ((V k).symm p).2)) 1
  have h2 (k : κ) {t : ℝ} (ht : t ∈ Ioo 3 r) (y : (Z k).Slice) : (ε k * t, y) ∈ (V k).source ∧
      (ε k * ((V k).symm (V k (ε k * t, y))).1, ((V k).symm (V k (ε k * t, y))).2) = (t, y) := by
    have h3 : (ε k * t, y) ∈ (V k).source := h.mem_source_trans (by linarith [ht.1]) ht.2
    rw [(V k).left_inv h3, ← mul_assoc, h.sign_mul_self, one_mul]
    exact ⟨h3, rfl⟩
  have h3 (k : κ) {t : ℝ} (ht : t ∈ Ioo 3 r) (y : (Z k).Slice) :
      f (j ((e k).map (ε k * t, y))) = η k (t, y) :=
    (hf k ((V k).map_source (h2 k ht y).1)).trans (congrArg (η k) (h2 k ht y).2)
  refine SpincBundle.exists_isIso_refl_of_ofSet (V := j.target) (V' := j'.target)
    (hV := j.open_target) (hV' := j'.open_target) (η := f)
    (S'.isIdentification_frame S.isIdentification)
    ((ha.symm.trans ha').mono (fun p hp => ⟨hp, j.map_target hp⟩) fun p hp => (j.right_inv hp).symm)
    ((hb.symm.trans hb').mono (fun p hp => ⟨hp, j'.map_target hp⟩)
      fun p hp => (j'.right_inv hp).symm)
    h.union_target (fun p hp => ?_) hO hO1 (fun p hp => ?_) hO' hO1' fun p hp => ?_
  · obtain ⟨k, t, ht, y, rfl⟩ := h.exists_apply_eq p hp.1 hp.2
    obtain ⟨h4, h5⟩ := hq k _ ⟨SmoothReparam.step_nonneg (3 + m) (r - m) t,
      SmoothReparam.step_le_one (3 + m) (r - m) t⟩ t ht y
    refine ⟨?_, h3 k ht y ▸ h5⟩
    have h6 := (((e k).isIdentification.trivial (V := ℝ)).trans
      (h.isIdentification_left.trivial (V := ℝ))).contMDiffAt_symm (h2 k ht y).1
    have h7 : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ (η k) (t, y) :=
      ContMDiffAt.comp (t, y) (f := fun p => (SmoothReparam.step (3 + m) (r - m) p.1, p)) h4
        ((((SmoothReparam.contDiff_step (3 + m) (r - m)).contMDiff.comp
          contMDiff_fst).prodMk contMDiff_id) (t, y))
    exact (h7.comp_of_eq (((contMDiffAt_const.mul contMDiffAt_fst).prodMk
      contMDiffAt_snd).comp _ h6) (h2 k ht y).2).congr_of_eventuallyEq
        ((hf k).eventuallyEq_of_mem ((V k).open_target.mem_nhds ((V k).map_source (h2 k ht y).1)))
  · obtain ⟨k, t, ht, y, rfl⟩ := hO2 p hp
    have htr : t ∈ Ioo 3 r := ⟨ht.1, ht.2.trans_le hm'.2⟩
    have h4 := h.apply_eq k t (r + 3 - t) y htr.2 (by linarith [ht.1]) (by ring)
    have h5 : j.symm (j ((e k).map (ε k * t, y))) = (e k).map (ε k * t, y) :=
      j.left_inv (h.mem_source_trans (by linarith [ht.1]) htr.2).2
    have h6 : j'.symm (j ((e k).map (ε k * t, y))) = (e' k).map (ε' k * (r + 3 - t), y) :=
      h4 ▸ j'.left_inv (h.symm.mem_source_trans (by linarith [htr.2]) (by linarith [ht.1])).2
    rw [h5, h6, h3 k htr, h0 k t htr]
    simp only [η, SmoothReparam.step_of_le hmr ht.2.le]
  · obtain ⟨k, t, ht, y, rfl⟩ := hO2' p ⟨hp.1, hp.2.symm⟩
    have htr : r + 3 - t ∈ Ioo 3 r := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    rw [← h.apply_eq k (r + 3 - t) t y htr.2 (ht.2.trans_le hm'.2) (by ring), h3 k htr,
      ← h1 k _ htr y]
    simp only [η, SmoothReparam.step_of_ge hmr (by linarith [ht.2] : r - m ≤ r + 3 - t)]

/-- **Unions are isomorphic** if there are isomorphisms of the parts which agree somewhere on the
ends. -/
theorem exists_isIso_refl_of_isUnionOf [Finite κ] [T2Space L] [T2Space R] {S S' : SpincStructure T}
    {U₁ : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) L 4} {U₂ U₂' : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) R 4}
    {S₁ : SpincBundle U₁} {S₂ : SpincBundle U₂} {S₂' : SpincBundle U₂'} {N : ∀ k, (Z k).Datum}
    (h₂ : ∀ k, S₂.IsExactAt (N k) (e' k)) (h₂' : ∀ k, S₂'.IsExactAt (N k) (e' k))
    (hS : S.bundle.IsUnionOf S₁ S₂ j j') (hS' : S'.bundle.IsUnionOf S₁ S₂' j j') {u : L → ℂ}
    (hu : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ u) (hu1 : ∀ x, ‖u x‖ = 1) {w : R → ℂ}
    (hw : S₂.IsIso S₂' (.refl R) w)
    (huw : ∀ k, ∃ c, 1 < c ∧ ∀ y, u ((e k).map (ε k * c, y)) = w ((e' k).map (ε' k * c, y))) :
    ∃ g, S.bundle.IsIso S'.bundle (.refl M) g := by
  obtain ⟨γ, h1, h2⟩ := hS
  obtain ⟨γ', h1', h2'⟩ := hS'
  choose c hc huw using huw
  have h3 := hw.trans h2'
  rw [OpenPartialHomeomorph.refl_trans] at h3
  refine h.exists_isIso_refl_of_homotopy h1 (h1'.mul (fun x _ => hu x) fun x _ => hu1 x) h2 h3
    (q := fun k p => u ((e k).map (ε k * ((1 - p.1) * p.2.1 + p.1 * c k), p.2.2)) /
      w ((e' k).map (ε' k * ((1 - p.1) * (r + 3 - p.2.1) + p.1 * c k), p.2.2)))
    (fun k s hs t ht y => ⟨?_, ?_⟩) (fun k t ht y => ?_) fun k t ht y => ?_
  · have h4 {a : ℝ} (ha : 1 < a) : 1 < (1 - s) * a + s * c k :=
      (convex_Ioi (1 : ℝ)) ha (hc k) (sub_nonneg.2 hs.2) hs.1 (by ring)
    have h5 := h4 (a := t) (by linarith [ht.1])
    have h6 := h4 (a := r + 3 - t) (by linarith [ht.2])
    refine contMDiffAt_div (contMDiffAt_comp_time
      (θ := fun z => ε k * ((1 - z.1) * z.2 + z.1 * c k)) (f := fun p => u ((e k).map p))
        (by fun_prop) ((hu _).comp _ (((e k).isIdentification.trivial (V := ℝ)).contMDiffAt
          ((map_mem_source_iff h.sign_mul_self).2 (one_pos.trans h5)))))
      (contMDiffAt_comp_time (θ := fun z => ε' k * ((1 - z.1) * (r + 3 - z.2) + z.1 * c k))
        (f := fun p => w ((e' k).map p)) (by fun_prop) ((h₂ k).contMDiffAt (h₂' k) hw
          ⟨(map_mem_source_iff h.symm.sign_mul_self).2 (one_pos.trans h6), ?_⟩))
            (norm_ne_zero_iff.1 ((hw.norm_eq_one _ trivial).trans_ne one_ne_zero))
    show 1 < ε' k * (ε' k * _)
    rwa [← mul_assoc, h.symm.sign_mul_self, one_mul]
  · rw [norm_div, hu1, hw.norm_eq_one _ trivial, div_one]
  · simp only [sub_zero, one_mul, zero_mul, add_zero]
    rw [h.apply_eq k t (r + 3 - t) y ht.2 (by linarith [ht.1]) (by ring)]
    have h4 : w ((e' k).map (ε' k * (r + 3 - t), y)) ≠ 0 := hw.ne_zero trivial
    show _ = _ / _ * (_ * (_ * γ' (j' ((e' k).map (ε' k * (r + 3 - t), y)))))
    field_simp
  · simp only [sub_self, zero_mul, zero_add, one_mul, huw]
    exact div_self (hw.ne_zero trivial)

/-- **Structures with given restrictions are unions** if one part is changed by an isomorphism which
on each end is a gauge transformation of the slice. -/
theorem exists_forall_isUnionOf [Finite κ] [T2Space L] [T2Space R] {S : SpincStructure T}
    {S₁ : SpincStructure T₁} {S₂ : SpincStructure T₂} {N : ∀ k, (Z k).Datum}
    (h₁ : ∀ k, S₁.bundle.IsExactAt (N k) (e k)) (h₂ : ∀ k, S₂.bundle.IsExactAt (N k) (e' k))
    (hg : ∃ g, S₁.bundle.IsIso S.bundle j g) (hg' : ∃ g, S₂.bundle.IsIso S.bundle j' g) :
    ∃ v : ∀ k, (Z k).Slice → ℂ, (∀ k, v k ∈ MonopoleFloer.gaugeGroup (Z k).Slice) ∧
      ∀ (S₂' : SpincStructure T₂) (f : R → ℂ), (∀ k, S₂'.bundle.IsExactAt (N k) (e' k)) →
        S₂'.bundle.IsIso S₂.bundle (.refl R) f →
        (∀ k t y, 2 ≤ t → f ((e' k).map (ε' k * t, y)) = v k y) →
          S.bundle.IsUnionOf S₁.bundle S₂'.bundle j j' := by
  obtain ⟨⟨g, hg⟩, g', hg'⟩ := hg, hg'
  set ρ : L → ℂ := fun x => g x / (1 * g' (j'.symm (j x)))
  have h3 (x) (hx : x ∈ (j.trans j'.symm).source) :
      ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ ρ x ∧ ‖ρ x‖ = 1 := by
    have h4 := (SpincBundle.IsIso.of_isIdentification
      (h.isIdentification (fun k => (h₁ k).plus) fun k => (h₂ k).plus)).trans hg'
    have h5 : x ∈ ((j.trans j'.symm).trans j').source := ⟨hx, j'.map_target hx.2⟩
    refine ⟨(hg.mono (i := (j.trans j'.symm).trans j') (fun _ hx => hx.1.1) fun x hx =>
      j'.right_inv hx.1.2).contMDiffAt_div h4 h5, ?_⟩
    rw [norm_div, hg.norm_eq_one x hx.1]
    exact (congrArg (1 / ·) (h4.norm_eq_one x h5)).trans (div_one 1)
  have h4 (k : κ) {t : ℝ} (ht : t ∈ Ioo 3 r) (y : (Z k).Slice) :
      j'.symm (j ((e k).map (ε k * t, y))) = (e' k).map (ε' k * (r + 3 - t), y) ∧
        ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ (fun p => ρ ((e k).map p)) (ε k * t, y) ∧
          ‖ρ ((e k).map (ε k * t, y))‖ = 1 := by
    have h5 := h.mem_source_trans (y := y) (by linarith [ht.1] : 0 < t) ht.2
    have h6 := h.apply_eq k t (r + 3 - t) y ht.2 (by linarith [ht.1]) (by ring)
    have h7 : (e' k).map (ε' k * (r + 3 - t), y) ∈ j'.source :=
      (h.symm.mem_source_trans (by linarith [ht.2]) (by linarith [ht.1])).2
    obtain ⟨h8, h9⟩ := h3 _ ⟨h5.2, (congrArg (· ∈ j'.target) h6).mpr (j'.map_source h7)⟩
    exact ⟨h6 ▸ j'.left_inv h7,
      h8.comp _ (((e k).isIdentification.trivial (V := ℝ)).contMDiffAt h5.1), h9⟩
  have hc : (r + 3) / 2 ∈ Ioo 3 r := ⟨by linarith [h.three_lt], by linarith [h.three_lt]⟩
  refine ⟨fun k y => ρ ((e k).map (ε k * ((r + 3) / 2), y)), fun k => ⟨fun y =>
    (h4 k hc y).2.1.comp y (contMDiffAt_const.prodMk contMDiffAt_id), fun y => (h4 k hc y).2.2⟩,
    fun S₂' f h₂' hf hfv => ?_⟩
  obtain ⟨S', γ, h5, h6⟩ := h.exists_isUnionOf h₁ h₂'
  have h7 := hf.trans hg'
  rw [OpenPartialHomeomorph.refl_trans] at h7
  obtain ⟨δ, hδ⟩ : ∃ δ, S'.bundle.IsIso S.bundle (.refl M) δ := by
    refine h.exists_isIso_refl_of_homotopy h5 hg h6 h7
      (q := fun k p => ρ ((e k).map (ε k * ((1 - p.1) * p.2.1 + p.1 * ((r + 3) / 2)), p.2.2)) /
        ρ ((e k).map (ε k * ((r + 3) / 2), p.2.2)))
      (fun k s hs t ht y => ?_) (fun k t ht y => ?_) fun k t ht y => ?_
    · have h8 := h4 k ((convex_Ioo 3 r) ht hc (sub_nonneg.2 hs.2) hs.1 (by ring)) y
      exact ⟨contMDiffAt_div (contMDiffAt_comp_time
        (θ := fun z => ε k * ((1 - z.1) * z.2 + z.1 * ((r + 3) / 2)))
          (f := fun p => ρ ((e k).map p)) (by fun_prop) h8.2.1) (contMDiffAt_comp_time
            (θ := fun z => ε k * ((r + 3) / 2)) (f := fun p => ρ ((e k).map p)) contDiff_const
              (h4 k hc y).2.1) (norm_ne_zero_iff.1 ((h4 k hc y).2.2.trans_ne one_ne_zero)),
        by rw [norm_div, (h4 k hc y).2.2, div_one]; exact h8.2.2⟩
    · have h8 : ρ ((e k).map (ε k * t, y)) * g' ((e' k).map (ε' k * (r + 3 - t), y)) =
          g ((e k).map (ε k * t, y)) := by
        rw [← (h4 k ht y).1, ← one_mul (g' _), div_mul_cancel₀]
        rw [one_mul, (h4 k ht y).1]
        exact hg'.ne_zero (h.symm.mem_source_trans (by linarith [ht.2]) (by linarith [ht.1])).2
      have h9 : ρ ((e k).map (ε k * ((r + 3) / 2), y)) ≠ 0 :=
        norm_ne_zero_iff.1 ((h4 k hc y).2.2.trans_ne one_ne_zero)
      have h10 {A B C D : ℂ} (hC : C ≠ 0) : D⁻¹ * (A * B) = A / C * (D⁻¹ * (C * B)) := by
        field_simp
      simp only [sub_zero, one_mul, zero_mul, add_zero]
      rw [hfv k _ y (by linarith [ht.2]), ← h8,
        h.apply_eq k t (r + 3 - t) y ht.2 (by linarith [ht.1]) (by ring)]
      exact h10 h9
    · simp only [sub_self, zero_mul, zero_add, one_mul]
      exact div_self (norm_ne_zero_iff.1 ((h4 k hc y).2.2.trans_ne one_ne_zero))
  exact ⟨fun p => γ p * δ p, (h5.trans hδ).mono (fun _ hx => ⟨hx, trivial⟩) fun _ _ => rfl,
    (h6.trans hδ).mono (fun _ hx => ⟨hx, trivial⟩) fun _ _ => rfl⟩

end HasNecks

end FurtherProofs.MonopoleKnot
