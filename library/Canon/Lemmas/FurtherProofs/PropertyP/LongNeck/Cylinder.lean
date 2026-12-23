/-
Cylindrical parts of framed manifolds.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.Identification
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.StretchFrame

/-!
# Cylindrical parts of framed manifolds

A part of a framed manifold is a cylinder if it has coordinates `(t, y)`, `t` the time, in which the
frame does not depend on the time.  Different `y` may stand for the same point, as for coordinates
`y` in `ℝ³` on a three-torus.  If the gradient of the time is the coordinate field, the time can be
changed: the frame is stretched in its direction.

## Main definitions

* `FurtherProofs.PropertyP.IsCylinder`: cylindrical parts.

## Main results

* `FurtherProofs.PropertyP.IsCylinder.exists_transfer`: cylinders over the same slice.
* `FurtherProofs.PropertyP.IsCylinder.stretch`: the time of a cylinder is changed.
-/

open scoped Manifold ContDiff Topology
open Set Filter Manifold

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {L : Type*} [TopologicalSpace L] [ChartedSpace H L]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {K : Type*} [TopologicalSpace K]
  {P : Type*} [TopologicalSpace P] [ChartedSpace K P]
  {ι : Type*} {G : Type*} [Group G] [MulAction G M] [MulAction G L]

/-- The part of the framed manifold `M` where `σ` lies in `S` is a cylinder: it has the coordinates
`Φ (t, y)`, where `t` is the value of `σ`.  The points `y` which stand for the same point, the
action `a` of the group on them and the components `w` of the frame do not depend on the time. -/
structure IsCylinder (J : ModelWithCorners ℝ F K) (r : P → P → Prop) (a : G → P → P)
    (w : ι → P → ℝ × F) (e : ι → (x : M) → TangentSpace I x) (σ : M → ℝ) (Φ : ℝ × P → M)
    (S : Set ℝ) : Prop where
  isLocalDiffeomorphAt (t : ℝ) (y : P) : t ∈ S →
    IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod J) I ∞ Φ (t, y)
  height (t : ℝ) (y : P) : t ∈ S → σ (Φ (t, y)) = t
  exists_eq (x : M) : σ x ∈ S → ∃ y, Φ (σ x, y) = x
  eq_iff (t : ℝ) (y y' : P) : t ∈ S → (Φ (t, y) = Φ (t, y') ↔ r y y')
  smul (g : G) (t : ℝ) (y : P) : t ∈ S → g • Φ (t, y) = Φ (t, a g y)
  mfderiv_eq (i : ι) (t : ℝ) (y : P) : t ∈ S →
    mfderiv (𝓘(ℝ, ℝ).prod J) I Φ (t, y) (w i y) = e i (Φ (t, y))

variable {J : ModelWithCorners ℝ F K} {r : P → P → Prop} {a : G → P → P} {w : ι → P → ℝ × F}
  {e : ι → (x : M) → TangentSpace I x} {σ : M → ℝ} {Φ : ℝ × P → M} {S : Set ℝ}
  {e' : ι → (x : L) → TangentSpace I x} {s : L → ℝ} {Φ' : ℝ × P → L} {S' : Set ℝ} {c : ℝ}

/-- The differential of a function of the coordinates when the time is changed. -/
theorem mfderiv_comp_time {b : ℝ → ℝ} {b' t : ℝ} (hb : HasDerivAt b b' t) {y : P}
    (hΦ : MDifferentiableAt (𝓘(ℝ, ℝ).prod J) I Φ (b t, y)) (v : ℝ × F) :
    (mfderiv (𝓘(ℝ, ℝ).prod J) I (fun q : ℝ × P => Φ (b q.1, q.2)) (t, y) v : E) =
      mfderiv (𝓘(ℝ, ℝ).prod J) I Φ (b t, y) ((v.1 * b', v.2) : ℝ × F) := by
  have h1 := (hb.hasFDerivAt.hasMFDerivAt.comp (t, y)
    (hasMFDerivAt_fst (I := 𝓘(ℝ, ℝ)) (I' := J) (x := (t, y)))).prodMk
    (hasMFDerivAt_snd (I := 𝓘(ℝ, ℝ)) (I' := J) (x := (t, y)))
  have h2 := (hΦ.hasMFDerivAt.comp (t, y) h1).mfderiv
  exact congrArg (fun A : ℝ × F →L[ℝ] E => A v) h2

/-- Cylinders over the same slice are identified with each other by a translation of the time. -/
theorem IsCylinder.exists_transfer (h : IsCylinder J r a w e σ Φ S)
    (h' : IsCylinder J r a w e' s Φ' S') {t : ℝ} (ht : t ∈ S') (ht' : t + c ∈ S)
    (y : P) {O : Set (ℝ × P)} (hO : O ∈ 𝓝 (t, y)) :
    ∃ f : L → M, ContMDiffAt I I ∞ f (Φ' (t, y)) ∧ f (Φ' (t, y)) = Φ (t + c, y) ∧
      (∀ᶠ z in 𝓝 (Φ' (t, y)), ∃ q ∈ O, Φ' q = z ∧ Φ (q.1 + c, q.2) = f z) ∧
      ∀ i, mfderiv I I f (Φ' (t, y)) (e' i (Φ' (t, y))) = e i (f (Φ' (t, y))) := by
  have h1 : ContMDiffAt (𝓘(ℝ, ℝ).prod J) (𝓘(ℝ, ℝ).prod J) ∞
      (fun q : ℝ × P => (q.1 + c, q.2)) (t, y) :=
    (contMDiffAt_fst.add contMDiffAt_const).prodMk contMDiffAt_snd
  have h2 := (h.isLocalDiffeomorphAt (t + c) y ht').contMDiffAt
  obtain ⟨f, hf, hf1, hf2, hf3⟩ := FurtherProofs.PropertyP.exists_transfer
    (h'.isLocalDiffeomorphAt t y ht) (h2.comp (t, y) h1) hO
  refine ⟨f, hf, hf1, hf2, fun i => ?_⟩
  have h3 := mfderiv_comp_time ((hasDerivAt_id t).add_const c) (h2.mdifferentiableAt (by simp))
    (w i y)
  rw [mul_one] at h3
  have h4 := hf3 (w i y)
  rw [h'.mfderiv_eq i t y ht] at h4
  rw [hf1]
  exact h4.trans (h3.trans (h.mfderiv_eq i _ y ht'))

/-- A change of the time is a local diffeomorphism of a cylinder. -/
theorem isLocalDiffeomorphAt_time (J : ModelWithCorners ℝ F K) {b : OpenPartialHomeomorph ℝ ℝ}
    (hb : ContDiffOn ℝ ∞ b b.source) (hb' : ContDiffOn ℝ ∞ b.symm b.target) {t : ℝ}
    (ht : t ∈ b.source) (y : P) :
    IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod J) (𝓘(ℝ, ℝ).prod J) ∞
      (fun q : ℝ × P => (b q.1, q.2)) (t, y) := by
  have key : ∀ {f : ℝ → ℝ} {s : Set ℝ}, ContDiffOn ℝ ∞ f s →
      ContMDiffOn (𝓘(ℝ, ℝ).prod J) (𝓘(ℝ, ℝ).prod J) ∞ (fun q : ℝ × P => (f q.1, q.2))
        (s ×ˢ univ) := fun hf =>
    (hf.contMDiffOn.comp contMDiff_fst.contMDiffOn fun q hq => hq.1).prodMk
      contMDiff_snd.contMDiffOn
  exact ⟨
    { toPartialEquiv := b.toPartialEquiv.prod (PartialEquiv.refl P)
      open_source := b.open_source.prod isOpen_univ
      open_target := b.open_target.prod isOpen_univ
      contMDiffOn_toFun := key hb
      contMDiffOn_invFun := key hb' }, ⟨ht, mem_univ y⟩, fun _ _ => rfl⟩

namespace IsCylinder

variable (h : IsCylinder J r a w e σ Φ S)
include h

theorem mono {S' : Set ℝ} (hS : S' ⊆ S) : IsCylinder J r a w e σ Φ S' where
  isLocalDiffeomorphAt t y ht := h.isLocalDiffeomorphAt t y (hS ht)
  height t y ht := h.height t y (hS ht)
  exists_eq x hx := h.exists_eq x (hS hx)
  eq_iff t y y' ht := h.eq_iff t y y' (hS ht)
  smul g t y ht := h.smul g t y (hS ht)
  mfderiv_eq i t y ht := h.mfderiv_eq i t y (hS ht)

/-- The cylinder in the other direction. -/
theorem neg : IsCylinder J r a (fun i y => (-(w i y).1, (w i y).2)) e (fun x => -σ x)
    (fun q => Φ (-q.1, q.2)) (-S) where
  isLocalDiffeomorphAt t y ht :=
    (isLocalDiffeomorphAt_time J (b := (Homeomorph.neg ℝ).toOpenPartialHomeomorph)
      contDiff_neg.contDiffOn contDiff_neg.contDiffOn (mem_univ t) y).comp I M
      (h.isLocalDiffeomorphAt _ y ht)
  height t y ht := by rw [h.height _ y ht, neg_neg]
  exists_eq x hx := by
    obtain ⟨y, hy⟩ := h.exists_eq x (by simpa using hx)
    exact ⟨y, by rw [neg_neg, hy]⟩
  eq_iff t y y' ht := h.eq_iff _ y y' ht
  smul g t y ht := h.smul g _ y ht
  mfderiv_eq i t y ht := by
    refine (mfderiv_comp_time (hasDerivAt_neg t)
      ((h.isLocalDiffeomorphAt _ y ht).mdifferentiableAt (by simp)) _).trans ?_
    rw [← h.mfderiv_eq i _ y ht]
    simp

/-- The cylinder with another origin of the time. -/
theorem shift (b : ℝ) : IsCylinder J r a w e (fun x => σ x + b) (fun q => Φ (q.1 - b, q.2))
    ((· - b) ⁻¹' S) where
  isLocalDiffeomorphAt t y ht :=
    (isLocalDiffeomorphAt_time J (b := (Homeomorph.addRight (-b)).toOpenPartialHomeomorph)
      (contDiff_id.add contDiff_const).contDiffOn (contDiff_id.sub contDiff_const).contDiffOn
      (mem_univ t) y).comp I M (h.isLocalDiffeomorphAt _ y ht)
  height t y ht := by rw [h.height _ y ht, sub_add_cancel]
  exists_eq x hx := by
    obtain ⟨y, hy⟩ := h.exists_eq x (by simpa using hx)
    exact ⟨y, by rw [add_sub_cancel_right, hy]⟩
  eq_iff t y y' ht := h.eq_iff _ y y' ht
  smul g t y ht := h.smul g _ y ht
  mfderiv_eq i t y ht := by
    refine (mfderiv_comp_time ((hasDerivAt_id t).sub_const b)
      ((h.isLocalDiffeomorphAt _ y ht).mdifferentiableAt (by simp)) (w i y)).trans ?_
    rw [mul_one]
    exact h.mfderiv_eq i _ y ht

/-- A cylinder in a part of the manifold `M` which is identified with a part of `L`. -/
theorem map {j : OpenPartialHomeomorph M L} (hj : IsFrameIdentification e e' j)
    (hs : ∀ x, σ x ∈ S → x ∈ j.source ∧ s (j x) = σ x ∧ ∀ g : G, j (g • x) = g • j x)
    (ht : ∀ y, s y ∈ S → ∃ x, σ x ∈ S ∧ j x = y) :
    IsCylinder J r a w e' s (fun q => j (Φ q)) S := by
  have hΦ : ∀ t ∈ S, ∀ y, σ (Φ (t, y)) ∈ S := fun t ht' y => by rwa [h.height t y ht']
  have hd : ∀ x ∈ j.source, IsLocalDiffeomorphAt I I ∞ j x := fun x hx =>
    ⟨{ toPartialEquiv := j.toPartialEquiv
       open_source := j.open_source
       open_target := j.open_target
       contMDiffOn_toFun := hj.contMDiffOn
       contMDiffOn_invFun := hj.contMDiffOn_symm }, hx, fun _ _ => rfl⟩
  refine ⟨fun t y ht' => (h.isLocalDiffeomorphAt t y ht').comp I L (hd _ (hs _ (hΦ t ht' y)).1),
    fun t y ht' => by rw [(hs _ (hΦ t ht' y)).2.1, h.height t y ht'], fun x hx => ?_,
    fun t y y' ht' => by rw [← h.eq_iff t y y' ht', j.injOn.eq_iff (hs _ (hΦ t ht' y)).1
      (hs _ (hΦ t ht' y')).1], fun g t y ht' => ?_, fun i t y ht' => ?_⟩
  · obtain ⟨z, hz, rfl⟩ := ht x hx
    obtain ⟨y, hy⟩ := h.exists_eq z hz
    exact ⟨y, by rw [(hs z hz).2.1, hy]⟩
  · rw [← h.smul g t y ht', (hs _ (hΦ t ht' y)).2.2]
  · refine (mfderiv_comp_apply (t, y) ((hd _ (hs _ (hΦ t ht' y)).1).mdifferentiableAt (by simp))
      ((h.isLocalDiffeomorphAt t y ht').mdifferentiableAt (by simp)) (w i y)).trans ?_
    rw [h.mfderiv_eq i t y ht']
    exact hj.mfderiv_eq _ (hs _ (hΦ t ht' y)).1 i

/-- A cylinder in an open part `L` of a manifold. -/
theorem comap {j : OpenPartialHomeomorph L M} (hj : IsFrameIdentification e' e j)
    (hs : j.source = univ) (hg : ∀ (g : G) x, j (g • x) = g • j x)
    (ht : ∀ x, σ x ∈ S → x ∈ j.target) :
    IsCylinder J r a w e' (fun x => σ (j x)) (fun q => j.symm (Φ q)) S := by
  have hj' : ∀ x, j.symm (j x) = x := fun x => j.left_inv (by rw [hs]; exact mem_univ x)
  refine h.map hj.symm (fun x hx => ⟨ht x hx, by rw [j.right_inv (ht x hx)], fun g => ?_⟩)
    fun y hy => ⟨j y, hy, hj' y⟩
  rw [← hj' (g • j.symm x), hg, j.right_inv (ht x hx)]

/-- The derivatives of the time along the frame. -/
theorem frameDeriv_time (hS : IsOpen S) (hσ : ContMDiff I 𝓘(ℝ) ∞ σ) {t : ℝ} (ht : t ∈ S) (y : P)
    (i : ι) : frameDeriv e i σ (Φ (t, y)) = (w i y).1 := by
  have h1 : (σ ∘ Φ) =ᶠ[𝓝 (t, y)] Prod.fst := by
    filter_upwards [(hS.preimage continuous_fst).mem_nhds (show (t, y) ∈ Prod.fst ⁻¹' S from ht)]
      with q hq
    exact h.height q.1 q.2 hq
  have h2 := mfderiv_comp_apply (t, y) (hσ.mdifferentiableAt (by simp))
    ((h.isLocalDiffeomorphAt t y ht).mdifferentiableAt (by simp)) (w i y)
  rw [h1.mfderiv_eq, mfderiv_fst, h.mfderiv_eq i t y ht] at h2
  exact h2.symm

variable [Fintype ι]

/-- The gradient of the time is the coordinate field of the time. -/
theorem frameGradient_time (hS : IsOpen S) (hσ : ContMDiff I 𝓘(ℝ) ∞ σ)
    (hw : ∀ y, ∑ i, (w i y).1 • w i y = (1, 0)) {t : ℝ} (ht : t ∈ S) (y : P) :
    mfderiv (𝓘(ℝ, ℝ).prod J) I Φ (t, y) ((1, 0) : ℝ × F) = frameGradient e σ (Φ (t, y)) := by
  have key : ∀ c : ι → ℝ, mfderiv (𝓘(ℝ, ℝ).prod J) I Φ (t, y) (∑ i, c i • w i y : ℝ × F) =
      ∑ i, c i • e i (Φ (t, y)) := fun c => by
    rw [← Finset.sum_congr rfl fun i _ => congrArg (c i • ·) (h.mfderiv_eq i t y ht)]
    exact (map_sum _ _ _).trans (Finset.sum_congr rfl fun i _ => map_smul _ _ _)
  rw [← hw y, key]
  exact Finset.sum_congr rfl fun i _ => by rw [h.frameDeriv_time hS hσ ht]

/-- The gradient of the time has length one. -/
theorem sum_frameDeriv_time (hS : IsOpen S) (hσ : ContMDiff I 𝓘(ℝ) ∞ σ)
    (hw : ∀ y, ∑ i, (w i y).1 • w i y = (1, 0)) {x : M} (hx : σ x ∈ S) :
    ∑ k, frameDeriv e k σ x * frameDeriv e k σ x = 1 := by
  obtain ⟨y, hy⟩ := h.exists_eq x hx
  have h1 := congrArg Prod.fst (hw y)
  rw [Prod.fst_sum] at h1
  rw [← hy]
  refine (Finset.sum_congr rfl fun k _ => ?_).trans h1
  rw [h.frameDeriv_time hS hσ hx, Prod.smul_fst, smul_eq_mul]

/-- **The time of a cylinder is changed**: in the stretched frame it is a cylinder for the new
time. -/
theorem stretch (hS : IsOpen S) (hσ : ContMDiff I 𝓘(ℝ) ∞ σ)
    (hw : ∀ y, ∑ i, (w i y).1 • w i y = (1, 0)) {b : OpenPartialHomeomorph ℝ ℝ}
    (hb : ContDiffOn ℝ ∞ b b.source) (hb' : ContDiffOn ℝ ∞ b.symm b.target) (hbS : b.source = S)
    {ρ : ℝ → ℝ} (hρ0 : ∀ t ∈ S, ρ t ≠ 0) (hρ : ∀ t ∈ S, HasDerivAt b (ρ t)⁻¹ t) {σ' : M → ℝ}
    (hσ' : ∀ x, σ x ∈ S → σ' x = b (σ x)) (hσS : ∀ x, σ' x ∈ b.target → σ x ∈ S) :
    IsCylinder J r a w (stretchFrame e σ ρ) σ' (fun q => Φ (b.symm q.1, q.2)) b.target where
  isLocalDiffeomorphAt u y hu := by
    have hu' := b.map_target hu
    rw [hbS] at hu'
    exact (isLocalDiffeomorphAt_time J (b := b.symm) hb' (by simpa using hb) hu y).comp I M
      (h.isLocalDiffeomorphAt _ y hu')
  height u y hu := by
    have hu' := b.map_target hu
    rw [hbS] at hu'
    have h1 := h.height (b.symm u) y hu'
    show σ' (Φ (b.symm u, y)) = u
    rw [hσ' _ (by rwa [h1]), h1, b.right_inv hu]
  exists_eq x hx := by
    have h1 := hσS x hx
    obtain ⟨y, hy⟩ := h.exists_eq x h1
    refine ⟨y, ?_⟩
    show Φ (b.symm (σ' x), y) = x
    rw [hσ' x h1, b.left_inv (by rwa [hbS]), hy]
  eq_iff u y y' hu := h.eq_iff _ y y' (hbS ▸ b.map_target hu)
  smul g u y hu := h.smul g _ y (hbS ▸ b.map_target hu)
  mfderiv_eq i u y hu := by
    have hu' := b.map_target hu
    rw [hbS] at hu'
    have h1 := b.hasDerivAt_symm hu (inv_ne_zero (hρ0 _ hu')) (hρ _ hu')
    rw [inv_inv] at h1
    have h2 := mfderiv_comp_time h1
      ((h.isLocalDiffeomorphAt _ y hu').mdifferentiableAt (by simp)) (w i y)
    refine h2.trans ?_
    have h3 : ((w i y).1 * ρ (b.symm u), (w i y).2) =
        w i y + ((ρ (b.symm u) - 1) * (w i y).1) • ((1, 0) : ℝ × F) := by
      ext <;> simp
      ring
    have key : ∀ (A : ℝ × F →L[ℝ] E) (v v' : ℝ × F) (c : ℝ), A (v + c • v') = A v + c • A v' :=
      fun A v v' c => by rw [map_add, map_smul]
    have h4 := key (mfderiv (𝓘(ℝ, ℝ).prod J) I Φ (b.symm u, y)) (w i y) (1, 0)
      ((ρ (b.symm u) - 1) * (w i y).1)
    rw [h3]
    refine h4.trans ?_
    have h5 := h.mfderiv_eq i _ y hu'
    have h6 := h.frameGradient_time hS hσ hw hu' y
    have h7 := h.frameDeriv_time hS hσ hu' y i
    have h8 := h.height _ y hu'
    rw [stretchFrame, h8, h7, ← h6, ← h5]
    rfl

end IsCylinder

end FurtherProofs.PropertyP
