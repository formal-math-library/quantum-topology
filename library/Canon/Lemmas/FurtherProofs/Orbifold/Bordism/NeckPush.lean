/-
The points of a neck are moved along the neck.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Join.NeckLevel
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Marks
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.TimeChange

/-!
# Moving along a neck

A change of the time which is the identity near the ends of an interval moves the points of a neck
and the fibres over it, and leaves all other points where they are.

## Main result

* `FurtherProofs.Orbifold.IsMark.exists_push`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Function Filter

noncomputable section

namespace FurtherProofs.Orbifold

open InstantonKnot.Join (eventually_le_abs)
open OrbifoldSpace SliceType

/-- The points of a neck `c` are moved by the function `f` of the time. -/
private def pushFun {M K : Type*} [TopologicalSpace M] [TopologicalSpace K]
    (c : OpenPartialHomeomorph (ℝ × K) M) (f : ℝ → ℝ) (x : M) : M :=
  open scoped Classical in if x ∈ c.target then c (f (c.symm x).1, (c.symm x).2) else x

section

variable {M K : Type*} [TopologicalSpace M] [TopologicalSpace K]
  {c : OpenPartialHomeomorph (ℝ × K) M} {f g : ℝ → ℝ} {r : ℝ}

private theorem mem_source (hc : c.source = Ioo (-1) 1 ×ˢ univ) {t : ℝ} (ht : t ∈ Ioo (-1) 1)
    (y : K) : (t, y) ∈ c.source := hc.ge ⟨ht, trivial⟩

private theorem pushFun_apply (hc : c.source = Ioo (-1) 1 ×ˢ univ) {t : ℝ} (ht : t ∈ Ioo (-1) 1)
    (y : K) : pushFun c f (c (t, y)) = c (f t, y) := by
  rw [pushFun, if_pos (c.map_source (mem_source hc ht y)), c.left_inv (mem_source hc ht y)]

private theorem exists_eq (hc : c.source = Ioo (-1) 1 ×ˢ univ) {x : M} (hx : x ∈ c.target) :
    ∃ t ∈ Ioo (-1 : ℝ) 1, ∃ y, c (t, y) = x := by
  have h := c.map_target hx
  rw [hc] at h
  exact ⟨_, h.1, _, c.right_inv hx⟩

/-- The points of the neck stay in the neck. -/
private theorem abs_lt_one (hf : StrictMono f) (hr : r < 1) (hfr : ∀ t, r ≤ |t| → f t = t) {t : ℝ}
    (ht : t ∈ Ioo (-1) 1) : f t ∈ Ioo (-1) 1 := by
  have h1 : f 1 = 1 := hfr 1 (by rw [abs_one]; exact hr.le)
  have h2 : f (-1) = -1 := hfr (-1) (by rw [abs_neg, abs_one]; exact hr.le)
  exact ⟨h2 ▸ hf ht.1, h1 ▸ hf ht.2⟩

private theorem continuous_pushFun [T2Space M] [CompactSpace K]
    (hc : c.source = Ioo (-1) 1 ×ˢ univ) (hf : StrictMono f) (hfc : Continuous f) (hr : r < 1)
    (hfr : ∀ t, r ≤ |t| → f t = t) : Continuous (pushFun c f) := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  by_cases hx : x ∈ c.target
  · obtain ⟨t, ht, y, rfl⟩ := exists_eq hc hx
    have h1 : ContinuousAt (fun x => c (f (c.symm x).1, (c.symm x).2)) (c (t, y)) := by
      have h2 := c.continuousAt_symm hx
      refine ContinuousAt.comp (f := fun x => (f (c.symm x).1, (c.symm x).2)) ?_
        ((hfc.continuousAt.comp h2.fst).prodMk h2.snd)
      rw [c.left_inv (mem_source hc ht y)]
      exact c.continuousAt (mem_source hc (abs_lt_one hf hr hfr ht) y)
    refine h1.congr ?_
    filter_upwards [c.open_target.mem_nhds hx] with z hz
    rw [pushFun, if_pos hz]
  · refine continuousAt_id.congr ?_
    filter_upwards [eventually_le_abs hc hr hx] with z hz
    by_cases hz' : z ∈ c.target
    · obtain ⟨t, ht, y, rfl⟩ := exists_eq hc hz'
      rw [pushFun_apply hc ht, hfr t (hz t ht y rfl)]
      rfl
    · rw [pushFun, if_neg hz']
      rfl

private theorem pushFun_pushFun (hc : c.source = Ioo (-1) 1 ×ˢ univ) (hf : StrictMono f)
    (hr : r < 1) (hfr : ∀ t, r ≤ |t| → f t = t) (hfg : ∀ t, g (f t) = t) (x : M) :
    pushFun c g (pushFun c f x) = x := by
  by_cases hx : x ∈ c.target
  · obtain ⟨t, ht, y, rfl⟩ := exists_eq hc hx
    rw [pushFun_apply hc ht, pushFun_apply hc (abs_lt_one hf hr hfr ht), hfg]
  · have h1 : ∀ f, pushFun c f x = x := fun f => if_neg hx
    rw [h1, h1]

end

variable {𝒮 : Type*} [SliceType 𝒮] {M : Type} [TopologicalSpace M]
  [OrbifoldSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) M] {T : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) M 4}
  {F : QuaternionBundle T} {K : 𝒮} {c : OpenPartialHomeomorph (ℝ × (datum K).Slice) M}
  {n : ℝ × (datum K).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}

/-- **The points of a neck** may be moved along the neck. -/
theorem IsMark.exists_push [T2Space M] (h : IsMark F K c n) (hc : c.source = Ioo (-1) 1 ×ˢ univ)
    {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hf' : ∀ t, 0 < deriv f t) {r : ℝ} (hr : r < 1)
    (hfr : ∀ t, r ≤ |t| → f t = t) :
    ∃ (b : OpenPartialHomeomorph M M) (S : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]), b.source = univ ∧
      b.target = univ ∧ T.IsPositive T b ∧ (∀ x p q, S x (p * q) = S x p * S x q) ∧
      F.IsCovered F.toMetricBundle b S ∧ (∀ t ∈ Ioo (-1 : ℝ) 1, ∀ y, b (c (t, y)) = c (f t, y) ∧
        (n (t, y)).trans (S (c (t, y))) = n (f t, y)) ∧
      ∀ x ∉ c.target, b x = x ∧ S x = .refl ℝ ℍ[ℝ] := by
  classical
  have hm : StrictMono f := strictMono_of_deriv_pos hf'
  obtain ⟨τ, hτs, hτt, hτ, hτ'⟩ := PropertyP.exists_smooth_inverse isOpen_univ convex_univ
    hf.contDiffOn fun t _ => hf' t
  have hτt : τ.target = univ := by
    rw [hτt, image_univ]
    refine eq_univ_of_forall fun u => mem_range_of_exists_le_of_exists_ge hf.continuous
      ⟨-|u| - |r|, ?_⟩ ⟨|u| + |r|, ?_⟩
    · rw [hfr _ (by linarith [le_abs_self r, abs_nonneg u, neg_le_abs (-|u| - |r|)])]
      linarith [neg_abs_le u, abs_nonneg r]
    · rw [hfr _ (by linarith [le_abs_self r, abs_nonneg u, le_abs_self (|u| + |r|)])]
      linarith [le_abs_self u, abs_nonneg r]
  have hgf (t : ℝ) : τ.symm (f t) = t := hτ ▸ τ.left_inv (hτs.ge trivial)
  have hfg (t : ℝ) : f (τ.symm t) = t := hτ ▸ τ.right_inv (hτt.ge trivial)
  have hgm : StrictMono τ.symm := fun s t hst => hm.lt_iff_lt.1 (by rwa [hfg, hfg])
  have hgr (t : ℝ) (ht : r ≤ |t|) : τ.symm t = t := by rw [← hfr t ht, hgf, hfr t ht]
  have hgc : Continuous τ.symm := by
    have := τ.continuousOn_symm
    rwa [hτt, continuousOn_univ] at this
  let b : M ≃ₜ M := {
    toFun := pushFun c f
    invFun := pushFun c τ.symm
    left_inv := pushFun_pushFun hc hm hr hfr hgf
    right_inv := pushFun_pushFun hc hgm hr hgr hfg
    continuous_toFun := continuous_pushFun hc hm hf.continuous hr hfr
    continuous_invFun := continuous_pushFun hc hgm hgc hr hgr }
  let S (x : M) : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ] := if x ∈ c.target then
    (n (c.symm x)).symm.trans (n (f (c.symm x).1, (c.symm x).2)) else .refl ℝ ℍ[ℝ]
  have hS {t : ℝ} (ht : t ∈ Ioo (-1) 1) (y : (datum K).Slice) :
      S (c (t, y)) = (n (t, y)).symm.trans (n (f t, y)) := by
    simp only [S]
    rw [if_pos (c.map_source (mem_source hc ht y)), c.left_inv (mem_source hc ht y)]
  have h3 := (MetricBundle.AgreesAlong.refl (datum K).bundle.toMetricBundle).prod (τ := τ)
    (by rw [hτ]; exact hf.contDiffOn) hτ' fun t _ => by rw [hτ]; exact hf' t
  let j := c.symm.trans ((τ.prod (.refl (datum K).Slice)).trans c)
  have hj {x : M} (hx : x ∈ c.target) : x ∈ j.source := by
    obtain ⟨t, ht, y, rfl⟩ := exists_eq hc hx
    refine ⟨hx, ⟨hτs.ge trivial, trivial⟩, ?_⟩
    show (τ (c.symm (c (t, y))).1, (c.symm (c (t, y))).2) ∈ c.source
    rw [c.left_inv (mem_source hc ht y), hτ]
    exact mem_source hc (abs_lt_one hm hr hfr ht) y
  have hj' {x : M} (hx : x ∈ c.target) : j =ᶠ[𝓝 x] b := by
    filter_upwards [c.open_target.mem_nhds hx] with z hz
    refine Eq.trans ?_ (if_pos hz).symm
    show c (τ (c.symm z).1, (c.symm z).2) = _
    rw [hτ]
  have hrefl {x : M} (hx : x ∉ c.target) : ∀ᶠ y in 𝓝 x, b y = y ∧ S y = .refl ℝ ℍ[ℝ] := by
    filter_upwards [eventually_le_abs hc hr hx] with z hz
    by_cases hz' : z ∈ c.target
    · obtain ⟨t, ht, y, rfl⟩ := exists_eq hc hz'
      have h1 := hfr t (hz t ht y rfl)
      exact ⟨(pushFun_apply hc ht y).trans (by rw [h1]), by
        rw [hS ht, h1, LinearIsometryEquiv.symm_trans_self]⟩
    · exact ⟨if_neg hz', if_neg hz'⟩
  refine ⟨b.toOpenPartialHomeomorph, S, rfl, rfl, .of_forall fun x _ => ?_, fun x p q => ?_,
    .of_forall fun x _ => ?_, fun t ht y => ⟨pushFun_apply hc ht y, ?_⟩,
    fun x hx => ⟨if_neg hx, if_neg hx⟩⟩
  · by_cases hx : x ∈ c.target
    · exact ⟨j, hj hx, hj' hx, h.isPositive.symm.trans (h3.isPositive.trans h.isPositive)⟩
    · exact ⟨.refl M, trivial, (hrefl hx).mono fun y hy => hy.1.symm,
        (MetricBundle.AgreesAlong.refl F.toMetricBundle).isPositive⟩
  · by_cases hx : x ∈ c.target
    · obtain ⟨t, ht, y, rfl⟩ := exists_eq hc hx
      rw [hS ht]
      have h1 : (n (t, y)).symm (p * q) = (n (t, y)).symm p * (n (t, y)).symm q :=
        (n (t, y)).injective (by simp [h.map_mul])
      simp [h1, h.map_mul]
    · simp only [S]
      rw [if_neg hx]
      rfl
  · by_cases hx : x ∈ c.target
    · refine ⟨_, ?_, j, hj hx, hj' hx, h.isCovered.symm.trans (h3.isCovered.trans h.isCovered)⟩
      filter_upwards [c.open_target.mem_nhds hx] with z hz
      refine Eq.trans ?_ (if_pos hz).symm
      show (n (c.symm z)).symm.trans ((LinearIsometryEquiv.refl ℝ ℍ[ℝ]).trans
        (n (τ (c.symm z).1, (c.symm z).2))) = _
      rw [hτ, LinearIsometryEquiv.refl_trans]
    · exact ⟨_, (hrefl hx).mono fun y hy => hy.2.symm, .refl M, trivial,
        (hrefl hx).mono fun y hy => hy.1.symm,
        (MetricBundle.AgreesAlong.refl F.toMetricBundle).isCovered⟩
  · rw [hS ht, LinearIsometryEquiv.trans_assoc, LinearIsometryEquiv.self_trans_symm,
      LinearIsometryEquiv.refl_trans]

end FurtherProofs.Orbifold
