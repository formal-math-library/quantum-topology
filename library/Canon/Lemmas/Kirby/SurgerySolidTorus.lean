/-
Lemmas only: the solid tori of a surgery, enlarged by collars.
-/
import Canon.Kirby.SurgeryMeridian
import Canon.Lemmas.Kirby.SurgeryFilling
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# The solid tori of a surgery with collars

Let `g` exhibit `M` as the result of surgery along a tube `T`.  The handle of the `i`-th component
and the collar `g (T i (ℝ × {1 ≤ ‖w‖ ≤ 2}))` form a solid torus `Circle × closedBall 0 2`: the
point `(z, s v)`, `v` on the circle and `1 ≤ s ≤ 2`, is `g (T i (arg v, s z))`.  So its core runs
round the meridian.  It meets the closed exterior in the collar, and the interiors cover `M`.

## Main results

* `Kirby.IsSurgeryExterior.continuousOn_exterior`: the map of the exterior is continuous.
* `Kirby.IsSurgeryExterior.exists_solidTori`: the solid tori.
-/

open scoped Manifold ContDiff Topology
open Metric Set

noncomputable section

namespace Kirby.IsSurgeryExterior

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
  {T : Knot.Tube L.toLink} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M}
  {g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}

/-- The map of the exterior is continuous on it. -/
theorem continuousOn_exterior (hx : IsSurgeryExterior L T M o g) :
    ContinuousOn g T.exterior := by
  obtain ⟨-, ⟨e, he⟩, -, -⟩ := hx
  rw [continuousOn_iff_continuous_domRestrict]
  have h : T.exterior.domRestrict g = fun x : T.exterior =>
      e.symm (Trace.boundaryMk (attachingMap T)
        (Sum.inl ⟨x.1, (exterior_attachingMap T).superset x.2⟩)) :=
    funext fun x => e.eq_symm_apply.2 (Subtype.ext (he x.1 x.2))
  rw [h]
  exact e.symm.continuous.comp ((Trace.continuous_boundaryMk _).comp
    (continuous_inl.comp (continuous_subtype_val.subtype_mk _)))

/-- The manifold of a surgery is Hausdorff. -/
theorem t2Space (hx : IsSurgeryExterior L T M o g) : T2Space M := by
  obtain ⟨-, ⟨e, -⟩, -, -⟩ := hx
  have := Trace.t2Space (attachingMap T) (continuous_attachingMap T)
  exact e.symm.t2Space

/-- **The solid tori with collars**: disjoint images of continuous injections `Ψ i` of
`Circle × closedBall 0 2`, given on `1 ≤ ‖a‖` by the tube, meeting the exterior there; their
interiors cover `M` with that of the exterior. -/
theorem exists_solidTori (hx : IsSurgeryExterior L T M o g) :
    ∃ Ψ : Fin n → C(Circle × closedBall (0 : ℂ) 2, M),
      (∀ i, Function.Injective (Ψ i)) ∧
      Pairwise (fun i j => Disjoint (range (Ψ i)) (range (Ψ j))) ∧
      (∀ x, x ∈ interior (g '' T.exterior) ∨ ∃ i, x ∈ interior (range (Ψ i))) ∧
      (∀ i p, Ψ i p ∈ g '' T.exterior ↔ 1 ≤ ‖(p.2 : ℂ)‖) ∧
      ∀ i (z v : Circle) (p : closedBall (0 : ℂ) 2) (s : ℝ), 1 ≤ s → (p : ℂ) = s * v →
        Ψ i (z, p) = g (T i (Complex.arg (v : ℂ), s * z)) := by
  have := hx.t2Space
  have hgc := hx.continuousOn_exterior
  obtain ⟨-, ⟨e, he⟩, -, -⟩ := hx
  let bm := Trace.boundaryMk (attachingMap T)
  have hext := exterior_attachingMap T
  have hinjt := attachingMap_injective T
  have hg : ∀ x (h : x ∈ T.exterior),
      g x = e.symm (bm (Sum.inl ⟨x, hext.superset h⟩)) := fun x h =>
    e.eq_symm_apply.2 (Subtype.ext (he x h))
  have hginj : InjOn g T.exterior := fun x hx' y hy h => by
    rw [hg x hx', hg y hy] at h
    exact congrArg Subtype.val ((Trace.boundaryMk_inl_eq_inl_iff _).1 (e.symm.injective h))
  -- the handles
  let κ : Fin n → closedBall (0 : ℂ) 1 × Circle → M := fun i q => e.symm (bm (Sum.inr (i, q)))
  have hκc : ∀ i, Continuous (κ i) := fun i => e.symm.continuous.comp
    ((Trace.continuous_boundaryMk _).comp (continuous_inr.comp (by fun_prop)))
  have hκ : ∀ i j q q', κ i q = κ j q' → i = j ∧ q = q' := fun i j q q' h => by
    simpa using (Trace.boundaryMk_inr_eq_inr_iff _ hinjt).1 (e.symm.injective h)
  have hκg : ∀ i q x (h : x ∈ T.exterior), κ i q = g x →
      ∃ v : Circle, (v : ℂ) = q.1 ∧ x = T i (Complex.arg (v : ℂ), (q.2 : ℂ)) := fun i q x h hq => by
    rw [hg x h] at hq
    obtain ⟨ha, hx'⟩ := (Trace.boundaryMk_inl_eq_inr_iff _).1 (e.symm.injective hq).symm
    exact ⟨⟨q.1, mem_sphere_zero_iff_norm.2 ha⟩, rfl, hx'⟩
  have hmem : ∀ i (v z : Circle) (s : ℝ), 1 ≤ s →
      T i (Complex.arg (v : ℂ), (s : ℂ) * z) ∈ T.exterior := fun i v z s hs =>
    T.apply_mem_exterior_iff.2 (by
      simp [Circle.norm_coe, abs_of_nonneg (zero_le_one.trans hs), hs])
  have hglue : ∀ i (v z : Circle),
      κ i (⟨v, mem_closedBall_zero_iff.2 v.norm_coe.le⟩, z) =
        g (T i (Complex.arg (v : ℂ), ((1 : ℝ) : ℂ) * z)) := fun i v z => by
    rw [hg _ (hmem i v z 1 le_rfl)]
    refine congrArg e.symm ((Trace.boundaryMk_inl_eq_inr_iff _).2 ⟨v.norm_coe, ?_⟩).symm
    show T i (Complex.arg (v : ℂ), ((1 : ℝ) : ℂ) * z) = T i (Complex.arg (v : ℂ), (z : ℂ))
    rw [Complex.ofReal_one, one_mul]
  -- directions
  let dir : ℂ → Circle := fun a => if h : a = 0 then 1 else
    ⟨a / (‖a‖ : ℝ), mem_sphere_zero_iff_norm.2 (by
      rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 h)])⟩
  have hdv : ∀ a : ℂ, a ≠ 0 → (dir a : ℂ) = a / (‖a‖ : ℝ) := fun a h =>
    congrArg Subtype.val (dif_neg h)
  have hdir : ∀ a : ℂ, ((‖a‖ : ℝ) : ℂ) * dir a = a := fun a => by
    by_cases h : a = 0
    · simp [h]
    · rw [hdv a h, mul_div_cancel₀ a (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 h))]
  have hdir' : ∀ (v : Circle) (s : ℝ), 0 < s → dir ((s : ℂ) * v) = v := fun v s hs => by
    refine Subtype.ext ?_
    have h := hdir ((s : ℂ) * v)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs, Circle.norm_coe,
      mul_one] at h
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hs.ne') h
  -- the solid tori
  let clip : closedBall (0 : ℂ) 2 → closedBall (0 : ℂ) 1 := fun a =>
    ⟨(max 1 ‖(a : ℂ)‖ : ℝ)⁻¹ * (a : ℂ), mem_closedBall_zero_iff.2 (by
      rw [norm_mul, Complex.norm_real, norm_inv, Real.norm_eq_abs,
        abs_of_pos (lt_max_of_lt_left one_pos), inv_mul_le_iff₀ (lt_max_of_lt_left one_pos),
        mul_one]
      exact le_max_right _ _)⟩
  have hclip : ∀ a : closedBall (0 : ℂ) 2, ‖(a : ℂ)‖ ≤ 1 → (clip a : ℂ) = a := fun a ha => by
    simp [clip, max_eq_left ha]
  have hclipc : Continuous clip := by
    exact Continuous.subtype_mk (Continuous.mul (Complex.continuous_ofReal.comp
      ((continuous_const.max (continuous_norm.comp continuous_subtype_val)).inv₀
        fun _ => (lt_max_of_lt_left one_pos).ne')) continuous_subtype_val) _
  let out : Fin n → Circle × closedBall (0 : ℂ) 2 → M := fun i p =>
    g (T i (Complex.arg (dir p.2 : ℂ), (‖(p.2 : ℂ)‖ : ℂ) * p.1))
  let ψ : Fin n → Circle × closedBall (0 : ℂ) 2 → M := fun i p =>
    if ‖(p.2 : ℂ)‖ ≤ 1 then κ i (clip p.2, p.1) else out i p
  have hinn : ∀ i (p : Circle × closedBall (0 : ℂ) 2), ‖(p.2 : ℂ)‖ ≤ 1 →
      ψ i p = κ i (clip p.2, p.1) := fun i p h => if_pos h
  have hout : ∀ i (p : Circle × closedBall (0 : ℂ) 2), 1 ≤ ‖(p.2 : ℂ)‖ → ψ i p = out i p :=
    fun i p h => by
      rcases h.lt_or_eq with h' | h'
      · exact if_neg (not_le.2 h')
      · rw [hinn i p h'.ge]
        have hv : (clip p.2 : ℂ) = dir p.2 := by
          rw [hclip p.2 h'.ge]
          conv_lhs => rw [← hdir p.2, ← h', Complex.ofReal_one, one_mul]
        refine (congrArg (fun c => κ i (c, p.1)) (Subtype.ext hv :
          clip p.2 = ⟨_, mem_closedBall_zero_iff.2 (dir p.2).norm_coe.le⟩)).trans ?_
        refine (hglue i (dir p.2) p.1).trans ?_
        simp only [out, ← h']
  have hoc : ∀ i, ContinuousOn (out i) {p | 1 ≤ ‖(p.2 : ℂ)‖} := fun i => by
    refine hgc.comp ?_ fun p hp => hmem i (dir p.2) p.1 _ hp
    rw [continuousOn_iff_continuous_domRestrict]
    have hd : Continuous fun p : {p : Circle × closedBall (0 : ℂ) 2 | 1 ≤ ‖(p.2 : ℂ)‖} =>
        dir p.1.2 := by
      have hne : ∀ p : {p : Circle × closedBall (0 : ℂ) 2 | 1 ≤ ‖(p.2 : ℂ)‖},
          (p.1.2 : ℂ) ≠ 0 := fun p => norm_pos_iff.1 (one_pos.trans_le p.2)
      have hc : Continuous fun p : {p : Circle × closedBall (0 : ℂ) 2 | 1 ≤ ‖(p.2 : ℂ)‖} =>
          (p.1.2 : ℂ) / (‖(p.1.2 : ℂ)‖ : ℝ) :=
        Continuous.div (by fun_prop) (by fun_prop)
          fun p => Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (hne p))
      exact continuous_induced_rng.2 (hc.congr fun p => (hdv _ (hne p)).symm)
    have h := (T.continuous_apply_int_mul_arg i 1).comp
      (hd.prodMk (show Continuous fun p : {p : Circle × closedBall (0 : ℂ) 2 |
          1 ≤ ‖(p.2 : ℂ)‖} => ((‖(p.1.2 : ℂ)‖ : ℝ) : ℂ) * p.1.1 by fun_prop))
    simpa [Function.comp_def, Set.domRestrict_def] using h
  have hψc : ∀ i, Continuous (ψ i) := fun i => by
    have hn : Continuous fun p : Circle × closedBall (0 : ℂ) 2 => ‖(p.2 : ℂ)‖ := by fun_prop
    refine continuous_if_le hn continuous_const
      (((hκc i).comp ((hclipc.comp continuous_snd).prodMk continuous_fst)).continuousOn)
      (hoc i) fun p hp => ?_
    exact (hinn i p hp.le).symm.trans (hout i p hp.ge)
  -- two points with the same image
  have hkey : ∀ i j p p', ψ i p = ψ j p' → i = j ∧ p = p' := by
    have hmix : ∀ i j p p', ‖(p.2 : ℂ)‖ ≤ 1 → 1 < ‖(p'.2 : ℂ)‖ → ψ i p ≠ ψ j p' :=
      fun i j p p' hp hp' h => by
        rw [hinn i p hp, hout j p' hp'.le] at h
        obtain ⟨v, -, hv⟩ := hκg i _ _ (hmem j _ _ _ hp'.le) h
        have h2 := congrArg norm (T.injective hv).2.1
        simp [Circle.norm_coe, hp'.ne'] at h2
    intro i j p p' h
    rcases le_or_gt ‖(p.2 : ℂ)‖ 1 with hp | hp <;> rcases le_or_gt ‖(p'.2 : ℂ)‖ 1 with hp' | hp'
    · rw [hinn i p hp, hinn j p' hp'] at h
      obtain ⟨rfl, h'⟩ := hκ _ _ _ _ h
      have h1 := congrArg (fun q => ((q.1 : closedBall (0 : ℂ) 1) : ℂ)) h'
      simp only [hclip _ hp, hclip _ hp'] at h1
      exact ⟨rfl, Prod.ext (congrArg Prod.snd h' :) (Subtype.ext h1)⟩
    · exact absurd h (hmix i j p p' hp hp')
    · exact absurd h.symm (hmix j i p' p hp' hp)
    · rw [hout i p hp.le, hout j p' hp'.le] at h
      obtain ⟨rfl, hw, k, hk⟩ := T.injective
        (hginj (hmem i _ _ _ hp.le) (hmem j _ _ _ hp'.le) h)
      have hnorm : ‖(p.2 : ℂ)‖ = ‖(p'.2 : ℂ)‖ := by
        simpa [Circle.norm_coe] using congrArg norm hw
      rw [hnorm] at hw
      have hd : dir p.2 = dir p'.2 := by
        rw [← Circle.exp_arg (dir p.2), ← Circle.exp_arg (dir p'.2)]
        exact Circle.exp_eq_exp.2 ⟨k, by linarith⟩
      refine ⟨rfl, Prod.ext (Subtype.ext (mul_left_cancel₀
        (Complex.ofReal_ne_zero.2 (one_pos.trans hp').ne') hw)) (Subtype.ext ?_)⟩
      rw [← hdir p.2, ← hdir p'.2, hnorm, hd]
  have hiff : ∀ i p, ψ i p ∈ g '' T.exterior ↔ 1 ≤ ‖(p.2 : ℂ)‖ := fun i p => by
    refine ⟨fun ⟨x, hx', h⟩ => ?_, fun h => ⟨_, hmem i _ _ _ h, (hout i p h).symm⟩⟩
    by_contra hp
    rw [hinn i p (not_le.1 hp).le] at h
    obtain ⟨v, hv, -⟩ := hκg i _ x hx' h.symm
    rw [hclip p.2 (not_le.1 hp).le] at hv
    exact hp (hv ▸ v.norm_coe.ge)
  have hsurj : ∀ x, x ∈ g '' T.exterior ∨ ∃ i, x ∈ range (κ i) := fun x => by
    obtain ⟨y, hy⟩ := Trace.surjective_boundaryMk (attachingMap T) (e x)
    rcases y with y | ⟨i, q⟩
    · exact Or.inl ⟨y.1, hext.le y.2, (hg _ (hext.le y.2)).trans
        ((congrArg e.symm hy).trans (e.symm_apply_apply x))⟩
    · exact Or.inr ⟨i, q, (congrArg e.symm hy).trans (e.symm_apply_apply x)⟩
  have hκclosed : ∀ s : Set (Fin n), IsClosed (⋃ i ∈ s, range (κ i)) := fun s =>
    s.toFinite.isClosed_biUnion fun i _ => (isCompact_range (hκc i)).isClosed
  refine ⟨fun i => ⟨ψ i, hψc i⟩, fun i p p' h => (hkey i i p p' h).2, fun i j hij => ?_,
    fun x => ?_, hiff, fun i z v p s hs hp => ?_⟩
  · exact disjoint_left.2 fun x ⟨p, hp⟩ ⟨p', hp'⟩ => hij (hkey i j p p' (hp.trans hp'.symm)).1
  · by_cases hH : x ∈ ⋃ i ∈ (univ : Set (Fin n)), range (κ i)
    · obtain ⟨i, -, hi⟩ := mem_iUnion₂.1 hH
      let E₀ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
        T.exterior \ T i '' (univ ×ˢ ball 0 2)
      have hE₀ : IsCompact E₀ := (T.isClosed_exterior.inter
        (T.isOpenMap i _ (isOpen_univ.prod isOpen_ball)).isClosed_compl).isCompact
      refine Or.inr ⟨i, mem_interior.2 ⟨((⋃ j ∈ ({i}ᶜ : Set (Fin n)), range (κ j)) ∪ g '' E₀)ᶜ,
        fun y hy => ?_, ((hκclosed _).union
          (hE₀.image_of_continuousOn (hgc.mono sdiff_subset)).isClosed).isOpen_compl, ?_⟩⟩
      · rw [mem_compl_iff, mem_union, not_or] at hy
        rcases hsurj y with ⟨w, hw, rfl⟩ | ⟨j, q, rfl⟩
        · obtain ⟨⟨t, u⟩, ⟨-, hu⟩, rfl⟩ := not_not.1 fun h => hy.2 ⟨w, ⟨hw, h⟩, rfl⟩
          have h1 := T.apply_mem_exterior_iff.1 hw
          have hu2 : ‖((‖u‖ : ℝ) : ℂ) * (Circle.exp t : ℂ)‖ = ‖u‖ := by
            simp
          refine ⟨(dir u, ⟨((‖u‖ : ℝ) : ℂ) * (Circle.exp t : ℂ), mem_closedBall_zero_iff.2
            (hu2.le.trans (mem_ball_zero_iff.1 hu).le)⟩), (hout i _ (hu2.symm ▸ h1)).trans ?_⟩
          show g (T i (Complex.arg (dir (((‖u‖ : ℝ) : ℂ) * (Circle.exp t : ℂ)) : ℂ),
            ((‖((‖u‖ : ℝ) : ℂ) * (Circle.exp t : ℂ)‖ : ℝ) : ℂ) * dir u)) = _
          rw [hdir' _ _ (one_pos.trans_le h1), hu2, T.apply_arg_exp, hdir]
        · obtain rfl : j = i := not_not.1 fun h => hy.1 (mem_iUnion₂.2 ⟨j, h, q, rfl⟩)
          have hq : ‖(q.1 : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 q.1.2
          refine ⟨(q.2, ⟨q.1, mem_closedBall_zero_iff.2 (hq.trans one_le_two)⟩),
            (hinn j _ hq).trans (congrArg (κ j) (Prod.ext (Subtype.ext ?_) rfl))⟩
          exact hclip _ hq
      · obtain ⟨q, rfl⟩ := hi
        rintro (h | ⟨w, ⟨hw, hw'⟩, h⟩)
        · obtain ⟨j, hj, q', h'⟩ := mem_iUnion₂.1 h
          exact hj (hκ _ _ _ _ h').1
        · obtain ⟨v, -, rfl⟩ := hκg i q w hw h.symm
          exact hw' ⟨(_, _), ⟨mem_univ _, by simp [Circle.norm_coe]⟩, rfl⟩
    · refine Or.inl (mem_interior.2 ⟨_, fun y hy => ?_, (hκclosed univ).isOpen_compl, hH⟩)
      exact (hsurj y).resolve_right fun ⟨j, hj⟩ => hy (mem_iUnion₂.2 ⟨j, mem_univ j, hj⟩)
  · have hn : ‖(p : ℂ)‖ = s := by
      rw [hp]
      simp [Circle.norm_coe, abs_of_nonneg (zero_le_one.trans hs)]
    refine (hout i (z, p) (hn.symm ▸ hs)).trans ?_
    show g (T i (Complex.arg (dir p : ℂ), ((‖(p : ℂ)‖ : ℝ) : ℂ) * z)) = _
    rw [hn, hp, hdir' v s (one_pos.trans_le hs)]

end Kirby.IsSurgeryExterior
