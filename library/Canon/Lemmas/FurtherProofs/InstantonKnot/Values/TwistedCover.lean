/-
The cyclic coverings of a closed 3-manifold with a rotation and a twisted bundle.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Values.CyclicCover
import Canon.Lemmas.FurtherProofs.InstantonKnot.Values.TwistedRotation

/-!
# Cyclic coverings of rotations

A closed 3-manifold with a rotation and a torus of orbits is covered cyclically, by the roots of the
map to the circle dual to the torus.  The coverings have rotations and tori of orbits too, and the
genus of the surface grows with the number of sheets.

## Main definitions

* `InstantonKnot.coverCurve`: the curve in the covering.

## Main results

* `InstantonKnot.IsTwistedRotation.exists_cyclicCover`: the coverings.
-/

open scoped Manifold ContDiff
open Set Function

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {σ : Y → Circle} {τ : C(Y, Circle)} {act : Circle → Y → Y} {c : Circle → Y} {y₀ : Y}

/-- The curve in the covering with `k` sheets, for an orbit over `τ y₀ = -1`: all of the preimage of
the circle `c`, and the one of the circles over the orbit of `y₀` on which the root is `exp (-πi/k)`.
For other values of `τ y₀` no point over the orbit has this root, and the second circle is
missing. -/
def coverCurve (k : ℕ) (τ : C(Y, Circle)) (act : Circle → Y → Y) (c : Circle → Y) (y₀ : Y) :
    Set (CyclicCover k τ) :=
  {p | p.proj ∈ range c ∨ p.proj ∈ range (fun b => act b y₀) ∧ p.root = Circle.exp (-(Real.pi / k))}

theorem circleExp_neg_pi_div_pow (k : ℕ) [NeZero k] : Circle.exp (-(Real.pi / k)) ^ k = -1 := by
  rw [← Circle.exp_natCast_mul, mul_neg, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 (NeZero.ne k))]
  exact Circle.ext (by simp)

section Fibres

variable {k : ℕ} [NeZero k] {X : Type} [TopologicalSpace X] {θ : C(X, Circle)}

/-- The fibre of the root over `1` is that of the map. -/
def CyclicCover.rootFibre : {x | θ x = 1} ≃ₜ {p : CyclicCover k θ | p.root = 1} where
  toFun x := ⟨⟨(x, 1), (one_pow k).trans x.2.symm⟩, rfl⟩
  invFun p := ⟨p.1.proj, (CyclicCover.root_pow p.1).symm.trans <|
    (congrArg (fun z : Circle => z ^ k) p.2).trans (one_pow k)⟩
  left_inv _ := rfl
  right_inv p := Subtype.ext (CyclicCover.ext rfl p.2.symm)
  continuous_toFun := ((continuous_subtype_val.prodMk continuous_const).subtype_mk _).subtype_mk _
  continuous_invFun := (CyclicCover.continuous_proj.comp continuous_subtype_val).subtype_mk _

/-- The covering of a subspace. -/
def CyclicCover.restrict (s : Set X) :
    CyclicCover k (θ.restrict s) ≃ₜ {p : CyclicCover k θ | p.proj ∈ s} where
  toFun p := ⟨⟨(p.proj, p.root), p.2⟩, p.proj.2⟩
  invFun p := ⟨(⟨p.1.proj, p.2⟩, p.1.root), p.1.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (((continuous_subtype_val.comp CyclicCover.continuous_proj).prodMk
    CyclicCover.continuous_root).subtype_mk _).subtype_mk _
  continuous_invFun := (((CyclicCover.continuous_proj.comp continuous_subtype_val).subtype_mk
    _).prodMk (CyclicCover.continuous_root.comp continuous_subtype_val)).subtype_mk _

end Fibres

variable [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]

/-- **The cyclic coverings.** -/
theorem IsTwistedRotation.exists_cyclicCover (h : IsTwistedRotation 2 σ τ act c y₀)
    (h0 : τ y₀ = -1) (k : ℕ) [NeZero k] : ∃ (act' : Circle → CyclicCover k τ → CyclicCover k τ)
      (c' : Circle → CyclicCover k τ) (p₀ : CyclicCover k τ),
      IsTwistedRotation (k + 1) (σ ∘ CyclicCover.proj) CyclicCover.root act' c' p₀ ∧
        range c' ∪ range (fun b => act' b p₀) = coverCurve k τ act c y₀ := by
  let act' : Circle → CyclicCover k τ → CyclicCover k τ := fun b p =>
    ⟨(act b p.proj, p.root), p.2.trans (h.turn_act b _).symm⟩
  let c' : Circle → CyclicCover k τ := fun ζ => ⟨(c (ζ ^ k), ζ), (h.turn_circle _).symm⟩
  let p₀ : CyclicCover k τ :=
    ⟨(y₀, Circle.exp (-(Real.pi / k))), (circleExp_neg_pi_div_pow k).trans h0.symm⟩
  have hp := CyclicCover.isLocalDiffeomorph_proj (k := k) (τ := τ) (𝓡 3)
  have hact' : Continuous fun p : Circle × CyclicCover k τ => act' p.1 p.2 :=
    ((h.contMDiff_act.continuous.comp (continuous_fst.prodMk
      (CyclicCover.continuous_proj.comp continuous_snd))).prodMk
        (CyclicCover.continuous_root.comp continuous_snd)).subtype_mk _
  have hc' : Continuous c' :=
    ((h.contMDiff_circle.continuous.comp (continuous_pow k)).prodMk continuous_id).subtype_mk _
  refine ⟨act', c', p₀, ⟨⟨fun _ => mapsTo_univ _ _,
    fun p _ => CyclicCover.ext (h.one _ trivial) rfl,
    fun a b p _ => CyclicCover.ext (h.mul a b _ trivial) rfl,
    fun b p _ e => h.free b _ trivial (congrArg CyclicCover.proj e), ?_⟩,
    h.contMDiff_height.comp hp.contMDiff,
    CyclicCover.contMDiff_root h.contMDiff_turn, ?_, fun b p => h.height_act b _, fun b p => rfl,
    fun ζ => h.height_circle _, fun ζ => rfl, h.height_point, fun e => ?_,
    fun b ζ e => h.act_ne b (ζ ^ k) (congrArg CyclicCover.proj e), fun p hp1 h1 => ?_, ?_, ?_⟩, ?_⟩
  · rw [univ_prod_univ, contMDiffOn_univ, ← hp.contMDiff_comp_iff_left hact']
    exact h.contMDiff_act.comp (contMDiff_fst.prodMk (hp.contMDiff.comp contMDiff_snd))
  · rw [← hp.contMDiff_comp_iff_left hc']
    exact h.contMDiff_circle.comp (isLocalDiffeomorph_circle_pow k).contMDiff
  · refine neg_one_ne_one_circle ((circleExp_neg_pi_div_pow k).symm.trans ?_)
    exact (congrArg (fun z : Circle => z ^ k) e).trans (one_pow k)
  · have h2 : HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℂ) (fun p : CyclicCover k τ => (p.root : ℂ)) p 0 :=
      h1 ▸ ((Manifold.contMDiff_circle_coe.comp
        (CyclicCover.contMDiff_root h.contMDiff_turn)).mdifferentiableAt (by simp)).hasMFDerivAt
    have h3 := (((differentiable_pow k (𝕜 := ℝ) (𝔸 := ℂ)) _).hasFDerivAt.hasMFDerivAt.comp p
      h2).mfderiv
    have h4 := mfderiv_comp p (g := fun y => (τ y : ℂ)) ((Manifold.contMDiff_circle_coe.comp
      h.contMDiff_turn).mdifferentiableAt (by simp)) (hp.contMDiff.mdifferentiableAt (by simp))
    have h5 : (fun y => (τ y : ℂ)) ∘ CyclicCover.proj = (fun z : ℂ => z ^ k) ∘
        fun p : CyclicCover k τ => (p.root : ℂ) :=
      funext fun p => congrArg ((↑) : Circle → ℂ) p.root_pow.symm
    refine h.mfderiv_ne_zero p.proj ?_ (ContinuousLinearMap.ext fun v => ?_)
    · rw [← p.root_pow, hp1, one_pow]
    · obtain ⟨w, rfl⟩ := ((hp p).bijective_mfderiv (by simp)).surjective v
      have h6 := congrArg (fun f : CyclicCover k τ → ℂ =>
        show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) f p w) h5
      exact (DFunLike.congr_fun h4 w).symm.trans
        (h6.trans ((DFunLike.congr_fun h3 w).trans
          (map_zero (fderiv ℝ (fun z : ℂ => z ^ k) (p.root : ℂ)))))
  · have : CompactSpace {y | σ y = 1} := isCompact_iff_compactSpace.1
      (isClosed_eq h.contMDiff_height.continuous continuous_const).isCompact
    have hl : ∀ ζ, σ (act (-1) (c ζ)) = 1 := fun ζ => by
      rw [h.height_act, h.height_circle, neg_one_mul, neg_neg]
    have h1 := CyclicCover.exists_isOfType (k := k) (τ := τ.restrict {y | σ y = 1})
      h.isOfType_height (Continuous.subtype_mk (h.contMDiff_act.continuous.comp
        (continuous_const.prodMk h.contMDiff_circle.continuous)) hl)
      fun ζ => (h.turn_act _ _).trans (h.turn_circle ζ)
    rw [mul_one] at h1
    exact h1.of_homeomorph (CyclicCover.restrict _)
  · exact h.isOfType_turn.of_homeomorph CyclicCover.rootFibre
  · refine Subset.antisymm (union_subset (range_subset_iff.2 fun ζ => .inl ⟨_, rfl⟩)
      (range_subset_iff.2 fun b => .inr ⟨⟨b, rfl⟩, rfl⟩)) ?_
    rintro p (⟨ζ, hζ⟩ | ⟨⟨b, hb⟩, hr⟩)
    · refine .inl ⟨p.root, CyclicCover.ext ?_ rfl⟩
      change c (p.root ^ k) = p.proj
      rw [p.root_pow, ← hζ, h.turn_circle]
    · exact .inr ⟨b, CyclicCover.ext hb hr.symm⟩

end FurtherProofs.InstantonKnot
