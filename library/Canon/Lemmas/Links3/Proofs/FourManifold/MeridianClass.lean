import Canon.Lemmas.DiscEmbedding.Grope.FingerCommute.Basic
import Canon.Published3.FourManifold.MeridianClass

/-!
# Meridian classes of plumbed discs

The proof of the disc embedding theorem uses the meridians of plumbed discs in the fundamental group
of `W \ D`, where `D` is the union of the discs and `W` any set. At a simple point, near which the
thickened disc is a tubular neighbourhood in `W`, they are the official meridian classes of the
discs in the space `W`.

## Main definitions and results

* `thicken`: the parts of the discs in `W` with their normal fibres.
* `IsTubularAt`: the normal fibres form a tubular neighbourhood near a point, which meets no other
  sheet.
* `isMeridianClass_iff`: the two notions agree at such points, and only there are there official
  meridians.
-/

open Set Metric Filter Topology DiscEmbedding

namespace Published3.Links.MeridianClass

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*} [TopologicalSpace HM]
  {J : ModelWithCorners ℝ EM HM} {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] {ι : Type*}
  (D : PlumbedDiscs J M ι) (W : Set M)

open scoped Classical in
/-- The part of the disc `i` in the set `W`, with its normal fibres as maps to `W`. If a point of a
fibre is not in `W` then it is sent to the centre of the fibre. -/
noncomputable def thicken (i : ι) (p : {x : ℂ // ‖x‖ ≤ 1 ∧ D.toFun i (x, 0) ∈ W} × ℂ) : W :=
  if h : D.toFun i (p.1, p.2) ∈ W then ⟨_, h⟩ else ⟨D.toFun i (p.1, 0), p.1.2.2⟩

variable {D W}

/-- The surfaces are the parts of the discs in `W`. -/
theorem mem_coreUnion_thicken {y : W} : y ∈ coreUnion (thicken D W) ↔ (y : M) ∈ D.support := by
  constructor
  · intro h
    obtain ⟨i, x, rfl⟩ := mem_iUnion.1 h
    refine mem_iUnion.2 ⟨i, x, mem_closedBall_zero_iff.2 x.2.1, ?_⟩
    simp [thicken, x.2.2]
  · intro h
    obtain ⟨i, x, hx, he⟩ := mem_iUnion.1 h
    have hW : D.toFun i (x, 0) ∈ W := by
      rw [show D.toFun i (x, 0) = y from he]
      exact y.2
    refine mem_iUnion.2 ⟨i, ⟨x, mem_closedBall_zero_iff.1 hx, hW⟩, Subtype.ext ?_⟩
    simpa [thicken, hW] using he

variable (D W) in
/-- The complement of the discs in `W`, as a subspace of `M` and as one of `W`. -/
def complementHomeomorph : ↥(W \ D.support) ≃ₜ ↥(coreUnion (thicken D W))ᶜ where
  toFun y := ⟨(⟨y, y.2.1⟩ : W), fun h =>
    y.2.2 ((mem_coreUnion_thicken (D := D) (W := W) (y := ⟨y, y.2.1⟩)).1 h)⟩
  invFun y := ⟨y.1, y.1.2, fun h => y.2 (mem_coreUnion_thicken.2 h)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

variable (D W) in
/-- Near the point `x` of the disc `i` the normal fibres form a tubular neighbourhood in the space
`W`, which meets no other sheet of the discs. -/
def IsTubularAt (i : ι) (x : {x : ℂ // ‖x‖ ≤ 1 ∧ D.toFun i (x, 0) ∈ W}) : Prop :=
  IsLocalHomeomorphOn (thicken D W i) {(x, 0)} ∧
    ∀ᶠ q in 𝓝 (x, (0 : ℂ)), ∀ (j : ι) (y : {y : ℂ // ‖y‖ ≤ 1 ∧ D.toFun j (y, 0) ∈ W}),
      thicken D W j (y, 0) = thicken D W i q →
        (⟨j, y, 0⟩ : Σ j, {y : ℂ // ‖y‖ ≤ 1 ∧ D.toFun j (y, 0) ∈ W} × ℂ) = ⟨i, q⟩

/-- **Meridian classes.** An element of the fundamental group of `W \ D` is an official meridian, at
a point of `W`, of the parts of the discs in the space `W` exactly when it is a meridian of the disc
in the proof, the thickened disc is a tubular neighbourhood near the point, and no other sheet meets
it there. -/
theorem isMeridianClass_iff {i : ι} {x : ℂ} (hx : ‖x‖ ≤ 1) (hW : D.toFun i (x, 0) ∈ W)
    {y : ↥(W \ D.support)} {a : FundamentalGroup ↥(W \ D.support) y} :
    IsMeridianClass (thicken D W) i ⟨x, hx, hW⟩
        (FundamentalGroup.map (complementHomeomorph D W : C(_, _)) y a) ↔
      (IsLocalHomeomorphOn (thicken D W i) {(⟨x, hx, hW⟩, 0)} ∧
        ∀ᶠ q in 𝓝 (⟨x, hx, hW⟩, (0 : ℂ)), ∀ j y, thicken D W j (y, 0) = thicken D W i q →
          (⟨j, y, 0⟩ : Σ j, {x : ℂ // ‖x‖ ≤ 1 ∧ D.toFun j (x, 0) ∈ W} × ℂ) = ⟨i, q⟩) ∧
        D.IsMeridianClass W i x a := by
  constructor
  · rintro ⟨hl, he, h⟩
    obtain ⟨ε, hε, h⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 h
    refine ⟨⟨hl, he⟩, hW, ε, hε, fun r hr hr' => ?_⟩
    obtain ⟨c, hc, ha⟩ := h ⟨hr, hr'⟩
    refine ⟨((complementHomeomorph D W).symm : C(_, _)).comp c, fun z => ?_, ?_⟩
    · obtain ⟨t, rfl⟩ := Circle.exp_surjective z
      have h1 := hc (t / (2 * Real.pi))
      have h2 : (r : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (t / (2 * Real.pi) : ℝ)) =
          r * (Circle.exp t : ℂ) := by
        rw [Circle.coe_exp]
        congr 2
        push_cast
        field_simp
      rw [mul_div_cancel₀ t Real.two_pi_pos.ne', meridianLoop, h2] at h1
      by_cases h3 : D.toFun i (x, r * (Circle.exp t : ℂ)) ∈ W
      · rw [thicken, dif_pos h3] at h1
        exact congrArg Subtype.val h1
      · refine absurd (mem_coreUnion_thicken.2 ?_) (c (Circle.exp t)).2
        rw [h1, thicken, dif_neg h3]
        exact mem_iUnion.2 ⟨i, x, mem_closedBall_zero_iff.2 hx, rfl⟩
    · exact (FundamentalGroup.representsLoop_map_homeomorph_iff (complementHomeomorph D W)).1 ha
  · rintro ⟨⟨hl, he⟩, _, ε, hε, h⟩
    refine ⟨hl, he, mem_nhdsGT_iff_exists_Ioc_subset.2 ⟨ε, hε, fun r hr => ?_⟩⟩
    obtain ⟨γ, hγ, ha⟩ := h r hr.1 hr.2
    refine ⟨(complementHomeomorph D W : C(_, _)).comp γ, fun t => Subtype.ext ?_,
      (FundamentalGroup.representsLoop_map_homeomorph_iff _).2 ha⟩
    have h1 : (r : ℂ) * Complex.exp (2 * Real.pi * Complex.I * t) =
        r * (Circle.exp (2 * Real.pi * t) : ℂ) := by
      rw [Circle.coe_exp]
      push_cast
      ring_nf
    have h2 := hγ (Circle.exp (2 * Real.pi * t))
    have h3 : D.toFun i (x, r * (Circle.exp (2 * Real.pi * t) : ℂ)) ∈ W := h2 ▸ (γ _).2.1
    rw [meridianLoop, h1, thicken, dif_pos h3]
    exact h2

end Published3.Links.MeridianClass
