/-
Equivariant maps given on the boundary of a square of parameters.
-/
import Canon.Lemmas.FusionFieldTheory.Closed.EquivariantExtension
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Topology.UnitInterval

/-!
# Equivariant maps on squares

A family of equivariant maps over the boundary of a square of parameters, from a principal bundle
over a compact space locally homeomorphic to `ℝ^d` to a space with trivial homotopy groups, is the
boundary of a family over the whole square: the square is folded onto by a torus, on which the
family is given near the preimage of the boundary.

## Main results

* `FusionFieldTheory.exists_equivariant_square`: the extension.
-/

open Set Metric Topology Bundle
open scoped unitInterval

noncomputable section

namespace FusionFieldTheory

variable {G P M Y : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [TopologicalSpace P] [MulAction G P] [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y] {p : P → M} {d : ℕ}

/-- The points of the boundary of the square of parameters. -/
def unitSquareRim : Set (I × I) :=
  {z | z.1 = 0 ∨ z.1 = 1 ∨ z.2 = 0 ∨ z.2 = 1}

/-- The projection of the square, away from its centre, to its boundary from the centre. -/
def squareProj (z : I × I) : I × I :=
  let m := max |2 * (z.1 : ℝ) - 1| |2 * (z.2 : ℝ) - 1|
  (projIcc 0 1 zero_le_one (((2 * (z.1 : ℝ) - 1) / m + 1) / 2),
    projIcc 0 1 zero_le_one (((2 * (z.2 : ℝ) - 1) / m + 1) / 2))

/-- The centre of the square is the only point at which the distance from it vanishes. -/
theorem max_abs_ne_zero {z : I × I} (h : (z.1 : ℝ) ≠ 1 / 2 ∨ (z.2 : ℝ) ≠ 1 / 2) :
    max |2 * (z.1 : ℝ) - 1| |2 * (z.2 : ℝ) - 1| ≠ 0 := by
  intro he
  have h₁ := le_max_left |2 * (z.1 : ℝ) - 1| |2 * (z.2 : ℝ) - 1|
  have h₂ := le_max_right |2 * (z.1 : ℝ) - 1| |2 * (z.2 : ℝ) - 1|
  rw [he] at h₁ h₂
  rcases h with h | h
  · exact h (by linarith [(abs_nonpos_iff.1 h₁)])
  · exact h (by linarith [(abs_nonpos_iff.1 h₂)])

/-- The projection is continuous away from the centre. -/
theorem continuousOn_squareProj :
    ContinuousOn squareProj {z : I × I | (z.1 : ℝ) ≠ 1 / 2 ∨ (z.2 : ℝ) ≠ 1 / 2} := by
  have h : ∀ u : I × I → ℝ, Continuous u → ContinuousOn (fun z => projIcc 0 1 zero_le_one
      ((u z / max |2 * (z.1 : ℝ) - 1| |2 * (z.2 : ℝ) - 1| + 1) / 2))
      {z : I × I | (z.1 : ℝ) ≠ 1 / 2 ∨ (z.2 : ℝ) ≠ 1 / 2} := fun u hu =>
    continuous_projIcc.comp_continuousOn (((hu.continuousOn.div
      (by fun_prop) fun z hz => max_abs_ne_zero hz).add continuousOn_const).div_const 2)
  exact (h (fun z => 2 * (z.1 : ℝ) - 1) (by fun_prop)).prodMk
    (h (fun z => 2 * (z.2 : ℝ) - 1) (by fun_prop))

/-- Away from the centre the projection lands in the boundary. -/
theorem squareProj_mem {z : I × I} (h : (z.1 : ℝ) ≠ 1 / 2 ∨ (z.2 : ℝ) ≠ 1 / 2) :
    squareProj z ∈ unitSquareRim := by
  have hm := max_abs_ne_zero h
  have key : ∀ u : ℝ, |u| = max |2 * (z.1 : ℝ) - 1| |2 * (z.2 : ℝ) - 1| →
      projIcc 0 1 zero_le_one ((u / max |2 * (z.1 : ℝ) - 1| |2 * (z.2 : ℝ) - 1| + 1) / 2) = 0 ∨
      projIcc 0 1 zero_le_one
        ((u / max |2 * (z.1 : ℝ) - 1| |2 * (z.2 : ℝ) - 1| + 1) / 2) = (1 : I) := by
    intro u hu
    rcases abs_cases u with ⟨hu', -⟩ | ⟨hu', -⟩
    · refine Or.inr ?_
      rw [← hu, hu', div_self (by rw [← hu'] ; rwa [hu])]
      norm_num [projIcc_right]
    · refine Or.inl ?_
      rw [← hu, hu', div_neg, div_self (fun h0 => hm (by rw [← hu, h0, abs_zero]))]
      norm_num [projIcc_left]
  rcases max_cases |2 * (z.1 : ℝ) - 1| |2 * (z.2 : ℝ) - 1| with ⟨he, -⟩ | ⟨he, -⟩
  · rcases key (2 * (z.1 : ℝ) - 1) he.symm with h1 | h1
    exacts [Or.inl h1, Or.inr (Or.inl h1)]
  · rcases key (2 * (z.2 : ℝ) - 1) he.symm with h1 | h1
    exacts [Or.inr (Or.inr (Or.inl h1)), Or.inr (Or.inr (Or.inr h1))]

/-- The projection fixes the boundary. -/
theorem squareProj_of_mem {z : I × I} (hz : z ∈ unitSquareRim) : squareProj z = z := by
  have h₁ : |2 * (z.1 : ℝ) - 1| ≤ 1 := abs_le.2 ⟨by linarith [z.1.2.1], by linarith [z.1.2.2]⟩
  have h₂ : |2 * (z.2 : ℝ) - 1| ≤ 1 := abs_le.2 ⟨by linarith [z.2.2.1], by linarith [z.2.2.2]⟩
  have hm : max |2 * (z.1 : ℝ) - 1| |2 * (z.2 : ℝ) - 1| = 1 := by
    refine le_antisymm (max_le h₁ h₂) ?_
    rcases hz with h | h | h | h <;> simp [h] <;> norm_num
  refine Prod.ext ?_ ?_ <;>
  · simp only [squareProj, hm, div_one, sub_add_cancel, mul_div_cancel_left₀ _ (two_ne_zero' ℝ)]
    exact projIcc_val zero_le_one _

/-- The norm of the class of a point of the unit interval in the circle of length two. -/
theorem norm_coe_unitInterval (t : I) : ‖((t : ℝ) : AddCircle (2 : ℝ))‖ = t := by
  rw [(AddCircle.norm_coe_eq_abs_iff (2 : ℝ) two_ne_zero).2 (by
    rw [abs_of_nonneg t.2.1]
    norm_num
    exact t.2.2)]
  exact abs_of_nonneg t.2.1

/-- The fold of the circle of length two onto the unit interval. -/
def circleFold : C(AddCircle (2 : ℝ), I) :=
  ⟨fun x => projIcc 0 1 zero_le_one ‖x‖, continuous_projIcc.comp continuous_norm⟩

/-- The fold is left inverse to the class. -/
theorem circleFold_coe (t : I) : circleFold ((t : ℝ) : AddCircle (2 : ℝ)) = t := by
  change projIcc 0 1 zero_le_one ‖((t : ℝ) : AddCircle (2 : ℝ))‖ = t
  rw [norm_coe_unitInterval]
  exact projIcc_val zero_le_one t

/-- A trivialisation times a space. -/
def prodSpace (c : Trivialization G p) (Z : Type*) [TopologicalSpace Z] :
    Trivialization G (Prod.map p (id : Z → Z)) where
  toFun z := (((c z.1).1, z.2), (c z.1).2)
  invFun w := (c.toOpenPartialHomeomorph.symm (w.1.1, w.2), w.1.2)
  source := c.source ×ˢ univ
  target := (c.baseSet ×ˢ univ) ×ˢ univ
  map_source' z hz :=
    ⟨⟨(c.coe_fst hz.1).symm ▸ c.mem_source.1 hz.1, mem_univ _⟩, mem_univ _⟩
  map_target' w hw := ⟨c.toOpenPartialHomeomorph.symm.map_source (c.mem_target.2 hw.1.1),
    mem_univ _⟩
  left_inv' z hz := Prod.ext (c.toOpenPartialHomeomorph.left_inv hz.1) rfl
  right_inv' w hw := by
    have h : c (c.toOpenPartialHomeomorph.symm (w.1.1, w.2)) = (w.1.1, w.2) :=
      c.apply_symm_apply' hw.1.1
    simp only [h]
  open_source := c.open_source.prod isOpen_univ
  open_target := (c.open_baseSet.prod isOpen_univ).prod isOpen_univ
  continuousOn_toFun := by
    have h : ContinuousOn (fun z : P × Z => c z.1) (c.source ×ˢ univ) :=
      c.toOpenPartialHomeomorph.continuousOn.comp continuous_fst.continuousOn fun z hz => hz.1
    exact ((continuous_fst.comp_continuousOn h).prodMk continuous_snd.continuousOn).prodMk
      (continuous_snd.comp_continuousOn h)
  continuousOn_invFun := (c.toOpenPartialHomeomorph.symm.continuousOn.comp
      ((continuous_fst.comp continuous_fst).prodMk continuous_snd).continuousOn
      fun w hw => c.mem_target.2 hw.1.1).prodMk (continuous_snd.comp continuous_fst).continuousOn
  baseSet := c.baseSet ×ˢ univ
  open_baseSet := c.open_baseSet.prod isOpen_univ
  source_eq := by
    ext z
    simp [c.source_eq]
  target_eq := rfl
  proj_toFun z hz := Prod.ext (c.coe_fst hz.1) rfl

/-- **Extension over a square.** Equivariant maps given continuously over the boundary of a square
of parameters extend to equivariant maps over the square. -/
theorem exists_equivariant_square (hp : IsPrincipalBundle G p)
    (hM : ∀ x : M, ∃ e : OpenPartialHomeomorph M (Fin d → ℝ), x ∈ e.source) [Nonempty Y]
    (hπ : ∀ (k : ℕ) (y : Y), Subsingleton (HomotopyGroup.Pi k Y y)) {F₀ : P × I × I → Y}
    (hF₀ : ContinuousOn F₀ (univ ×ˢ unitSquareRim))
    (hg : ∀ (g : G) q z, z ∈ unitSquareRim → F₀ (g • q, z) = g • F₀ (q, z)) :
    ∃ F : C(P × I × I, Y), (∀ (g : G) q z, F (g • q, z) = g • F (q, z)) ∧
      ∀ q z, z ∈ unitSquareRim → F (q, z) = F₀ (q, z) := by
  have : Fact ((0 : ℝ) < 2) := ⟨two_pos⟩
  let T := AddCircle (2 : ℝ) × AddCircle (2 : ℝ)
  let : MulAction G (P × T) :=
    { smul := fun g z => (g • z.1, z.2)
      one_smul := fun z => Prod.ext (one_smul G z.1) rfl
      mul_smul := fun g h z => Prod.ext (mul_smul g h z.1) rfl }
  let p' : P × T → M × T := Prod.map p id
  have hp' : IsPrincipalBundle G p' := by
    refine IsPrincipalBundle.of_leftChart fun x => ?_
    obtain ⟨c, hxc, hc⟩ := hp.exists_leftChart x.1
    refine ⟨prodSpace c T, ⟨hxc, mem_univ _⟩, fun z hz g => ?_⟩
    obtain ⟨h1, h2⟩ := hc z.1 hz.1 g
    refine ⟨⟨h1, mem_univ _⟩, ?_⟩
    change (((c (g • z.1)).1, z.2), (c (g • z.1)).2) = _
    rw [h2]
    rfl
  have hT : ∀ x : T, ∃ e : OpenPartialHomeomorph T (Fin 2 → ℝ), x ∈ e.source := by
    intro x
    have h1 : ∀ y : AddCircle (2 : ℝ), ∃ e : OpenPartialHomeomorph (AddCircle (2 : ℝ)) ℝ,
        y ∈ e.source := fun y => by
      obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective y
      refine ⟨(AddCircle.openPartialHomeomorphCoe (2 : ℝ) (t - 1)).symm, ?_⟩
      exact (AddCircle.openPartialHomeomorphCoe (2 : ℝ) (t - 1)).map_source
        (x := t) ⟨by linarith, by linarith⟩
    obtain ⟨e₁, he₁⟩ := h1 x.1
    obtain ⟨e₂, he₂⟩ := h1 x.2
    exact ⟨(e₁.prod e₂).transHomeomorph
      (ContinuousLinearEquiv.ofFinrankEq (𝕜 := ℝ) (E := ℝ × ℝ) (F := Fin 2 → ℝ) (by simp)).toHomeomorph, ⟨he₁, he₂⟩⟩
  have hMT : ∀ x : M × T, ∃ e : OpenPartialHomeomorph (M × T) (Fin (d + 2) → ℝ), x ∈ e.source := by
    intro x
    obtain ⟨e₁, he₁⟩ := hM x.1
    obtain ⟨e₂, he₂⟩ := hT x.2
    exact ⟨(e₁.prod e₂).transHomeomorph (ContinuousLinearEquiv.ofFinrankEq (𝕜 := ℝ)
      (E := (Fin d → ℝ) × (Fin 2 → ℝ)) (F := Fin (d + 2) → ℝ) (by simp)).toHomeomorph, ⟨he₁, he₂⟩⟩
  let c : C(T, I × I) := circleFold.prodMap circleFold
  let O : Set T := c ⁻¹' {z : I × I | (z.1 : ℝ) ≠ 1 / 2 ∨ (z.2 : ℝ) ≠ 1 / 2}
  have hO : IsOpen O :=
    ((isOpen_ne_fun (by fun_prop) continuous_const).union
      (isOpen_ne_fun (by fun_prop) continuous_const)).preimage c.continuous
  let K : Set T := (fun z : I × I => (((z.1 : ℝ) : AddCircle (2 : ℝ)),
    ((z.2 : ℝ) : AddCircle (2 : ℝ)))) '' unitSquareRim
  have hbd : IsClosed unitSquareRim :=
    (isClosed_eq continuous_fst continuous_const).union
      ((isClosed_eq continuous_fst continuous_const).union
        ((isClosed_eq continuous_snd continuous_const).union
          (isClosed_eq continuous_snd continuous_const)))
  have hcoe : Continuous fun z : I × I => (((z.1 : ℝ) : AddCircle (2 : ℝ)),
      ((z.2 : ℝ) : AddCircle (2 : ℝ))) :=
    ((AddCircle.continuous_mk' 2).comp (continuous_subtype_val.comp continuous_fst)).prodMk
      ((AddCircle.continuous_mk' 2).comp (continuous_subtype_val.comp continuous_snd))
  have hcc : ∀ z : I × I, c (((z.1 : ℝ) : AddCircle (2 : ℝ)), ((z.2 : ℝ) : AddCircle (2 : ℝ))) =
      z := fun z => Prod.ext (circleFold_coe z.1) (circleFold_coe z.2)
  have hKO : K ⊆ O := by
    rintro _ ⟨z, hz, rfl⟩
    change ((c _).1 : ℝ) ≠ 1 / 2 ∨ ((c _).2 : ℝ) ≠ 1 / 2
    rw [hcc]
    rcases hz with h | h | h | h <;> simp [h]
  let f₀ : P × T → Y := fun w => F₀ (w.1, squareProj (c w.2))
  have hf₀ : ContinuousOn f₀ (p' ⁻¹' (univ ×ˢ O)) := by
    refine hF₀.comp (continuousOn_fst.prodMk (continuousOn_squareProj.comp
      (c.continuous.comp continuous_snd).continuousOn fun w hw => hw.2)) fun w hw => ?_
    exact ⟨mem_univ _, squareProj_mem hw.2⟩
  obtain ⟨f, hf, hfK⟩ := exists_continuousMap_smul_eqOn hp' hMT hπ
    (isCompact_univ.prod (hbd.isCompact.image hcoe)) (isOpen_univ.prod hO)
    (prod_mono subset_rfl hKO) hf₀ fun w hw g => hg g w.1 _ (squareProj_mem hw.2)
  refine ⟨⟨fun w => f (w.1, (((w.2.1 : ℝ) : AddCircle (2 : ℝ)),
      ((w.2.2 : ℝ) : AddCircle (2 : ℝ)))), f.continuous.comp
        (continuous_fst.prodMk (hcoe.comp continuous_snd))⟩,
    fun g q z => hf g (q, _), fun q z hz => ?_⟩
  refine (hfK ⟨mem_univ _, z, hz, rfl⟩).trans ?_
  change F₀ (q, squareProj (c _)) = _
  rw [hcc, squareProj_of_mem hz]

end FusionFieldTheory
