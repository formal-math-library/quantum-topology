/-
Inserting a birth of indices one and two into walls in a chart is a stabilisation.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Birth.Defs
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.LocalModels.BirthBox
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.LocalModels.Block
import Canon.Lemmas.Manifold.SphereBall

/-!
# The stabilisation at a birth

Let the walls be, in the chart of a birth of indices one and two, `a H ± b (y₃ - ε)` and
`2 b (y₃ - ε)`, once with `H` the regular model and once with `H` the model with the pair.  For
small `ε` and then small `b` the second system of pieces is a stabilisation of the first.

## Main results

* `HandleCalculus.IsBirth.exists_stabilisation`: the stabilisation.
-/

noncomputable section

open Set Filter Function Metric Canon HandleCalculus.SphereExample
open scoped Manifold ContDiff Topology

namespace HandleCalculus

open _root_.HandleCalculus.BirthModel Trisect

namespace Trisect

/-- For small slopes the birth is still a trisection of genus one on the sphere. -/
theorem exists_birth_block_small : ∃ e₁ : ℝ, 0 < e₁ ∧ e₁ ≤ 1 / 2 ∧ ∃ b₁ : ℝ, 0 < b₁ ∧
    ∀ ε ∈ Ioc 0 e₁, ∀ b ∈ Ioc 0 b₁, (modelWalls b (birthDefect ε)).IsRegular ∧
      IsTrisection 1 (Pi.single 0 1) (sphereWalls b (birthDefect ε)).piece := by
  obtain ⟨e₀, he₀, hblock⟩ := exists_birth_block
  obtain ⟨b₁, hb₁, hreg⟩ := exists_isRegular_birthDefect
  refine ⟨min (min e₀ (1 / 2)) (b₁ / 3), lt_min (lt_min he₀ (by norm_num)) (by positivity),
    (min_le_left _ _).trans (min_le_right _ _), b₁, hb₁, fun ε hε b hb => ?_⟩
  obtain ⟨hε0, hε'⟩ := hε
  rw [le_min_iff, le_min_iff] at hε'
  obtain ⟨⟨hεe, hε2⟩, hε3⟩ := hε'
  have hεI : ε ∈ Icc (0 : ℝ) b₁ := ⟨hε0.le, by linarith⟩
  set β : ℝ → ℝ := fun u => b + Real.smoothTransition u * (b₁ - b)
  have hβ : ∀ u, β u ∈ Ioc 0 b₁ := fun u => by
    have h0 := Real.smoothTransition.nonneg u
    have h1 := Real.smoothTransition.le_one u
    have hd := sub_nonneg.2 hb.2
    exact ⟨add_pos_of_pos_of_nonneg hb.1 (mul_nonneg h0 hd),
      by show b + _ ≤ _; nlinarith⟩
  have hcar := isCarried_sphereWalls (b := β) (D := fun _ => birthDefect ε)
    (contDiff_const.add (Real.smoothTransition.contDiff.mul contDiff_const))
    ((contDiff_birthDefect_const ε).comp contDiff_snd)
    (R := 50000) (fun _ x hx => birthDefect_eq_zero (abs_le.2 ⟨by linarith, by linarith⟩) hx)
    (fun u _ => (hβ u).1) (fun u _ => hreg ε hεI _ (hβ u)) (Manifold.sphereOrientation 4)
  simp only [β, Real.smoothTransition.zero, Real.smoothTransition.one, zero_mul, add_zero, one_mul,
    add_sub_cancel] at hcar
  exact ⟨hreg ε hεI b hb,
    hcar.symm.isTrisection (hblock ε ⟨hε0, hεe⟩ b₁ (by linarith)).2⟩

/-- The walls at a birth multiplied by a positive number are the model walls. -/
theorem preimage_birth_piece {M : Type*} {Φ : EuclideanSpace ℝ (Fin 4) → M} {W : WallTriple M}
    {β : ℝ} {D : EuclideanSpace ℝ (Fin 4) → ℝ}
    (h : ∀ x, ∃ t : ℝ, 0 < t ∧ W.left (Φ x) = t * (modelWalls β D).left x ∧
      W.right (Φ x) = t * (modelWalls β D).right x ∧ W.top (Φ x) = t * (modelWalls β D).top x)
    (c : Fin 3) : Φ ⁻¹' W.piece c = (modelWalls β D).piece c := by
  ext x
  obtain ⟨t, ht, e₁, e₂, e₃⟩ := h x
  fin_cases c <;>
    simp [WallTriple.piece, e₁, e₂, e₃, mul_nonneg_iff_of_pos_left ht,
      mul_nonpos_iff_pos_imp_nonpos, ht, ht.le]

end Trisect

namespace IsBirth

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] [IsManifold (𝓡 4) ∞ M]
  {o : Manifold.Orientation (𝓡 4) M} {f g : M → ℝ} {a c : ℝ}
  {ψ : OpenPartialHomeomorph M (BirthModel.Space 3)}

/-- **A birth of indices one and two is a stabilisation.**  For small `ε` and then small `b`,
walls which in the chart are `a flat ± b (y₃ - ε)` and `2 b (y₃ - ε)` on the box give a
stabilisation when the model with the pair takes the place of the regular one. -/
theorem exists_stabilisation (hb : IsBirth (n := 3) f g 1 a c ψ) :
    ∃ e₁ > (0 : ℝ), ∀ ε ∈ Ioc 0 e₁, ∃ b₁ > (0 : ℝ), ∀ b ∈ Ioc 0 b₁, ∀ W V : WallTriple M,
      (∀ x ∈ ψ.source, |ψ x 0| ≤ 68 → transSq (ψ x) ≤ 93 ^ 2 →
        W.left x = a * flat (morseSign 1) (ψ x) + b * (ψ x 3 - ε) ∧
        W.right x = a * flat (morseSign 1) (ψ x) - b * (ψ x 3 - ε) ∧
        W.top x = 2 * b * (ψ x 3 - ε)) →
      (∀ x ∈ ψ.source, |ψ x 0| ≤ 68 → transSq (ψ x) ≤ 93 ^ 2 →
        V.left x = a * height (morseSign 1) 0 (ψ x) + b * (ψ x 3 - ε) ∧
        V.right x = a * height (morseSign 1) 0 (ψ x) - b * (ψ x 3 - ε) ∧
        V.top x = 2 * b * (ψ x 3 - ε)) →
      (∀ x ∉ ψ.symm '' closedBall 0 46,
        V.left x = W.left x ∧ V.right x = W.right x ∧ V.top x = W.top x) →
      IsStabilisation o W.piece V.piece := by
  obtain ⟨e₁, he₁, he₁', β₁, hβ₁, hsmall⟩ := exists_birth_block_small
  refine ⟨e₁, he₁, fun ε hε => ⟨a * β₁, mul_pos hb.scale_pos hβ₁, fun b hb' W V hW hV heq => ?_⟩⟩
  have ha := hb.scale_pos
  have hε2 : ε ∈ Icc (0 : ℝ) (1 / 2) := ⟨hε.1.le, hε.2.trans he₁'⟩
  set β := b / a
  have hab : a * β = b := mul_div_cancel₀ b ha.ne'
  have hβ : β ∈ Ioc 0 β₁ := ⟨div_pos hb'.1 ha, (div_le_iff₀ ha).2 (by linarith [hb'.2])⟩
  obtain ⟨hreg, htri⟩ := hsmall ε hε β hβ
  -- the chart: all of four-space shrunk into the box
  set Φ : EuclideanSpace ℝ (Fin 4) → M := fun x => ψ.symm (birthPoint ε (birthShrink x))
  have hmem : ∀ x, birthPoint ε (birthShrink x) ∈ ψ.target := fun x =>
    hb.closedBall_subset (birthPoint_birthShrink_mem hε2 x).2.2
  have hΦψ : ∀ x, ψ (Φ x) = birthPoint ε (birthShrink x) := fun x => ψ.right_inv (hmem x)
  have hΦi : Injective Φ := fun x y h => injective_birthShrink
    ((birthCoords ε).injective (by
      show birthPoint ε (birthShrink x) = birthPoint ε (birthShrink y)
      rw [← hΦψ, h, hΦψ]))
  have hΦd : IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ Φ := fun x =>
    ((isLocalDiffeomorph_birthShrink x).comp _ _
      ((birthCoords ε).isLocalDiffeomorph _)).comp _ _
      (Manifold.isLocalDiffeomorphAt_chart_symm hb.mem_atlas (hmem x))
  have hΦe : Topology.IsOpenEmbedding Φ :=
    hΦd.isLocalHomeomorph.isOpenEmbedding_of_injective hΦi
  have hbox : ∀ x, Φ x ∈ ψ.source ∧ |ψ (Φ x) 0| ≤ 68 ∧ transSq (ψ (Φ x)) ≤ 93 ^ 2 := fun x => by
    obtain ⟨h0, hq, -⟩ := birthPoint_birthShrink_mem hε2 x
    exact ⟨ψ.map_target (hmem x), by rwa [hΦψ], by rwa [hΦψ]⟩
  have hval : ∀ z, flat (morseSign 1) (birthPoint ε z) = z 2 ∧
      height (morseSign 1) 0 (birthPoint ε z) = z 2 + birthDefect ε z ∧
      birthPoint ε z 3 - ε = z 3 := fun z => by
    refine ⟨flat_birthPoint ε z, by rw [birthDefect]; ring, ?_⟩
    simpa [sub_eq_iff_eq_add] using birthPoint_apply_succ ε z 2
  have hTW : ∀ d, Φ ⁻¹' W.piece d = (modelWalls β fun _ => 0).piece d :=
    preimage_birth_piece fun x => by
      obtain ⟨hs, h0, hq⟩ := hbox x
      obtain ⟨e₁, e₂, e₃⟩ := hW _ hs h0 hq
      obtain ⟨t, ht, hx⟩ := exists_birthShrink_factor x
      obtain ⟨f₁, -, f₃⟩ := hval (birthShrink x)
      rw [hΦψ, f₁, f₃, hx] at e₁ e₂
      rw [hΦψ, f₃, hx] at e₃
      refine ⟨a * t, mul_pos ha ht, ?_, ?_, ?_⟩ <;>
        simp only [e₁, e₂, e₃, modelWalls, pairWalls, PiLp.smul_apply, smul_eq_mul] <;>
        rw [← hab] <;> ring
  have hTV : ∀ d, Φ ⁻¹' V.piece d = (modelWalls β (birthDefect ε)).piece d :=
    preimage_birth_piece fun x => by
      obtain ⟨hs, h0, hq⟩ := hbox x
      obtain ⟨e₁, e₂, e₃⟩ := hV _ hs h0 hq
      obtain ⟨-, f₂, f₃⟩ := hval (birthShrink x)
      rw [hΦψ, f₂, f₃] at e₁ e₂
      rw [hΦψ, f₃] at e₃
      rcases eq_or_ne (birthDefect ε x) 0 with hD | hD
      · obtain ⟨t, ht, hx⟩ := exists_birthShrink_factor x
        rw [birthDefect_birthShrink hε2, hD, hx] at e₁ e₂
        rw [hx] at e₃
        refine ⟨a * t, mul_pos ha ht, ?_, ?_, ?_⟩ <;>
          simp only [e₁, e₂, e₃, hD, modelWalls, pairWalls, PiLp.smul_apply, smul_eq_mul] <;>
          rw [← hab] <;> ring
      · rw [birthShrink_eq_of_birthDefect hε2 (.inl hD)] at e₁ e₂ e₃
        refine ⟨a, ha, ?_, ?_, ?_⟩ <;>
          simp only [e₁, e₂, e₃, modelWalls, pairWalls] <;>
          rw [← hab] <;> ring
  have hstab := isStabilisation_localReplace_modelWalls (o := o) hβ.1
    (contDiff_birthDefect_const ε)
    (fun x hx => birthDefect_eq_zero (abs_le.2 ⟨by linarith [hε2.1], by linarith [hε2.2]⟩) hx)
    (birthDefect_reflect ε) hreg htri (T := W.piece) hΦe hΦd hTW
  convert hstab using 1
  funext d
  ext p
  by_cases hp : p ∈ range Φ
  · obtain ⟨x, rfl⟩ := hp
    rw [apply_mem_localReplace_iff hΦi, ← hTV d]
    rfl
  rw [mem_localReplace_iff_of_notMem hp]
  -- off the shrunk space the change vanishes
  obtain ⟨e₁, e₂, e₃⟩ : V.left p = W.left p ∧ V.right p = W.right p ∧ V.top p = W.top p := by
    by_cases hpK : p ∈ ψ.symm '' closedBall 0 46
    swap
    · exact heq p hpK
    obtain ⟨y, hy, rfl⟩ := hpK
    rw [mem_closedBall_zero_iff] at hy
    have hyt : y ∈ ψ.target := hb.closedBall_subset (mem_closedBall_zero_iff.2 (by linarith))
    have hy2 := norm_sq_eq y
    have hy46 : ‖y‖ ^ 2 ≤ 46 ^ 2 := pow_le_pow_left₀ (norm_nonneg y) hy 2
    have h0 : |ψ (ψ.symm y) 0| ≤ 68 := by
      rw [ψ.right_inv hyt]
      exact abs_le_of_sq_le_sq (by nlinarith [transSq_nonneg y]) (by norm_num)
    have hq : transSq (ψ (ψ.symm y)) ≤ 93 ^ 2 := by
      rw [ψ.right_inv hyt]; nlinarith [sq_nonneg (y 0)]
    obtain ⟨w₁, w₂, w₃⟩ := hW _ (ψ.map_target hyt) h0 hq
    obtain ⟨v₁, v₂, v₃⟩ := hV _ (ψ.map_target hyt) h0 hq
    set z := birthParam ε y with hz
    have hD : birthDefect ε z = 0 := by
      by_contra hD
      refine hp ⟨z, ?_⟩
      show ψ.symm (birthPoint ε (birthShrink z)) = _
      rw [birthShrink_eq (norm_birthScale_le hε2 hD), hz, birthPoint_birthParam]
    have e : height (morseSign 1) 0 y = flat (morseSign 1) y := by
      obtain ⟨f₁, f₂, -⟩ := hval z
      rw [hz, birthPoint_birthParam, ← hz] at f₁ f₂
      rw [f₂, f₁, hD, add_zero]
    rw [ψ.right_inv hyt] at w₁ w₂ w₃ v₁ v₂ v₃
    exact ⟨by rw [v₁, w₁, e], by rw [v₂, w₂, e], by rw [v₃, w₃]⟩
  fin_cases d <;> simp [WallTriple.piece, e₁, e₂, e₃]

end IsBirth

end HandleCalculus

end
