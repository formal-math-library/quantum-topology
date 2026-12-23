import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Cancel.Proofs.Pieces
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Cancel.Proofs.Trace.Flow

/-!
# The linear charts of the field of a composite

Where the field of the double of a gluing is that of a piece, a linear chart of the band gives one
at index one, and the coordinates of a trace give one at index two.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.exists_isLinearChart_image`: the chart at
  index one;
* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.exists_isLinearChart_coord`: the chart at
  index two. -/

noncomputable section

open Set Filter Function Canon Canon.MorseDynamics BordismB

open scoped Manifold ContDiff Topology

namespace FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

open _root_.FloerTheory.NegativeDefinite

open FurtherProofs.DInvariant

variable {P Q : Type} [TopologicalSpace P] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) P]
  [IsManifold (𝓡 4) ∞ P] [TopologicalSpace Q] [T2Space Q]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) Q] [IsManifold (𝓡 4) ∞ Q]
  {X : P → EuclideanSpace ℝ (Fin 4)} {Y : Q → EuclideanSpace ℝ (Fin 4)} {a : P → Q}

omit [IsManifold (𝓡 4) ∞ P] in
/-- A linear chart is carried by a map which carries the field. -/
theorem exists_isLinearChart_image {p : P} {i : ℕ}
    {χ : OpenPartialHomeomorph P (EuclideanSpace ℝ (Fin 4))} (hχ : IsLinearChart X p i χ)
    {R : ℝ} (hR : 0 < R) {O : Set P}
    (hbox : openBox R ⊆ χ.target ∩ χ.symm ⁻¹' O)
    (hal : ∀ z ∈ O, IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ a z) (hai : InjOn a O)
    (hY : ∀ z ∈ O, Y (a z) = differential (𝓡 4) (𝓡 4) a z (X z)) :
    ∃ χ' : OpenPartialHomeomorph Q (EuclideanSpace ℝ (Fin 4)), IsLinearChart Y (a p) i χ' ∧
      χ'.target = openBox R ∧ ∀ y, χ'.symm y = a (χ.symm y) := by
  have hp : χ.symm 0 = p := by rw [← hχ.map_center, χ.left_inv hχ.mem_source]
  have hl : ∀ y ∈ openBox R, IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ χ.symm y := fun y hy =>
    isLocalDiffeomorphAt_symm_of_mem_maximalAtlas hχ.mem_atlas (hbox hy).1
  obtain ⟨χ', h1, h2, h3⟩ := exists_isLinearChart_of_param (X := Y) (i := i)
    (Θ := fun y => a (χ.symm y)) isOpen_openBox (fun l => by simpa using hR)
    (fun y hy => (hl y hy).comp _ _ (hal _ (hbox hy).2))
    (fun y hy y' hy' h => χ.symm.injOn (hbox hy).1 (hbox hy').1
      (hai (hbox hy).2 (hbox hy').2 h)) fun y hy => by
    have hx : χ.symm y ∈ χ.source := χ.map_target (hbox hy).1
    have hr : differential (𝓡 4) (𝓡 4) χ (χ.symm y) (X (χ.symm y)) = rateMap i y := by
      refine PiLp.ext fun l => ?_
      rw [hχ.differential_apply _ hx l, χ.right_inv (hbox hy).1]
      rfl
    have hs := mfderiv_symm_differential hχ.mem_atlas hx (X (χ.symm y))
    rw [hr, χ.right_inv (hbox hy).1] at hs
    rw [hY _ (hbox hy).2]
    refine Eq.symm ((DFunLike.congr_fun (mfderiv_comp y
      ((hal _ (hbox hy).2).mdifferentiableAt (by simp))
      ((hl y hy).mdifferentiableAt (by simp))) _).trans ?_)
    exact congrArg (differential (𝓡 4) (𝓡 4) a (χ.symm y)) hs
  exact ⟨χ', hp ▸ h1, h2, h3⟩

variable {A B : BordismB.ClosedOrientedManifold 3} {V : BordismB A B}
  {FV : BordismB.AdaptedMorseFunction V} {δ : ℝ} {Z : V.carrier → EuclideanSpace ℝ (Fin 4)}
  {L : ℝ × A.carrier → V.carrier} {e : ℂ × ℂ → V.carrier} {r : ℝ}
  {τ : Circle × ℂ → A.carrier} {ξ : A.carrier → B.carrier} {κ : V.carrier → Q}

/-- The coordinates of a trace are carried to a linear chart of index two. -/
theorem exists_isLinearChart_coord (hT : Trace.IsTraceFlow τ ξ V FV δ Z L e r) {r₂ : ℝ}
    (hr₂ : 0 < r₂) (hr : r₂ ≤ r)
    (hκl : ∀ u ∈ Metric.ball (0 : ℂ × ℂ) r₂,
      IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡 4) ∞ κ (e u))
    (hκi : Injective κ)
    (hY : ∀ u ∈ Metric.ball (0 : ℂ × ℂ) r₂,
      Y (κ (e u)) = differential (𝓡∂ 4) (𝓡 4) κ (e u) (Z (e u))) :
    ∃ χ : OpenPartialHomeomorph Q (EuclideanSpace ℝ (Fin 4)), IsLinearChart Y (κ (e 0)) 2 χ ∧
      coordBox (r₂ / 4) ⊆ χ.target ∧ ∀ y, χ.symm y = κ (e (Kirby.toR4.symm y)) := by
  set U : Set (EuclideanSpace ℝ (Fin 4)) := Kirby.toR4.symm ⁻¹' Metric.ball 0 r₂
  have hsub := Metric.ball_subset_ball (x := (0 : ℂ × ℂ)) hr
  have hΦ : ∀ y : EuclideanSpace ℝ (Fin 4),
      IsLocalDiffeomorphAt (𝓡 4) 𝓘(ℝ, ℂ × ℂ) ∞ Kirby.toR4.symm y := fun y =>
    Kirby.toR4.symm.toDiffeomorph.isLocalDiffeomorph y
  obtain ⟨χ, h1, h2, h3⟩ := exists_isLinearChart_of_param (X := Y) (i := 2)
    (Θ := fun y => κ (e (Kirby.toR4.symm y))) (U := U)
    (Metric.isOpen_ball.preimage Kirby.toR4.symm.continuous) (by simp [U, hr₂])
    (fun y hy => ((hΦ y).comp _ _ (hT.isLocalDiffeomorphAt_coord _ (hsub hy))).comp _ _ (hκl _ hy))
    (fun y hy y' hy' h => Kirby.toR4.symm.injective
      (hT.injOn_coord (hsub hy) (hsub hy') (hκi h))) fun y hy => by
    rw [hY _ hy, hT.field_coord _ (hsub hy)]
    have hel := hT.isLocalDiffeomorphAt_coord _ (hsub hy)
    have hd1 : MDifferentiableAt (𝓡 4) (𝓡∂ 4) (fun y => e (Kirby.toR4.symm y)) y :=
      (hel.mdifferentiableAt (by simp)).comp y ((hΦ y).mdifferentiableAt (by simp))
    refine Eq.symm ((DFunLike.congr_fun (mfderiv_comp y ((hκl _ hy).mdifferentiableAt (by simp))
      hd1) _).trans (congrArg (differential (𝓡∂ 4) (𝓡 4) κ (e (Kirby.toR4.symm y))) ?_))
    refine (DFunLike.congr_fun (mfderiv_comp y (hel.mdifferentiableAt (by simp))
      ((hΦ y).mdifferentiableAt (by simp))) _).trans
      (congrArg (differential 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) e (Kirby.toR4.symm y)) ?_)
    show mfderiv (𝓡 4) 𝓘(ℝ, ℂ × ℂ) Kirby.toR4.symm y (rateMap 2 y) = _
    rw [mfderiv_eq_fderiv, Kirby.toR4.symm.fderiv]
    show Kirby.toR4.symm (rateMap 2 y) = _
    simp only [Kirby.toR4_symm_apply]
    refine Prod.ext (Complex.ext ?_ ?_) (Complex.ext ?_ ?_) <;> simp [rateMap, morseSign]
  refine ⟨χ, by simpa using h1, fun y hy => ?_, h3⟩
  rw [h2, mem_preimage, Kirby.toR4_symm_apply, mem_ball_zero_iff, Prod.norm_def, max_lt_iff]
  constructor <;>
    refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_ <;>
    dsimp only <;> linarith [hy 0, hy 1, hy 2, hy 3]

end FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

end
