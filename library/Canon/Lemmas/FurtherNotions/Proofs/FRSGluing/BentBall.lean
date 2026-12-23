/-
The ball with one outward arc and the ball with two bands on one coupon.
-/
import Canon.DefectTQFT.Proofs.FRS.Factorisation.ArcBall.Unique
import Canon.Lemmas.FurtherNotions.Proofs.FRSGluing.BallCoupons
import Canon.Lemmas.FurtherNotions.Proofs.FRSGluing.BallRibbons
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.LocalReplacement
import Canon.FurtherNotions.SurfaceGluing.ForkBalls

/-!
# Bending an arc in a ball

A ball has an arc that runs outwards from a coupon in both directions.  In a theory of a modular
category it has the same map as the ball with two bands on the top base of one coupon, coloured by
the coevaluation followed by the first coupon.

## Main results

* `FurtherNotions.SurfaceGluing.map_outwardBall`: the two maps.
-/

open CategoryTheory MonoidalCategory BordismB DGGPR RibbonGraphB Set Filter
open DefectTQFT DefectTQFT.ArcBall DefectTQFT.FRS DefectTQFT.RT DefectTQFT.RoundSphere
open FurtherTheory.FRSGluing
open DGGPR.Spanning (column columnSlab columnSlab_subset_column)
open scoped Manifold ContDiff Topology Real

noncomputable section

universe v u

namespace FurtherNotions.SurfaceGluing

section

variable (M : CGP.UnitBall.Model)

/-! ### Moving the ball -/

/-- The ball, read in space, is round. -/
theorem range_ballPoint : range (ballPoint M) = roundBall := by
  have h := range_arcPoint M
  ext p
  constructor
  · rintro ⟨x, rfl⟩
    exact (h.subset ⟨x, rfl⟩).2
  · intro hp
    obtain ⟨x, hx⟩ := h.superset (show ((0 : Fin 1), p) ∈ univ ×ˢ _ from ⟨trivial, hp⟩)
    exact ⟨x, congrArg Prod.snd hx⟩

/-- A diffeomorphism of space which is the identity near the unit sphere moves the ball. -/
theorem exists_ballMove {Φ : (ℝ × ℝ × ℝ) ≃ₘ⟮𝓘(ℝ, ℝ × ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ × ℝ)⟯ (ℝ × ℝ × ℝ)}
    (hor : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).Preserves
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation) Φ)
    (hout : ∀ p, (19 / 20) ^ 2 ≤ p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 → Φ p = p) :
    ∃ ψ : M.W.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ M.W.carrier, CGP.IsBordismEquiv M.W M.W ψ ∧
      ∀ x, ballPoint M (ψ x) = Φ (ballPoint M x) := by
  have hs := contMDiff_ballPoint M
  obtain ⟨ψ, hψ⟩ := Manifold.exists_diffeomorph_comp_eq hs (ballPoint_injective M)
    (mfderiv_ballPoint_injective M) hs (ballPoint_injective M) (mfderiv_ballPoint_injective M) Φ
    (by rw [range_ballPoint, image_roundBall fun p hp => hout p (le_trans (by norm_num) hp)])
  refine ⟨ψ, ⟨fun z => ?_, ⟨1, one_pos, fun p => isEmptyElim p.2⟩, 1 / 20, by norm_num,
    fun p hp => ballPoint_injective M ((hψ _).trans (hout _ ?_))⟩, hψ⟩
  · refine (M.W.orientation.preservesAt_or_neg M.W.orientation
      (ψ.mfderivToContinuousLinearEquiv (by simp) z).bijective).resolve_right fun hneg => ?_
    have hp : M.W.orientation.PreservesAt
        (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation) (ballPoint M ∘ ψ) z := by
      rw [show ballPoint M ∘ ψ = Φ ∘ ballPoint M from funext hψ]
      exact (hor _).comp (preserves_ballPoint M z) (Φ.mdifferentiable (by simp) _)
        (hs.mdifferentiableAt (by simp))
    exact hp.not_neg ((Manifold.Orientation.preservesAt_neg_neg_iff.2
      (preserves_ballPoint M (ψ z))).comp hneg (hs.mdifferentiableAt (by simp))
        (ψ.mdifferentiable (by simp) z))
  · have h1 := M.ι_outCollar p.1 (by linarith) p.2
    have h2 : (p.2.1 0) ^ 2 + (p.2.1 1) ^ 2 + (p.2.1 2) ^ 2 = 1 :=
      DefectTQFT.RoundSheets.sqLength_spacePoint p.2
    have h3 : (19 / 20) ^ 2 ≤ (1 - p.1.1 0) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) (by linarith) 2
    rw [ballPoint, h1, ArcBall.rotation_apply]
    refine h3.trans_eq ?_
    linear_combination -(1 - p.1.1 0) ^ 2 * h2

variable {M} {C : Type u} [Category.{v} C]

/-- Ribbons of a moved ball, read in space. -/
theorem map_fst_eq {Φ : (ℝ × ℝ × ℝ) ≃ₘ⟮𝓘(ℝ, ℝ × ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ × ℝ)⟯ (ℝ × ℝ × ℝ)}
    {ψ : M.W.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ M.W.carrier}
    (hψ : ∀ x, ballPoint M (ψ x) = Φ (ballPoint M x)) {G : BordismFigure C M.W.carrier}
    {F : Figure C} (hG : G.1 = reading M ⁻¹' F.1) :
    (G.map ψ).1 = reading M ⁻¹' (F.map Φ).1 := by
  have hs := contMDiff_ballPoint M
  have hchain : ∀ x (v : TangentSpace (𝓡∂ (2 + 1)) x),
      (mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) (ballPoint M) (ψ x)
        (mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ψ x v) : ℝ × ℝ × ℝ) =
      fderiv ℝ Φ (ballPoint M x)
        (mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) (ballPoint M) x v : ℝ × ℝ × ℝ) := fun x v => by
    refine (mfderiv_comp_apply x (hs.mdifferentiableAt (by simp)) (ψ.mdifferentiable (by simp) x)
      v).symm.trans ?_
    rw [show ballPoint M ∘ ψ = Φ ∘ ballPoint M from funext hψ]
    refine (mfderiv_comp_apply x (Φ.mdifferentiable (by simp) _) (hs.mdifferentiableAt (by simp))
      v).trans ?_
    rw [mfderiv_eq_fderiv]
    rfl
  have hd : ∀ p, Function.Injective (fderiv ℝ Φ p) := fun p => by
    rw [← mfderiv_eq_fderiv]
    exact (Φ.mfderivToContinuousLinearEquiv (by simp) p).injective
  ext ⟨x, τ, n, X⟩
  constructor
  · rintro ⟨z, hz, e⟩
    rw [← e]
    rw [hG] at hz
    exact ⟨reading M z, hz, Prod.ext (hψ _).symm (Prod.ext (hchain _ _).symm
      (Prod.ext (hchain _ _).symm rfl))⟩
  · rintro ⟨⟨p, τ₀, n₀, Y⟩, hz, e⟩
    obtain ⟨x, rfl⟩ := ψ.surjective x
    obtain ⟨τ, rfl⟩ := (ψ.mfderivToContinuousLinearEquiv (by simp) x).surjective τ
    obtain ⟨n, rfl⟩ := (ψ.mfderivToContinuousLinearEquiv (by simp) x).surjective n
    refine ⟨⟨x, τ, n, X⟩, ?_, rfl⟩
    rw [hG]
    have e1 : p = ballPoint M x := Φ.injective ((congrArg Prod.fst e).trans (hψ x))
    subst e1
    have e2 := hd _ ((congrArg (fun z => z.2.1) e).trans (hchain x τ))
    have e3 := hd _ ((congrArg (fun z => z.2.2.1) e).trans (hchain x n))
    have e4 : Y = X := congrArg (fun z => z.2.2.2) e
    subst e2 e3 e4
    exact hz

/-- The bands of both balls run along the axis. -/
theorem ribbons_eq {S : Set (Σ x : M.W.carrier, TangentSpace (𝓡∂ (2 + 1)) x ×
      TangentSpace (𝓡∂ (2 + 1)) x × C)} {c : Bool → C}
    (hS : S = {z | ∃ b : Bool, ∃ r ∈ Ico (1 / 4 : ℝ) 1, ∃ a > (0 : ℝ), ∃ d > (0 : ℝ), ∃ x : ℝ,
      ballPoint M z.1 = (0, 0, side b * r) ∧ z.2.2.2 = c b ∧
        mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) (ballPoint M) z.1 z.2.1 =
          ((0 : ℝ), (0 : ℝ), a * side b) ∧
        mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) (ballPoint M) z.1 z.2.2.1 = ((0 : ℝ), d, x)}) :
    S = reading M ⁻¹' (⨆ b, flatRibbon (Ico (1 / 4) 1) (ray b) (c b)).1 :=
  hS.trans (Set.ext fun z => (mem_rays (z := reading M z)).symm)

/-- The bands outside the column. -/
def outerRibbons (M : CGP.UnitBall.Model) (U U' : C) : BordismFigure C M.W.carrier :=
  (reading M ⁻¹' (⨆ b : Bool, flatRibbon (Ico (13 / 32) 1) (ray b) (if b then U' else U)).1, ∅)

theorem outerRibbons_notMem {U U' : C} {z} (hz : z ∈ (outerRibbons M U U').1) :
    z.1 ∉ columnChart M '' columnSlab := by
  rintro ⟨p, hp, h⟩
  obtain ⟨b, r, hr, -, -, -, -, -, h1, -⟩ := mem_rays.1 hz
  have h2 := congrArg sqLength ((ballPoint_columnChart M (columnSlab_subset_column hp)).symm.trans
    ((congrArg (ballPoint M) h).trans h1))
  have h3 : sqLength (columnTurn p) = columnRadius p.2.2 ^ 2 := by
    refine Eq.trans ?_ (sqLength_sweep (columnPoint p))
    simp only [columnTurn, sqLength, ArcBall.rotation_apply]
    ring
  have h4 : sqLength (0, 0, side b * r) = r ^ 2 := by cases b <;> simp [sqLength, side]
  have h5 : columnRadius p.2.2 < r := by
    have := hr.1
    have := hp.2.2
    simp only [columnRadius]
    linarith
  have h6 : 0 ≤ columnRadius p.2.2 := by
    have := hp.2.1
    simp only [columnRadius]
    linarith
  exact (pow_lt_pow_left₀ h5 h6 two_ne_zero).ne (h3.symm.trans (h2.trans h4))

variable [MonoidalCategory C] [RightRigidCategory C]

/-- The ball with two bands on one coupon shows the wide coupon in the column. -/
theorem figure_forkInBall {U U' : C} (e : 𝟙_ C ⟶ U ⊗ U') :
    (forkInBall M ![U', U] e).figure = outerRibbons M U U' ⊔
      Figure.image (𝓡∂ (2 + 1)) (columnChart M)
        (drawingColumn Boundary.empty (feetEnds U U') (prongDrawing e).figure) := by
  have h0 : (forkInBall M ![U', U] e).figure.1 = _ :=
    ribbons_eq (ribbons_forkInBall M (fun b => if b then U' else U) e)
  refine Prod.ext (h0.trans ?_) ?_
  · rw [Prod.fst_sup, image_columnChart_fst M fun z hz => columnSlab_subset_column
      (drawingColumn_mem_columnSlab hz),
      prong_ribbons]
    have hI : Ico (1 / 4 : ℝ) 1 = Ico (13 / 32) 1 ∪ Ico (1 / 4) (13 / 32) := by
      rw [union_comm, Ico_union_Ico_eq_Ico (by norm_num) (by norm_num)]
    rw [hI, rays_union]
    rfl
  · refine (coupon_forkInBall M ![U', U] e).trans ?_
    rw [Prod.snd_sup, image_columnChart_snd M fun w hw => drawingColumn_coupon_mem_column _ hw]
    ext w
    constructor
    · rintro ⟨h1, h2⟩
      exact Or.inr ⟨_, ⟨(0 : Fin 1), rfl⟩, h1, (prong_coupon e).symm ▸ h2⟩
    · rintro (h | ⟨_, ⟨c, rfl⟩, h1, h2⟩)
      · exact h.elim
      · obtain rfl : c = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
        exact ⟨h1, prong_coupon e ▸ h2⟩

/-- The ball with an arc that runs outwards shows the cup with a coupon on its leg in the column,
after the axis is bent. -/
theorem figure_outwardInBall {U U' : C} (h : (U'ᘁ : C) ⟶ U) :
    ∃ ψ : M.W.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ M.W.carrier, CGP.IsBordismEquiv M.W M.W ψ ∧
      (outwardInBall M ![U', U] h).figure.map ψ = outerRibbons M U U' ⊔
        Figure.image (𝓡∂ (2 + 1)) (columnChart M)
          (drawingColumn Boundary.empty (feetEnds U U') (hookDrawing h).figure) := by
  obtain ⟨Φ, hor, hout, hb, hc⟩ := exists_bending
  obtain ⟨ψ, hψ, hΦ⟩ := exists_ballMove M hor hout
  have h1 : (outwardInBall M ![U', U] h).figure.1 = _ :=
    ribbons_eq (ribbons_outwardInBall M (fun b => if b then U' else U) h)
  refine ⟨ψ, hψ, Prod.ext ((map_fst_eq hΦ h1).trans ?_) ?_⟩
  · rw [Prod.fst_sup, image_columnChart_fst M fun z hz => columnSlab_subset_column
      (drawingColumn_mem_columnSlab hz),
      ← hook_ribbons h (Φ.contDiff.differentiable (by simp)) hb]
    rfl
  · rw [Prod.snd_sup, image_columnChart_snd M fun w hw => drawingColumn_coupon_mem_column _ hw]
    have h0 := coupon_outwardInBall M ![U', U] h
    ext w
    constructor
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨h1, h2⟩ := h0.subset hw
      refine Or.inr ⟨_, ⟨(0 : Fin 1), rfl⟩, h1, (hook_coupon h hc).trans ?_⟩
      have h3 := h2.comp_left Φ
      rwa [show Φ ∘ ballPoint M ∘ w.1 = ballPoint M ∘ ψ ∘ w.1 from
        funext fun q => (hΦ _).symm] at h3
    · rintro (h' | ⟨_, ⟨c, rfl⟩, h1, h2⟩)
      · exact h'.elim
      · obtain rfl : c = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
        obtain ⟨ρ, hρ, h3⟩ := (hook_coupon h hc).symm.trans h2
        refine ⟨(ψ.symm ∘ w.1, w.2), h0.superset ⟨h1, ρ, fun q => Φ.injective ?_, h3⟩,
          Prod.ext (funext fun q => ψ.apply_symm_apply _) rfl⟩
        exact (hΦ _).symm.trans ((congrArg (ballPoint M) (ψ.apply_symm_apply _)).trans (hρ q))

/-- The coupons of a drawing by rectangles are upright. -/
theorem isUpright_plaque {A A' : Boundary C} {D : Diagram A A'}
    {u w : Fin D.graph.ribbons → ℝ → ℝ} {box : Fin D.graph.coupons → GridBox}
    (hD : D.IsGridDrawing u w box) (c : Fin D.graph.coupons) (q : ℝ × ℝ) (_ : q ∈ unitSquare) :
    (D.plaque c q).1 = 1 / 2 ∧ ∃ s : ℝ, 0 < s ∧ fderiv ℝ (D.plaque c) q (0, 1) = (0, 0, s) := by
  refine ⟨congrArg Prod.fst (hD.plaque_eq c q), (box c).height / 40,
    div_pos (hD.box_pos c).2 (by norm_num), ?_⟩
  have h1 : HasFDerivAt (fun q : ℝ × ℝ => ((box c).left + (box c).width * q.1) / 40)
      ((40 : ℝ)⁻¹ • (box c).width • ContinuousLinearMap.fst ℝ ℝ ℝ) q :=
    ((hasFDerivAt_fst.const_mul _).const_add _).mul_const _
  have h2 : HasFDerivAt (fun q : ℝ × ℝ => ((box c).bottom + (box c).height * q.2) / 40)
      ((40 : ℝ)⁻¹ • (box c).height • ContinuousLinearMap.snd ℝ ℝ ℝ) q :=
    ((hasFDerivAt_snd.const_mul _).const_add _).mul_const _
  rw [show D.plaque c = fun q => (1 / 2, ((box c).left + (box c).width * q.1) / 40,
    ((box c).bottom + (box c).height * q.2) / 40) from funext (hD.plaque_eq c),
    ((hasFDerivAt_const (1 / 2 : ℝ) q).prodMk (h1.prodMk h2)).fderiv]
  simp [div_eq_inv_mul]

end

/-- **The two maps.**  The ball with an arc that runs outwards from the coupon `h` has the map of
the ball with two bands on one coupon, coloured by the coevaluation followed by `h`. -/
theorem map_outwardBall {k : Type v} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    [BraidedCategory C] [RigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {D : k} (Z : RTTheory k θ D)
    (hθ : TensorCat.IsModular k θ) (hD : D ^ 2 = TensorCat.premodularDim k θ)
    (M : CGP.UnitBall.Model) {U U' : C} (h : (U'ᘁ : C) ⟶ U) :
    Z.map (outwardBall M h) =
      Z.map (forkBall M (ModifiedTrace.twistedCoevaluation θ U' ≫ h ▷ U')) := by
  obtain ⟨ψ, hψ, hfig⟩ := figure_outwardInBall (M := M) h
  have key := FieldTheoryResults.Orbifold.Local.smul_map_eq_smul_map Z isCentred_empty
    (isCentred_feetEnds U U') hθ hD (c₀ := 1) (c₁ := 1) (n := 0)
    (isUpright_plaque (hookDrawing_isGridDrawing h))
    (isUpright_plaque (prongDrawing_isGridDrawing _))
    (congrArg _ (presentedVal_hookDrawing hθ.1.2 h)) (W₀ := outwardBall M h) (W₁ := forkBall M _)
    (isSpaceChart_columnChart M) (fun _ hp => columnPoint_mem hp)
    (fun _ hz => outerRibbons_notMem hz) (fun _ hw => hw.elim) ⟨ψ, hψ, rfl, hfig⟩
    ⟨Diffeomorph.refl _ _ _, CGP.isBordismEquiv_refl M.W, rfl,
      (BordismFigure.map_id_eq _).trans (figure_forkInBall _)⟩
  simpa using key

end FurtherNotions.SurfaceGluing

end
