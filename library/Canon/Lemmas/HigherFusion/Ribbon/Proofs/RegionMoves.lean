import Canon.HigherFusion.Ribbon.Proofs.CellMoves
import Canon.Lemmas.HigherFusion.Ribbon.Regions.Composition

/-!
# Moves of the coordinates as framed maps of regions

A move of the coordinates that carries one region to another is a framed map: its derivative is
diagonal and positive, and the powers `1 - t` of the derivative frame it.  Mutually inverse moves
give mutually inverse framed maps.

## Main definitions

* `HigherFusion.Region.IsMove φ R K`: the move `φ` carries `R` to `K`.
* `HigherFusion.Region.Map.move`: its framed map.
-/

open Set
open scoped ContDiff Matrix

open HigherBord TangleGeneral.Generation

noncomputable section

namespace HigherFusion.Region

open ParameterSpace (simplex)

variable {q : ℕ} {R K : Region (simplex q)} {φ : BoxMove 3 q}

/-- The move `φ` of the coordinates carries the region `R` to the region `K`. -/
structure IsMove (φ : BoxMove 3 q) (R K : Region (simplex q)) : Prop where
  mem_space : ∀ x, movedSpacePoint φ x ∈ K.space ↔ x ∈ R.space
  wall : ∀ x ∈ R.wall, movedSpacePoint φ x ∈ K.wall
  box : ∀ x ∈ R.box, movedSpacePoint φ x ∈ K.box

/-- The powers of the derivative of a move. -/
def moveFrame (φ : BoxMove 3 q) (x : SpacePoint q) (t : unitInterval) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal fun i => deriv (φ.toFun i x.2) (x.1 i) ^ (1 - (t : ℝ))

/-- A move of the coordinates is a framed map. -/
theorem IsMove.isFramedMap (h : IsMove φ R K) : IsFramedMap R K R.space
    (R.space.indicator fun x => (movedSpacePoint φ x).1) (R.space.indicator (moveFrame φ)) := by
  have hψ : ∀ x ∈ R.space, R.space.indicator (fun x => (movedSpacePoint φ x).1) x =
      (movedSpacePoint φ x).1 := fun x hx => indicator_of_mem hx _
  have hF : ∀ x ∈ R.space, R.space.indicator (moveFrame φ) x = moveFrame φ x := fun x hx =>
    indicator_of_mem hx _
  have h0 : ∀ x, moveFrame φ x 0 = Matrix.diagonal fun i => deriv (φ.toFun i x.2) (x.1 i) :=
    fun x => by simp [moveFrame]
  have hpos : ∀ (x : SpacePoint q) i, deriv (φ.toFun i x.2) (x.1 i) ≠ 0 := fun x i =>
    (φ.deriv_pos i _ _).ne'
  have hv : ∀ x ∈ R.space, ∀ v i, (R.space.indicator (moveFrame φ) x 0 *ᵥ v) i =
      deriv (φ.toFun i x.2) (x.1 i) * v i := fun x hx v i => by
    rw [hF x hx, h0, Matrix.mulVec_diagonal]
  have hw : ∀ (x : SpacePoint q) (w : Fin 3 → ℝ) i, deriv (φ.toFun i x.2) (x.1 i) *
      (w i / deriv (φ.toFun i x.2) (x.1 i)) = w i := fun x w i => mul_div_cancel₀ _ (hpos x i)
  constructor
  case exists_isOpen => exact ⟨univ, isOpen_univ, (univ_inter _).symm⟩
  case eq_zero => exact fun x hx => ⟨indicator_of_notMem hx _, indicator_of_notMem hx _⟩
  case mapsTo => exact fun x hx => by rw [hψ x hx]; exact (h.mem_space x).2 hx
  case contDiffOn =>
    choose G hG hGφ using φ.smooth
    refine (contDiff_pi.2 fun i => (hG i).comp
      (((contDiff_retractToSimplex q).comp contDiff_snd).prodMk
        ((contDiff_apply ℝ ℝ i).comp contDiff_fst))).contDiffOn.congr fun v hv => ?_
    exact (hψ _ hv).trans (funext fun i => (hGφ i (retractToSimplex v.2) (v.1 i)).symm)
  case continuousOn =>
    refine (Continuous.matrix_diagonal (continuous_pi fun i => ?_)).continuousOn.congr
      fun z hz => congrFun (hF z.1 hz.1) z.2
    exact ((φ.continuous_deriv i).comp ((continuous_snd.comp continuous_fst).prodMk
      ((continuous_apply i).comp (continuous_fst.comp continuous_fst)))).rpow
        (continuous_const.sub (continuous_subtype_val.comp continuous_snd))
          fun z => Or.inl (hpos z.1 i)
  case hasFDerivWithinAt =>
    intro x hx
    have hd : HasFDerivAt (fun y : Fin 3 → ℝ => (movedSpacePoint φ (y, x.2)).1)
        (ContinuousLinearMap.pi fun i =>
          deriv (φ.toFun i x.2) (x.1 i) • (ContinuousLinearMap.proj i)) x.1 :=
      hasFDerivAt_pi.2 fun i =>
        ((φ.hasDerivAt i x.2 (x.1 i)).comp_hasFDerivAt x.1
          (hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 3 => ℝ) i x.1) :)
    refine (hd.hasFDerivWithinAt.congr_fderiv ?_).congr (fun y hy => hψ (y, x.2) hy) (hψ x hx)
    rw [hF x hx, h0]
    ext v i
    simp [Matrix.mulVec_diagonal]
  case det_pos =>
    intro x hx t _
    rw [hF x hx, moveFrame, Matrix.det_diagonal]
    exact Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (φ.deriv_pos i _ _) _
  case frame_one => exact fun x hx => by simp [hF x hx, moveFrame]
  case submersion =>
    exact fun x hx w => ⟨fun i => w i / deriv (φ.toFun i x.2) (x.1 i),
      (hv x hx _ 0).trans (hw x w 0), (hv x hx _ 1).trans (hw x w 1)⟩
  case singular =>
    intro x hx hd
    rw [hF x hx, h0, Matrix.det_diagonal] at hd
    exact absurd hd (Finset.prod_pos fun i _ => φ.deriv_pos i _ _).ne'
  case cut =>
    refine fun x hx hxR => ⟨by rw [hψ x hx]; exact h.wall x hxR, fun v h2 => ?_, fun w =>
      ⟨fun i => ![w 0, w 1, 0] i / deriv (φ.toFun i x.2) (x.1 i), by simp,
        (hv x hx _ 0).trans (hw x _ 0), (hv x hx _ 1).trans (hw x _ 1)⟩⟩
    rw [hv x hx, h2, mul_zero]
  case bounded =>
    refine fun L hL hLc => ⟨movedSpacePoint φ '' L, ?_, hLc.image (continuous_movedSpacePoint φ),
      fun x hx hxL => ?_⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact h.box x (hL hx)
    · rw [hψ x hx]
      exact mem_image_of_mem _ hxL
  case proper =>
    intro L _ hLc W hW hWc
    refine (congrArg IsCompact (Set.ext fun x => ?_)).mp
      (hLc.inter_right (hWc.isClosed.preimage (continuous_movedSpacePoint φ)))
    refine ⟨fun hx => ?_, fun hx => ⟨hx.2.1, ?_⟩⟩
    · have hxR := (h.mem_space x).1 (hW hx.2)
      exact ⟨hxR, hx.1, by rw [hψ x hxR]; exact hx.2⟩
    · have h' := hx.2.2
      rw [hψ x hx.1] at h'
      exact h'

/-- The framed map of a move of the coordinates. -/
def Map.move (h : IsMove φ R K) : Map R K := ⟨_, _, _, h.isFramedMap⟩

/-- The values of the framed map of a move. -/
theorem Map.move_ψ (h : IsMove φ R K) {x : SpacePoint q} (hx : x ∈ R.space) :
    (Map.move h).ψ x = (movedSpacePoint φ x).1 :=
  indicator_of_mem hx fun x => (movedSpacePoint φ x).1

/-- The frames of the framed map of a move. -/
theorem Map.move_frame (h : IsMove φ R K) {x : SpacePoint q} (hx : x ∈ R.space) :
    (Map.move h).frame x = moveFrame φ x :=
  indicator_of_mem hx (moveFrame φ)

/-- A move followed by its inverse is the identity. -/
theorem Map.move_comp {ψ : BoxMove 3 q} (h : IsMove φ R K) (h' : IsMove ψ K R)
    (hψφ : ∀ i s t, ψ.toFun i s (φ.toFun i s t) = t) : (move h).comp (move h') = id R := by
  have hto : ∀ x ∈ R.space, (move h).toTarget x = movedSpacePoint φ x := fun x hx =>
    Prod.ext (move_ψ h hx) rfl
  have hK : ∀ x ∈ R.space, movedSpacePoint φ x ∈ K.space := fun x => (h.mem_space x).2
  have hmem : ∀ x ∈ R.space, x ∈ compSet (move h) (move h') := fun x hx =>
    ⟨hx, (congrArg (· ∈ K.space) (hto x hx)).mpr (hK x hx)⟩
  have hderiv : ∀ i s t, deriv (ψ.toFun i s) (φ.toFun i s t) * deriv (φ.toFun i s) t = 1 :=
    fun i s t => ((ψ.hasDerivAt i s _).comp t (φ.hasDerivAt i s t)).unique
      ((hasDerivAt_id t).congr_of_eventuallyEq (Filter.Eventually.of_forall (hψφ i s)))
  refine ext_of_mem (Set.ext fun x => ⟨fun hx => hx.1, hmem x⟩) (fun x hx => ?_) fun x hx t => ?_
  all_goals replace hx := hx.1
  · rw [comp_ψ _ _ (hmem x hx), id_ψ hx, hto x hx, move_ψ h' (hK x hx)]
    exact funext fun i => hψφ i x.2 (x.1 i)
  · rw [comp_frame _ _ (hmem x hx), id_frame hx, hto x hx, move_frame h' (hK x hx), move_frame h hx,
      moveFrame, moveFrame, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext i
    rw [← Real.mul_rpow (ψ.deriv_pos i _ _).le (φ.deriv_pos i _ _).le]
    exact (congrArg (· ^ _) (hderiv i x.2 (x.1 i))).trans (Real.one_rpow _)

end HigherFusion.Region

end
