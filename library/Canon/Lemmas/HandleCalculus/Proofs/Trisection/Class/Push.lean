/-
Built pieces pushed by diffeomorphisms.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Stability.Transport
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.Class.Tubed
import Canon.Lemmas.Manifold.Orientation.DiffeomorphFamily

/-!
# Built pieces pushed by diffeomorphisms

A diffeomorphism carries corners, built pieces and pieces of tubes of a field to those of the image
field.  A flow map preserves every orientation, so it carries pieces of tubes to pieces of tubes
which are carried from the first.

## Main results

* `HandleCalculus.Trisect.IsBuilt.map`: the image of built pieces.
* `HandleCalculus.Trisect.IsTubedTriple.map`: the image of pieces of tubes.
* `HandleCalculus.Trisect.IsTubedTriple.exists_push`: the step by a flow map.
-/

noncomputable section

open Set Filter Function Canon HandleCalculus.Cerf
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Trisect

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] {X : M → EuclideanSpace ℝ (Fin 4)} {φ : ℝ → M → M}
  {A : Corner M} {T : Fin 3 → Set M} (ψ : M ≃ₘ⟮𝓡 4, 𝓡 4⟯ M)

omit [IsManifold (𝓡 4) ∞ M] in
/-- The pullback of a push forward of a function is the function. -/
theorem comp_symm_comp (u : M → ℝ) : (u ∘ ψ.symm) ∘ ψ = u :=
  funext fun x => by simp

omit [IsManifold (𝓡 4) ∞ M] in
/-- The rate of a pushed function along the image field. -/
theorem differential_comp_symm_fieldImage {u : M → ℝ} (hu : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ u) (y : M) :
    differential (𝓡 4) 𝓘(ℝ, ℝ) (u ∘ ψ.symm) y (fieldImage ψ X y) =
      differential (𝓡 4) 𝓘(ℝ, ℝ) u (ψ.symm y) (X (ψ.symm y)) := by
  rw [differential_fieldImage ψ (hu.comp ψ.symm.contMDiff), comp_symm_comp]

omit [IsManifold (𝓡 4) ∞ M] in
/-- A cut is pushed to a cut of the image field. -/
theorem isFlowCut_comp_symm {h : M → ℝ} (hh : IsFlowCut X h) :
    IsFlowCut (fieldImage ψ X) (h ∘ ψ.symm) :=
  ⟨hh.contMDiff.comp ψ.symm.contMDiff, fun y hy => by
    rw [differential_comp_symm_fieldImage ψ hh.contMDiff]
    exact hh.pos _ hy⟩

/-- A convergent flow is pushed to one of the image field. -/
theorem IsConvergentFlow.map (h : IsConvergentFlow X φ) :
    IsConvergentFlow (fieldImage ψ X) fun t y => ψ (φ t (ψ.symm y)) where
  contMDiff_field := contMDiff_fieldImage ψ h.contMDiff_field
  isFlow := h.isFlow.map ψ
  isLinearZero p hp := (h.isLinearZero _ ((fieldImage_eq_zero_iff ψ).1 hp)).imp fun _ hi =>
    (isLinearZero_fieldImage_iff ψ).2 hi
  exists_tendsto_atBot x := by
    obtain ⟨p, hp, hl⟩ := h.exists_tendsto_atBot (ψ.symm x)
    refine ⟨ψ p, (fieldImage_eq_zero_iff ψ).2 (by simpa using hp), (tendsto_conjugate_iff ψ).2 ?_⟩
    simpa using hl
  exists_tendsto_atTop x := by
    obtain ⟨p, hp, hl⟩ := h.exists_tendsto_atTop (ψ.symm x)
    refine ⟨ψ p, (fieldImage_eq_zero_iff ψ).2 (by simpa using hp), (tendsto_conjugate_iff ψ).2 ?_⟩
    simpa using hl

omit [IsManifold (𝓡 4) ∞ M] in
/-- Independence of differentials is kept when the functions are pushed. -/
theorem linearIndependent_comp_symm {u w : M → ℝ} (hu : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ u)
    (hw : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ w) {y : M}
    (hi : LinearIndependent ℝ ![differential (𝓡 4) 𝓘(ℝ, ℝ) u (ψ.symm y),
      differential (𝓡 4) 𝓘(ℝ, ℝ) w (ψ.symm y)]) :
    LinearIndependent ℝ ![differential (𝓡 4) 𝓘(ℝ, ℝ) (u ∘ ψ.symm) y,
      differential (𝓡 4) 𝓘(ℝ, ℝ) (w ∘ ψ.symm) y] := by
  rw [LinearIndependent.pair_iff] at hi ⊢
  intro a b hab
  refine hi a b (ContinuousLinearMap.ext fun v => ?_)
  have hcomp : ∀ {z : M → ℝ}, ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ z →
      differential (𝓡 4) 𝓘(ℝ, ℝ) (z ∘ ψ.symm) y
        (differential (𝓡 4) (𝓡 4) ψ (ψ.symm y) v) =
      differential (𝓡 4) 𝓘(ℝ, ℝ) z (ψ.symm y) v := fun {z} hz => by
    have e := differential_comp (g := z ∘ ψ.symm) (f := ψ)
      ((hz.comp ψ.symm.contMDiff).mdifferentiable (by simp) _)
      (ψ.mdifferentiable (by simp) (ψ.symm y))
    rw [comp_symm_comp, ψ.apply_symm_apply] at e
    exact (DFunLike.congr_fun e v).symm
  have := DFunLike.congr_fun hab (differential (𝓡 4) (𝓡 4) ψ (ψ.symm y) v)
  simpa only [add_apply, smul_apply, zero_apply, hcomp hu, hcomp hw] using this

/-- The corner pushed by a diffeomorphism. -/
def Corner.map (A : Corner M) : Corner M :=
  ⟨A.level ∘ ψ.symm, A.side ∘ ψ.symm, A.upper ∘ ψ.symm⟩

/-- The image of a corner is a corner of the image field. -/
theorem Corner.IsOf.map (hA : A.IsOf X φ) :
    (A.map ψ).IsOf (fieldImage ψ X) fun t y => ψ (φ t (ψ.symm y)) := by
  have hX := ((hA.flow ()).map ψ).contMDiff_field
  exact
    { flow := fun _ => (hA.flow ()).map ψ
      cut_level := isCutFamily_const hX (isFlowCut_comp_symm ψ (hA.cut_level.isFlowCut ()))
      rated_side := isRatedFamily_const hX ((hA.rated_side.contMDiff ()).comp ψ.symm.contMDiff)
      cut_top := isCutFamily_const hX (isFlowCut_comp_symm ψ (hA.cut_top.isFlowCut ()))
      level_neg_iff := fun _ q i hq => hA.level_neg_iff () _ i
        ((isLinearZero_fieldImage_iff ψ).1 hq)
      top_neg_iff := fun _ q i hq => hA.top_neg_iff () _ i ((isLinearZero_fieldImage_iff ψ).1 hq)
      indep := fun _ y hy hy' => linearIndependent_comp_symm ψ (hA.cut_level.contMDiff ())
        (hA.rated_side.contMDiff ()) (hA.indep () _ hy hy')
      top_pos := fun _ y hy hy' => hA.top_pos () _ hy hy' }

omit [IsManifold (𝓡 4) ∞ M] in
/-- The image of a thin scale is thin. -/
theorem IsThinScale.map {h ν v : M → ℝ} {δ : ℝ} (hs : IsThinScale X h ν v δ) :
    IsThinScale (fieldImage ψ X) (h ∘ ψ.symm) (ν ∘ ψ.symm) (v ∘ ψ.symm) δ where
  pos := hs.pos
  cut_left := isFlowCut_comp_symm ψ hs.cut_left
  left_neg_iff _ hx := hs.left_neg_iff _ ((fieldImage_eq_zero_iff ψ).1 hx)
  cut_double := isFlowCut_comp_symm ψ hs.cut_double
  double_neg_iff _ hx := hs.double_neg_iff _ ((fieldImage_eq_zero_iff ψ).1 hx)
  top_pos _ hx hx' := hs.top_pos _ hx hx'

/-- The image of a wall system is a wall system of the image field. -/
theorem IsWallSystem.map {W : WallTriple M} (hW : IsWallSystem X φ W) :
    IsWallSystem (fieldImage ψ X) (fun t y => ψ (φ t (ψ.symm y)))
      ⟨W.left ∘ ψ.symm, W.right ∘ ψ.symm, W.top ∘ ψ.symm⟩ where
  toIsConvergentFlow := hW.toIsConvergentFlow.map ψ
  cut_left := isFlowCut_comp_symm ψ hW.cut_left
  cut_right := isFlowCut_comp_symm ψ hW.cut_right
  cut_top := isFlowCut_comp_symm ψ hW.cut_top
  left_neg_iff _ _ hp := hW.left_neg_iff _ _ ((isLinearZero_fieldImage_iff ψ).1 hp)
  right_neg_iff _ _ hp := hW.right_neg_iff _ _ ((isLinearZero_fieldImage_iff ψ).1 hp)
  top_neg_iff _ _ hp := hW.top_neg_iff _ _ ((isLinearZero_fieldImage_iff ψ).1 hp)
  top_pos_of_neg _ hx hx' := hW.top_pos_of_neg _ hx hx'
  top_neg_of_pos _ hx hx' := hW.top_neg_of_pos _ hx hx'
  top_eq_near x hx hx' :=
    (ψ.symm.contMDiff.continuous.tendsto x).eventually (hW.top_eq_near _ hx hx')
  indep_left_right _ hx hx' := linearIndependent_comp_symm ψ hW.cut_left.contMDiff
    hW.cut_right.contMDiff (hW.indep_left_right _ hx hx')

omit [IsManifold (𝓡 4) ∞ M] in
/-- The pieces of pushed walls are the images of the pieces. -/
theorem image_piece (W : WallTriple M) (c : Fin 3) :
    ψ '' W.piece c =
      (WallTriple.mk (W.left ∘ ψ.symm) (W.right ∘ ψ.symm) (W.top ∘ ψ.symm)).piece c := by
  refine (ψ.toEquiv.image_eq_preimage_symm _).trans ?_
  fin_cases c <;> rfl

/-- The image of built pieces is built from the image corner. -/
theorem IsBuilt.map (hT : IsBuilt X φ A T) :
    IsBuilt (fieldImage ψ X) (fun t y => ψ (φ t (ψ.symm y))) (A.map ψ) fun c => ψ '' T c := by
  obtain ⟨hA, δ, η, hs, rfl⟩ := hT
  exact ⟨hA.map ψ, δ, η, ⟨hs.pos, hs.scale_pos, fun δ' h' => (hs.thin δ' h').map ψ,
    fun η' h' => (hs.walls η' h').map ψ⟩, funext fun c => image_piece ψ _ c⟩

/-- The image of pieces of tubes are pieces of the image tubes. -/
theorem IsTubedTriple.map {h : M → ℝ} {m : ℕ} {tube : Fin m → ℝ × ℂ → M}
    (hT : IsTubedTriple X φ h tube T) :
    IsTubedTriple (fieldImage ψ X) (fun t y => ψ (φ t (ψ.symm y))) (h ∘ ψ.symm)
      (fun i p => ψ (tube i p)) fun c => ψ '' T c := by
  obtain ⟨htwo, N, κ, S, g, U, ν, v, hN, hκ, hS, hSt, hg, hU, hb, hν⟩ := hT
  refine ⟨fun x ⟨hx, q, hq, hl⟩ => ?_, N, ψ ∘ κ, S, g, U, ν ∘ ψ.symm, v ∘ ψ.symm, hN,
    ⟨ψ.contMDiff.comp hκ.contMDiff, ψ.injective.comp hκ.injective, fun p => ?_, ?_⟩, hS,
    fun i p => congrArg ψ (hSt i p), hg, hU, hb.map ψ, fun p => by simpa using hν p⟩
  · obtain ⟨i, p, hp, he⟩ := mem_iUnion.1 (htwo ⟨hx, _, (isLinearZero_fieldImage_iff ψ).1 hq,
      (tendsto_conjugate_iff ψ).1 hl⟩)
    exact mem_iUnion.2 ⟨i, p, hp, by simp [he]⟩
  · rw [mfderiv_comp p (ψ.mdifferentiable (by simp) _)
      (hκ.contMDiff.mdifferentiableAt (by simp))]
    exact (ψ.mfderivToContinuousLinearEquiv (by simp) (κ p)).injective.comp
      (hκ.mfderiv_injective p)
  · rw [range_comp, hκ.range_eq]
    exact ψ.toEquiv.image_eq_preimage_symm {x | h x = 0}

variable {ψ}

/-- A flow map preserves every orientation. -/
theorem preserves_of_isFlowMap (hψ : IsFlowMap ψ) (o : Manifold.Orientation (𝓡 4) M) :
    o.Preserves o ψ := by
  obtain ⟨Φ, hΦ, -, hΦ0, e, -⟩ := hψ
  exact fun x => (o.preserves_of_diffeomorph_family Φ hΦ (Diffeomorph.ext hΦ0) 1
    x).congr_of_eventuallyEq (.of_eq e)

/-- **Pushed by a flow map, pieces of the tubes of a node are carried to those of the image
node.** -/
theorem IsTubedTriple.exists_push {N : Node M} (hN : IsFieldNode X φ N)
    (hT : IsTubedTriple X φ N.cut N.tube T) (hψ : IsFlowMap ψ)
    (o : Manifold.Orientation (𝓡 4) M) :
    ∃ φY NY, IsFieldNode (fieldImage ψ X) φY NY ∧
      ∃ TY, IsTubedTriple (fieldImage ψ X) φY NY.cut NY.tube TY ∧ IsCarried o T TY :=
  ⟨_, N.map ψ, hN.map ψ, _, hT.map ψ, ψ, preserves_of_isFlowMap hψ o, fun _ => rfl⟩

end HandleCalculus.Trisect

end
