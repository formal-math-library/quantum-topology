/-
The trisection diagram of genus three with three parallel curves at each hole.
-/
import Canon.Lemmas.HandleCalculus.DiagramModels.StabilisingPairs
import Canon.Lemmas.HandleCalculus.DiagramModels.ChordDoubles
import Canon.Lemmas.Trisection.DiagramCurves

/-!
# The diagram of three parallel curves at each of three holes

The doubles of three parallel chords at each hole of the standard surface of genus three, one of
each colour, form a trisection diagram with parameters `(3; 3, 3, 3)`: for two colours the curves
bound discs in both halves of the boundary of the model with three handles.  It differs from the
stabilising diagram in that no curve crosses another.

## Main results

* `HandleCalculus.DiagramModels.parallelBlockDiagram`: the diagram.
* `HandleCalculus.DiagramModels.disjoint_parallelBlockCurve`: two curves of it never meet.
* `HandleCalculus.DiagramModels.exists_parallelBand`: at each hole two of its curves bound an
  annulus away from the other holes.
-/

open Set Metric Function Topology Surface.StandardModel
open Manifold3 (smoothHandlebody)
open Surface (holeRadius standard)
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.DiagramModels

/-- The parameter of the chord of colour `c`: one of `-1`, `0`, `1`. -/
def parallelParam (c : Fin 3) : ℝ := (c : ℕ) - 1

theorem injective_parallelParam : Injective parallelParam := fun c c' h => by
  simpa [parallelParam, Fin.val_inj] using h

theorem parallelParam_mem (c : Fin 3) : parallelParam c ∈ Icc (-1 : ℝ) 1 := by
  fin_cases c <;> norm_num [parallelParam]

/-- The curve of colour `c` at the hole `b`: the double of a chord. -/
def parallelBlockCurve (c b : Fin 3) : C(Circle, standard 3) := chordLoop b (parallelParam c)

/-- Two different curves never meet. -/
theorem disjoint_parallelBlockCurve {c c' b b' : Fin 3} (h : c ≠ c' ∨ b ≠ b') :
    Disjoint (range (parallelBlockCurve c b)) (range (parallelBlockCurve c' b')) := by
  rw [disjoint_left]
  rintro _ ⟨u, rfl⟩ ⟨v, hv⟩
  have hb : b = b' := eq_of_abs_sub_le (x := chordX b (parallelParam c)) (abs_chordX_sub_le b _) (by
    have e := congrArg (fun p : standard 3 => (p : EuclideanSpace ℝ (Fin 3)) 0) hv
    simp only [parallelBlockCurve, chordLoop, chordParam, ContinuousMap.coe_mk,
      PiLp.toLp_apply, Matrix.cons_val_zero] at e
    rw [← e]
    exact abs_chordX_sub_le b' _)
  subst hb
  exact h.elim (· (injective_parallelParam ((chordLoop_eq_iff b).1 hv).1.symm)) (· rfl)

/-- Every curve is smoothly embedded. -/
theorem isSmoothEmbedding_parallelBlockCurve (c b : Fin 3) :
    Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ (parallelBlockCurve c b) := by
  have hsm := contMDiff_chordLoop b (parallelParam c)
  refine Manifold.isSmoothEmbedding_of_injective_mfderiv (by simp) hsm
    (fun u v h => ((chordLoop_eq_iff b).1 h).2) fun z => ?_
  obtain ⟨s, rfl⟩ := Circle.exp_surjective z
  refine Manifold.injective_mfderiv_of_comp_circleExp (hsm.mdifferentiableAt (by simp)) fun h0 => ?_
  obtain ⟨v, hv, hv0, -⟩ := exists_hasDerivAt_chordLoop b (parallelParam c) s
  refine hv0 (hv.unique ?_)
  have := hasDerivAt_val_comp hsm s
  rw [show Trisection.velocity (chordLoop b (parallelParam c)) s = 0 from
    DFunLike.congr_fun (F := ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2)) h0 (1 : ℝ)] at this
  simpa using this

/-- The double of a chord bounds a disc in each half of the boundary of the model. -/
theorem boundsDiscIn_half {g : ℕ} {s : ℝ} (hs : s ^ 2 = 1) {k : Fin g} {d : ℝ}
    (hd : |d| < holeRadius g) :
    BoundsDiscIn (Model.half g s) (Model.half g (-s)) (toModel g '' riseCircle g k d) := by
  obtain ⟨F, hF, hFs, hFt, hFb⟩ := exists_disc (i := k) hd hs
  refine ⟨F, hF, hFs, hFt, ?_⟩
  have hr : range (holeChordCurve (i := k) hd) = riseCircle g k d := by
    refine Subtype.val_injective.image_injective ?_
    rw [image_riseCircle hd, ← range_comp]
    rfl
  rw [← hr, ← range_comp]
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨⟨z, mem_sphere_zero_iff_norm.2 hz⟩, (hFb z _ rfl).symm⟩
  · rintro ⟨u, rfl⟩
    exact ⟨⟨u, mem_closedBall_zero_iff.2 (Circle.norm_coe u).le⟩, Circle.norm_coe u, hFb _ u rfl⟩

/-- Two colours form a Heegaard diagram of the boundary of the model with three handles. -/
theorem exists_isHeegaardDiagram_parallelBlock (c : Fin 3) :
    ∃ (j : carrier 3 → frontier (Trisection.model 3))
      (H₁ H₂ : Set (frontier (Trisection.model 3))),
      IsEmbedding j ∧ range j = H₁ ∩ H₂ ∧
        Manifold3.IsHeegaardDiagram 3 H₁ H₂ (fun i => j ∘ parallelBlockCurve c i)
          (fun i => j ∘ parallelBlockCurve (c + 1) i) := by
  set j := toModel 3
  have hj : IsEmbedding j := isEmbedding_toModel 3
  have hr : range j = Model.half 3 1 ∩ Model.half 3 (-1) := range_toModel 3
  let γ : Fin 3 → Fin 3 → Circle → carrier 3 := fun c i => parallelBlockCurve c i
  have hγ : ∀ c i, range (γ c i) = riseCircle 3 i (chordOffset (parallelParam c)) := fun c i =>
    range_chordLoop i _
  have hrc : ∀ c i, range (j ∘ γ c i) = j '' riseCircle 3 i (chordOffset (parallelParam c)) :=
    fun c i => (range_comp j _).trans (congrArg (j '' ·) (hγ c i))
  have hemb : ∀ c i, IsEmbedding (j ∘ γ c i) := fun c i =>
    hj.comp (isSmoothEmbedding_parallelBlockCurve c i).isEmbedding
  have hsub : ∀ δ : Circle → carrier 3,
      range (j ∘ δ) ⊆ Model.half 3 1 ∩ Model.half 3 (-1) := fun δ =>
    hr ▸ range_comp_subset_range _ _
  have hdisj : ∀ c, Pairwise fun i i' =>
      Disjoint (range (j ∘ γ c i)) (range (j ∘ γ c i')) := fun c i i' hne => by
    show Disjoint (range (j ∘ γ c i)) (range (j ∘ γ c i'))
    rw [range_comp j, range_comp j, disjoint_image_iff hj.injective]
    exact disjoint_parallelBlockCurve (.inr hne)
  have hconn : ∀ c, IsConnected ((Model.half 3 1 ∩ Model.half 3 (-1)) \
      ⋃ i, range (j ∘ γ c i)) := fun c => by
    have h := isConnected_compl_of_image_eq_riseCircle (g := 3)
      (δ := fun _ => chordOffset (parallelParam c)) (fun _ => abs_chordOffset_lt _)
      (Homeomorph.refl _) (C := fun i => range (γ c i)) fun i => (image_id _).trans (hγ c i)
    have h' := h.image j hj.continuous.continuousOn
    rwa [compl_eq_univ_sdiff, image_sdiff hj.injective, image_univ, image_iUnion, hr,
      iUnion_congr fun i => (range_comp j (γ c i)).symm] at h'
  exact ⟨j, Model.half 3 1, Model.half 3 (-1), hj, hr,
    { isHeegaardSplitting := (Model.isHeegaardSplitting_halves 3).1
      lower_isEmbedding := hemb c
      upper_isEmbedding := hemb (c + 1)
      lower_subset := fun i => hsub _
      upper_subset := fun i => hsub _
      lower_disjoint := hdisj c
      upper_disjoint := hdisj (c + 1)
      lower_bounds := fun i =>
        (boundsDiscIn_half (one_pow 2) (abs_chordOffset_lt _)).exists_param (hemb c i) (hrc c i)
      upper_bounds := fun i => by
        have h := boundsDiscIn_half (s := -1) (k := i) (by norm_num)
          (abs_chordOffset_lt (parallelParam (c + 1)))
        rw [neg_neg] at h
        exact h.exists_param (hemb _ i) (hrc _ i)
      lower_connected := hconn c
      upper_connected := hconn (c + 1) }⟩

/-- The diagram of three parallel curves at each of three holes. -/
def parallelBlockDiagram : Trisection.Diagram :=
  .ofCurves { carrier := standard 3, orientation := Surface.standardOrientation 3 }
    (k := fun _ => 3) (γ := fun c i => parallelBlockCurve c i)
    { isSmoothEmbedding := isSmoothEmbedding_parallelBlockCurve
      transverse := fun _ _ h _ _ _ _ he =>
        (disjoint_left.1 (disjoint_parallelBlockCurve (.inl h)) (mem_range_self _)
          ⟨_, he.symm⟩).elim
      noTriple := fun _ _ _ =>
        (disjoint_parallelBlockCurve (c := 0) (c' := 2) (.inl (by decide))).mono_left
          inter_subset_left
      heegaard := exists_isHeegaardDiagram_parallelBlock }

/-- At each hole the curves of two colours bound an annulus away from the other holes. -/
theorem exists_parallelBand (b : Fin 3) :
    ∃ A : Circle × ℝ → standard 3,
      IsLocalDiffeomorphOn ((𝓡 1).prod 𝓘(ℝ)) (𝓡 2) ∞ A (univ ×ˢ Icc (0 : ℝ) 1) ∧
      InjOn A (univ ×ˢ Icc (0 : ℝ) 1) ∧
      range (fun u => A (u, 0)) = range (parallelBlockCurve (b + 1) b) ∧
      range (fun u => A (u, 1)) = range (parallelBlockCurve (b + 2) b) ∧
      ∀ b' c, b' ≠ b →
        Disjoint (A '' (univ ×ˢ Icc (0 : ℝ) 1)) (range (parallelBlockCurve c b')) := by
  set t := parallelParam (b + 1) with ht
  set t' := parallelParam (b + 2) with ht'
  have hne : t' - t ≠ 0 := sub_ne_zero.2 (injective_parallelParam.ne (by omega))
  let φ : ℝ ≃ₘ⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ :=
    { toFun := fun s => (t + (t' - t) * s + 1) / 2
      invFun := fun x => (2 * x - 1 - t) / (t' - t)
      left_inv := fun s => by field_simp; ring
      right_inv := fun x => by field_simp; ring
      contMDiff_toFun :=
        (by fun_prop : ContDiff ℝ ∞ fun s : ℝ => (t + (t' - t) * s + 1) / 2).contMDiff
      contMDiff_invFun :=
        (by fun_prop : ContDiff ℝ ∞ fun x : ℝ => (2 * x - 1 - t) / (t' - t)).contMDiff }
  let Φ := (Diffeomorph.refl (𝓡 1) Circle ∞).prodCongr φ
  have hA : ∀ p, chordBand b (Φ p) = chordLoop b (t + (t' - t) * p.2) p.1 := fun p => by
    show chordLoop b (2 * ((t + (t' - t) * p.2 + 1) / 2) - 1) p.1 = _
    ring_nf
  have hΦ : ∀ p ∈ (univ : Set Circle) ×ˢ Icc (0 : ℝ) 1, Φ p ∈ univ ×ˢ Icc (0 : ℝ) 1 := by
    rintro ⟨u, s⟩ ⟨-, hs0, hs1⟩
    have h := parallelParam_mem (b + 1)
    have h' := parallelParam_mem (b + 2)
    rw [← ht, mem_Icc] at h
    rw [← ht', mem_Icc] at h'
    refine ⟨mem_univ _, ?_⟩
    show (t + (t' - t) * s + 1) / 2 ∈ Icc (0 : ℝ) 1
    exact ⟨by nlinarith, by nlinarith⟩
  refine ⟨chordBand b ∘ Φ, fun p => ?_, (injective_chordBand b).injOn.comp Φ.injective.injOn hΦ,
    ?_, ?_, fun b' c hb => disjoint_left.2 ?_⟩
  · exact IsLocalDiffeomorphAt.comp (𝓡 2) (standard 3) (Φ.isLocalDiffeomorph p.1)
      (isLocalDiffeomorph_chordBand b (Φ p.1))
  · simp only [comp_apply, hA, mul_zero, add_zero]
    rfl
  · simp only [comp_apply, hA, mul_one, add_sub_cancel]
    rfl
  · rintro _ ⟨p, -, rfl⟩ ⟨v, hv⟩
    simp only [comp_apply, hA, parallelBlockCurve] at hv
    refine hb (eq_of_abs_sub_le (x := chordX b' (parallelParam c)) (abs_chordX_sub_le b' _) ?_)
    have e := congrArg (fun q : standard 3 => (q : EuclideanSpace ℝ (Fin 3)) 0) hv
    simp only [chordLoop, chordParam, ContinuousMap.coe_mk, PiLp.toLp_apply,
      Matrix.cons_val_zero] at e
    rw [e]
    exact abs_chordX_sub_le b _

end HandleCalculus.DiagramModels

end
