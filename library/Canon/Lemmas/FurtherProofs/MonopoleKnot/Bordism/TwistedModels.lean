/-
Spin-c structures on a bordism which are changed by gauge transformations on the ends.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Bordism.LongComposite
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Bordism.Matrix
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Classes.Metrics
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Transport.Families

/-!
# Twisted models

A spin-c structure on a bordism which is that of given data on the ends is identified with another
such structure by an isomorphism which is a gauge transformation of the slice on each end.  The
equations without inner perturbations are carried along.

## Main definition

* `FurtherProofs.MonopoleKnot.Bordism.Model.Twist M P`: twists of the model `M` with the equations
  `P`.

## Main result

* `FurtherProofs.MonopoleKnot.Bordism.Model.exists_twist`: twists exist.
-/

open scoped Manifold ContDiff
open Set Manifold

noncomputable section

namespace FurtherProofs.MonopoleKnot.Bordism

open InstantonKnot

variable {m n : ℕ} {Y : Fin m → FramedSlice} {Y' : Fin n → FramedSlice} {X : Bordism Y Y'}
  {N : ∀ i, (Y i).FloerData} {N' : ∀ i, (Y' i).FloerData}

/-- The places on the ends are the same for all models. -/
theorem Model.ends_map_eq (M M' : X.Model N N') (k : Fin m ⊕ Fin n) (p : ℝ × (slices N N' k).Slice)
    (hp : 0 < (M.ends.toEnd k).sign * p.1) : M.ends.map k p = M'.ends.map k p := by
  rcases k with k | k
  · have hp : p.1 < 0 := neg_pos.1 (hp.trans_eq (neg_one_mul p.1))
    exact (M.map_incoming k p hp).trans (M'.map_incoming k p hp).symm
  · have hp : 0 < p.1 := hp.trans_eq (one_mul p.1)
    exact (M.map_outgoing k p hp).trans (M'.map_outgoing k p hp).symm

/-- A model whose spin-c structure is isomorphic to that of `M` by a gauge transformation of the
slice on each end, and equations which correspond to those of `P`. -/
structure Model.Twist (M : X.Model N N') (P : M.bundle.Family Unit) where
  /-- The other model. -/
  model : X.Model N N'
  /-- The isomorphism. -/
  transport : M.bundle.Transport model.bundle
  map_eq : transport.map = .refl X.Space
  /-- The gauge transformations of the slices. -/
  phase : ∀ k, (slices N N' k).Slice → Circle
  isFlat : transport.IsFlat M.ends model.ends phase
  exists_isIso : ∃ f, M.bundle.IsIso model.bundle (.refl X.Space) f ∧
    ∀ k t y, 1 ≤ (M.ends.toEnd k).sign * t → f (M.ends.map k (t, y)) = phase k y
  /-- The equations. -/
  family : model.bundle.Family Unit
  metric_eq_one : family.metric () = 1
  isOver : family.IsOver model.ends
  exists_endTerm (m : family.Index) : ∃ k, family.neckTerm m = model.ends.endTerm k
  carries : transport.Carries P family
  time_lt (r : ℝ) : 0 < r → (∀ x ∈ P.core, M.ends.time x < r) →
    ∀ x ∈ family.core, model.ends.time x < r

/-- **Isomorphic models are twists** if the isomorphism does not depend on the time on the ends. -/
theorem Model.exists_twist {M M' : X.Model N N'} {P : M.bundle.Family Unit} (hP : P.IsOver M.ends)
    (h1 : P.metric () = 1) (h2 : ∀ m, ∃ k, P.neckTerm m = M.ends.endTerm k) {f : X.Space → ℂ}
    (hf : M'.bundle.IsIso M.bundle (.refl X.Space) f) {v : ∀ i, (Y i).Slice → ℂ}
    {v' : ∀ i, (Y' i).Slice → ℂ} (hv : ∀ i t y, 2 ≤ t → f ((X.incoming i).map (-t, y)) = v i y)
    (hv' : ∀ i t y, 2 ≤ t → f ((X.outgoing i).map (t, y)) = v' i y) :
    ∃ t : M.Twist P, t.model = M' ∧ (∀ i y, (t.phase (.inl i) y : ℂ) = (v i y)⁻¹) ∧
      ∀ i y, (t.phase (.inr i) y : ℂ) = (v' i y)⁻¹ := by
  have hf0 (x : X.Space) : ‖(f x)⁻¹‖ = 1 := by rw [norm_inv, hf.norm_eq_one x (mem_univ x), inv_one]
  let c (x : X.Space) : Circle := ⟨(f x)⁻¹, mem_sphere_zero_iff_norm.2 (hf0 x)⟩
  obtain ⟨A, hA, hA1⟩ := exists_spinTurn (M := X.Space) (R := fun _ => 1) (fun _ => one_mem _)
    fun i j => measurable_const
  have h3 := isIdentification_stretch_regauge (S := M'.bundle) (G := 1) (A := A) isOpen_univ
    fun x _ => ⟨rfl, congrFun hA x, hA1 x rfl⟩
  rw [OpenPartialHomeomorph.ofSet_univ_eq_refl] at h3
  have h4 : M.bundle.IsIso ((M'.bundle.stretch 1).regauge A) (.refl X.Space) fun x => c x := by
    simpa using hf.symm.trans (SpincBundle.IsIso.of_isIdentification h3.1)
  have hi (i t) (y : (Y i).Slice) (ht : 1 ≤ -1 * t) : f (M.ends.map (.inl i) (t, y)) = v i y :=
    (congrArg f (M.map_incoming i (t, y) (by linarith : t < 0))).trans
      ((congrArg (fun s => f ((X.incoming i).map (s, y))) (by ring : t - 1 = -(1 - t))).trans
        (hv i _ y (by linarith)))
  have ho (i t) (y : (Y' i).Slice) (ht : 1 ≤ 1 * t) : f (M.ends.map (.inr i) (t, y)) = v' i y :=
    (congrArg f (M.map_outgoing i (t, y) (by linarith : 0 < t))).trans (hv' i _ y (by linarith))
  obtain ⟨F, hF, hG, hF'⟩ := h4.exists_isFlat (W' := M.ends) (W := M'.ends)
    (η := fun k y => c (M.ends.map k ((M.ends.toEnd k).sign, y)))
    (fun _ => Matrix.PosDef.one) rfl rfl (M.ends_map_eq M')
    (fun x _ => ⟨rfl, congrFun hA x, hA1 x rfl⟩) fun k t y ht => by
      refine Subtype.ext (congrArg (·⁻¹) ?_)
      rcases k with k | k
      exacts [(hi k t y ht).trans (hi k _ y (by norm_num)).symm,
        (ho k t y ht).trans (ho k _ y (by norm_num)).symm]
  obtain ⟨P', h5, h6, h7, h8⟩ := hF'.exists_carries hP h1 h2
  refine ⟨⟨M', F, hF, _, hF', ⟨_, hf.symm, ?_⟩, P', (h6.metric_eq ()).trans hG, h5, h7, h6, h8⟩,
    rfl, fun i y => congrArg (·⁻¹) (hi i _ y (by norm_num)),
    fun i y => congrArg (·⁻¹) (ho i _ y (by norm_num))⟩
  rintro (k | k) t y ht
  exacts [congrArg (·⁻¹) ((hi k t y ht).trans (hi k _ y (by norm_num)).symm),
    congrArg (·⁻¹) ((ho k t y ht).trans (ho k _ y (by norm_num)).symm)]

end FurtherProofs.MonopoleKnot.Bordism
