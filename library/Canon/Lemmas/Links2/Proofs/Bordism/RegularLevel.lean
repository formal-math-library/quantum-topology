/-
Regular levels of functions on fillings: the notion of the proofs and the official one.
-/
import Canon.Lemmas.Links2.Proofs.VectorField.FlowSlice
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.Defs
import Canon.Published3.Manifold.OrientedLevelSet

/-!
# Regular levels of functions on fillings

In the proofs a closed oriented three-manifold is identified with a regular level of a function on
a four-manifold by an embedding, and a positive frame of the level followed by a direction in which
the function decreases is positive.  Officially a direction in which the function increases,
followed by a positive frame of the level, is positive.  These are the same orientations of the
level.  In the proofs the level lies in the interior; officially it may also be the boundary.

## Main results

* `Published2.Links.Bordism.isOrientedLevelSet_iff`: the two notions agree for smooth functions and
  levels in the interior.
-/

noncomputable section

open scoped Manifold ContDiff
open Module Set Canon
open Published2.Links.FlowSlice

namespace Published2.Links.Bordism

/-- The model vector space of the fillings. -/
private abbrev E₄ : Type := EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 1)

variable {M N : ClosedOrientedManifold 3} {W : Canon.Bordism M (ClosedOrientedManifold.empty 3)}
  {f : W.carrier → ℝ} {c : ℝ} {ι : N.carrier → W.carrier}

/-- A frame of the level followed by the negative of a vector is positive exactly when the vector
followed by the frame is. -/
private theorem isPositiveTangentFrame_snoc_iff
    (h : finrank ℝ (EuclideanSpace ℝ (Fin 3)) + 1 = finrank ℝ E₄) (x : N.carrier) (v : E₄)
    (u : Fin 3 → EuclideanSpace ℝ (Fin 3)) :
    IsPositiveTangentFrame W.orientation (Fin.snoc (fun i =>
        tangentMap (𝓡 3) (collarModel 3) ι (vec (𝓡 3) x (u i))) (vec (collarModel 3) (ι x) (-v))) ↔
      IsPositiveFrame (W.orientation.orient (ι x))
        (complete h (differential (𝓡 3) (collarModel 3) ι x).toLinearMap v fun i =>
          u (Fin.cast finrank_euclideanSpace_fin i)) := by
  have h4 : finrank ℝ E₄ = 4 := by simp
  have h1 : (Fin.snoc (fun i => tangentMap (𝓡 3) (collarModel 3) ι (vec (𝓡 3) x (u i)))
      (vec (collarModel 3) (ι x) (-v)) : Fin 4 → TangentBundle (collarModel 3) W.carrier) =
      fun i => vec (collarModel 3) (ι x) ((Fin.snoc (fun j =>
        differential (𝓡 3) (collarModel 3) ι x (u j)) (-v) : Fin 4 → E₄) i) :=
    (Fin.comp_snoc (vec (collarModel 3) (ι x)) _ _).symm
  rw [h1]
  exact (isPositiveTangentFrame_mk_iff (.ofOther W.orientation) h4 (ι x) _).trans
    (isPositiveFrame_snoc_neg_iff h _ _ finrank_euclideanSpace_fin h4 _ u)

/-- **The two notions of a regular level agree**, for every smooth function on a filling, every
value and every map of a closed three-manifold, with the same orientations.  The official notion
includes that the function is smooth, and the notion of the proofs that the level lies in the
interior. -/
theorem isOrientedLevelSet_iff :
    Published3.IsOrientedLevelSet (Manifold.Orientation.ofOther N.orientation) ι
        (Manifold.Orientation.ofOther W.orientation) f c ∧
          f ⁻¹' {c} ⊆ (collarModel 3).interior W.carrier ↔
      ContMDiff (collarModel 3) 𝓘(ℝ, ℝ) ∞ f ∧ W.IsRegularLevel f c ι := by
  have h : finrank ℝ (EuclideanSpace ℝ (Fin 3)) + 1 = finrank ℝ E₄ := by simp
  have h3 : finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
  constructor
  · rintro ⟨⟨hf, hreg, hι, hemb, hinj, hr, hd, hor⟩, hint⟩
    have hD : ∀ x, Function.Injective (differential (𝓡 3) (collarModel 3) ι x) := hinj
    refine ⟨hf,
      { isInteriorPoint := fun x hx => hint hx
        regular := fun x hx h0 => ?_
        contMDiff := hι
        isEmbedding := hemb
        range_eq := hr
        differential_injective := hD
        oriented := fun x e w hx he hw hfw => ?_ }⟩
    · obtain ⟨v, hv⟩ := (hreg x trivial hx).2 ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) (f x))
      rw [h0.2] at hv
      exact zero_ne_one (α := ℝ) hv
    · obtain ⟨y, u, rfl⟩ := exists_eq_mk he
      obtain rfl : y = x := hx 0
      obtain ⟨p, w⟩ := w
      obtain rfl : p = ι y := hw
      obtain ⟨v, rfl⟩ : ∃ v : E₄, (-v : E₄) = w := ⟨-(w : E₄), neg_neg (w : E₄)⟩
      let A : E₄ →L[ℝ] ℝ := differential (collarModel 3) 𝓘(ℝ, ℝ) f (ι y)
      let D : EuclideanSpace ℝ (Fin 3) →L[ℝ] E₄ := differential (𝓡 3) (collarModel 3) ι y
      have hv : 0 < A v := by
        rw [← neg_neg (A v), ← map_neg, neg_pos]
        exact hfw
      have hv0 : v ≠ 0 := fun h0 => hv.ne' (by rw [h0, map_zero])
      have hAD : A.comp D = 0 := by
        have h1 : f ∘ ι = fun _ => c := funext fun x => (hr ▸ mem_range_self x : ι x ∈ f ⁻¹' {c})
        have h2 := mfderiv_comp y (hf.mdifferentiableAt (by simp) (x := ι y))
          (hι.mdifferentiableAt (by simp))
        rw [h1, mfderiv_const] at h2
        exact h2.symm
      have hd : Disjoint (LinearMap.range D.toLinearMap) (Submodule.span ℝ {v}) := by
        refine (Submodule.disjoint_span_singleton' hv0).2 ?_
        rintro ⟨z, hz⟩
        exact hv.ne' (hz ▸ DFunLike.congr_fun hAD z)
      have hc : IsCompl (LinearMap.range D.toLinearMap) (Submodule.span ℝ {v}) :=
        ⟨hd, codisjoint_iff.2 (Submodule.eq_top_of_disjoint _ _ (by
          rw [finrank_span_singleton hv0, LinearMap.finrank_range_of_inj (hD y), h]) hd)⟩
      exact (isPositiveTangentFrame_snoc_iff h y v u).2
        ((forall_isPositiveFrame_complete_iff h D.toLinearMap v (by simp)
          (N.orientation.orient y) (W.orientation.orient (ι y))).2 ⟨hD y, hv0, hc, fun b a ha hab =>
            hor y b a (ha ▸ hv) hab⟩ _
              ((isPositiveTangentFrame_mk_iff (.ofOther N.orientation) h3 y u).1 he))
  · rintro ⟨hf, H⟩
    have hc : ∀ x, f (ι x) = c := fun x => (H.range_eq ▸ mem_range_self x : ι x ∈ f ⁻¹' {c})
    refine ⟨⟨hf, fun x _ hx => ⟨hf.mdifferentiableAt (by simp), ?_⟩, H.contMDiff, H.isEmbedding,
      H.differential_injective, H.range_eq, h, fun x b a ha hab => ?_⟩, H.isInteriorPoint⟩
    · exact LinearMap.surjective (f := (differential (collarModel 3) 𝓘(ℝ, ℝ) f x).toLinearMap)
        fun h0 => H.regular x hx ⟨hf.mdifferentiableAt (by simp),
          ContinuousLinearMap.coe_injective h0⟩
    · let A : E₄ →L[ℝ] ℝ := differential (collarModel 3) 𝓘(ℝ, ℝ) f (ι x)
      have hA : A (-(a (Fin.cast h 0) : E₄)) < 0 := (A.map_neg _).trans_lt (neg_lt_zero.2 ha)
      exact ((forall_isPositiveFrame_complete_iff h
        (differential (𝓡 3) (collarModel 3) ι x).toLinearMap (a (Fin.cast h 0)) (by simp)
        (N.orientation.orient x) (W.orientation.orient (ι x))).1 fun u hu =>
          (isPositiveTangentFrame_snoc_iff h x (a (Fin.cast h 0)) fun i =>
            u (Fin.cast h3.symm i)).1 (H.oriented x _ _ (fun _ => rfl)
              ((isPositiveTangentFrame_mk_iff (.ofOther N.orientation) h3 x _).2 hu) rfl hA)).2.2.2
        b a rfl hab

end Published2.Links.Bordism

end
