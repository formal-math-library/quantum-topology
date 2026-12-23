/-
The cylinder over a slice, cut along the boundary of a tube about a surface.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.LineValues
import Canon.Lemmas.FurtherProofs.InstantonKnot.Join.Crossing
import Canon.Lemmas.FurtherProofs.InstantonKnot.Join.CylinderValue
import Canon.Lemmas.FurtherProofs.InstantonKnot.Join.Proofs.TubeNeck
import Canon.Lemmas.FurtherProofs.InstantonKnot.Join.SideCircle
import Canon.Lemmas.FurtherProofs.InstantonKnot.Values.ProductLine
import Canon.Lemmas.FurtherProofs.InstantonKnot.Values.SurfaceCircle
import Canon.Lemmas.FurtherProofs.InstantonKnot.Values.SurfaceNeck
import Canon.Lemmas.FurtherProofs.SurgeryFrame.Proofs.OrientedFrame

/-!
# Tubes in cylinders over slices

A surface in a slice has a tube in the cylinder over the slice.  If a dual line of the curve is
constant along the collar of the surface, the cylinder with this line is cut along the boundary of
the tube.  So the cylinder is a composite of two bordisms along the product of the surface with the
circle, and the part outside the tube is known with its ends and its line.  The same is true of the
tubes about disjoint copies of one surface.

## Main results

* `FurtherProofs.InstantonKnot.exists_tubesComposite`: several tubes.
* `FurtherProofs.InstantonKnot.exists_tubeComposite`: one tube.
-/

open scoped Manifold ContDiff
open Set Manifold Function Topology
open Manifold3 (realLine)

noncomputable section

namespace FurtherProofs.InstantonKnot

open Join

/-- **A cylinder is cut along the boundaries of tubes** about disjoint copies of one surface. -/
theorem exists_tubesComposite (V : Values) (B : OperatorLaws) {A : FloerSlice} {S : Type}
    [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S]
    [CompactSpace S] [T2Space S] [Nonempty S] (o : Manifold.Orientation (𝓡 2) S) {g : ℕ}
    (hS : Surface.IsOfType S g 0 0) {ι : Type} [Finite ι] [Nonempty ι]
    {u : ι → S × ℝ → A.Space} (hu : ∀ i, IsOpenEmbedding (u i))
    (hus : ∀ i, IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ (u i))
    (huo : ∀ i, (o.prod realLine).Preserves A.marked.orientation (u i))
    (hd : Pairwise fun i j => Disjoint (range (u i)) (range (u j)))
    {P : A.Space → Matrix (Fin 2) (Fin 2) ℂ} (hP : IsLineOf (𝓡 3) A.marked.curve P)
    {p : S → Matrix (Fin 2) (Fin 2) ℂ} (hp : ∀ i s x, P (u i (s, x)) = p s)
    (hodd : ∀ i, Odd {s | u i (s, 0) ∈ A.marked.curve}.ncard) :
    ∃ (K : FloerSlice) (q : S × ℝ → K.Space) (e : K.Space ≃ₜ S × Circle) (θ : K.Space → ℂ)
      (T : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × A.Space) 4)
      (C₀ : Bordism (Sum.elim noSlice noSlice) (Sum.elim noSlice fun _ : ι => K))
      (R₀ : Bordism (Sum.elim (fun _ : Unit => A) fun _ : ι => K)
        (Sum.elim (fun _ : Unit => A) noSlice))
      (X₀ : Bordism (Sum.elim noSlice fun _ : Unit => A) (Sum.elim noSlice fun _ : Unit => A))
      (left : _) (right : _) (c : _) (c' : _) (a : _) (U : _),
      Manifold3.IsMappingTorusMap o (Diffeomorph.refl (𝓡 2) S ∞) K.marked.orientation q ∧
        (∀ s t, e (q (s, t)) = (s, Circle.exp (-(2 * Real.pi * t)))) ∧
        IsOddSurface K.marked.curve θ g ∧ IsProduct S θ ∧
        K.bundle.IsOfLine (fun y => p (e y).1) ∧
        T.IsOriented (realLine.prod A.marked.orientation) ∧
        X₀.IsComposite C₀ R₀ left right c c' ∧ V.IsPairing X₀ ∧ PreconnectedSpace R₀.Space ∧
        R₀.IsLined T (fun x => P x.2) (⋃ i, collarTube (u i) '' {x | ‖x.2‖ ≤ 1})ᶜ
          (Sum.rec (fun _ x => (x.1 - far, x.2))
            fun i => earlyEnd (tubeNeck (isOpenEmbedding_collar (hu i)) e))
          (Sum.rec (fun _ x => (x.1 + far, x.2)) fun k => k.elim) a U := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hw (s : S) (x : ℝ) : u i₀ (s, x) ∈ A.marked.curve ↔ u i₀ (s, 0) ∈ A.marked.curve := by
    rw [← hP.eq_zero_iff, ← hP.eq_zero_iff, hp, hp]
  have hD : u i₀ ⁻¹' A.marked.curve = {s | u i₀ (s, 0) ∈ A.marked.curve} ×ˢ univ := by
    ext ⟨s, x⟩
    simpa using hw s x
  obtain ⟨K₀, q, hq, hK, hKc, hKg, -⟩ :=
    exists_isProductOf o hS (finite_of_ncard_ne_zero (hodd i₀).pos.ne') (hodd i₀)
  obtain ⟨b, ⟨d⟩⟩ := B.exists_data K₀
  obtain ⟨ε, hε⟩ := B.exists_isParity d
  obtain ⟨e, he⟩ := Join.exists_homeomorph_prod_circle hq
  obtain ⟨Q, hQ, hQq⟩ := hP.exists_product (hus i₀) hD hq
  rw [← hKc] at hQ
  have hQe : Q = fun y => p (e y).1 := funext fun y => by
    obtain ⟨⟨s, t⟩, rfl⟩ := hq.surjective y
    rw [hQq, he, hp]
  let K : FloerSlice := .ofData d hε (SurgeryFrame.nonempty_orientedFrame _)
  have hl : K.bundle.IsOfLine fun y => p (e y).1 := hQe ▸ K.isOfLine hQ
  have hT := A.isOriented.cylinder
  have hA : IsDivision (N := fun _ : Unit => A) A.marked.orientation fun _ => id :=
    ⟨fun _ => (Diffeomorph.refl (𝓡 3) A.Space ∞).isLocalDiffeomorph,
      fun _ => A.marked.orientation.preservesAt_id, fun p q h => Sigma.ext rfl (heq_of_eq h),
        fun y => ⟨⟨(), y⟩, rfl⟩⟩
  have hN : ∀ i, (Sum.elim noSlice (fun _ : Unit => A) i).bundle.IsOfLine fun y =>
      P (Sum.rec (motive := fun i => (Sum.elim noSlice (fun _ : Unit => A) i).Space → A.Space)
        (fun k => k.elim) (fun _ => id) i y) := Sum.rec (fun k => k.elim) fun _ => A.isOfLine hP
  have h0 : 0 ≤ far := (Real.exp_pos _).le
  obtain ⟨E, E', hE, hin, hout⟩ := (isTimed_refl A.marked.orientation far).exists_isLineSpace h0
    hA.noSlice_elim hA.noSlice_elim hT (P := fun p => P p.2)
    ⟨fun a b => (hP.contMDiff a b).comp contMDiff_snd, fun p => hP.exists_projectsOnto p.2⟩ (L := P)
    (fun _ _ => rfl) hN hN
  have hd' : Pairwise (onFun Disjoint fun i => range (collarTube (u i))) := fun i j hij => by
    rw [onFun, disjoint_left]
    rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
    exact disjoint_left.1 (hd hij) ⟨_, rfl⟩ ⟨_, congrArg Prod.snd hy⟩
  have hc := isCut_tubeNeck (η := ι) (η' := Empty) (Z' := fun k => (noSlice k).Space)
    (fun i => isOpenEmbedding_collar (hu i)) (fun _ => e) hd' fun k => k.elim
  -- the necks lie between the ends
  have h1 {i : ι} {x : ℝ × A.Space}
      (hx : x ∈ (tubeNeck (isOpenEmbedding_collar (hu i)) e).target) : |x.1| < far := by
    obtain ⟨p, hp, rfl⟩ := target_tubeNeck_subset _ _ hx
    exact (Complex.abs_im_le_norm p.2).trans_lt (hp.2.trans (Real.exp_lt_exp.2
      (by linarith [Real.pi_pos])))
  have h2 {x : ℝ × A.Space} (hx : far < |x.1|) :
      x ∈ (⋃ i, collarTube (u i) '' {x | ‖x.2‖ ≤ 1})ᶜ := by
    rintro h
    obtain ⟨i, q, hq, rfl⟩ := mem_iUnion.1 h
    exact ((Complex.abs_im_le_norm q.2).trans (hq.trans (Real.one_le_exp
      (by positivity)))).not_gt hx
  have h3 (i) {x : ℝ × A.Space} (hx : x ∈ Sum.elim (fun i => (E i).target)
      (fun k => (E' k).target) i) : far < |x.1| := by
    rcases i with i | i
    · have h4 : ((E i).symm x).1 < 0 := (hE.source_incoming i).subset ((E i).map_target hx)
      rw [← (E i).right_inv hx, hin]
      exact lt_abs.2 (.inr (lt_neg.1 ((sub_eq_neg_add _ far).trans_lt (add_lt_of_neg_right _ h4))))
    · have h4 : 0 < ((E' i).symm x).1 := (hE.source_outgoing i).subset ((E' i).map_target hx)
      rw [← (E' i).right_inv hx, hout]
      exact lt_abs.2 (.inl (lt_add_of_pos_left far h4))
  have hcut : IsLineCut A.frame.cylinder (fun p => P p.2) E E'
      (K := fun _ : ι => K) (fun i => tubeNeck (isOpenEmbedding_collar (hu i)) e)
      (⋃ i, collarTube (u i) '' {x | ‖x.2‖ < 1}) (⋃ i, collarTube (u i) '' {x | ‖x.2‖ ≤ 1})ᶜ := by
    refine ⟨hE, hc, ⟨_, mem_iUnion.2 ⟨i₀, (Classical.arbitrary S, 0), by simp, rfl⟩⟩,
      ⟨(far + 1, Classical.arbitrary A.Space), h2 (lt_abs.2 (.inl (lt_add_one far)))⟩,
      fun i => ⟨isPositive_tubeNeck (hu i) (hus i) (huo i) hq he, _, hl, fun x _ => hp _ _ _⟩, ?_,
      fun k => k.elim, fun _ x hx => h2 (h3 (.inl _) hx), fun k => k.elim,
      fun _ x hx => h2 (h3 (.inr _) hx)⟩
    rintro (i | i) (j | j) hij
    · exact (hd' fun h => hij (congrArg _ h)).mono
        ((target_tubeNeck_subset _ _).trans (image_subset_range _ _))
        ((target_tubeNeck_subset _ _).trans (image_subset_range _ _))
    · exact disjoint_left.2 fun x hx hx' => (h3 j hx').not_gt (h1 hx)
    · exact disjoint_right.2 fun x hx hx' => (h3 i hx').not_gt (h1 hx)
    · exact hE.disjoint fun h => hij (congrArg _ h)
  obtain ⟨X₀, C₀, R₀, left, right, c, c', a, a₁, a₂, U, U₁, U₂, hX, hX', -, hR⟩ :=
    hcut.exists_isComposite
  have h5 : univ ×ˢ Ico (0 : ℝ) 1 = {a : S × ℝ | a.2 ∈ Ico (0 : ℝ) (0 + 1)} := by
    ext a
    simp
  refine ⟨K, q, e, K₀.surface, A.frame.cylinder, C₀, R₀, X₀, left, right, c, c', a₂, U₂, hq, he,
    hKg, ⟨q, hq.isLocalDiffeomorph, hq.apply_apply_add_one, ⟨mapsTo_univ _ _, h5 ▸
      hq.isPresentation.injOn_Ico 0, h5 ▸ (hq.isPresentation.image_Ico 0).ge⟩, hK⟩, hl, hT, hX,
    ?_, ⟨?_⟩, ?_⟩
  · let f : Unit ≃ Empty ⊕ Unit := (Equiv.emptySum Empty Unit).symm
    have h6 : (X₀.reindex f f).IsLined A.frame.cylinder (fun p => P p.2) univ
      (fun _ => E (.inr ())) (fun _ => E' (.inr ())) a U := hX'.reindex f f
    rw [show ⇑(E (.inr ())) = fun p => (p.1 - far, id p.2) from funext (hin _),
      show ⇑(E' (.inr ())) = fun p => (p.1 + far, id p.2) from funext (hout _), ← univ_prod_univ,
      ← range_id (α := A.Space)] at h6
    obtain ⟨σ, hσ, hσ'⟩ := V.exists_value_eq_of_slice hT
      (Diffeomorph.refl (𝓡 3) A.Space ∞).isLocalDiffeomorph A.marked.orientation.preservesAt_id
      injective_id (A.isOfLine hP) h0 h6
    obtain ⟨ρ, hρ, hρ'⟩ := V.value_reindex X₀ f f
    refine ⟨fun p q => σ / ρ (fun _ => p) fun _ => q, fun p q => div_ne_zero hσ (hρ _ _),
      fun p q x hx ξ hξ => ?_⟩
    have h7 := hρ' (Sum.rec (fun k => k.elim) fun _ => x) (Sum.rec (fun k => k.elim) fun _ => ξ)
      (fun _ => p) (fun _ => q) (Sum.rec (fun k => k.elim) fun _ => hx)
        (Sum.rec (fun k => k.elim) fun _ => hξ)
    exact (eq_div_of_mul_eq (hρ _ _) ((mul_comm _ _).trans (h7.symm.trans (hσ' _ _)))).trans
      (mul_div_right_comm _ _ _)
  · have h6 : IsPreconnected a₂.target := hR.target_eq ▸
      isPreconnected_compl_iUnion_collarTube (fun i => (hu i).injective) hd
    have h7 := h6.image a₂.symm a₂.continuousOn_symm
    rwa [a₂.symm_image_target_eq_source, hR.source_eq] at h7
  · convert hR using 1
    · exact funext (Sum.rec (fun _ => funext fun x => (hin (.inr ()) x).symm) fun _ => rfl)
    · exact funext (Sum.rec (fun _ => funext fun x => (hout (.inr ()) x).symm) fun k => k.elim)

/-- **A cylinder is cut along the boundary of a tube.** -/
theorem exists_tubeComposite (V : Values) (B : OperatorLaws) {A : FloerSlice} {S : Type}
    [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S]
    [CompactSpace S] [T2Space S] [Nonempty S] (o : Manifold.Orientation (𝓡 2) S) {g : ℕ}
    (hS : Surface.IsOfType S g 0 0) {u : S × ℝ → A.Space} (hu : IsOpenEmbedding u)
    (hus : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ u)
    (huo : (o.prod realLine).Preserves A.marked.orientation u)
    {P : A.Space → Matrix (Fin 2) (Fin 2) ℂ} (hP : IsLineOf (𝓡 3) A.marked.curve P)
    {p : S → Matrix (Fin 2) (Fin 2) ℂ} (hp : ∀ s x, P (u (s, x)) = p s)
    (hodd : Odd {s | u (s, 0) ∈ A.marked.curve}.ncard) :
    ∃ (K : FloerSlice) (q : S × ℝ → K.Space) (e : K.Space ≃ₜ S × Circle) (θ : K.Space → ℂ)
      (T : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × A.Space) 4)
      (C₀ : Bordism (Sum.elim noSlice noSlice) (Sum.elim noSlice fun _ : Unit => K))
      (R₀ : Bordism (Sum.elim (fun _ : Unit => A) fun _ : Unit => K)
        (Sum.elim (fun _ : Unit => A) noSlice))
      (X₀ : Bordism (Sum.elim noSlice fun _ : Unit => A) (Sum.elim noSlice fun _ : Unit => A))
      (left : _) (right : _) (c : _) (c' : _) (a : _) (U : _),
      Manifold3.IsMappingTorusMap o (Diffeomorph.refl (𝓡 2) S ∞) K.marked.orientation q ∧
        (∀ s t, e (q (s, t)) = (s, Circle.exp (-(2 * Real.pi * t)))) ∧
        IsOddSurface K.marked.curve θ g ∧ IsProduct S θ ∧
        K.bundle.IsOfLine (fun y => p (e y).1) ∧
        T.IsOriented (realLine.prod A.marked.orientation) ∧
        X₀.IsComposite C₀ R₀ left right c c' ∧ V.IsPairing X₀ ∧ PreconnectedSpace R₀.Space ∧
        R₀.IsLined T (fun x => P x.2) (collarTube u '' {x | ‖x.2‖ ≤ 1})ᶜ
          (Sum.rec (fun _ x => (x.1 - far, x.2))
            fun _ => earlyEnd (tubeNeck (isOpenEmbedding_collar hu) e))
          (Sum.rec (fun _ x => (x.1 + far, x.2)) fun k => k.elim) a U := by
  have h := exists_tubesComposite V B o hS (ι := Unit) (fun _ => hu) (fun _ => hus) (fun _ => huo)
    (fun _ _ h => (h rfl).elim) hP (fun _ => hp) fun _ => hodd
  rwa [iUnion_const] at h

end FurtherProofs.InstantonKnot
