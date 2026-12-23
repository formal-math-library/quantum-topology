import Canon.Lemmas.FurtherTheory.TwoHandle.Gluing

/-!
# The region with a 2-handle attached is an adjunction space

Attaching a 2-handle to a closed region `N` of a 3-manifold along a curve `γ` gives a region that is
homeomorphic to the adjunction space `N ∪_f D² × D¹` of an embedding `f` of `∂D² × D¹` in the
boundary of `N`, with `γ` the image of `∂D² × {0}`.  Conversely each such adjunction space whose
handle is smoothly embedded in the manifold arises in this way.

## Main results

* `Skein.IsTwoHandleAttachment.exists_homeomorph_quot`: the homeomorphism.
* `Skein.isTwoHandleAttachment_iff_exists_homeomorph`: both directions.
-/

open Set Metric Topology
open FurtherTheory.TwoHandle
open scoped Manifold ContDiff

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W] [T2Space W]
  [IsManifold I ∞ W] {N h γ N' : Set W}

/-- **Attaching a 2-handle is gluing.**  If the region `N'` is obtained from the closed region `N`
by attaching a 2-handle along the curve `γ`, then it is the quotient of the disjoint union of `N`
and `D² × D¹` by the relation `r` that identifies each point of `∂D² × D¹` with its image under an
embedding `f` in `N`, and `γ` is the image of `∂D² × {0}` under `f`. -/
theorem IsTwoHandleAttachment.exists_homeomorph_quot (hN : IsClosed N)
    (hN' : IsTwoHandleAttachment I N h γ N') :
    ∃ f : Circle × Icc (-1 : ℝ) 1 → N, IsEmbedding f ∧
      γ = {x | ∃ a, (a.2 : ℝ) = 0 ∧ (f a : W) = x} ∧
      ∀ r : N ⊕ closedBall (0 : ℂ) 1 × Icc (-1 : ℝ) 1 →
          N ⊕ closedBall (0 : ℂ) 1 × Icc (-1 : ℝ) 1 → Prop,
        (∀ x y, r x y ↔ ∃ a q, x = Sum.inl (f a) ∧ y = Sum.inr q ∧ (q.1 : ℂ) = a.1 ∧ q.2 = a.2) →
        ∃ e : Quot r ≃ₜ N', ∀ x, (e (Quot.mk r (Sum.inl x)) : W) = x := by
  obtain ⟨⟨-, η, hη⟩, rfl⟩ := hN'
  obtain ⟨f, hf, -, h⟩ := exists_homeomorph_adjunction hN hη
  exact ⟨f, hf, h⟩

section Quotient

variable {X : Type*} {f : Circle × Icc (-1 : ℝ) 1 → X}
  {r : X ⊕ closedBall (0 : ℂ) 1 × Icc (-1 : ℝ) 1 → X ⊕ closedBall (0 : ℂ) 1 × Icc (-1 : ℝ) 1 → Prop}
  (hr : ∀ x y, r x y ↔ ∃ a q, x = .inl (f a) ∧ y = .inr q ∧ (q.1 : ℂ) = a.1 ∧ q.2 = a.2)

include hr

open Classical in
/-- Each point of the adjunction space `X ∪_f D² × D¹` is a point of `X` or a point of the handle off
the annulus `∂D² × D¹`. -/
theorem exists_normalForm : ∃ φ : Quot r → X ⊕ closedBall (0 : ℂ) 1 × Icc (-1 : ℝ) 1,
    (∀ x, φ (Quot.mk r (.inl x)) = .inl x) ∧
      ∀ q, φ (Quot.mk r (.inr q)) = if h : (q.1 : ℂ) ∈ sphere (0 : ℂ) 1 then
        .inl (f (⟨q.1, h⟩, q.2)) else .inr q := by
  refine ⟨Quot.lift (Sum.elim .inl fun q => if h : (q.1 : ℂ) ∈ sphere (0 : ℂ) 1 then
    .inl (f (⟨q.1, h⟩, q.2)) else .inr q) fun x y h => ?_, fun _ => rfl, fun _ => rfl⟩
  obtain ⟨a, q, rfl, rfl, h1, h2⟩ := (hr x y).1 h
  have h3 : (q.1 : ℂ) ∈ sphere (0 : ℂ) 1 := h1 ▸ a.1.2
  rw [Sum.elim_inl, Sum.elim_inr, dif_pos h3]
  exact congrArg (fun b => Sum.inl (f b)) (Prod.ext (Subtype.ext h1.symm) h2.symm)

/-- In the adjunction space a point of `X` is a point of the handle exactly when `f` identifies
them. -/
theorem mk_inl_eq_mk_inr_iff {x : X} {q : closedBall (0 : ℂ) 1 × Icc (-1 : ℝ) 1} :
    Quot.mk r (.inl x) = Quot.mk r (.inr q) ↔ ∃ a, f a = x ∧ (q.1 : ℂ) = a.1 ∧ q.2 = a.2 := by
  refine ⟨fun h => ?_, fun ⟨a, hx, h⟩ => Quot.sound ((hr _ _).2 ⟨a, q, hx ▸ rfl, rfl, h⟩)⟩
  obtain ⟨φ, h1, h2⟩ := exists_normalForm hr
  have h3 := (h1 x).symm.trans ((congrArg φ h).trans (h2 q))
  split_ifs at h3 with h4
  exact ⟨_, (Sum.inl_injective h3).symm, rfl, rfl⟩

/-- The handle is a part of the adjunction space. -/
theorem mk_inr_injective (hf : f.Injective) :
    Function.Injective fun q => Quot.mk r (.inr q) := fun q q' h => by
  obtain ⟨φ, -, h2⟩ := exists_normalForm hr
  have h3 := (h2 q).symm.trans ((congrArg φ h).trans (h2 q'))
  split_ifs at h3 with h4 h5
  · have h6 := hf (Sum.inl_injective h3)
    exact Prod.ext (Subtype.ext (congrArg (fun a => (a.1 : ℂ)) h6)) (congrArg (fun a => a.2) h6)
  · exact Sum.inr_injective h3

end Quotient

/-- **Attaching a 2-handle is gluing.**  The region `N'` is obtained from the closed region `N` of a
3-manifold by attaching the 2-handle `h` along the curve `γ` exactly when it is the adjunction space
`N ∪_f D² × D¹` of an embedding `f` of `∂D² × D¹` in the boundary of `N`, the curve `γ` is the image
of `∂D² × {0}` under `f` and the inclusion of `D² × D¹` in `N'` is a smooth map `η` with injective
differentials and the image `h`. -/
theorem isTwoHandleAttachment_iff_exists_homeomorph (hN : IsClosed N) :
    IsTwoHandleAttachment I N h γ N' ↔ Module.finrank ℝ E = 3 ∧
      ∃ (f : Circle × Icc (-1 : ℝ) 1 → N) (η : EuclideanSpace ℝ (Fin 3) → W)
        (e : Quot (fun x y : N ⊕ closedBall (0 : ℂ) 1 × Icc (-1 : ℝ) 1 =>
          ∃ a q, x = .inl (f a) ∧ y = .inr q ∧ (q.1 : ℂ) = a.1 ∧ q.2 = a.2) ≃ₜ N'),
        IsEmbedding f ∧ (∀ a, (f a : W) ∈ frontier N) ∧
        γ = {x | ∃ a, (a.2 : ℝ) = 0 ∧ (f a : W) = x} ∧
        (∀ x, (e (Quot.mk _ (.inl x)) : W) = x) ∧
        (∀ q, (e (Quot.mk _ (.inr q)) : W) = η (handlePoint q.1 q.2)) ∧
        h = η '' standardHandle ∧
        ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I ∞ η standardHandle ∧
        ∀ p ∈ standardHandle, Function.Injective
          (mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I η standardHandle p) := by
  constructor
  · rintro ⟨⟨hE, η, hη⟩, rfl⟩
    obtain ⟨f, hf, hfη, he⟩ := exists_homeomorph_apply hN hη
    obtain ⟨e, he1, he2⟩ := he _ fun _ _ => Iff.rfl
    refine ⟨hE, f, η, e, hf, fun a => ?_, ?_, he1, he2, hη.2.2.2.1, hη.1, hη.2.1⟩
    · rw [hN.frontier_eq]
      refine ⟨(f a).2, fun h1 => region_notMem_nhds hη
        (handlePoint_mem (Circle.norm_coe a.1).le a.2.2) ?_⟩
      rw [← hfη]
      exact mem_interior_iff_mem_nhds.1 h1
    · simp_rw [hη.2.2.2.2.2, image_middleCircle, hfη]
  · rintro ⟨hE, f, η, e, hf, -, hγ, he1, he2, hh, hs, hi⟩
    have hr (x y : N ⊕ closedBall (0 : ℂ) 1 × Icc (-1 : ℝ) 1) := Iff.refl
      (∃ a q, x = .inl (f a) ∧ y = .inr q ∧ (q.1 : ℂ) = a.1 ∧ q.2 = a.2)
    have hfη (a) : (f a : W) = η (handlePoint a.1 a.2) := by
      let q : closedBall (0 : ℂ) 1 × Icc (-1 : ℝ) 1 :=
        (⟨a.1, mem_closedBall_zero_iff.2 (Circle.norm_coe a.1).le⟩, a.2)
      exact (he1 _).symm.trans ((congrArg (fun z => (e z : W))
        ((mk_inl_eq_mk_inr_iff hr (q := q)).2 ⟨a, rfl, rfl, rfl⟩)).trans (he2 q))
    refine ⟨⟨hE, η, hs, hi, fun p hp p' hp' hpp => ?_, hh, ?_, ?_⟩, ?_⟩
    · obtain ⟨q, rfl⟩ := exists_handlePoint_eq hp
      obtain ⟨q', rfl⟩ := exists_handlePoint_eq hp'
      rw [← he2, ← he2] at hpp
      rw [mk_inr_injective hr hf.injective (e.injective (Subtype.ext hpp))]
    · ext x
      constructor
      · rintro ⟨hxh, hxN⟩
        rw [hh] at hxh
        obtain ⟨p, hp, rfl⟩ := hxh
        obtain ⟨q, rfl⟩ := exists_handlePoint_eq hp
        obtain ⟨a, -, h1, -⟩ := (mk_inl_eq_mk_inr_iff hr (x := ⟨_, hxN⟩) (q := q)).1
          (e.injective (Subtype.ext ((he1 _).trans (he2 q).symm)))
        refine ⟨_, ⟨?_, hp.2⟩, rfl⟩
        exact (radiusSq_handlePoint _ _).trans (by rw [h1, Circle.norm_coe, one_pow])
      · rintro ⟨p, ⟨h1, h2⟩, rfl⟩
        obtain ⟨a, rfl⟩ := exists_handlePoint_circle h1 h2
        exact ⟨hh ▸ mem_image_of_mem η ⟨h1.le, h2⟩, hfη a ▸ (f a).2⟩
    · simp_rw [hγ, image_middleCircle, hfη]
    · ext x
      constructor
      · intro hx
        obtain ⟨⟨z⟩, hz⟩ := e.surjective ⟨x, hx⟩
        obtain rfl : _ = x := congrArg Subtype.val hz
        rcases z with n | q
        · exact Or.inl ((he1 n).symm ▸ n.2)
        · exact Or.inr (hh ▸ (he2 q).symm ▸ mem_image_of_mem η
            (handlePoint_mem (mem_closedBall_zero_iff.1 q.1.2) q.2.2))
      · rintro (hx | hx)
        · exact (show _ = x from he1 ⟨x, hx⟩) ▸ (e _).2
        · rw [hh] at hx
          obtain ⟨p, hp, rfl⟩ := hx
          obtain ⟨q, rfl⟩ := exists_handlePoint_eq hp
          exact he2 q ▸ (e _).2

end Skein
