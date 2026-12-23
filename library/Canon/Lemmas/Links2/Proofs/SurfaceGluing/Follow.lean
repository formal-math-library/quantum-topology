/-
The bands of the pieces of a cut tangle run along the inverse image of the tangle.
-/
import Canon.Lemmas.Links2.Proofs.SurfaceGluing.Along
import Canon.Lemmas.Links2.Proofs.SurfaceGluing.Pieces
import Canon.Other.Proofs.Lemmas.Skein.StatedCharacter.GluedSigns

/-!
# The bands of the pieces run along the inverse image of the tangle

Let bands run along the framed curves of a tangle of a cut surface, and let them be cut into bands
of the pieces.  A framed point of a piece follows the bands of the piece when its projection follows
the bands downstairs, so the bands of the pieces run along the inverse image of the tangle.

## Main results

* `Published2.Links.SurfaceGluing.IsPieceOf.followsCore`: framed points of the pieces.
-/

noncomputable section

open Set Function Canon Canon.Skein Skein Skein.MarkedBridge Skein.KRel
open Published2.Links.StatedTangle
open scoped Manifold ContDiff Topology

namespace Published2.Links.SurfaceGluing

variable {S : MarkedSurface} {G : SurfaceGluing S} {k : Fin G.numPieces}

/-- A framed point of a piece follows a band of the piece when its projection follows the band
downstairs which this band covers. -/
theorem follows_lift {w : FramedPoint (G.piece k).punctured} {z₁ : (G.piece k).punctured × ℝ}
    {z : S.punctured × ℝ} {f g : ℝ × ℝ →L[ℝ] Vec3} {r : ℝ}
    (hw : Follows (G.framedProj k w) z (f (1, 0)) (f (0, 1))) (hz : w.proj = z₁)
    (hg : ∀ v, (mfderiv thickeningModel thickeningModel (G.thickProj k) z₁ (g v) : Vec3) =
      f (r * v.1, v.2)) : Follows w z₁ (g (1, 0)) (g (0, 1)) := by
  subst hz
  refine ⟨rfl, fun x y e => hw.2 (r * x) y ?_⟩
  have e1 : w.vector = g (x, y) := by
    rw [e, ← map_smul, ← map_smul, ← map_add]
    simp
  refine (congrArg (mfderiv thickeningModel thickeningModel (G.thickProj k) w.proj) e1).trans
    ((hg _).trans ?_)
  rw [← map_smul, ← map_smul, ← map_add]
  exact congrArg f (by simp)

theorem mdifferentiable_thickProj (k : Fin G.numPieces) :
    MDifferentiable thickeningModel thickeningModel (G.thickProj k) :=
  ((G.proj_contMDiff k).prodMap contMDiff_id).mdifferentiable (by simp)

variable {n m n₁ m₁ : ℕ} {c : Fin n → ℝ × ℝ → S.punctured × ℝ}
  {a : Fin m → ℝ × ℝ → S.punctured × ℝ} {c₁ : Fin n₁ → ℝ × ℝ → (G.piece k).punctured × ℝ}
  {a₁ : Fin m₁ → ℝ × ℝ → (G.piece k).punctured × ℝ}

/-- The differential of a closed band of a piece lies over that of the band which it covers. -/
theorem mfderiv_cover {c₁ : ℝ × ℝ → (G.piece k).punctured × ℝ} {c : ℝ × ℝ → S.punctured × ℝ}
    (hc₁ : ContMDiff 𝓘(ℝ, ℝ × ℝ) thickeningModel ∞ c₁)
    (h : ∀ s t, |t| ≤ 1 → G.thickProj k (c₁ (s, t)) = c (s, t)) (s : ℝ) (v : ℝ × ℝ) :
    (mfderiv thickeningModel thickeningModel (G.thickProj k) (c₁ (s, 0))
      (mfderiv 𝓘(ℝ, ℝ × ℝ) thickeningModel c₁ (s, 0) v) : Vec3) =
      mfderiv 𝓘(ℝ, ℝ × ℝ) thickeningModel c (s, 0) v := by
  have e : G.thickProj k ∘ c₁ =ᶠ[𝓝 (s, 0)] c := by
    have h1 : {p : ℝ × ℝ | |p.2| < 1} ∈ 𝓝 ((s, 0) : ℝ × ℝ) :=
      (isOpen_lt (by fun_prop) continuous_const).mem_nhds (by simp)
    filter_upwards [h1] with p hp
    exact h p.1 p.2 (le_of_lt hp)
  have h1 := mfderiv_comp (s, 0) (mdifferentiable_thickProj k (c₁ (s, 0)))
    (hc₁.mdifferentiable (by simp) (s, 0))
  rw [e.mfderiv_eq] at h1
  exact (DFunLike.congr_fun h1 v).symm

/-- The differential of a band with ends of a piece lies over that of the map which it covers. -/
theorem mfderivWithin_cover {a₁ : ℝ × ℝ → (G.piece k).punctured × ℝ} {b : ℝ × ℝ → S.punctured × ℝ}
    (ha₁ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) thickeningModel ∞ a₁ bandRect)
    (h : ∀ p ∈ bandRect, G.thickProj k (a₁ p) = b p) {p : ℝ × ℝ} (hp : p ∈ bandRect)
    (v : ℝ × ℝ) :
    (mfderiv thickeningModel thickeningModel (G.thickProj k) (a₁ p)
      (mfderivWithin 𝓘(ℝ, ℝ × ℝ) thickeningModel a₁ bandRect p v) : Vec3) =
      mfderivWithin 𝓘(ℝ, ℝ × ℝ) thickeningModel b bandRect p v := by
  have h1 := mfderiv_comp_mfderivWithin p (mdifferentiable_thickProj k (a₁ p))
    (ha₁.mdifferentiableOn (by simp) p hp) (Skein.uniqueMDiffOn_bandRect p hp)
  rw [mfderivWithin_congr (f₁ := b) (f := G.thickProj k ∘ a₁) (fun q hq => (h q hq).symm)
    (h p hp).symm]
  exact (DFunLike.congr_fun h1 v).symm

/-- **A framed point of a piece follows the bands of the piece** when its projection follows the
bands downstairs. -/
theorem IsPieceOf.followsCore (h : IsPieceOf k c₁ a₁ c a)
    (hp : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S.punctured) c a)
    {w : FramedPoint (G.piece k).punctured} (hw : FollowsCore c a (G.framedProj k w)) :
    FollowsCore c₁ a₁ w := by
  have hm : w.proj ∈ bandSystemSet c₁ a₁ := by
    rw [h.preimage]
    show (G.framedProj k w).proj ∈ bandSystemSet c a
    rcases hw with ⟨i, t, ht⟩ | ⟨j, t, ht, h'⟩
    · exact .inl ⟨i, t, 0, by simp, ht.1.symm⟩
    · exact .inr (mem_iUnion.2 ⟨j, _, ⟨ht, by norm_num, zero_le_one⟩, h'.1.symm⟩)
  rcases hm with ⟨i₁, s, t, ht, e⟩ | hm
  · obtain ⟨i, hi⟩ := h.closed i₁
    obtain ⟨rfl, h'⟩ := hw.loop hp ht ((congrArg (G.thickProj k) e.symm).trans (hi s t ht))
    refine .inl ⟨i₁, s, follows_lift (r := 1) h' e.symm fun v => ?_⟩
    rw [one_mul]
    exact mfderiv_cover (h.isTangleParam.1.1.1 i₁) hi s v
  · obtain ⟨l, ⟨t, s⟩, hpr, e⟩ := mem_iUnion.1 hm
    obtain ⟨b, u, v, hb, huv, hbp⟩ := h.arcs l
    have e' : (G.framedProj k w).proj = b (u + t * (v - u), s) :=
      (congrArg (G.thickProj k) e.symm).trans (hbp _ hpr)
    have hd : HasDerivAt (fun t => u + t * (v - u)) (v - u) t := by
      simpa using ((hasDerivAt_id t).mul_const (v - u)).const_add u
    have hcov := mfderivWithin_cover (h.isTangleParam.1.2.1 l) hbp hpr
    rcases hb with ⟨i, rfl⟩ | ⟨j, rfl, hu, hv⟩
    · obtain ⟨rfl, h'⟩ := hw.loop hp (abs_le.2 hpr.2) e'
      refine .inr ⟨l, t, hpr.1, follows_lift (r := v - u) h' e.symm fun x => (hcov x).trans ?_⟩
      have hq : ContDiff ℝ ∞ fun p : ℝ × ℝ => (u + p.1 * (v - u), p.2) := by fun_prop
      have hw := MDifferentiable.mfderivWithin (((hp.1.1.1 i).comp hq.contMDiff).mdifferentiable
        (by simp) _) (Skein.uniqueMDiffOn_bandRect _ hpr)
      refine (DFunLike.congr_fun hw x).trans ((mfderiv_comp_fst_apply (f := c i)
        (r := fun t => u + t * (v - u)) ((hp.1.1.1 i).mdifferentiable (by simp) _)
        hd.differentiableAt x).trans ?_)
      rw [hd.deriv]
      rfl
    · have hm : MapsTo (fun p : ℝ × ℝ => (u + p.1 * (v - u), id p.2)) bandRect bandRect := by
        refine fun q hq => ⟨⟨?_, ?_⟩, hq.2⟩
        · exact add_nonneg hu (mul_nonneg hq.1.1 (sub_pos.2 huv).le)
        · show u + q.1 * (v - u) ≤ 1
          nlinarith [hq.1.2, sub_pos.2 huv]
      obtain ⟨rfl, h'⟩ := hw.arc hp (hm hpr) e'
      refine .inr ⟨l, t, hpr.1, follows_lift (r := v - u) h' e.symm fun x => (hcov x).trans ?_⟩
      refine (mfderivWithin_comp_prodMap_apply (f := a j) (k := fun t => u + t * (v - u)) (χ := id)
        hpr.1 ((hp.1.2.1 j).mdifferentiableOn (by simp) _ (hm hpr)) hd.differentiableAt
        differentiableAt_id hm x).trans ?_
      rw [hd.deriv, deriv_id, one_mul]
      rfl

/-- The core lines of the bands of a piece lie over the core lines downstairs. -/
theorem IsPieceOf.thickProj_mem (h : IsPieceOf k c₁ a₁ c a) {x : (G.piece k).punctured × ℝ}
    (hx : x ∈ corePoints c₁ a₁) : G.thickProj k x ∈ corePoints c a := by
  have h0 : |(0 : ℝ)| ≤ 1 := by simp
  rcases hx with hx | hx
  · obtain ⟨i₁, s, rfl⟩ := mem_iUnion.1 hx
    obtain ⟨i, hi⟩ := h.closed i₁
    exact .inl (mem_iUnion.2 ⟨i, s, (hi s 0 h0).symm⟩)
  · obtain ⟨l, t, ht, rfl⟩ := mem_iUnion.1 hx
    obtain ⟨b, u, v, hb, huv, hbp⟩ := h.arcs l
    have e := hbp (t, 0) ⟨ht, by norm_num, zero_le_one⟩
    rcases hb with ⟨i, rfl⟩ | ⟨j, rfl, hu, hv⟩
    · exact .inl (mem_iUnion.2 ⟨i, _, e.symm⟩)
    · refine .inr (mem_iUnion.2 ⟨j, u + t * (v - u), ⟨?_, ?_⟩, e.symm⟩)
      · exact add_nonneg hu (mul_nonneg ht.1 (sub_pos.2 huv).le)
      · nlinarith [ht.2, sub_pos.2 huv]

/-- **Bands along the inverse image of a tangle.**  When bands which cross the cuts run along a
tangle, the pieces into which the cuts divide them run along its inverse image. -/
theorem CrossesCuts.exists_param_along (h : CrossesCuts G c a) {T : Canon.Skein.Tangle S.punctured}
    (hT : ∀ w ∈ T.support, FollowsCore c a w) (hc : corePoints c a ⊆ T.image)
    {β : ∀ k, Canon.Skein.Tangle (G.piece k).punctured} (hβ : G.IsPreimage T β)
    (k : Fin G.numPieces) :
    ∃ (c' : Fin (β k).numLoops → ℝ × ℝ → (G.piece k).punctured × ℝ)
      (a' : Fin (β k).numArcs → ℝ × ℝ → (G.piece k).punctured × ℝ),
      IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary (G.piece k).punctured) c' a' ∧
      bandSystemSet c' a' = G.thickProj k ⁻¹' bandSystemSet c a ∧
      (∀ i t, Follows ((β k).loop i t) (c' i (t, 0)) (loopVel (c' i) (t, 0))
        (loopAcross (c' i) (t, 0))) ∧
      ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, Follows ((β k).arc j t) (a' j (t, 0)) (bandVel (a' j) (t, 0))
        (bandAcross (a' j) (t, 0)) := by
  obtain ⟨n₁, m₁, c₁, a₁, h₁⟩ := h.exists_isPieceOf k
  have := SurfaceGluing.exists_param_along h₁.isTangleParam (T := β k)
    (fun w hw => h₁.followsCore h.isTangleParam (hT _ ((hβ k).subset hw))) fun x hx => by
      obtain ⟨w, hw, e⟩ := hc (h₁.thickProj_mem hx)
      obtain ⟨q, hq, hqw⟩ := Canon.SurfaceGluing.exists_framedProj_eq_over w k x.1
        (congrArg Prod.fst e.symm)
      refine ⟨q, (hβ k).symm.subset (by rw [mem_preimage, hqw]; exact hw), hq.trans ?_⟩
      rw [e]
      rfl
  rwa [h₁.preimage] at this

end Published2.Links.SurfaceGluing
