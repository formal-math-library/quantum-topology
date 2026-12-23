/-
Compatible states of the pieces of a cut tangle are its lifts.
-/
import Canon.Lemmas.Links2.Proofs.SurfaceGluing.Follow
import Canon.Lemmas.Skein.FaceLiftPieces
import Canon.Published2.QuantumTrace.Lifts

/-!
# Compatible states are lifts

Let bands run along a stated tangle of a cut surface and along its inverse image in the pieces.
States of the inverse image are compatible with the state of the tangle exactly when the bands of
the pieces with these states are a lift of the bands downstairs.

## Main results

* `Published2.Links.SurfaceGluing.mem_lifts_iff`: compatible states and lifts.
-/

noncomputable section

open Set Function Canon Canon.Skein Skein Skein.MarkedBridge Skein.KRel
open Published2.Links.StatedTangle
open scoped Manifold ContDiff Topology

namespace Published2.Links.SurfaceGluing

section Ends

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {α : Canon.Skein.StatedTangle F} {T : StatedSurfaceTangle (𝓡∂ 2) F}

theorem endTime_eq_endParam (b : Bool) : endTime b = endParam b := by
  cases b <;> rfl

/-- The end points of a stated tangle lie on ends with the same state of the bands along it. -/
theorem endPoint_mem (h : IsBandsOf α T) (e : α.End) :
    (α.endPoint e).proj ∈ T.1.2 (α.state e) := by
  obtain ⟨c, a, -, hT, -, ha⟩ := h
  have h2 : T.1.2 = bandEnds a fun j b => α.state (j, b) := congrArg Prod.snd hT
  rw [h2]
  refine mem_bandEnds_iff.2 ⟨e, rfl, 0, ⟨by norm_num, zero_le_one⟩, ?_⟩
  rw [← endTime_eq_endParam]
  exact (ha e.1 _ (endTime_mem_Icc e.2)).1.symm

/-- From a point on an end of the bands along a stated tangle a vertical segment on the bands leads
to an end point with the same state. -/
theorem exists_endPoint (h : IsBandsOf α T) {p : F × ℝ} {l : ℤˣ} (hp : p ∈ T.1.2 l) :
    ∃ e, α.state e = l ∧ (α.endPoint e).proj.1 = p.1 ∧
      ∀ t ∈ uIcc p.2 (α.endPoint e).proj.2, (p.1, t) ∈ T.1.1 := by
  obtain ⟨c, a, hca, hT, -, ha⟩ := h
  have h1 : T.1.1 = bandSystemSet c a := congrArg Prod.fst hT
  have h2 : T.1.2 = bandEnds a fun j b => α.state (j, b) := congrArg Prod.snd hT
  rw [h2] at hp
  obtain ⟨e, he, s, hs, rfl⟩ := mem_bandEnds_iff.1 hp
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, zero_le_one⟩
  have hv : ∀ τ ∈ Icc (-1 : ℝ) 1, (a e.1 (endParam e.2, τ)).1 = (a e.1 (endParam e.2, 0)).1 :=
    fun τ hτ => (hca.2.1 e.1 _ (endParam_mem e.2) τ hτ).2
  have hend : (α.endPoint e).proj = a e.1 (endParam e.2, 0) := by
    rw [← endTime_eq_endParam]
    exact (ha e.1 _ (endTime_mem_Icc e.2)).1
  refine ⟨e, he, by rw [hend, hv s hs], fun t ht => ?_⟩
  have hsub : uIcc s 0 ⊆ Icc (-1 : ℝ) 1 := uIcc_subset_Icc hs h0
  have hc : ContinuousOn (fun τ => (a e.1 (endParam e.2, τ)).2) (uIcc s 0) :=
    continuous_snd.comp_continuousOn ((hca.1.2.1 e.1).continuousOn.comp
      (by fun_prop : Continuous fun τ : ℝ => (endParam e.2, τ)).continuousOn
      fun τ hτ => endParam_mem_bandRect e.2 (hsub hτ))
  rw [hend] at ht
  obtain ⟨τ, hτ, rfl⟩ := intermediate_value_uIcc hc ht
  rw [h1]
  refine .inr (mem_iUnion.2 ⟨e.1, _, endParam_mem_bandRect e.2 (hsub hτ), Prod.ext ?_ rfl⟩)
  rw [hv τ (hsub hτ), hv s hs]

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- Points of the bands over one boundary point which are joined by a vertical segment of the bands
lie on ends with the same state. -/
theorem mem_ends_iff_of_segment [T2Space F]
    {T : Skein.StatedTangle (𝓡∂ 2) ((𝓡∂ 2).boundary F) ℤˣ} {x : F} (hx : x ∈ (𝓡∂ 2).boundary F)
    {t t' : ℝ}
    (h : ∀ u ∈ uIcc t t', (x, u) ∈ T.1.1) (l : ℤˣ) : (x, t) ∈ T.1.2 l ↔ (x, t') ∈ T.1.2 l := by
  refine T.mem_ends_iff_of_isPreconnected (V := (fun u => (x, u)) '' uIcc t t')
    (isPreconnected_uIcc.image _ (by fun_prop : Continuous fun u : ℝ => (x, u)).continuousOn) ?_
    (mem_image_of_mem _ left_mem_uIcc) (mem_image_of_mem _ right_mem_uIcc) l
  rintro _ ⟨u, hu, rfl⟩
  exact ⟨h u hu, TangleStack.mem_boundary_prod_real_iff.2 hx⟩

end Ends

variable {S : MarkedSurface} {G : SurfaceGluing S} {α : Canon.Skein.StatedTangle S.punctured}
  {β : ∀ k, Canon.Skein.Tangle (G.piece k).punctured} {T : StatedSurfaceTangle (𝓡∂ 2) S.punctured}
  {s : ∀ k, (β k).End → ℤˣ} {T₁ : ∀ k, StatedSurfaceTangle (𝓡∂ 2) (G.piece k).punctured}

/-- Points of the pieces with the same image are boundary points together. -/
theorem mem_boundary_of_proj_eq {f g : Fin G.numPieces} {x : (G.piece f).punctured}
    {y : (G.piece g).punctured} (h : G.proj f x = G.proj g y)
    (hx : x ∈ (𝓡∂ 2).boundary (G.piece f).punctured) :
    y ∈ (𝓡∂ 2).boundary (G.piece g).punctured := by
  have h1 := ((isCutMap G).mem_boundary_iff (sheet G f x)).1 (mem_boundary_sheet_iff.2 hx)
  refine mem_boundary_sheet_iff.1 (((isCutMap G).mem_boundary_iff (sheet G g y)).2 ?_)
  rwa [show sheetsProj G (sheet G g y) = sheetsProj G (sheet G f x) from h.symm]

/-- **Compatible states are lifts.**  Let the gluing be an official one, let bands `T` run along a
stated tangle `α`, and bands `T₁`, the preimage of `T`, along its inverse image `β` with the states
`s`.  The states are compatible with `α` in the sense of the proofs exactly when `T₁` is an official
lift of `T`. -/
theorem mem_lifts_iff {κ : Type*} {a b : κ → Set (Σ k, (G.piece k).punctured)}
    (hG : SurfaceGluing.IsGluing
      (fun k => Manifold.Orientation.ofOther (G.piece k).puncturedOrientation)
      (Manifold.Orientation.ofOther S.puncturedOrientation) a b fun x => G.proj x.1 x.2)
    (hT : IsBandsOf α T) (hβ : G.IsPreimage α.toTangle β)
    (h₁ : ∀ k, IsBandsOf ⟨β k, s k⟩ (T₁ k)) (hpre : QuantumTrace.IsPreimage hG T T₁) :
    T₁ ∈ QuantumTrace.lifts hG T ↔ G.IsCompatibleState α β s := by
  have hj := isCutMap G
  have pts : ∀ {k} {x : (G.piece k).punctured} {t : ℝ}, (x, t) ∈ (T₁ k).1.1 ↔
      (G.proj k x, t) ∈ T.1.1 := fun {k x t} => by rw [hpre k]; rfl
  have hsupp : ∀ k e, G.framedProj k ((β k).endPoint e) ∈ α.support := fun k e =>
    (hβ k).subset ((β k).endPoint_mem_support e)
  have lift : ∀ {k} {x : (G.piece k).punctured} {w : FramedPoint S.punctured}, w ∈ α.support →
      G.proj k x = w.proj.1 → x ∈ (𝓡∂ 2).boundary (G.piece k).punctured →
      ∃ e, ((β k).endPoint e).proj = (x, w.proj.2) := fun {k x w} hw hx hb => by
    obtain ⟨q, hq, hqw⟩ := Canon.SurfaceGluing.exists_framedProj_eq_over w k x hx
    obtain ⟨e, he⟩ := (β k).exists_endPoint_of_mem_support
      ((hβ k).symm.subset (by rw [mem_preimage, hqw]; exact hw)) (by rw [hq]; exact hb)
    exact ⟨e, by rw [he, hq]⟩
  constructor
  · rintro ⟨-, h2, h3⟩
    refine ⟨fun k e k' e' he => ?_, fun k e q he => ?_⟩
    · exact (T₁ k').eq_of_mem_ends ((h3 k k' _ _ _ (congrArg Prod.fst he) (congrArg Prod.snd he)).1
        (endPoint_mem (h₁ k) e)) (endPoint_mem (h₁ k') e')
    · refine T.eq_of_mem_ends ((h2 k _ _ ?_).1 (endPoint_mem (h₁ k) e)) ?_
      · have e1 : G.proj k ((β k).endPoint e).proj.1 = (α.endPoint q).proj.1 := congrArg Prod.fst he
        show G.proj k ((β k).endPoint e).proj.1 ∈ (𝓡∂ 2).boundary S.punctured
        rw [e1]
        exact α.isTangleBand.end_boundary q.1 q.2
      · show G.thickProj k ((β k).endPoint e).proj ∈ T.1.2 _
        rw [he]
        exact endPoint_mem hT q
  · rintro ⟨h1, h2⟩
    have key : ∀ f g l (p : (G.piece f).punctured × ℝ) (q : (G.piece g).punctured × ℝ),
        G.proj f p.1 = G.proj g q.1 → p.2 = q.2 → p ∈ (T₁ f).1.2 l → q ∈ (T₁ g).1.2 l := by
      intro f g l p q hpq hh hp
      obtain ⟨e, he, hex, hseg⟩ := exists_endPoint (h₁ f) hp
      have hqb := mem_boundary_of_proj_eq hpq ((T₁ f).fst_mem_of_mem_ends hp)
      have hex' : ((β f).endPoint e).proj.1 = p.1 := hex
      obtain ⟨e', he'⟩ := lift (x := q.1) (hsupp f e)
        (hpq.symm.trans (congrArg (G.proj f) hex'.symm)) hqb
      have hs : s f e = s g e' := h1 f e g e' (by
        rw [he']
        exact Prod.ext ((congrArg (G.proj f) hex').trans hpq) rfl)
      have h3 : ((β g).endPoint e').proj ∈ (T₁ g).1.2 (s g e') := endPoint_mem (h₁ g) e'
      rw [he', ← hs, show s f e = l from he] at h3
      refine (mem_ends_iff_of_segment hqb (fun u hu => ?_) l).2 h3
      rw [pts, ← hpq, ← pts]
      exact hseg u (hh ▸ hu)
    refine ⟨hpre, fun f l p hp => ⟨fun h => ?_, fun h => ?_⟩, fun f g l p q hpq hh =>
      ⟨key f g l p q hpq hh, key g f l q p hpq.symm hh.symm⟩⟩
    · obtain ⟨e, he, hex, hseg⟩ := exists_endPoint (h₁ f) h
      have hex' : G.proj f ((β f).endPoint e).proj.1 = G.proj f p.1 := congrArg (G.proj f) hex
      obtain ⟨q, hq⟩ := α.exists_endPoint_of_mem_support (hsupp f e) (by
        show G.proj f ((β f).endPoint e).proj.1 ∈ (𝓡∂ 2).boundary S.punctured
        rwa [hex'])
      have h3 := endPoint_mem hT q
      rw [← h2 f e q (congrArg (·.proj) hq.symm), show s f e = l from he, hq] at h3
      refine (mem_ends_iff_of_segment hp (fun u hu => pts.1 (hseg u hu)) l).2 ?_
      show (G.proj f p.1, _) ∈ T.1.2 l
      rw [← hex']
      exact h3
    · obtain ⟨q, hq, hqx, hseg⟩ := exists_endPoint hT h
      have hpb := mem_boundary_sheet_iff.1 (hj.mem_boundary (sheet G f p.1) hp)
      obtain ⟨e, he⟩ := lift (x := p.1) (α.endPoint_mem_support q) hqx.symm hpb
      have h3 : ((β f).endPoint e).proj ∈ (T₁ f).1.2 (s f e) := endPoint_mem (h₁ f) e
      rw [h2 f e q (by rw [he]; exact Prod.ext hqx.symm rfl), hq, he] at h3
      exact (mem_ends_iff_of_segment hpb (fun u hu => pts.2 (hseg u hu)) l).2 h3

end Published2.Links.SurfaceGluing
