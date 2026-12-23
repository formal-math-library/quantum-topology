/-
Tangles in a slab with fixed vertical lines as string links in a thickened punctured plane.
-/
import Canon.Clasper.TrivialStringLink
import Canon.Lemmas.Clasper.SweptLink
import Canon.Lemmas.Manifold.Orientation.OpensMap
import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.BoxMove.AmbientMotion

/-!
# Straight tangles in a slab

A `Canon.SlabTangle n h` has `n` arcs in the slab `ℝ² × [0, 1]` that miss `h` fixed vertical lines.
It is a string link in the thickened surface over the plane without the `h` feet of the lines.  The
tangle is straight, `Canon.SlabTangle.IsStraight`, when this string link is the trivial one,
`Clasper.StringLink.IsTrivial`, and each arc has the height as its parameter; the official notion
leaves the parameter free.

## Main definitions and results

* `Published3.Links.restrictLinkOpens`: a link of arcs over an open subset.
* `Published3.Links.slabStringLink`: the string link of a tangle in the slab.
* `Published3.Links.isStraight_iff_isTrivial`: the straight tangle and the trivial string link.
* `Published3.Links.isTrivial_slabStringLink_iff_exists_isStraight`: the string link is trivial
  exactly when the tangle is straight up to the parameters of its arcs.
-/

open Set TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace Published3.Links

section Restrict

variable {a : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {P : Fin a × Bool → F × unitInterval}

/-- The inclusion of the thickened open subset. -/
def thickenedVal (U : Opens F) (q : U × unitInterval) : F × unitInterval := (q.1, q.2)

/-- The inclusion of the thickened open subset is smooth. -/
theorem contMDiff_thickenedVal (U : Opens F) :
    ContMDiff (𝓘(ℝ, F).prod (𝓡∂ 1)) (𝓘(ℝ, F).prod (𝓡∂ 1)) ∞ (thickenedVal U) :=
  (contMDiff_subtype_val.comp contMDiff_fst).prodMk contMDiff_snd

/-- The boundary of the thickened open subset is its part of the boundary. -/
theorem thickenedVal_mem_boundary_iff (U : Opens F) (q : U × unitInterval) :
    thickenedVal U q ∈ (𝓘(ℝ, F).prod (𝓡∂ 1)).boundary (F × unitInterval) ↔
      q ∈ (𝓘(ℝ, F).prod (𝓡∂ 1)).boundary (U × unitInterval) := by
  rw [ModelWithCorners.boundary_prod, ModelWithCorners.boundary_prod,
    ModelWithCorners.Boundaryless.boundary_eq_empty (I := 𝓘(ℝ, F)) (M := F),
    ModelWithCorners.Boundaryless.boundary_eq_empty (I := 𝓘(ℝ, F)) (M := U)]
  exact or_congr (and_congr Iff.rfl Iff.rfl) (and_congr Iff.rfl Iff.rfl)

/-- A link of arcs in a thickened normed space, all of whose arcs lie over an open subset `U`, as a
link in the thickened `U`. -/
def restrictLinkOpens (γ : Clasper.Link (𝓘(ℝ, F).prod (𝓡∂ 1)) (F × unitInterval) P 0) (U : Opens F)
    (hU : ∀ i t, (γ.arc i t).1 ∈ U) {P' : Fin a × Bool → U × unitInterval}
    (hP : ∀ e, thickenedVal U (P' e) = P e) :
    Clasper.Link (𝓘(ℝ, F).prod (𝓡∂ 1)) (U × unitInterval) P' 0 :=
  have hinj : Function.Injective (thickenedVal U) := fun q q' h =>
    Prod.ext (Subtype.ext (congrArg (fun p : F × unitInterval => p.1) h))
      (congrArg (fun p : F × unitInterval => p.2) h)
  have hsm : ∀ i, ContMDiff (𝓡∂ 1) (𝓘(ℝ, F).prod (𝓡∂ 1)) ∞
      fun t => ((⟨(γ.arc i t).1, hU i t⟩, (γ.arc i t).2) : U × unitInterval) := fun i =>
    (Manifold.contMDiff_opens_iff.2 (contMDiff_fst.comp (γ.arc_contMDiff i))).prodMk
      (contMDiff_snd.comp (γ.arc_contMDiff i))
  { toLink := Clasper.Link.noCircles
    arc := fun i t => (⟨(γ.arc i t).1, hU i t⟩, (γ.arc i t).2)
    arc_zero' := fun i => hinj ((γ.arc_zero i).trans (hP _).symm)
    arc_one' := fun i => hinj ((γ.arc_one i).trans (hP _).symm)
    arc_contMDiff' := hsm
    arc_mfderiv_ne_zero' := fun i t h0 => by
      refine γ.arc_mfderiv_ne_zero i t ?_
      have h := mfderiv_comp t ((contMDiff_thickenedVal U).mdifferentiableAt (by simp))
        ((hsm i).mdifferentiableAt (by simp))
      rw [h0] at h
      exact h.trans (ContinuousLinearMap.comp_zero _)
    arc_injective' := fun i i' t t' h => γ.arc_injective (congrArg (thickenedVal U) h)
    arc_ne_circle' := fun _ _ j => j.elim0
    arc_mem_boundary_iff' := fun i t =>
      (thickenedVal_mem_boundary_iff U _).symm.trans (γ.arc_mem_boundary_iff i t)
    arc_transverse' := fun i t ht => by
      obtain ⟨f, hf, hb, hd⟩ := γ.arc_transverse' i t ht
      exact ⟨f ∘ thickenedVal U, hf.comp (contMDiff_thickenedVal U),
        fun q hq => hb _ ((thickenedVal_mem_boundary_iff U q).2 hq), hd⟩
    circle_mem_interior' := fun j => j.elim0 }

end Restrict

variable {n h : ℕ}

/-- The plane without the feet of the fixed lines. -/
def slabPlane (n h : ℕ) : Opens (EuclideanSpace ℝ (Fin 2)) :=
  ⟨(range fun j : Fin h => !₂[((n + j : ℕ) : ℝ) + 1, 0])ᶜ, (finite_range _).isClosed.isOpen_compl⟩

/-- A point of space lies over the plane without the feet of the fixed lines exactly when it lies
on no fixed line. -/
theorem mem_slabPlane_iff {p : EuclideanSpace ℝ (Fin 3)} :
    !₂[p 0, p 1] ∈ slabPlane n h ↔ p ∉ Canon.fixedLines n h := by
  refine not_congr (exists_congr fun j => ⟨fun e => ?_, fun e => ?_⟩)
  · exact ⟨(congrFun (congrArg WithLp.ofLp e) 0).symm, (congrFun (congrArg WithLp.ofLp e) 1).symm⟩
  · simp only [e.1, e.2]

/-- The feet of the arcs lie off the feet of the fixed lines. -/
theorem slabPoint_mem (i : Fin n) : !₂[(i : ℝ) + 1, 0] ∈ slabPlane n h := by
  refine (mem_slabPlane_iff (p := !₂[(i : ℝ) + 1, 0, 0])).2 ?_
  rintro ⟨j, hj, -⟩
  have h1 : ((i : ℕ) : ℝ) = ((n + j : ℕ) : ℝ) := by simpa using hj
  have h2 : (i : ℕ) = n + j := by exact_mod_cast h1
  omega

/-- The feet of the arcs, as points of the plane without the feet of the fixed lines. -/
def slabPoint (n h : ℕ) (i : Fin n) : slabPlane n h := ⟨!₂[(i : ℝ) + 1, 0], slabPoint_mem i⟩

/-- The derivative of a coordinate of a curve is the coordinate of the derivative. -/
theorem deriv_coord {m : ℕ} {f : ℝ → EuclideanSpace ℝ (Fin m)} {t : ℝ}
    (hf : DifferentiableAt ℝ f t) (k : Fin m) : deriv (fun s => f s k) t = deriv f t k :=
  ((EuclideanSpace.proj k : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t
    hf.hasDerivAt).deriv

/-- At the ends of the interval an arc of a tangle runs over its foot at the height of the time. -/
theorem slabTangle_end (γ : Canon.SlabTangle n h) (i : Fin n) {t : ℝ} (ht : t = 0 ∨ t = 1) :
    γ.toFun i t = !₂[(i : ℝ) + 1, 0, t] := by
  obtain ⟨δ, hδ, hv⟩ := γ.vertical
  exact hv i t (by rcases ht with rfl | rfl; exacts [Or.inl hδ, Or.inr (by linarith)])

/-- The height of an arc of a tangle is `0` or `1` exactly at its ends. -/
theorem slabTangle_height_iff (γ : Canon.SlabTangle n h) (i : Fin n) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : (γ.toFun i t 2 = 0 ∨ γ.toFun i t 2 = 1) ↔ t = 0 ∨ t = 1 := by
  refine ⟨fun hh => ?_, fun h => by simpa [slabTangle_end γ i h] using h⟩
  by_contra hne
  rw [not_or] at hne
  have hm := γ.mem_slab i t ⟨lt_of_le_of_ne ht.1 (Ne.symm hne.1), lt_of_le_of_ne ht.2 hne.2⟩
  rcases hh with hh | hh
  exacts [hm.1.ne' hh, hm.2.ne hh]

/-- The heights of the arcs of a tangle lie in the interval. -/
theorem slabTangle_height_mem (γ : Canon.SlabTangle n h) (i : Fin n) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : γ.toFun i t 2 ∈ Icc (0 : ℝ) 1 := by
  by_cases h : t = 0 ∨ t = 1
  · rcases h with rfl | rfl <;> simp [slabTangle_end γ i]
  · rw [not_or] at h
    exact Ioo_subset_Icc_self (γ.mem_slab i t
      ⟨lt_of_le_of_ne ht.1 (Ne.symm h.1), lt_of_le_of_ne ht.2 h.2⟩)

/-- The height of an arc of a tangle increases with the time at its ends. -/
theorem deriv_slabTangle_height (γ : Canon.SlabTangle n h) (i : Fin n) {t : ℝ}
    (ht : t = 0 ∨ t = 1) : deriv (fun s => γ.toFun i s 2) t = 1 := by
  obtain ⟨δ, hδ, hv⟩ := γ.vertical
  have he : (fun s => γ.toFun i s 2) =ᶠ[nhds t] id := by
    rcases ht with rfl | rfl
    · filter_upwards [eventually_lt_nhds hδ] with s hs
      simp [hv i s (Or.inl hs)]
    · filter_upwards [eventually_gt_nhds (show 1 - δ < (1 : ℝ) by linarith)] with s hs
      simp [hv i s (Or.inr hs)]
  rw [he.deriv_eq, deriv_id]

/-- The shadow of an arc of a tangle in the plane is smooth. -/
theorem contDiff_slabShadow (γ : Canon.SlabTangle n h) (i : Fin n) : ContDiff ℝ ∞ fun t =>
    (!₂[γ.toFun i t 0, γ.toFun i t 1] : EuclideanSpace ℝ (Fin 2)) :=
  contDiff_euclidean.2 fun k => by
    fin_cases k
    · exact contDiff_euclidean.1 (γ.smooth i) 0
    · exact contDiff_euclidean.1 (γ.smooth i) 1

/-- The link in the thickened plane of a tangle in the slab, without regard to the fixed lines. -/
def slabCurves (γ : Canon.SlabTangle n h) :=
  Clasper.ofCurves (F := EuclideanSpace ℝ (Fin 2))
    (fun i t => !₂[γ.toFun i t 0, γ.toFun i t 1]) (fun i t => γ.toFun i t 2)
    (contDiff_slabShadow γ) (fun i => contDiff_euclidean.1 (γ.smooth i) 2)
    (fun i t ht => slabTangle_height_mem γ i ht)
    (fun i t ht => by
      by_contra hc
      rw [not_or, not_not, not_not] at hc
      have hd := ((γ.smooth i).differentiable (by simp)).differentiableAt (x := t)
      have hq := ((contDiff_slabShadow γ i).differentiable (by simp)).differentiableAt (x := t)
      refine γ.deriv_ne_zero i t ht ?_
      ext k
      fin_cases k
      · exact (deriv_coord hd 0).symm.trans ((deriv_coord hq 0).trans (by rw [hc.1]; rfl))
      · exact (deriv_coord hd 1).symm.trans ((deriv_coord hq 1).trans (by rw [hc.1]; rfl))
      · exact (deriv_coord hd 2).symm.trans hc.2)
    (fun i i' t ht t' ht' hq hu => γ.injective i i' t ht t' ht' (by
      ext k
      fin_cases k
      · exact congrFun (congrArg WithLp.ofLp hq) 0
      · exact congrFun (congrArg WithLp.ofLp hq) 1
      · exact hu))
    (fun i t ht => slabTangle_height_iff γ i ht)
    (fun i => by rw [deriv_slabTangle_height γ i (Or.inl rfl)]; exact one_ne_zero)
    (fun i => by rw [deriv_slabTangle_height γ i (Or.inr rfl)]; exact one_ne_zero)

/-- A tangle in the slab with `h` fixed lines, as a string link in the thickened surface over the
plane without the `h` feet of the lines. -/
def slabStringLink (γ : Canon.SlabTangle n h) :
    Clasper.StringLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (slabPoint n h) :=
  restrictLinkOpens (slabCurves γ) (slabPlane n h)
    (fun i t => mem_slabPlane_iff.2 (γ.avoids i t t.2)) fun e => by
      obtain ⟨i, b⟩ := e
      cases b
      · refine Prod.ext ?_ ?_
        · simp [thickenedVal, slabPoint, slabTangle_end γ i]
        · simp [thickenedVal, slabTangle_end γ i]
      · refine Prod.ext ?_ ?_
        · simp [thickenedVal, slabPoint, slabTangle_end γ i]
        · simp [thickenedVal, slabTangle_end γ i]

/-- A point of an arc of the string link of a tangle lies over the foot of the arc exactly when the
point of the tangle lies on the vertical line over the foot. -/
theorem slabStringLink_arc_eq_iff (γ : Canon.SlabTangle n h) (i : Fin n) (t s : unitInterval) :
    (slabStringLink γ).arc i t = (slabPoint n h i, s) ↔
      γ.toFun i t = !₂[(i : ℝ) + 1, 0, (s : ℝ)] := by
  have hm := fun s : unitInterval => (slabTangle_height_mem γ i s.2)
  constructor
  · intro e
    have h1 := congrArg (fun q : slabPlane n h × unitInterval => (q.1 : EuclideanSpace ℝ (Fin 2))) e
    have h2 := congrArg (fun q : slabPlane n h × unitInterval => (q.2 : ℝ)) e
    ext k
    fin_cases k
    · exact congrFun (congrArg WithLp.ofLp h1) 0
    · exact congrFun (congrArg WithLp.ofLp h1) 1
    · exact (Clasper.coe_projIcc_of_mem (hm t)).symm.trans h2
  · intro e
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · show !₂[γ.toFun i t 0, γ.toFun i t 1] = !₂[(i : ℝ) + 1, 0]
      simp [e]
    · show (projIcc (0 : ℝ) 1 zero_le_one (γ.toFun i t 2) : ℝ) = s
      rw [Clasper.coe_projIcc_of_mem (hm t), e]
      rfl

/-- **The trivial string link.**  The string link of a tangle in the slab is trivial in the official
sense exactly when each arc covers the vertical segment over its foot. -/
theorem isTrivial_slabStringLink_iff (γ : Canon.SlabTangle n h) :
    (slabStringLink γ).IsTrivial ↔
      ∀ i, γ.toFun i '' Icc 0 1 = (fun s : ℝ => !₂[(i : ℝ) + 1, 0, s]) '' Icc 0 1 := by
  refine forall_congr' fun i => ⟨fun H => Subset.antisymm ?_ ?_, fun H => Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨t, ht, rfl⟩
    have hq : (slabStringLink γ).arc i ⟨t, ht⟩ ∈ {slabPoint n h i} ×ˢ univ := H ▸ mem_range_self _
    exact ⟨_, ((slabStringLink γ).arc i ⟨t, ht⟩).2.2,
      ((slabStringLink_arc_eq_iff γ i ⟨t, ht⟩ _).1 (Prod.ext hq.1 rfl)).symm⟩
  · rintro _ ⟨s, hs, rfl⟩
    have hq : (slabPoint n h i, (⟨s, hs⟩ : unitInterval)) ∈ range ((slabStringLink γ).arc i) :=
      H ▸ ⟨rfl, mem_univ _⟩
    obtain ⟨t, ht⟩ := hq
    exact ⟨t, t.2, (slabStringLink_arc_eq_iff γ i t _).1 ht⟩
  · rintro _ ⟨t, rfl⟩
    obtain ⟨s, hs, e⟩ := H ▸ mem_image_of_mem (γ.toFun i) t.2
    rw [(slabStringLink_arc_eq_iff γ i t ⟨s, hs⟩).2 e.symm]
    exact ⟨rfl, mem_univ _⟩
  · rintro ⟨q, s⟩ ⟨rfl, -⟩
    obtain ⟨t, ht, e⟩ := H ▸ mem_image_of_mem (fun s : ℝ => !₂[(i : ℝ) + 1, 0, s]) s.2
    exact ⟨⟨t, ht⟩, (slabStringLink_arc_eq_iff γ i ⟨t, ht⟩ s).2 e⟩

/-- **The straight tangle.**  A tangle in the slab is straight exactly when its string link is
trivial in the official sense and the parameter of each arc is the height. -/
theorem isStraight_iff_isTrivial (γ : Canon.SlabTangle n h) :
    γ.IsStraight ↔ (slabStringLink γ).IsTrivial ∧
      ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, γ.toFun i t 2 = t := by
  rw [isTrivial_slabStringLink_iff]
  refine ⟨fun H => ⟨fun i => image_congr (H i), fun i t ht => by rw [H i t ht]; rfl⟩,
    fun H i t ht => ?_⟩
  obtain ⟨s, -, e⟩ := H.1 i ▸ mem_image_of_mem (γ.toFun i) ht
  have hs : s = t := by
    rw [← H.2 i t ht, ← e]
    rfl
  rw [← e, hs]

/-- The string link of a tangle is trivial exactly when the tangle covers the same points as a
straight tangle, arc by arc. -/
theorem isTrivial_slabStringLink_iff_exists_isStraight (γ : Canon.SlabTangle n h) :
    (slabStringLink γ).IsTrivial ↔ ∃ σ : Canon.SlabTangle n h, σ.IsStraight ∧
      ∀ i, γ.toFun i '' Icc 0 1 = σ.toFun i '' Icc 0 1 := by
  rw [isTrivial_slabStringLink_iff]
  constructor
  · intro H
    obtain ⟨σ, hσ⟩ := Canon.SlabTangle.exists_isStraight n h
    exact ⟨σ, hσ, fun i => (H i).trans (image_congr (hσ i)).symm⟩
  · rintro ⟨σ, hσ, H⟩ i
    exact (H i).trans (image_congr (hσ i))

end Published3.Links
