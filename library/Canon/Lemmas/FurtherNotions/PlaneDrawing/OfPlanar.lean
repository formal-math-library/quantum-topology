import Canon.Lemmas.Graph.PlanarRotation
import Canon.Lemmas.FurtherNotions.PlaneDrawing.GenusZeroArcs

/-!
# A planar multigraph has a drawing in the plane

A multigraph that is planar in the combinatorial sense of `Graph.IsPlanar`, by a rotation system
with Euler characteristic two on each component, is drawn in the plane without crossing edges.
The rotation system is a map of genus zero, and its curves (`exists_arcs_of_genusZero`) are
the edges of the drawing; the vertices that meet no edge are placed outside a disc that contains
the curves.

## Main results

* `FurtherNotions.exists_arcs_of_isPlanar`: the drawing.
-/

open Set Graph CombinatorialMapB

noncomputable section

namespace FurtherNotions

variable {α β : Type*}

/-- Finitely many curves lie in a disc. -/
theorem IsArcSystem.exists_norm_lt {ι : Type*} {S : Set ι} {γ : ι → ℝ → ℂ} (h : IsArcSystem S γ)
    (hS : S.Finite) : ∃ R : ℝ, ∀ i ∈ S, ∀ t ∈ Icc (0 : ℝ) 1, ‖γ i t‖ < R := by
  have hc : IsCompact (⋃ i ∈ S, γ i '' Icc 0 1) := hS.isCompact_biUnion fun i hi =>
    isCompact_Icc.image_of_continuousOn (h.continuousOn i hi)
  obtain ⟨R, hR⟩ := hc.isBounded.subset_ball 0
  exact ⟨R, fun i hi t ht => mem_ball_zero_iff.1
    (hR (mem_biUnion hi (mem_image_of_mem _ ht)))⟩

/-- **A planar multigraph has a drawing in the plane.** -/
theorem exists_arcs_of_isPlanar {G : Graph α β} (hG : G.IsPlanar) :
    ∃ (point : α → ℂ) (arc : β → ℝ → ℂ), InjOn point G.vertexSet ∧
      (∀ e ∈ G.edgeSet, ContinuousOn (arc e) (Icc 0 1)) ∧
      (∀ e ∈ G.edgeSet, ∃ x y, G.IsLink e x y ∧ arc e 0 = point x ∧ arc e 1 = point y) ∧
      (∀ e ∈ G.edgeSet, ∀ f ∈ G.edgeSet, ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
        arc e s = arc f t → e = f ∧ s = t) ∧
      ∀ e ∈ G.edgeSet, ∀ s ∈ Ioo (0 : ℝ) 1, ∀ x ∈ G.vertexSet, arc e s ≠ point x := by
  classical
  obtain ⟨hV, hE, base, σ, ⟨hlink, hbase, hcyc⟩, heuler⟩ := hG
  have := hE.to_subtype
  have := hV.to_subtype
  have hflip : ∀ d, G.dartFlip (G.dartFlip d) = d := fun d => Prod.ext rfl (Bool.not_not d.2)
  have hflip' : ∀ d, G.dartFlip d ≠ d := fun d h =>
    Bool.not_ne_self d.2 (congrArg Prod.snd h)
  have hedges : numOrbits ({G.dartFlip} : Set (Equiv.Perm (↥G.edgeSet × Bool))) =
      G.edgeSet.ncard := numOrbits_prodCongr_boolNot _
  obtain ⟨γ, hγ, hend⟩ := exists_arcs_of_genusZero (σ := σ) (α := G.dartFlip) hflip hflip'
    (by rw [hedges]; exact heuler) (T := {d | d.2 = false}) fun d => by
      change (!d.2) = false ↔ ¬d.2 = false
      cases d.2 <;> simp
  -- the point at which a dart ends
  let q : ↥G.edgeSet × Bool → ℂ := fun d => γ (d.1, false) (endParam d.2)
  have hq : ∀ d d', q d = q d' ↔ base d = base d' := by
    intro d d'
    have h1 : ∀ d : ↥G.edgeSet × Bool,
        (if d.2 then G.dartFlip (d.1, false) else (d.1, false)) = d := by
      rintro ⟨e, _ | _⟩ <;> rfl
    have h2 := hend (d.1, false) rfl (d'.1, false) rfl d.2 d'.2
    rw [h1, h1] at h2
    refine h2.trans ⟨fun h3 => ?_, hcyc d d'⟩
    obtain ⟨i, rfl⟩ := h3.exists_nat_pow_eq
    clear h2
    induction i with
    | zero => rfl
    | succ i ih => rw [pow_succ', Equiv.Perm.mul_apply, hbase]; exact ih ⟨i, rfl⟩
  obtain ⟨R, hR⟩ := hγ.exists_norm_lt (Set.toFinite _)
  obtain ⟨f, hf⟩ := Countable.exists_injective_nat ↥G.vertexSet
  let point : α → ℂ := fun x =>
    if hx : ∃ d, base d = x then q hx.choose else
      if hx : x ∈ G.vertexSet then ((|R| + f ⟨x, hx⟩ : ℝ) : ℂ) else 0
  have hpoint : ∀ d, point (base d) = q d := fun d => by
    have hx : ∃ d', base d' = base d := ⟨d, rfl⟩
    rw [show point (base d) = q hx.choose from dif_pos hx, hq]
    exact hx.choose_spec
  have hfar : ∀ x (hx : x ∈ G.vertexSet), (¬∃ d, base d = x) →
      point x = ((|R| + f ⟨x, hx⟩ : ℝ) : ℂ) := fun x hx h => by
    rw [show point x = _ from dif_neg h, dif_pos hx]
  have hfar_ne : ∀ x ∈ G.vertexSet, (¬∃ d, base d = x) → ∀ d : ↥G.edgeSet × Bool, d.2 = false →
      ∀ t ∈ Icc (0 : ℝ) 1, γ d t ≠ point x := by
    intro x hx h d hd t ht hdt
    have h1 := hR d hd t ht
    rw [hdt, hfar x hx h, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity)] at h1
    have := le_abs_self R
    have : (0 : ℝ) ≤ f ⟨x, hx⟩ := by positivity
    linarith
  refine ⟨point, fun e => if he : e ∈ G.edgeSet then γ (⟨e, he⟩, false) else 0, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx y hy hxy
    by_cases h1 : ∃ d, base d = x <;> by_cases h2 : ∃ d, base d = y
    · obtain ⟨d, rfl⟩ := h1
      obtain ⟨d', rfl⟩ := h2
      rwa [hpoint, hpoint, hq] at hxy
    · obtain ⟨d, rfl⟩ := h1
      rw [hpoint] at hxy
      exact absurd hxy (hfar_ne y hy h2 (d.1, false) rfl _ (endParam_mem _))
    · obtain ⟨d, rfl⟩ := h2
      rw [hpoint] at hxy
      exact absurd hxy.symm (hfar_ne x hx h1 (d.1, false) rfl _ (endParam_mem _))
    · rw [hfar x hx h1, hfar y hy h2, Complex.ofReal_inj, add_right_inj, Nat.cast_inj] at hxy
      exact congrArg Subtype.val (hf hxy)
  · intro e he
    simp only [dif_pos he]
    exact hγ.continuousOn _ rfl
  · intro e he
    simp only [dif_pos he]
    exact ⟨_, _, hlink ⟨e, he⟩, (hpoint (⟨e, he⟩, false)).symm, (hpoint (⟨e, he⟩, true)).symm⟩
  · intro e he f hf s hs t ht hst
    simp only [dif_pos he, dif_pos hf] at hst
    obtain ⟨h1, h2⟩ := hγ.inj _ rfl _ rfl s hs t ht hst
    exact ⟨congrArg (fun d => d.1.1) h1, h2⟩
  · intro e he s hs x hx hsx
    simp only [dif_pos he] at hsx
    by_cases h1 : ∃ d, base d = x
    · obtain ⟨d, rfl⟩ := h1
      rw [hpoint] at hsx
      have h2 := (hγ.inj (⟨e, he⟩, false) rfl (d.1, false) rfl s hs _ (endParam_mem d.2) hsx).2
      have h3 : ∀ b, endParam b ∉ Ioo (0 : ℝ) 1 := fun b => by cases b <;> simp [endParam]
      exact h3 _ (h2 ▸ hs)
    · exact hfar_ne x hx h1 _ rfl s (Ioo_subset_Icc_self hs) hsx

end FurtherNotions
