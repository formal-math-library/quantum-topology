import Canon.Lemmas.Links2.Proofs.Clasper.Stacking

/-!
# String links given by their shadows and heights

The proofs write a string link in the cylinder `S × [0, 1]` over a surface by the shadows of its
arcs, paths in the surface, and by their heights, `Canon.SurfaceStringLink.IsProfile`. Such families
of paths and heights are the coordinates of the official string links `Clasper.StringLink`.

## Main results

* `Published2.Links.Clasper.isProfile_iff`: paths and heights form a profile exactly when they are
  the two coordinates of the arcs of a string link.
-/

open Set
open scoped Manifold ContDiff

namespace Published2.Links.Clasper

open _root_.Clasper
open Canon.SurfaceStringLink (IsProfile cylinderPoint)

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2)) H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] {n : ℕ} {x : Fin n → S}

/-- The points under a string link lie in the interior of the surface: its arcs do not end at
corners of the cylinder, where every direction is tangent to the boundary. -/
theorem isInteriorPoint_of_stringLink (γ : StringLink I x) (i : Fin n) :
    I.IsInteriorPoint (x i) := by
  refine (I.isInteriorPoint_iff_not_isBoundaryPoint _).2 fun hb => ?_
  obtain ⟨f, hf, hf0, hne⟩ := γ.arc_transverse' i 0 (Or.inl rfl)
  refine hne ?_
  rw [show (fun s => f (γ.arc i s)) = f ∘ γ.arc i from rfl,
    mfderiv_comp (0 : unitInterval) (hf.mdifferentiableAt (by simp))
      ((γ.arc_contMDiff i).mdifferentiableAt (by simp)), γ.arc_zero i]
  rw [mfderiv_eq_zero_of_corner hf hf0 hb (Or.inl rfl)]
  exact ContinuousLinearMap.zero_comp _

/-- Whether paths and heights form a profile depends on their values on `[0, 1]` only. -/
theorem IsProfile.congr {p q : Fin n → ℝ → S} {h k : Fin n → ℝ → ℝ} (P : IsProfile I x p h)
    (hp : ∀ i, EqOn (q i) (p i) (Icc 0 1)) (hh : ∀ i, EqOn (k i) (h i) (Icc 0 1)) :
    IsProfile I x q k where
  shadow_smooth i := (P.shadow_smooth i).congr (hp i)
  height_smooth i := (P.height_smooth i).congr (hh i)
  shadow_interior i t ht := hp i ht ▸ P.shadow_interior i t ht
  shadow_zero i := (hp i (by simp)).trans (P.shadow_zero i)
  shadow_one i := (hp i (by simp)).trans (P.shadow_one i)
  height_mem i t ht := hh i (Ioo_subset_Icc_self ht) ▸ P.height_mem i t ht
  height_zero i := (hh i (by simp)).trans (P.height_zero i)
  height_one i := (hh i (by simp)).trans (P.height_one i)
  height_deriv_zero i := by
    rw [derivWithin_congr (hh i) (hh i (by simp))]
    exact P.height_deriv_zero i
  height_deriv_one i := by
    rw [derivWithin_congr (hh i) (hh i (by simp))]
    exact P.height_deriv_one i
  velocity i t ht := by
    rw [derivWithin_congr (hh i) (hh i ht), mfderivWithin_congr (fun s hs => hp i hs) (hp i ht)]
    refine (P.velocity i t ht).imp_right fun h0 h1 => h0 ?_
    exact h1
  injective i j s hs t ht h1 h2 := by
    rw [hp i hs, hp j ht] at h1
    rw [hh i hs, hh j ht] at h2
    exact P.injective i j s hs t ht h1 h2

/-- **Profiles are string links.** Paths `p` in the surface and heights `h` form a profile over the
points `x` exactly when some string link over `x` has the arcs `t ↦ (p i t, h i t)`. -/
theorem isProfile_iff [IsManifold I ∞ S] [T2Space S] {p : Fin n → ℝ → S} {h : Fin n → ℝ → ℝ} :
    IsProfile I x p h ↔ ∃ γ : StringLink I x, ∀ i (t : unitInterval),
      (γ.arc i t).1 = p i t ∧ ((γ.arc i t).2 : ℝ) = h i t := by
  constructor
  · intro P
    have hx : ∀ i, I.IsInteriorPoint (x i) := fun i =>
      P.shadow_zero i ▸ P.shadow_interior i 0 (by simp)
    let L : Canon.SurfaceStringLink I x :=
      { toProperLink := ⟨fun i => i.elim0, _, P.isProperLinkFamily _⟩
        arc_zero := fun i => Prod.ext (P.shadow_zero i) (by simp [cylinderPoint, P.height_zero])
        arc_one := fun i => Prod.ext (P.shadow_one i) (by simp [cylinderPoint, P.height_one]) }
    exact ⟨stringLinkEquiv.symm (CylinderLink.ofSurface hx L), fun i t =>
      ⟨rfl, Canon.SurfaceStringLink.cylinderPoint_height _ (P.mapsTo i t.2)⟩⟩
  · rintro ⟨γ, hγ⟩
    let L := (stringLinkEquiv γ).toSurface
    have harc : ∀ i, ∀ t (ht : t ∈ Icc (0 : ℝ) 1), L.toProperLink.arc i t = γ.arc i ⟨t, ht⟩ :=
      fun i t ht => congrArg (γ.arc i) (projIcc_of_mem _ ht)
    refine IsProfile.congr (Canon.SurfaceStringLink.isProfile_of_isProperLinkFamily
      (isInteriorPoint_of_stringLink γ) L.toProperLink.isProperLinkFamily L.arc_zero L.arc_one)
      (fun i t ht => ?_) fun i t ht => ?_
    · exact (hγ i ⟨t, ht⟩).1.symm.trans (congrArg Prod.fst (harc i t ht)).symm
    · exact (hγ i ⟨t, ht⟩).2.symm.trans
        (congrArg (fun q : S × unitInterval => (q.2 : ℝ)) (harc i t ht)).symm

end Published2.Links.Clasper
