/-
Fine triangulations of cut-open surfaces.
-/
import Canon.Lemmas.FurtherTheory.RegionGleam.FineSurface
import Canon.Lemmas.FurtherTheory.RegionGleam.SheetChart
import Canon.Lemmas.HandleCalculus.LineField.Transition

/-!
# Fine triangulations

A cut-open surface covered by finitely many sheet charts has a triangulation in which the faces
meeting the closed star of each vertex lie in one chart, with the coordinate in the sheet affine on
each of them, in which given interior points are vertices apart from each other and from the
boundary, and in which a face on boundary vertices is a boundary face.

## Main results

* `FurtherTheory.RegionGleam.isSurfaceComplex`: combinatorial surfaces are surfaces.
* `FurtherTheory.RegionGleam.exists_fineTriangulation`: the triangulation.
* `FurtherTheory.RegionGleam.ncard_triangles_boundary`,
  `FurtherTheory.RegionGleam.ncard_triangles_interior`: the triangles at an edge.
-/

noncomputable section

open Set Metric Filter Topology Geometry Geometry.SimplicialComplex

namespace FurtherTheory.RegionGleam

open HandleCalculus HandleCalculus.LineField

section Surface

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {K : SimplicialComplex ℝ V}
  {e : Finset V}

/-- A boundary edge is in one triangle. -/
theorem ncard_triangles_boundary (he2 : e.card = 2)
    (he : e ∈ (K.boundary 2).faces) : {w | w ∈ K.faces ∧ e ⊆ w ∧ w.card = 3}.ncard = 1 := by
  obtain ⟨-, r, -, her, hr2, w, hw, huniq⟩ := he
  obtain rfl : e = r := Finset.eq_of_subset_of_card_le her (by omega)
  exact ncard_eq_one.2 ⟨w, eq_singleton_iff_unique_mem.2 ⟨hw, huniq⟩⟩

/-- An edge that is in one triangle is a boundary edge. -/
theorem mem_boundary_of_ncard (he : e ∈ K.faces) (he2 : e.card = 2)
    (h : {w | w ∈ K.faces ∧ e ⊆ w ∧ w.card = 3}.ncard = 1) : e ∈ (K.boundary 2).faces := by
  obtain ⟨w, hw⟩ := ncard_eq_one.1 h
  exact ⟨he, e, he, subset_rfl, he2, w, eq_singleton_iff_unique_mem.1 hw⟩

/-- Another edge is in two triangles. -/
theorem ncard_triangles_interior (hK : IsSurfaceComplex K) (he : e ∈ K.faces) (he2 : e.card = 2)
    (hb : e ∉ (K.boundary 2).faces) : {w | w ∈ K.faces ∧ e ⊆ w ∧ w.card = 3}.ncard = 2 := by
  obtain ⟨t, ht, het, h3⟩ := hK.exists_triangle e he
  have hne : {w | w ∈ K.faces ∧ e ⊆ w ∧ w.card = 3}.Nonempty := ⟨t, ht, het, h3⟩
  exact le_antisymm (hK.ncard_triangles e he he2) (Nat.succ_le_of_lt (lt_of_le_of_ne
    ((ncard_pos (hK.finite.subset fun w hw => hw.1)).2 hne)
      fun h => hb (mem_boundary_of_ncard he he2 h.symm)))

/-- A combinatorial surface with boundary is a surface complex. -/
theorem isSurfaceComplex [DecidableEq V] (hK : K.IsCombinatorialManifoldWithBoundary 2) :
    IsSurfaceComplex K := by
  have hset : ∀ v w : V, {t | t ∈ K.faces ∧ t.card = 3 ∧ v ∈ t ∧ w ∈ t} =
      {t | t ∈ K.faces ∧ {v, w} ⊆ t ∧ t.card = 3} := fun v w => by
    ext t
    simp only [mem_ofPred_eq, Finset.insert_subset_iff, Finset.singleton_subset_iff]
    tauto
  refine ⟨hK.1, fun s hs => exists_triangle hK hs, fun e he he2 => ?_, fun v hv => ?_⟩
  · obtain ⟨v, w, hvw, rfl⟩ := Finset.card_eq_two.1 he2
    rw [← hset]
    rcases SurfaceLinks.ncard_triangles hK hvw he with h | h <;> omega
  · have himg : {e | e ∈ (K.boundary 2).faces ∧ v ∈ e ∧ e.card = 2} = (fun w => {v, w}) ''
        {w | v ≠ w ∧ {v, w} ∈ K.faces ∧
          {t | t ∈ K.faces ∧ t.card = 3 ∧ v ∈ t ∧ w ∈ t}.ncard = 1} := by
      ext e
      constructor
      · rintro ⟨he, hve, he2⟩
        obtain ⟨w, hw, hwv⟩ := Finset.exists_mem_ne (by omega : 1 < e.card) v
        obtain rfl : {v, w} = e := Finset.eq_of_subset_of_card_le
          (by simp [Finset.insert_subset_iff, hve, hw]) (by rw [he2, Finset.card_pair hwv.symm])
        exact ⟨w, ⟨hwv.symm, he.1, hset v w ▸ ncard_triangles_boundary he2 he⟩, rfl⟩
      · rintro ⟨w, ⟨hvw, he, h1⟩, rfl⟩
        exact ⟨mem_boundary_of_ncard he (Finset.card_pair hvw) (hset v w ▸ h1), by simp,
          Finset.card_pair hvw⟩
    have hinj : InjOn (fun w => ({v, w} : Finset V)) {w | v ≠ w ∧ {v, w} ∈ K.faces ∧
          {t | t ∈ K.faces ∧ t.card = 3 ∧ v ∈ t ∧ w ∈ t}.ncard = 1} := fun w hw w' _ h => by
      have : w ∈ ({v, w'} : Finset V) := (show ({v, w} : Finset V) = {v, w'} from h) ▸ by simp
      simpa [hw.1.symm] using this
    obtain ⟨-, e, he, hve, he2, hw⟩ := hv
    have hne : {e | e ∈ (K.boundary 2).faces ∧ v ∈ e ∧ e.card = 2}.Nonempty :=
      ⟨e, ⟨he, e, he, subset_rfl, he2, hw⟩, Finset.singleton_subset_iff.1 hve, he2⟩
    have hpos := (ncard_pos (hK.1.subset fun e he => he.1.1)).2 hne
    rw [himg, hinj.ncard_image] at hpos ⊢
    rcases SurfaceLinks.ncard_boundary_edges hK v with h | h <;> omega

end Surface

section Functionals

variable {V F : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup F] [Module ℝ F]

/-- An affine functional with a constant sign on a simplex is nonnegative there if it is so at the
centre. -/
theorem nonneg_of_centre {s : Finset V} (hs : s.Nonempty) {l : V →ᵃ[ℝ] ℝ}
    (hsign : (∀ x ∈ convexHull ℝ (s : Set V), 0 ≤ l x) ∨ ∀ x ∈ convexHull ℝ (s : Set V), l x ≤ 0)
    (hc : 0 ≤ l (∑ v ∈ s, (s.card : ℝ)⁻¹ • v)) : ∀ x ∈ convexHull ℝ (s : Set V), 0 ≤ l x := by
  refine hsign.elim id fun h => ?_
  have hcard : (0 : ℝ) < s.card := by exact_mod_cast hs.card_pos
  rw [affineMap_apply_sum_smul _ _ _ (by simp [hcard.ne'])] at hc
  have h0 := (Finset.sum_eq_zero_iff_of_nonpos fun v hv => mul_nonpos_of_nonneg_of_nonpos
    (inv_nonneg.2 hcard.le) (h v (subset_convexHull ℝ _ hv))).1
      (le_antisymm (Finset.sum_nonpos fun v hv => mul_nonpos_of_nonneg_of_nonpos
        (inv_nonneg.2 hcard.le) (h v (subset_convexHull ℝ _ hv))) hc)
  exact fun x hx => convexHull_min (t := l ⁻¹' Ici 0)
    (fun v hv => ((mul_eq_zero.1 (h0 v hv)).resolve_left (inv_pos.2 hcard).ne').ge)
    ((convex_Ici 0).affine_preimage l) hx

/-- An affine map that is injective on a convex set has an affine left inverse there. -/
theorem exists_leftInverse {D : Set V} (hD : Convex ℝ D) {G : V →ᵃ[ℝ] F} (hG : InjOn G D) :
    ∃ R : F →ᵃ[ℝ] V, ∀ x ∈ D, R (G x) = x := by
  have hdec : ∀ x, G x = G.linear x + G 0 := fun x => congrFun G.decomp x
  obtain ⟨R, hR⟩ := hD.exists_affineMap_leftInverse_of_injOn G.linear fun x hx y hy h =>
    hG hx hy (by rw [hdec, h, ← hdec])
  refine ⟨R.comp (AffineMap.id ℝ F - AffineMap.const ℝ F (G 0)), fun x hx => ?_⟩
  simp [hdec x, hR x hx]

end Functionals

section Chart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E] {k : ℕ}
  {W : SimplicialComplex ℝ E} {ω : W.Orientation 4} {X : Set E} {x₀ : E}
  {C : SimplicialComplex ℝ (Fin k → ℝ)} {f : (Fin k → ℝ) → E}

/-- Affine functionals such that the coordinate of a sheet chart is affine on each simplex of the
chart on which they have constant signs. -/
theorem IsSheetChart.exists_functionals {g : (Fin 4 → ℝ) → E} {κ : Fin 3} {O : Set E}
    {N : Set (Fin k → ℝ)} (hc : IsSheetChart ω X C f g κ O N)
    (h : IsCutSurface X (regionAt X x₀) C f) :
    ∃ A : Set ((Fin k → ℝ) →ᵃ[ℝ] ℝ), A.Finite ∧ ∀ s : Finset (Fin k → ℝ), s.Nonempty →
      convexHull ℝ (s : Set (Fin k → ℝ)) ⊆ N →
      (∀ l ∈ A, (∀ x ∈ convexHull ℝ (s : Set (Fin k → ℝ)), 0 ≤ l x) ∨
        ∀ x ∈ convexHull ℝ (s : Set (Fin k → ℝ)), l x ≤ 0) →
      ∃ a : (Fin k → ℝ) →ᴬ[ℝ] ℂ,
        EqOn (sheetParam g f) a (convexHull ℝ (s : Set (Fin k → ℝ))) := by
  classical
  obtain ⟨-, T, hT, hTC, hfT⟩ := h.isPL
  obtain ⟨S, hS, hSc, hgS⟩ := exists_affine_faces hc.patch.isPositive.1
  choose! F hF using hfT
  choose! G hG using hgS
  have hinj : ∀ r ∈ S.faces, InjOn (G r) (convexHull ℝ (r : Set (Fin 4 → ℝ))) :=
    fun r hr x hx y hy e => hc.patch.isPositive.1.1 (hSc ▸ S.convexHull_subset_space hr hx)
      (hSc ▸ S.convexHull_subset_space hr hy) (by rw [hG r hr x hx, hG r hr y hy, e])
  -- functionals that cut out the faces and their images
  obtain ⟨L, hL, hLT⟩ := exists_functionals_cut (⊤ : Submodule ℝ (Fin k → ℝ)) T.faces
    (fun _ _ => subset_univ _) fun t ht => T.indep ht
  let Y : Submodule ℝ E :=
    Submodule.span ℝ ((⋃ t ∈ T.faces, F t '' t) ∪ ⋃ r ∈ S.faces, (r.image (G r) : Set E))
  have : FiniteDimensional ℝ Y := FiniteDimensional.span_of_finite ℝ
    ((hT.biUnion fun t _ => t.finite_toSet.image _).union (hS.biUnion fun r _ =>
      (r.image (G r)).finite_toSet))
  have hFY : ∀ t ∈ T.faces, ∀ x ∈ convexHull ℝ (t : Set (Fin k → ℝ)), F t x ∈ Y := fun t ht x hx =>
    convexHull_min (t := F t ⁻¹' Y) (fun v hv => Submodule.subset_span
      (Or.inl (mem_biUnion ht (mem_image_of_mem _ hv)))) (Y.convex.affine_preimage (F t)) hx
  obtain ⟨M, hM, hMS⟩ := exists_functionals_cut Y ((fun r => r.image (G r)) '' S.faces) (by
      rintro _ ⟨r, hr, rfl⟩ y hy
      exact Submodule.subset_span (Or.inr (mem_biUnion hr hy))) (by
      rintro _ ⟨r, hr, rfl⟩
      refine (affineIndependent_comp_of_injOn (S.indep hr) (g := G r)
        (by simpa using hinj r hr)).range.mono ?_
      rw [Finset.coe_image, image_eq_range]
      rfl)
  let A : Finset (Fin k → ℝ) → Set ((Fin k → ℝ) →ᵃ[ℝ] ℝ) := fun t =>
    L t ∪ ⋃ r ∈ S.faces, (fun l => l.comp (F t)) '' M (r.image (G r))
  have hA : ∀ t ∈ T.faces, (A t).Finite := fun t ht => (hL t ht).union (hS.biUnion fun r hr =>
    (hM _ (mem_image_of_mem _ hr)).image _)
  refine ⟨⋃ t ∈ T.faces, A t, hT.biUnion hA, fun s hs hsN hsign => ?_⟩
  set c := ∑ v ∈ s, (s.card : ℝ)⁻¹ • v
  have hcs : c ∈ convexHull ℝ (s : Set (Fin k → ℝ)) := centre_mem_convexHull hs
  -- the face of the surface
  obtain ⟨t, ht, hct⟩ := mem_space_iff.1 (hTC ▸ hc.subset (hsN hcs) : c ∈ T.space)
  have hst : convexHull ℝ (s : Set (Fin k → ℝ)) ⊆ convexHull ℝ (t : Set (Fin k → ℝ)) :=
    fun x hx => (hLT t ht x Submodule.mem_top).2 fun l hl => nonneg_of_centre hs
      (hsign l (mem_biUnion ht (Or.inl hl))) ((hLT t ht c Submodule.mem_top).1 hct l hl) x hx
  have hfF : ∀ x ∈ convexHull ℝ (s : Set (Fin k → ℝ)), f x = F t x := fun x hx =>
    hF t ht ⟨x, hc.subset (hsN hx)⟩ (hst hx)
  -- the face of the cube
  have hspec : ∀ x ∈ convexHull ℝ (s : Set (Fin k → ℝ)), g (cubeCoord g (f x)) = f x ∧
      cubeCoord g (f x) ∈ Icc (-1 : Fin 4 → ℝ) 1 := fun x hx => by
    obtain ⟨hO, hX⟩ := (hc.mem x (hsN hx)).1
    exact (hc.patch.coord_spec ⟨hO, hc.patch.subset hX⟩).imp_right And.right
  obtain ⟨r, hr, hcr⟩ := mem_space_iff.1 (hSc ▸ (hspec c hcs).2 : cubeCoord g (f c) ∈ S.space)
  have himage : convexHull ℝ ((r.image (G r) : Finset E) : Set E) =
      G r '' convexHull ℝ (r : Set (Fin 4 → ℝ)) := by
    rw [Finset.coe_image, AffineMap.image_convexHull]
  have hsr : ∀ x ∈ convexHull ℝ (s : Set (Fin k → ℝ)),
      F t x ∈ G r '' convexHull ℝ (r : Set (Fin 4 → ℝ)) := fun x hx => by
    rw [← himage]
    refine (hMS _ ⟨r, hr, rfl⟩ _ (hFY t ht x (hst hx))).2 fun l hl => nonneg_of_centre hs
      (l := l.comp (F t)) (hsign _ (mem_biUnion ht (Or.inr (mem_biUnion hr (mem_image_of_mem _ hl)))))
      ((hMS _ ⟨r, hr, rfl⟩ (F t c) (hFY t ht c hct)).1 ?_ l hl) x hx
    rw [himage, ← hfF c hcs, ← (hspec c hcs).1, hG r hr _ hcr]
    exact mem_image_of_mem _ hcr
  obtain ⟨R, hR⟩ := exists_leftInverse (convex_convexHull ℝ _) (hinj r hr)
  let P : (Fin 4 → ℝ) →ₗ[ℝ] ℂ := Complex.equivRealProdLm.symm.toLinearMap.comp
    ((LinearMap.proj (0 : Fin 4)).prod (LinearMap.proj (1 : Fin 4)))
  refine ⟨⟨P.toAffineMap.comp (R.comp (F t)), AffineMap.continuous_of_finiteDimensional _⟩,
    fun x hx => ?_⟩
  obtain ⟨q, hq, hqx⟩ := hsr x hx
  have hqf : cubeCoord g (f x) = q := by
    rw [hfF x hx, ← hqx, ← hG r hr q hq]
    exact hc.patch.coord_apply (hSc ▸ S.convexHull_subset_space hr hq)
  show planeCoord (cubeCoord g (f x)) = P (R (F t x))
  rw [hqf, ← hqx, hR q hq]
  apply Complex.ext <;> simp [P, planeCoord]

/-- **Fine triangulations.**  A cut-open surface covered by finitely many sheet charts has a
triangulation in which given interior points are vertices apart, faces on boundary vertices are
boundary faces and, for each vertex, the faces meeting its closed star lie in one chart, with the
coordinate affine on them. -/
theorem exists_fineTriangulation {ι : Type*} [Finite ι] {gs : ι → (Fin 4 → ℝ) → E}
    {κs : ι → Fin 3} {Os : ι → Set E} {Ns : ι → Set (Fin k → ℝ)}
    (h : IsCutSurface X (regionAt X x₀) C f)
    (hc : ∀ i, IsSheetChart ω X C f (gs i) (κs i) (Os i) (Ns i)) (hcov : C.space ⊆ ⋃ i, Ns i)
    (S : Finset (Fin k → ℝ)) (hS : ↑S ⊆ C.space \ (C.boundary 2).space) :
    ∃ K : SimplicialComplex ℝ (Fin k → ℝ), IsSurfaceComplex K ∧ K.space = C.space ∧
      (K.boundary 2).space = (C.boundary 2).space ∧ (∀ x ∈ S, {x} ∈ K.faces) ∧
      (∀ t ∈ K.faces, ∀ x ∈ t, x ∈ S → ∀ y ∈ t,
        (y ∈ S → y = x) ∧ y ∉ (C.boundary 2).space) ∧
      (∀ t ∈ K.faces, (∀ y ∈ t, y ∈ (C.boundary 2).space) → t ∈ (K.boundary 2).faces) ∧
      ∀ v, {v} ∈ K.faces → ∃ i, ∀ t ∈ K.faces, v ∈ t → ∀ w ∈ t, ∀ s ∈ K.faces, w ∈ s →
        convexHull ℝ (s : Set (Fin k → ℝ)) ⊆ Ns i ∧ ∃ a : (Fin k → ℝ) →ᴬ[ℝ] ℂ,
          EqOn (sheetParam (gs i) f) a (convexHull ℝ (s : Set (Fin k → ℝ))) := by
  choose A hA hAs using fun i => (hc i).exists_functionals h
  obtain ⟨K, hK, hsp, hB, hSK, hapart, hfull, hsign, hstar⟩ := exists_fine_surface
    (isSurfaceComplex h.manifold) (N := Ns) (fun x hx => by
      obtain ⟨i, hi⟩ := mem_iUnion.1 (hcov hx)
      exact ⟨i, (hc i).mem_nhds x hi⟩) (finite_iUnion hA) hS
  refine ⟨K, hK, hsp, hB, hSK, hapart, hfull, fun v hv => ?_⟩
  obtain ⟨i, hi⟩ := hstar v hv
  exact ⟨i, fun t ht hvt w hwt s hs hws => ⟨hi t ht hvt w hwt s hs hws,
    hAs i s (K.nonempty_of_mem_faces hs) (hi t ht hvt w hwt s hs hws)
      fun l hl => hsign s hs l (mem_iUnion.2 ⟨i, hl⟩)⟩⟩

end Chart

end FurtherTheory.RegionGleam

end
