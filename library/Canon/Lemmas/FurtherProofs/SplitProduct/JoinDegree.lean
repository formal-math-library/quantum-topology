/-
The degree of foams side by side.
-/
import Canon.Lemmas.FurtherProofs.SplitProduct.Unions
import Canon.Lemmas.LinkPoly.FoamEvaluation.StackDegreeDecorated

/-!
# The degree of a join

The degree of foams side by side is the sum of theirs, so the join of a class of degree `a` with
one of degree `b` has degree `a + b`.

* `FurtherProofs.SplitProduct.Union.degree_eq`: degrees add.
* `FurtherProofs.SplitProduct.joinMap_mem_part`: **the join adds degrees.**
-/

namespace FurtherProofs.SplitProduct

open GlFoam GlFoam.Triangulation GlFoam.StateSpace

set_option maxSynthPendingDepth 3

section

variable {α β γ : Type} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
  {W : Foam γ} {F : Foam α} {G : Foam β}

namespace Union

theorem edgeWeight_left (U : Union W F G) (N : ℕ) (s : F.Side) :
    W.edgeWeight N (edge W.vertex (U.left s.1, s.2)) = F.edgeWeight N (edge F.vertex s) := by
  refine Foam.edgeWeight_map U.transL U.thicknessL U.isBinding_left N s
    (Finset.eq_of_subset_of_card_le (fun x hx => ?_) ?_).symm
  · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
    simp only [sidesAlong, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    exact (U.transL.edge_map_eq_iff y s).2 hy
  · rw [Finset.card_image_of_injective _ (Foam.side_map_injective U.transL), U.card_sidesAlong]

theorem vertexWeight_left (U : Union W F G) (N : ℕ) {v : α} (hv : v ∈ points F.vertex) :
    W.vertexWeight N (U.pointL v) = F.vertexWeight N v :=
  Foam.vertexWeight_map U.transL U.thicknessL U.isBinding_left N (U.isFull_left hv)

/-- The undecorated degree of a union is the sum. -/
theorem foam_degree_eq (U : Union W F G) (N : ℕ) : W.degree N = F.degree N + G.degree N := by
  classical
  have h := Foam.degree_union (F := F) (G := G) (F' := W) N U.transL U.transR U.thicknessL
    U.thicknessR U.cover U.left_ne_right (U.edgeWeight_left N) (U.symm.edgeWeight_left N)
    (fun v hv => U.vertexWeight_left N hv) (fun v hv => U.symm.vertexWeight_left N hv)
  have hP : (points F.vertex).image U.pointL ∩ (points G.vertex).image U.pointR = ∅ := by
    refine Finset.eq_empty_of_forall_notMem fun x hx => ?_
    obtain ⟨⟨v, hv, rfl⟩, w, hw, e⟩ :
        (∃ v ∈ points F.vertex, U.pointL v = x) ∧ ∃ w ∈ points G.vertex, U.pointR w = x := by
      simpa using hx
    exact U.apart v hv w hw e.symm
  have hE : (Finset.univ.image (edge F.vertex)).image (Sym2.map U.pointL) ∩
      (Finset.univ.image (edge G.vertex)).image (Sym2.map U.pointR) = ∅ := by
    refine Finset.eq_empty_of_forall_notMem fun x hx => ?_
    simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_univ, true_and,
      exists_exists_eq_and] at hx
    obtain ⟨⟨a, rfl⟩, b, hb⟩ := hx
    have hm : U.pointR (G.vertex b.1 b.2) ∈ Sym2.map U.pointL (edge F.vertex a) :=
      hb ▸ Sym2.mem_map.2 ⟨_, Sym2.mem_mk_left _ _, rfl⟩
    obtain ⟨v, hv, e⟩ := Sym2.mem_map.1 hm
    refine U.apart v ?_ _ (vertex_mem_points G.vertex b.1 b.2) e
    rcases Sym2.mem_iff.1 hv with rfl | rfl <;> exact vertex_mem_points F.vertex _ _
  rw [hP, hE] at h
  simpa using h

end Union

end

variable {W F G : DecoratedFoam Space} (U : Union W.toFoam F.toFoam G.toFoam)
  (hl : ∀ g, W.decoration (U.facetL g) = castDecoration (U.thickness_facetL g) (F.decoration g))
  (hr : ∀ g, W.decoration (U.symm.facetL g) =
    castDecoration (U.symm.thickness_facetL g) (G.decoration g))

include hl hr in
/-- **Degrees add.** -/
theorem Union.degree_eq (N : ℕ) : W.degree N = F.degree N + G.degree N := by
  classical
  let _ := Fintype.ofFinite (Facet W.vertex)
  let _ := Fintype.ofFinite (Facet F.vertex)
  let _ := Fintype.ofFinite (Facet G.vertex)
  unfold DecoratedFoam.degree
  rw [U.foam_degree_eq N, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype,
    finsum_eq_sum_of_fintype, ← U.facetEquiv.sum_comp, Fintype.sum_sum_type]
  have eL : ∀ g, ((W.decoration (U.facetEquiv (.inl g))).1.totalDegree : ℤ) =
      (F.decoration g).1.totalDegree := fun g => by
    show ((W.decoration (U.facetL g)).1.totalDegree : ℤ) = _
    rw [hl, (totalDegree_castDecoration _ _).2]
  have eR : ∀ g, ((W.decoration (U.facetEquiv (.inr g))).1.totalDegree : ℤ) =
      (G.decoration g).1.totalDegree := fun g => by
    show ((W.decoration (U.symm.facetL g)).1.totalDegree : ℤ) = _
    rw [hr, (totalDegree_castDecoration _ _).2]
  simp only [eL, eR]
  ring

include hl hr in
theorem Union.isHomogeneous (hF : F.IsHomogeneous) (hG : G.IsHomogeneous) : W.IsHomogeneous := by
  have key : ∀ {l l' : ℕ} (e : l = l') (p : MvPolynomial.symmetricSubalgebra (Fin l) ℤ) {d : ℕ},
      p.1.IsHomogeneous d → (castDecoration e p).1.IsHomogeneous d := by
    rintro l _ rfl p d hp
    exact hp
  intro f
  obtain ⟨x, rfl⟩ := U.facetEquiv.surjective f
  rcases x with g | g
  · obtain ⟨d, hd⟩ := hF g
    exact ⟨d, show (W.decoration (U.facetL g)).1.IsHomogeneous d from hl g ▸ key _ _ hd⟩
  · obtain ⟨d, hd⟩ := hG g
    exact ⟨d, show (W.decoration (U.symm.facetL g)).1.IsHomogeneous d from hr g ▸ key _ _ hd⟩

variable {Γ Δ Θ : PlaneWeb} {N : ℕ}

/-- A homogeneous foam can be confined to a half plane with the same class, staying homogeneous. -/
theorem exists_confined_homogeneous {σ : ℝ} (hσ : σ ≠ 0)
    (h : ∀ e, 0 < σ * (Γ.tail e).1 ∧ 0 < σ * (Γ.head e).1) (k : Type) [CommRing k]
    (F : FoamBetween PlaneWeb.empty Γ) (hF : F.toDecoratedFoam.IsHomogeneous) :
    ∃ F' : FoamBetween PlaneWeb.empty Γ, InHalf σ F' ∧ F'.toFoam.HasUpperCollar Γ (1 / 12) ∧
      F'.toDecoratedFoam.IsHomogeneous ∧ foamClass N k F' = foamClass N k F := by
  obtain ⟨a, ha⟩ := exists_inHalf_shearBelow hσ F (inHalf_idWall h)
  refine ⟨shearBelow a F (idWall Γ), ha, ?_, fun f => ?_, ?_⟩
  · have h := hasUpperCollar_shearStack F (idWall Γ) a (by norm_num) (hasUpperCollar_idWall Γ)
    rw [show (1 / 6 : ℝ) / 2 = 1 / 12 by norm_num] at h
    exact h
  · have hwall : (idWall Γ).toDecoratedFoam.IsHomogeneous :=
      FoamBetween.stack_isHomogeneous _ _ (fun _ => ⟨0, MvPolynomial.isHomogeneous_one _ _⟩)
        fun _ => ⟨0, MvPolynomial.isHomogeneous_one _ _⟩
    exact FoamBetween.stack_isHomogeneous _ _ hF hwall _
  · rw [foamClass_shearBelow, ← foamMap_foamClass, foamMap_idWall, LinearMap.id_apply]

/-- A class of two degrees is zero. -/
theorem foamClass_eq_zero_or (F : FoamBetween PlaneWeb.empty Γ)
    (hF : F.toDecoratedFoam.IsHomogeneous) {a : ℤ} (h : foamClass N ℤ F ∈ part N ℤ Γ a) :
    foamClass N ℤ F = 0 ∨ F.toDecoratedFoam.degree N = a := by
  by_contra hc
  push Not at hc
  refine hc.1 (Submodule.disjoint_def.1
    ((isInternal_part N ℤ Γ).submodule_iSupIndep.pairwiseDisjoint hc.2) _ ?_ h)
  exact Submodule.subset_span ⟨1, 0, F, MvPolynomial.isHomogeneous_one _ _, hF,
    by simp, one_smul _ _⟩

/-- The join of two homogeneous foams has the sum of their degrees. -/
theorem joinMap_foamClass_mem_part (V : WebUnion Γ Δ Θ) (hΓ : HasIntegralSplitting N Γ)
    (hΔ : HasIntegralSplitting N Δ) (F₀ : FoamBetween PlaneWeb.empty Γ)
    (G₀ : FoamBetween PlaneWeb.empty Δ) (hF₀ : F₀.toDecoratedFoam.IsHomogeneous)
    (hG₀ : G₀.toDecoratedFoam.IsHomogeneous) :
    joinMap V hΓ hΔ (foamClass N ℤ F₀) (foamClass N ℤ G₀) ∈
      part N ℤ Θ (F₀.toDecoratedFoam.degree N + G₀.toDecoratedFoam.degree N) := by
  obtain ⟨F, hF, hFc, hFh, hFe⟩ :=
    exists_confined_homogeneous (N := N) (by norm_num) V.neg_left ℤ F₀ hF₀
  obtain ⟨G, hG, hGc, hGh, hGe⟩ :=
    exists_confined_homogeneous (N := N) (by norm_num) V.pos_right ℤ G₀ hG₀
  have key : ∀ {Λ : PlaneWeb} (P P₀ : FoamBetween PlaneWeb.empty Λ),
      P.toDecoratedFoam.IsHomogeneous → P₀.toDecoratedFoam.IsHomogeneous →
      foamClass N ℤ P = foamClass N ℤ P₀ →
      foamClass N ℤ P = 0 ∨ P.toDecoratedFoam.degree N = P₀.toDecoratedFoam.degree N :=
    fun P P₀ hP hP₀ e => foamClass_eq_zero_or P hP (e ▸ Submodule.subset_span
      ⟨1, 0, P₀, MvPolynomial.isHomogeneous_one _ _, hP₀, by simp, one_smul _ _⟩)
  rw [← hFe, ← hGe]
  rcases key F F₀ hFh hF₀ hFe with h0 | eF
  · rw [h0, map_zero, LinearMap.zero_apply]
    exact zero_mem _
  rcases key G G₀ hGh hG₀ hGe with h0 | eG
  · rw [h0, map_zero]
    exact zero_mem _
  have hu : ∃ ε ∈ Set.Ioo (0 : ℝ) 1,
      F.toFoam.HasUpperCollar Γ ε ∧ G.toFoam.HasUpperCollar Δ ε :=
    ⟨1 / 12, by norm_num, hFc, hGc⟩
  let U := intoUnionParts V hF hG hu
  rw [← foamClass_eq_joinMap V hΓ hΔ (W := intoUnion V F G hF hG hu) (U := U) ⟨rfl, rfl⟩
    (multiplies_intoUnionParts _ _ _ _), ← eF, ← eG]
  exact Submodule.subset_span ⟨1, 0, _, MvPolynomial.isHomogeneous_one _ _,
    U.isHomogeneous (joinDecoration_facetL _) (joinDecoration_facetR _) hFh hGh,
    by simp [U.degree_eq (joinDecoration_facetL _) (joinDecoration_facetR _)], one_smul _ _⟩

/-- **The join adds degrees.** -/
theorem joinMap_mem_part (V : WebUnion Γ Δ Θ) (hΓ : HasIntegralSplitting N Γ)
    (hΔ : HasIntegralSplitting N Δ) {a b : ℤ} {x : StateSpace N ℤ Γ} {y : StateSpace N ℤ Δ}
    (hx : x ∈ part N ℤ Γ a) (hy : y ∈ part N ℤ Δ b) :
    joinMap V hΓ hΔ x y ∈ part N ℤ Θ (a + b) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨p, m, F₀, hp, hF₀, rfl, rfl⟩ := hx
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨q, n, G₀, hq, hG₀, rfl, rfl⟩ := hy
      rw [map_smul, LinearMap.map_smul₂,
        show 2 * (m : ℤ) + F₀.toDecoratedFoam.degree N + (2 * n + G₀.toDecoratedFoam.degree N) =
          F₀.toDecoratedFoam.degree N + G₀.toDecoratedFoam.degree N + 2 * m + 2 * n by ring]
      exact smul_mem_part N ℤ hq (smul_mem_part N ℤ hp
        (joinMap_foamClass_mem_part V hΓ hΔ F₀ G₀ hF₀ hG₀))
    | zero => rw [map_zero]; exact zero_mem _
    | add y y' _ _ h h' => rw [map_add]; exact add_mem h h'
    | smul c y _ h => rw [map_zsmul]; exact Submodule.smul_mem _ c h
  | zero => rw [map_zero, LinearMap.zero_apply]; exact zero_mem _
  | add x x' _ _ h h' => rw [map_add, LinearMap.add_apply]; exact add_mem h h'
  | smul c x _ h =>
    have : joinMap V hΓ hΔ (c • x) y = c • joinMap V hΓ hΔ x y :=
      map_zsmul ((joinMap V hΓ hΔ).flip y) c x
    rw [this]
    exact Submodule.smul_mem _ c h

end FurtherProofs.SplitProduct
