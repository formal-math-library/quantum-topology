/-
The links of the vertices of combinatorial balls and spheres.
-/
import Canon.Lemmas.FurtherNotions.LinkInvariance.StarringLink
import Canon.Lemmas.FurtherNotions.LinkInvariance.VertexLink
import Canon.Lemmas.SimplicialComplex.FacetUnion

/-!
# Links of vertices in balls and spheres

* `FurtherNotions.LinkInvariance.isCombinatorialSphere_or_isCombinatorialBall_link`: the link of a
  vertex of a combinatorial `(m + 1)`-ball is a combinatorial `m`-sphere or `m`-ball.
* `FurtherNotions.LinkInvariance.isCombinatorialSphere_link`: the link of a vertex of a combinatorial
  `(m + 1)`-sphere is a combinatorial `m`-sphere.
* `FurtherNotions.LinkInvariance.exists_isCombinatorialBall_link_starring`: a combinatorial
  `(m + 1)`-ball has a point whose link, after the stellar subdivision at the point, is a
  combinatorial `m`-ball: the point that goes to a vertex of the standard simplex.

The links are computed in stellar subdivisions of the standard simplex and of its boundary at the
image of the vertex.
-/

open Finset Finsupp

namespace FurtherNotions.LinkInvariance

open Geometry Geometry.SimplicialComplex

section Transport

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

/-- Being a ball passes along piecewise linear homeomorphisms. -/
theorem isCombinatorialBall_of_nonempty_plEquiv {K : SimplicialComplex ℝ E}
    {L : SimplicialComplex ℝ F} {m : ℕ} (e : Nonempty (PLEquiv K L))
    (hL : L.IsCombinatorialBall m) : K.IsCombinatorialBall m :=
  e.elim fun e => hL.elim fun f => ⟨e.trans f⟩

/-- Being a sphere passes along piecewise linear homeomorphisms. -/
theorem isCombinatorialSphere_of_nonempty_plEquiv {K : SimplicialComplex ℝ E}
    {L : SimplicialComplex ℝ F} {m : ℕ} (e : Nonempty (PLEquiv K L))
    (hL : L.IsCombinatorialSphere m) : K.IsCombinatorialSphere m :=
  e.elim fun e => hL.elim fun f => ⟨e.trans f⟩

/-- The identity of a common polyhedron, as a piecewise linear homeomorphism. -/
noncomputable def plEquivOfSpaceEq {K T : SimplicialComplex ℝ E} (hK : K.faces.Finite)
    (hT : T.faces.Finite) (h : K.space = T.space) : PLEquiv K T :=
  PLEquiv.ofLinearBijOn hK hT LinearMap.id (h ▸ Set.bijOn_id _)

variable [DecidableEq E] [DecidableEq F]

/-- A piecewise linear homeomorphism carries the link of a vertex to the link of its image in
every complex with finitely many faces and the polyhedron of the target. -/
theorem nonempty_plEquiv_link_of_space_eq_right {K : SimplicialComplex ℝ E}
    {L T : SimplicialComplex ℝ F} (e : PLEquiv K L) (hT : T.faces.Finite) (h : T.space = L.space)
    (x : K.space) (hx : {(x : E)} ∈ K.faces) (hy : {(e.toFun x : F)} ∈ T.faces) :
    Nonempty (PLEquiv (K.link {(x : E)}) (T.link {(e.toFun x : F)})) :=
  nonempty_plEquiv_link (e.trans (plEquivOfSpaceEq e.isPLMap_invFun.1 hT h.symm)) x hx hy

end Transport

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [DecidableEq E]

/-- In the subdivision of the standard simplex at a point, the link of the point is the union of
the facets opposite to the vertices of its carrier. -/
theorem pointLink_top {m : ℕ} (A : Finset (Fin m)) :
    pointLink (⊤ : PreAbstractSimplicialComplex (Fin m)) A = omittingFaces univ A := by
  refine PreAbstractSimplicialComplex.ext (Set.ext fun c => and_congr_right fun hc => ?_)
  rw [not_subset]
  exact ⟨fun h => ⟨subset_univ _, h.1⟩, fun h => ⟨h.2, hc.mono subset_union_left⟩⟩

/-- **The link of a vertex of a ball** is a sphere or a ball. -/
theorem isCombinatorialSphere_or_isCombinatorialBall_link {K : SimplicialComplex ℝ E} {m : ℕ}
    (hK : K.IsCombinatorialBall (m + 1)) {v : E} (hv : {v} ∈ K.faces) :
    (K.link {v}).IsCombinatorialSphere m ∨ (K.link {v}).IsCombinatorialBall m := by
  obtain ⟨e⟩ := hK
  have hvK : v ∈ K.space := K.subset_space hv (mem_coe.2 (mem_singleton_self v))
  obtain ⟨T, hT, hsp, hxT, hlink⟩ := exists_subdivision_link_eq_onFinsupp (e.toFun ⟨v, hvK⟩).2
  have he := nonempty_plEquiv_link_of_space_eq_right e hT hsp ⟨v, hvK⟩ hv hxT
  rw [hlink, pointLink_top] at he
  have hcard : (univ : Finset (Fin (m + 2))).card = m + 2 := by simp
  by_cases hx : (e.toFun ⟨v, hvK⟩ : Fin (m + 2) →₀ ℝ).support = univ
  · rw [hx] at he
    exact Or.inl (isCombinatorialSphere_of_nonempty_plEquiv he
      (isCombinatorialSphere_onFinsupp_omittingFaces_self hcard))
  · obtain ⟨b, hb⟩ := not_forall.1 (mt eq_univ_iff_forall.2 hx)
    refine Or.inr (isCombinatorialBall_of_nonempty_plEquiv he
      (isCombinatorialBall_onFinsupp_omittingFaces ?_ (subset_univ _) (mem_univ b) hb hcard))
    exact ((mem_space_onFinsupp_iff_support _ _).1 (e.toFun ⟨v, hvK⟩).2).2.2

/-- A ball of positive dimension has a point whose link after the stellar subdivision at the point
is a ball: the point that goes to a vertex of the simplex. -/
theorem exists_isCombinatorialBall_link_starring {K : SimplicialComplex ℝ E} {m : ℕ}
    (hK : K.IsCombinatorialBall (m + 1)) :
    ∃ (l : E →₀ ℝ) (hl : l ∈ weights K.faces),
      ((K.starring hl).link {linearCombination ℝ id l}).IsCombinatorialBall m := by
  obtain ⟨e⟩ := hK
  have h0 : Finsupp.single 0 1 ∈ (SimplicialComplex.stdSimplex (m + 1)).space :=
    (mem_space_onFinsupp_iff_support _ _).2 ⟨fun i => by rw [single_apply]; split <;> norm_num,
      coordSum_single 0 1, support_nonempty_iff.2 (single_ne_zero.2 one_ne_zero)⟩
  obtain ⟨l, hl, hlx⟩ := mem_space_iff_exists_weights.1 (e.toEquiv.symm ⟨_, h0⟩).2
  have hT := finite_faces_starring K e.isPLMap_toFun.1 hl
  have hxT : linearCombination ℝ id l ∈ (K.starring hl).space :=
    (space_starring K hl).symm ▸ hlx ▸ (e.toEquiv.symm ⟨_, h0⟩).2
  set f := (plEquivOfSpaceEq hT e.isPLMap_toFun.1 (space_starring K hl)).trans e
  have hf : f.toFun ⟨_, hxT⟩ = ⟨_, h0⟩ := by
    refine Eq.trans (congrArg e.toEquiv (Subtype.ext hlx)) (e.toEquiv.apply_symm_apply _)
  obtain ⟨T, hT', hsp, hyT, hlink⟩ := exists_subdivision_link_eq_onFinsupp (f.toFun ⟨_, hxT⟩).2
  have he := nonempty_plEquiv_link_of_space_eq_right f hT' hsp ⟨_, hxT⟩
    (singleton_mem_faces_starring hl) hyT
  rw [hlink, pointLink_top, hf, support_single _ one_ne_zero] at he
  exact ⟨l, hl, isCombinatorialBall_of_nonempty_plEquiv he
    (isCombinatorialBall_onFinsupp_omittingFaces (singleton_nonempty 0) (subset_univ _)
      (mem_univ 1) (by simp) (by simp))⟩

/-- In the subdivision of the boundary of a simplex at a point, the link of the point lies in the
facets opposite to the vertices other than a chosen vertex `b` of its carrier. -/
theorem pointLink_eq_pointLink_omittingFaces {m : ℕ} {P : PreAbstractSimplicialComplex (Fin m)}
    (hP : ∀ c, c ∈ P.faces ↔ c.Nonempty ∧ c ≠ univ) {A : Finset (Fin m)} {b : Fin m} (hb : b ∈ A) :
    pointLink P A = pointLink (omittingFaces univ (univ.erase b)) A := by
  refine PreAbstractSimplicialComplex.ext (Set.ext fun c => and_congr_right fun hc =>
    and_congr_right fun _ => ?_)
  rw [hP]
  refine and_congr_right fun _ => ⟨fun h => ?_, ?_⟩
  · obtain ⟨k, hk⟩ := not_forall.1 (mt eq_univ_iff_forall.2 h)
    exact ⟨subset_univ _, k, mem_erase.2 ⟨fun h => hk (h ▸ mem_union_right _ hb), mem_univ k⟩, hk⟩
  · rintro ⟨-, k, -, hk⟩ h
    exact hk (h ▸ mem_univ k)

/-- In the subdivision of the simplex with the vertices other than `b` at an inner point, the link
of the point is the boundary of the simplex. -/
theorem pointLink_omittingFaces_singleton {m : ℕ} (b : Fin m) :
    pointLink (omittingFaces univ {b}) (univ.erase b) =
      omittingFaces (univ.erase b) (univ.erase b) := by
  refine PreAbstractSimplicialComplex.ext (Set.ext fun c => and_congr_right fun hc => ?_)
  rw [not_subset]
  constructor
  · rintro ⟨h, -, -, k, hk, hkc⟩
    rw [mem_singleton.1 hk] at hkc
    exact ⟨fun i hi => mem_erase.2 ⟨fun h => hkc (h ▸ mem_union_left _ hi), mem_univ i⟩, h⟩
  · rintro ⟨hcb, h⟩
    exact ⟨h, hc.mono subset_union_left, subset_univ _, b, mem_singleton_self b, fun h =>
      notMem_erase b univ (union_subset hcb subset_rfl h)⟩

/-- Folding a vertex `b` of the carrier of a point onto the barycentre of the other vertices moves
the point to an inner point of the simplex with these vertices. -/
theorem support_foldMap_erase {m : ℕ} {x : Fin (m + 2) →₀ ℝ} (h0 : ∀ i, 0 ≤ x i) {b : Fin (m + 2)}
    (hb : b ∈ x.support) : (foldMap (univ.erase b) b x).support = univ.erase b := by
  have hxb : 0 < x b := (h0 b).lt_of_ne (Ne.symm (Finsupp.mem_support_iff.1 hb))
  ext i
  rw [Finsupp.mem_support_iff, foldMap_apply, Finsupp.add_apply, Finsupp.smul_apply,
    foldVector_apply, smul_eq_mul]
  by_cases hi : i = b
  · subst hi
    simp
  · have hpos : (0 : ℝ) < (univ.erase b).card := by simp; positivity
    simp only [mem_erase, ne_eq, hi, not_false_eq_true, mem_univ, and_self, if_true, if_false,
      sub_zero, iff_true]
    exact (add_pos_of_nonneg_of_pos (h0 i) (mul_pos hxb (inv_pos.2 hpos))).ne'

/-- **The link of a vertex of a sphere** is a sphere. After moving the vertex to a point of the
boundary of the simplex, a union of facets around the point is unfolded to a simplex of which the
point is an inner point. -/
theorem isCombinatorialSphere_link {K : SimplicialComplex ℝ E} {m : ℕ}
    (hK : K.IsCombinatorialSphere (m + 1)) {v : E} (hv : {v} ∈ K.faces) :
    (K.link {v}).IsCombinatorialSphere m := by
  obtain ⟨e⟩ := hK
  have hvK : v ∈ K.space := K.subset_space hv (mem_coe.2 (mem_singleton_self v))
  obtain ⟨T, hT, hsp, hxT, hlink⟩ := exists_subdivision_link_eq_onFinsupp (e.toFun ⟨v, hvK⟩).2
  have he := nonempty_plEquiv_link_of_space_eq_right e hT hsp ⟨v, hvK⟩ hv hxT
  obtain ⟨h0, h1, ⟨b, hb⟩, hx⟩ := (mem_space_onFinsupp_iff_support _ _).1 (e.toFun ⟨v, hvK⟩).2
  set x := (e.toFun ⟨v, hvK⟩).1
  rw [hlink, pointLink_eq_pointLink_omittingFaces (fun _ => Iff.rfl) hb] at he
  -- the point lies in a facet opposite to a vertex other than `b`
  obtain ⟨k, hk⟩ := not_forall.1 (mt eq_univ_iff_forall.2 hx)
  have hkb : k ∈ univ.erase b := mem_erase.2 ⟨fun h => hk (h ▸ hb), mem_univ k⟩
  have hxA : x ∈ (onFinsupp (𝕜 := ℝ) (omittingFaces univ (univ.erase b))).space :=
    (mem_space_onFinsupp_omittingFaces x).2 ⟨h0, h1, fun i hi => absurd (mem_univ i) hi, k, hkb,
      notMem_support_iff.1 hk⟩
  obtain ⟨T₁, hT₁, hsp₁, hxT₁, hlink₁⟩ := exists_subdivision_link_eq_onFinsupp hxA
  -- unfold the facets
  have hfold := bijOn_foldMap (W := univ) ⟨k, hkb⟩ (subset_univ _) (mem_univ b) (notMem_erase b _)
  set f := (plEquivOfSpaceEq hT₁ (finite_faces_onFinsupp _) hsp₁).trans
    (PLEquiv.ofLinearBijOn (finite_faces_onFinsupp _) (finite_faces_onFinsupp _) _ hfold)
  have hxsp : x ∈ T₁.space := hsp₁.symm ▸ hxA
  have hf : (f.toFun ⟨x, hxsp⟩).1 = foldMap (univ.erase b) b x := rfl
  obtain ⟨T₂, hT₂, hsp₂, hyT₂, hlink₂⟩ := exists_subdivision_link_eq_onFinsupp
    (f.toFun ⟨x, hxsp⟩).2
  have he' := nonempty_plEquiv_link_of_space_eq_right f hT₂ hsp₂ ⟨x, hxsp⟩ hxT₁ hyT₂
  have hsupp := support_foldMap_erase h0 hb
  rw [hlink₁, hlink₂, hf, hsupp, pointLink_omittingFaces_singleton] at he'
  exact isCombinatorialSphere_of_nonempty_plEquiv he (isCombinatorialSphere_of_nonempty_plEquiv he'
    (isCombinatorialSphere_onFinsupp_omittingFaces_self (by simp)))

end FurtherNotions.LinkInvariance
