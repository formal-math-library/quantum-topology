/-
The horospherical torus of a rank two cusp.
-/
import Canon.Lemmas.Hyperbolic.HorotorusDisc
import Canon.Lemmas.Hyperbolic.PinchedFilling.ModelFilling

/-!
# The horospherical torus of a rank two cusp

Let `S` be a complete hyperbolic structure on a space `X` and `g` a Möbius coordinate. The image
in `X` of the horosphere `g • {(z, t) | t = 1}` is written out, so that these lemmas do not
depend on the definition of the horospherical torus.

* `Hyperbolic.CompleteStructure.exists_isClosedEmbedding_torus_of_isCuspHoroball`,
  `Hyperbolic.CompleteStructure.nonempty_homeomorph_torus_of_isCuspHoroball`,
  `Hyperbolic.CompleteStructure.isCompact_proj_image_horosphere_of_isCuspHoroball`: when the
  closed horoball with coordinate `g` covers a rank two cusp, the image of the horosphere is a
  closed embedded torus.
* `Hyperbolic.CompleteStructure.disjoint_proj_image_horoball_horosphere_of_isCuspHoroball`,
  `Hyperbolic.CompleteStructure.proj_image_closedHoroball_diff_of_isCuspHoroball`,
  `Hyperbolic.CompleteStructure.frontier_proj_image_horoball_of_isCuspHoroball`: it is the
  boundary of the horoball neighbourhood of the cusp.
* `Hyperbolic.CompleteStructure.not_isCompact_proj_image_horosphere`,
  `Hyperbolic.not_isCompact_proj_image_horosphere_cuspModel`: in the model of a rank two cusp, the
  image of a horosphere about a point of the boundary plane is not compact, so it is not a torus.
-/

noncomputable section

open Complex Set Matrix Topology

namespace Hyperbolic

open UpperHalfSpace

namespace CompleteStructure

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X}
  {g : SpecialLinearGroup (Fin 2) ℂ}

/-- The horospherical torus of a rank two cusp is a torus: if the closed horoball with coordinate
`g` covers a rank two cusp, the image in `X` of the horosphere with this coordinate is the image
of a closed embedding of the product of two circles. -/
theorem exists_isClosedEmbedding_torus_of_isCuspHoroball (hg : S.IsCuspHoroball g) :
    ∃ e : Circle × Circle → X, IsClosedEmbedding e ∧
      range e = S.proj '' ((fun p : UpperHalfSpace => g • p) '' {p | p.t = 1}) := by
  have := S.metrizableSpace
  obtain ⟨E, hE, hlev⟩ := S.exists_isClosedEmbedding_of_isCuspHoroball hg
  let c : Ici (1 : ℝ) := ⟨1, le_refl (1 : ℝ)⟩
  have hι : IsClosedEmbedding fun u : Circle × Circle => (u, c) := by
    refine ⟨isEmbedding_prodMkLeft c, ?_⟩
    have e : range (fun u : Circle × Circle => (u, c)) = {q | q.2 = c} := by
      ext q
      constructor
      · rintro ⟨u, rfl⟩
        rfl
      · intro hq
        exact ⟨q.1, Prod.ext rfl (Eq.symm hq)⟩
    rw [e]
    exact isClosed_eq continuous_snd continuous_const
  refine ⟨fun u => E (u, c), hE.comp hι, ?_⟩
  have h := hlev {1}
  have e1 : {p : UpperHalfSpace | 1 ≤ p.t ∧ p.t ∈ ({1} : Set ℝ)} = {p | p.t = 1} := by
    ext p
    exact ⟨fun h => h.2, fun h => ⟨le_of_eq (Eq.symm h), h⟩⟩
  rw [e1] at h
  rw [← h]
  ext x
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨(u, c), rfl, rfl⟩
  · rintro ⟨q, hq, rfl⟩
    have hqc : q = (q.1, c) := Prod.ext rfl (Subtype.ext hq)
    exact ⟨q.1, congrArg E hqc.symm⟩

/-- The horospherical torus of a rank two cusp is homeomorphic to the product of two circles. -/
theorem nonempty_homeomorph_torus_of_isCuspHoroball (hg : S.IsCuspHoroball g) :
    Nonempty (↥(S.proj '' ((fun p : UpperHalfSpace => g • p) '' {p | p.t = 1})) ≃ₜ
      Circle × Circle) := by
  obtain ⟨e, he, hr⟩ := S.exists_isClosedEmbedding_torus_of_isCuspHoroball hg
  rw [← hr]
  exact ⟨he.isEmbedding.toHomeomorph.symm⟩

/-- The horospherical torus of a rank two cusp is compact. -/
theorem isCompact_proj_image_horosphere_of_isCuspHoroball (hg : S.IsCuspHoroball g) :
    IsCompact (S.proj '' ((fun p : UpperHalfSpace => g • p) '' {p | p.t = 1})) := by
  obtain ⟨e, he, hr⟩ := S.exists_isClosedEmbedding_torus_of_isCuspHoroball hg
  rw [← hr]
  exact isCompact_range he.continuous

/-- The horospherical torus of a rank two cusp does not meet the image of the open horoball. -/
theorem disjoint_proj_image_horoball_horosphere_of_isCuspHoroball (hg : S.IsCuspHoroball g) :
    Disjoint (S.proj '' horoball g)
      (S.proj '' ((fun p : UpperHalfSpace => g • p) '' {p | p.t = 1})) := by
  have := S.metrizableSpace
  obtain ⟨E, hE, hlev⟩ := S.exists_isClosedEmbedding_of_isCuspHoroball hg
  have h1 := hlev {1}
  have h2 := hlev (Ioi 1)
  have e1 : {p : UpperHalfSpace | 1 ≤ p.t ∧ p.t ∈ ({1} : Set ℝ)} = {p | p.t = 1} := by
    ext p
    exact ⟨fun h => h.2, fun h => ⟨le_of_eq (Eq.symm h), h⟩⟩
  have e2 : {p : UpperHalfSpace | 1 ≤ p.t ∧ p.t ∈ Ioi (1 : ℝ)} = {p | 1 < p.t} := by
    ext p
    exact ⟨fun h => h.2, fun h => ⟨le_of_lt h, h⟩⟩
  rw [e1] at h1
  rw [e2] at h2
  change Disjoint (S.proj '' ((fun p : UpperHalfSpace => g • p) '' {p | 1 < p.t})) _
  rw [← h1, ← h2, disjoint_image_iff hE.injective, disjoint_left]
  intro q (hq : 1 < (q.2 : ℝ)) (hq' : (q.2 : ℝ) = 1)
  exact absurd hq' (ne_of_gt hq)

/-- The horospherical torus of a rank two cusp is what remains of the image of the closed
horoball when the image of the open horoball is removed. -/
theorem proj_image_closedHoroball_diff_of_isCuspHoroball (hg : S.IsCuspHoroball g) :
    S.proj '' closedHoroball g \ S.proj '' horoball g =
      S.proj '' ((fun p : UpperHalfSpace => g • p) '' {p | p.t = 1}) := by
  have hd := S.disjoint_proj_image_horoball_horosphere_of_isCuspHoroball hg
  have hu : closedHoroball g =
      horoball g ∪ (fun p : UpperHalfSpace => g • p) '' {p | p.t = 1} := by
    change (fun p : UpperHalfSpace => g • p) '' {p | 1 ≤ p.t} =
      (fun p : UpperHalfSpace => g • p) '' {p | 1 < p.t} ∪ _
    rw [← image_union]
    congr 1
    ext p
    exact ⟨fun (h : 1 ≤ p.t) => h.lt_or_eq.imp id Eq.symm,
      fun h => h.elim (fun (h : 1 < p.t) => h.le) fun (h : p.t = 1) => h.ge⟩
  rw [hu, image_union, union_sdiff_left]
  exact hd.symm.sdiff_eq_left

/-- The horospherical torus of a rank two cusp is the boundary of the horoball neighbourhood of
the cusp: the frontier of the image of the open horoball. -/
theorem frontier_proj_image_horoball_of_isCuspHoroball (hg : S.IsCuspHoroball g) :
    frontier (S.proj '' horoball g) =
      S.proj '' ((fun p : UpperHalfSpace => g • p) '' {p | p.t = 1}) := by
  have := S.metrizableSpace
  obtain ⟨E, hE, hlev⟩ := S.exists_isClosedEmbedding_of_isCuspHoroball hg
  have hcl : IsClosed (S.proj '' closedHoroball g) := by
    have h := hlev univ
    have e : {p : UpperHalfSpace | 1 ≤ p.t ∧ p.t ∈ (univ : Set ℝ)} = {p | 1 ≤ p.t} := by
      ext p
      exact ⟨fun h => h.1, fun h => ⟨h, mem_univ _⟩⟩
    rw [e] at h
    change IsClosed (S.proj '' ((fun p : UpperHalfSpace => g • p) '' {p | 1 ≤ p.t}))
    rw [← h]
    exact hE.isClosedMap _ isClosed_univ
  have hsub : horoball g ⊆ closedHoroball g := image_mono fun p (hp : 1 < p.t) => hp.le
  have hclosure : closure (S.proj '' horoball g) = S.proj '' closedHoroball g := by
    refine subset_antisymm (closure_minimal (image_mono hsub) hcl) ?_
    have h := image_closure_subset_closure_image (s := horoball g) S.proj_continuous
    have e : closure (horoball g) = closedHoroball g := closure_image_smul_setOf_one_lt_t g
    rwa [e] at h
  have hopen : IsOpen (S.proj '' horoball g) := S.proj_isOpenMap _ (isOpen_horoball g)
  rw [frontier, hclosure, hopen.interior_eq]
  exact S.proj_image_closedHoroball_diff_of_isCuspHoroball hg

/-- A horosphere about a point of the boundary plane does not project to a torus in a cusp
model: if the elements of the group preserve heights, and the coordinate `g` does not fix the
point at infinity, then the image of the horosphere with coordinate `g` is not compact. -/
theorem not_isCompact_proj_image_horosphere (S : CompleteStructure X)
    (hΓ : ∀ γ ∈ S.Γ, ∀ p : UpperHalfSpace, (γ p).t = p.t) (hc : g 1 0 ≠ 0) :
    ¬ IsCompact (S.proj '' ((fun p : UpperHalfSpace => g • p) '' {p | p.t = 1})) := by
  intro hK
  set U : ℕ → Set X := fun n => S.proj '' {q | 1 / ((n : ℝ) + 1) < q.t} with hU
  have hUo : ∀ n, IsOpen (U n) := fun n =>
    S.proj_isOpenMap _ (isOpen_lt continuous_const (continuous_snd.comp continuous_coords))
  have hcov : S.proj '' ((fun p : UpperHalfSpace => g • p) '' {p | p.t = 1}) ⊆ ⋃ n, U n := by
    intro x _
    obtain ⟨p, rfl⟩ := S.proj_surj x
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt p.t_pos
    exact mem_iUnion.2 ⟨n, p, hn, rfl⟩
  have hdir : Directed (· ⊆ ·) U := by
    refine Monotone.directed_le fun n n' hnn' =>
      image_mono fun q (hq : 1 / ((n : ℝ) + 1) < q.t) => ?_
    refine lt_of_le_of_lt ?_ hq
    have : (n : ℝ) ≤ n' := by exact_mod_cast hnn'
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  obtain ⟨n, hn⟩ := hK.elim_directed_cover U hUo hcov hdir
  -- a point of the horosphere of small height
  set z : ℂ := (((n : ℝ) + 1 : ℝ) - g 1 1) / g 1 0 with hz
  have hmem : S.proj (g • UpperHalfSpace.mk z 1 one_pos) ∈ U n :=
    hn ⟨_, ⟨UpperHalfSpace.mk z 1 one_pos, rfl, rfl⟩, rfl⟩
  have hlt : 1 / ((n : ℝ) + 1) < (g • UpperHalfSpace.mk z 1 one_pos).t :=
    (S.proj_mem_image_setOf_lt_t_iff hΓ _ _).1 hmem
  rw [UpperHalfSpace.smul_t] at hlt
  have hden : ((n : ℝ) + 1) ^ 2 ≤ UpperHalfSpace.denom g (UpperHalfSpace.mk z 1 one_pos) := by
    unfold UpperHalfSpace.denom
    have e : g 1 0 * (UpperHalfSpace.mk z 1 one_pos).z + g 1 1 = (((n : ℝ) + 1 : ℝ) : ℂ) := by
      change g 1 0 * z + g 1 1 = _
      rw [hz]
      field_simp
      ring
    rw [e, Complex.normSq_ofReal]
    have := Complex.normSq_nonneg (g 1 0)
    have h1 : (0 : ℝ) ≤ (UpperHalfSpace.mk z 1 one_pos).t ^ 2 := sq_nonneg _
    nlinarith [mul_nonneg this h1]
  have hn0 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h1 : (UpperHalfSpace.mk z 1 one_pos).t /
      UpperHalfSpace.denom g (UpperHalfSpace.mk z 1 one_pos) ≤ 1 / ((n : ℝ) + 1) := by
    change (1 : ℝ) / _ ≤ _
    refine one_div_le_one_div_of_le hn0 (le_trans ?_ hden)
    nlinarith
  exact absurd hlt (not_lt.2 h1)

end CompleteStructure

/-- In the model of a rank two cusp, the image of a horosphere about a point of the boundary
plane is not compact: it is not a torus, though the image of each horizontal horosphere is. -/
theorem not_isCompact_proj_image_horosphere_cuspModel (w₁ w₂ : ℂ)
    (h : LinearIndependent ℝ ![w₁, w₂]) {g : SpecialLinearGroup (Fin 2) ℂ} (hc : g 1 0 ≠ 0) :
    ¬ IsCompact ((cuspModel w₁ w₂ h).proj ''
      ((fun p : UpperHalfSpace => g • p) '' {p | p.t = 1})) :=
  (cuspModel w₁ w₂ h).not_isCompact_proj_image_horosphere
    (fun _ hγ p => apply_t_of_mem_closure_pair_translation hγ p) hc

end Hyperbolic
