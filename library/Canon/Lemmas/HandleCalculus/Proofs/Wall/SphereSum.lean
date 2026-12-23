/-
Second classes of spheres glued from discs.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Wall.SumHomology
import Canon.Lemmas.SingularHomology.SubdivisionCarried
import Canon.Lemmas.SingularHomology.ChainHom
import Canon.Lemmas.Manifold.SphereFundamentalCycleUnique
import Canon.Lemmas.Bordism.Lagrangian

/-!
# Spheres glued from two discs

Two discs with the same boundary curve make a sphere.  For three such discs the classes of the
spheres add: the class of the first and third is that of the first and second plus that of the
second and third.

## Main definitions

* `HandleCalculus.Wall.capProj`: the projection of the sphere to the disc.
* `HandleCalculus.Wall.glueCaps`: the sphere made of two discs with common boundary.

## Main results

* `HandleCalculus.Wall.push₂_glueCaps_add`: the classes add.
-/

open Set Function Topology Metric AlgebraicTopology SingularHomology

noncomputable section

namespace HandleCalculus.Wall

/-- The two-sphere. -/
private abbrev S2 : Type := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- The plane. -/
private abbrev R2 : Type := EuclideanSpace ℝ (Fin 2)

/-- The projection of the sphere to the plane of its equator. -/
def capProj : C(S2, R2) :=
  ⟨fun p => !₂[(p : EuclideanSpace ℝ (Fin 3)) 0, (p : EuclideanSpace ℝ (Fin 3)) 1], by fun_prop⟩

/-- The equator projects to the unit circle. -/
theorem norm_capProj {p : S2} (hp : (p : EuclideanSpace ℝ (Fin 3)) 2 = 0) : ‖capProj p‖ = 1 := by
  have h := EuclideanSpace.norm_sq_eq (p : EuclideanSpace ℝ (Fin 3))
  rw [norm_eq_of_mem_sphere, Fin.sum_univ_three, hp] at h
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simpa [capProj] using h.symm

variable {X : Type} [TopologicalSpace X]

/-- The sphere made of the disc `a` above and the disc `b` below. -/
def glueCaps (a b : C(R2, X)) (h : ∀ v, ‖v‖ = 1 → a v = b v) : C(S2, X) :=
  ⟨fun p => if 0 ≤ (p : EuclideanSpace ℝ (Fin 3)) 2 then a (capProj p) else b (capProj p),
    continuous_if_le continuous_const (by fun_prop)
      (a.continuous.comp capProj.continuous).continuousOn
      (b.continuous.comp capProj.continuous).continuousOn
      fun _ hp => h _ (norm_capProj hp.symm)⟩

/-- The upper half. -/
theorem glueCaps_of_nonneg {a b : C(R2, X)} (h : ∀ v, ‖v‖ = 1 → a v = b v) {p : S2}
    (hp : 0 ≤ (p : EuclideanSpace ℝ (Fin 3)) 2) : glueCaps a b h p = a (capProj p) :=
  if_pos hp

/-- The lower half. -/
theorem glueCaps_of_nonpos {a b : C(R2, X)} (h : ∀ v, ‖v‖ = 1 → a v = b v) {p : S2}
    (hp : (p : EuclideanSpace ℝ (Fin 3)) 2 ≤ 0) : glueCaps a b h p = b (capProj p) := by
  rcases hp.lt_or_eq with hp | hp
  · exact if_neg (not_le.2 hp)
  · rw [glueCaps_of_nonneg h hp.ge, h _ (norm_capProj hp)]

/-- The height after squeezing the belt `|z| ≤ 1/2` onto the equator. -/
private def beltHeight (z : ℝ) : ℝ :=
  max (2 * z - 1) 0 + min (2 * z + 1) 0

/-- The squeeze of the belt is homotopic to the identity. -/
private theorem exists_beltSqueeze : ∃ r : C(S2, S2), r.Homotopic (ContinuousMap.id S2) ∧
    (∀ p : S2, -(1 / 2) ≤ (p : EuclideanSpace ℝ (Fin 3)) 2 →
      0 ≤ (r p : EuclideanSpace ℝ (Fin 3)) 2) ∧
    ∀ p : S2, (p : EuclideanSpace ℝ (Fin 3)) 2 ≤ 1 / 2 →
      (r p : EuclideanSpace ℝ (Fin 3)) 2 ≤ 0 := by
  let w : unitInterval × S2 → EuclideanSpace ℝ (Fin 3) := fun q =>
    (q.2 : EuclideanSpace ℝ (Fin 3)) + ((1 - (q.1 : ℝ)) *
      (beltHeight ((q.2 : EuclideanSpace ℝ (Fin 3)) 2) - (q.2 : EuclideanSpace ℝ (Fin 3)) 2)) •
        EuclideanSpace.single (2 : Fin 3) (1 : ℝ)
  have hw : Continuous w := by unfold w beltHeight; fun_prop
  have hw0 : ∀ q, w q ≠ 0 := fun q h => by
    obtain ⟨t, p⟩ := q
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h
    have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h
    simp [w] at h0 h1 h2
    have hn := EuclideanSpace.norm_sq_eq (p : EuclideanSpace ℝ (Fin 3))
    rw [norm_eq_of_mem_sphere, Fin.sum_univ_three] at hn
    simp [h0, h1] at hn
    rcases sq_eq_one_iff.1 hn.symm with hz | hz <;> rw [hz] at h2 <;>
      norm_num [beltHeight] at h2
  have hmem : ∀ q, ‖w q‖⁻¹ • w q ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := fun q => by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 (hw0 q))]
  let N : C(unitInterval × S2, S2) :=
    ⟨fun q => ⟨‖w q‖⁻¹ • w q, hmem q⟩,
      ((hw.norm.inv₀ fun q => norm_ne_zero_iff.2 (hw0 q)).smul hw).subtype_mk hmem⟩
  refine ⟨N.comp ⟨fun p => (0, p), by fun_prop⟩, ⟨⟨⟨N, N.continuous⟩, fun p => rfl,
    fun p => Subtype.ext ?_⟩⟩, fun p hp => ?_, fun p hp => ?_⟩
  · simp [N, w, norm_eq_of_mem_sphere]
  · have e : (w (0, p)) 2 = beltHeight ((p : EuclideanSpace ℝ (Fin 3)) 2) := by simp [w]
    simp only [N, ContinuousMap.comp_apply, ContinuousMap.coe_mk, PiLp.smul_apply, smul_eq_mul]
    refine mul_nonneg (inv_nonneg.2 (norm_nonneg _)) (e ▸ ?_)
    rw [beltHeight, min_eq_right (by linarith), add_zero]
    exact le_max_right _ _
  · have e : (w (0, p)) 2 = beltHeight ((p : EuclideanSpace ℝ (Fin 3)) 2) := by simp [w]
    simp only [N, ContinuousMap.comp_apply, ContinuousMap.coe_mk, PiLp.smul_apply, smul_eq_mul]
    refine mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 (norm_nonneg _)) (e ▸ ?_)
    rw [beltHeight, max_eq_right (by linarith), zero_add]
    exact min_le_right _ _

/-- The class of a chain. -/
private abbrev classOf {Y : Type} [TopologicalSpace Y] (z : singularChain Y 2) : H₂ Y :=
  cycleClass ℤ (singularChainComplexB ℤ Y) 2 ((singularChainLinearEquivFinsupp ℤ Y 2).symm z)

/-- Maps which agree on the simplices of a chain push it to the same chain. -/
private theorem singularChainPush_congr {Y : Type} [TopologicalSpace Y] {f g : C(S2, Y)} {n : ℕ}
    {c : singularChain S2 n}
    (h : ∀ σ ∈ c.support, ∀ t, f (SingularSimplex.toMap σ t) = g (SingularSimplex.toMap σ t)) :
    singularChainPush n f c = singularChainPush n g c := by
  simp only [singularChainPush, Finsupp.lmapDomain_apply]
  exact Finsupp.mapDomain_congr fun σ hσ => SingularSimplex.ext_toMap fun t => h σ hσ t

/-- Every second class of the sphere gives two discs whose images make its images. -/
private theorem exists_discChains (γ : H₂ S2) :
    ∃ Δ Δ' : singularChain R2 2, singularChainBoundary R2 2 (Δ + Δ') = 0 ∧
      ∀ {Y : Type} [TopologicalSpace Y] (a b : C(R2, Y)) (h : ∀ v, ‖v‖ = 1 → a v = b v),
        singularChainBoundary Y 2 (singularChainPush 2 a Δ + singularChainPush 2 b Δ') = 0 ∧
          push₂ (glueCaps a b h) γ =
            classOf (singularChainPush 2 a Δ + singularChainPush 2 b Δ') := by
  classical
  obtain ⟨r, hr, hup, hdown⟩ := exists_beltSqueeze
  obtain ⟨x, hx, rfl⟩ := exists_cycleClass ℤ 2 γ
  obtain ⟨z, rfl⟩ := (singularChainLinearEquivFinsupp ℤ S2 2).symm.surjective x
  have hz : singularChainBoundary S2 2 z = 0 := by
    have h := LinearMap.congr_fun
      (singularChainBoundary_comp_singularChainLinearEquivFinsupp (X := S2) 1)
      ((singularChainLinearEquivFinsupp ℤ S2 2).symm z)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at h
    rw [h, (isCycle_succ_iff ℤ 1 _).1 hx, map_zero]
  -- small simplices
  let U : Set S2 := {p | -(1 / 2) < (p : EuclideanSpace ℝ (Fin 3)) 2}
  let V : Set S2 := {p | (p : EuclideanSpace ℝ (Fin 3)) 2 < 1 / 2}
  have hUV : ⋃ W ∈ ({U, V} : Set (Set S2)), interior W = univ := by
    have hU : IsOpen U := isOpen_lt continuous_const (by fun_prop)
    have hV : IsOpen V := isOpen_lt (by fun_prop) continuous_const
    rw [biUnion_pair, hU.interior_eq, hV.interior_eq, eq_univ_iff_forall]
    intro p
    rcases lt_or_ge ((p : EuclideanSpace ℝ (Fin 3)) 2) (1 / 2) with hp | hp
    · exact Or.inr hp
    · exact Or.inl (show -(1 / 2) < (p : EuclideanSpace ℝ (Fin 3)) 2 by linarith)
  obtain ⟨z', hz'b, hsmall, v, hv, w, hw⟩ := exists_small_boundary_eq_sub_sub (S := (∅ : Set S2))
    hUV (μ := z) (by rw [hz]; exact Submodule.zero_mem _)
  have hv0 : v = 0 := eq_zero_of_mem_singularChainsIn_of_disjoint
    (disjoint_bot_left (a := (∅ : Set S2))) hv hv
  have hz' : singularChainBoundary S2 2 z' = 0 := eq_zero_of_mem_singularChainsIn_of_disjoint
    (disjoint_bot_left (a := (∅ : Set S2))) hz'b hz'b
  rw [hv0, sub_zero] at hw
  have hsame : classOf z = classOf z' := (cycleClass_symm_eq_iff z z' hz hz').2 ⟨w, hw⟩
  let zU := z'.filter fun σ => ∀ t, SingularSimplex.toMap σ t ∈ U
  let zV := z'.filter fun σ => ¬∀ t, SingularSimplex.toMap σ t ∈ U
  have hsplit : zU + zV = z' := Finsupp.filter_add_filter_not _ _
  refine ⟨singularChainPush 2 (capProj.comp r) zU, singularChainPush 2 (capProj.comp r) zV, ?_,
    fun {Y} _ a b h => ?_⟩
  · rw [← map_add, hsplit, singularChainBoundary_singularChainPush, hz', map_zero]
  have hpush : singularChainPush 2 ((glueCaps a b h).comp r) z' =
      singularChainPush 2 a (singularChainPush 2 (capProj.comp r) zU) +
        singularChainPush 2 b (singularChainPush 2 (capProj.comp r) zV) := by
    rw [← singularChainPush_comp, ← singularChainPush_comp, ← hsplit, map_add]
    refine congrArg₂ (· + ·) (singularChainPush_congr fun σ hσ t => ?_)
      (singularChainPush_congr fun σ hσ t => ?_)
    · rw [Finsupp.support_filter, Finset.mem_filter] at hσ
      exact glueCaps_of_nonneg h (hup (SingularSimplex.toMap σ t) (le_of_lt (hσ.2 t)))
    · rw [Finsupp.support_filter, Finset.mem_filter] at hσ
      obtain ⟨W, hW, hσW⟩ := hsmall σ hσ.1
      rcases hW with rfl | rfl
      · exact absurd hσW hσ.2
      · exact glueCaps_of_nonpos h (hdown (SingularSimplex.toMap σ t) (le_of_lt (hσW t)))
  rw [← hpush]
  refine ⟨by rw [singularChainBoundary_singularChainPush, hz', map_zero], ?_⟩
  have hom : (glueCaps a b h).Homotopic ((glueCaps a b h).comp r) :=
    (ContinuousMap.Homotopic.comp (.refl (glueCaps a b h)) hr).symm
  refine (LinearMap.congr_fun (push₂_congr hom) _).trans ?_
  exact (congrArg (push₂ ((glueCaps a b h).comp r)) hsame).trans
    (homologyMap_cycleClass_symm ((glueCaps a b h).comp r) z' hz')

/-- **The classes of glued spheres add.** -/
theorem push₂_glueCaps_add {a b c : C(R2, X)} (hab : ∀ v, ‖v‖ = 1 → a v = b v)
    (hbc : ∀ v, ‖v‖ = 1 → b v = c v) (γ : H₂ S2) :
    push₂ (glueCaps a b hab) γ + push₂ (glueCaps b c hbc) γ =
      push₂ (glueCaps a c fun v hv => (hab v hv).trans (hbc v hv)) γ := by
  obtain ⟨Δ, Δ', hsum, hglue⟩ := exists_discChains γ
  obtain ⟨h₁, e₁⟩ := hglue a b hab
  obtain ⟨h₂, e₂⟩ := hglue b c hbc
  obtain ⟨h₃, e₃⟩ := hglue a c fun v hv => (hab v hv).trans (hbc v hv)
  rw [e₁, e₂, e₃]
  have h₄ : singularChainBoundary X 2 (singularChainPush 2 b (Δ + Δ')) = 0 := by
    rw [singularChainBoundary_singularChainPush, hsum, map_zero]
  obtain ⟨W, hW⟩ := exists_boundary_eq_of_subsingleton_homology 1
    (subsingleton_singularHomology_of_contractibleSpace (ModuleCat.of ℤ (ULift.{0} ℤ))
      (show (2 : ℕ) ≠ 0 by norm_num) R2) hsum
  refine (cycleClass_add ℤ 2 _ _ (isCycle_singularChainLinearEquivFinsupp_symm _ h₁)
    (isCycle_singularChainLinearEquivFinsupp_symm _ h₂)).symm.trans ?_
  refine (congrArg (cycleClass ℤ (singularChainComplexB ℤ X) 2) (map_add
    (singularChainLinearEquivFinsupp ℤ X 2).symm _ _).symm).trans ?_
  refine (cycleClass_symm_eq_iff _ _ (by rw [map_add, h₁, h₂, add_zero]) h₃).2
    ⟨singularChainPush 3 b W, ?_⟩
  rw [singularChainBoundary_singularChainPush, hW, map_add]
  abel

end HandleCalculus.Wall
