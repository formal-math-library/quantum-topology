/-
Small simplices of a covering are straightened by radial projection downstairs.
-/
import Canon.Lemmas.SingularHomology.TupleProduct
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.Homotopy.Lifting

/-!
# Straightening small simplices

Let `p : E → X` be a covering and `ι : X → V` an embedding into the unit sphere of a normed space.
Given a map `f` of `V`, a singular simplex `τ` of `E` whose downstairs image moves, by radial
projection of the linear homotopy, to the radial simplex with vertices `f (ι (p (τ eᵢ)))` lifts
to the homotopy of `τ` to its straightening.  Straightening commutes with faces and with covering
transformations, and on a 1-cycle it adds a boundary.

## Main definitions

* `RadialStraightening.IsStraightening`, `RadialStraightening.straighten`: the lifted homotopy and
  the straightened simplex.
* `RadialStraightening.straightenChain`: straightening of chains.

## Main results

* `RadialStraightening.exists_isStraightening`: existence, when everything stays in a convex set
  projecting into the image.
* `RadialStraightening.sbdry_straightenChain`: it is a chain map on straightenable chains.
* `RadialStraightening.exists_sbdry_eq_straighten_sub`: it preserves the class of a 1-cycle.
-/

open SingularSubdivision Topology Finsupp

noncomputable section

namespace RadialStraightening

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The radial projection to the unit sphere. -/
def radial (v : V) : V := ‖v‖⁻¹ • v

/-- The radial projection fixes unit vectors. -/
theorem radial_of_norm_one {v : V} (h : ‖v‖ = 1) : radial v = v := by
  rw [radial, h, inv_one, one_smul]

variable {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] {n k : ℕ}

/-- The linear homotopy downstairs from a simplex to the simplex with moved vertices. -/
def segPoint (q : E → V) (f : V → V) (τ : C(Splx n, E)) (z : unitInterval × Splx n) : V :=
  (1 - (z.1 : ℝ)) • q (τ z.2) + (z.1 : ℝ) • ∑ i, z.2 i • f (q (τ (stdSimplex.vertex i)))

/-- The homotopy `H` starts at `τ` and lies over the radial projection of the linear homotopy. -/
def IsStraightening (q : E → V) (f : V → V) (τ : C(Splx n, E)) (H : C(unitInterval × Splx n, E)) :
    Prop :=
  (∀ x, H (0, x) = τ x) ∧ ∀ z, q (H z) = radial (segPoint q f τ z)

open scoped Classical in
/-- The homotopy of a simplex to its straightening, and the constant one if there is none. -/
def straightenHomotopy (q : E → V) (f : V → V) (τ : C(Splx n, E)) : C(unitInterval × Splx n, E) :=
  if h : ∃ H, IsStraightening q f τ H then h.choose else τ.comp ContinuousMap.snd

/-- The straightened simplex. -/
def straighten (q : E → V) (f : V → V) (τ : C(Splx n, E)) : C(Splx n, E) :=
  (straightenHomotopy q f τ).comp ⟨fun x => (1, x), by fun_prop⟩

/-- Straightening of chains. -/
def straightenChain (q : E → V) (f : V → V) (n : ℕ) : SChain E n →ₗ[ℤ] SChain E n :=
  lmapDomain ℤ ℤ (straighten q f)

variable {q : E → V} {f : V → V}

/-- A straightenable simplex has a straightening homotopy. -/
theorem isStraightening_straightenHomotopy {τ : C(Splx n, E)}
    (h : ∃ H, IsStraightening q f τ H) :
    IsStraightening q f τ (straightenHomotopy q f τ) := by
  rw [straightenHomotopy, dif_pos h]
  exact h.choose_spec

/-- The vertices of a simplicial part of a simplex are vertices of the simplex. -/
theorem segPoint_comp_map (τ : C(Splx n, E)) (φ : Fin (k + 1) → Fin (n + 1)) (s : unitInterval)
    (x : Splx k) :
    segPoint q f (τ.comp ⟨stdSimplex.map φ, stdSimplex.continuous_map _⟩) (s, x) =
      segPoint q f τ (s, stdSimplex.map φ x) := by
  classical
  simp only [segPoint, ContinuousMap.comp_apply, ContinuousMap.coe_mk, stdSimplex.map_vertex]
  congr 2
  rw [← Finset.sum_fiberwise Finset.univ φ]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply, Finset.sum_smul]
  exact Finset.sum_congr rfl fun j hj => by rw [(Finset.mem_filter.1 hj).2]

/-- A straightening restricted to a simplicial part is one of the part. -/
theorem IsStraightening.comp_map {τ : C(Splx n, E)} {H : C(unitInterval × Splx n, E)}
    (h : IsStraightening q f τ H) (φ : Fin (k + 1) → Fin (n + 1)) :
    IsStraightening q f (τ.comp ⟨stdSimplex.map φ, stdSimplex.continuous_map _⟩)
      (H.comp ⟨fun z => (z.1, stdSimplex.map φ z.2),
        continuous_fst.prodMk ((stdSimplex.continuous_map _).comp continuous_snd)⟩) :=
  ⟨fun _ => h.1 _, fun z => (h.2 _).trans (congrArg radial (segPoint_comp_map τ φ z.1 z.2).symm)⟩

/-- Maps over the base carry straightenings to straightenings. -/
theorem IsStraightening.map {τ : C(Splx n, E)} {H : C(unitInterval × Splx n, E)}
    (h : IsStraightening q f τ H) (g : C(E, E)) (hg : ∀ e, q (g e) = q e) :
    IsStraightening q f (g.comp τ) (g.comp H) := by
  refine ⟨fun x => congrArg g (h.1 x), fun z => ?_⟩
  rw [ContinuousMap.comp_apply, hg, h.2]
  simp only [segPoint, ContinuousMap.comp_apply, hg]

variable {p : E → X} {ι : C(X, V)} (cov : IsCoveringMap p) (hι : IsEmbedding ι)
include cov hι

/-- Straightenings are unique. -/
theorem IsStraightening.unique {τ : C(Splx n, E)} {H H' : C(unitInterval × Splx n, E)}
    (h : IsStraightening (fun e => ι (p e)) f τ H)
    (h' : IsStraightening (fun e => ι (p e)) f τ H') :
    H = H' := by
  refine ContinuousMap.ext fun z => ?_
  obtain ⟨s, x⟩ := z
  have hpath := cov.eq_of_comp_eq (A := unitInterval) (g₁ := fun s => H (s, x))
    (g₂ := fun s => H' (s, x))
    (H.continuous.comp (Continuous.prodMk_left x)) (H'.continuous.comp (Continuous.prodMk_left x))
    (funext fun s => hι.injective ((h.2 (s, x)).trans (h'.2 (s, x)).symm)) 0
    ((h.1 x).trans (h'.1 x).symm)
  exact congrFun hpath s

/-- The straightening homotopy is the only straightening. -/
theorem straightenHomotopy_eq {τ : C(Splx n, E)} {H : C(unitInterval × Splx n, E)}
    (h : IsStraightening (fun e => ι (p e)) f τ H) :
    straightenHomotopy (fun e => ι (p e)) f τ = H :=
  (isStraightening_straightenHomotopy ⟨H, h⟩).unique cov hι h

/-- Straightening commutes with simplicial parts. -/
theorem straighten_comp_map {τ : C(Splx n, E)}
    (h : ∃ H, IsStraightening (fun e => ι (p e)) f τ H) (φ : Fin (k + 1) → Fin (n + 1)) :
    straighten (fun e => ι (p e)) f (τ.comp ⟨stdSimplex.map φ, stdSimplex.continuous_map _⟩) =
      (straighten (fun e => ι (p e)) f τ).comp
        ⟨stdSimplex.map φ, stdSimplex.continuous_map _⟩ := by
  rw [straighten, straighten, straightenHomotopy_eq cov hι
    ((isStraightening_straightenHomotopy h).comp_map φ)]
  rfl

/-- Straightening commutes with covering transformations. -/
theorem straighten_comp (τ : C(Splx n, E)) (g : E ≃ₜ E) (hg : ∀ e, p (g e) = p e) :
    straighten (fun e => ι (p e)) f ((g : C(E, E)).comp τ) =
      (g : C(E, E)).comp (straighten (fun e => ι (p e)) f τ) := by
  have hq : ∀ e, ι (p ((g : C(E, E)) e)) = ι (p e) := fun e => congrArg ι (hg e)
  by_cases h : ∃ H, IsStraightening (fun e => ι (p e)) f τ H
  · rw [straighten, straighten, straightenHomotopy_eq cov hι
      ((isStraightening_straightenHomotopy h).map _ hq)]
    rfl
  · have h' : ¬ ∃ H, IsStraightening (fun e => ι (p e)) f ((g : C(E, E)).comp τ) H := by
      rintro ⟨H, hH⟩
      refine h ⟨(g.symm : C(E, E)).comp H, ?_⟩
      have := hH.map (g.symm : C(E, E)) fun e => by
        rw [← hg ((g.symm : C(E, E)) e)]
        simp
      convert this using 1
      ext x
      simp
    rw [straighten, straighten, straightenHomotopy, straightenHomotopy, dif_neg h, dif_neg h']
    rfl

/-- A simplex downstairs near a convex set that projects into the image can be straightened. -/
theorem exists_isStraightening (hn : ∀ x, ‖ι x‖ = 1) {τ : C(Splx n, E)} {B : Set V}
    (hB : Convex ℝ B) (hB' : ∀ u ∈ B, u ≠ 0 ∧ radial u ∈ Set.range ι)
    (hτ : ∀ x, ι (p (τ x)) ∈ B) (hf : ∀ i, f (ι (p (τ (stdSimplex.vertex i)))) ∈ B) :
    ∃ H, IsStraightening (fun e => ι (p e)) f τ H := by
  set q : E → V := fun e => ι (p e)
  have hq : Continuous q := ι.continuous.comp cov.continuous
  have hmem : ∀ z, segPoint q f τ z ∈ B := fun z =>
    hB (hτ z.2) (hB.sum_mem (fun i _ => z.2.2.1 i) z.2.2.2 fun i _ => hf i)
      (sub_nonneg.2 z.1.2.2) z.1.2.1 (by ring)
  have hseg : Continuous (segPoint q f τ) := by
    refine ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
      (hq.comp (τ.continuous.comp continuous_snd))).add ?_
    refine (continuous_subtype_val.comp continuous_fst).smul (continuous_finsetSum _ fun i _ => ?_)
    exact (((continuous_apply i).comp continuous_subtype_val).comp continuous_snd).smul
      continuous_const
  choose G hG using fun z => (hB' _ (hmem z)).2
  have hGc : Continuous G := by
    rw [hι.continuous_iff]
    refine ((hseg.norm.inv₀ fun z => norm_ne_zero_iff.2 (hB' _ (hmem z)).1).smul hseg).congr
      fun z => ?_
    exact (hG z).symm
  have hG0 : ∀ x, G (0, x) = p (τ x) := fun x => hι.injective (by
    rw [hG]
    simp [segPoint, q, radial_of_norm_one (hn _)])
  exact ⟨cov.liftHomotopy ⟨G, hGc⟩ τ hG0, fun x => cov.liftHomotopy_zero _ τ _ x, fun z =>
    (congrArg ι (congrFun (cov.liftHomotopy_lifts ⟨G, hGc⟩ τ hG0) z)).trans (hG z)⟩

omit cov hι in
/-- The straightened simplex lies over the radial simplex of the moved vertices. -/
theorem apply_straighten {τ : C(Splx n, E)} (h : ∃ H, IsStraightening q f τ H) (x : Splx n) :
    q (straighten q f τ x) = radial (∑ i, x i • f (q (τ (stdSimplex.vertex i)))) := by
  refine ((isStraightening_straightenHomotopy h).2 (1, x)).trans ?_
  simp [segPoint]

/-- Straightening commutes with the boundary on straightenable chains. -/
theorem sbdry_straightenChain {c : SChain E (n + 1)}
    (h : ∀ τ ∈ c.support, ∃ H, IsStraightening (fun e => ι (p e)) f τ H) :
    sbdry E n (straightenChain (fun e => ι (p e)) f (n + 1) c) =
      straightenChain (fun e => ι (p e)) f n (sbdry E n c) := by
  simp only [straightenChain, sbdry, LinearMap.sum_apply, LinearMap.smul_apply, lmapDomain_apply,
    map_sum, map_smul, ← mapDomain_comp]
  refine Finset.sum_congr rfl fun i _ => congrArg _ ?_
  exact mapDomain_congr fun τ hτ => (straighten_comp_map cov hι (h τ hτ) i.succAbove).symm

/-- Straightening commutes with covering transformations on chains. -/
theorem straightenChain_mapDomain (c : SChain E n) (g : E ≃ₜ E) (hg : ∀ e, p (g e) = p e) :
    straightenChain (fun e => ι (p e)) f n (mapDomain (fun τ => (g : C(E, E)).comp τ) c) =
      mapDomain (fun τ => (g : C(E, E)).comp τ) (straightenChain (fun e => ι (p e)) f n c) := by
  simp only [straightenChain, lmapDomain_apply, ← mapDomain_comp]
  exact mapDomain_congr fun τ _ => straighten_comp cov hι τ g hg

omit cov hι in
/-- The square `[0, 1] × Δ¹` as the image of the tetrahedron on its corners. -/
def squareMap : C(Splx 3, unitInterval × Splx 1) :=
  ⟨fun x => (⟨x 2 + x 3, add_nonneg (x.2.1 2) (x.2.1 3), by
      have h := x.2.2
      rw [Fin.sum_univ_four] at h
      have h0 : 0 ≤ x.1 0 := x.2.1 0
      have h1 : 0 ≤ x.1 1 := x.2.1 1
      change x.1 2 + x.1 3 ≤ 1
      linarith⟩,
    stdSimplex.map (fun a : Fin 4 => ![(0 : Fin 2), 1, 0, 1] a) x),
    (Continuous.subtype_mk (((continuous_apply 2).comp continuous_subtype_val).add
      ((continuous_apply 3).comp continuous_subtype_val)) _).prodMk
      (stdSimplex.continuous_map _)⟩

/-- The path of a point under straightening, as a 1-simplex. -/
def straightenPath (q : E → V) (f : V → V) (e : E) : C(Splx 1, E) :=
  (straightenHomotopy q f (ContinuousMap.const (Splx 0) e)).comp
    ⟨fun x => (⟨x 1, x.2.1 1, stdSimplex.le_one x 1⟩, stdSimplex.vertex 0),
      (Continuous.subtype_mk ((continuous_apply 1).comp continuous_subtype_val) _).prodMk
        continuous_const⟩

/-- The path of a vertex of a straightenable simplex runs along the edge of the homotopy. -/
theorem straightenPath_vertex {τ : C(Splx n, E)}
    (h : ∃ H, IsStraightening (fun e => ι (p e)) f τ H) (i : Fin (n + 1)) (x : Splx 1) :
    straightenPath (fun e => ι (p e)) f (τ (stdSimplex.vertex i)) x =
      straightenHomotopy (fun e => ι (p e)) f τ
        (⟨x 1, x.2.1 1, stdSimplex.le_one x 1⟩, stdSimplex.vertex i) := by
  have hc : τ.comp ⟨stdSimplex.map (fun _ : Fin 1 => i), stdSimplex.continuous_map _⟩ =
      ContinuousMap.const (Splx 0) (τ (stdSimplex.vertex i)) := by
    ext y
    rw [Subsingleton.elim y (stdSimplex.vertex 0)]
    simp
  rw [straightenPath, ← hc, straightenHomotopy_eq cov hι
    ((isStraightening_straightenHomotopy h).comp_map fun _ : Fin 1 => i)]
  simp

/-- **Straightening preserves the class of a 1-cycle.** -/
theorem exists_sbdry_eq_straighten_sub {z : SChain E 1} (hz : sbdry E 0 z = 0)
    (h : ∀ τ ∈ z.support, ∃ H, IsStraightening (fun e => ι (p e)) f τ H) :
    ∃ w, sbdry E 1 w = straightenChain (fun e => ι (p e)) f 1 z - z := by
  set q : E → V := fun e => ι (p e)
  let W : SChain E 0 →ₗ[ℤ] SChain E 1 :=
    lmapDomain ℤ ℤ fun σ => straightenPath q f (σ (stdSimplex.vertex 0))
  let v : Fin 4 → Splx 3 := stdSimplex.vertex
  let T : TupleComplex.Chain (Splx 3) 3 :=
    single ![v 0, v 2, v 3] 1 - single ![v 0, v 1, v 3] 1
  let P : C(Splx 1, E) → SChain E 2 := fun σ =>
    real ((straightenHomotopy q f σ).comp squareMap) 2 T
  refine ⟨Finsupp.linearCombination ℤ P z, ?_⟩
  have key : ∀ σ ∈ z.support, sbdry E 1 (P σ) =
      single (straighten q f σ) 1 - single σ 1 - W (sbdry E 0 (single σ 1)) := by
    intro σ hσ
    have hH := isStraightening_straightenHomotopy (h σ hσ)
    have hedge : ∀ a c : Fin 4, affine ![v a, v c] =
        (⟨stdSimplex.map ![a, c], stdSimplex.continuous_map _⟩ : C(Splx 1, Splx 3)) := fun a c =>
      ContinuousMap.ext fun x => by
        refine Eq.trans ?_ (map_eq_affine _ x).symm
        congr 2
        funext i
        fin_cases i <;> rfl
    have h01 : ((straightenHomotopy q f σ).comp squareMap).comp (affine ![v 0, v 1]) = σ := by
      rw [hedge]
      ext x
      refine (congrArg (straightenHomotopy q f σ) (Prod.ext (Subtype.ext ?_) ?_)).trans (hH.1 x)
      · simp [squareMap, stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply, Finset.sum_filter,
          Fin.sum_univ_two]
      · simp only [squareMap, ContinuousMap.coe_mk, stdSimplex.map_comp_apply]
        convert stdSimplex.map_id_apply x using 3
        funext i
        fin_cases i <;> rfl
    have h23 : ((straightenHomotopy q f σ).comp squareMap).comp (affine ![v 2, v 3]) =
        straighten q f σ := by
      rw [hedge]
      ext x
      refine congrArg (straightenHomotopy q f σ) (Prod.ext (Subtype.ext ?_) ?_)
      · have hx := stdSimplex.sum_eq_one x
        rw [Fin.sum_univ_two] at hx
        simpa [squareMap, stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply, Finset.sum_filter,
          Fin.sum_univ_two] using hx
      · simp only [squareMap, ContinuousMap.coe_mk, stdSimplex.map_comp_apply]
        convert stdSimplex.map_id_apply x using 3
        funext i
        fin_cases i <;> rfl
    have hpath : ∀ i : Fin 2, ∀ a c : Fin 4, (a = 0 ∧ c = 2 ∧ i = 0) ∨ (a = 1 ∧ c = 3 ∧ i = 1) →
        ((straightenHomotopy q f σ).comp squareMap).comp (affine ![v a, v c]) =
          straightenPath q f (σ (stdSimplex.vertex i)) := by
      intro i a c hac
      rw [hedge]
      ext x
      rw [straightenPath_vertex cov hι (h σ hσ) i x]
      refine congrArg (straightenHomotopy q f σ) (Prod.ext (Subtype.ext ?_) ?_)
      · rcases hac with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
          simp [squareMap, stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply,
            Finset.sum_filter, Fin.sum_univ_two]
      · simp only [squareMap, ContinuousMap.coe_mk, stdSimplex.map_comp_apply]
        refine Subtype.ext (funext fun j => ?_)
        have hx := stdSimplex.sum_eq_one x
        rw [Fin.sum_univ_two] at hx
        rcases hac with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> fin_cases j <;>
          simp [stdSimplex.map, FunOnFinite.linearMap_apply_apply, Finset.sum_filter,
            Fin.sum_univ_two, hx]
    have hb : TupleComplex.bdry (Splx 3) 2 T =
        single ![v 2, v 3] 1 + single ![v 0, v 2] 1 - single ![v 1, v 3] 1 -
          single ![v 0, v 1] 1 := by
      simp only [T, map_sub, TupleComplex.bdry_single, Fin.sum_univ_succ, Fin.sum_univ_zero,
        TupleComplex.vecCons_comp_succAbove_zero, TupleComplex.vecCons_comp_succAbove_succ]
      simp
      abel
    simp only [P, sbdry_real, hb, map_sub, map_add, real_single]
    rw [h23, h01, hpath 0 0 2 (Or.inl ⟨rfl, rfl, rfl⟩), hpath 1 1 3 (Or.inr ⟨rfl, rfl, rfl⟩)]
    rw [sbdry_single]
    simp only [map_sum, map_zsmul]
    simp [W, face, Fin.sum_univ_succ, mapDomain_single]
    abel
  rw [Finsupp.linearCombination_apply, map_finsuppSum]
  rw [Finsupp.sum_congr (g2 := fun σ m =>
    m • (single (straighten q f σ) 1 - single σ 1 - W (sbdry E 0 (single σ 1))))
    fun σ hσ => (map_zsmul (sbdry E 1) (z σ) (P σ)).trans (congrArg (z σ • ·) (key σ hσ))]
  simp only [smul_sub, Finsupp.sum_sub, ← map_zsmul, smul_single, smul_eq_mul, mul_one]
  rw [← map_finsuppSum W, ← map_finsuppSum (sbdry E 0), Finsupp.sum_single, hz, map_zero, sub_zero]
  rfl

omit cov hι [NormedSpace ℝ V] in
/-- Subdivision commutes with push-forward. -/
theorem Sd_mapDomain {E' : Type*} [TopologicalSpace E'] (g : C(E, E')) (c : SChain E n) :
    Sd E' n (mapDomain (fun τ => g.comp τ) c) = mapDomain (fun τ => g.comp τ) (Sd E n c) := by
  suffices h : Sd E' n ∘ₗ lmapDomain ℤ ℤ (fun τ => g.comp τ) =
      lmapDomain ℤ ℤ (fun τ => g.comp τ) ∘ₗ Sd E n from LinearMap.congr_fun h c
  refine schain_hom_ext fun σ => ?_
  simp only [LinearMap.comp_apply, lmapDomain_apply, mapDomain_single, Sd_single, real,
    ← mapDomain_comp]
  rfl

end RadialStraightening
