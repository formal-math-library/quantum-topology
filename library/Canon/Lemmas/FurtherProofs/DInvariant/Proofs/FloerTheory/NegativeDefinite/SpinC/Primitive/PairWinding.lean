import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.SpinC.Primitive.PairPrimitive
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.SpinC.Primitive.PlaneWinding

/-!
# The winding difference of two sections

Over a loop of the base the pairs are trivialised by one loop of independent pairs; a determinant
class is there the class of the origin pulled back by the determinant.  So along two loops of
independent pairs over one loop of the base the values of `θ` differ by minus the winding number
of the ratio of their Plücker vectors.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.pairPrimitive_sub_eq_neg_winding`: the
  difference. -/

open CategoryTheory Simplicial Opposite AlgebraicTopology
  FurtherProofs.DInvariant.AlgebraicTopology Set FurtherProofs.DInvariant.FloerAnalysis
  OpenCochains FurtherProofs.DInvariant.OpenCochains

open scoped Real

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

open FurtherProofs.DInvariant

/-- Scaling of the pairs of vectors of `ℂ²` over an interval. -/
def scaleCoords : C(unitInterval × (unitInterval × ((ℂ × ℂ) × (ℂ × ℂ))),
    unitInterval × ((ℂ × ℂ) × (ℂ × ℂ))) :=
  ⟨fun q => (q.2.1, ((q.1 : ℝ) : ℂ) • q.2.2), by fun_prop⟩

/-- The determinant on pairs of vectors over an interval. -/
def detCoords : C(unitInterval × ((ℂ × ℂ) × (ℂ × ℂ)), ℂ) := coordDet.comp ⟨Prod.snd, continuous_snd⟩

/-- Independent pairs of vectors of `ℂ²` are joined by independent pairs. -/
theorem isPathConnected_coordIndependent {z z' : (ℂ × ℂ) × (ℂ × ℂ)} (hz : z ∈ coordIndependent)
    (hz' : z' ∈ coordIndependent) : JoinedIn coordIndependent z z' := by
  let f : C(ℂ, (ℂ × ℂ) × (ℂ × ℂ)) := ⟨fun w => (1 - w) • z + w • z', by fun_prop⟩
  let seg : ℂ → ℂ → Polynomial ℂ := fun u u' =>
    Polynomial.C u + Polynomial.X * Polynomial.C (u' - u)
  let P : Polynomial ℂ :=
    seg z.1.1 z'.1.1 * seg z.2.2 z'.2.2 - seg z.1.2 z'.1.2 * seg z.2.1 z'.2.1
  have hev : ∀ w, P.eval w = coordDet (f w) := fun w => by
    simp [P, seg, f, coordDet]
    ring
  have h0 : f 0 = z := by simp [f]
  have h1 : f 1 = z' := by simp [f]
  have hP : P ≠ 0 := fun h => hz <| by
    have := hev 0
    rw [h, Polynomial.eval_zero, h0] at this
    exact this.symm
  have hfin : {w | P.IsRoot w}.Finite := Polynomial.finite_setOfPred_isRoot hP
  have hconn := hfin.countable.isPathConnected_compl_of_one_lt_rank
    (by rw [Complex.rank_real_complex]; norm_num)
  have m0 : (0 : ℂ) ∈ {w | P.IsRoot w}ᶜ := fun h => hz (by
    have := hev 0
    rw [h, h0] at this
    exact this.symm)
  have m1 : (1 : ℂ) ∈ {w | P.IsRoot w}ᶜ := fun h => hz' (by
    have := hev 1
    rw [h, h1] at this
    exact this.symm)
  obtain ⟨γ, hγ⟩ := hconn.joinedIn 0 m0 1 m1
  exact ⟨(γ.map f.continuous).cast h0.symm h1.symm,
    fun t h => hγ t ((hev _).trans h)⟩

/-- A relative one-cocycle of pairs of `ℂ²` has one value on the segments from the origin. -/
theorem prismCochain_eq_of_cocycle {q : singularCochain ((ℂ × ℂ) × (ℂ × ℂ)) ℤ 1}
    (hq : q ∈ relativeCochains ℤ ((ℂ × ℂ) × (ℂ × ℂ)) ℤ coordIndependent 1)
    (hq' : singularCoboundary ℤ _ ℤ 1 q = 0) (H : C(unitInterval × ((ℂ × ℂ) × (ℂ × ℂ)),
      (ℂ × ℂ) × (ℂ × ℂ))) (h1 : ∀ z, H (1, z) = z) (h0 : ∀ z, H (0, z) = 0)
    {z z' : (ℂ × ℂ) × (ℂ × ℂ)} (hz : z ∈ coordIndependent) (hz' : z' ∈ coordIndependent) :
    Finsupp.linearCombination ℤ q (prismOperator H 0 (Finsupp.single (SingularSimplex.vertexAt z') 1)) =
      Finsupp.linearCombination ℤ q
        (prismOperator H 0 (Finsupp.single (SingularSimplex.vertexAt z) 1)) := by
  have := subsingleton_singularCohomology_of_contractibleSpace ℤ ((ℂ × ℂ) × (ℂ × ℂ)) ℤ
    (n := 0 + 1) (by norm_num)
  have h := @Subsingleton.elim (singularCohomologyB ℤ ((ℂ × ℂ) × (ℂ × ℂ)) ℤ (0 + 1)) this
    (Submodule.Quotient.mk ⟨q, mem_singularCocycles_iff.2 hq'⟩) 0
  obtain ⟨p, hp⟩ := (Submodule.Quotient.mk_eq_zero _).1 h
  simp only [Submodule.coe_subtype] at hp
  have hval : ∀ w, Finsupp.linearCombination ℤ q
      (prismOperator H 0 (Finsupp.single (SingularSimplex.vertexAt w) 1)) =
      p (SingularSimplex.vertexAt w) - p (SingularSimplex.vertexAt 0) := fun w => by
    rw [← hp, linearCombination_singularCoboundary, singularChainBoundary_prismOperator_zero,
      singularChainPush_single, singularChainPush_single, map_sub,
      Finsupp.linearCombination_single, Finsupp.linearCombination_single, one_smul, one_smul]
    congr 2 <;> refine SingularSimplex.ext_toMap fun s => ?_ <;>
      simp [singularSimplexMap_eq_ofMap, SingularSimplex.vertexAt, homotopySlice, h0, h1]
  obtain ⟨γ, hγ⟩ := isPathConnected_coordIndependent hz hz'
  have e : q (SingularSimplex.ofPath γ) = 0 :=
    mem_relativeCochains_iff_forall.1 hq _ fun s => by
      rw [SingularSimplex.toMap_ofPath]
      exact hγ _
  rw [← hp, singularCoboundary_zero_ofPath] at e
  rw [hval, hval]
  linarith

variable {B : Type} [TopologicalSpace B] {N : ℕ} {T : PlaneFamily B N}

/-- The trivialisation of the pairs over an interval by a path of pairs. -/
def trivialised {p p' : T.Pairs} (γ : Path p p') :
    C(unitInterval × ((ℂ × ℂ) × (ℂ × ℂ)), T.Pairs) :=
  ⟨fun q => ⟨((γ q.1).1.1, q.2.1.1 • (γ q.1).1.2.1 + q.2.1.2 • (γ q.1).1.2.2,
      q.2.2.1 • (γ q.1).1.2.1 + q.2.2.2 • (γ q.1).1.2.2), by
    obtain ⟨F, hF⟩ := T.exists_mem_frame (γ q.1).1.1
    have hu := (γ q.1).2.1
    have hv := (γ q.1).2.2
    rw [F.plane_eq _ hF] at hu hv ⊢
    obtain ⟨a, ha⟩ := hu
    obtain ⟨c, hc⟩ := hv
    simp only at ha hc
    refine ⟨⟨(q.2.1.1 * a.1 + q.2.1.2 * c.1, q.2.1.1 * a.2 + q.2.1.2 * c.2), ?_⟩,
      ⟨(q.2.2.1 * a.1 + q.2.2.2 * c.1, q.2.2.1 * a.2 + q.2.2.2 * c.2), ?_⟩⟩ <;>
    · simp only [← ha, ← hc, smul_add, add_smul, mul_smul]
      abel⟩, by fun_prop⟩

/-- The trivialisation carries independent pairs of `ℂ²` to independent pairs. -/
theorem mapsTo_trivialised {p p' : T.Pairs} {γ : Path p p'} (hγ : ∀ t, γ t ∈ T.independent) :
    MapsTo (trivialised γ) (Prod.snd ⁻¹' coordIndependent) T.independent := fun q hq h => by
  change plucker _ _ = 0 at h
  rw [trivialised, ContinuousMap.coe_mk, plucker_comb, smul_eq_zero] at h
  rcases h with h | h
  · exact hq h
  · exact hγ q.1 h

/-- The coordinates of a pair in the frame of an independent pair of its plane exist. -/
theorem exists_coords {p q : T.Pairs} (hp : p ∈ T.independent) (hb : q.1.1 = p.1.1) :
    ∃ z : (ℂ × ℂ) × (ℂ × ℂ), q.1.2.1 = z.1.1 • p.1.2.1 + z.1.2 • p.1.2.2 ∧
      q.1.2.2 = z.2.1 • p.1.2.1 + z.2.2 • p.1.2.2 := by
  obtain ⟨F, hF⟩ := T.exists_mem_frame p.1.1
  have hu := p.2.1
  have hv := p.2.2
  have hu' := q.2.1
  have hv' := q.2.2
  rw [hb] at hu' hv'
  rw [F.plane_eq _ hF] at hu hv hu' hv'
  obtain ⟨a, ha⟩ := hu
  obtain ⟨c, hc⟩ := hv
  simp only at ha hc
  have hd : a.1 * c.2 - a.2 * c.1 ≠ 0 := fun h0 => hp <| by
    rw [← ha, ← hc, plucker_comb, h0, zero_smul]
  have key : ∀ e : ℂ × ℂ, e.1 • F.fst p.1.1 + e.2 • F.snd p.1.1 =
      ((e.1 * c.2 - e.2 * c.1) / (a.1 * c.2 - a.2 * c.1)) • p.1.2.1 +
        ((a.1 * e.2 - a.2 * e.1) / (a.1 * c.2 - a.2 * c.1)) • p.1.2.2 := fun e => by
    rw [← ha, ← hc, smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul,
      add_add_add_comm, ← add_smul, ← add_smul]
    congr 2 <;> rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hd] <;> ring
  obtain ⟨e, he⟩ := hu'
  obtain ⟨e', he'⟩ := hv'
  exact ⟨(((e.1 * c.2 - e.2 * c.1) / (a.1 * c.2 - a.2 * c.1),
      (a.1 * e.2 - a.2 * e.1) / (a.1 * c.2 - a.2 * c.1)),
    ((e'.1 * c.2 - e'.2 * c.1) / (a.1 * c.2 - a.2 * c.1),
      (a.1 * e'.2 - a.2 * e'.1) / (a.1 * c.2 - a.2 * c.1))), he.symm.trans (key e),
      he'.symm.trans (key e')⟩

/-- The coefficient of a multiple of a Plücker vector, read by the Hermitian product. -/
def ratio (P Q : Fin N → Fin N → ℂ) : ℂ :=
  (∑ i, ∑ k, starRingEnd ℂ (P i k) * Q i k) / ∑ i, ∑ k, starRingEnd ℂ (P i k) * P i k

/-- The square of the length of a non-zero Plücker vector is not zero. -/
theorem sum_sum_conj_mul_self_ne_zero {P : Fin N → Fin N → ℂ} (hP : P ≠ 0) :
    ∑ i, ∑ k, starRingEnd ℂ (P i k) * P i k ≠ 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hP
  obtain ⟨k, hk⟩ := Function.ne_iff.1 hi
  rw [show ∑ i, ∑ k, starRingEnd ℂ (P i k) * P i k =
      ((∑ i, ∑ k, Complex.normSq (P i k) : ℝ) : ℂ) by
    push_cast
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by
      rw [Complex.normSq_eq_conj_mul_self], ne_eq, Complex.ofReal_eq_zero]
  exact (Finset.sum_pos' (fun j _ => Finset.sum_nonneg fun l _ => Complex.normSq_nonneg _)
    ⟨i, Finset.mem_univ _, Finset.sum_pos' (fun l _ => Complex.normSq_nonneg _)
      ⟨k, Finset.mem_univ _, Complex.normSq_pos.2 hk⟩⟩).ne'

/-- The ratio recovers the coefficient. -/
theorem ratio_smul {P : Fin N → Fin N → ℂ} (hP : P ≠ 0) (c : ℂ) : ratio P (c • P) = c := by
  rw [ratio, div_eq_iff (sum_sum_conj_mul_self_ne_zero hP)]
  simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring

/-- Coordinates along a path of independent pairs are continuous. -/
theorem exists_coords_path {p p' q q' : T.Pairs} (γ : Path p p') (γ' : Path q q')
    (hγ : ∀ t, γ t ∈ T.independent) (hb : ∀ t, (γ' t).1.1 = (γ t).1.1) :
    ∃ M : C(unitInterval, (ℂ × ℂ) × (ℂ × ℂ)), ∀ t, trivialised γ (t, M t) = γ' t := by
  choose z hz using fun t => exists_coords (hγ t) (hb t)
  have e : z = fun t => ((ratio (plucker (γ t).1.2.1 (γ t).1.2.2)
        (plucker (γ' t).1.2.1 (γ t).1.2.2),
      ratio (plucker (γ t).1.2.1 (γ t).1.2.2) (plucker (γ t).1.2.1 (γ' t).1.2.1)),
    (ratio (plucker (γ t).1.2.1 (γ t).1.2.2) (plucker (γ' t).1.2.2 (γ t).1.2.2),
      ratio (plucker (γ t).1.2.1 (γ t).1.2.2) (plucker (γ t).1.2.1 (γ' t).1.2.2))) := funext fun t => by
    have hP : plucker (γ t).1.2.1 (γ t).1.2.2 ≠ 0 := hγ t
    obtain ⟨h1, h2⟩ := hz t
    have l : ∀ a b : ℂ, plucker (a • (γ t).1.2.1 + b • (γ t).1.2.2) (γ t).1.2.2 =
        a • plucker (γ t).1.2.1 (γ t).1.2.2 ∧
        plucker (γ t).1.2.1 (a • (γ t).1.2.1 + b • (γ t).1.2.2) =
        b • plucker (γ t).1.2.1 (γ t).1.2.2 := fun a b => by
      constructor <;> funext i k <;>
        simp only [plucker, Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;> ring
    rw [h1, h2, (l _ _).1, (l _ _).2, (l _ _).1, (l _ _).2, ratio_smul hP, ratio_smul hP,
      ratio_smul hP, ratio_smul hP]
  have hu : Continuous fun t => (γ t).1.2.1 := by fun_prop
  have hv : Continuous fun t => (γ t).1.2.2 := by fun_prop
  have hu' : Continuous fun t => (γ' t).1.2.1 := by fun_prop
  have hv' : Continuous fun t => (γ' t).1.2.2 := by fun_prop
  have hr : ∀ {a b c d : unitInterval → Fin N → ℂ}, Continuous a → Continuous b → Continuous c →
      Continuous d → (∀ t, plucker (a t) (b t) ≠ 0) →
      Continuous fun t => ratio (plucker (a t) (b t)) (plucker (c t) (d t)) := by
    intro a b c d ha hb' hc hd h0
    have := fun i => (continuous_apply i).comp ha
    have := fun i => (continuous_apply i).comp hb'
    have := fun i => (continuous_apply i).comp hc
    have := fun i => (continuous_apply i).comp hd
    refine Continuous.div₀ ?_ ?_ fun t => sum_sum_conj_mul_self_ne_zero (h0 t) <;>
    · simp only [plucker]
      fun_prop
  have hc : Continuous z := by
    rw [e]
    exact ((hr hu hv hu' hv hγ).prodMk (hr hu hv hu hu' hγ)).prodMk
      ((hr hu hv hv' hv hγ).prodMk (hr hu hv hu hv' hγ))
  exact ⟨⟨z, hc⟩, fun t => Subtype.ext (Prod.ext (hb t).symm
    (Prod.ext (hz t).1.symm (hz t).2.symm))⟩

/-- Over an interval a determinant class is the determinant's. -/
theorem map_trivialised_eq {τ : relativeCohomology ℤ T.Pairs ℤ T.independent 2}
    (hτ : T.IsDeterminantClass τ) {p p' : T.Pairs} {γ : Path p p'}
    (hγ : ∀ t, γ t ∈ T.independent)
    (h : MapsTo detCoords (Prod.snd ⁻¹' coordIndependent) ({0}ᶜ : Set ℂ)) :
    relativeCohomology.map ℤ ℤ 2 (trivialised γ) (mapsTo_trivialised hγ) τ =
      relativeCohomology.map ℤ ℤ 2 detCoords h (complexClass ℤ) := by
  let i₀ : C((ℂ × ℂ) × (ℂ × ℂ), unitInterval × ((ℂ × ℂ) × (ℂ × ℂ))) :=
    ⟨fun z => (0, z), by fun_prop⟩
  let pr : C(unitInterval × ((ℂ × ℂ) × (ℂ × ℂ)), (ℂ × ℂ) × (ℂ × ℂ)) := ⟨Prod.snd, continuous_snd⟩
  have hi : MapsTo i₀ coordIndependent (Prod.snd ⁻¹' coordIndependent) := fun _ hz => hz
  have hpr : MapsTo pr (Prod.snd ⁻¹' coordIndependent) coordIndependent := fun _ hz => hz
  obtain ⟨F, hF⟩ := T.exists_mem_frame (γ 0).1.1
  obtain ⟨a, ha⟩ : (γ 0).1.2.1 ∈ range fun z : ℂ × ℂ =>
      z.1 • F.fst (γ 0).1.1 + z.2 • F.snd (γ 0).1.1 := by
    rw [← F.plane_eq _ hF]
    exact (γ 0).2.1
  obtain ⟨c, hc⟩ : (γ 0).1.2.2 ∈ range fun z : ℂ × ℂ =>
      z.1 • F.fst (γ 0).1.1 + z.2 • F.snd (γ 0).1.1 := by
    rw [← F.plane_eq _ hF]
    exact (γ 0).2.2
  simp only at ha hc
  have hg : a.1 * c.2 - a.2 * c.1 ≠ 0 := fun h0 => hγ 0 <| by
    rw [← ha, ← hc, plucker_comb, h0, zero_smul]
  let A : C((ℂ × ℂ) × (ℂ × ℂ), (ℂ × ℂ) × (ℂ × ℂ)) :=
    ⟨fun w => (w.1.1 • a + w.1.2 • c, w.2.1 • a + w.2.2 • c), by fun_prop⟩
  have hdet : coordDet.comp A = (scalarMap (a.1 * c.2 - a.2 * c.1)).comp coordDet :=
    ContinuousMap.ext fun w => by
      simp only [coordDet, A, scalarMap, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
        Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
  have hA : MapsTo A coordIndependent coordIndependent := fun w hw => by
    change coordDet (A w) ∈ ({0}ᶜ : Set ℂ)
    rw [show coordDet (A w) = (a.1 * c.2 - a.2 * c.1) * coordDet w from
      ContinuousMap.congr_fun hdet w]
    exact mul_ne_zero hg hw
  have e : (trivialised γ).comp i₀ = (F.pairs ⟨_, hF⟩).comp A := by
    refine ContinuousMap.ext fun w => Subtype.ext (Prod.ext rfl (Prod.ext ?_ ?_)) <;>
    simp only [trivialised, PlaneFamily.Frame.pairs, A, i₀, ContinuousMap.comp_apply,
      ContinuousMap.coe_mk, ← ha, ← hc, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul, add_smul, smul_add, smul_smul] <;>
    abel
  have h1 : MapsTo ((trivialised γ).comp i₀) coordIndependent T.independent :=
    (mapsTo_trivialised hγ).comp hi
  have h2 : MapsTo ((F.pairs ⟨_, hF⟩).comp A) coordIndependent T.independent :=
    (F.mapsTo_pairs ⟨_, hF⟩).comp hA
  have hfibre : relativeCohomology.map ℤ ℤ 2 i₀ hi
      (relativeCohomology.map ℤ ℤ 2 (trivialised γ) (mapsTo_trivialised hγ) τ) =
      relativeCohomology.map ℤ ℤ 2 coordDet mapsTo_coordDet (complexClass ℤ) := by
    rw [relativeCohomology.map_map ℤ ℤ 2 _ _ _ _ _ h1,
      relativeCohomology.map_congr ℤ ℤ 2 h1 h2 e,
      ← relativeCohomology.map_map ℤ ℤ 2 _ _ (F.mapsTo_pairs ⟨_, hF⟩) hA τ h2, hτ,
      PlaneFamily.map_coordDet_of_comp_eq hg hdet hA]
  have hc0 : MapsTo (i₀.comp pr) (Prod.snd ⁻¹' coordIndependent : Set (unitInterval × _))
      (Prod.snd ⁻¹' coordIndependent) := hi.comp hpr
  have hid := relativeCohomology.map_eq_of_homotopy ℤ ℤ 2 hc0 (Set.mapsTo_id _)
    (g := ContinuousMap.id _)
    (⟨fun q => (q.1 * q.2.1, q.2.2), by fun_prop⟩ :
      C(unitInterval × (unitInterval × ((ℂ × ℂ) × (ℂ × ℂ))),
        unitInterval × ((ℂ × ℂ) × (ℂ × ℂ))))
    (fun x => by simp [i₀, pr]) (fun x => by simp) (fun _ _ hx => hx)
  have := LinearMap.congr_fun (hid.trans (relativeCohomology.map_id ℤ ℤ _ 2 _)) (relativeCohomology.map ℤ ℤ 2 (trivialised γ)
    (mapsTo_trivialised hγ) τ)
  rw [LinearMap.id_apply,
    ← relativeCohomology.map_map ℤ ℤ 2 i₀ pr hi hpr _ hc0, hfibre,
    relativeCohomology.map_map ℤ ℤ 2 coordDet pr mapsTo_coordDet hpr _ h] at this
  exact this.symm

/-- The zero section over an interval, as a path. -/
def axisPath : Path ((0 : unitInterval), (0 : (ℂ × ℂ) × (ℂ × ℂ))) (1, 0) :=
  ⟨⟨fun t => (t, 0), by fun_prop⟩, rfl, rfl⟩

/-- The value of a cochain on the segment from the origin to a pair over a point of the interval. -/
def endValue (κ : singularCochain (unitInterval × ((ℂ × ℂ) × (ℂ × ℂ))) ℤ 1) (t : unitInterval)
    (z : (ℂ × ℂ) × (ℂ × ℂ)) : ℤ :=
  Finsupp.linearCombination ℤ κ
    (prismOperator scaleCoords 0 (Finsupp.single (SingularSimplex.vertexAt (t, z)) 1))

/-- The value of `θ` on a path read in a trivialisation. -/
theorem pairPrimitive_ofPath_trivialised {p p' : T.Pairs} (γ : Path p p')
    (φ : singularCochain T.Pairs ℤ 2) (ε : singularCochain ℂ ℤ 2)
    {κ : singularCochain (unitInterval × ((ℂ × ℂ) × (ℂ × ℂ))) ℤ 1}
    (hκ : κ ∈ relativeCochains ℤ _ ℤ (Prod.snd ⁻¹' coordIndependent) 1)
    (hdκ : singularCoboundary ℤ _ ℤ 1 κ =
      φ ∘ singularSimplexMap 2 (trivialised γ) - ε ∘ singularSimplexMap 2 detCoords)
    (z : C(unitInterval, (ℂ × ℂ) × (ℂ × ℂ))) (hz : ∀ t, z t ∈ coordIndependent) {r : ℂ}
    (δ : Path r r) (hδ : ∀ t, coordDet (z t) = δ t) {b b' : T.Pairs} (σ : Path b b')
    (hσ : ∀ t, trivialised γ (t, z t) = σ t) :
    pairPrimitive T φ (SingularSimplex.ofPath σ) =
      -(Finsupp.linearCombination ℤ ε
          (prismOperator coneSq 1 (Finsupp.single (SingularSimplex.ofPath δ) 1)) +
        (-κ (SingularSimplex.ofPath axisPath) - (endValue κ 1 (z 1) - endValue κ 0 (z 0)))) := by
  let c : Path ((0 : unitInterval), z 0) (1, z 1) := ⟨⟨fun t => (t, z t), by fun_prop⟩, rfl, rfl⟩
  have hpush : singularSimplexMap 1 (trivialised γ) (SingularSimplex.ofPath c) =
      SingularSimplex.ofPath σ := by
    refine SingularSimplex.ext_toMap fun w => ?_
    rw [singularSimplexMap_eq_ofMap, SingularSimplex.toMap_ofMap, ContinuousMap.comp_apply,
      SingularSimplex.toMap_ofPath, SingularSimplex.toMap_ofPath]
    exact hσ _
  have hH : (scalePairs T).comp ((ContinuousMap.id unitInterval).prodMap (trivialised γ)) =
      (trivialised γ).comp scaleCoords := by
    refine ContinuousMap.ext fun w => Subtype.ext (Prod.ext rfl
      (Prod.ext (funext fun i => ?_) (funext fun i => ?_))) <;>
    · simp [scalePairs, trivialised, scaleCoords, Complex.real_smul]
      ring
  have hD : detCoords.comp scaleCoords =
      coneSq.comp ((ContinuousMap.id unitInterval).prodMap detCoords) :=
    ContinuousMap.ext fun w => by
      simp [detCoords, scaleCoords, coneSq, coordDet]
      ring
  have hcd : singularSimplexMap 1 detCoords (SingularSimplex.ofPath c) =
      SingularSimplex.ofPath δ := by
    refine SingularSimplex.ext_toMap fun w => ?_
    rw [singularSimplexMap_eq_ofMap, SingularSimplex.toMap_ofMap, ContinuousMap.comp_apply,
      SingularSimplex.toMap_ofPath, SingularSimplex.toMap_ofPath]
    exact hδ _
  have hφ' : φ ∘ singularSimplexMap 2 (trivialised γ) =
      (ε ∘ singularSimplexMap 2 detCoords) + singularCoboundary ℤ _ ℤ 1 κ := by
    rw [hdκ]
    abel
  have k1 : κ (singularSimplexMap 1 (homotopySlice scaleCoords 1) (SingularSimplex.ofPath c)) = 0 :=
    mem_relativeCochains_iff_forall.1 hκ _ fun w => by
      rw [singularSimplexMap_eq_ofMap, SingularSimplex.toMap_ofMap, ContinuousMap.comp_apply,
        SingularSimplex.toMap_ofPath]
      simp [homotopySlice, scaleCoords, c, hz]
  have k0 : singularSimplexMap 1 (homotopySlice scaleCoords 0) (SingularSimplex.ofPath c) =
      SingularSimplex.ofPath axisPath := by
    refine SingularSimplex.ext_toMap fun w => ?_
    rw [singularSimplexMap_eq_ofMap, SingularSimplex.toMap_ofMap, ContinuousMap.comp_apply,
      SingularSimplex.toMap_ofPath, SingularSimplex.toMap_ofPath]
    simp [homotopySlice, scaleCoords, c, axisPath]
  rw [pairPrimitive_apply, ← hpush, ← singularChainPush_single, prismOperator_chainPush,
    hH, prismOperator_comp_left, linearCombination_singularChainPush]
  congr 1
  rw [hφ', ← cochainEval_apply ℤ, map_add, cochainEval_apply, cochainEval_apply,
    ← linearCombination_singularChainPush, ← prismOperator_comp_left, hD,
    ← prismOperator_chainPush, singularChainPush_single, hcd,
    linearCombination_singularCoboundary, singularChainBoundary_prismOperator_succ,
    singularChainPush_single, singularChainPush_single, singularChainBoundary_single_succ,
    Fin.sum_univ_two, SingularSimplex.δ_zero_ofPath, SingularSimplex.δ_one_ofPath]
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul, neg_one_smul, map_sub,
    map_add, map_neg, Finsupp.linearCombination_single, k1, k0, endValue]
  ring

/-- The difference of the values on the segments at the two ends does not depend on the pair. -/
theorem endValue_sub_eq {p : T.Pairs} (γ : Path p p)
    (φ : singularCochain T.Pairs ℤ 2) (ε : singularCochain ℂ ℤ 2)
    {κ : singularCochain (unitInterval × ((ℂ × ℂ) × (ℂ × ℂ))) ℤ 1}
    (hκ : κ ∈ relativeCochains ℤ _ ℤ (Prod.snd ⁻¹' coordIndependent) 1)
    (hdκ : singularCoboundary ℤ _ ℤ 1 κ =
      φ ∘ singularSimplexMap 2 (trivialised γ) - ε ∘ singularSimplexMap 2 detCoords)
    {z z' : (ℂ × ℂ) × (ℂ × ℂ)} (hz : z ∈ coordIndependent) (hz' : z' ∈ coordIndependent) :
    endValue κ 1 z' - endValue κ 0 z' = endValue κ 1 z - endValue κ 0 z := by
  let ie : unitInterval → C((ℂ × ℂ) × (ℂ × ℂ), unitInterval × ((ℂ × ℂ) × (ℂ × ℂ))) :=
    fun t => ⟨fun z => (t, z), by fun_prop⟩
  let H : C(unitInterval × ((ℂ × ℂ) × (ℂ × ℂ)), (ℂ × ℂ) × (ℂ × ℂ)) :=
    ⟨fun w => ((w.1 : ℝ) : ℂ) • w.2, by fun_prop⟩
  let qd : singularCochain ((ℂ × ℂ) × (ℂ × ℂ)) ℤ 1 :=
    singularCochainMap ℤ ℤ 1 (ie 1) κ - singularCochainMap ℤ ℤ 1 (ie 0) κ
  have hm : ∀ t, MapsTo (ie t) coordIndependent (Prod.snd ⁻¹' coordIndependent) := fun _ _ h => h
  have hqd : qd ∈ relativeCochains ℤ ((ℂ × ℂ) × (ℂ × ℂ)) ℤ coordIndependent 1 :=
    sub_mem (singularCochainMap_mem_relativeCochains_of_mapsTo ℤ ℤ 1 (ie 1) (hm 1) hκ)
      (singularCochainMap_mem_relativeCochains_of_mapsTo ℤ ℤ 1 (ie 0) (hm 0) hκ)
  have et : (trivialised γ).comp (ie 1) = (trivialised γ).comp (ie 0) :=
    ContinuousMap.ext fun z => Subtype.ext (by simp [trivialised, ie])
  have ed : detCoords.comp (ie 1) = detCoords.comp (ie 0) := ContinuousMap.ext fun _ => rfl
  have hqd' : singularCoboundary ℤ _ ℤ 1 qd = 0 := by
    rw [map_sub, ← singularCochainMap_singularCoboundary, ← singularCochainMap_singularCoboundary,
      hdκ]
    change singularCochainMap ℤ ℤ 2 (ie 1) (singularCochainMap ℤ ℤ 2 (trivialised γ) φ -
        singularCochainMap ℤ ℤ 2 detCoords ε) -
      singularCochainMap ℤ ℤ 2 (ie 0) (singularCochainMap ℤ ℤ 2 (trivialised γ) φ -
        singularCochainMap ℤ ℤ 2 detCoords ε) = 0
    rw [map_sub, map_sub]
    simp only [← LinearMap.comp_apply, ← singularCochainMap_comp, et, ed, sub_self]
  have hf : ∀ z t, Finsupp.linearCombination ℤ (singularCochainMap ℤ ℤ 1 (ie t) κ)
      (prismOperator H 0 (Finsupp.single (SingularSimplex.vertexAt z) 1)) = endValue κ t z := by
    intro z t
    have e : (ie t).comp H = scaleCoords.comp ((ContinuousMap.id unitInterval).prodMap (ie t)) :=
      ContinuousMap.ext fun _ => rfl
    rw [show singularCochainMap ℤ ℤ 1 (ie t) κ = κ ∘ singularSimplexMap 1 (ie t) from rfl,
      ← linearCombination_singularChainPush, ← prismOperator_comp_left, e,
      ← prismOperator_chainPush, singularChainPush_single, endValue]
    congr 3
  have hconst := prismCochain_eq_of_cocycle hqd hqd' H (fun z => by simp [H]) (fun z => by simp [H])
    hz hz'
  simp only [qd, ← cochainEval_apply ℤ, map_sub] at hconst
  simp only [cochainEval_apply, hf] at hconst
  exact hconst

/-- **The winding difference.** -/
theorem pairPrimitive_sub_eq_neg_winding (φ : relativeCocycles ℤ T.Pairs ℤ T.independent 2)
    (hφ : T.IsDeterminantClass (Submodule.Quotient.mk φ)) {p q : T.Pairs} (γ : Path p p)
    (γ' : Path q q) (hγ : ∀ t, γ t ∈ T.independent) (hb : ∀ t, (γ' t).1.1 = (γ t).1.1)
    (L : C(unitInterval, ℂ))
    (hL : ∀ t, plucker (γ' t).1.2.1 (γ' t).1.2.2 =
      Complex.exp (L t) • plucker (γ t).1.2.1 (γ t).1.2.2) (k : ℤ)
    (hk : L 1 = L 0 + k * (2 * π * Complex.I)) :
    pairPrimitive T φ.1 (SingularSimplex.ofPath γ') -
      pairPrimitive T φ.1 (SingularSimplex.ofPath γ) = -k := by
  obtain ⟨M, hM⟩ := exists_coords_path γ γ' hγ hb
  obtain ⟨ε, hε⟩ := Submodule.Quotient.mk_surjective _ (complexClass ℤ)
  let one : (ℂ × ℂ) × (ℂ × ℂ) := ((1, 0), (0, 1))
  have hdet : ∀ t, coordDet (M t) = Complex.exp (L t) := fun t => by
    have h := hL t
    rw [← hM t, trivialised, ContinuousMap.coe_mk, plucker_comb] at h
    exact smul_left_injective ℂ (hγ t) h
  have hM01 : M 1 = M 0 := by
    have h0 := hM 0
    have h1 := hM 1
    rw [γ'.source] at h0
    rw [γ'.target, ← h0] at h1
    obtain ⟨h11, h12⟩ := Prod.ext_iff.1 (congrArg Subtype.val h1)
    obtain ⟨hu, hv⟩ := Prod.ext_iff.1 h12
    simp only [trivialised, ContinuousMap.coe_mk, γ.source, γ.target] at hu hv
    have hp : plucker p.1.2.1 p.1.2.2 ≠ 0 := by
      have := hγ 0
      rwa [γ.source] at this
    have key : ∀ a b a' b' : ℂ, a • p.1.2.1 + b • p.1.2.2 = a' • p.1.2.1 + b' • p.1.2.2 →
        a = a' ∧ b = b' := fun a b a' b' h => by
      have := plucker_ne_zero_iff.1 hp (a - a') (b - b') (by
        rw [sub_smul, sub_smul, sub_add_sub_comm, h, sub_self])
      exact ⟨sub_eq_zero.1 this.1, sub_eq_zero.1 this.2⟩
    exact Prod.ext (Prod.ext (key _ _ _ _ hu).1 (key _ _ _ _ hu).2)
      (Prod.ext (key _ _ _ _ hv).1 (key _ _ _ _ hv).2)
  have hdm : MapsTo detCoords (Prod.snd ⁻¹' coordIndependent) ({0}ᶜ : Set ℂ) := fun _ hz => hz
  have hcls := map_trivialised_eq hφ hγ hdm
  rw [← hε, relativeCohomology.map_mk, relativeCohomology.map_mk] at hcls
  obtain ⟨κ, hκ, hdκ⟩ := mem_relativeCoboundaries_succ_iff.1
    ((relativeCohomology.mk_eq_mk_iff _ _).1 hcls)
  have hone : coordDet one = 1 := by simp [one, coordDet]
  have hindone : one ∈ coordIndependent := by
    show coordDet one ≠ 0
    rw [hone]
    exact one_ne_zero
  have hind : ∀ t, M t ∈ coordIndependent := fun t => by
    change coordDet (M t) ≠ 0
    rw [hdet]
    exact Complex.exp_ne_zero _
  let δ : Path (Complex.exp (L 0)) (Complex.exp (L 0)) :=
    ⟨⟨fun t => Complex.exp (L t), by fun_prop⟩, rfl, by
      show Complex.exp (L 1) = Complex.exp (L 0)
      rw [hk, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]⟩
  have hγone : ∀ t, trivialised γ (t, one) = γ t := fun t =>
    Subtype.ext (Prod.ext rfl (Prod.ext (by simp [trivialised, one]) (by simp [trivialised, one])))
  have e₁ := pairPrimitive_ofPath_trivialised γ φ.1 ε.1 hκ hdκ M hind δ hdet γ' hM
  have e₂ := pairPrimitive_ofPath_trivialised γ φ.1 ε.1 hκ hdκ (ContinuousMap.const _ one)
    (fun _ => hindone) (Path.refl 1) (fun _ => hone) γ hγone
  have hw := linearCombination_coneSq_eq_winding hε δ L (fun _ => rfl) k hk
  have hconst := endValue_sub_eq γ φ.1 ε.1 hκ hdκ hindone (hind 0)
  rw [hM01] at e₁
  simp only [ContinuousMap.const_apply] at e₂
  rw [e₁, e₂]
  linarith

end FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

end
