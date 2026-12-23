/-
The relation of the Chern classes in equivariant cohomology.
-/
import Canon.Lemmas.GromovWitten.ChernClass.Existence
import Canon.Lemmas.GromovWitten.Orbibundle.Product
import Canon.Lemmas.GromovWitten.Orbibundle.Whitney

/-!
# The Chern classes of an orbibundle and its Euler class

The pairs of a vector of an orbibundle and a number are the vectors of an external sum, whose Euler
class is that of the orbibundle times the parameter.  So the coefficients of the Euler class satisfy
the relation of the Chern classes, and are determined by it.

## Main results

* `GromovWitten.Orbibundle.isComplexOrbibundle`.
* `GromovWitten.Orbibundle.isChernClasses_iff_of_bijective`.
-/

open AlgebraicTopology Set Topology StableMappingClass.Recon StableMappingClass.Moduli Polynomial

universe u

noncomputable section

namespace GromovWitten

/-- The coefficients of the polynomial with given coefficients, the first one being the leading
one. -/
theorem coeff_sum_sub {R : Type*} [Semiring R] (c : ℕ → R) {r j : ℕ} (hj : j ≤ r) :
    (∑ j ∈ Finset.range (r + 1), C (c j) * X ^ (r - j)).coeff (r - j) = c j := by
  rw [finsetSum_coeff, Finset.sum_eq_single j]
  · rw [coeff_C_mul_X_pow, if_pos rfl]
  · intro k hk hkj
    have := Finset.mem_range.1 hk
    rw [coeff_C_mul_X_pow, if_neg (by omega)]
  · exact fun h => absurd (Finset.mem_range.2 (by omega)) h

namespace Orbibundle

attribute [local instance] nonzeroSeqAction

section Action

variable {D v : ℕ} {B : Type u} [TopologicalSpace B] {chart : B → OrbifoldChart D B} {w : Fin v → ℕ}
  (E : Orbibundle chart w)

instance : MulAction ℂ E.Total where
  smul := E.scale
  one_smul := E.one_scale
  mul_smul := E.mul_scale

instance : ContinuousSMul ℂ E.Total :=
  ⟨E.continuous_scale⟩

/-- The zero vectors are those fixed by the number zero. -/
theorem zero_smul_eq_iff {x : E.Total} : (0 : ℂ) • x = x ↔ x ∈ range E.zero := by
  refine ⟨fun h => ⟨E.proj x, (E.zero_scale x).symm.trans h⟩, ?_⟩
  rintro ⟨b, rfl⟩
  exact (E.zero_scale _).trans (congrArg E.zero (E.proj_zero b))

/-- **An orbibundle of weights one** is a complex vector bundle over an orbifold. -/
theorem isComplexOrbibundle (hw : ∀ i, w i = 1) : IsComplexOrbibundle E.proj v := by
  refine ⟨fun b => (E.chartAt b).source, fun _ => inferInstance,
    fun b => ⟨_, ((chart b).continuousOn.mono (E.chartAt b).source_subset).domRestrict⟩,
    fun b => ⟨fun q => (E.chartAt b).toFun (q.1, q.2), (E.chartAt b).continuousOn.comp_continuous
      (by fun_prop) fun q => ⟨q.1.2, mem_univ _⟩⟩, fun b => ?_, fun b b' u u' h =>
      (E.exists_linear b b' u u.2 u' u'.2 h).imp' ContinuousLinearEquiv.toLinearEquiv fun _ => id⟩
  let c := chart b
  let e := E.chartAt b
  let _ : MulAction c.G e.source :=
    { smul γ u := ⟨c.act γ u, e.act_mem γ u u.2⟩
      one_smul u := Subtype.ext (DFunLike.congr_fun (map_one c.act) u.1)
      mul_smul γ δ u := Subtype.ext (DFunLike.congr_fun (map_mul c.act γ δ) u.1) }
  let ρ : c.G →* Module.End ℂ (Fin v → ℂ) :=
    { toFun γ := (e.rep γ).toLinearEquiv
      map_one' := LinearMap.ext fun y => DFunLike.congr_fun (map_one e.rep) y
      map_mul' γ δ := LinearMap.ext fun y => DFunLike.congr_fun (map_mul e.rep γ δ) y }
  refine ⟨inferInstance, ⟨⟨0, e.zero_mem⟩, E.apply_zero b⟩, fun O hO => ?_, fun O hO => ?_,
    Subset.antisymm ?_ ?_, fun u y => e.proj_apply u u.2 y, fun a u y => ?_, c.G, inferInstance,
    inferInstance, inferInstance,
    ⟨fun γ => ((c.act γ).continuous.comp continuous_subtype_val).subtype_mk _⟩, ρ,
    fun u v => ?_, fun u v y z => ?_⟩
  · have h := c.isOpen_image (Subtype.val '' O)
      (by rintro _ ⟨u, -, rfl⟩; exact e.source_subset u.2)
      (e.isOpen_source.isOpenMap_subtype_val O hO)
    rwa [image_image] at h
  · have h := e.isOpen_image (Prod.map Subtype.val id '' O)
      (by rintro _ ⟨u, -, rfl⟩; exact ⟨u.1.2, mem_univ _⟩)
      ((e.isOpen_source.isOpenMap_subtype_val.prodMap IsOpenMap.id) O hO)
    rwa [image_image] at h
  · rintro _ ⟨q, rfl⟩
    exact ⟨q.1, (e.proj_apply _ q.1.2 _).symm⟩
  · rintro x ⟨u, hu⟩
    obtain ⟨y, hy⟩ := E.exists_eq x
    obtain ⟨A, hA⟩ := E.exists_linear b (E.proj x) u u.2 0 (E.chartAt _).zero_mem
      (hu.trans (E.apply_zero _).symm)
    exact ⟨(u, A.symm y), (hA _).trans ((congrArg _ (by rw [A.apply_symm_apply])).trans hy)⟩
  · refine Eq.trans (congrArg (fun z => e.toFun (u, z)) (funext fun i => ?_))
      (E.scale_apply b u u.2 a y).symm
    simp [weightScale, hw]
  · exact (c.eq_iff _ (e.source_subset u.2) _ (e.source_subset v.2)).trans
      (exists_congr fun γ => (Subtype.ext_iff (a1 := γ • u)).symm)
  · exact (e.eq_iff _ u.2 _ v.2 y z).trans
      (exists_congr fun γ => and_congr_left' (Subtype.ext_iff (a1 := γ • u)).symm)

end Action

variable {D m : ℕ} {B : Type} [TopologicalSpace B] {chart : B → OrbifoldChart D B}
  {w : Fin (m + 1) → ℕ} (E : Orbibundle chart w)

/-- The sum with a trivial line. -/
abbrev addLine : Orbibundle (fun z : B × Unit => (chart z.1).prod pointChart)
    (Fin.append w fun _ : Fin 1 => 1) :=
  E.prod (pointBundle (fun _ : Fin 1 => 1) fun _ => one_pos)

/-- A pair is a vector of the sum other than zero when it is not zero. -/
theorem mem_nonzero_addLine {q : E.addLine.Total} :
    q ∈ E.addLine.nonzero ↔ (0 : ℂ) • q.1 ≠ q.1 ∨ q.2 0 ≠ 0 := by
  have h : q ∈ range E.addLine.zero ↔ (0 : ℂ) • q.1 = q.1 ∧ q.2 0 = 0 := by
    rw [E.zero_smul_eq_iff]
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨⟨z.1, rfl⟩, rfl⟩
    · rintro ⟨⟨b, hb⟩, h⟩
      exact ⟨(b, ()), Prod.ext hb (funext fun i => by rw [Subsingleton.elim i 0, h]; rfl)⟩
  exact (not_congr h).trans not_and_or

/-- The pairs of a vector and a number, not both zero, are the vectors of the sum other than
zero. -/
def coneHomeomorph : ↥E.addLine.nonzero ≃ₜ CompletionCone E.Total where
  toFun q := ⟨(q.1.1, q.1.2 0), E.mem_nonzero_addLine.1 q.2⟩
  invFun q := ⟨(q.1.1, fun _ => q.1.2), E.mem_nonzero_addLine.2 q.2⟩
  left_inv q := Subtype.ext (Prod.ext rfl (funext fun i => congrArg q.1.2 (Subsingleton.elim _ _)))
  right_inv _ := rfl
  continuous_toFun := by
    have h : Continuous fun q : ↥E.addLine.nonzero => q.1 := continuous_subtype_val
    exact (h.fst.prodMk ((continuous_apply 0).comp h.snd)).subtype_mk _
  continuous_invFun := by
    have h := continuous_coneVal E.Total
    exact (h.fst.prodMk (continuous_pi fun _ => h.snd)).subtype_mk _

/-- The homeomorphism is equivariant. -/
theorem coneHomeomorph_smul (t : Unit → ℂˣ) (q : ↥E.addLine.nonzero) :
    E.coneHomeomorph (t • q) = t • E.coneHomeomorph q :=
  Subtype.ext (Prod.ext rfl (congrArg (· * q.1.2 0) (pow_one _)))

/-- The inverse is equivariant. -/
theorem coneHomeomorph_symm_smul (t : Unit → ℂˣ) (q : CompletionCone E.Total) :
    (E.coneHomeomorph.symm (t • q)).1 = t • (E.coneHomeomorph.symm q).1 :=
  Prod.ext rfl (funext fun _ => congrArg (· * q.1.2) (pow_one _).symm)

/-- The projection of the pairs of a vector and a number. -/
def coneProj {V : Type} [TopologicalSpace V] [MulAction ℂ V] (p : C(V, B)) :
    C(CompletionCone V, B) :=
  p.comp ⟨fun q => q.1.1, (continuous_coneVal V).fst⟩

/-- The projection is constant on the orbits. -/
theorem coneProj_smul (t : Unit → ℂˣ) (q : CompletionCone E.Total) :
    coneProj E.proj (t • q) = coneProj E.proj q :=
  E.proj_scale (t ()) q.1.1

variable [CompactSpace B] [Nonempty B] [T2Space B]

/-- The Euler class of the trivial line of weight one is the parameter. -/
theorem eulerPolynomial_line :
    (pointBundle (fun _ : Fin 1 => 1) fun _ => one_pos).eulerPolynomial = X := by
  refine (eulerPolynomial_of_coordinates (s := 0) (pointBundle (fun _ : Fin 1 => 1)
    fun _ => one_pos) (ContinuousMap.id (Fin 1 → ℂ)) (fun _ _ => rfl)
      fun x hx => ⟨(), hx.symm⟩).trans ?_
  simp

/-- The Euler class of the sum with a trivial line. -/
theorem eulerPolynomial_addLine : E.addLine.eulerPolynomial =
    E.eulerPolynomial.map (ComplexCohomology.pullback ContinuousMap.fst).toRingHom * X := by
  have h := E.map_eulerPolynomial_mul (s := m + 1) E.addLine
    (pointBundle (fun _ : Fin 1 => 1) fun _ => one_pos) (f₁ := ContinuousMap.fst)
    (f₂ := ContinuousMap.const _ ()) (φ₁ := ContinuousMap.fst) (φ₂ := ContinuousMap.snd)
    (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) ?_ rfl ?_
  · rw [← h, eulerPolynomial_line, map_X]
  · rintro ⟨_, _⟩ ⟨b, rfl⟩ ⟨b', rfl⟩
    exact ⟨(b, b'), rfl⟩
  · refine Eq.trans ?_ (Fin.prod_univ_add (a := m + 1) (b := 1) (Fin.append w fun _ => 1)).symm
    simp only [Fin.append_left, Fin.append_right]

/-- **The relation on the pairs of a vector and a number**: a polynomial of degree one more than
the rank with the right leading coefficient vanishes on them exactly when it is the Euler class
times the parameter. -/
theorem borelPullback_cone_eq_zero_iff {f : (ComplexCohomology B)[X]} (hd : f.natDegree ≤ m + 2)
    (hf : f.coeff (m + 2) = (∏ i, (w i : ℂ)) • 1) :
    borelPullback (coneProj E.proj) E.coneProj_smul f = 0 ↔ f = E.eulerPolynomial * X := by
  let i : C(B, B × Unit) := ⟨fun b => (b, ()), by fun_prop⟩
  have hi : ∀ g : (ComplexCohomology B)[X], (g.map (ComplexCohomology.pullback
      (ContinuousMap.fst : C(B × Unit, B))).toRingHom).map
        (ComplexCohomology.pullback i).toRingHom = g := fun g => by
    rw [Polynomial.map_map]
    refine Eq.trans (congrArg (Polynomial.map · g) (RingHom.ext fun a => ?_)) (Polynomial.map_id)
    exact (singularCohomologyRingMap_map _ _ _ _).trans
      (DFunLike.congr_fun (singularCohomologyRingMap_id ..) _)
  constructor
  · intro h
    have h' : f.map (ComplexCohomology.pullback ContinuousMap.fst).toRingHom =
        E.addLine.eulerPolynomial := by
      refine eq_eulerPolynomial (natDegree_map_le.trans hd) ?_ ?_
      · rw [coeff_map, hf, Fin.prod_univ_add (a := m + 1) (b := 1)]
        simp
      · rw [← pullback_borelPullback E.coneProj_smul _ ContinuousMap.fst
          (E.coneHomeomorph : C(↥E.addLine.nonzero, CompletionCone E.Total)) E.coneHomeomorph_smul
          fun _ => rfl, h, map_zero]
    rw [← hi f, h', eulerPolynomial_addLine, Polynomial.map_mul, hi, map_X]
  · rintro rfl
    have h := E.addLine.borelPullback_map_eulerPolynomial E.coneProj_smul i
      ⟨fun q => (E.coneHomeomorph.symm q).1, by fun_prop⟩ E.coneHomeomorph_symm_smul (fun _ => rfl)
        fun q => (E.coneHomeomorph.symm q).2
    rwa [eulerPolynomial_addLine, Polynomial.map_mul, hi, map_X] at h

omit [CompactSpace B] [Nonempty B] in
/-- The relation of the Chern classes on the homotopy quotient. -/
theorem pullback_relation {π : C(ProjectiveCompletion E.Total, B)}
    (hπ : ∀ x t h, π (.mk x t h) = E.proj x) {ζ : ComplexCohomology (ProjectiveCompletion E.Total)}
    (hζ : ProjectiveCompletion.IsInfinityClass ζ) (c : ℕ → ComplexCohomology B) (r : ℕ) :
    ComplexCohomology.pullback (CompletionCone.borelToCompletion E.Total)
        (∑ j ∈ Finset.range (r + 1), ComplexCohomology.pullback π (c j) * ζ ^ (r + 1 - j)) =
      borelPullback (coneProj E.proj) E.coneProj_smul
        (∑ j ∈ Finset.range (r + 1), C (c j) * X ^ (r + 1 - j)) := by
  have := E.t2Space
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, map_mul, map_pow, map_pow, pullback_of_isInfinityClass hζ, borelPullback_X,
    borelPullback_C]
  refine congrArg (· * _) ((singularCohomologyRingMap_map _ _ _ _).trans
    (congrArg (fun k => ComplexCohomology.pullback k (c j)) (ContinuousMap.ext fun z => ?_)))
  obtain ⟨q, rfl⟩ := Quotient.mk_surjective z
  exact hπ q.1.1.1 q.1.1.2 q.1.2

omit [CompactSpace B] [Nonempty B] [T2Space B] in
/-- The projection of the projective completion. -/
theorem exists_completionProj : ∃ π : C(ProjectiveCompletion E.Total, B),
    ∀ x t h, π (.mk x t h) = E.proj x :=
  ⟨⟨Quot.lift (fun q => E.proj q.1.1) fun q q' ⟨a, _, h, _⟩ => by
      rw [← h]
      exact (E.proj_scale a q.1.1).symm,
    continuous_quot_lift _ (E.proj.continuous.comp (continuous_fst.comp continuous_subtype_val))⟩,
    fun _ _ _ => rfl⟩

omit [CompactSpace B] [Nonempty B] [T2Space B] in
/-- The coefficient of the first class in the relation. -/
theorem coeff_relation (c : ℕ → ComplexCohomology B) (r : ℕ) :
    (∑ j ∈ Finset.range (m + 2), C (c j) * X ^ (m + 1 + r - j)).coeff (m + 1 + r) = c 0 := by
  rw [finsetSum_coeff, Finset.sum_eq_single 0]
  · rw [coeff_C_mul_X_pow, if_pos (Nat.sub_zero _).symm]
  · intro j hj h
    have := Finset.mem_range.1 hj
    rw [coeff_C_mul_X_pow, if_neg (by omega)]
  · intro h
    exact absurd (Finset.mem_range.2 (by omega)) h

variable {E} in
/-- **The Chern classes of an orbibundle** of weights one are the coefficients of its equivariant
Euler class. -/
theorem isChernClasses_iff_of_bijective (hw : ∀ i, w i = 1) (hβ : ∀ n, Function.Bijective
    (singularCohomologyB.map ℂ ℂ n (CompletionCone.borelToCompletion E.Total)))
    {c : ℕ → ComplexCohomology B} : IsChernClasses E.proj (m + 1) c ↔ (∀ j, m + 1 < j → c j = 0) ∧
      E.eulerPolynomial = ∑ j ∈ Finset.range (m + 2), C (c j) * X ^ (m + 1 - j) := by
  have hinj : Function.Injective (ComplexCohomology.pullback
      (CompletionCone.borelToCompletion E.Total)) := fun x y h => DFinsupp.ext fun n =>
    (hβ n).1 (by
      rw [← StableMappingClass.ComplexCohomology.pullback_apply,
        ← StableMappingClass.ComplexCohomology.pullback_apply, h])
  have hw1 : (∏ i, (w i : ℂ)) = 1 := by simp [hw]
  have hX : ∑ j ∈ Finset.range (m + 2), C (c j) * X ^ (m + 2 - j) =
      (∑ j ∈ Finset.range (m + 2), C (c j) * X ^ (m + 1 - j)) * X := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [mul_assoc, ← pow_succ, show m + 1 - j + 1 = m + 2 - j by
      have := Finset.mem_range.1 hj
      omega]
  have hd : (∑ j ∈ Finset.range (m + 2), C (c j) * X ^ (m + 2 - j)).natDegree ≤ m + 2 :=
    natDegree_sum_le_of_forall_le _ _ fun j _ =>
      (natDegree_C_mul_X_pow_le _ _).trans (Nat.sub_le _ _)
  constructor
  · rintro ⟨-, h0, h1, -, π, ζ, hπ, hζ, h⟩
    refine ⟨h1, ?_⟩
    have h2 := E.pullback_relation hπ hζ c (m + 1)
    rw [h, map_zero] at h2
    have h3 := (E.borelPullback_cone_eq_zero_iff hd ((coeff_relation c 1).trans
      (by rw [h0, hw1, one_smul]))).1 h2.symm
    rw [hX] at h3
    exact (isRegular_X.right h3).symm
  · rintro ⟨h1, h⟩
    have h0 : c 0 = 1 := by
      rw [← coeff_relation (m := m) c 0]
      refine (congrArg (fun f => f.coeff (m + 1)) h).symm.trans ?_
      rw [E.coeff_eulerPolynomial, hw1, one_smul]
    obtain ⟨π, hπ⟩ := E.exists_completionProj
    obtain ⟨ζ, hζ⟩ := exists_isInfinityClass (hβ 2).2
    refine ⟨E.isComplexOrbibundle hw, h0, h1, fun j => ?_, π, ζ, hπ, hζ, hinj ?_⟩
    · rcases lt_or_ge (m + 1) j with hj | hj
      · exact ⟨0, by rw [h1 j hj, map_zero]⟩
      · have h2 := E.isPureDegree_coeff_eulerPolynomial (m + 1 - j)
        rwa [h, coeff_sum_sub c hj, Nat.sub_sub_self hj] at h2
    · rw [map_zero]
      exact (E.pullback_relation hπ hζ c (m + 1)).trans ((E.borelPullback_cone_eq_zero_iff hd
        ((coeff_relation c 1).trans (by rw [h0, hw1, one_smul]))).2 (by rw [hX, h]))

end Orbibundle

end GromovWitten
