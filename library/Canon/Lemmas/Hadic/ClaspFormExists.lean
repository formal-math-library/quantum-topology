/-
Coordinates in the closure of a subalgebra and the existence of clasp forms over a field.
-/
import Canon.Lemmas.Hadic.TwistFormExists
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Coordinates in a closure and existence of clasp forms

A presentation of the clasp element of a subalgebra has a clasp form when every element of the
closure of the subalgebra has unique coordinates in the second family `c''`.

Over a field, a `0`-convergent family reaches the whole closure of the elements that it spans:
every element of that closure is a sum of the family with arbitrary power series as
coefficients.  For a subalgebra with a topological basis `c''` that tends to `0` in the algebra,
this gives the coordinates in `c''` on the closure, and a clasp form exists exactly when these
coordinates are unique.

## Main results

* `Hadic.IsClaspPresentation.exists_isClaspForm`: a clasp form from unique coordinates.
* `Hadic.exists_forall_linearCombination_eq`: a system of linear equations over a field is
  solvable when all its finite subsystems are.
* `Hadic.exists_hasSum_smul_of_mem_closure`: coordinates on a closure.
* `Hadic.IsClaspPresentation.exists_hasSum_of_mem_closure`: coordinates on the closure of a
  subalgebra whose clasp element is presented.
* `Hadic.IsClaspPresentation.exists_isClaspForm_iff`: existence of the clasp form over a field.
* `Hadic.IsClaspPresentation.exists_isTwistForm`: existence of the twist forms over a field.
-/

open PowerSeries

namespace Hadic

/-- A system of linear equations over a field, in any number of unknowns, has a solution when
each of its finite subsystems has one. -/
theorem exists_forall_linearCombination_eq {k J : Type*} [Field k]
    (E : Set ((J →₀ k) × k))
    (h : ∀ t : Finset ((J →₀ k) × k), ↑t ⊆ E →
      ∃ a : J → k, ∀ p ∈ t, Finsupp.linearCombination k a p.1 = p.2) :
    ∃ a : J → k, ∀ p ∈ E, Finsupp.linearCombination k a p.1 = p.2 := by
  have h1 : ((0 : J →₀ k), (1 : k)) ∉ Submodule.span k E := by
    intro hmem
    obtain ⟨t, htE, ht⟩ := Submodule.mem_span_finite_of_mem_span hmem
    obtain ⟨a, ha⟩ := h t htE
    let g : (J →₀ k) × k →ₗ[k] k :=
      Finsupp.linearCombination k a ∘ₗ LinearMap.fst k _ _ - LinearMap.snd k _ _
    have hg : Submodule.span k (t : Set ((J →₀ k) × k)) ≤ LinearMap.ker g :=
      Submodule.span_le.2 fun p hp => by simp [g, ha p hp]
    simpa [g] using hg ht
  obtain ⟨f, hf1, hf⟩ := Submodule.exists_dual_map_eq_bot_of_notMem h1 inferInstance
  refine ⟨fun j => -(f (Finsupp.single j 1, 0)) / f (0, 1), fun p hp => ?_⟩
  have hp0 : f p = 0 := by
    have hmem := Submodule.mem_map_of_mem (f := f) (Submodule.subset_span (R := k) hp)
    rwa [hf, Submodule.mem_bot] at hmem
  have hlin : Finsupp.linearCombination k (fun j => -(f (Finsupp.single j 1, 0)) / f (0, 1)) =
      (-(f (0, 1))⁻¹) • (f ∘ₗ LinearMap.inl k (J →₀ k) k) := by
    refine Finsupp.lhom_ext fun j c => ?_
    have hc : ((Finsupp.single j c, 0) : (J →₀ k) × k) =
        c • ((Finsupp.single j 1, 0) : (J →₀ k) × k) :=
      Prod.ext (Finsupp.smul_single_one j c).symm (mul_zero c).symm
    rw [Finsupp.linearCombination_single, LinearMap.smul_apply, LinearMap.comp_apply,
      LinearMap.inl_apply, hc, map_smul]
    simp only [smul_eq_mul]
    ring
  have hsplit : p = (p.1, (0 : k)) + p.2 • ((0 : J →₀ k), (1 : k)) := by simp
  rw [hlin]
  rw [hsplit, map_add, map_smul, smul_eq_mul] at hp0
  simp only [LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.inl_apply, smul_eq_mul]
  rw [eq_neg_of_add_eq_zero_left hp0]
  field_simp

section Coordinates

variable {k : Type*} [CommRing k] {A : Type*} [Ring A] [Algebra k⟦X⟧ A] {B : Subalgebra k⟦X⟧ A}
  {ι : Type*} {S : A →ₗ[k⟦X⟧] A} {R : completedTensor k A A} {c' c'' : ι → B}

/-- A presentation of the clasp element has a clasp form when its second family is a formal basis
of the closure of the subalgebra. -/
theorem IsClaspPresentation.exists_isClaspForm (hc : IsClaspPresentation k S R B c' c'')
    (hu : ∀ x : closure k (Subalgebra.toSubmodule B), ∃! a : ι → k⟦X⟧,
      HasSum k (fun i => a i • (c'' i : A)) (x : A)) :
    ∃ L : closure k (Subalgebra.toSubmodule B) →ₗ[k⟦X⟧] B →ₗ[k⟦X⟧] k⟦X⟧,
      IsClaspForm k B c' c'' L := by
  choose α hα hαu using hu
  choose P hP using hc.isTopologicalBasis_left.exists_pairing
  have hadd : ∀ x y, α (x + y) = α x + α y := fun x y => (hαu _ _ (by
    simpa only [Pi.add_def, add_smul, Submodule.coe_add] using (hα x).add k (hα y))).symm
  have hsmul : ∀ (c : k⟦X⟧) x, α (c • x) = c • α x := fun c x => (hαu _ _ (by
    simpa only [Pi.smul_def, smul_smul, smul_eq_mul, Submodule.coe_smul] using
      (hα x).smul k c)).symm
  refine ⟨{ toFun := fun x => P (α x)
            map_add' := fun x y => LinearMap.ext fun z => (hP _ z).unique k ?_
            map_smul' := fun c x => LinearMap.ext fun z => (hP _ z).unique k ?_ },
    ⟨fun x a y b hx hb hy => ?_, fun x => ⟨α x, hα x⟩⟩⟩
  · simpa only [hadd, Pi.add_def, add_mul, LinearMap.add_apply] using
      (hP (α x) z).add k (hP (α y) z)
  · simpa only [hsmul, Pi.smul_def, mul_assoc, smul_eq_mul, LinearMap.smul_apply,
      RingHom.id_apply] using (hP (α x) z).smul k c
  · obtain rfl := hαu x a hx
    rw [← hc.isTopologicalBasis_left.coord_eq hb hy]
    exact hP (α x) y

end Coordinates

section Field

variable {k : Type*} [Field k] {V : Type*} [AddCommGroup V] [Module k⟦X⟧ V] {ι : Type*}

/-- Over a field, if a family tends to `0` and every element of a set `W` is a sum of the family
with power series coefficients, then so is every element that is approximated by `W` to every
order. -/
theorem exists_hasSum_smul_of_mem_closure {e : ι → V} (he : IsZeroConvergent k e)
    (W : Submodule k⟦X⟧ V)
    (hW : ∀ w ∈ W, ∃ a : ι → k⟦X⟧, HasSum k (fun i => a i • e i) w) {x : V}
    (hx : x ∈ closure k W) : ∃ a : ι → k⟦X⟧, HasSum k (fun i => a i • e i) x := by
  classical
  let _ : Module k V := Module.compHom V (C : k →+* k⟦X⟧)
  have : IsScalarTower k k⟦X⟧ V := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  let P : ℕ → Submodule k V := fun N =>
    LinearMap.range ((LinearMap.lsmul k⟦X⟧ V (X ^ N : k⟦X⟧)).restrictScalars k)
  have hP : ∀ {N : ℕ} {v : V}, v ∈ P N ↔ ∃ y : V, v = (X ^ N : k⟦X⟧) • y := fun {N v} =>
    ⟨fun ⟨y, hy⟩ => ⟨y, hy.symm⟩, fun ⟨y, hy⟩ => ⟨y, hy.symm⟩⟩
  choose F hF using (isZeroConvergent_iff k).1 he
  -- outside the finite set `F N` the terms of a combination are multiples of `X ^ N`
  have hdiff : ∀ (a : ι → k⟦X⟧) (N : ℕ) (G : Finset ι), F N ⊆ G →
      ∑ i ∈ G, a i • e i - ∑ i ∈ F N, a i • e i ∈ P N := by
    intro a N G hG
    rw [← Finset.sum_sdiff hG, add_sub_cancel_right]
    refine Submodule.sum_mem _ fun i hi => ?_
    obtain ⟨y, hy⟩ := hF N i (Finset.mem_sdiff.1 hi).2
    exact hP.2 ⟨a i • y, by rw [hy, smul_comm]⟩
  -- a combination only depends on finitely many coefficients modulo `X ^ N`
  let T : ℕ → (ι × ℕ → k) → V := fun N b =>
    ∑ p ∈ F N ×ˢ Finset.range N, b p • ((X ^ p.2 : k⟦X⟧) • e p.1)
  have hT : ∀ (N : ℕ) (a : ι → k⟦X⟧),
      ∑ i ∈ F N, a i • e i - T N (fun p => coeff p.2 (a p.1)) ∈ P N := by
    intro N a
    simp only [T, Finset.sum_product, ← Finset.sum_sub_distrib]
    refine Submodule.sum_mem _ fun i _ => ?_
    obtain ⟨r, hr⟩ := exists_mk_eq_sum_add_X_pow_smul (fun d => coeff d (a i)) N
    have ha : PowerSeries.mk (fun d => coeff d (a i)) = a i := ext fun d => coeff_mk _ _
    rw [ha] at hr
    have h := congrArg (fun f : k⟦X⟧ => f • e i) hr
    simp only [add_smul, Finset.sum_smul, mul_smul, smul_assoc] at h
    refine hP.2 ⟨r • e i, ?_⟩
    rw [h, add_sub_assoc, add_comm, sub_add_eq_add_sub]
    exact add_sub_cancel_right _ _
  let E : Set ((ι × ℕ →₀ k) × k) := {q | ∃ (N : ℕ) (ψ : V →ₗ[k] k), (∀ v ∈ P N, ψ v = 0) ∧
    q = (∑ p ∈ F N ×ˢ Finset.range N, Finsupp.single p (ψ ((X ^ p.2 : k⟦X⟧) • e p.1)), ψ x)}
  have hE : ∀ (b : ι × ℕ → k) (N : ℕ) (ψ : V →ₗ[k] k),
      Finsupp.linearCombination k b
          (∑ p ∈ F N ×ˢ Finset.range N, Finsupp.single p (ψ ((X ^ p.2 : k⟦X⟧) • e p.1))) =
        ψ (T N b) := by
    intro b N ψ
    simp only [T, map_sum, Finsupp.linearCombination_single, map_smul, smul_eq_mul, mul_comm]
  obtain ⟨b, hb⟩ := exists_forall_linearCombination_eq E fun t ht => by
    choose! N ψ hψ hq using fun q (hq : q ∈ t) => ht hq
    obtain ⟨w, hw, y, hy⟩ := hx (t.sup N)
    obtain ⟨a, ha⟩ := hW w hw
    refine ⟨fun p => coeff p.2 (a p.1), fun q hqt => ?_⟩
    obtain ⟨G, hG⟩ := ha (N q)
    obtain ⟨z, hz⟩ := hG (G ∪ F (N q)) Finset.subset_union_left
    have hxw : x - w ∈ P (N q) :=
      hP.2 (exists_eq_smul_of_le k (Finset.le_sup hqt) ⟨y, hy⟩)
    have hmem : x - T (N q) (fun p => coeff p.2 (a p.1)) ∈ P (N q) := by
      have h4 := add_mem (add_mem hxw (hP.2 ⟨z, hz⟩))
        (add_mem (hdiff a (N q) (G ∪ F (N q)) Finset.subset_union_right) (hT (N q) a))
      convert h4 using 1
      abel
    have h5 := hψ q hqt _ hmem
    rw [map_sub, sub_eq_zero] at h5
    rw [hq q hqt, hE]
    exact h5.symm
  refine ⟨fun i => PowerSeries.mk fun d => b (i, d), fun N => ⟨F N, fun G hG => hP.1 ?_⟩⟩
  have hcoeff : (fun p : ι × ℕ => coeff p.2 (PowerSeries.mk fun d => b (p.1, d))) = b :=
    funext fun p => coeff_mk _ _
  have hmem : x - T N b ∈ P N := by
    by_contra hcon
    obtain ⟨ψ, hψ1, hψ⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hcon inferInstance
    have hker : ∀ v ∈ P N, ψ v = 0 := fun v hv => by
      have hm := Submodule.mem_map_of_mem (f := ψ) hv
      rwa [hψ, Submodule.mem_bot] at hm
    have h6 := hb _ ⟨N, ψ, hker, rfl⟩
    rw [hE] at h6
    exact hψ1 (by rw [map_sub, h6, sub_self])
  have h7 := hT N fun i => PowerSeries.mk fun d => b (i, d)
  rw [hcoeff] at h7
  have h8 := sub_mem hmem (add_mem h7 (hdiff (fun i => PowerSeries.mk fun d => b (i, d)) N G hG))
  convert h8 using 1
  abel

variable {A : Type*} [Ring A] [Algebra k⟦X⟧ A] {B : Subalgebra k⟦X⟧ A}

/-- Over a field, if a topological basis of a subalgebra tends to `0` in the algebra, every
element of the closure of the subalgebra is a sum of the basis, convergent in the algebra. -/
theorem IsTopologicalBasis.exists_hasSum_of_mem_closure {c : ι → B} (hc : IsTopologicalBasis k c)
    (h0 : IsZeroConvergent k fun i => (c i : A)) {x : A}
    (hx : x ∈ closure k (Subalgebra.toSubmodule B)) :
    ∃ a : ι → k⟦X⟧, HasSum k (fun i => a i • (c i : A)) x :=
  exists_hasSum_smul_of_mem_closure h0 _ (fun w hw => ⟨hc.coord ⟨w, hw⟩, by
    have h := (hc.hasSum_coord ⟨w, hw⟩).map k B.val.toLinearMap
    simp only [map_smul] at h
    exact h⟩) hx

/-- Over a field, the second family of a presentation of the clasp element gives coordinates to
every element of the closure of the subalgebra. -/
theorem IsClaspPresentation.exists_hasSum_of_mem_closure {S : A →ₗ[k⟦X⟧] A}
    {R : completedTensor k A A} {c' c'' : ι → B} (hc : IsClaspPresentation k S R B c' c'')
    {x : A} (hx : x ∈ closure k (Subalgebra.toSubmodule B)) :
    ∃ a : ι → k⟦X⟧, HasSum k (fun i => a i • (c'' i : A)) x :=
  hc.isTopologicalBasis_right.exists_hasSum_of_mem_closure hc.isZeroConvergent_right hx

/-- Over a field, a presentation of the clasp element has a clasp form exactly when the only
coefficients with which the second family sums to `0` are all `0`. -/
theorem IsClaspPresentation.exists_isClaspForm_iff {S : A →ₗ[k⟦X⟧] A}
    {R : completedTensor k A A} {c' c'' : ι → B} (hc : IsClaspPresentation k S R B c' c'') :
    (∃ L : closure k (Subalgebra.toSubmodule B) →ₗ[k⟦X⟧] B →ₗ[k⟦X⟧] k⟦X⟧,
        IsClaspForm k B c' c'' L) ↔
      ∀ a : ι → k⟦X⟧, HasSum k (fun i => a i • (c'' i : A)) 0 → a = 0 := by
  constructor
  · rintro ⟨L, hL⟩ a ha
    refine (hL.existsUnique_hasSum 0).unique (by simpa using ha) ?_
    have e : (fun i => (0 : ι → k⟦X⟧) i • (c'' i : A)) = 0 := funext fun i => zero_smul _ _
    rw [e]
    exact hasSum_zero k
  · refine fun hu => hc.exists_isClaspForm fun x =>
      existsUnique_of_exists_of_unique (hc.exists_hasSum_of_mem_closure x.2) fun a a' ha ha' => ?_
    have h := ha.sub k ha'
    rw [sub_self] at h
    exact sub_eq_zero.1 (hu _ (by simpa only [Pi.sub_apply, sub_smul, Pi.sub_def] using h))

/-- Over a field, when the second family of a presentation of the clasp element has unique
coefficients, both twist forms of a core subalgebra exist. -/
theorem IsClaspPresentation.exists_isTwistForm [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) A]
    {Δ : A →ₐ[k⟦X⟧] completedTensor k A A} {S : A →ₗ[k⟦X⟧] A} {R : completedTensor k A A}
    {g : A} (hB : IsCoreSubalgebra k Δ S R g B) {c' c'' : ι → B}
    (hc : IsClaspPresentation k S R B c' c'')
    (hu : ∀ a : ι → k⟦X⟧, HasSum k (fun i => a i • (c'' i : A)) 0 → a = 0) (ε : ℤˣ) :
    ∃ T : B →ₗ[k⟦X⟧] k⟦X⟧, IsTwistForm k hB c' c'' ε T := by
  obtain ⟨L, hL⟩ := hc.exists_isClaspForm_iff.2 hu
  exact ⟨_, hc, hL.existsUnique_hasSum, L, hL, rfl⟩

end Field

end Hadic
