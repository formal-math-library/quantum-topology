/-
The external sum of finitely many orbibundles.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.ProductOrbifold
import Canon.Lemmas.GromovWitten.Orbibundle.Whitney

/-!
# The external sum of a family

Over the product of finitely many orbifolds the families of vectors of orbibundles, one over each
factor, form an orbibundle.

## Main definitions

* `GromovWitten.Orbibundle.pi`: the external sum.
* `GromovWitten.Orbibundle.eulerOfRank`: the equivariant Euler class, also for the rank zero.

## Main results

* `GromovWitten.Orbibundle.eulerOfRank_pi`: the Euler class of an external sum.
-/

open AlgebraicTopology Polynomial Set StableMappingClass.Moduli Topology

universe u

noncomputable section

namespace GromovWitten

variable {N : ℕ} {D r : Fin N → ℕ} {B : Fin N → Type u} [∀ i, TopologicalSpace (B i)]

section Chart

variable {V : Fin N → Type u} [∀ i, TopologicalSpace (V i)] {proj : ∀ i, V i → B i}
  {c : ∀ i, OrbifoldChart (D i) (B i)}

/-- Actions on finitely many spaces of vectors together. -/
def piRep {G : Fin N → Type} [∀ i, Group (G i)]
    (ρ : ∀ i, G i →* ((Fin (r i) → ℂ) ≃L[ℂ] (Fin (r i) → ℂ))) :
    (∀ i, G i) →* ((Fin (∑ i, r i) → ℂ) ≃L[ℂ] (Fin (∑ i, r i) → ℂ)) where
  toFun γ := ((piCoord r).trans (.piCongrRight fun i => ρ i (γ i))).trans (piCoord r).symm
  map_one' := ContinuousLinearEquiv.ext (funext fun y => by
    simp only [Pi.one_apply, map_one]
    exact (piCoord r).symm_apply_apply y)
  map_mul' γ γ' := ContinuousLinearEquiv.ext (funext fun y => by
    simp only [Pi.mul_apply, map_mul]
    exact congrArg (piCoord r).symm (funext fun i => congrArg (ρ i (γ i))
      (congrFun ((piCoord r).apply_symm_apply fun i => ρ i (γ' i) (piCoord r y i)) i).symm))

/-- The product of finitely many charts. -/
def OrbibundleChart.pi (e : ∀ i, OrbibundleChart (proj i) (c i) (r i)) :
    OrbibundleChart (fun (x : ∀ i, V i) i => proj i (x i)) (OrbifoldChart.pi c) (∑ i, r i) where
  source := piCoord D ⁻¹' univ.pi fun i => (e i).source
  isOpen_source := (isOpen_set_pi finite_univ fun i _ => (e i).isOpen_source).preimage
    (piCoord D).continuous
  convex_source := (convex_pi fun i _ => (e i).convex_source).linear_preimage
    ((piCoord D).toLinearEquiv.toLinearMap.restrictScalars ℝ)
  zero_mem i _ := by simpa using (e i).zero_mem
  source_subset u hu i _ := (e i).source_subset (hu i trivial)
  act_mem γ u hu i _ := mem_of_eq_of_mem (congrFun ((piCoord D).apply_symm_apply _) i)
    ((e i).act_mem (γ i) _ (hu i trivial))
  rep := piRep fun i => (e i).rep
  toFun q i := (e i).toFun (piCoord D q.1 i, piCoord r q.2 i)
  continuousOn := continuousOn_pi.2 fun i => (e i).continuousOn.comp (by fun_prop)
    fun q hq => ⟨hq.1 i trivial, trivial⟩
  isOpen_image O hO hOo := by
    refine isOpen_iff_forall_mem_open.2 ?_
    rintro _ ⟨q, hq, rfl⟩
    obtain ⟨A, hA, hAO⟩ := isOpen_pi_iff'.1 (hOo.preimage (f := fun z : ∀ i, (Fin (D i) → ℂ) ×
      (Fin (r i) → ℂ) => ((piCoord D).symm fun i => (z i).1, (piCoord r).symm fun i => (z i).2))
        (by fun_prop)) (fun i => (piCoord D q.1 i, piCoord r q.2 i)) (by simpa using hq)
    refine ⟨univ.pi fun i => (e i).toFun '' (A i ∩ (e i).source ×ˢ univ), fun x hx => ?_,
      isOpen_set_pi finite_univ fun i _ => (e i).isOpen_image _ inter_subset_right
        ((hA i).1.inter ((e i).isOpen_source.prod isOpen_univ)),
      fun i _ => mem_image_of_mem _ ⟨(hA i).2, (hO hq).1 i trivial, trivial⟩⟩
    choose a ha hax using fun i => hx i trivial
    exact ⟨_, @hAO a fun i _ => (ha i).1, funext fun i => by simpa using hax i⟩
  eq_iff u hu u' hu' y y' := by
    rw [funext_iff]
    simp only [(e _).eq_iff _ (hu _ trivial) _ (hu' _ trivial), Classical.skolem, forall_and]
    exact exists_congr fun γ => and_congr
      ((funext_iff (f := fun i => (c i).act (γ i) (piCoord D u i))).symm.trans
        ((piCoord D).symm_apply_eq).symm)
      ((funext_iff (f := fun i => (e i).rep (γ i) (piCoord r y i))).symm.trans
        ((piCoord r).symm_apply_eq).symm)
  proj_apply u hu y := funext fun i => (e i).proj_apply _ (hu i trivial) _

end Chart

namespace Orbibundle

variable {chart : ∀ i, B i → OrbifoldChart (D i) (B i)} {w : ∀ i, Fin (r i) → ℕ}

/-- The action with all weights on a family of vectors. -/
theorem piCoord_weightScale (t : ℂ) (y : Fin (∑ i, r i) → ℂ) (i : Fin N) :
    piCoord r (weightScale (fun k => w (finSigmaFinEquiv.symm k).1 (finSigmaFinEquiv.symm k).2) t y)
      i = weightScale (w i) t (piCoord r y i) := by
  funext j
  change t ^ w (finSigmaFinEquiv.symm (finSigmaFinEquiv ⟨i, j⟩)).1 _ * _ = _
  rw [Equiv.symm_apply_apply]
  rfl

/-- **The external sum** of finitely many orbibundles. -/
def pi (E : ∀ i, Orbibundle (chart i) (w i)) :
    Orbibundle (fun x : ∀ i, B i => OrbifoldChart.pi fun i => chart i (x i))
      fun k => w (finSigmaFinEquiv.symm k).1 (finSigmaFinEquiv.symm k).2 where
  Total := ∀ i, (E i).Total
  proj := ⟨fun x i => (E i).proj (x i), by fun_prop⟩
  zero := ⟨fun x i => (E i).zero (x i), by fun_prop⟩
  scale t x i := (E i).scale t (x i)
  chartAt x := .pi fun i => (E i).chartAt (x i)
  apply_zero x := funext fun i => by simpa [OrbifoldChart.pi] using (E i).apply_zero (x i)
  exists_eq x := by
    choose y hy using fun i => (E i).exists_eq (x i)
    exact ⟨(piCoord r).symm y, funext fun i => by simpa [OrbibundleChart.pi] using hy i⟩
  zero_apply x u hu := funext fun i => by
    simpa [OrbibundleChart.pi, OrbifoldChart.pi] using (E i).zero_apply (x i) _ (hu i trivial)
  scale_apply x u hu t y := funext fun i => by
    refine ((E i).scale_apply (x i) _ (hu i trivial) t _).trans ?_
    exact congrArg (fun y => ((E i).chartAt (x i)).toFun (_, y)) (piCoord_weightScale t y i).symm
  exists_linear x x' u hu u' hu' h := by
    choose A hA using fun i => (E i).exists_linear (x i) (x' i) _ (hu i trivial) _ (hu' i trivial)
      (congrFun h i)
    refine ⟨((piCoord r).trans (.piCongrRight A)).trans (piCoord r).symm,
      fun y => funext fun i => ?_⟩
    refine (hA i _).trans (congrArg (fun y => ((E i).chartAt (x' i)).toFun (_, y)) ?_)
    exact (congrFun ((piCoord r).apply_symm_apply fun i => A i (piCoord r y i)) i).symm
  weight_pos k := (E _).weight_pos _

end Orbibundle

namespace Orbibundle

variable {B : Type} [TopologicalSpace B] [CompactSpace B] [Nonempty B] {D r : ℕ}
  {chart : B → OrbifoldChart D B} {w : Fin r → ℕ} {E : Orbibundle chart w}

/-- The equivariant Euler class of an orbibundle of any rank; it is one if the rank is zero. -/
def eulerOfRank : ∀ {r : ℕ} {w : Fin r → ℕ}, Orbibundle chart w → (ComplexCohomology B)[X]
  | 0, _, _ => 1
  | _ + 1, _, E => E.eulerPolynomial

/-- The degree of the Euler class is at most the rank. -/
theorem natDegree_eulerOfRank_le : ∀ {r : ℕ} {w : Fin r → ℕ} (E : Orbibundle chart w),
    E.eulerOfRank.natDegree ≤ r
  | 0, _, _ => natDegree_one.le
  | _ + 1, _, E => E.natDegree_eulerPolynomial_le

omit [CompactSpace B] [Nonempty B] in
/-- In an orbibundle of rank zero all vectors vanish. -/
theorem mem_range_zero {w : Fin 0 → ℕ} (E : Orbibundle chart w) (x : E.Total) :
    x ∈ range E.zero := by
  obtain ⟨y, hy⟩ := E.exists_eq x
  rw [Subsingleton.elim y 0, ← E.zero_apply _ 0 (E.chartAt _).zero_mem] at hy
  exact ⟨_, hy⟩

variable [T2Space B] {B₁ B₂ : Type} [TopologicalSpace B₁] [TopologicalSpace B₂] [CompactSpace B₁]
  [CompactSpace B₂] [Nonempty B₁] [Nonempty B₂] [T2Space B₁] [T2Space B₂] {D₁ D₂ : ℕ}
  {chart₁ : B₁ → OrbifoldChart D₁ B₁} {chart₂ : B₂ → OrbifoldChart D₂ B₂}

/-- **The product formula** for Euler classes, for all ranks. -/
theorem eulerOfRank_mul : ∀ {r r₁ r₂ : ℕ} {w : Fin r → ℕ} {w₁ : Fin r₁ → ℕ} {w₂ : Fin r₂ → ℕ}
    (S : Orbibundle chart w) (E₁ : Orbibundle chart₁ w₁) (E₂ : Orbibundle chart₂ w₂)
    {f₁ : C(B, B₁)} {f₂ : C(B, B₂)} {φ₁ : C(S.Total, E₁.Total)} {φ₂ : C(S.Total, E₂.Total)}
    (_ : ∀ x, E₁.proj (φ₁ x) = f₁ (S.proj x)) (_ : ∀ x, E₂.proj (φ₂ x) = f₂ (S.proj x))
    (_ : ∀ t x, φ₁ (S.scale t x) = E₁.scale t (φ₁ x))
    (_ : ∀ t x, φ₂ (S.scale t x) = E₂.scale t (φ₂ x))
    (_ : ∀ x, φ₁ x ∈ range E₁.zero → φ₂ x ∈ range E₂.zero → x ∈ range S.zero)
    (_ : r₁ + r₂ = r) (_ : (∏ i, w₁ i) * ∏ i, w₂ i = ∏ i, w i),
    E₁.eulerOfRank.map (ComplexCohomology.pullback f₁).toRingHom *
      E₂.eulerOfRank.map (ComplexCohomology.pullback f₂).toRingHom = S.eulerOfRank
  | 0, 0, 0, _, _, _, S, E₁, E₂, _, _, _, _, _, _, _, _, _, _, _ => by
    simp [eulerOfRank]
  | 0, _ + 1, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hr, _ => absurd hr (by omega)
  | 0, 0, _ + 1, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hr, _ => absurd hr (by omega)
  | _ + 1, 0, 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hr, _ => absurd hr (by omega)
  | s + 1, 0, m + 1, _, _, _, S, E₁, E₂, _, _, _, _, _, h₂, _, hs₂, h0, hr, hw => by
    refine Eq.trans ?_ (E₂.map_eulerPolynomial S h₂ hs₂ (fun x => h0 x (E₁.mem_range_zero _))
      (by omega) (by simpa using hw))
    simp [eulerOfRank]
  | s + 1, m + 1, 0, _, _, _, S, E₁, E₂, _, _, _, _, h₁, _, hs₁, _, h0, hr, hw => by
    refine Eq.trans ?_ (E₁.map_eulerPolynomial S h₁ hs₁ (fun x h => h0 x h (E₂.mem_range_zero _))
      (by omega) (by simpa using hw))
    simp [eulerOfRank]
  | s + 1, m₁ + 1, m₂ + 1, _, _, _, S, E₁, E₂, _, _, _, _, h₁, h₂, hs₁, hs₂, h0, hr, hw =>
    E₁.map_eulerPolynomial_mul S E₂ h₁ h₂ hs₁ hs₂ h0 (by omega) hw

omit [CompactSpace B] [Nonempty B] [T2Space B] in
/-- The vectors of the zero section are the zeros over their points. -/
theorem zero_proj_of_mem {x : E.Total} (h : x ∈ range E.zero) : E.zero (E.proj x) = x := by
  obtain ⟨b, rfl⟩ := h
  rw [E.proj_zero]

end Orbibundle

namespace Orbibundle

/-- The product of all weights of an external sum. -/
theorem prod_weight_pi {N : ℕ} {r : Fin N → ℕ} (w : ∀ i, Fin (r i) → ℕ) :
    ∏ k, w (finSigmaFinEquiv.symm k).1 (finSigmaFinEquiv.symm k).2 = ∏ i, ∏ j, w i j :=
  (finSigmaFinEquiv.symm.prod_comp fun k : Σ i, Fin (r i) => w k.1 k.2).trans
    (Fintype.prod_sigma _)

/-- **The Euler class of an external sum** is the product of those of the summands. -/
theorem eulerOfRank_pi : ∀ {N : ℕ} {B : Fin N → Type} [∀ i, TopologicalSpace (B i)]
    [∀ i, CompactSpace (B i)] [∀ i, Nonempty (B i)] [∀ i, T2Space (B i)] {D r : Fin N → ℕ}
    {chart : ∀ i, B i → OrbifoldChart (D i) (B i)} {w : ∀ i, Fin (r i) → ℕ}
    (E : ∀ i, Orbibundle (chart i) (w i)),
    (pi E).eulerOfRank = (List.ofFn fun i => (E i).eulerOfRank.map (ComplexCohomology.pullback
      ⟨fun x : ∀ i, B i => x i, continuous_apply i⟩).toRingHom).prod
  | 0, _, _, _, _, _, _, _, _, _, E => rfl
  | N + 1, B, _, _, _, _, _, r, _, w, E => by
    rw [List.ofFn_succ, List.prod_cons]
    let t : C(∀ i, B i, ∀ i : Fin N, B i.succ) := ⟨fun x i => x i.succ, by fun_prop⟩
    refine (eulerOfRank_mul (pi E) (E 0) (pi fun i => E i.succ) (f₁ := ⟨fun x => x 0, by fun_prop⟩)
      (f₂ := t) (φ₁ := ⟨fun x => x 0, continuous_apply 0⟩)
      (φ₂ := ⟨fun x i => x i.succ, by fun_prop⟩) (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
        (fun _ _ => rfl) (fun x h h' => ?_)
      (Fin.sum_univ_succ r).symm ?_).symm.trans ?_
    · refine ⟨fun i => (E i).proj (x i), funext fun i => ?_⟩
      refine Fin.cases (zero_proj_of_mem h) (fun i => ?_) i
      exact congrFun (zero_proj_of_mem h') i
    · rw [prod_weight_pi, Fin.prod_univ_succ]
      exact congrArg _ (prod_weight_pi fun i => w i.succ)
    · rw [eulerOfRank_pi, ← coe_mapRingHom (ComplexCohomology.pullback t).toRingHom, map_list_prod,
        List.map_ofFn]
      refine congrArg (fun l => _ * List.prod (List.ofFn l)) (funext fun i => ?_)
      refine (Polynomial.map_map ..).trans (congrArg (Polynomial.map · _) (RingHom.ext fun a => ?_))
      exact singularCohomologyRingMap_map _ _ _ _

end Orbibundle

end GromovWitten
