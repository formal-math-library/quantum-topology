/-
The Euler class of the maps near several vertices of a fixed map.
-/
import Canon.Lemmas.GromovWitten.CurveBundle.EvenEuler
import Canon.Lemmas.GromovWitten.FixedMaps.ProductBundle
import Canon.Lemmas.GromovWitten.Orbibundle.BranchEuler
import Canon.Lemmas.GromovWitten.VirtualClass.VertexChart

/-!
# Several vertices together

The stable maps near a fixed map have a branch divisor over a disc round `0`, to which all vertices
of the fixed map over `0` contribute.  With the residues at the vertices the power sums of this
divisor vanish on the zero section alone.  So they have an equivariant Euler class.

## Main definitions

* `GromovWitten.VertexChart.familyEuler`: the Euler class of the residues and the branch divisor.

## Main results

* `GromovWitten.VertexChart.familyEuler_mul`: its value.
-/

open AlgebraicTopology Polynomial Set StableMappingClass StableMappingClass.Moduli
  StableMappingClass.Recon

noncomputable section

namespace GromovWitten

open StableNodalCurve (Moduli)

namespace CurveBundle

variable {g n : ℕ} {ι : Type} [Fintype ι] {w : ι → ℕ} (V : CurveBundle g n w) (hw : ∀ i, 0 < w i)
  (hg : 2 < 2 * g + n)

/-- The orbibundle of a curve bundle over the small copy of the moduli space, for any names of the
coordinates. -/
abbrev small := (V.reindex (Fintype.equivFin ι).symm).smallOrbibundle (fun _ => hw _) hg

/-- The total space as that of the orbibundle over the small copy. -/
def toSmall : V.Total ≃ₜ (V.small hw hg).Total :=
  (V.exists_homeomorph_small _ hw hg).choose

theorem proj_toSmall (x : V.Total) : (V.small hw hg).proj (V.toSmall hw hg x) =
    toSmallModuli g n x.proj :=
  (V.exists_homeomorph_small _ hw hg).choose_spec.1 x

theorem scale_toSmall (t : ℂ) (x : V.Total) :
    (V.small hw hg).scale t (V.toSmall hw hg x) = V.toSmall hw hg (t • x) :=
  (V.exists_homeomorph_small _ hw hg).choose_spec.2.1 t x

theorem toSmall_mem_range_zero {x : V.Total} :
    V.toSmall hw hg x ∈ range (V.small hw hg).zero ↔ x ∈ range V.zeroSection :=
  (V.exists_homeomorph_small _ hw hg).choose_spec.2.2 x

end CurveBundle

/-- The small copies of the moduli spaces are not empty. -/
theorem nonempty_smallModuli {g n : ℕ} (hg : 2 < 2 * g + n) : Nonempty (SmallModuli g n) :=
  have := nonempty_moduli hg
  (toSmallModuli g n).symm.nonempty

namespace VertexChart

section Vertex

variable {g n m r : ℕ} (X : VertexChart g n m r) (hg : 2 < 2 * g + n) (hm : 0 < m)

/-- The residues, on the small copies. -/
def smallResidue : C((X.bundle.small X.weight_pos hg).Total,
    (((hodgeBundle g n).dual.power m).small (fun _ => Nat.mul_pos hm one_pos) hg).Total) :=
  ((((hodgeBundle g n).dual.power m).toSmall _ hg : C(_, _)).comp X.residue).comp
    ((X.bundle.toSmall X.weight_pos hg).symm : C(_, _))

/-- The branch divisors, on the small copy. -/
def smallBranch (x : (X.bundle.small X.weight_pos hg).Total) : Multiset ℂ :=
  X.branch ((X.bundle.toSmall X.weight_pos hg).symm x)

/-- The branch divisors of a chart are those of its zeros. -/
theorem isBranchDivisor :
    Orbibundle.IsBranchDivisor (X.smallResidue hg hm) m r (X.smallBranch hg) := by
  let E := X.bundle.toSmall X.weight_pos hg
  have hr (x : X.bundle.Total) : X.smallResidue hg hm (E x) =
      ((hodgeBundle g n).dual.power m).toSmall _ hg (X.residue x) :=
    congrArg (fun x => CurveBundle.toSmall _ _ _ (X.residue x)) (E.symm_apply_apply x)
  have h0 (x : X.bundle.Total) : X.smallResidue hg hm (E x) ∈ range (CurveBundle.small _ _ _).zero ↔
      x ∈ X.zeros := by
    rw [hr]
    exact CurveBundle.toSmall_mem_range_zero ..
  have hb (x : X.bundle.Total) : X.smallBranch hg (E x) = X.branch x :=
    congrArg X.branch (E.symm_apply_apply x)
  constructor
  · refine E.surjective.forall.2 fun x => ?_
    rw [hr, CurveBundle.proj_toSmall, X.proj_residue]
    exact (CurveBundle.proj_toSmall ..).symm
  · refine fun t => E.surjective.forall.2 fun x => ?_
    rw [hr, CurveBundle.scale_toSmall, CurveBundle.scale_toSmall, hr, X.residue_smul]
  · refine E.surjective.forall.2 fun x hx => ?_
    rw [hb, X.card_branch x ((h0 x).1 hx)]
  · exact fun l => (X.continuousOn_powerSum l).comp E.symm.continuous.continuousOn
      (E.surjective.forall.2 fun x hx => mem_of_eq_of_mem (E.symm_apply_apply x) ((h0 x).1 hx))
  · refine E.surjective.forall.2 fun x hx t => ?_
    rw [CurveBundle.scale_toSmall, hb, hb, X.branch_smul x ((h0 x).1 hx)]
  · refine E.surjective.forall.2 fun x hx hx0 => ?_
    rw [hb] at hx0
    exact (CurveBundle.toSmall_mem_range_zero ..).2 (X.eq_zero_of_branch x ((h0 x).1 hx) hx0)

end Vertex

variable {N m : ℕ} {g n r : Fin N → ℕ} (X : ∀ i, VertexChart (g i) (n i) m (r i))
  (hg : ∀ i, 2 < 2 * g i + n i) (hm : 0 < m)

/-- The small copies of several moduli spaces. -/
def toSmallProduct (g n : Fin N → ℕ) :
    C(∀ i, Moduli (g i) (n i), ∀ i, SmallModuli (g i) (n i)) :=
  .piMap fun i => toSmallModuli (g i) (n i)

/-- The polynomial `p` is the **Euler class** of the residues at several vertices and of the power
sums of all branch points, carried from the small copies to the moduli spaces. -/
def IsFamilyEuler (p : (evenRing (∀ i, Moduli (g i) (n i)))[X]) : Prop :=
  have : ∀ i, Nonempty (SmallModuli (g i) (n i)) := fun i => nonempty_smallModuli (hg i)
  ∃ a, Orbibundle.IsBranchEuler (E := .pi fun i => (X i).bundle.small (X i).weight_pos (hg i))
      (F := .pi fun i => ((hodgeBundle (g i) (n i)).dual.power m).small _ (hg i))
      ⟨fun x i => (X i).smallResidue (hg i) hm (x i), by fun_prop⟩ hm (∑ i, r i)
      (fun x => ∑ i, (X i).smallBranch (hg i) (x i)) a ∧
    p.map (evenRing _).val.toRingHom =
      a.map (cohomologyRingTransport ℂ (toSmallProduct g n)).toRingHom

/-- **There is one Euler class** of the residues and the branch points. -/
theorem existsUnique_isFamilyEuler : ∃! p, IsFamilyEuler X hg hm p := by
  have : ∀ i, Nonempty (SmallModuli (g i) (n i)) := fun i => nonempty_smallModuli (hg i)
  have hv : ∑ i, Fintype.card (X i).coord ≤ ∑ i, Fintype.card (Fin (g i)) + ∑ i, r i := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Fintype.card_fin, ← (X i).card_coord]
    exact Nat.le_add_right ..
  have h := Orbibundle.IsBranchDivisor.pi fun i => (X i).isBranchDivisor (hg i) hm
  obtain ⟨a, ha, hau⟩ := h.existsUnique_isBranchEuler hm hv
  obtain ⟨p, hp⟩ : ∃ p : (evenRing (∀ i, Moduli (g i) (n i)))[X],
      p.map (evenRing _).val.toRingHom =
        a.map (cohomologyRingTransport ℂ (toSmallProduct g n)).toRingHom := by
    refine (mem_lifts _).1 ((lifts_iff_coeff_lifts _).2 fun j => ?_)
    obtain ⟨b, hb⟩ := h.isPureDegree_coeff hm ha j
    rw [coeff_map]
    exact ⟨⟨_, isEvenClass_of_isPureDegree (even_two_mul _) ⟨_, (congrArg _ hb).trans
      (cohomologyRingTransport_of _ _ b)⟩⟩, rfl⟩
  refine ⟨p, ⟨a, ha, hp⟩, fun q ⟨b, hb, hq⟩ =>
    map_injective _ Subtype.val_injective (hq.trans ?_)⟩
  rw [hau b hb, hp]

/-- **The Euler class** of the residues at several vertices and the branch points. -/
def familyEuler : (evenRing (∀ i, Moduli (g i) (n i)))[X] :=
  (existsUnique_isFamilyEuler X hg hm).choose

/-- The Euler class of curve bundles over several moduli spaces. -/
theorem map_eulerOfRank_small [∀ i, Nonempty (SmallModuli (g i) (n i))] {ι : Fin N → Type}
    [∀ i, Fintype (ι i)] {w : ∀ i, ι i → ℕ} (V : ∀ i, CurveBundle (g i) (n i) (w i))
    (hw : ∀ i j, 0 < w i j) : (Orbibundle.pi fun i => (V i).small (hw i) (hg i)).eulerOfRank.map
        (cohomologyRingTransport ℂ (toSmallProduct g n)).toRingHom =
      (∏ i, ((V i).evenEuler (hw i) (hg i)).map (evenPullback
        ⟨fun x => x i, continuous_apply i⟩).toRingHom).map (evenRing _).val.toRingHom := by
  rw [Orbibundle.eulerOfRank_pi, ← List.prod_ofFn, ← coe_mapRingHom, ← coe_mapRingHom,
    map_list_prod, map_list_prod, List.map_ofFn, List.map_ofFn]
  refine congrArg (fun l => List.prod (List.ofFn l)) (funext fun i => ?_)
  refine Eq.trans (Eq.trans (Polynomial.map_map ..) (Eq.trans ?_ (Polynomial.map_map ..).symm))
    (Eq.trans (congrArg (Polynomial.map (ComplexCohomology.pullback
      (⟨fun x => x i, continuous_apply i⟩ : C(∀ i, Moduli (g i) (n i), _))).toRingHom)
        (FixedMaps.eulerPolynomial_eq_eulerOfRank (V i) (hw i) (hg i)
          (Fintype.equivFin (ι i)).symm).symm) ?_)
  · exact congrArg (Polynomial.map · _) (RingHom.ext fun b =>
      FixedMaps.transport_pullback _ _ _ _ rfl b)
  · rw [← (V i).map_evenEuler (hg i) (hw i)]
    exact (Polynomial.map_map ..).trans
      (Polynomial.map_map (evenPullback _).toRingHom (evenRing _).val.toRingHom _).symm

/-- **The value of the Euler class**: with the Euler classes of the bundles of the charts it gives
those of the duals of the Hodge bundles and the weights of the power sums. -/
theorem familyEuler_mul : familyEuler X hg hm *
      ∏ i, ((X i).bundle.evenEuler (X i).weight_pos (hg i)).map (evenPullback
        ⟨fun x => x i, continuous_apply i⟩).toRingHom =
    (∏ i, (((hodgeBundle (g i) (n i)).dual.power m).evenEuler (fun _ => Nat.mul_pos hm one_pos)
      (hg i)).map (evenPullback ⟨fun x => x i, continuous_apply i⟩).toRingHom) *
        ∏ l : Fin (∑ i, r i), C (algebraMap ℂ _ (m * (l + 1))) * Polynomial.X := by
  have : ∀ i, Nonempty (SmallModuli (g i) (n i)) := fun i => nonempty_smallModuli (hg i)
  obtain ⟨a, ha, hp⟩ := (existsUnique_isFamilyEuler X hg hm).choose_spec.1
  have h := (Orbibundle.IsBranchDivisor.pi fun i =>
    (X i).isBranchDivisor (hg i) hm).mul_eulerOfRank hm ha
  refine map_injective (evenRing _).val.toRingHom Subtype.val_injective ?_
  rw [Polynomial.map_mul, Polynomial.map_mul, ← map_eulerOfRank_small, ← map_eulerOfRank_small]
  refine (congrArg (· * _) hp).trans ?_
  rw [← Polynomial.map_mul, h, Polynomial.map_mul]
  refine congrArg (_ * ·) ?_
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← map_prod,
    ← map_prod, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_pow,
    map_X, map_X, map_C, map_C]
  refine congrArg (C · * _) ?_
  rw [← Algebra.algebraMap_eq_smul_one]
  refine ((cohomologyRingTransport ℂ (toSmallProduct g n)).commutes _).trans
    (congrArg _ (Finset.prod_congr rfl fun l _ => ?_))
  rw [Orbibundle.branchWeight]
  push_cast
  rfl

end VertexChart

end GromovWitten
