import Canon.Lemmas.FurtherNotions.FermionTwist.LocalSystem.Sheaf

/-!
# Expansions in flat sections

## Main results

* `FurtherNotions.LocalSystem.eq_sum_flat`: near every point a function with values in a local system is
  a combination of flat sections.
* `FurtherNotions.LocalSystem.exists_expansion`: the flat sections may be taken homogeneous.
-/

open TopologicalSpace Set Filter
open scoped Topology

noncomputable section

universe u

namespace FurtherNotions.LocalSystem

open Supermanifold ModuleSheaf

variable {T S : Supermanifold.{u}} {L : LocalSystem S} {U V W : Opens S.space} {s : S.space}
  {ι : Type*}

/-- The coefficient of a basis vector in a function with values in the local system. -/
def coefficient (b : Module.Basis ι ℝ (L.fibre s)) (h : U ≤ L.near s) (i : ι) :
    L.sheaf.sections U →ₗ[ℝ] S.functions U :=
  value le_rfl ((L.extendForm s (b.coord i)).restrict h)

theorem restrict_coefficient (b : Module.Basis ι ℝ (L.fibre s)) (h : U ≤ L.near s) (h' : V ≤ U)
    (i : ι) (x : L.sheaf.sections U) : S.restrict h' (coefficient b h i x) =
      coefficient b (h'.trans h) i (L.sheaf.restrict h' x) :=
  restrict_value le_rfl h' ((L.extendForm s (b.coord i)).restrict h) x

theorem coefficient_smul (b : Module.Basis ι ℝ (L.fibre s)) (h : U ≤ L.near s) (i : ι)
    (a : S.functions U) (x : L.sheaf.sections U) :
    coefficient b h i (a • x) = a * coefficient b h i x :=
  congrArg (· * coefficient b h i x) (S.restrict_refl U a)

theorem coefficient_extend (b : Module.Basis ι ℝ (L.fibre s)) (h : U ≤ L.near s) (i : ι)
    (x : L.fibre s) : coefficient b h i (L.flat ((L.extend s x).restrict h)) =
      algebraMap ℝ (S.functions U) (b.repr x i) :=
  locallyConstant_eq fun t => extendForm_extend ⟨t.1, h t.2⟩ (b.coord i) x

variable [Fintype ι]

theorem restrict_extend_eq_sum (b : Module.Basis ι ℝ (L.fibre s)) (h : U ≤ L.near s)
    (x : L.fibre s) :
    (L.extend s x).restrict h = ∑ i, b.repr x i • (L.extend s (b i)).restrict h := by
  conv_lhs => rw [← b.sum_repr x, map_sum, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul, map_smul]

/-- Near every point a function with values in a local system is a combination of flat sections. -/
theorem eq_sum_flat (b : Module.Basis ι ℝ (L.fibre s)) (h : U ≤ L.near s)
    (x : L.sheaf.sections U) :
    x = ∑ i, coefficient b h i x • L.flat ((L.extend s (b i)).restrict h) := by
  set y := ∑ i, coefficient b h i x • L.flat ((L.extend s (b i)).restrict h)
  have hy (i : ι) : coefficient b h i x = coefficient b h i y := by
    rw [map_sum, Finset.sum_eq_single i]
    · rw [coefficient_smul, coefficient_extend, b.repr_self, Finsupp.single_eq_same, map_one,
        mul_one]
    · intro j _ hj
      rw [coefficient_smul, coefficient_extend, b.repr_self, Finsupp.single_eq_of_ne hj.symm,
        map_zero, mul_zero]
    · simp
  refine ext_value fun V hV l => (functionsSheaf S).ext_near fun t ht => ?_
  obtain ⟨W, hW, ht', m, e⟩ := exists_restrict_eq_extendForm (hV.trans h) l ht
  refine ⟨W, hW, ht', ?_⟩
  rw [restrict_value, restrict_value, e, ← b.sum_dual_apply_smul_coord m]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
  refine Finset.sum_congr rfl fun i _ => congrArg (m (b i) • ·) ?_
  exact (restrict_coefficient b h (hW.trans hV) i x).symm.trans ((congrArg _ (hy i)).trans
    (restrict_coefficient b h (hW.trans hV) i y))

/-- Natural families of additive maps that agree on the multiples of flat sections are equal. -/
theorem ext_flat {f : Supermanifold.Hom T S} {N : ModuleSheaf T} {F G : ∀ V : Opens S.space, V ≤ U →
      L.sheaf.sections V →+ N.sections (Opens.comap f.toContinuousMap V)}
    (hF : ∀ {V V' : Opens S.space} (h : V' ≤ V) (hV : V ≤ U) x,
      N.restrict (OrderHomClass.mono (Opens.comap f.toContinuousMap) h) (F V hV x) =
        F V' (h.trans hV) (L.sheaf.restrict h x))
    (hG : ∀ {V V' : Opens S.space} (h : V' ≤ V) (hV : V ≤ U) x,
      N.restrict (OrderHomClass.mono (Opens.comap f.toContinuousMap) h) (G V hV x) =
        G V' (h.trans hV) (L.sheaf.restrict h x))
    (h : ∀ V hV (a : S.functions V) (e : L.FlatSection V),
      F V hV (a • L.flat e) = G V hV (a • L.flat e)) (x : L.sheaf.sections U) :
    F U le_rfl x = G U le_rfl x := by
  refine N.ext_near fun t ht => ?_
  refine ⟨Opens.comap f.toContinuousMap (U ⊓ L.near (f t)), OrderHomClass.mono _ inf_le_left,
    ⟨ht, L.mem_near _⟩, ?_⟩
  rw [hF inf_le_left, hG inf_le_left, eq_sum_flat (Module.finBasis ℝ (L.fibre (f t))) inf_le_right
    (L.sheaf.restrict _ x), map_sum, map_sum]
  exact Finset.sum_congr rfl fun k _ => h _ _ _ _

/-- Near every point a function with values in a local system is a combination of homogeneous flat
sections. -/
theorem exists_expansion (x : L.sheaf.sections U) {s : S.space} (hs : s ∈ U) :
    ∃ (W : Opens S.space) (hW : W ≤ U), s ∈ W ∧ ∃ (n : ℕ) (a : Fin n → S.functions W)
      (e : Fin n → L.FlatSection W) (p : Fin n → ℕ), (∀ i, (e i).flip = (-1 : ℤ) ^ p i • e i) ∧
        L.sheaf.restrict hW x = ∑ i, a i • L.flat (e i) := by
  let b := Module.finBasis ℝ (L.fibre s)
  let W : Opens S.space := U ⊓ L.near s
  let a i : S.functions W := coefficient b inf_le_right i (L.sheaf.restrict inf_le_left x)
  let e (k : Fin _ × Fin 2) : L.FlatSection W :=
    ((L.extend s (b k.1)).restrict inf_le_right).part k.2
  refine ⟨W, inf_le_left, ⟨hs, L.mem_near s⟩, _, fun i => a (finProdFinEquiv.symm i).1,
    fun i => e (finProdFinEquiv.symm i), fun i => (finProdFinEquiv.symm i).2,
    fun i => FlatSection.flip_part _ _, ?_⟩
  rw [finProdFinEquiv.symm.sum_comp fun k => a k.1 • L.flat (e k), Fintype.sum_prod_type]
  refine (eq_sum_flat b inf_le_right _).trans (Finset.sum_congr rfl fun i _ => ?_)
  rw [Fin.sum_univ_two, ← smul_add, ← map_add]
  exact congrArg (fun y => a i • L.flat y) (FlatSection.part_zero_add_part_one _).symm

end FurtherNotions.LocalSystem

end
