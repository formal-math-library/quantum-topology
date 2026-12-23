/-
The last equivariant Chern class of the obstructions over the fixed maps.
-/
import Canon.Lemmas.GromovWitten.VirtualClass.FixedEulerClass
import Canon.Lemmas.GromovWitten.VirtualClass.FixedForm
import Canon.Lemmas.GromovWitten.VirtualClass.ObstructionContinuity
import Canon.Lemmas.GromovWitten.VirtualClass.ObstructionSpace

/-!
# The Euler class of the obstructions at the fixed maps

The spaces `H¹(C, f^* O(-1))` of the stable maps `f : C → ℙ¹` form an equivariant vector bundle.
The fixed maps with a given graph are a product of moduli spaces of stable curves, and there the
last equivariant Chern class has as its value the Euler class of the torus bundle with these fibres.
The other Chern classes belong to weights that are all moved by the same number.

## Main definition

* `GromovWitten.FixedMaps.smallGlueMap`: the fixed maps with a given graph.

## Main results

* `GromovWitten.FixedMaps.sum_eval_graphPullback_chernClass`: the values of the Chern classes.
* `GromovWitten.FixedMaps.eval_graphPullback_chernClass`: the value of the last Chern class.
-/

open AlgebraicTopology Finset GromovWitten.TorusKnotBrane Polynomial StableMappingClass
open StableMappingClass.Moduli StableMappingClass.Recon

noncomputable section

namespace GromovWitten.FixedMaps

attribute [local instance] nonzeroSeqAction VirtualClass.scalarAction

variable {g d a b e : ℕ} (hd : 0 < d) (Γ : FixedGraph g d 0 a b e)

/-- The fixed maps with a given graph, in the small copy of the space of stable maps. -/
def smallGlueMap : C(VertexModuli Γ, StableMap.SmallModuli g 0 d) where
  toFun x := StableMap.toSmallModuli g 0 d
    (glueMap (fun v _ => exists_slotVertex_eq_of_pos hd Γ v) x)
  continuous_toFun := (StableMap.toSmallModuli g 0 d).continuous.comp (continuous_glueMap _)

/-- They are fixed. -/
theorem smul_smallGlueMap (t : Unit → ℂˣ) (x : VertexModuli Γ) :
    t • smallGlueMap hd Γ x = smallGlueMap hd Γ x :=
  (StableMap.toSmallModuli_smul t _).symm.trans
    (congrArg (StableMap.toSmallModuli g 0 d) (smul_glueMap _ t _))

/-- The values of the Chern classes of an equivariant bundle over the space of stable maps. -/
theorem sum_eval_graphPullback {B : TorusBundle (fun v => (Γ.genus v : ℕ)) (numPoints Γ ![])}
    {W : Type} [TopologicalSpace W] [MulAction (Unit → ℂˣ) W] [MulAction ℂ W]
    [SMulCommClass (Unit → ℂˣ) ℂ W] {p : C(W, StableMap.SmallModuli g 0 d)}
    {hp : ∀ (t : Unit → ℂˣ) x, p (t • x) = t • p x} {c : ℕ → MapCohomology g d}
    (hc : IsChernClasses (VirtualClass.quotientProj p hp) B.rank c) {m : ℤ} (hm : m ≠ 0) {s u : ℂ}
    (hu : u ≠ 0) {k : B.index → ℤ} (hk : ∀ i, B.weight i = s + k i / m * u) {q : C(B.Total, W)}
    (h : B.IsTorusMap m k p (smallGlueMap hd Γ) q) :
    ∑ j ∈ range (B.rank + 1), s ^ (B.rank - j) •
      (graphPullback hd Γ (c j)).eval (algebraMap ℂ _ u) =
        (B.eulerClass (two_lt_numPoints Γ ![])).1 := by
  have := StableMap.t2Space_stableMaps (g := g) (n := 0) hd
  have := StableMap.continuousSMul (g := g) (n := 0) hd
  let σ : C(∀ v, SmallModuli (Γ.genus v) (numPoints Γ ![] v), VertexModuli Γ) :=
    ⟨fun x v => (toSmallModuli _ _).symm (x v), by fun_prop⟩
  let τ : C(VertexModuli Γ, ∀ v, SmallModuli (Γ.genus v) (numPoints Γ ![] v)) :=
    ⟨fun x v => toSmallModuli _ _ (x v), by fun_prop⟩
  have h1 := h.sum_eval_fixedPullback hc hm hu hk (smul_smallGlueMap hd Γ) (two_lt_numPoints Γ ![])
    σ
  have h2 : σ.comp τ = ContinuousMap.id _ :=
    ContinuousMap.ext fun x => funext fun v => (toSmallModuli _ _).symm_apply_apply (x v)
  have h3 : ∀ x, (graphPullback hd Γ x).eval (algebraMap ℂ _ u) = cohomologyRingTransport ℂ τ
      ((fixedPullback ((smallGlueMap hd Γ).comp σ) (fun t _ => smul_smallGlueMap hd Γ t _) x).eval
        (algebraMap ℂ _ u)) := fun x => by
    refine (eval_map _ _).trans ?_
    rw [← AlgHom.commutes (cohomologyRingTransport ℂ τ) u]
    exact eval₂_hom (cohomologyRingTransport ℂ τ).toRingHom _
  refine (sum_congr rfl fun j _ => (congrArg _ (h3 (c j))).trans
    (map_smul (cohomologyRingTransport ℂ τ) (s ^ (B.rank - j)) _).symm).trans ?_
  rw [← map_sum, h1]
  refine (cohomologyRingTransport_cohomologyRingTransport _ _ _).trans ?_
  rw [h2, cohomologyRingTransport_eq_map]
  exact DFunLike.congr_fun (singularCohomologyRingMap_id ℂ) _

variable {ι : Type} [Fintype ι] (w : ι → ℤ)

/-- The spaces `H¹(C, f^* O(-1)) ^ ι` over the fixed maps, as vectors of the bundle over all stable
maps. -/
theorem isTorusMap_obstructionMap {q : C((obstructionSum Γ ![] 1 fun k => (w k : ℂ)).Total,
      StableMap.SmallObstruction w g 0 d)}
    (hq : ∀ x, q x = StableMap.SmallObstruction.ofBundle w
      (obstructionMap (fun v _ => exists_slotVertex_eq_of_pos hd Γ v) x)) {M : ℤ}
    (hM : ∀ k, ((Γ.degree k : ℕ) : ℤ) ∣ M)
    {K : (obstructionSum Γ ![] 1 fun k => (w k : ℂ)).index → ℤ}
    (hK : ∀ y, (K y : ℂ) = M * (obstructionSum Γ ![] 1 fun k => (w k : ℂ)).weight y) :
    (obstructionSum Γ ![] 1 fun k => (w k : ℂ)).IsTorusMap M K
      (StableMap.SmallObstruction.proj hd) (smallGlueMap hd Γ) q where
  map_smul a x := by
    rw [hq, hq, obstructionMap_smul, StableMap.SmallObstruction.ofBundle_smul]
  eq_zero x hx := by
    rw [hq, ← StableMap.SmallObstruction.ofBundle_smul] at hx
    exact zero_smul_of_obstructionMap _ ((StableMap.SmallObstruction.ofBundle w).injective hx)
  torus t C x := by
    rw [hq, hq, ← StableMap.SmallObstruction.ofBundle_dilate]
    exact congrArg _ (dilate_obstructionMap_mk _ (fun _ => rfl) hM hK t x)
  proj x := by
    rw [hq, StableMap.SmallObstruction.proj_ofBundle, proj_obstructionMap]
    rfl

/-- **The Chern classes of the obstructions at the fixed maps**: the Euler class of the spaces
`H¹(C, f^* O(-1)) ^ ι` over the maps with a given graph is a polynomial in the number `s`, if `s` is
added to the weights of the torus.  Its coefficients are the values of the Chern classes at the
weight `t` of the torus on the tangent line of the sphere at `0`. -/
theorem sum_eval_graphPullback_chernClass {r : ℕ} (hr : r = Fintype.card ι * (g + d - 1))
    {k : ℕ → MapCohomology g d}
    (hk : IsChernClasses (VirtualClass.quotientProj (StableMap.SmallObstruction.proj (w := w) hd)
      (StableMap.SmallObstruction.proj_smul hd)) r k) {t : ℂ} (ht : t ≠ 0) (s : ℂ) :
    ∑ j ∈ range (r + 1), s ^ (r - j) • (graphPullback hd Γ (k j)).eval (algebraMap ℂ _ t) =
      ((obstructionSum Γ ![] t fun i => s + (w i : ℂ) * t).eulerClass
        (two_lt_numPoints Γ ![])).1 := by
  rw [← rank_obstructionSum hd Γ 1 fun i => (w i : ℂ)] at hr
  subst hr
  have hM : ∀ k, ((Γ.degree k : ℕ) : ℤ) ∣ ∏ k, ((Γ.degree k : ℕ) : ℤ) := fun k =>
    dvd_prod_of_mem _ (mem_univ k)
  have hM0 : ∏ k, ((Γ.degree k : ℕ) : ℤ) ≠ 0 := prod_ne_zero_iff.2 fun k _ =>
    Int.natCast_ne_zero.2 (Γ.degree_pos k).ne'
  choose K hK using exists_weight_obstructionSum (m := ![]) hM w
  have hK' := fun i => eq_div_of_mul_eq (Int.cast_ne_zero.2 hM0) ((mul_comm _ _).trans (hK i).symm)
  have h := isTorusMap_obstructionMap hd Γ w (q := ⟨fun x => StableMap.SmallObstruction.ofBundle w
    (obstructionMap (fun v _ => exists_slotVertex_eq_of_pos hd Γ v) x),
      (StableMap.SmallObstruction.ofBundle w).continuous.comp (continuous_obstructionMap _)⟩)
    (fun _ => rfl) hM hK
  rw [eulerClass_obstructionSum_add_mul]
  exact sum_eval_graphPullback hd Γ
    (B := (obstructionSum Γ ![] 1 fun i => (w i : ℂ)).changeWeight s t) hk hM0 ht
      (fun i => congrArg (s + · * t) (hK' i)) ⟨h.map_smul, h.eq_zero, h.torus, h.proj⟩

/-- **The last Chern class of the obstructions at the fixed maps**: its value at a number `t` is the
Euler class of the spaces `H¹(C, f^* O(-1)) ^ ι` over the maps with a given graph, for a torus with
the weight `t` on the tangent line of the sphere at `0`. -/
theorem eval_graphPullback_chernClass {r : ℕ} (hr : r = Fintype.card ι * (g + d - 1))
    {k : ℕ → MapCohomology g d}
    (hk : IsChernClasses (VirtualClass.quotientProj (StableMap.SmallObstruction.proj (w := w) hd)
      (StableMap.SmallObstruction.proj_smul hd)) r k) {t : ℂ} (ht : t ≠ 0) :
    (graphPullback hd Γ (k r)).eval (algebraMap ℂ _ t) =
      ((obstructionSum Γ ![] t fun i => (w i : ℂ) * t).eulerClass (two_lt_numPoints Γ ![])).1 := by
  have h := sum_eval_graphPullback_chernClass hd Γ w hr hk ht 0
  simp only [zero_add] at h
  rw [← h, sum_eq_single_of_mem r (self_mem_range_succ r) fun j hj hjr => ?_, Nat.sub_self,
    pow_zero, one_smul]
  rw [zero_pow (Nat.sub_ne_zero_of_lt (lt_of_le_of_ne (mem_range_succ_iff.1 hj) hjr)), zero_smul]

end GromovWitten.FixedMaps
