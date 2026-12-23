import Canon.Lemmas.LatticeConjectures.WalkerWang.General.EdgePassage
import Canon.Lemmas.LatticeConjectures.WalkerWang.General.FusionScale

/-!
# The weights of the visits of a curve

The amplitude of a visit in the junctions along the edges is its fitted factor times the bends of
its two ends and the weight of the new state over that of the old one at a fusion root. At each
vertex the second factor telescopes to the ratio of the last state to the first, and over all
vertices to the ratio of `fusionWeight`.

## Main definitions

* `LatticeConjectures.Modular.visitWeight`: the bends at the two ends of a visit.

## Main results

* `LatticeConjectures.Modular.siteTensor_weighted`: at one vertex.
* `LatticeConjectures.Modular.prod_siteTensor_weighted`: over all vertices.
-/

open FusionTheory CombinatorialMapB

universe u

namespace LatticeConjectures.Modular

/-- A product of factors, each scaled by `c` and `f new / f old`, is the product scaled by the
product of `c` and one ratio. -/
theorem siteProduct_weighted {ι S : Type*} [DecidableEq ι] [Fintype S] [DecidableEq S]
    {f : ι → S → ℂ} (hf : ∀ u y, f u y ≠ 0) : ∀ {m : ℕ} (w : Fin m → ι) (c : Fin m → ℂ)
    (A : Fin m → Matrix S S ℂ) (u : ι),
    siteProduct w (fun i => Matrix.of fun y' y =>
        c i * (f (w i) y' / f (w i) y) * A i y' y) u =
      Matrix.of fun y' y =>
        (∏ i, if w i = u then c i else 1) * (f u y' / f u y) * siteProduct w A u y' y
  | 0, w, c, A, u => by
    ext y' y
    rcases eq_or_ne y' y with rfl | h
    · simp [siteProduct, hf]
    · simp [siteProduct, Matrix.one_apply_ne h]
  | m + 1, w, c, A, u => by
    ext y' y
    rw [siteProduct_succ, siteProduct_weighted hf]
    rcases eq_or_ne (w 0) u with h | h
    · subst h
      simp only [siteProduct_succ, if_true, Fin.prod_univ_succ, Matrix.mul_apply, Matrix.of_apply,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      have hz := hf (w 0) z
      field_simp
    · simp [siteProduct_succ, h, Fin.prod_univ_succ]

variable {M D : Type u} [Fintype M] [DecidableEq M] {V E F : Type*}
  [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {Γ : CombinatorialMapB D V E F} (T : FusionTheory M)
  (b : {dir : E → D // Γ.IsBranching dir}) {P : Type*} (L : PlaquetteCurves Γ P)

/-- The bends at the two ends of visit number `i`, left with `dep i` and entered again with
`arr i`. -/
noncomputable def visitWeight (p : P) (s : M)
    (dep arr : Fin (L.visitCount p) → Σ a b c, T.V a b c) (i : Fin (L.visitCount p)) : ℂ :=
  bendRatio (L.visitPoint b p s i) (dep i) / bendRatio (L.visitPoint b p s (i + 1)) (arr i)

omit [Fintype V] [Fintype E] [DecidableEq E] in
/-- The weight of a vertex is positive. -/
theorem localFusionWeight_pos (v : V) (l : T.LocalConfig Γ v) : 0 < localFusionWeight T b v l :=
  Finset.prod_pos fun r _ => by
    split_ifs
    exacts [Real.sqrt_pos.2 (div_pos (mul_pos (T.qdim_pos _) (T.qdim_pos _)) (T.qdim_pos _)),
      one_pos]

omit [Fintype V] [Fintype E] [DecidableEq E] in
/-- **The weights of the visits at a vertex.** -/
theorem siteTensor_weighted (p : P) (c : Fin (L.visitCount p) → ℂ)
    (A : Fin (L.visitCount p) → Matrix (Σ a b c, T.V a b c) (Σ a b c, T.V a b c) ℂ) (v : V)
    (ℓ' ℓ : T.LocalConfig Γ v) :
    L.siteTensor T b p (fun i => Matrix.of fun y' y => c i *
        ((localFusionWeight T b _ (stateConfig Γ b.1 (Γ.vert (L.entryPoint p i).1) y') : ℂ) /
          localFusionWeight T b _ (stateConfig Γ b.1 (Γ.vert (L.entryPoint p i).1) y)) * A i y' y)
        v ℓ' ℓ =
      (∏ i : Fin (L.visitCount p), if Γ.vert (L.entryPoint p i).1 = v then c i else 1) *
        ((localFusionWeight T b v ℓ' : ℂ) / localFusionWeight T b v ℓ) *
          L.siteTensor T b p A v ℓ' ℓ := by
  unfold PlaquetteCurves.siteTensor
  split_ifs with hv hl
  · simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y' _ => Finset.sum_congr rfl fun y _ => ?_
    split_ifs with h
    · rw [← h.1, ← h.2]
      exact congrFun (congrFun (siteProduct_weighted
        (f := fun v y => ((localFusionWeight T b v (stateConfig Γ b.1 v y) : ℝ) : ℂ))
        (fun v y => Complex.ofReal_ne_zero.2 (localFusionWeight_pos T b v _).ne')
        (fun i => Γ.vert (L.entryPoint p i).1) c A v) y') y
    · simp
  · rw [Finset.prod_eq_one fun (i : Fin (L.visitCount p)) _ =>
      if_neg fun (h : Γ.vert (L.entryPoint p i).1 = v) =>
      hv (h ▸ PlaquetteCurves.vert_entryPoint_mem p i)]
    simp [hl, (localFusionWeight_pos T b v ℓ).ne']
  · simp

omit [Fintype E] [DecidableEq E] in
/-- **The weights of the visits of a curve.** -/
theorem prod_siteTensor_weighted (p : P) (c : Fin (L.visitCount p) → ℂ)
    (A : Fin (L.visitCount p) → Matrix (Σ a b c, T.V a b c) (Σ a b c, T.V a b c) ℂ)
    (κ' κ : (x : E ⊕ V) → T.SiteBasis Γ x) :
    ∏ v, L.siteTensor T b p (fun i => Matrix.of fun y' y => c i *
        ((localFusionWeight T b _ (stateConfig Γ b.1 (Γ.vert (L.entryPoint p i).1) y') : ℂ) /
          localFusionWeight T b _ (stateConfig Γ b.1 (Γ.vert (L.entryPoint p i).1) y)) * A i y' y)
        v (localConfig Γ b.1 κ' v) (localConfig Γ b.1 κ v) =
      (∏ i, c i) * ((fusionWeight T b κ' : ℂ) / fusionWeight T b κ) *
        ∏ v, L.siteTensor T b p A v (localConfig Γ b.1 κ' v) (localConfig Γ b.1 κ v) := by
  simp only [siteTensor_weighted, Finset.prod_mul_distrib, fusionWeight_eq_prod,
    Complex.ofReal_prod, Finset.prod_div_distrib]
  rw [Finset.prod_comm]
  simp

end LatticeConjectures.Modular
