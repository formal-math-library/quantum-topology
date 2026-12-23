import Canon.Lemmas.Jacobi.GaussianParts.Blocks
import Canon.Lemmas.Jacobi.GaussianParts.OpenClass
import Canon.Lemmas.Jacobi.GaussianParts.PairWeights

/-!
# The first stage of gluing

On diagrams with the barred and plain colours, the first stage pairs some legs with the weights
`-Q` and gives every leg that is left a variable by the rows of `U`. Followed by the pairing
with a matrix `A` it is the part, with a leg on every component after the first stage, of the
pairing with `Q + U A Uᵀ`.

## Main definitions and results

* `Jacobi.GaussianParts.firstStage`, `firstStageMap`: the first stage.
* `Jacobi.GaussianParts.glueThroughStruts_subst`: a linear substitution of the colours.
* `Jacobi.GaussianParts.strutPairing_firstStage`, `glueThroughStruts_two_stage`.
-/

noncomputable section

namespace Jacobi

namespace GaussianParts

open Diagram TangleSpace TangleDiagram Matrix

variable {k : Type*} [Field k] [CharZero k] {p q : ℕ}

omit [CharZero k] in
/-- The entry at a renamed pair is the entry for the renamed colours. -/
theorem symEntry_map {ι L M : Type*} (B : Matrix ι ι k) (col : M → ι) (g : L → M) (z : Sym2 L) :
    symEntry B col (Sym2.map g z) = symEntry B (fun l => col (g l)) z :=
  Sym2.ind (fun _ _ => rfl) z

omit [CharZero k] in
/-- The entry at a pair is additive in the matrix. -/
theorem symEntry_add {ι L : Type*} (A B : Matrix ι ι k) (col : L → ι) (z : Sym2 L) :
    symEntry (A + B) col z = symEntry A col z + symEntry B col z := by
  induction z using Sym2.ind with
  | _ a b =>
    simp only [symEntry, Sym2.lift_mk, Matrix.add_apply]
    ring

variable {L M : Type} [Fintype L] [DecidableEq L] [Fintype M] [DecidableEq M]

omit [CharZero k] in
/-- **Gluing through struts weighted by `U A Uᵀ`** is the sum over the colours of the legs,
substituted by the rows of `U`, of gluing through struts weighted by `A`. -/
theorem glueThroughStruts_subst (U : Matrix (Colour q) (Colour p) k)
    (A : Matrix (Colour p) (Colour p) k) (col : L → Colour q) (x : Space k L) :
    glueThroughStruts (U * A * Uᵀ) col x =
      ∑ b : L → Colour p, (∏ l, U (col l) (b l)) • glueThroughStruts A b x := by
  classical
  simp only [glueThroughStruts, LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.comp_apply]
  conv_rhs => enter [2, b]; rw [smul_comm]
  rw [← Finset.smul_sum (s := (Finset.univ : Finset (L → Colour p)))]
  congr 1
  simp only [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [← Finset.sum_smul]
  congr 1
  have hentry : ∀ i i' : Colour q,
      (U * A * Uᵀ) i i' = ∑ y : Colour p × Colour p, U i y.1 * U i' y.2 * A y.1 y.2 :=
    fun i i' => by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  simp only [hentry]
  rw [Fintype.prod_sum]
  let split : (L → Colour p) ≃ (Fin (Fintype.card L / 2) → Colour p × Colour p) :=
    { toFun := fun b j => (b (e (j, false)), b (e (j, true)))
      invFun := fun g l => cond (e.symm l).2 (g (e.symm l).1).2 (g (e.symm l).1).1
      left_inv := fun b => funext fun l => by
        obtain ⟨⟨j, c⟩, rfl⟩ := e.surjective l
        cases c <;> simp
      right_inv := fun g => funext fun j => by simp }
  refine (Fintype.sum_equiv split _ _ fun b => ?_).symm
  rw [← e.prod_comp fun l => U (col l) (b l), Fintype.prod_prod_type, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [Fintype.prod_bool]
  change _ = U _ (b (e (j, false))) * U _ (b (e (j, true))) *
    A (b (e (j, false))) (b (e (j, true)))
  ring

variable (Λ : Matrix (Colour p) (Colour p) k)

/-- The weights of the pairs of the first stage. -/
abbrev firstWeight {L : Type*} (col : L → Colour (p + p)) : Sym2 L → k :=
  symEntry (-firstMatrix Λ) col

/-- The matrix of the second stage on the barred and plain colours. -/
abbrev secondMatrix (A : Matrix (Colour p) (Colour p) k) :
    Matrix (Colour (p + p)) (Colour (p + p)) k :=
  substMatrix Λ * A * (substMatrix Λ)ᵀ

/-- The first stage on a graph whose legs have the barred and plain colours. -/
def firstStage (col : L → Colour (p + p)) : Space k L →ₗ[k] TangleSpace k (colourKinds p) :=
  ∑ m : LegPairs L, pairWeight (firstWeight Λ col) m.1 •
    ∑ b : {l : L // m.1 l = l} → Colour p, (∏ l, substMatrix Λ (col l.1) (b l)) •
      (openClass k b).comp (Space.contract k 0 m.1 m.2)

omit [CharZero k] in
/-- Renaming the legs does not change the first stage. -/
theorem firstStage_relabelLegs (g : L ≃ M) (col : L → Colour (p + p))
    (col' : M → Colour (p + p)) (hcol : ∀ l, col' (g l) = col l) (x : Space k L) :
    firstStage Λ col' (Space.relabelLegs k g x) = firstStage Λ col x := by
  simp only [firstStage, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply]
  let e : LegPairs L ≃ LegPairs M := (g.arrowCongr g).subtypeEquiv fun m => by
    refine ⟨fun h l => by simp [h], fun h l => ?_⟩
    simpa using h (g l)
  refine (Fintype.sum_equiv e _ _ fun m => ?_).symm
  have hm : ∀ l, (e m).1 (g l) = g (m.1 l) := fun l => by simp [e]
  rw [pairWeight_congr g (firstWeight Λ col) (firstWeight Λ col')
    (fun z => by rw [firstWeight, symEntry_map]; simp only [hcol]) m (e m) hm]
  congr 1
  let g' : {l : L // m.1 l = l} ≃ {l : M // (e m).1 l = l} :=
    g.subtypeEquiv fun l => by rw [hm, g.apply_eq_iff_eq]
  refine Fintype.sum_equiv (g'.arrowCongr (Equiv.refl _)) _ _ fun b => ?_
  have hb : ∀ l, (g'.arrowCongr (Equiv.refl _) b) (g' l) = b l := fun l => by simp
  rw [Space.contract_relabelLegs k 0 g m.2 (e m).2 hm, openClass_relabelLegs g' b _ hb,
    ← g'.prod_comp]
  congr 1
  refine Finset.prod_congr rfl fun l _ => ?_
  rw [hb]
  exact congrArg (fun c => substMatrix Λ c (b l)) (hcol l.1).symm

/-- The first stage on diagrams with the barred and plain colours. -/
def firstStageMap : TangleSpace k (colourKinds (p + p)) →ₗ[k] TangleSpace k (colourKinds p) :=
  TangleSpace.lift (fun D => firstStage Λ D.site (D.graph.cls k))
    (fun D E h => by
      obtain ⟨f, g, hG, hl⟩ := h
      have hgraph : E.graph = (D.graph.relabel f).relabelLegs g := by
        rw [hG, Diagram.relabelLegs, Diagram.relabel, Diagram.map_map]
        congr 1
        ext x
        rcases x with ⟨v, i⟩ | l <;> rfl
      rw [hgraph, ← Space.relabelLegs_cls, Diagram.cls_relabel]
      exact firstStage_relabelLegs Λ g D.site E.site (fun l => site_of_iso g hl l) _)
    (fun D v i j hij => by
      rw [← map_neg, ← Diagram.cls_swap_slots D.graph v hij]
      rfl)
    (fun D v w hD hvw => by
      rw [Diagram.cls_ihx D.graph hvw hD, map_add]
      rfl)
    (fun _ s _ _ _ _ _ hs _ => by
      rcases hs with hs | hs <;> exact absurd hs (by simp [colourKinds]))
    (fun _ s _ hs _ => absurd hs (by simp [colourKinds]))

omit [CharZero k] in
/-- The first stage map on a diagram is the first stage of its class. -/
theorem firstStageMap_of (D : TangleDiagram (Colour (p + p))) :
    firstStageMap Λ (of k _ D) = firstStage Λ D.site (D.graph.cls k) :=
  lift_of _ _ _ _ _ _ D

variable {V : Type} [Fintype V] [DecidableEq V] {G : Diagram V L}

open Classical in
/-- The pairing with `A` of the first stage of a graph. -/
theorem strutPairing_firstStage (A : Matrix (Colour p) (Colour p) k) (hG : G.LegsOnVertices)
    (col : L → Colour (p + p)) :
    strutPairing A (firstStage Λ col (G.cls k)) =
      ∑ m : LegPairs L, pairWeight (firstWeight Λ col) m.1 •
        if AllLinked (G.glue m.1 (G.glueValid_of_involutive m.2)) then
          glueThroughStruts (secondMatrix Λ A) (fun l : {l : L // m.1 l = l} => col l.1)
            (Space.contract k 0 m.1 m.2 (G.cls k))
        else 0 := by
  simp only [firstStage, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply, map_sum,
    map_smul]
  refine Finset.sum_congr rfl fun m _ => congrArg _ ?_
  simp only [Space.contract_cls_of_legsOnVertices hG m.2, strutPairing_openClass_cls]
  split_ifs with h
  · rw [glueThroughStruts_subst]
  · simp

omit [DecidableEq V] in
/-- **The pairing of two stages without the condition.** -/
theorem glueThroughStruts_two_stage (A : Matrix (Colour p) (Colour p) k) (hG : G.LegsOnVertices)
    (col : L → Colour (p + p)) :
    glueThroughStruts (firstMatrix Λ + secondMatrix Λ A) col (G.cls k) =
      ∑ m : LegPairs L, pairWeight (firstWeight Λ col) m.1 •
        glueThroughStruts (secondMatrix Λ A) (fun l : {l : L // m.1 l = l} => col l.1)
          (Space.contract k 0 m.1 m.2 (G.cls k)) := by
  classical
  simp only [glueThroughStruts_eq_sum]
  have h := sum_joinPairs (N := Space k Empty) (firstWeight Λ col)
    (symEntry (-secondMatrix Λ A) col) fun u => closeUp u (G.cls k)
  simp only [closeUp_joinPairs hG, symEntry_map, ← symEntry_add] at h
  rw [neg_add]
  exact h.symm

end GaussianParts

end Jacobi

end
