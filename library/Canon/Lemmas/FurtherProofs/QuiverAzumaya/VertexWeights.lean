import Canon.Lemmas.FurtherNotions.QuantumQuiver.StandardGrading
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.StandardAction
import Canon.Lemmas.FurtherProofs.QuiverAzumaya.VertexDatum

/-!
# Weights of an algebra with quantum groups at the vertices

Let the quantum groups of `GL_(d v)` at the vertices of a quiver act on an algebra that is generated
by the entries of matrices `M n`, with rows at the vertex `r n` and columns at `c n`, which all
vertices gauge.  The products of entries are weight vectors for the torus of all vertices, and the
divided powers at a vertex shift their weights by multiples of its simple roots.

## Main results

* `FurtherProofs.QuiverAzumaya.letterWeight`: the weight of an entry.
* `FurtherProofs.QuiverAzumaya.act_E_mem_weightPiece`, `act_F_mem_weightPiece`: the shifts.
* `FurtherProofs.QuiverAzumaya.act_K_weightPiece`: the torus.
-/

noncomputable section

open QuantumGroup QuantumGroup.QuiverFrobenius SourceTargetQuiver ReductiveDatum
open FurtherNotions.QuantumQuiver (weightPiece weightPiece_induction mem_weightPiece mul_mem_weightPiece
  one_mem_weightPiece act_mul_of_comul act_pow_of_smul vectorWeight vertexWeight_eq
  kronRep_kBinomial)

namespace FurtherProofs.QuiverAzumaya

section Words

variable {A κ Λ Λ' : Type*} [Ring A] [Algebra ℂ A] [AddCommGroup Λ] [AddCommGroup Λ'] {g : κ → A}
  {wt : κ → Λ}

/-- A product of weight `x` has the image of `x` as its weight for the images of the weights. -/
theorem map_mem_weightPiece (f : Λ →+ Λ') {x : Λ} {a : A} (ha : a ∈ weightPiece g wt x) :
    a ∈ weightPiece g (fun e => f (wt e)) (f x) := by
  refine Submodule.span_mono ?_ ha
  rintro _ ⟨l, rfl, rfl⟩
  exact ⟨l, by rw [map_list_sum, List.map_map]; rfl, rfl⟩

end Words

variable {Q : SourceTargetQuiver.{0, 0}} [DecidableEq Q.I₀] {d : Q.I₀ → ℕ}

omit [DecidableEq Q.I₀] in
variable (d) in
/-- The part of a weight at the vertex `v`. -/
def vertexPart (v : Q.I₀) : ((Σ v, Fin (d v)) → ℤ) →+ (Fin (d v) → ℤ) where
  toFun x i := x ⟨v, i⟩
  map_zero' := rfl
  map_add' _ _ := rfl

theorem vertexPart_single (v w : Q.I₀) (i : Fin (d w)) :
    vertexPart d v (Pi.single ⟨w, i⟩ 1) = vectorWeight v w i := by
  funext a
  change (Pi.single (⟨w, i⟩ : Σ v, Fin (d v)) (1 : ℤ) : _ → ℤ) ⟨v, a⟩ = _
  rw [vectorWeight]
  split_ifs with h
  · subst h
    simp [Pi.single_apply]
  · rw [Pi.single_eq_of_ne fun e => h (congrArg Sigma.fst e).symm]
    rfl

theorem vertexPart_vertexRoot (v : Q.I₀) (p : Fin (d v - 1)) :
    vertexPart d v (vertexRoot d ⟨v, p⟩) = (gl (d v)).root p := by
  rw [vertexRoot, map_sub, lowSlot, highSlot, vertexPart_single, vertexPart_single]
  simp [vectorWeight, gl, lowIdx, highIdx]

omit [DecidableEq Q.I₀] in
theorem slot_eq_lowSlot {v w : Q.I₀} {p : Fin (d v - 1)} (h : w = v) {i : Fin (d w)}
    (hi : (i : ℕ) = p) : (⟨w, i⟩ : Σ v, Fin (d v)) = lowSlot d ⟨v, p⟩ := by
  subst h
  exact congrArg (Sigma.mk w) (Fin.ext hi)

omit [DecidableEq Q.I₀] in
theorem slot_eq_highSlot {v w : Q.I₀} {p : Fin (d v - 1)} (h : w = v) {i : Fin (d w)}
    (hi : (i : ℕ) = p + 1) : (⟨w, i⟩ : Σ v, Fin (d v)) = highSlot d ⟨v, p⟩ := by
  subst h
  exact congrArg (Sigma.mk w) (Fin.ext hi)

variable {q : ℂˣ} {A : Type*} [Ring A] [Algebra ℂ A] {ι : Type*} {r c : ι → Q.I₀}
  (M : ∀ n, Matrix (Fin (d (r n))) (Fin (d (c n))) A)

/-- An entry of one of the matrices. -/
def letter (e : Σ n, Fin (d (r n)) × Fin (d (c n))) : A := M e.1 e.2.1 e.2.2

/-- The weight of an entry: that of its row less that of its column. -/
def letterWeight (e : Σ n, Fin (d (r n)) × Fin (d (c n))) : (Σ v, Fin (d v)) → ℤ :=
  Pi.single ⟨r e.1, e.2.1⟩ 1 - Pi.single ⟨c e.1, e.2.2⟩ 1

/-- The part at a vertex of the weight of an entry. -/
theorem vertexPart_letterWeight (v : Q.I₀) (e : Σ n, Fin (d (r n)) × Fin (d (c n))) :
    vertexPart d v (letterWeight e) =
      vectorWeight v (r e.1) e.2.1 - vectorWeight v (c e.1) e.2.2 := by
  rw [letterWeight, map_sub, vertexPart_single, vertexPart_single]

variable {M} {ρ : QuantumGlModuleAlgebra q d A}
  (hM : ∀ v n, IsActionGauged v (actionHom (ρ.atVertex v)) (M n))

include hM

theorem act_letter (v : Q.I₀) (h : VertexUq d q v) (e : Σ n, Fin (d (r n)) × Fin (d (c n))) :
    (ρ.atVertex v).act h (letter M e) = actSum v (M e.1) e.2.1 e.2.2 h :=
  (hM v e.1).apply e.2.1 e.2.2 h

/-- The `K_μ` multiply an entry by the value at its weight. -/
theorem act_K_letter (v : Q.I₀) (μ : (Fin (d v) → ℤ) →+ ℤ)
    (e : Σ n, Fin (d (r n)) × Fin (d (c n))) :
    (ρ.atVertex v).act (RestrictedUq.K _ ℂ q μ) (letter M e) =
      ((q ^ μ (vertexPart d v (letterWeight e)) : ℂˣ) : ℂ) • letter M e := by
  rw [act_letter hM, actSum_K, vertexPart_letterWeight, map_sub, vertexWeight_eq, vertexWeight_eq]
  rfl

/-- The binomial elements multiply an entry by the value at its weight. -/
theorem act_kBinomial_letter (v : Q.I₀) (p : Fin (d v - 1)) (t : ℕ)
    (e : Σ n, Fin (d (r n)) × Fin (d (c n))) :
    (ρ.atVertex v).act (RestrictedUq.kBinomial _ ℂ q p 0 t) (letter M e) =
      qBinomialInt (q ^ (gl (d v)).cartan.d p)
        ((gl (d v)).coroot p (vertexPart d v (letterWeight e))) t • letter M e := by
  rw [act_letter hM, actSum, kronRep_kBinomial, vertexPart_letterWeight,
    Fintype.sum_eq_single e.2]
  · rw [Matrix.diagonal_apply_eq]
    rfl
  · intro y hy
    rw [Matrix.diagonal_apply_ne _ hy, zero_smul]

omit hM in
theorem letter_mem_weightPiece {e : Σ n, Fin (d (r n)) × Fin (d (c n))}
    {x : (Σ v, Fin (d v)) → ℤ} (h : letterWeight e = x) :
    letter M e ∈ weightPiece (letter M) letterWeight x :=
  h ▸ mem_weightPiece e

/-- The divided powers of `E_p` shift the weight of an entry by the root. -/
theorem act_E_letter_mem (v : Q.I₀) (p : Fin (d v - 1)) (m : ℕ)
    (e : Σ n, Fin (d (r n)) × Fin (d (c n))) :
    (ρ.atVertex v).act (RestrictedUq.E _ ℂ q p m) (letter M e) ∈
      weightPiece (letter M) letterWeight (letterWeight e + m • vertexRoot d ⟨v, p⟩) := by
  obtain ⟨n, i, j⟩ := e
  match m with
  | 0 =>
    rw [RestrictedUq.E_zero, map_one, zero_smul, add_zero]
    exact mem_weightPiece _
  | 1 =>
    rw [act_letter hM, actSum_E_one, one_smul]
    refine add_mem ?_ ?_
    · split_ifs with h
      · refine Submodule.smul_mem _ _ (letter_mem_weightPiece (e := ⟨n, ⟨p, _⟩, j⟩) ?_)
        simp only [letterWeight, vertexRoot, slot_eq_lowSlot h.1 (i := ⟨p, _⟩) rfl,
          slot_eq_highSlot h.1 h.2]
        abel
      · exact zero_mem _
    · split_ifs with h
      · refine Submodule.smul_mem _ _ (letter_mem_weightPiece (e := ⟨n, i, ⟨p + 1, _⟩⟩) ?_)
        simp only [letterWeight, vertexRoot, slot_eq_highSlot h.1 (i := ⟨p + 1, _⟩) rfl,
          slot_eq_lowSlot h.1 h.2]
        abel
      · exact zero_mem _
  | 2 =>
    rw [act_letter hM, actSum_E_two, two_smul]
    split_ifs with h
    · refine Submodule.smul_mem _ _
        (letter_mem_weightPiece (e := ⟨n, ⟨p, _⟩, ⟨p + 1, _⟩⟩) ?_)
      simp only [letterWeight, vertexRoot, slot_eq_lowSlot h.1 (i := ⟨p, _⟩) rfl,
        slot_eq_highSlot h.1 h.2.2.1, slot_eq_highSlot h.2.1 (i := ⟨p + 1, _⟩) rfl,
        slot_eq_lowSlot h.2.1 h.2.2.2]
      abel
    · exact zero_mem _
  | m + 3 =>
    rw [act_letter hM, actSum_E_high]
    exact zero_mem _

/-- The divided powers of `F_p` shift the weight of an entry by the opposite of the root. -/
theorem act_F_letter_mem (v : Q.I₀) (p : Fin (d v - 1)) (m : ℕ)
    (e : Σ n, Fin (d (r n)) × Fin (d (c n))) :
    (ρ.atVertex v).act (RestrictedUq.F _ ℂ q p m) (letter M e) ∈
      weightPiece (letter M) letterWeight (letterWeight e + m • -vertexRoot d ⟨v, p⟩) := by
  obtain ⟨n, i, j⟩ := e
  match m with
  | 0 =>
    rw [RestrictedUq.F_zero, map_one, zero_smul, add_zero]
    exact mem_weightPiece _
  | 1 =>
    rw [act_letter hM, actSum_F_one, one_smul]
    refine add_mem ?_ ?_
    · split_ifs with h
      · refine letter_mem_weightPiece (e := ⟨n, ⟨p + 1, _⟩, j⟩) ?_
        simp only [letterWeight, vertexRoot, slot_eq_highSlot h.1 (i := ⟨p + 1, _⟩) rfl,
          slot_eq_lowSlot h.1 h.2]
        abel
      · exact zero_mem _
    · split_ifs with h
      · refine Submodule.smul_mem _ _ (letter_mem_weightPiece (e := ⟨n, i, ⟨p, _⟩⟩) ?_)
        simp only [letterWeight, vertexRoot, slot_eq_lowSlot h.1 (i := ⟨p, _⟩) rfl,
          slot_eq_highSlot h.1 h.2]
        abel
      · exact zero_mem _
  | 2 =>
    rw [act_letter hM, actSum_F_two, two_smul]
    split_ifs with h
    · refine Submodule.smul_mem _ _
        (letter_mem_weightPiece (e := ⟨n, ⟨p + 1, _⟩, ⟨p, _⟩⟩) ?_)
      simp only [letterWeight, vertexRoot, slot_eq_highSlot h.1 (i := ⟨p + 1, _⟩) rfl,
        slot_eq_lowSlot h.1 h.2.2.1, slot_eq_lowSlot h.2.1 (i := ⟨p, _⟩) rfl,
        slot_eq_highSlot h.2.1 h.2.2.2]
      abel
    · exact zero_mem _
  | m + 3 =>
    rw [act_letter hM, actSum_F_high]
    exact zero_mem _

/-- The `K_μ` multiply a product of weight `x` by the value at `x`. -/
theorem act_K_weightPiece (v : Q.I₀) (μ : (Fin (d v) → ℤ) →+ ℤ) {x : (Σ v, Fin (d v)) → ℤ} {a : A}
    (ha : a ∈ weightPiece (letter M) letterWeight x) :
    (ρ.atVertex v).act (RestrictedUq.K _ ℂ q μ) a = ((q ^ μ (vertexPart d v x) : ℂˣ) : ℂ) • a :=
  FurtherNotions.QuantumQuiver.act_K_weightPiece (act_K_letter hM v) μ
    (map_mem_weightPiece (vertexPart d v) ha)

/-- The divided powers of `E_p` shift the weight of a product by the root. -/
theorem act_E_mem_weightPiece (v : Q.I₀) (p : Fin (d v - 1)) (m : ℕ) {x : (Σ v, Fin (d v)) → ℤ}
    {a : A} (ha : a ∈ weightPiece (letter M) letterWeight x) :
    (ρ.atVertex v).act (RestrictedUq.E _ ℂ q p m) a ∈
      weightPiece (letter M) letterWeight (x + m • vertexRoot d ⟨v, p⟩) := by
  refine weightPiece_induction (p := fun x a => ∀ m,
    (ρ.atVertex v).act (RestrictedUq.E _ ℂ q p m) a ∈
      weightPiece (letter M) letterWeight (x + m • vertexRoot d ⟨v, p⟩))
    (fun x m => by rw [map_zero]; exact zero_mem _)
    (fun x a b ha hb m => by rw [map_add]; exact add_mem (ha m) (hb m))
    (fun x c a ha m => by rw [map_smul]; exact Submodule.smul_mem _ c (ha m)) (fun m => ?_)
    (fun e x a ha h m => ?_) ha m
  · rw [(ρ.atVertex v).act_one, RestrictedUq.counit_E]
    split_ifs with h
    · subst h
      simpa using one_mem_weightPiece
    · simp
  · rw [act_mul_of_comul (ρ.atVertex v) ((RestrictedUq.comul_E _ ℂ q p m).trans
      (Finset.sum_congr rfl fun s _ => TensorProduct.smul_tmul' _ _ _))]
    refine Submodule.sum_mem _ fun s hs => ?_
    have e1 : letterWeight e + x + m • vertexRoot d ⟨v, p⟩ =
        (letterWeight e + s • vertexRoot d ⟨v, p⟩) + (x + (m - s) • vertexRoot d ⟨v, p⟩) := by
      rw [add_add_add_comm, ← add_smul, Nat.add_sub_cancel' (Finset.mem_range_succ_iff.1 hs)]
    rw [e1, map_smul, LinearMap.smul_apply, smul_mul_assoc, map_mul, Module.End.mul_apply,
      act_pow_of_smul (act_K_weightPiece hM v _ (h _)), mul_smul_comm]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _
      (mul_mem_weightPiece (act_E_letter_mem hM v p s e) (h _)))

/-- The divided powers of `F_p` shift the weight of a product by the opposite of the root. -/
theorem act_F_mem_weightPiece (v : Q.I₀) (p : Fin (d v - 1)) (m : ℕ) {x : (Σ v, Fin (d v)) → ℤ}
    {a : A} (ha : a ∈ weightPiece (letter M) letterWeight x) :
    (ρ.atVertex v).act (RestrictedUq.F _ ℂ q p m) a ∈
      weightPiece (letter M) letterWeight (x + m • -vertexRoot d ⟨v, p⟩) := by
  refine weightPiece_induction (p := fun x a => ∀ m,
    (ρ.atVertex v).act (RestrictedUq.F _ ℂ q p m) a ∈
      weightPiece (letter M) letterWeight (x + m • -vertexRoot d ⟨v, p⟩))
    (fun x m => by rw [map_zero]; exact zero_mem _)
    (fun x a b ha hb m => by rw [map_add]; exact add_mem (ha m) (hb m))
    (fun x c a ha m => by rw [map_smul]; exact Submodule.smul_mem _ c (ha m)) (fun m => ?_)
    (fun e x a ha h m => ?_) ha m
  · rw [(ρ.atVertex v).act_one, RestrictedUq.counit_F]
    split_ifs with h
    · subst h
      simpa using one_mem_weightPiece
    · simp
  · rw [act_mul_of_comul (ρ.atVertex v) ((RestrictedUq.comul_F _ ℂ q p m).trans
      (Finset.sum_congr rfl fun s _ => TensorProduct.smul_tmul' _ _ _))]
    refine Submodule.sum_mem _ fun s hs => ?_
    have e1 : letterWeight e + x + m • -vertexRoot d ⟨v, p⟩ =
        (letterWeight e + s • -vertexRoot d ⟨v, p⟩) + (x + (m - s) • -vertexRoot d ⟨v, p⟩) := by
      rw [add_add_add_comm, ← add_smul, Nat.add_sub_cancel' (Finset.mem_range_succ_iff.1 hs)]
    rw [e1, map_smul, LinearMap.smul_apply, smul_mul_assoc, map_mul, Module.End.mul_apply,
      act_pow_of_smul (act_K_letter hM v _ e), map_smul, smul_mul_assoc]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _
      (mul_mem_weightPiece (act_F_letter_mem hM v p s e) (h _)))

end FurtherProofs.QuiverAzumaya
