import Canon.Lemmas.FloerLinks.Webster.CrossingValue
import Canon.Lemmas.FloerLinks.Webster.CupCapValue
import Canon.Lemmas.QuantumGroup.RestrictedCharacter

/-!
# The functionals of the triples on a tensor product of colours

On the tensor product of the modules of a list of ends the functional of groups of black strands
raises by the `E_i` and reads the coefficient of the highest weight vector of one end after the
other. On the vector of groups of black strands it satisfies the recursion of `crossingValue`.

## Main definitions

* `FloerLinks.Webster.rowVec`: the vector of groups of black strands.
* `FloerLinks.Webster.rowFun`: their functional.

## Main results

* `FloerLinks.Webster.apply_E_rowVec`: the recursion at a black strand.
* `FloerLinks.Webster.apply_applyF_top`: the recursion at a red strand.
* `FloerLinks.Webster.rowFun_eq_of_red`: the values of the functionals after a map of rows.
-/

universe u

open CategoryTheory MonoidalCategory

open scoped LaurentPolynomial TensorProduct

noncomputable section

namespace FloerLinks.Webster

open FoamCat.Webster KLR.CupCap QuantumGroup RibbonDiagramB

attribute [local instance high] instBEqOfDecidableEq

variable {I : Type u} [Fintype I] [DecidableEq I] {C : CartanDatum I} {hC : C.IsFiniteType}
  {hN : C.IsNormalized} {q : ℤ[T;T⁻¹]ˣ}

section Module

variable (X : LusztigRep (ReductiveDatum.simplyConnected C hC hN) ℤ[T;T⁻¹] q)

/-- The operator `E_i`. -/
abbrev raiseOne (i : I) : Module.End ℤ[T;T⁻¹] X.V :=
  X.ρ (RestrictedUq.E (ReductiveDatum.simplyConnected C hC hN).latticeDatum ℤ[T;T⁻¹] q i 1)

/-- The operator `F_i`. -/
abbrev lowerOne (i : I) : Module.End ℤ[T;T⁻¹] X.V :=
  X.ρ (RestrictedUq.F (ReductiveDatum.simplyConnected C hC hN).latticeDatum ℤ[T;T⁻¹] q i 1)

/-- The product of the `E_i` of a word, in its order. -/
def raiseWord (w : List I) : Module.End ℤ[T;T⁻¹] X.V :=
  (w.map (raiseOne X)).prod

omit [DecidableEq I] in
/-- The operators of a word with one more letter. -/
theorem raiseWord_concat (w : List I) (j : I) (v : X.V) :
    raiseWord X (w ++ [j]) v = raiseWord X w (raiseOne X j v) := by
  simp [raiseWord]

omit [DecidableEq I] in
/-- `F_i` lowers the weight by `α_i`. -/
theorem lowerOne_mem (L : ℕ → I → ℤ) (i : I) {x : I → ℤ} {v : X.V} (hv : v ∈ X.weight x) :
    lowerOne X i v ∈ X.weight (x + letterWeight C L (.inl i)) := by
  have h := X.F_mem i 1 x v hv
  rw [one_smul] at h
  exact sub_eq_add_neg x ((ReductiveDatum.simplyConnected C hC hN).root i) ▸ h

omit [DecidableEq I] in
/-- The operators `F` of a juxtaposition. -/
theorem applyF_append (v w : List I) (x : X.V) :
    applyF X (v ++ w) x = applyF X w (applyF X v x) :=
  List.foldl_append ..

/-- The product of the operators `F` of a word, as a linear map. -/
def lowerEnd : List I → Module.End ℤ[T;T⁻¹] X.V
  | [] => 1
  | i :: w => lowerEnd w * lowerOne X i

omit [DecidableEq I] in
/-- It is `applyF`. -/
theorem lowerEnd_apply : ∀ (w : List I) (x : X.V), lowerEnd X w x = applyF X w x
  | [], _ => rfl
  | i :: w, x => lowerEnd_apply w (lowerOne X i x)

omit [DecidableEq I] in
/-- The operators `F` of a word lower the weight. -/
theorem applyF_mem (L : ℕ → I → ℤ) : ∀ (w : List I) {x : I → ℤ} {v : X.V}, v ∈ X.weight x →
    applyF X w v ∈ X.weight (x + lettersWeight C L (w.map .inl))
  | [], x, v, hv => by simpa [applyF] using hv
  | i :: w, x, v, hv => by
    have h := applyF_mem L w (lowerOne_mem X L i hv)
    rw [List.map_cons, lettersWeight_cons, ← add_assoc]
    exact h

/-- `E_j F_i = F_i E_j + δ_ij [K_j; 0]` on a vector of a given weight. -/
theorem raiseOne_lowerOne (j i : I) {x : I → ℤ} {v : X.V} (hv : v ∈ X.weight x) :
    raiseOne X j (lowerOne X i v) = lowerOne X i (raiseOne X j v) +
      (if i = j then qBinomialInt (q ^ C.d j) (x j) 1 else 0) • v := by
  split_ifs with h
  · subst h
    have h1 := LinearMap.congr_fun (congrArg X.ρ (RestrictedUq.E_mul_F_sub
      (ReductiveDatum.simplyConnected C hC hN).latticeDatum ℤ[T;T⁻¹] q i)) v
    rw [map_sub, map_mul, map_mul, LinearMap.sub_apply, X.kBinomial_apply i 0 1 x v hv,
      add_zero] at h1
    exact sub_eq_iff_eq_add'.1 h1
  · have h1 := LinearMap.congr_fun (congrArg X.ρ (RestrictedUq.E_mul_F_comm
      (R := (ReductiveDatum.simplyConnected C hC hN).latticeDatum) (B := ℤ[T;T⁻¹]) (ζ := q)
      (i := j) (j := i) fun e => h e.symm)) v
    rw [map_mul, map_mul] at h1
    rw [zero_smul, add_zero]
    exact h1

/-- Moving `E_j` to the right of a word of `F_i` erases each letter `j` once. -/
theorem apply_E_applyF (L : ℕ → I → ℤ) (j : I) : ∀ (w : List I) {x : I → ℤ} {v : X.V},
    v ∈ X.weight x → ∀ (f : Module.Dual ℤ[T;T⁻¹] X.V) (g : List (I ⊕ ℕ) → ℤ[T;T⁻¹]),
    (∀ w', f (applyF X w' v) = g (w'.map .inl)) →
      f (raiseOne X j (applyF X w v)) =
        ((lowerTerms C L j x (w.map .inl)).map fun t =>
          qBinomialInt (q ^ C.d j) t.1 1 * g t.2).sum + f (applyF X w (raiseOne X j v))
  | [], x, v, _, f, g, _ => by simp [lowerTerms, applyF]
  | i :: w, x, v, hv, f, g, hfg => by
    have h := apply_E_applyF L j w (lowerOne_mem X L i hv) f (fun u => g (.inl i :: u))
      fun w' => hfg (i :: w')
    rw [raiseOne_lowerOne X j i hv] at h
    rw [← lowerEnd_apply X w (_ + _), map_add, map_smul, map_add, map_smul, lowerEnd_apply,
      lowerEnd_apply, hfg w, smul_eq_mul] at h
    refine h.trans ?_
    rw [List.map_cons, lowerTerms, List.map_append, List.sum_append, List.map_map]
    show _ = _ + _ + f (applyF X w (lowerOne X i (raiseOne X j v)))
    by_cases hij : i = j
    · simp [hij, Function.comp_def]
      ring
    · simp [hij, Function.comp_def]

end Module

variable {w : List I} (col : Colouring C hC hN q w)

/-- The row of a list of ends, listed from the right. -/
abbrev endRow (K : List ((I → ℕ) × Bool)) :
    FreeLusztigRep (ReductiveDatum.simplyConnected C hC hN) ℤ[T;T⁻¹] q :=
  RibbonDiagramB.obj (listRow (K.map (signed col.obj)))

/-- The module of an end. -/
abbrev endObj (a : (I → ℕ) × Bool) :
    FreeLusztigRep (ReductiveDatum.simplyConnected C hC hN) ℤ[T;T⁻¹] q :=
  RibbonDiagramB.signedObj (signed col.obj a)

/-- The rebracketing that puts an end on the right of a row. -/
def endCons (a : (I → ℕ) × Bool) (K : List ((I → ℕ) × Bool)) :
    endObj col a ⊗ endRow col K ⟶ endRow col (a :: K) :=
  rowJoin [signed col.obj a] (K.map (signed col.obj))

/-- The rebracketing that takes the end on the right off a row. -/
def endUncons (a : (I → ℕ) × Bool) (K : List ((I → ℕ) × Bool)) :
    endRow col (a :: K) ⟶ endObj col a ⊗ endRow col K :=
  rowSplit [signed col.obj a] (K.map (signed col.obj))

omit [DecidableEq I] in
/-- The two rebracketings are inverse. -/
theorem endUncons_endCons (a : (I → ℕ) × Bool) (K : List ((I → ℕ) × Bool))
    (y : (endObj col a ⊗ endRow col K).obj.V) :
    (endUncons col a K).hom.1 ((endCons col a K).hom.1 y) = y :=
  congrArg (fun φ => φ.hom.1 y) (rowJoin_comp_rowSplit [signed col.obj a] (K.map (signed col.obj)))

/-- The weight of an end. -/
def endWeight (a : (I → ℕ) × Bool) : I → ℤ :=
  fun i => ((if a.2 then a.1 else dualWeight C w a.1) i : ℤ)

/-- The vector of groups of black strands, each behind its end. -/
def rowVec : (K : List ((I → ℕ) × Bool)) → List (List I) → (endRow col K).obj.V
  | [], _ => (1 : ℤ[T;T⁻¹])
  | a :: K, B => applyF (endRow col (a :: K)).obj (B.headD [])
      ((endCons col a K).hom.1 (col.signedVec a ⊗ₜ[ℤ[T;T⁻¹]] rowVec K B.tail))

/-- The coefficient of the highest weight vector in the first factor. -/
def topPart {a : (I → ℕ) × Bool} {Y : FreeLusztigRep (ReductiveDatum.simplyConnected C hC hN) ℤ[T;T⁻¹] q}
    (ε : Module.Dual ℤ[T;T⁻¹] (endObj col a).obj.V) :
    (endObj col a ⊗ Y).obj.V →ₗ[ℤ[T;T⁻¹]] Y.obj.V :=
  (TensorProduct.lid ℤ[T;T⁻¹] Y.obj.V).toLinearMap ∘ₗ ε.rTensor Y.obj.V

omit [DecidableEq I] in
/-- The coefficient of a pure tensor. -/
theorem topPart_tmul {a : (I → ℕ) × Bool}
    {Y : FreeLusztigRep (ReductiveDatum.simplyConnected C hC hN) ℤ[T;T⁻¹] q}
    (ε : Module.Dual ℤ[T;T⁻¹] (endObj col a).obj.V) (x : (endObj col a).obj.V) (y : Y.obj.V) :
    topPart col ε (x ⊗ₜ[ℤ[T;T⁻¹]] y) = ε x • y :=
  rfl

variable (ε : ∀ a, Module.Dual ℤ[T;T⁻¹] (endObj col a).obj.V)

/-- The functional of groups of black strands, each behind its end. -/
def rowFun : (K : List ((I → ℕ) × Bool)) → List (List I) →
    Module.Dual ℤ[T;T⁻¹] (endRow col K).obj.V
  | [], _ => (LinearMap.id : ℤ[T;T⁻¹] →ₗ[ℤ[T;T⁻¹]] ℤ[T;T⁻¹])
  | a :: K, B => (rowFun K B.tail) ∘ₗ topPart col (ε a) ∘ₗ (endUncons col a K).hom.1 ∘ₗ
      raiseWord (endRow col (a :: K)).obj (B.headD [])

omit [DecidableEq I] in
/-- The functional with one more black strand on the right. -/
theorem rowFun_concat (a : (I → ℕ) × Bool) (K : List ((I → ℕ) × Bool)) (w' : List I)
    (B : List (List I)) (j : I) (v : (endRow col (a :: K)).obj.V) :
    rowFun col ε (a :: K) ((w' ++ [j]) :: B) v =
      rowFun col ε (a :: K) (w' :: B) (raiseOne (endRow col (a :: K)).obj j v) := by
  simp [rowFun, raiseWord_concat]

omit [DecidableEq I] in
/-- `F_i` on a tensor product of two objects. -/
theorem lowerOne_tmul (X Y : FreeLusztigRep (ReductiveDatum.simplyConnected C hC hN) ℤ[T;T⁻¹] q)
    (i : I) {a : I → ℤ} {x : X.obj.V} (hx : x ∈ X.obj.weight a) (y : Y.obj.V) :
    lowerOne (X ⊗ Y).obj i (x ⊗ₜ[ℤ[T;T⁻¹]] y) = lowerOne X.obj i x ⊗ₜ[ℤ[T;T⁻¹]] y +
      (((q ^ C.d i) ^ a i)⁻¹ : ℤ[T;T⁻¹]ˣ).1 • (x ⊗ₜ[ℤ[T;T⁻¹]] lowerOne Y.obj i y) := by
  have h := LinearMap.congr_fun (RestrictedUq.tensorRep_F
    (ReductiveDatum.simplyConnected C hC hN).isFiniteType X.obj.ρ Y.obj.ρ i 1)
    (x ⊗ₜ[ℤ[T;T⁻¹]] y)
  refine h.trans ?_
  rw [Finset.sum_range_succ, Finset.sum_range_one]
  simp only [LinearMap.add_apply, Nat.sub_zero, Nat.sub_self, mul_zero, pow_zero, pow_one, one_smul, one_mul, mul_one, RestrictedUq.F_zero, map_one,
    TensorProduct.map_tmul, Module.End.one_apply]
  rw [X.obj.K_apply _ a x hx, LusztigRep.zpow_neg_latticeDatum_root, TensorProduct.smul_tmul',
    add_comm]
  rfl

omit [DecidableEq I] in
/-- `E_j` on a tensor product with a vector that it kills in the first factor. -/
theorem raiseOne_tmul (X Y : FreeLusztigRep (ReductiveDatum.simplyConnected C hC hN) ℤ[T;T⁻¹] q)
    (j : I) {x : X.obj.V} (hx : raiseOne X.obj j x = 0) (y : Y.obj.V) :
    raiseOne (X ⊗ Y).obj j (x ⊗ₜ[ℤ[T;T⁻¹]] y) = x ⊗ₜ[ℤ[T;T⁻¹]] raiseOne Y.obj j y := by
  have h := LinearMap.congr_fun (RestrictedUq.tensorRep_E
    (ReductiveDatum.simplyConnected C hC hN).isFiniteType X.obj.ρ Y.obj.ρ j 1)
    (x ⊗ₜ[ℤ[T;T⁻¹]] y)
  refine h.trans ?_
  rw [Finset.sum_range_succ, Finset.sum_range_one]
  simp only [LinearMap.add_apply, Nat.sub_zero, Nat.sub_self, mul_zero, pow_zero, pow_one, one_smul, one_mul, mul_one, RestrictedUq.E_zero, map_one,
    TensorProduct.map_tmul, Module.End.one_apply]
  rw [hx, TensorProduct.zero_tmul, add_zero]

omit [DecidableEq I] in
/-- A morphism commutes with the action. -/
theorem hom_rho_apply {X Y : FreeLusztigRep (ReductiveDatum.simplyConnected C hC hN) ℤ[T;T⁻¹] q}
    (f : X ⟶ Y) (u : RestrictedUq (ReductiveDatum.simplyConnected C hC hN).latticeDatum
      ℤ[T;T⁻¹] q) (v : X.obj.V) :
    f.hom.1 (X.obj.ρ u v) = Y.obj.ρ u (f.hom.1 v) :=
  LinearMap.congr_fun (f.hom.2.1 u) v

omit [DecidableEq I] in
/-- A morphism commutes with the operators `F` of a word. -/
theorem hom_applyF {X Y : FreeLusztigRep (ReductiveDatum.simplyConnected C hC hN) ℤ[T;T⁻¹] q}
    (f : X ⟶ Y) : ∀ (u : List I) (v : X.obj.V),
    f.hom.1 (applyF X.obj u v) = applyF Y.obj u (f.hom.1 v)
  | [], _ => rfl
  | _ :: u, v => (hom_applyF f u _).trans (congrArg (applyF Y.obj u) (hom_rho_apply f _ v))

variable (hvec : ∀ a, col.signedVec a ∈ (endObj col a).obj.weight (endWeight a (C := C) (w := w)))
  (hE : ∀ a j, raiseOne (endObj col a).obj j (col.signedVec a) = 0)
  (L : ℕ → I → ℤ)

include hvec

omit [DecidableEq I] in
/-- The weight of the vector of groups. -/
theorem rowVec_mem : ∀ {K : List ((I → ℕ) × Bool)} {ns : List ℕ},
    List.Forall₂ (fun m a => L m = endWeight a (C := C) (w := w)) ns K → ∀ B : List (List I),
    rowVec col K B ∈ (endRow col K).obj.weight (lettersWeight C L (groupWord ns B))
  | [], _, .nil, B => (singleDegree_self ℤ[T;T⁻¹] ℤ[T;T⁻¹] (0 : I → ℤ)).ge Submodule.mem_top
  | a :: K, _, .cons (a := m) (l₁ := ns) hm hns, B => by
    have h0 := (endCons col a K).hom.2.2 _ _
      (Submodule.tmul_mem_tensorGrading (hvec a) (rowVec_mem hns B.tail))
    have h1 := applyF_mem (endRow col (a :: K)).obj L (B.headD []) h0
    rw [groupWord, lettersWeight_append, lettersWeight_cons, ← add_assoc,
      add_comm (lettersWeight C L (groupWord ns B.tail)), letterWeight, hm]
    exact h1

include hE

/-- **The recursion at a black strand**: `E_j` erases each letter `j` once. -/
theorem apply_E_rowVec (j : I) : ∀ {K : List ((I → ℕ) × Bool)} {ns : List ℕ},
    List.Forall₂ (fun m a => L m = endWeight a (C := C) (w := w)) ns K → ∀ (B : List (List I))
    (f : Module.Dual ℤ[T;T⁻¹] (endRow col K).obj.V) (g : List (I ⊕ ℕ) → ℤ[T;T⁻¹]),
    (∀ B', f (rowVec col K B') = g (groupWord ns B')) →
      f (raiseOne (endRow col K).obj j (rowVec col K B)) =
        ((lowerTerms C L j 0 (groupWord ns B)).map fun t =>
          qBinomialInt (q ^ C.d j) t.1 1 * g t.2).sum
  | [], _, .nil, B, f, g, _ => by
    rw [show raiseOne (endRow col []).obj j (rowVec col [] B) = 0 from
      (LinearMap.congr_fun (RestrictedUq.trivialRep_E
        (ReductiveDatum.simplyConnected C hC hN).latticeDatum ℤ[T;T⁻¹] q j 1) _).trans
          (by rw [if_neg one_ne_zero]; rfl), map_zero]
    simp [groupWord, lowerTerms]
  | a :: K, _, .cons (a := m) (l₁ := ns) hm hns, B, f, g, hfg => by
    set u := B.headD []
    have hy := rowVec_mem col hvec L hns B.tail
    have hz := (endCons col a K).hom.2.2 _ _ (Submodule.tmul_mem_tensorGrading (hvec a) hy)
    rw [rowVec, apply_E_applyF _ L j u hz f (fun t => g (groupWord ns B.tail ++ .inr m :: t))
      fun w' => hfg (w' :: B.tail), show raiseOne (endRow col (a :: K)).obj j
          ((endCons col a K).hom.1 (col.signedVec a ⊗ₜ[ℤ[T;T⁻¹]] rowVec col K B.tail)) =
        (endCons col a K).hom.1 (col.signedVec a ⊗ₜ[ℤ[T;T⁻¹]]
          raiseOne (endRow col K).obj j (rowVec col K B.tail)) by
        rw [← raiseOne_tmul _ _ j (hE a j)]
        exact (hom_rho_apply _ _ _).symm]
    let f' : Module.Dual ℤ[T;T⁻¹] (endRow col K).obj.V :=
      f ∘ₗ lowerEnd (endRow col (a :: K)).obj u ∘ₗ (endCons col a K).hom.1 ∘ₗ
        TensorProduct.mk ℤ[T;T⁻¹] (endObj col a).obj.V (endRow col K).obj.V (col.signedVec a)
    rw [show f (applyF (endRow col (a :: K)).obj u ((endCons col a K).hom.1
        (col.signedVec a ⊗ₜ[ℤ[T;T⁻¹]] raiseOne (endRow col K).obj j (rowVec col K B.tail)))) =
      f' (raiseOne (endRow col K).obj j (rowVec col K B.tail)) from
        (congrArg f (lowerEnd_apply _ u _)).symm,
      apply_E_rowVec j hns B.tail f' (fun t : List (I ⊕ ℕ) => g (t ++ .inr m :: u.map Sum.inl))
        fun B' => (congrArg f (lowerEnd_apply _ u _)).trans (hfg (u :: B')),
      groupWord, lowerTerms_append, zero_add, lowerTerms,
      if_neg (by simp), List.nil_append]
    simp only [List.map_map, List.map_append, List.sum_append, Function.comp_def]
    rw [add_comm (lettersWeight C L (groupWord ns B.tail)), letterWeight, hm, add_comm]

variable (z : ℤ[T;T⁻¹]ˣ) (D : ℤ) {M : Type*} [AddCommGroup M] [Module ℤ[T;T⁻¹] M]

omit [DecidableEq I] hvec hE in
/-- A map that vanishes below the highest weight of the first factor vanishes after `F_i`. -/
theorem apply_applyF_below {a : (I → ℕ) × Bool}
    {Y : FreeLusztigRep (ReductiveDatum.simplyConnected C hC hN) ℤ[T;T⁻¹] q}
    (G : (endObj col a ⊗ Y).obj.V →ₗ[ℤ[T;T⁻¹]] M)
    (hzero : ∀ b : List I, b ≠ [] → ∀ x ∈ (endObj col a).obj.weight
      (endWeight a (C := C) (w := w) + lettersWeight C L (b.map .inl)), ∀ y : Y.obj.V,
        G (x ⊗ₜ[ℤ[T;T⁻¹]] y) = 0) :
    ∀ (u b : List I), b ≠ [] → ∀ {x : (endObj col a).obj.V}, x ∈ (endObj col a).obj.weight
      (endWeight a (C := C) (w := w) + lettersWeight C L (b.map .inl)) → ∀ y : Y.obj.V,
      G (applyF (endObj col a ⊗ Y).obj u (x ⊗ₜ[ℤ[T;T⁻¹]] y)) = 0
  | [], b, hb, x, hx, y => hzero b hb x hx y
  | i :: u, b, hb, x, hx, y => by
    have hx' := lowerOne_mem (endObj col a).obj L i hx
    rw [add_assoc, add_comm (lettersWeight C L _), ← lettersWeight_cons, ← List.map_cons] at hx'
    have h : applyF (endObj col a ⊗ Y).obj (i :: u) (x ⊗ₜ[ℤ[T;T⁻¹]] y) =
        lowerEnd (endObj col a ⊗ Y).obj u (lowerOne (endObj col a ⊗ Y).obj i
          (x ⊗ₜ[ℤ[T;T⁻¹]] y)) := (lowerEnd_apply _ u _).symm
    let g : (endObj col a).obj.V ⊗[ℤ[T;T⁻¹]] Y.obj.V →ₗ[ℤ[T;T⁻¹]] M :=
      G ∘ₗ lowerEnd (endObj col a ⊗ Y).obj u
    have hg : ∀ v y', g (v ⊗ₜ[ℤ[T;T⁻¹]] y') =
        G (applyF (endObj col a ⊗ Y).obj u (v ⊗ₜ[ℤ[T;T⁻¹]] y')) := fun _ _ =>
      congrArg G (lowerEnd_apply _ u _)
    rw [h, lowerOne_tmul _ _ i hx]
    refine (g.map_add _ _).trans ?_
    rw [map_smul, hg, hg, apply_applyF_below G hzero u (i :: b) (by simp) hx' y,
      apply_applyF_below G hzero u b hb hx (lowerOne Y.obj i y), smul_zero, zero_add]

variable (hz : z ^ D = q)

include hz

omit [DecidableEq I] hE in
/-- **The recursion at a red strand**: a map that sees only the highest weight vector of the
first factor commutes with the `F_i` up to a power of the root of `q`. -/
theorem apply_applyF_top {a : (I → ℕ) × Bool} {m : ℕ} (hm : L m = endWeight a (C := C) (w := w))
    {Y : FreeLusztigRep (ReductiveDatum.simplyConnected C hC hN) ℤ[T;T⁻¹] q}
    (G : (endObj col a ⊗ Y).obj.V →ₗ[ℤ[T;T⁻¹]] M) (H : Y.obj.V →ₗ[ℤ[T;T⁻¹]] M)
    (htop : ∀ y : Y.obj.V, G (col.signedVec a ⊗ₜ[ℤ[T;T⁻¹]] y) = H y)
    (hzero : ∀ b : List I, b ≠ [] → ∀ x ∈ (endObj col a).obj.weight
      (endWeight a (C := C) (w := w) + lettersWeight C L (b.map .inl)), ∀ y : Y.obj.V,
        G (x ⊗ₜ[ℤ[T;T⁻¹]] y) = 0) :
    ∀ (u : List I) (y : Y.obj.V),
      G (applyF (endObj col a ⊗ Y).obj u (col.signedVec a ⊗ₜ[ℤ[T;T⁻¹]] y)) =
        (z ^ redLetterExponent C L D m (u.map .inl) : ℤ[T;T⁻¹]ˣ).1 • H (applyF Y.obj u y)
  | [], y => by
    refine (htop y).trans ?_
    simp [redLetterExponent, applyF]
  | i :: u, y => by
    have hx' := lowerOne_mem (endObj col a).obj L i (hvec a)
    have h : applyF (endObj col a ⊗ Y).obj (i :: u) (col.signedVec a ⊗ₜ[ℤ[T;T⁻¹]] y) =
        lowerEnd (endObj col a ⊗ Y).obj u (lowerOne (endObj col a ⊗ Y).obj i
          (col.signedVec a ⊗ₜ[ℤ[T;T⁻¹]] y)) := (lowerEnd_apply _ u _).symm
    let g : (endObj col a).obj.V ⊗[ℤ[T;T⁻¹]] Y.obj.V →ₗ[ℤ[T;T⁻¹]] M :=
      G ∘ₗ lowerEnd (endObj col a ⊗ Y).obj u
    have hg : ∀ v y', g (v ⊗ₜ[ℤ[T;T⁻¹]] y') =
        G (applyF (endObj col a ⊗ Y).obj u (v ⊗ₜ[ℤ[T;T⁻¹]] y')) := fun _ _ =>
      congrArg G (lowerEnd_apply _ u _)
    rw [h, lowerOne_tmul _ _ i (hvec a)]
    refine (g.map_add _ _).trans ?_
    rw [map_smul, hg, hg,
      apply_applyF_below col L G hzero u [i] (by simp) (by simpa using hx') y,
      apply_applyF_top hm G H htop hzero u, zero_add, smul_smul, ← Units.val_mul]
    refine congrArg₂ (· • ·) (congrArg Units.val ?_) rfl
    rw [← hz, ← hm, ← zpow_natCast, ← zpow_mul, ← zpow_mul, ← zpow_neg, ← zpow_add]
    simp [redLetterExponent]
    ring_nf

omit [DecidableEq I] hvec hE hz in
/-- The functional of groups with no black strand on the right. -/
theorem rowFun_nil_cons (a : (I → ℕ) × Bool) (K : List ((I → ℕ) × Bool)) (B : List (List I))
    (v : (endRow col (a :: K)).obj.V) :
    rowFun col ε (a :: K) ([] :: B) v =
      rowFun col ε K B (topPart col (ε a) ((endUncons col a K).hom.1 v)) :=
  rfl

/-- **The values of the functionals after a map of rows** satisfy the recursion, if they do so at
the last red strand. -/
theorem rowFun_eq_of_red {a : (I → ℕ) × Bool} {K K₀ : List ((I → ℕ) × Bool)} {ns : List ℕ}
    (hns : List.Forall₂ (fun m a => L m = endWeight a (C := C) (w := w)) ns K₀) (m : ℕ)
    (ms : List ℕ) (f : endRow col K₀ ⟶ endRow col (a :: K)) (c : ℤ[T;T⁻¹])
    (red : ∀ B B₀, rowFun col ε (a :: K) ([] :: B) (f.hom.1 (rowVec col K₀ B₀)) =
      c * crossingValue C L z D (groupWord (m :: ms) ([] :: B)).reverse (groupWord ns B₀)) :
    ∀ B B₀, rowFun col ε (a :: K) B (f.hom.1 (rowVec col K₀ B₀)) =
      c * crossingValue C L z D (groupWord (m :: ms) B).reverse (groupWord ns B₀)
  | [], B₀ => red [] B₀
  | u :: B, B₀ => by
    induction u using List.reverseRecOn generalizing B₀ with
    | nil => exact red B B₀
    | append_singleton u j ih =>
      rw [rowFun_concat, ← hom_rho_apply]
      refine (apply_E_rowVec col hvec hE L j hns B₀
        (rowFun col ε (a :: K) (u :: B) ∘ₗ f.hom.1)
        (fun t => c * crossingValue C L z D (groupWord (m :: ms) (u :: B)).reverse t) ih).trans ?_
      rw [groupWord_cons, groupWord_cons, List.map_append, List.map_singleton,
        ← List.cons_append, ← List.append_assoc, List.reverse_concat, crossingValue,
        ← List.sum_map_mul_left, hz]
      simp only [mul_left_comm c]

end FloerLinks.Webster
