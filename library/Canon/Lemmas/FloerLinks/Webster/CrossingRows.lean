import Canon.Lemmas.FloerLinks.Webster.CrossingFunctional

/-!
# The values of the functionals after a crossing

The functional of one word on the vector of another has the value of the recursion. The same
holds after a map that exchanges two neighbouring ends and multiplies a highest weight vector in
the first of them by a power of the root of `q` given by the two weights, as a crossing does, up
to the power of the two highest weights.

## Main results

* `FloerLinks.Webster.hasCrossingValues_id`: the values on the vectors of a row.
* `FloerLinks.Webster.hasCrossingValues_cons`: ends on the right of a map.
* `FloerLinks.Webster.hasCrossingValues_swap`: the values after an exchange of two ends.
-/

universe u

open CategoryTheory MonoidalCategory

open scoped LaurentPolynomial TensorProduct

noncomputable section

namespace FloerLinks.Webster

open FoamCat.Webster KLR.CupCap QuantumGroup RibbonDiagramB

attribute [local instance high] instBEqOfDecidableEq

variable {I : Type u} [Fintype I] [DecidableEq I] {C : CartanDatum I} {hC : C.IsFiniteType}
  {hN : C.IsNormalized} {q : ℤ[T;T⁻¹]ˣ} {w : List I} (col : Colouring C hC hN q w)
  (ε : ∀ a, Module.Dual ℤ[T;T⁻¹] (endObj col a).obj.V) (L : ℕ → I → ℤ)
  (z : ℤ[T;T⁻¹]ˣ) (D : ℤ)

/-- The functionals after a map of rows have the values of the recursion, times a scalar. -/
abbrev HasCrossingValues {K₀ K : List ((I → ℕ) × Bool)} (f : endRow col K₀ ⟶ endRow col K)
    (c : ℤ[T;T⁻¹]) (ms ns : List ℕ) : Prop :=
  ∀ B B₀, rowFun col ε K B (f.hom.1 (rowVec col K₀ B₀)) =
    c * crossingValue C L z D (groupWord ms B).reverse (groupWord ns B₀)

/-- The highest weight vectors are killed by the `E_i` and have their weights, and the functionals
are their coefficients. -/
structure IsTopFunctional : Prop where
  mem : ∀ a, col.signedVec a ∈ (endObj col a).obj.weight (endWeight a (C := C) (w := w))
  raise : ∀ a j, raiseOne (endObj col a).obj j (col.signedVec a) = 0
  one : ∀ a, ε a (col.signedVec a) = 1
  below : ∀ a (b : List I), b ≠ [] → ∀ x ∈ (endObj col a).obj.weight
    (endWeight a (C := C) (w := w) + lettersWeight C L (b.map .inl)), ε a x = 0

omit [DecidableEq I] in
/-- The operators `F` applied to a vector of groups act as more black strands on the right. -/
theorem apply_applyF_rowVec : ∀ {K : List ((I → ℕ) × Bool)} {ns : List ℕ},
    ns.length = K.length → ∀ (B : List (List I)) (u : List I)
    (f : Module.Dual ℤ[T;T⁻¹] (endRow col K).obj.V) (g : List (I ⊕ ℕ) → ℤ[T;T⁻¹]),
    (∀ B', f (rowVec col K B') = g (groupWord ns B')) → (∀ i v, g (.inl i :: v) = 0) →
      f (applyF (endRow col K).obj u (rowVec col K B)) = g (groupWord ns B ++ u.map .inl)
  | [], [], _, B, u, f, g, hfg, hg => by
    cases u with
    | nil => simpa [applyF, groupWord] using hfg B
    | cons i u =>
      have h0 : lowerOne (endRow col []).obj i (rowVec col [] B) = 0 :=
        (LinearMap.congr_fun (RestrictedUq.trivialRep_F
          (ReductiveDatum.simplyConnected C hC hN).latticeDatum ℤ[T;T⁻¹] q i 1) _).trans
            (by rw [if_neg one_ne_zero]; rfl)
      rw [show applyF (endRow col []).obj (i :: u) (rowVec col [] B) =
        applyF (endRow col []).obj u (lowerOne (endRow col []).obj i (rowVec col [] B)) from rfl,
        h0, ← lowerEnd_apply, map_zero, map_zero]
      exact (hg i _).symm
  | a :: K, m :: ns, _, B, u, f, g, hfg, _ => by
    have h := hfg ((B.headD [] ++ u) :: B.tail)
    rw [rowVec, List.headD_cons, List.tail_cons, applyF_append] at h
    rw [rowVec]
    refine h.trans ?_
    simp [groupWord, List.map_append]

variable {col ε L z D} (hε : IsTopFunctional col ε L) (hz : z ^ D = q)

omit [DecidableEq I] in
/-- The identity of the empty row has the values of the recursion. -/
theorem hasCrossingValues_nil [DecidableEq I] :
    HasCrossingValues col ε L z D (𝟙 (endRow col [])) 1 [] [] := fun B B₀ => by
  rw [one_mul]
  rfl

include hε hz

/-- **An end on the right**: a map beside an end has the values of the recursion if the map
has them. -/
theorem hasCrossingValues_cons {K₀ K : List ((I → ℕ) × Bool)} {ns ms : List ℕ}
    (hns : List.Forall₂ (fun m a => L m = endWeight a (C := C) (w := w)) ns K₀)
    {f' : endRow col K₀ ⟶ endRow col K} {c : ℤ[T;T⁻¹]}
    (h : HasCrossingValues col ε L z D f' c ms ns) {a : (I → ℕ) × Bool} {m : ℕ}
    (hm : L m = endWeight a (C := C) (w := w)) (hnm : m ∉ ns)
    (f : endRow col (a :: K₀) ⟶ endRow col (a :: K))
    (hf : ∀ x y, f.hom.1 ((endCons col a K₀).hom.1 (x ⊗ₜ[ℤ[T;T⁻¹]] y)) =
      (endCons col a K).hom.1 (x ⊗ₜ[ℤ[T;T⁻¹]] f'.hom.1 y)) :
    HasCrossingValues col ε L z D f c (m :: ms) (m :: ns) := by
  refine rowFun_eq_of_red col ε hε.mem hε.raise L z D hz (List.Forall₂.cons hm hns) m ms f c
    fun B B₀ => ?_
  set u := B₀.headD []
  rw [rowFun_nil_cons, rowVec, hom_applyF, hf, hom_applyF]
  erw [endUncons_endCons]
  rw [apply_applyF_top col hε.mem L z D hz hm (topPart col (ε a)) LinearMap.id
      (fun y => (congrArg (· • y) (hε.one a)).trans (one_smul _ y))
      (fun b hb x hx y => (congrArg (· • y) (hε.below a b hb x hx)).trans (zero_smul _ y)),
    LinearMap.id_apply, map_smul, ← hom_applyF, smul_eq_mul]
  rw [show rowFun col ε K B (f'.hom.1 (applyF (endRow col K₀).obj u (rowVec col K₀ B₀.tail))) = _
      from apply_applyF_rowVec col hns.length_eq B₀.tail u (rowFun col ε K B ∘ₗ f'.hom.1)
      (fun t => c * crossingValue C L z D (groupWord ms B).reverse t) (h B)
      (fun i v => by rw [crossingValue_inl_cons, mul_zero]),
    groupWord_cons, groupWord, List.map_nil, List.reverse_concat,
    crossingValue_inr_cons C L z D _ fun hh => hnm (inr_mem_groupWord.1 hh)]
  exact mul_left_comm _ _ _

/-- **Two exchanged ends**: a map that exchanges the two ends on the right, with the power of the
root of `q` of the two weights, has the values of the recursion up to the power of the two
highest weights. -/
theorem hasCrossingValues_swap {a b : (I → ℕ) × Bool} {K : List ((I → ℕ) × Bool)} {na nb : ℕ}
    {ns : List ℕ} (hns : List.Forall₂ (fun m a => L m = endWeight a (C := C) (w := w)) ns K)
    (ha : L na = endWeight a (C := C) (w := w)) (hb : L nb = endWeight b (C := C) (w := w))
    (hne : na ∉ ns) (e : (I → ℤ) → ℤ)
    (h : HasCrossingValues col ε L z D (𝟙 (endRow col (b :: K))) 1 (nb :: ns) (nb :: ns))
    (f : endRow col (b :: a :: K) ⟶ endRow col (a :: b :: K))
    (hf : ∀ ξ : I → ℤ, ∀ x ∈ (endObj col a).obj.weight ξ, ∀ y,
      f.hom.1 ((endCons col b (a :: K)).hom.1
          (col.signedVec b ⊗ₜ[ℤ[T;T⁻¹]] (endCons col a K).hom.1 (x ⊗ₜ[ℤ[T;T⁻¹]] y))) =
        (z ^ e ξ : ℤ[T;T⁻¹]ˣ).1 • (endCons col a (b :: K)).hom.1
          (x ⊗ₜ[ℤ[T;T⁻¹]] (endCons col b K).hom.1 (col.signedVec b ⊗ₜ[ℤ[T;T⁻¹]] y))) :
    HasCrossingValues col ε L z D f (z ^ e (endWeight a (C := C) (w := w)) : ℤ[T;T⁻¹]ˣ).1
      (na :: nb :: ns) (nb :: na :: ns) := by
  refine rowFun_eq_of_red col ε hε.mem hε.raise L z D hz
    (List.Forall₂.cons hb (List.Forall₂.cons ha hns)) na (nb :: ns) f _ fun B B₀ => ?_
  set u := B₀.headD []
  set u' := B₀.tail.headD []
  let F : (endRow col (a :: b :: K)).obj.V →ₗ[ℤ[T;T⁻¹]] (endRow col (b :: K)).obj.V :=
    topPart col (ε a) ∘ₗ (endUncons col a (b :: K)).hom.1
  let G : (endObj col a ⊗ endRow col K).obj.V →ₗ[ℤ[T;T⁻¹]] (endRow col (b :: K)).obj.V :=
    F ∘ₗ lowerEnd (endRow col (a :: b :: K)).obj u ∘ₗ f.hom.1 ∘ₗ
      (endCons col b (a :: K)).hom.1 ∘ₗ
        TensorProduct.mk ℤ[T;T⁻¹] (endObj col b).obj.V (endRow col (a :: K)).obj.V
          (col.signedVec b) ∘ₗ (endCons col a K).hom.1
  let H₁ : (endRow col K).obj.V →ₗ[ℤ[T;T⁻¹]] (endRow col (b :: K)).obj.V :=
    lowerEnd (endRow col (b :: K)).obj u ∘ₗ (endCons col b K).hom.1 ∘ₗ
      TensorProduct.mk ℤ[T;T⁻¹] (endObj col b).obj.V (endRow col K).obj.V (col.signedVec b)
  have hG : ∀ (ξ : I → ℤ) (x : (endObj col a).obj.V), x ∈ (endObj col a).obj.weight ξ →
      ∀ y, G (x ⊗ₜ[ℤ[T;T⁻¹]] y) = (z ^ e ξ : ℤ[T;T⁻¹]ˣ).1 • topPart col (ε a)
        (applyF (endObj col a ⊗ endRow col (b :: K)).obj u (x ⊗ₜ[ℤ[T;T⁻¹]]
          (endCons col b K).hom.1 (col.signedVec b ⊗ₜ[ℤ[T;T⁻¹]] y))) := fun ξ x hx y => by
    refine (congrArg (fun t => F (lowerEnd (endRow col (a :: b :: K)).obj u t))
      (hf ξ x hx y)).trans ?_
    rw [map_smul, map_smul, lowerEnd_apply]
    refine congrArg _ (congrArg (topPart col (ε a)) ?_)
    exact (hom_applyF (endUncons col a (b :: K)) u _).trans
      (congrArg (applyF _ u) (endUncons_endCons col a (b :: K) _))
  have hrec := apply_applyF_top col hε.mem L z D hz ha G
    ((z ^ e (endWeight a (C := C) (w := w)) : ℤ[T;T⁻¹]ˣ).1 •
      ((z ^ redLetterExponent C L D na (u.map .inl) : ℤ[T;T⁻¹]ˣ).1 • H₁))
    (fun y => (hG _ _ (hε.mem a) y).trans <| by
      rw [LinearMap.smul_apply, LinearMap.smul_apply,
        apply_applyF_top col hε.mem L z D hz ha (topPart col (ε a)) LinearMap.id
          (fun y => (congrArg (· • y) (hε.one a)).trans (one_smul _ y))
          (fun b hb x hx y => (congrArg (· • y) (hε.below a b hb x hx)).trans (zero_smul _ y)),
        LinearMap.id_apply]
      exact congrArg _ (congrArg _ (lowerEnd_apply _ u _).symm))
    (fun b' hb' x hx y => (hG _ x hx y).trans <| by
      rw [apply_applyF_below col L (topPart col (ε a))
        (fun b hb x hx y => (congrArg (· • y) (hε.below a b hb x hx)).trans (zero_smul _ y))
        u b' hb' hx, smul_zero])
    u' (rowVec col K B₀.tail.tail)
  have hvec : rowFun col ε (a :: b :: K) ([] :: B) (f.hom.1 (rowVec col (b :: a :: K) B₀)) =
      rowFun col ε (b :: K) B (G (applyF (endObj col a ⊗ endRow col K).obj u'
        (col.signedVec a ⊗ₜ[ℤ[T;T⁻¹]] rowVec col K B₀.tail.tail))) := by
    rw [rowFun_nil_cons, rowVec, rowVec, hom_applyF]
    refine congrArg _ (congrArg F ?_)
    refine ((lowerEnd_apply _ u _).symm).trans ?_
    exact congrArg (fun t => lowerEnd (endRow col (a :: b :: K)).obj u (f.hom.1
      ((endCons col b (a :: K)).hom.1 (col.signedVec b ⊗ₜ[ℤ[T;T⁻¹]] t))))
      (hom_applyF (endCons col a K) u' _).symm
  have hmerge := apply_applyF_rowVec col hns.length_eq B₀.tail.tail u'
    (rowFun col ε (b :: K) B ∘ₗ H₁)
    (fun t => crossingValue C L z D (groupWord (nb :: ns) B).reverse
      (t ++ .inr nb :: u.map .inl))
    (fun B' => by
      refine (congrArg (rowFun col ε (b :: K) B) (lowerEnd_apply _ u _)).trans ?_
      exact (h B (u :: B')).trans (one_mul _))
    (fun i v => crossingValue_inl_cons C L z D _ i _)
  rw [hvec, hrec, LinearMap.smul_apply, LinearMap.smul_apply, map_smul, map_smul, map_smul,
    show rowFun col ε (b :: K) B (H₁ _) = _ from hmerge, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    groupWord_cons, List.map_nil, List.reverse_concat]
  simp only [groupWord, List.append_assoc, List.cons_append]
  rw [crossingValue_inr_cons C L z D _ fun hh => hne (inr_mem_groupWord.1 hh),
    redLetterExponent_append, zpow_add, Units.val_mul]
  have h0 : ∀ v : List I, redLetterExponent C L D na (.inr nb :: v.map .inl) =
      redLetterExponent C L D na (v.map .inl) := fun v => by simp [redLetterExponent]
  rw [h0]
  simp only [u, u']
  ring

end FloerLinks.Webster
