import Canon.Lemmas.FurtherTheory.OblomkovRozansky.LocusCharacters
import Canon.Lemmas.OblomkovRozansky.GeneratorStagesCrossing
import Canon.Lemmas.FurtherNotions.KnorrerMatrix.Value

/-!
# The unit and the crossings as values of the Knörrer functor

The Knörrer functor takes the Koszul matrices on the reduced space that the source prints for the
unit and for the crossings to those on `𝒳_2`.

## Main results

* `FurtherNotions.KnorrerMatrix.exists_unit_value`: the unit.
* `FurtherNotions.KnorrerMatrix.exists_crossing_value`: the crossings.
-/

noncomputable section

open CategoryTheory Matrix MatrixFactorization MatrixFactorization.BorelSpace OblomkovRozansky
open FurtherTheory MvPolynomial
open LinearAlgebraicGroup (regularFunctions)
open RingTheory.Sequence

namespace FurtherNotions.KnorrerMatrix

variable {n : ℕ}

/-- The twist made from a character has this character. -/
@[simp]
theorem char_twistCharacter {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} {ℓ : ℕ}
    (χ : EquivGroup G n ℓ →* ℂˣ) (hχ : (fun h => (χ h : ℂ)) ∈ equivGroupRing R₀ n ℓ) :
    (FurtherTheory.twistCharacter χ hχ).char = χ :=
  rfl

/-- Twists compose by the product of the characters. -/
theorem _root_.FurtherTheory.characterTwist_characterTwist {G : Type} [Group G]
    {R₀ : Subalgebra ℂ (G → ℂ)} {ℓ : ℕ} {S : BorelSpace G R₀ n ℓ} {F : S.Point → ℂ}
    (X : MixedFactorization S F) {χ ψ : EquivGroup G n ℓ →* ℂˣ}
    (hχ : (fun h => (χ h : ℂ)) ∈ equivGroupRing R₀ n ℓ)
    (hψ : (fun h => (ψ h : ℂ)) ∈ equivGroupRing R₀ n ℓ) :
    (characterTwist χ hχ).obj ((characterTwist ψ hψ).obj X) =
      (characterTwist (χ * ψ) (mul_mem hχ hψ)).obj X := by
  simp only [characterTwist]
  congr 1
  exact MonoidHom.ext (M := EquivGroup G n ℓ) (N := Module.End ℂ X.carrier) fun g =>
    smul_smul (χ g : ℂ) (ψ g : ℂ) (X.rep g)

section Twist

variable {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} {ℓ : ℕ} {S : BorelSpace G R₀ n ℓ}
  {F : S.Point → ℂ} (X : MixedFactorization S F)

/-- Two twists make one. -/
theorem _root_.FurtherTheory.twist_twist_of_mul {χ ψ ξ : TwistCharacter R₀ n ℓ}
    (h : ∀ g, ψ.char g * χ.char g = ξ.char g) : (X.twist χ).twist ψ = X.twist ξ := by
  have e : twistRep ψ (twistRep χ X.rep) = twistRep ξ X.rep :=
    MonoidHom.ext fun g => LinearMap.ext fun v =>
      (smul_smul _ _ _).trans (congrArg (fun c : ℂˣ => (c : ℂ) • X.rep g v) (h g))
  simp only [EquivariantFactorization.twist, e]

/-- Twists commute. -/
theorem _root_.FurtherTheory.twist_comm (χ ψ : TwistCharacter R₀ n ℓ) :
    (X.twist χ).twist ψ = (X.twist ψ).twist χ :=
  let ξ := FurtherTheory.twistCharacter (ψ.char * χ.char) (mul_mem ψ.regular χ.regular)
  (twist_twist_of_mul X (ξ := ξ) fun _ => rfl).trans
    (twist_twist_of_mul X (ξ := ξ) fun _ => mul_comm _ _).symm

/-- The twists by a character and by its inverse cancel. -/
theorem _root_.FurtherTheory.twist_twist_of_mul_eq_one {χ ψ : TwistCharacter R₀ n ℓ}
    (h : ∀ g, ψ.char g * χ.char g = 1) : (X.twist χ).twist ψ = X := by
  have e : twistRep ψ (twistRep χ X.rep) = X.rep := MonoidHom.ext fun g => LinearMap.ext fun v => by
    rw [twistRep_apply, twistRep_apply, smul_smul, ← Units.val_mul, h, Units.val_one, one_smul]
  simp only [EquivariantFactorization.twist, e]
  rfl

variable {χ ψ : EquivGroup G n ℓ →* ℂˣ} (hχ : (fun h => (χ h : ℂ)) ∈ equivGroupRing R₀ n ℓ)
  (hψ : (fun h => (ψ h : ℂ)) ∈ equivGroupRing R₀ n ℓ)

/-- Twists commute. -/
theorem _root_.FurtherTheory.characterTwist_comm :
    (characterTwist χ hχ).obj ((characterTwist ψ hψ).obj X) =
      (characterTwist ψ hψ).obj ((characterTwist χ hχ).obj X) :=
  twist_comm X (FurtherTheory.twistCharacter ψ hψ) (FurtherTheory.twistCharacter χ hχ)

end Twist

attribute [local instance] invariantAlgebra

/-- At the point `(X, 1, g, 0, Y)` of `𝒳_2` the transition matrix is `g`. -/
theorem transition_sliceZero (r : (reducedSpace n).Point) : transition (sliceZero r) = r.g.val := by
  show ((1 : GL (Fin n) ℂ)⁻¹ * r.g).val = r.g.val
  simp

/-- At the point `(X, 1, g, 0, Y)` of `𝒳_2` the inverse of the transition matrix is `g⁻¹`. -/
theorem inverseTransition_sliceZero (r : (reducedSpace n).Point) :
    inverseTransition (sliceZero r) = (r.g⁻¹).val := by
  show (r.g⁻¹ * (1 : GL (Fin n) ℂ)).val = (r.g⁻¹).val
  simp

/-- At the point `(X, 1, g, 0, Y)` of `𝒳_2` the matrix `X` in the first frame is `X`. -/
theorem framedX_sliceZero (r : (reducedSpace n).Point) : framedX (sliceZero r) = r.X := by
  show (1 : GL (Fin n) ℂ)⁻¹.val * r.X * (1 : GL (Fin n) ℂ).val = r.X
  simp

/-- A point of `𝒳_2` and its reduced part have the same transition matrix. -/
theorem transition_reducedPart (z : (configurationSpace n 2).Point) :
    transition (sliceZero (reducedPart z)) = transition z :=
  transition_sliceZero _

/-- On and above the diagonal the matrix `X` in the first frame is the same for a point of `𝒳_2` and
for its reduced part. -/
theorem framedX_reducedPart (z : (configurationSpace n 2).Point) {k l : Fin n} (h : k ≤ l) :
    framedX (sliceZero (reducedPart z)) k l = framedX z k l :=
  (congrFun (congrFun (framedX_sliceZero _) k) l).trans (if_neg h.not_gt)

/-- On the reduced space the rows of the unit are the entries of `g` below the diagonal. -/
theorem onSlice_unitRow (a : Root n 1) (r : (reducedSpace n).Point) :
    onSlice (unitRow (a.moveTo 1)) r = r.g.val a.col a.row :=
  congrFun (congrFun (transition_sliceZero r) a.col) a.row

/-- The entries of `u` below the diagonal form a weakly regular sequence. -/
theorem isWeaklyRegular_transition (n : ℕ) :
    IsWeaklyRegular (configurationSpace n 2).leftInvariants
      (((Finset.univ : Finset (Root n 1)).toList).map fun a =>
        (⟨unitRow (a.moveTo 1), unitRow_mem _⟩ : (configurationSpace n 2).leftInvariants)) := by
  have := isLocalization_leftInvariants n
  have hinj : Function.Injective fun a : Root n 1 => unitVar (a.moveTo 1 : Root n 2) :=
    unitVar_injective.comp (Root.moveTo_strictMono 1).injective
  have hreg := isWeaklyRegular_map_of_pow (D := (varMatrix ℂ (uVar (n := n))).det)
    (configurationSpace n 2).leftInvariants _ (exists_pow_mul_mem_of_variables (tail := [])
      ((Finset.nodup_toList (Finset.univ : Finset (Root n 1))).map hinj)
      fun i hi => absurd hi (by simp))
  rw [List.append_nil, List.map_map, List.map_map] at hreg
  convert hreg using 2
  funext a
  exact (invariantHom_unitVar _).symm

/-- A root of the second copy is the root of the `i`-th crossing exactly if its place is that of the
two strands of the crossing. -/
theorem moveTo_eq_crossingRoot {i : Fin (n - 1)} {a : Root n 1} :
    a.moveTo 1 = crossingRoot i ↔ a.row = leftStrand i ∧ a.col = rightStrand i :=
  ⟨fun h => ⟨congrArg Root.row h, congrArg Root.col h⟩, fun h => Root.ext' rfl h.1 h.2⟩

/-- The own equation of a crossing after the other entries of `u` below the diagonal. -/
theorem exists_isWeaklyRegular_crossing (i : Fin (n - 1)) :
    ∃ l : List (Root n 1), l.Nodup ∧ (∀ a, a ∈ l) ∧
      IsWeaklyRegular (configurationSpace n 2).leftInvariants
        (l.map fun a => (⟨crossingRow i (a.moveTo 1), crossingRow_mem i _⟩ :
          (configurationSpace n 2).leftInvariants)) := by
  have := isLocalization_leftInvariants n
  set lo := leftStrand i
  set hi := rightStrand i
  have hlt : lo < hi := leftStrand_lt_rightStrand i
  let c : Root n 1 := ⟨0, lo, hi, hlt⟩
  set l₀ := ((Finset.univ : Finset (Root n 1)).erase c).toList with hl₀
  have hmem : ∀ a, a ∈ l₀ ↔ a ≠ c := fun a => by simp [hl₀]
  refine ⟨l₀ ++ [c], ?_, fun a => ?_, ?_⟩
  · exact List.nodup_append.2 ⟨Finset.nodup_toList _, List.nodup_singleton _,
      fun a ha b hb => by rw [List.mem_singleton.1 hb]; exact (hmem a).1 ha⟩
  · by_cases h : a = c
    · simp [h]
    · simp [(hmem a).2 h]
  have hinj : Function.Injective fun a : Root n 1 => unitVar (a.moveTo 1 : Root n 2) :=
    unitVar_injective.comp (Root.moveTo_strictMono 1).injective
  have hreg := isWeaklyRegular_crossing (B := ℂ) (uVar (n := n))
    (configurationSpace n 2).leftInvariants dvd_rfl (i := lo) (i' := hi) (u := xVar lo lo)
    (u' := xVar hi hi) (w := xVar lo hi) (L := l₀.map fun a => unitVar (a.moveTo 1 : Root n 2))
    ((Finset.nodup_toList _).map hinj) (fun _ => 0) (fun _ _ _ _ => zero_mem _)
    (fun k l hlk hne => ⟨List.mem_map.2 ⟨⟨0, l, k, hlk⟩, (hmem _).2 fun e => hne
      (Prod.ext (congrArg Root.col e) (congrArg Root.row e)), rfl⟩, rfl⟩)
    (by simp [unitVar]) (by simp [unitVar]) (by simp [hlt.ne']) (by simp [hlt.ne'])
    (by simp [hlt.ne']) (fun _ _ => by simp) (fun _ _ => by simp)
  rw [List.map_append, List.map_map] at hreg
  rw [List.map_append]
  convert hreg using 2
  · rw [List.map_map]
    refine List.map_congr_left fun a ha => ?_
    simp only [Function.comp_apply, add_zero, RingHom.algebraMap_toAlgebra]
    have h : a.moveTo 1 ≠ crossingRoot i := fun e => (hmem a).1 ha
      (Root.ext' (Subsingleton.elim _ _) (moveTo_eq_crossingRoot.1 e).1
        (moveTo_eq_crossingRoot.1 e).2)
    exact (Subtype.ext (crossingRow_of_ne i h)).trans (invariantHom_unitVar _).symm
  · simp only [List.map_cons, List.map_nil, RingHom.algebraMap_toAlgebra, List.cons.injEq, and_true]
    refine Subtype.ext (_root_.funext fun z => ?_)
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [invariantHom_apply]
    refine (congrFun (crossingRow_crossingRoot i) z).trans ?_
    simp [invariantValue]
    rfl

/-- The weights of the rows of the unit give the bottom of the unit, but for a power of `q` and for
characters of diagonal entries of `u`. -/
theorem prod_unitRowCharacter_inv (n : ℕ) :
    ∏ a : Root n 1, (unitRowCharacter (a.moveTo 1))⁻¹ = unitBottomCharacter n *
      scaleCharacter _ n 2 ^ (n * (n - 1)) * ∏ a : Root n 1, diagonalCharacter a.row := by
  refine MonoidHom.ext fun s => ?_
  have h : ∏ a : Root n 1, (unitRowCharacter (a.moveTo 1) s)⁻¹ =
      (∏ a : Root n 1, s.2.1 0 a.col * (s.2.1 0 a.row)⁻¹) * s.2.2.2⁻¹ ^ lowerCount n *
        ∏ a : Root n 1, diagonalCharacter a.row s := by
    rw [← card_root_one, ← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun a _ => Units.ext ?_
    simp [unitRowCharacter, diagonalCharacter]
    field_simp
  simp only [MonoidHom.mul_apply, MonoidHom.finsetProd_apply, MonoidHom.inv_apply, h]
  rw [congrFun coe_unitBottomCharacter, unitBottom, MonoidHom.pow_apply, scaleCharacter_apply,
    ← Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd, ← lowerCount]
  simp only [mul_assoc]
  congr 1
  rw [inv_pow, inv_pow, mul_left_comm _ (s.2.2.1 ^ (2 * lowerCount n)), inv_mul_cancel_left]

/-- Koszul matrices with the rows of the unit are values of the Knörrer functor.  The rows in `R` of
its argument have their equation in the first column, and the character `χ` twists it. -/
theorem exists_rows_value {χ₀ : StrongGroup (GL (Fin n) ℂ) n 2 →* ℂˣ}
    (hχ₀ : χ₀ ∈ regularCharacters (regularFunctions (Fin n) ℂ) n 2) {p₀ : ℕ}
    {R : Finset (Root n 1)} (hR : Even (p₀ + R.card)) {χ : StrongGroup Unit n 2 →* ℂˣ}
    (hχ : χ ∈ regularCharacters unitFunctions n 2) (hχ' : ∀ s, χ s =
      χ₀ (sliceStrong n s) * ∏ a ∈ R, unitRowCharacter (a.moveTo 1) (sliceStrong n s)) :
    ∃ X : MixedFactorization (configurationSpace n 2) (potential n),
      (∃ (K : MixedFactorization (reducedSpace n) fun z => -reducedPotential n z)
        (β : Root n 1 → (reducedSpace n).Point → ℂ) (w : _),
        Nonempty (KoszulPresentation
          (fun k => if k ∈ R then fun r : (reducedSpace n).Point => r.g.val k.col k.row else β k)
          (fun k => if k ∈ R then β k else fun r : (reducedSpace n).Point => r.g.val k.col k.row)
          (weightAction w) K) ∧
        Nonempty ((knorrerFunctor n).obj
          ((Quotient.functor _).obj ((characterTwist (χ.comp (strongProj _ n 2)) hχ.2.1).obj K)) ≅
            (Quotient.functor _).obj X)) ∧
      ∃ col : Root n 2 → (configurationSpace n 2).Point → ℂ,
        (∀ k, k.copy = 0 → col k = framedColumn k.row k.col) ∧
        ∃ b : Module.Basis (Finset (Root n 2)) ℂ X.carrier,
          (∀ h C, X.rep h (b C) = ((χ₀ (strongProj _ n 2 h) *
            ∏ k ∈ C, unitRowWeight k (strongProj _ n 2 h) : ℂˣ) : ℂ) • b C) ∧
          (∀ C, X.sign (b C) = (-1 : ℂ) ^ (p₀ + C.card) • b C) ∧
          (∀ z C C', b.repr (X.diff ∅ z (b C)) C' =
            koszulCoeff unitRow z C C' + koszulCoeff col z C' C) ∧
          ∀ T ≠ ∅, ∀ z C C', C'.card < C.card ∨ C' = ∅ → b.repr (X.diff T z (b C)) C' = 0 := by
  obtain ⟨col, hcol, hcolw, hsum, -⟩ := exists_unit_columns n
  let K : KoszulData (configurationSpace n 2) (potential n) (Root n 2) :=
    { row := unitRow
      char := unitRowCharacter
      bottom := χ₀
      p₀ := p₀
      row_mem := unitRow_mem
      row_weight := hasWeight_unitRow
      char_left := fun a => (unitRowCharacter_mem a).1
      bottom_left := hχ₀.1
      char_regular := fun a => (unitRowCharacter_mem a).2.1
      bottom_regular := hχ₀.2.1
      order := (Finset.univ : Finset (Root n 2)).toList
      order_nodup := Finset.nodup_toList _
      mem_order := fun a => Finset.mem_toList.2 (Finset.mem_univ a)
      regular := isWeaklyRegular_unitRow n
      potential_mem := potential_mem_leftInvariants n
      potential_mem_ideal := potential_mem_span_unitRow n
      potential_weight := hasWeight_potential
      lie_potential := lie_potential
      level := rootLevel
      lie_row := exists_lie_unitRow }
  obtain ⟨X, ⟨E, w, hE, hX⟩, b, hb⟩ := exists_value K hcol hcolw hsum (fun _ => rfl)
    (fun a z => congrFun (congrFun (transition_reducedPart z) a.col) a.row)
    (Finset.nodup_toList Finset.univ) (fun a => Finset.mem_toList.2 (Finset.mem_univ a))
    (isWeaklyRegular_transition n) (fun _ => rfl) unitRowCharacter_mem hχ₀
    (fun a μ => (congrFun (coe_unitRowCharacter a) _).trans (unitRowWeight_scalingElement a μ)) hR
    hχ hχ'
  have h : ∀ a : Root n 1, onSlice (K.row (a.moveTo 1)) = fun r => r.g.val a.col a.row :=
    fun a => _root_.funext fun r => onSlice_unitRow a r
  simp only [h] at hE
  refine ⟨X, ⟨E, fun a => onSlice (col (a.moveTo 1)), w, hE, hX⟩,
    fun k => if k.copy = 0 then framedColumn k.row k.col else fun z =>
      onSlice (col ((k.moveTo (0 : Fin 1)).moveTo 1)) (reducedPart z), fun k hk => if_pos hk, b,
    fun h C => ?_, hb.2⟩
  simp only [← coe_unitRowCharacter]
  exact hb.1 h C

/-- The unit is a value of the Knörrer functor, shifted by `q^(n(n-1))`, on a factorization with the
rows `[g_ji | β]`. -/
theorem exists_unit_value (n : ℕ) :
    ∃ X : MixedFactorization (configurationSpace n 2) (potential n),
      (∃ β, IsShiftedValue (n * (n - 1)) 0 (fun k z => z.g.val k.col k.row) β X) ∧
      ∃ col : Root n 2 → (configurationSpace n 2).Point → ℂ,
        (∀ k, k.copy = 0 → col k = framedColumn k.row k.col) ∧
        ∃ b : Module.Basis (Finset (Root n 2)) ℂ X.carrier,
          (∀ h C, X.rep h (b C) = ((unitBottom (strongProj _ n 2 h) *
            ∏ k ∈ C, unitRowWeight k (strongProj _ n 2 h) : ℂˣ) : ℂ) • b C) ∧
          (∀ C, X.sign (b C) = (-1 : ℂ) ^ (lowerCount n + C.card) • b C) ∧
          (∀ z C C', b.repr (X.diff ∅ z (b C)) C' =
            koszulCoeff unitRow z C C' + koszulCoeff col z C' C) ∧
          ∀ T ≠ ∅, ∀ z C C', C'.card < C.card ∨ C' = ∅ → b.repr (X.diff T z (b C)) C' = 0 := by
  let ψ : StrongGroup (GL (Fin n) ℂ) n 2 →* ℂˣ := ∏ a : Root n 1, diagonalCharacter a.row
  have hψ : ψ ∈ regularCharacters (regularFunctions (Fin n) ℂ) n 2 :=
    prod_mem fun a _ => diagonalCharacter_mem _
  have h1 : ∀ s, (unitBottomCharacter n * ψ) s * ∏ a : Root n 1, unitRowCharacter (a.moveTo 1) s =
      (s.2.2.1 ^ (n * (n - 1)))⁻¹ := fun s => by
    have h := DFunLike.congr_fun (prod_unitRowCharacter_inv n) s
    simp only [MonoidHom.finsetProd_apply, MonoidHom.inv_apply, Finset.prod_inv_distrib] at h
    rw [← inv_inv (∏ a : Root n 1, _), h]
    show unitBottomCharacter n s * ψ s * (unitBottomCharacter n s * _ * ψ s)⁻¹ = _
    rw [mul_right_comm (unitBottomCharacter n s) _ (ψ s), mul_inv, mul_inv_cancel_left]
    rfl
  obtain ⟨X, ⟨E, β, w, hE, ⟨i⟩⟩, col, hcol, b, hb, hs, hd, hT⟩ := exists_rows_value
    (mul_mem unitBottomCharacter_mem hψ) (p₀ := lowerCount n) (R := Finset.univ)
    ⟨_, by rw [Finset.card_univ, card_root_one]⟩
    (χ := (scaleCharacter Unit n 2 ^ ((n : ℤ) * (n - 1)) * muCharacter Unit n 2 ^ (0 : ℤ))⁻¹)
    (inv_mem (mul_mem (zpow_mem scaleCharacter_mem _) (zpow_mem muCharacter_mem _))) (fun s => by
      rw [show (n : ℤ) * (n - 1) = (n * (n - 1) : ℕ) by cases n <;> simp]
      refine Eq.trans ?_ (h1 (sliceStrong n s)).symm
      simp [sliceStrong]
      norm_cast)
  have hX : IsKoszulStabilisation unitRow unitRowWeight (fun s => (unitBottomCharacter n * ψ) s)
      (lowerCount n) X := isKoszulStabilisation_of_basis (w := unitRowWeight)
        (w₀ := fun s => (unitBottomCharacter n * ψ) s) hb hs hd hT
  obtain ⟨j⟩ := nonempty_iso_of_unitRow (mul_mem unitBottomCharacter_mem hψ).1 (inv_mem hψ).1
    (inv_mem (prod_mem fun a _ => diagonalCharacter_mem_unitLocus _)) hX
    (isKoszulStabilisation_characterTwist (inv_mem hψ) hX)
  simp only [Finset.mem_univ, if_true] at hE
  refine ⟨_, ⟨β, E, w, hE, ⟨i ≪≫ j.symm⟩⟩, col, hcol, b, fun h C => ?_, hs, hd, hT⟩
  refine (congrArg (_ • ·) (hb h C)).trans ((smul_smul _ _ _).trans ?_)
  rw [← Units.val_mul, ← congrFun coe_unitBottomCharacter]
  refine congrArg (fun x : ℂˣ => (x : ℂ) • b C) ?_
  show (ψ _)⁻¹ * (unitBottomCharacter n _ * ψ _ * _) = _
  rw [mul_comm (unitBottomCharacter n _), mul_assoc, inv_mul_cancel_left]

/-- The column of a crossing has the same value at a point of `𝒳_2` and at its reduced part. -/
theorem crossingColumn_reducedPart (i : Fin (n - 1)) (z : (configurationSpace n 2).Point) :
    crossingColumn i (sliceZero (reducedPart z)) = crossingColumn i z := by
  have h : inverseTransition (sliceZero (reducedPart z)) = inverseTransition z :=
    (inverseTransition_sliceZero _).trans (congrArg Units.val (by
      show ((z.g 0)⁻¹ * z.g 1)⁻¹ = (z.g 1)⁻¹ * z.g 0
      group))
  simp only [crossingColumn, h, transition_reducedPart]
  rfl

/-- The rows of a crossing in the second copy have the same value at a point of `𝒳_2` and at its
reduced part. -/
theorem crossingRow_reducedPart (i : Fin (n - 1)) (a : Root n 1)
    (z : (configurationSpace n 2).Point) :
    crossingRow i (a.moveTo 1) (sliceZero (reducedPart z)) = crossingRow i (a.moveTo 1) z := by
  simp only [crossingRow, transition_reducedPart, framedX_reducedPart z le_rfl,
    framedX_reducedPart z (leftStrand_lt_rightStrand i).le]
  congr 1
  exact congrFun (congrFun (transition_reducedPart z) a.col) a.row

/-- On the reduced space the rows of a crossing other than its own row are the entries of `g` below
the diagonal. -/
theorem onSlice_crossingRow_of_ne {i : Fin (n - 1)} {a : Root n 1} (h : a.moveTo 1 ≠ crossingRoot i)
    (r : (reducedSpace n).Point) : onSlice (crossingRow i (a.moveTo 1)) r = r.g.val a.col a.row :=
  (congrFun (crossingRow_of_ne i h) _).trans
    (congrFun (congrFun (transition_sliceZero r) a.col) a.row)

/-- The own row of a crossing on the reduced space. -/
theorem onSlice_crossingRow (i : Fin (n - 1)) (r : (reducedSpace n).Point) :
    onSlice (crossingRow i (crossingRoot i)) r = r.g.val (leftStrand i) (leftStrand i) *
        (r.X (leftStrand i) (leftStrand i) - r.X (rightStrand i) (rightStrand i)) +
      r.g.val (rightStrand i) (leftStrand i) * r.X (leftStrand i) (rightStrand i) := by
  rw [crossingRow_crossingRoot, ← transition_sliceZero, ← framedX_sliceZero]
  rfl

/-- The own column of a crossing on the reduced space. -/
theorem onSlice_crossingColumn (i : Fin (n - 1)) (r : (reducedSpace n).Point) :
    onSlice (crossingColumn i) r =
      r.g.val (rightStrand i) (leftStrand i) * r.Y (leftStrand i) (rightStrand i) *
        ((r.g⁻¹).val (leftStrand i) (leftStrand i) * (r.g⁻¹).val (rightStrand i) (rightStrand i) -
          (r.g⁻¹).val (leftStrand i) (rightStrand i) *
            (r.g⁻¹).val (rightStrand i) (leftStrand i)) := by
  show crossingColumn i (sliceZero r) = _
  rw [crossingColumn, transition_sliceZero, inverseTransition_sliceZero]
  rfl

/-- The weights of the other rows of a crossing give the bottom of the positive crossing, but for a
character of `T_sc` and for characters of minors of `u`. -/
theorem prod_crossingRowCharacter_inv (i : Fin (n - 1)) {c : Root n 1}
    (hc : ∀ k : Root n 1, k.moveTo 1 = crossingRoot i ↔ k = c) :
    ∏ a ∈ Finset.univ.erase c, (crossingRowCharacter i (a.moveTo 1))⁻¹ =
      positiveBottomCharacter i * (scaleCharacter _ n 2 ^ (n * (n - 1) + 1) * muCharacter _ n 2) *
        ((∏ a : Root n 1, diagonalCharacter a.row) *
          (diagonalCharacter (leftStrand i) ^ 2 * diagonalCharacter (rightStrand i))⁻¹) := by
  have h1 : ∏ a ∈ Finset.univ.erase c, (crossingRowCharacter i (a.moveTo 1))⁻¹ =
      unitRowCharacter (c.moveTo 1) * ∏ a : Root n 1, (unitRowCharacter (a.moveTo 1))⁻¹ := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ c)]
    exact (Finset.prod_congr rfl fun a ha => congrArg _
      (if_neg (mt (hc a).1 (Finset.ne_of_mem_erase ha)))).trans
        (mul_inv_cancel_left (unitRowCharacter (c.moveTo 1)) _).symm
  have hl := moveTo_eq_crossingRoot.1 ((hc c).2 rfl)
  rw [h1, prod_unitRowCharacter_inv, positiveBottomCharacter, crossingBottomCharacter]
  refine MonoidHom.ext fun s => Units.ext ?_
  generalize ∏ a : Root n 1, diagonalCharacter a.row = D
  simp [unitRowCharacter, diagonalCharacter, hl.1, hl.2, pow_succ]
  field_simp

/-- Koszul matrices with the rows of a crossing are values of the Knörrer functor.  The rows in `R`
of its argument have their equation in the first column, and the character `χ` twists it. -/
theorem exists_crossingRows_value (i : Fin (n - 1)) {χ₀ : StrongGroup (GL (Fin n) ℂ) n 2 →* ℂˣ}
    (hχ₀ : χ₀ ∈ regularCharacters (regularFunctions (Fin n) ℂ) n 2) {p₀ : ℕ}
    {R : Finset (Root n 1)} (hR : Even (p₀ + R.card)) {χ : StrongGroup Unit n 2 →* ℂˣ}
    (hχ : χ ∈ regularCharacters unitFunctions n 2) (hχ' : ∀ s, χ s =
      χ₀ (sliceStrong n s) * ∏ a ∈ R, crossingRowCharacter i (a.moveTo 1) (sliceStrong n s)) :
    ∃ X : MixedFactorization (configurationSpace n 2) (potential n),
      (∃ (K : MixedFactorization (reducedSpace n) fun z => -reducedPotential n z)
        (β : Root n 1 → (reducedSpace n).Point → ℂ) (w : _),
        (∀ k, k.moveTo 1 = crossingRoot i → β k = onSlice (crossingColumn i)) ∧
        Nonempty (KoszulPresentation
          (fun k => if k ∈ R then onSlice (crossingRow i (k.moveTo 1)) else β k)
          (fun k => if k ∈ R then β k else onSlice (crossingRow i (k.moveTo 1)))
          (weightAction w) K) ∧
        Nonempty ((knorrerFunctor n).obj
          ((Quotient.functor _).obj ((characterTwist (χ.comp (strongProj _ n 2)) hχ.2.1).obj K)) ≅
            (Quotient.functor _).obj X)) ∧
      ∃ col : Root n 2 → (configurationSpace n 2).Point → ℂ,
        (∀ k, k.copy = 0 → col k = framedColumn k.row k.col) ∧
        col (crossingRoot i) = crossingColumn i ∧
        ∃ b : Module.Basis (Finset (Root n 2)) ℂ X.carrier,
          (∀ h C, X.rep h (b C) = ((χ₀ (strongProj _ n 2 h) *
            ∏ k ∈ C, crossingRowWeight i k (strongProj _ n 2 h) : ℂˣ) : ℂ) • b C) ∧
          (∀ C, X.sign (b C) = (-1 : ℂ) ^ (p₀ + C.card) • b C) ∧
          (∀ z C C', b.repr (X.diff ∅ z (b C)) C' =
            koszulCoeff (crossingRow i) z C C' + koszulCoeff col z C' C) ∧
          ∀ T ≠ ∅, ∀ z C C', C'.card < C.card ∨ C' = ∅ → b.repr (X.diff T z (b C)) C' = 0 := by
  obtain ⟨order, hnd, hmem, hreg⟩ := exists_isWeaklyRegular_crossingRow i
  obtain ⟨col, hcol, hcolw, hsum, -, hown⟩ := exists_crossing_columns i
  obtain ⟨l, hl, hl', hreg'⟩ := exists_isWeaklyRegular_crossing i
  let K : KoszulData (configurationSpace n 2) (potential n) (Root n 2) :=
    { row := crossingRow i
      char := crossingRowCharacter i
      bottom := χ₀
      p₀ := p₀
      row_mem := crossingRow_mem i
      row_weight := hasWeight_crossingRow i
      char_left := fun a => (crossingRowCharacter_mem i a).1
      bottom_left := hχ₀.1
      char_regular := fun a => (crossingRowCharacter_mem i a).2.1
      bottom_regular := hχ₀.2.1
      order := order
      order_nodup := hnd
      mem_order := hmem
      regular := hreg
      potential_mem := potential_mem_leftInvariants n
      potential_mem_ideal := potential_mem_span_crossingRow i
      potential_weight := hasWeight_potential
      lie_potential := lie_potential
      level := crossingLevel i
      lie_row := exists_lie_crossingRow i }
  have h0 : ∀ a : Root n 1, a.moveTo 0 ≠ crossingRoot i := fun a e =>
    zero_ne_one (α := Fin 2) (congrArg Root.copy e)
  obtain ⟨X, ⟨E, w, hE, hX⟩, b, hb⟩ := exists_value K hcol hcolw hsum
    (fun a => crossingRow_of_ne i (h0 a)) (crossingRow_reducedPart i) hl hl' hreg'
    (fun a => (if_neg (h0 a) : crossingRowCharacter i (a.moveTo 0) = _))
    (crossingRowCharacter_mem i) hχ₀ (fun a μ => (congrFun (coe_crossingRowCharacter i a) _).trans
      (crossingRowWeight_scalingElement i a μ)) hR hχ hχ'
  refine ⟨X, ⟨E, fun a => onSlice (col (a.moveTo 1)), w, fun k hk => ?_, hE, hX⟩,
    fun k => if k.copy = 0 then framedColumn k.row k.col else fun z =>
      onSlice (col ((k.moveTo (0 : Fin 1)).moveTo 1)) (reducedPart z), fun k hk => if_pos hk, ?_, b,
    fun h C => ?_, hb.2⟩
  · exact congrArg onSlice ((congrArg col hk).trans hown)
  · exact (if_neg one_ne_zero).trans
      (_root_.funext fun z => (congrFun hown _).trans (crossingColumn_reducedPart i z))
  · simp only [← coe_crossingRowCharacter]
    exact hb.1 h C

/-- The bottom of the negative crossing before its shift. -/
def unshiftedBottomCharacter (i : Fin (n - 1)) : StrongGroup (GL (Fin n) ℂ) n 2 →* ℂˣ :=
  crossingBottomCharacter i * (scaleCharacter _ n 2 * muCharacter _ n 2)⁻¹

/-- With this bottom the product of the generators of the equations in `crossingRoots i` is
invariant. -/
theorem unshiftedBottomCharacter_mul_prod (i : Fin (n - 1)) (s : StrongGroup (GL (Fin n) ℂ) n 2) :
    unshiftedBottomCharacter i s * ∏ k ∈ crossingRoots i, crossingRowWeight i k s = 1 := by
  have h : crossingBottomCharacter i s * ∏ k ∈ crossingRoots i, crossingRowWeight i k s =
      s.2.2.2 * s.2.2.1 := by
    rw [congrFun (coe_crossingBottomCharacter i) s]
    exact crossingTop_crossingBottom i s.2
  rw [unshiftedBottomCharacter, MonoidHom.mul_apply, MonoidHom.inv_apply, MonoidHom.mul_apply,
    scaleCharacter_apply, muCharacter_apply, mul_right_comm, h, mul_comm s.2.2.2, mul_inv_cancel]

/-- The positive crossing before its shift is a value of the Knörrer functor.  The argument has the
rows printed on p. 67 and is shifted by a power of the two scalings.  The twist by `⟨-χ_i, χ_j⟩` has
the bottom of the negative crossing. -/
theorem exists_crossing_value (i : Fin (n - 1)) {c : Root n 1}
    (hc : ∀ k : Root n 1, k.moveTo 1 = crossingRoot i ↔ k = c) :
    ∃ X : MixedFactorization (configurationSpace n 2) (potential n),
      (∃ β : Root n 1 → (reducedSpace n).Point → ℂ,
        (∀ k, k.moveTo 1 = crossingRoot i → β k = onSlice (crossingColumn i)) ∧
        IsShiftedValue (n * (n - 1) + 2) 2
          (fun k => if k ∈ Finset.univ.erase c then onSlice (crossingRow i (k.moveTo 1)) else β k)
          (fun k => if k ∈ Finset.univ.erase c then β k else onSlice (crossingRow i (k.moveTo 1)))
          X) ∧
      ∃ col : Root n 2 → (configurationSpace n 2).Point → ℂ,
        (∀ k, k.copy = 0 → col k = framedColumn k.row k.col) ∧
        col (crossingRoot i) = crossingColumn i ∧
        ∃ b : Module.Basis (Finset (Root n 2)) ℂ X.carrier,
          (∀ h C, (((copyEntry _ 0 (leftStrand i) h)⁻¹ *
            copyEntry _ 1 (rightStrand i) h : ℂˣ) : ℂ) • X.rep h (b C) =
              ((unshiftedBottomCharacter i (strongProj _ n 2 h) *
              ∏ k ∈ C, crossingRowWeight i k (strongProj _ n 2 h) : ℂˣ) : ℂ) • b C) ∧
          (∀ C, X.sign (b C) = (-1 : ℂ) ^ (lowerCount n + 1 + C.card) • b C) ∧
          (∀ z C C', b.repr (X.diff ∅ z (b C)) C' =
            koszulCoeff (crossingRow i) z C C' + koszulCoeff col z C' C) ∧
          ∀ T ≠ ∅, ∀ z C C', C'.card < C.card ∨ C' = ∅ → b.repr (X.diff T z (b C)) C' = 0 := by
  let ψ : StrongGroup (GL (Fin n) ℂ) n 2 →* ℂˣ := (∏ a : Root n 1, diagonalCharacter a.row) *
    (diagonalCharacter (leftStrand i) ^ 2 * diagonalCharacter (rightStrand i))⁻¹
  have hψ : ψ ∈ regularCharacters (regularFunctions (Fin n) ℂ) n 2 :=
    mul_mem (prod_mem fun a _ => diagonalCharacter_mem a.row)
      (inv_mem (mul_mem (pow_mem (diagonalCharacter_mem _) 2) (diagonalCharacter_mem _)))
  let B : StrongGroup (GL (Fin n) ℂ) n 2 →* ℂˣ :=
    positiveBottomCharacter i * (scaleCharacter _ n 2 * muCharacter _ n 2)⁻¹
  have hB : B ∈ regularCharacters (regularFunctions (Fin n) ℂ) n 2 :=
    mul_mem positiveBottomCharacter_mem (inv_mem (mul_mem scaleCharacter_mem muCharacter_mem))
  have h1 : ∀ s, (B * ψ) s * ∏ a ∈ Finset.univ.erase c, crossingRowCharacter i (a.moveTo 1) s =
      (s.2.2.1 ^ (n * (n - 1) + 2) * s.2.2.2 ^ 2)⁻¹ := fun s => by
    have h := DFunLike.congr_fun (prod_crossingRowCharacter_inv i hc) s
    simp only [MonoidHom.finsetProd_apply, MonoidHom.inv_apply, Finset.prod_inv_distrib] at h
    rw [← inv_inv (∏ a ∈ Finset.univ.erase c, _), h]
    show B s * ψ s * (positiveBottomCharacter i s * _ * ψ s)⁻¹ = _
    generalize ψ s = d
    refine Units.ext ?_
    simp [B, pow_succ]
    field_simp
  have hcard := Finset.card_erase_add_one (Finset.mem_univ c)
  rw [Finset.card_univ, card_root_one] at hcard
  obtain ⟨X, ⟨K, β, w, hβ, hP, ⟨j⟩⟩, col, hcol, hown, b, hb, hs, hd, hT⟩ :=
    exists_crossingRows_value i (mul_mem hB hψ) (p₀ := lowerCount n + 1)
      (R := Finset.univ.erase c) ⟨lowerCount n, by omega⟩
      (χ := (scaleCharacter Unit n 2 ^ ((n : ℤ) * (n - 1) + 2) * muCharacter Unit n 2 ^ (2 : ℤ))⁻¹)
      (inv_mem (mul_mem (zpow_mem scaleCharacter_mem _) (zpow_mem muCharacter_mem _))) (fun s => by
      rw [show (n : ℤ) * (n - 1) + 2 = (n * (n - 1) + 2 : ℕ) by cases n <;> simp]
      refine Eq.trans ?_ (h1 (sliceStrong n s)).symm
      simp [sliceStrong]
      norm_cast)
  have hX : IsKoszulStabilisation (crossingRow i) (crossingRowWeight i) (fun s => (B * ψ) s)
      (lowerCount n + 1) X :=
    isKoszulStabilisation_of_basis (w := crossingRowWeight i) (w₀ := fun s => (B * ψ) s) hb hs hd hT
  obtain ⟨m⟩ := nonempty_iso_of_crossingRow (mul_mem hB hψ).1 (inv_mem hψ).1
    (inv_mem (prod_row_mem_crossingLocus i)) hX
    (isKoszulStabilisation_characterTwist (inv_mem hψ) hX)
  refine ⟨_, ⟨β, hβ, K, w, hP, ⟨j ≪≫ m.symm⟩⟩, col, hcol, hown, b, fun h C => ?_, hs, hd, hT⟩
  let s := strongProj (GL (Fin n) ℂ) n 2 h
  let d := (torusEntry _ 0 (leftStrand i) s)⁻¹ * torusEntry _ 1 (rightStrand i) s
  have hd' : (copyEntry (GL (Fin n) ℂ) 0 (leftStrand i) h)⁻¹ *
      copyEntry _ 1 (rightStrand i) h = d := by
    simp [d, s, strongProj_apply]
  rw [hd']
  show (d : ℂ) • (((ψ s)⁻¹ : ℂˣ) : ℂ) • X.rep h (b C) = _
  rw [hb h C, smul_smul, smul_smul, ← Units.val_mul, ← Units.val_mul]
  have e : d * B s = unshiftedBottomCharacter i s := by
    simp only [d, B, unshiftedBottomCharacter, positiveBottomCharacter, MonoidHom.mul_apply,
      MonoidHom.inv_apply]
    refine Units.ext ?_
    push_cast
    field_simp
  have h2 (d p q r : ℂˣ) : d * p⁻¹ * (q * p * r) = d * q * r := by
    rw [mul_comm q, mul_assoc, mul_assoc p, inv_mul_cancel_left, mul_assoc]
  exact congrArg (fun x : ℂˣ => (x : ℂ) • b C) ((h2 d (ψ s) (B s) _).trans (congrArg (· * _) e))

end FurtherNotions.KnorrerMatrix
