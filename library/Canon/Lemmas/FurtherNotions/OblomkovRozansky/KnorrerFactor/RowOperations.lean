import Canon.Lemmas.FurtherTheory.OblomkovRozansky.ExteriorVacuum
import Canon.Lemmas.FurtherNotions.OblomkovRozansky.CoordinateExtension

/-!
# Row operations along coordinates

A Koszul factorization whose first column consists of coordinates, times another differential `B`,
does not change if `B` is replaced by its values at the zeros of the coordinates: row operations
turn one product into the other, and only the second column changes.

## Main definitions

* `FurtherNotions.OblomkovRozansky.RowEquivalent`: row operations turn one family of operators into
  another.
* `FurtherNotions.OblomkovRozansky.Rows`: coordinates with the generators of a Koszul factorization.

## Main results

* `FurtherNotions.OblomkovRozansky.Rows.rowEquivalent`: the row operations.
-/

noncomputable section

open MatrixFactorization MatrixFactorization.BorelSpace FurtherTheory

namespace FurtherNotions.OblomkovRozansky

variable {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} {S : BorelSpace G R₀ n ℓ}
  {F : S.Point → ℂ} {X : MixedFactorization S F}

variable (X) in
/-- Row operations turn `L` into `L'`: the two are conjugate by operators that depend regularly on
the point, keep the parity and commute with `G × T^ℓ × T_sc`. -/
def RowEquivalent (L L' : S.Point → Module.End ℂ X.carrier) : Prop :=
  ∃ U V : S.Point → Module.End ℂ X.carrier, IsPointwise X 0 U ∧ IsPointwise X 0 V ∧
    ∀ z, U z * V z = 1 ∧ V z * U z = 1 ∧ U z * L z = L' z * U z

/-- One row operation after another. -/
theorem RowEquivalent.trans {L L' L'' : S.Point → Module.End ℂ X.carrier}
    (h : RowEquivalent X L L') (h' : RowEquivalent X L' L'') : RowEquivalent X L L'' := by
  obtain ⟨U, V, hU, hV, h⟩ := h
  obtain ⟨U', V', hU', hV', h'⟩ := h'
  refine ⟨fun z => U' z * U z, fun z => V z * V' z, zero_add (0 : ℤ) ▸ hU'.mul hU,
    zero_add (0 : ℤ) ▸ hV.mul hV', fun z => ⟨?_, ?_, ?_⟩⟩
  · rw [mul_assoc, ← mul_assoc (U z), (h z).1, one_mul, (h' z).1]
  · rw [mul_assoc, ← mul_assoc (V' z), (h' z).2.1, one_mul, (h z).2.1]
  · rw [mul_assoc, (h z).2.2, ← mul_assoc, (h' z).2.2, mul_assoc]

/-- Row operations keep the degree. -/
theorem RowEquivalent.isPointwise {L L' : S.Point → Module.End ℂ X.carrier}
    (h : RowEquivalent X L L') {p : ℤ} (hL : IsPointwise X p L) : IsPointwise X p L' := by
  obtain ⟨U, V, hU, hV, h⟩ := h
  have e : L' = fun z => U z * L z * V z := funext fun z => by
    rw [(h z).2.2, mul_assoc, (h z).1, mul_one]
  have h' := (hU.mul hL).mul hV
  rwa [zero_add, add_zero, ← e] at h'

/-- Row operations keep the square. -/
theorem RowEquivalent.mul_self {L L' : S.Point → Module.End ℂ X.carrier}
    (h : RowEquivalent X L L') {φ : S.Point → ℂ} (hL : ∀ z, L z * L z = φ z • 1) (z : S.Point) :
    L' z * L' z = φ z • 1 := by
  obtain ⟨U, V, -, -, h⟩ := h
  have e : L' z = U z * L z * V z := by rw [(h z).2.2, mul_assoc, (h z).1, mul_one]
  have e' : L' z * L' z = U z * (L z * (V z * U z * L z)) * V z := by simp only [e, mul_assoc]
  rw [e', (h z).2.1, one_mul, hL, mul_smul_comm, mul_one, smul_mul_assoc, (h z).1]

variable (X) in
/-- Coordinates on a space, each with translations that move it alone, and the generators of a
Koszul factorization: a pair `(x, y)` acts with square `∑ xᵢ yᵢ`, where the first column has the
weights of the coordinates. -/
structure Rows (ι : Type) [Fintype ι] [DecidableEq ι] where
  /-- The coordinates. -/
  coord : ι → S.Point → ℂ
  /-- The translations. -/
  move : ι → S.Point → ℂ → S.Point
  /-- The weights of the coordinates. -/
  weight : ι → StrongGroup G n ℓ → ℂˣ
  isWeightedTranslation : ∀ i, IsWeightedTranslation S (coord i) (move i) (weight i)
  coord_move : ∀ i j, i ≠ j → ∀ z t, coord i (move j z t) = coord i z
  /-- The Koszul differential with given columns. -/
  pair : (ι → ℂ) × (ι → ℂ) →ₗ[ℂ] Module.End ℂ X.carrier
  pair_pair : ∀ u v, pair u (pair u v) = (∑ i, u.1 i * u.2 i) • v
  sign_pair : ∀ u v, X.sign (pair u v) = -pair u (X.sign v)
  rep_pair : ∀ s u v, X.rep (strongIncl G n ℓ s) (pair u v) =
    pair (fun i => ((weight i s * s.2.2.2⁻¹ : ℂˣ) : ℂ) * u.1 i,
      fun i => ((weight i s * s.2.2.2⁻¹ : ℂˣ)⁻¹ : ℂˣ) * u.2 i) (X.rep (strongIncl G n ℓ s) v)

namespace Rows

variable {ι : Type} [Fintype ι] [DecidableEq ι] (D : Rows X ι)

/-! ### The coordinates -/

/-- The projection to the zeros of some coordinates. -/
def drop (l : List ι) : S.Point → S.Point :=
  dropPoint D.coord D.move l

/-- After the coordinates of a list are put to zero, these vanish and the others have their former
values. -/
theorem coord_drop (l : List ι) (i : ι) (z : S.Point) :
    D.coord i (D.drop l z) = if i ∈ l then 0 else D.coord i z := by
  split_ifs with h
  · exact coordinate_dropPoint D.isWeightedTranslation D.coord_move h z
  · exact apply_dropPoint (fun j hj z => D.coord_move i j (fun e => h (e ▸ hj)) z _) z

/-- A family of operators stays homogeneous when coordinates are put to zero. -/
theorem isPointwise_drop (l : List ι) {p : ℤ} {B : S.Point → Module.End ℂ X.carrier}
    (hB : IsPointwise X p B) : IsPointwise X p fun z => B (D.drop l z) where
  regular v := comp_mem_regularMaps (D.drop l)
    (fun _ => comp_dropPoint_mem D.isWeightedTranslation l) (hB.regular v)
  parity z := hB.parity _
  equivariant s z v := by
    rw [drop, dropPoint_smul D.isWeightedTranslation, hB.equivariant]

/-- The projection to the common zeros. -/
def clear : S.Point → S.Point :=
  D.drop Finset.univ.toList

/-- All coordinates vanish at the projection to the common zeros. -/
theorem coord_clear (i : ι) (z : S.Point) : D.coord i (D.clear z) = 0 := by
  simp [clear, D.coord_drop]

/-- The projection to the common zeros commutes with the action of `G × T^ℓ × T_sc`. -/
theorem clear_smul (s : StrongGroup G n ℓ) (z : S.Point) :
    D.clear (strongIncl G n ℓ s • z) = strongIncl G n ℓ s • D.clear z :=
  dropPoint_smul D.isWeightedTranslation _ s z

/-- The projection to the common zeros pulls regular functions back to regular functions. -/
theorem comp_clear_mem {b : S.Point → ℂ} (hb : b ∈ S.ring) : (fun z => b (D.clear z)) ∈ S.ring :=
  comp_dropPoint_mem D.isWeightedTranslation _ hb

/-- A function that keeps its value when any one coordinate is put to zero keeps it under the
projection to the common zeros. -/
theorem apply_clear {α : Type*} {φ : S.Point → α}
    (h : ∀ i z, φ (D.move i z (-D.coord i z)) = φ z) (z : S.Point) : φ (D.clear z) = φ z :=
  apply_dropPoint (fun i _ z => h i z) z

/-- An identity between regular families of operators holds once it does so after multiplication
with a coordinate. -/
theorem eq_of_coord_smul (i : ι) {L L' : S.Point → Module.End ℂ X.carrier}
    (hL : ∀ v, (fun z => L z v) ∈ regularMaps S.ring X.carrier)
    (hL' : ∀ v, (fun z => L' z v) ∈ regularMaps S.ring X.carrier)
    (e : ∀ z, D.coord i z • L z = D.coord i z • L' z) (z : S.Point) : L z = L' z :=
  LinearMap.ext fun v => sub_eq_zero.1 (congrFun
    ((D.isWeightedTranslation i).isTranslation.eq_zero_of_smul_eq_zero (sub_mem (hL v) (hL' v))
      fun z => by
        show D.coord i z • (L z v - L' z v) = 0
        rw [smul_sub, ← LinearMap.smul_apply, e, LinearMap.smul_apply, sub_self]) z)

/-! ### The generators -/

/-- The Koszul differential whose first column consists of the coordinates. -/
theorem isPointwise_pair {y : S.Point → ι → ℂ} (hy : ∀ i, (fun z => y z i) ∈ S.ring)
    (hys : ∀ i s z, y (strongIncl G n ℓ s • z) i =
      ((s.2.2.2 ^ 2 * (D.weight i s)⁻¹ : ℂˣ) : ℂ) * y z i) :
    IsPointwise X 1 fun z => D.pair (fun i => D.coord i z, y z) where
  regular v := by
    have e : (fun z => ((fun i => D.coord i z, y z) : (ι → ℂ) × (ι → ℂ))) = ∑ i, fun z =>
        D.coord i z • (Pi.single i 1, 0) + y z i • (0, Pi.single i 1) := by
      ext z j <;> simp [Finset.sum_apply, Pi.single_apply, Prod.fst_sum, Prod.snd_sum]
    refine linearMap_comp_mem_regularMaps (D.pair.flip v) (e ▸ Submodule.sum_mem _ fun i _ => ?_)
    exact add_mem (smul_vec_mem_regularMaps (D.isWeightedTranslation i).isTranslation.mem _)
      (smul_vec_mem_regularMaps (hy i) _)
  parity z v := by simp [D.sign_pair]
  equivariant s z v := by
    rw [D.rep_pair, zpow_one, ← LinearMap.smul_apply, ← map_smul]
    refine congrArg (fun u => D.pair u (X.rep _ v)) (Prod.ext (funext fun i => ?_)
      (funext fun i => ?_))
    · show D.coord i (strongIncl G n ℓ s • z) = _ * (_ * D.coord i z)
      rw [(D.isWeightedTranslation i).coordinate_smul]
      simp
      field_simp
    · show y (strongIncl G n ℓ s • z) i = _ * (_ * y z i)
      rw [hys]
      simp
      field_simp

/-- The generator of the second column. -/
def gen (i : ι) : Module.End ℂ X.carrier :=
  D.pair (0, Pi.single i 1)

/-- A generator of the second column commutes with `G × T^ℓ × T_sc` up to the weight of its
coordinate over the last scaling parameter. -/
theorem gen_rep (i : ι) (s : StrongGroup G n ℓ) (v : X.carrier) :
    D.gen i (X.rep (strongIncl G n ℓ s) v) =
      ((D.weight i s * s.2.2.2⁻¹ : ℂˣ) : ℂ) • X.rep (strongIncl G n ℓ s) (D.gen i v) := by
  rw [gen, D.rep_pair, ← LinearMap.smul_apply, ← map_smul]
  refine congrArg (fun u => D.pair u (X.rep _ v)) (Prod.ext (funext fun j => ?_)
    (funext fun j => ?_))
  · simp
  · rcases eq_or_ne j i with rfl | h
    · show (Pi.single j 1 : ι → ℂ) j = _ * (_ * (Pi.single j 1 : ι → ℂ) j)
      exact (Units.mul_inv_cancel_left _ _).symm
    · simp [h]

/-- The square of a generator of the second column is zero. -/
theorem gen_mul_gen (i : ι) : D.gen i * D.gen i = 0 :=
  LinearMap.ext fun v => (D.pair_pair _ v).trans (by simp)

/-- The Koszul differential and a generator of the second column have the entry of the first column
as anticommutator. -/
theorem pair_mul_gen (i : ι) (u : (ι → ℂ) × (ι → ℂ)) :
    D.pair u * D.gen i + D.gen i * D.pair u = u.1 i • 1 :=
  LinearMap.ext fun v => by
    show D.pair u (D.gen i v) + D.gen i (D.pair u v) = _
    rw [gen, pair_anticomm D.pair_pair]
    simp [Pi.single_apply]

/-! ### Row operations -/

/-- The identity behind a row operation. -/
theorem rowOperation_mul {R : Type*} [Ring R] [Algebra ℂ R] {γ d B B₀ K : R} {a δ : ℂ}
    (hdd : d * d = 0) (hγd : γ * d + d * γ = a • 1) (hγK : γ * K + K * γ = 0)
    (hdB : B₀ * d + d * B₀ = 0) (hB : B - B₀ = a • K)
    (hK : B₀ * K + K * B₀ + a • (K * K) = δ • 1) :
    (1 + d * K) * (γ + B) = (γ + δ • d + B₀) * (1 + d * K) := by
  have h : (γ + δ • d + B₀) * (1 + d * K) - (1 + d * K) * (γ + B) =
      (γ * d + d * γ - a • 1) * K - d * (γ * K + K * γ) + δ • (d * d * K) +
        (B₀ * d + d * B₀) * K - d * (B₀ * K + K * B₀ + a • (K * K) - δ • 1) -
          (1 + d * K) * (B - B₀ - a • K) := by
    simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc,
      one_mul, mul_one]
    module
  refine (sub_eq_zero.1 (h.trans ?_)).symm
  rw [hdd, hγd, hγK, hdB, hB, hK]
  simp

/-- The quotient by a coordinate of what a differential loses when the coordinate is put to zero,
times the generator, is homogeneous of degree zero. -/
theorem isPointwise_gen_mul {i : ι} {B K : S.Point → Module.End ℂ X.carrier}
    (hB : IsPointwise X 1 B) (hK : ∀ v, (fun z => K z v) ∈ regularMaps S.ring X.carrier)
    (e : ∀ z, B z - B (D.drop [i] z) = D.coord i z • K z) :
    IsPointwise X 0 fun z => D.gen i * K z where
  regular v := linearMap_comp_mem_regularMaps (D.gen i) (hK v)
  parity z v := by
    have h := D.eq_of_coord_smul i (L := fun z => X.sign * K z) (L' := fun z => -K z * X.sign)
      (fun v => linearMap_comp_mem_regularMaps X.sign (hK v))
      (fun v => Submodule.neg_mem _ (hK (X.sign v))) (fun z => ?_) z
    · have h' : X.sign (K z v) = -K z (X.sign v) := LinearMap.congr_fun h v
      show X.sign (D.gen i (K z v)) = _ • D.gen i (K z (X.sign v))
      rw [gen, D.sign_pair, h', map_neg, neg_neg, zpow_zero, one_smul]
    · refine LinearMap.ext fun v => ?_
      have h' := (hB.sub (D.isPointwise_drop [i] hB)).parity z v
      rw [e] at h'
      simpa using h'
  equivariant s z v := by
    set g := strongIncl G n ℓ s
    set c : ℂ := ((D.weight i s)⁻¹ : ℂˣ) * (s.2.2.2 : ℂ)
    have h := D.eq_of_coord_smul i (L := fun z => K (g • z) * X.rep g)
      (L' := fun z => c • (X.rep g * K z))
      (fun v => comp_mem_regularMaps (fun z => g • z)
        (fun a ha => section_mem_of_mem_prodRing (S.regular_smul a ha) g) (hK (X.rep g v)))
      (fun v => Submodule.smul_mem _ c (linearMap_comp_mem_regularMaps (X.rep g) (hK v)))
      (fun z => ?_) z
    · have h' : K (g • z) (X.rep g v) = c • X.rep g (K z v) := LinearMap.congr_fun h v
      show D.gen i (K (g • z) (X.rep g v)) = _ • X.rep g (D.gen i (K z v))
      rw [h', map_smul, D.gen_rep, smul_smul, zpow_zero]
      congr 1
      simp only [c, Units.val_inv_eq_inv_val, Units.val_mul]
      field_simp
    · refine LinearMap.ext fun v => ?_
      have h' := congrArg (((D.weight i s)⁻¹ : ℂˣ) • ·)
        ((hB.sub (D.isPointwise_drop [i] hB)).equivariant s z v)
      rw [e, e, (D.isWeightedTranslation i).coordinate_smul, mul_smul, LinearMap.smul_apply,
        Units.smul_def, Units.smul_def, smul_smul, Units.inv_mul, one_smul, LinearMap.smul_apply,
        LinearMap.smul_apply, map_smul, zpow_one, smul_smul, smul_comm] at h'
      exact h'

/-- One row operation: one coordinate of `B` is put to zero, and what the square of `B` loses goes
to the second column. -/
theorem rowEquivalent_drop (i : ι) {B : S.Point → Module.End ℂ X.carrier} {β δ : S.Point → ℂ}
    (hB : IsPointwise X 1 B) (hp : ∀ z u, D.pair u * B z + B z * D.pair u = 0)
    (hsq : ∀ z, B z * B z = β z • 1) (hδ : δ ∈ S.ring)
    (hβ : ∀ z, β z - β (D.drop [i] z) = D.coord i z * δ z) (y : S.Point → ι → ℂ) :
    RowEquivalent X (fun z => D.pair (fun j => D.coord j z, y z) + B z) fun z =>
      D.pair (fun j => D.coord j z, y z + Pi.single i (δ z)) + B (D.drop [i] z) := by
  have hi := (D.isWeightedTranslation i).isTranslation
  obtain ⟨K, hK, e⟩ := exists_operator_eq_smul hi (N := fun z => B z - B (D.drop [i] z))
    (hB.sub (D.isPointwise_drop [i] hB)).regular fun z hz => by
      have h : D.drop [i] z = z := by
        show D.move i z (-D.coord i z) = z
        rw [hz, neg_zero, hi.zero]
      rw [h, sub_self]
  replace e (z) : B z - B (D.drop [i] z) = D.coord i z • K z := LinearMap.ext (e z)
  have hU := D.isPointwise_gen_mul hB hK e
  have hpK (z u) : D.pair u * K z + K z * D.pair u = 0 :=
    D.eq_of_coord_smul i (L := fun z => D.pair u * K z + K z * D.pair u) (L' := 0)
      (fun v => add_mem (linearMap_comp_mem_regularMaps (D.pair u) (hK v)) (hK (D.pair u v)))
      (fun v => Submodule.zero_mem _) (fun z => by
        rw [smul_add, ← mul_smul_comm, ← smul_mul_assoc, ← e, mul_sub, sub_mul, Pi.zero_apply,
          smul_zero, sub_add_sub_comm, hp, hp, sub_zero]) z
  have hKK (z) : B (D.drop [i] z) * K z + K z * B (D.drop [i] z) + D.coord i z • (K z * K z) =
      δ z • 1 :=
    D.eq_of_coord_smul i
      (L := fun z => B (D.drop [i] z) * K z + K z * B (D.drop [i] z) + D.coord i z • (K z * K z))
      (L' := fun z => δ z • 1)
      (fun v => add_mem (add_mem (apply_mem_regularMaps (D.isPointwise_drop [i] hB).regular (hK v))
        (apply_mem_regularMaps hK ((D.isPointwise_drop [i] hB).regular v)))
          (smul_mem_regularMaps hi.mem (apply_mem_regularMaps hK (hK v))))
      (fun v => smul_vec_mem_regularMaps hδ v) (fun z => by
        have h : D.coord i z • (B (D.drop [i] z) * K z + K z * B (D.drop [i] z) +
            D.coord i z • (K z * K z)) = B (D.drop [i] z) * (D.coord i z • K z) +
              D.coord i z • K z * B (D.drop [i] z) + D.coord i z • K z * (D.coord i z • K z) := by
          simp only [mul_smul_comm, smul_mul_assoc, smul_add]
        rw [h, ← e, smul_smul, ← hβ, sub_smul, ← hsq, ← hsq]
        noncomm_ring) z
  have h0 (z) : D.gen i * K z * (D.gen i * K z) = 0 := by
    have h : K z * D.gen i = -(D.gen i * K z) := eq_neg_of_add_eq_zero_right (hpK z _)
    rw [mul_assoc, ← mul_assoc (K z), h, neg_mul, mul_neg, mul_assoc, ← mul_assoc,
      D.gen_mul_gen, zero_mul, neg_zero]
  refine ⟨fun z => 1 + D.gen i * K z, fun z => 1 - D.gen i * K z, IsPointwise.one.add hU,
    IsPointwise.one.sub hU, fun z => ⟨?_, ?_, ?_⟩⟩
  · simp [mul_sub, add_mul, h0]
  · simp [mul_add, sub_mul, h0]
  · have h : D.pair (fun j => D.coord j z, y z + Pi.single i (δ z)) =
        D.pair (fun j => D.coord j z, y z) + δ z • D.gen i := by
      rw [gen, ← map_smul, ← map_add]
      simp [← Pi.single_smul]
    beta_reduce
    rw [h]
    exact rowOperation_mul (D.gen_mul_gen i) (D.pair_mul_gen i _) (hpK z _)
      ((add_comm _ _).trans (hp _ _)) (e z) (hKK z)

/-- Functions that the translations do not change. -/
def IsColumn (y : S.Point → ι → ℂ) : Prop :=
  (∀ i, (fun z => y z i) ∈ S.ring) ∧ ∀ i z t, y (D.move i z t) = y z

/-- If `B` anticommutes with the Koszul differentials, row operations put its coordinates to zero,
and the second column becomes the derivative of the potential along the translations. -/
theorem rowEquivalent_clear {B : S.Point → Module.End ℂ X.carrier} {φ : S.Point → ℂ}
    {y η : S.Point → ι → ℂ} (hB : IsPointwise X 1 B)
    (hp : ∀ z u, D.pair u * B z + B z * D.pair u = 0)
    (hsq : ∀ z, B z * B z = (φ z - ∑ i, D.coord i z * y z i) • 1) (hy : D.IsColumn y)
    (hη : D.IsColumn η) (hφ : ∀ i z t, φ (D.move i z t) = φ z + t * η z i) :
    RowEquivalent X (fun z => D.pair (fun i => D.coord i z, y z) + B z)
      fun z => D.pair (fun i => D.coord i z, η z) + B (D.clear z) := by
  suffices ∀ l : List ι, RowEquivalent X (fun z => D.pair (fun i => D.coord i z, y z) + B z)
      fun z => D.pair (fun i => D.coord i z, fun i => if i ∈ l then η z i else y z i) +
        B (D.drop l z) by
    have h := this Finset.univ.toList
    simp only [Finset.mem_toList, Finset.mem_univ, if_true] at h
    exact h
  intro l
  induction l generalizing y B with
  | nil =>
    exact ⟨fun _ => 1, fun _ => 1, IsPointwise.one, IsPointwise.one, fun z => by
      simp [drop, dropPoint]⟩
  | cons i l ih =>
    have hβ (z) : (φ z - ∑ j, D.coord j z * y z j) -
        (φ (D.drop [i] z) - ∑ j, D.coord j (D.drop [i] z) * y (D.drop [i] z) j) =
          D.coord i z * (η z i - y z i) := by
      have h : ∑ j, D.coord j z * y z j - ∑ j, D.coord j (D.drop [i] z) * y z j =
          D.coord i z * y z i := by
        rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i] <;> simp +contextual [D.coord_drop]
      have hi : φ (D.drop [i] z) = φ z + -D.coord i z * η z i := hφ i z _
      have hj : y (D.drop [i] z) = y z := hy.2 i z _
      rw [hi, hj]
      linear_combination -h
    have h := ih (D.isPointwise_drop [i] hB) (fun z => hp (D.drop [i] z))
      (y := fun z => y z + Pi.single i (η z i - y z i)) (fun z => ?_) ⟨fun j => ?_, fun j z t => ?_⟩
    · refine (D.rowEquivalent_drop i hB hp hsq (sub_mem (hη.1 i) (hy.1 i)) hβ y).trans ?_
      have e (z) : (fun j => if j ∈ l then η z j else
          (y z + Pi.single i (η z i - y z i) : ι → ℂ) j) =
            fun j => if j ∈ i :: l then η z j else y z j := by
        ext j
        rcases eq_or_ne j i with rfl | hj
        · simp
        · simp [hj]
      simp only [e] at h
      exact h
    · have h : ∑ j, D.coord j z * (y z + Pi.single i (η z i - y z i) : ι → ℂ) j =
          ∑ j, D.coord j z * y z j + D.coord i z * (η z i - y z i) := by
        simp [mul_add, Finset.sum_add_distrib, Pi.single_apply]
      rw [hsq, h, ← hβ]
      congr 1
      ring
    · rcases eq_or_ne j i with rfl | hj
      · simpa using hη.1 j
      · simpa [hj] using hy.1 j
    · simp only [hy.2, hη.2]

/-- If a differential is the sum of the Koszul differential and of an operator `B`, then row
operations put the coordinates of `B` to zero.  The second column becomes the derivative of the
potential along the translations. -/
theorem rowEquivalent {L B : S.Point → Module.End ℂ X.carrier} {φ : S.Point → ℂ}
    {y η : S.Point → ι → ℂ} (hL : IsPointwise X 1 L) (hLL : ∀ z, L z * L z = φ z • 1)
    (e : ∀ z, L z = D.pair (fun i => D.coord i z, y z) + B z)
    (hp : ∀ z u, D.pair u * B z + B z * D.pair u = 0) (hy : D.IsColumn y)
    (hys : ∀ i s z, y (strongIncl G n ℓ s • z) i =
      ((s.2.2.2 ^ 2 * (D.weight i s)⁻¹ : ℂˣ) : ℂ) * y z i)
    (hη : D.IsColumn η) (hφ : ∀ i z t, φ (D.move i z t) = φ z + t * η z i) :
    RowEquivalent X L fun z => D.pair (fun i => D.coord i z, η z) + B (D.clear z) := by
  have hB : IsPointwise X 1 B := by
    simpa only [e, add_sub_cancel_left] using hL.sub (D.isPointwise_pair hy.1 hys)
  have hsq (z) : B z * B z = (φ z - ∑ i, D.coord i z * y z i) • 1 := by
    set p := D.pair (fun i => D.coord i z, y z)
    have hpp : p * p = (∑ i, D.coord i z * y z i) • 1 := LinearMap.ext fun v => D.pair_pair _ v
    have h : B z * B z = L z * L z - p * p - (p * B z + B z * p) := by
      rw [e]
      noncomm_ring
    rw [h, hLL, hpp, hp, sub_zero, sub_smul]
  simpa only [← e] using D.rowEquivalent_clear hB hp hsq hy hη hφ

end Rows

end FurtherNotions.OblomkovRozansky
