import Canon.Graph.TuttePlane
import Canon.Lemmas.Graph.Cable.Factor
import Canon.Lemmas.Graph.Cable.Planar
import Canon.Lemmas.Graph.Cable.ValueOne
import Canon.Lemmas.Graph.Cable.ValueTwo
import Canon.Lemmas.Graph.Cable.Weights
import Canon.Lemmas.Graph.Classed.PottsConn
import Canon.Lemmas.Graph.Classed.Reduction
import Canon.Lemmas.Graph.Planar.Double
import Canon.Lemmas.Graph.Planar.Subdivide
import Canon.Lemmas.JonesCounting.ClassedTransfer
import Canon.Lemmas.JonesCounting.PlatComponents
import Canon.Lemmas.JonesDichotomy.ReductionGeneric
import Canon.Lemmas.LinkPoly.JonesExactValues
import Canon.Lemmas.NumberField.SubfieldAdjoin

/-!
# Planar hardness of the Tutte polynomial on the hyperbolas `(a - 1) * (b - 1) = 4` and `= 3`

The value of the Jones polynomial at `t ^ (1 / 2) = x` with `x ^ 2 + 3 * x + 1 = 0`, where the
loop value of the state sum is `3`, is hard to compute, since `x` is no root of unity. The two
cable graphs of the code of a diagram carry this value to the Potts sums with four and with
three colours of planar multigraphs whose edges have the weights `Graph.Cable.weight` and
`Graph.Cable.weight₂`. The reduction from the Potts sum with nonzero weights to the Tutte
polynomial then gives the hardness of the Tutte polynomial of planar multigraphs at the points,
not special, of the two hyperbolas.

* `Graph.Cable.queryReducible_jones_of_root`: the seed.
* `Graph.Cable.queryReducible_pottsConn_four`, `Graph.Cable.queryReducible_pottsConn_three`: the
  Potts sums with four and with three colours.
* `Graph.queryReducible_tutte_planar_of_pottsConn`: from a Potts sum over a larger number field
  to the Tutte polynomial over the field of the point.
* `Graph.queryReducible_tutte_planar_of_eq_four`, `Graph.queryReducible_tutte_planar_of_eq_three`:
  the hyperbolas `(a - 1) * (b - 1) = 4` and `(a - 1) * (b - 1) = 3`.
-/

namespace Graph.Cable

open Complexity Computability Diagram JonesCounting

attribute [local instance] Complexity.instPCodeMachineLetter

section Sums

variable {M : Type} [Field M] [Algebra ℚ M] {n : ℕ}

/-- Every function of #P is computed by questions about the Jones polynomial at
`t ^ (1 / 2) = x`, `x ^ 2 + 3 * x + 1 = 0`, of the oriented diagrams with a component. -/
theorem queryReducible_jones_of_root (bM : Module.Basis (Fin n) ℚ M) (ιM : M →+* ℂ) (x : Mˣ)
    (hx : (x : M) ^ 2 + 3 * x + 1 = 0) {g : List Bool → ℕ} (hg : SharpP g) :
    QueryReducible g
      (fun a : {p : Σ D : PD, D.Orientation // 0 < p.1.numComponentsB} =>
        a.1.1.recordCode a.1.2 ++
          ((List.ofFn fun c => a.1.1.isOver ((c, 0) : Fin a.1.1.numCrossings × ZMod 4)) ++
            (List.ofFn fun c => a.1.2.out ((c, 0) : Fin a.1.1.numCrossings × ZMod 4)) ++
            List.ofFn a.1.2.loopDir).map Γ'.bit)
      (coordinateCode bM)
      fun a => LaurentPolynomial.eval₂ (Int.castRingHom M) x (LinkPoly.jones a.1.1 a.1.2) :=
  JonesDichotomy.queryReducible_jones_of_not_root ιM x
    (fun m hm => pow_ne_one_of_root (by rw [← map_pow, ← map_ofNat ιM 3, ← map_mul, ← map_add,
      ← map_one ιM, ← map_add, hx, map_zero]) m hm) bM
    (fun a : {p : Σ D : PD, D.Orientation // 0 < p.1.numComponentsB} => a.1)
    (fun {m} w h hm _ => ⟨⟨⟨Braid.platClosure m w, Braid.platOrientation w h⟩,
      numComponentsB_platClosure_pos hm w⟩, rfl⟩) hg

/-- Every function of #P is computed by questions about the cluster sum at `q = 4` of planar
multigraphs with five classes of edges, with the weights of the first cable. -/
theorem queryReducible_pottsConn_four (bM : Module.Basis (Fin n) ℚ M) (ιM : M →+* ℂ) (x : Mˣ)
    (hx : (x : M) ^ 2 + 3 * x + 1 = 0) {g : List Bool → ℕ} (hg : SharpP g) :
    QueryReducible g (fun G : {G : Classed 5 // IsPlanarInstance G.toSym} => G.1.code)
      (coordinateCode bM) fun G => G.1.pottsConn 4 (weight (x : M)) := by
  have hchar : CharZero M := charZero_of_injective_algebraMap (algebraMap ℚ M).injective
  obtain ⟨c, hc, hcspec⟩ := exists_fieldPolyTime_factor bM x
  obtain ⟨B, hB⟩ :=
    Classed.exists_polynomial_length_coordinateCode_pottsConn_le bM (4 : M) (weight (x : M))
  refine (queryReducible_jones_of_root bM ιM x hx hg).classed_of_jones bM x B hB
    polyTime_numbers hc (fun a => ofCode a.1.1) (Polynomial.C 8 * Polynomial.X) (fun a => ?_)
    (fun a p hp => hp.natListCode_numbers) (fun a p hp => ?_)
    fun a => isPlanarInstance_ofCode a.1.1
  · rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    have h := length_graph_le (edgeFin a.1.1) (rotFin a.1.1) 0 (classFin a.1.1)
    change (ofCode a.1.1).2.length ≤ 2 * (4 * a.1.1.numCrossings) at h
    omega
  · rw [hcspec a.1.1 a.1.2 p hp, LinkPoly.eval₂_jones_eq_jonesAt,
      jonesAt_eq_mono_mul_pottsConn x hx a.1.1 a.1.2 a.2]

/-- Every function of #P is computed by questions about the cluster sum at `q = 3` of planar
multigraphs with twelve classes of edges, with the weights of the second cable. -/
theorem queryReducible_pottsConn_three (bM : Module.Basis (Fin n) ℚ M) (ιM : M →+* ℂ) (x : Mˣ)
    (hx : (x : M) ^ 2 + 3 * x + 1 = 0) {g : List Bool → ℕ} (hg : SharpP g) :
    QueryReducible g (fun G : {G : Classed 12 // IsPlanarInstance G.toSym} => G.1.code)
      (coordinateCode bM) fun G => G.1.pottsConn 3 (weight₂ (x : M)) := by
  have hchar : CharZero M := charZero_of_injective_algebraMap (algebraMap ℚ M).injective
  obtain ⟨c, hc, hcspec⟩ := exists_fieldPolyTime_factor₂ bM x
  obtain ⟨B, hB⟩ :=
    Classed.exists_polynomial_length_coordinateCode_pottsConn_le bM (3 : M) (weight₂ (x : M))
  have hκ : kappa (x : M) ≠ 0 := kappa_ne_zero hx
  refine (queryReducible_jones_of_root bM ιM x hx hg).classed_of_jones bM x B hB
    polyTime_numbers₂ hc (fun a => ofCode₂ a.1.1) (Polynomial.C 48 * Polynomial.X)
    (fun a => ?_) (fun a p hp => hp.natListCode_numbers₂) (fun a p hp => ?_)
    fun a => isPlanarInstance_ofCode₂ a.1.1
  · rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    have h : (ofCode₂ a.1.1).2.length ≤ 2 * (4 * a.1.1.numCrossings * 3 * 2) :=
      length_graph_le _ _ _ _
    omega
  · rw [hcspec a.1.1 a.1.2 p hp, LinkPoly.eval₂_jones_eq_jonesAt,
      jonesAt_eq_mono_mul_pottsConn x hx a.1.1 a.1.2 a.2,
      mul_assoc (mono x a.1.1 a.1.2), mul_assoc (mono x a.1.1 a.1.2),
      mul_assoc (mono x a.1.1 a.1.2), mul_assoc ((kappa (x : M))⁻¹ ^ a.1.1.numCrossings),
      pow_mul_pottsConn_ofCode₂ (x : M) hx a.1.1,
      ← mul_assoc ((kappa (x : M))⁻¹ ^ a.1.1.numCrossings), ← mul_pow, inv_mul_cancel₀ hκ,
      one_pow, one_mul]

end Sums

end Graph.Cable

namespace Graph

open Complexity Computability MvPolynomial

attribute [local instance] Complexity.instPCodeMachineLetter

variable {K : Subfield ℂ} {m : ℕ}

/-- The Tutte polynomial of the planar multigraphs at a point `(a, b)`, not special, of a
hyperbola `(a - 1) * (b - 1) = q` with `q ≠ 1` and `b ≠ 1`, from questions about the cluster sum
at `q` of planar multigraphs with classes, with nonzero weights in a number field inside `ℂ`
that contains the field of the point. -/
theorem queryReducible_tutte_planar_of_pottsConn (β : Module.Basis (Fin m) ℚ K) (a b : K)
    (hq : (a - 1) * (b - 1) ≠ 1) (hb : b ≠ 1) (hs : ((a : ℂ), (b : ℂ)) ∉ tutteSpecialPoints)
    {M : Subfield ℂ} [NumberField M] (hKM : K ≤ M) {r : ℕ} (v : Fin r → M) (hv : ∀ c, v c ≠ 0)
    {g : List Bool → ℕ}
    (h : QueryReducible g (fun G : {G : Classed r // IsPlanarInstance G.toSym} => G.1.code)
      (coordinateCode (Module.finBasis ℚ M)) fun G => G.1.pottsConn
        ((Subfield.inclusion hKM a - 1) * (Subfield.inclusion hKM b - 1)) v) :
    QueryReducible g
      (fun G : {G : Σ n : ℕ, List (Sym2 (Fin n)) // IsPlanarInstance G} =>
        (edgeListCode G.1).map Γ'.bit)
      (coordinateCode β)
      fun G => aeval ![a, b] (Code.toGraph (G.1.2.map fun e => (e.inf, e.sup))).tuttePolynomialB := by
  refine queryReducible_tutte_of_ringHom β (Module.finBasis ℚ M) (Subfield.inclusion hKM) a b
    IsPlanarInstance ?_
  refine queryReducible_tutte_of_pottsConn (Module.finBasis ℚ M) M.subtype
    (Subfield.inclusion hKM a) (Subfield.inclusion hKM b) ?_ hs ?_ v hv IsPlanarInstance
    (fun G i => Classed.isPlanarInstance_double G i)
    (fun G i => Classed.isPlanarInstance_subdivide G i) h
  · rw [← map_one (Subfield.inclusion hKM), ← map_sub, ← map_sub, ← map_mul]
    exact fun h1 => hq ((Subfield.inclusion hKM).injective h1)
  · rw [← map_one (Subfield.inclusion hKM)]
    exact fun h1 => hb ((Subfield.inclusion hKM).injective h1)

variable [NumberField K]

/-- Every function of #P is computed by questions about the Tutte polynomial of the planar
multigraphs at a point `(a, b)`, not special, of the hyperbola `(a - 1) * (b - 1) = 4`. -/
theorem queryReducible_tutte_planar_of_eq_four (β : Module.Basis (Fin m) ℚ K) (a b : K)
    (hq : (a - 1) * (b - 1) = 4) (hs : ((a : ℂ), (b : ℂ)) ∉ tutteSpecialPoints)
    {g : List Bool → ℕ} (hg : SharpP g) :
    QueryReducible g
      (fun G : {G : Σ n : ℕ, List (Sym2 (Fin n)) // IsPlanarInstance G} =>
        (edgeListCode G.1).map Γ'.bit)
      (coordinateCode β)
      fun G => aeval ![a, b] (Code.toGraph (G.1.2.map fun e => (e.inf, e.sup))).tuttePolynomialB := by
  obtain ⟨z, hz, hzint⟩ := Cable.exists_root
  obtain ⟨M, _, hKM, hzM⟩ := exists_numberField_ge_mem K hzint
  have hx : (⟨z, hzM⟩ : M) ^ 2 + 3 * ⟨z, hzM⟩ + 1 = 0 := Subtype.ext hz
  have hb : b ≠ 1 := fun hb1 => by
    rw [hb1, sub_self, mul_zero] at hq
    norm_num at hq
  have hq4 : (Subfield.inclusion hKM a - 1) * (Subfield.inclusion hKM b - 1) = 4 := by
    rw [← map_one (Subfield.inclusion hKM), ← map_sub, ← map_sub, ← map_mul, hq, map_ofNat]
  refine queryReducible_tutte_planar_of_pottsConn β a b (by rw [hq]; norm_num) hb hs hKM
    (Cable.weight ⟨z, hzM⟩) (Cable.weight_ne_zero hx) ?_
  rw [hq4]
  exact Cable.queryReducible_pottsConn_four (Module.finBasis ℚ M) M.subtype
    (Units.mk0 ⟨z, hzM⟩ (Cable.ne_zero_of_root hx)) hx hg

/-- Every function of #P is computed by questions about the Tutte polynomial of the planar
multigraphs at a point `(a, b)`, not special, of the hyperbola `(a - 1) * (b - 1) = 3`. -/
theorem queryReducible_tutte_planar_of_eq_three (β : Module.Basis (Fin m) ℚ K) (a b : K)
    (hq : (a - 1) * (b - 1) = 3) (hs : ((a : ℂ), (b : ℂ)) ∉ tutteSpecialPoints)
    {g : List Bool → ℕ} (hg : SharpP g) :
    QueryReducible g
      (fun G : {G : Σ n : ℕ, List (Sym2 (Fin n)) // IsPlanarInstance G} =>
        (edgeListCode G.1).map Γ'.bit)
      (coordinateCode β)
      fun G => aeval ![a, b] (Code.toGraph (G.1.2.map fun e => (e.inf, e.sup))).tuttePolynomialB := by
  obtain ⟨z, hz, hzint⟩ := Cable.exists_root
  obtain ⟨M, _, hKM, hzM⟩ := exists_numberField_ge_mem K hzint
  have hx : (⟨z, hzM⟩ : M) ^ 2 + 3 * ⟨z, hzM⟩ + 1 = 0 := Subtype.ext hz
  have hb : b ≠ 1 := fun hb1 => by
    rw [hb1, sub_self, mul_zero] at hq
    norm_num at hq
  have hq3 : (Subfield.inclusion hKM a - 1) * (Subfield.inclusion hKM b - 1) = 3 := by
    rw [← map_one (Subfield.inclusion hKM), ← map_sub, ← map_sub, ← map_mul, hq, map_ofNat]
  refine queryReducible_tutte_planar_of_pottsConn β a b (by rw [hq]; norm_num) hb hs hKM
    (Cable.weight₂ ⟨z, hzM⟩) (Cable.weight₂_ne_zero hx) ?_
  rw [hq3]
  exact Cable.queryReducible_pottsConn_three (Module.finBasis ℚ M) M.subtype
    (Units.mk0 ⟨z, hzM⟩ (Cable.ne_zero_of_root hx)) hx hg

end Graph
