/-
Classical lattice gauge theory: the group algebra of a group with a matrix
representation at every vertex.
-/
import Canon.Lemmas.Hopf.LatticeAlgebra.Basic
import Canon.Lemmas.Hopf.GaugeData.GroupData
import Canon.Lemmas.Hopf.LatticeAlgebra.LocalData

/-!
# Gauge theory of a group

Let `K` be a group with a representation `ρ` of dimension `d`. The group algebra of `K`
at every vertex, with the R-matrix `1`, the tensor powers `ρ^{⊗I}` as labels and the
identifications `V^{⊗I} ⊗ V^{⊗J} = V^{⊗(I+J)}` as Clebsch–Gordan maps are local data
`Hopf.LatticeAlgebra.groupData`. On a graph with one edge their lattice algebra acts on the
functions of a connection `h` in `K` (`Hopf.LatticeAlgebra.segmentModel`): a gauge transformation
at an end translates the connection, and `U^I_{ab}(i)` multiplies by the matrix element
`ρ^{⊗I}(h_i)_{ab}`, with `h_{-i} = h_i⁻¹`.
-/

open TensorProduct Coalgebra
open scoped Kronecker

noncomputable section

namespace Hopf.LatticeAlgebra

variable {d : ℕ} {K : Type*} [Group K] (ρ : K →* Matrix (Fin d) (Fin d) ℂ)

/-- The value on the link `i` of the connection with value `h` on the link `true`. -/
def holonomy (i : Bool) (h : K) : K := if i then h else h⁻¹

/-- The translation of a connection `h` by a gauge transformation `g` at the end `z`. -/
def translate (z : Bool) (g h : K) : K := if z then h * g else g⁻¹ * h

/-- The action of the group algebra at an end on the functions of a connection. -/
def translateOp (z : Bool) : MonoidAlgebra ℂ K →ₐ[ℂ] Module.End ℂ (K → ℂ) :=
  MonoidAlgebra.lift ℂ _ K
    { toFun := fun g => LinearMap.funLeft ℂ ℂ (translate z g)
      map_one' := by ext f h; cases z <;> simp [translate, LinearMap.funLeft]
      map_mul' := fun g g' => by
        ext f h
        cases z <;> simp [translate, LinearMap.funLeft, mul_assoc] }

/-- The value of a translation. -/
theorem translateOp_single (z : Bool) (g : K) (c : ℂ) (f : K → ℂ) (h : K) :
    translateOp z (MonoidAlgebra.single g c) f h = c * f (translate z g h) := by
  simp [translateOp, LinearMap.funLeft]

/-- The translations at the two ends commute. -/
theorem commute_translateOp {z w : Bool} (hzw : z ≠ w) (a b : MonoidAlgebra ℂ K) :
    Commute (translateOp z a) (translateOp w b) := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a a' ha ha' => rw [map_add]; exact ha.add_left ha'
  | single g c =>
    induction b using MonoidAlgebra.induction_linear with
    | zero => simp
    | add b b' hb hb' => rw [map_add]; exact hb.add_right hb'
    | single g' c' =>
      ext f h
      cases z <;> cases w <;>
        simp_all [Module.End.mul_apply, translateOp_single, translate, mul_assoc, mul_left_comm]

/-- The action of the gauge algebra on the functions of a connection on the segment. -/
def segmentGauge : (⨂[ℂ] _ : Bool, MonoidAlgebra ℂ K) →ₐ[ℂ] Module.End ℂ (K → ℂ) :=
  liftCommuting (G := fun _ : Bool => MonoidAlgebra ℂ K) translateOp
    fun _ _ h _ _ => commute_translateOp h _ _

/-- The action of the gauge algebra on the factor of an end. -/
theorem segmentGauge_single (z : Bool) (a : MonoidAlgebra ℂ K) :
    segmentGauge (PiTensorProduct.singleAlgHom (A := fun _ : Bool => MonoidAlgebra ℂ K) z a) =
      translateOp z a :=
  liftCommuting_single (G := fun _ : Bool => MonoidAlgebra ℂ K) _ _ z a

/-- The operator of a link of the segment: multiplication by a matrix element of the
connection. -/
def segmentLink (i : Bool) (I : ℕ) (α : (Fin I → Fin d) × (Fin I → Fin d)) :
    Module.End ℂ (K → ℂ) :=
  LinearMap.mulLeft ℂ fun h => tensorPower I (ρ (holonomy i h)) α.1 α.2

/-- The value of the operator of a link. -/
theorem segmentLink_apply (i : Bool) (I : ℕ) (α : (Fin I → Fin d) × (Fin I → Fin d)) (f : K → ℂ)
    (h : K) : segmentLink ρ i I α f h = tensorPower I (ρ (holonomy i h)) α.1 α.2 * f h :=
  rfl

/-- Covariance on the segment. -/
theorem segmentGauge_mul_link (ξ : ⨂[ℂ] _ : Bool, MonoidAlgebra ℂ K) (i : Bool) (I : ℕ)
    (α : (Fin I → Fin d) × (Fin I → Fin d)) :
    segmentGauge ξ * segmentLink ρ i I α = ∑ β, segmentLink ρ i I β *
      segmentGauge (coeffComul segmentGraph (groupData ρ Bool) i I β α ξ) := by
  refine covariant_of_single segmentGraph (groupData ρ Bool) segmentGauge i I
    (segmentLink ρ i I) (fun z a α => ?_) ξ α
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp only [map_zero, zero_mul, mul_zero, Finset.sum_const_zero]
  | add a b ha hb => simp only [map_add, add_mul, mul_add, Finset.sum_add_distrib, ha, hb]
  | single g c =>
    have hg : comul (R := ℂ) (MonoidAlgebra.single g c) = ∑ _u ∈ ({()} : Finset Unit),
        MonoidAlgebra.single g (1 : ℂ) ⊗ₜ[ℂ] MonoidAlgebra.single g c := by
      simp [MonoidAlgebra.comul_single]
    simp only [coeffComul_single (G := fun _ : Bool => MonoidAlgebra ℂ K) segmentGraph
      (groupData ρ Bool) i I _ α z _ hg, Finset.sum_singleton, map_smul]
    simp only [segmentGauge_single]
    refine LinearMap.ext fun f => funext fun h => ?_
    obtain ⟨α₁, α₂⟩ := α
    simp only [Module.End.mul_apply, LinearMap.sum_apply, Finset.sum_apply, LinearMap.smul_apply,
      Pi.smul_apply, smul_eq_mul, translateOp_single, segmentLink_apply]
    rw [Fintype.sum_prod_type]
    rcases eq_or_ne z (segmentGraph.target (segmentGraph.reverse i)) with hz | hz
    · subst hz
      simp only [GaugeData.edgeRep_single_source, Matrix.kronecker_apply, Matrix.transpose_apply,
        MonoidAlgebra.antipode_single, Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul,
        zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      have : holonomy i (translate (segmentGraph.target (segmentGraph.reverse i)) g h) =
          g⁻¹ * holonomy i h := by
        cases i <;> simp [segmentGraph, Combinatorics.CiliatedLinkGraph.ofRank, holonomy, translate]
      simp only [groupData, powerRep_single, one_smul, this, map_mul, Matrix.mul_apply,
        Finset.sum_mul, Finset.mul_sum, HopfAlgebra.antipode_one]
      simp [mul_assoc, mul_comm]
    · have hz' : z = segmentGraph.target i := by
        revert hz; cases i <;> cases z <;> decide
      subst z
      simp only [GaugeData.edgeRep_single_target _ _ _ _ (segmentGraph_reverse_target i),
        Matrix.kronecker_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_zero,
        Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      have : holonomy i (translate (segmentGraph.target i) g h) = holonomy i h * g := by
        cases i <;> simp [segmentGraph, Combinatorics.CiliatedLinkGraph.ofRank, holonomy, translate]
      simp only [groupData, powerRep_single, one_smul, this, map_mul, Matrix.mul_apply,
        Finset.sum_mul]
      simp [mul_assoc, mul_comm, Finset.mul_sum]

/-- Functoriality on the segment. -/
theorem segmentLink_mul_self (i : Bool) (I J : ℕ) (α : (Fin I → Fin d) × (Fin I → Fin d))
    (β : (Fin J → Fin d) × (Fin J → Fin d)) :
    segmentLink ρ i I α * segmentLink ρ i J β =
      ∑ L ∈ ((groupData ρ Bool).mult I J).support,
        ∑ a : Fin ((groupData ρ Bool).mult I J L), ∑ γ,
          (groupData ρ Bool).edgeCg segmentGraph i I J L a γ (α, β) • segmentLink ρ i L γ := by
  refine Eq.trans ?_ (sum_single_mult (fun L => ∑ γ : (Fin L → Fin d) × (Fin L → Fin d),
    (appendCg d I J L γ.2 (α.2, β.2) * star (appendCg d I J L γ.1 (α.1, β.1))) •
      segmentLink ρ i L γ) I J).symm
  rw [Finset.sum_eq_single (Fin.append α.1 β.1, Fin.append α.2 β.2)]
  · refine LinearMap.ext fun f => funext fun h => ?_
    simp only [appendCg_apply, if_pos, star_one, mul_one, one_smul, Module.End.mul_apply,
      segmentLink_apply, tensorPower_append]
    ring
  · intro γ _ hγ
    rcases Prod.ext_iff.not.mp hγ |> not_and_or.mp with h | h <;> simp [appendCg_apply, h]
  · simp

/-- The two orientations of the edge carry inverse matrices. -/
theorem sum_segmentLink_mul_reverse (i : Bool) (I : ℕ) (a c : Fin I → Fin d) :
    ∑ b, segmentLink ρ i I (a, b) * segmentLink ρ (segmentGraph.reverse i) I (b, c) =
      if a = c then 1 else 0 := by
  refine LinearMap.ext fun f => funext fun h => ?_
  simp only [LinearMap.sum_apply, Finset.sum_apply, Module.End.mul_apply, segmentLink_apply,
    ← mul_assoc, ← Finset.sum_mul, ← Matrix.mul_apply, ← map_mul]
  have : holonomy i h * holonomy (segmentGraph.reverse i) h = 1 := by
    cases i <;> simp [segmentGraph, Combinatorics.CiliatedLinkGraph.ofRank, holonomy]
  rw [this, map_one, map_one, Matrix.one_apply]
  split_ifs <;> simp

/-- The lattice algebra of a group on the segment acts on the functions of a connection. -/
def segmentModel :
    LatticeAlgebra segmentGraph segmentGraph_simple (groupData ρ Bool) →ₐ[ℂ]
      Module.End ℂ (K → ℂ) :=
  lift segmentGraph segmentGraph_simple (groupData ρ Bool) segmentGauge (segmentLink ρ)
    (segmentGauge_mul_link ρ) (segmentLink_mul_self ρ) (sum_segmentLink_mul_reverse ρ)
    (fun i I a c => by
      have h := sum_segmentLink_mul_reverse ρ (segmentGraph.reverse i) I a c
      rwa [segmentGraph.reverse_reverse] at h)
    (fun i j h hij => by
      obtain rfl : i = j := h
      exact absurd hij (by cases i <;> exact lt_irrefl (_ : ℕ)))
    (fun i j htt hts _ _ => by
      refine absurd ?_ hts
      revert htt; cases i <;> cases j <;> decide)

/-- The value of the model on a generator. -/
theorem segmentModel_link (i : Bool) (I : ℕ) (α : (Fin I → Fin d) × (Fin I → Fin d)) :
    segmentModel ρ (link segmentGraph segmentGraph_simple (groupData ρ Bool) i I α) =
      segmentLink ρ i I α := by
  rw [segmentModel, lift_link]

/-- The value of the model on a gauge transformation. -/
theorem segmentModel_gauge (ξ : ⨂[ℂ] _ : Bool, MonoidAlgebra ℂ K) :
    segmentModel ρ (gauge segmentGraph segmentGraph_simple (groupData ρ Bool) ξ) =
      segmentGauge ξ := by
  rw [segmentModel, lift_gauge]

end Hopf.LatticeAlgebra
