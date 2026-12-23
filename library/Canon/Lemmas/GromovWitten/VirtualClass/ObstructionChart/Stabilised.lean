/-
The chart of the residues with more obstructions.
-/
import Canon.Lemmas.GromovWitten.CurveBundle.SideSum
import Canon.Lemmas.GromovWitten.FixedMaps.TorusBundleClasses
import Canon.Lemmas.GromovWitten.VirtualClass.FibreResidue
import Canon.Lemmas.GromovWitten.VirtualClass.ObstructionChart.Enlarge
import Canon.Lemmas.GromovWitten.VirtualClass.ObstructionChart.EveryChart
import Canon.Lemmas.GromovWitten.VirtualClass.ObstructionChart.Graph

/-!
# More obstructions

The obstructions of the chart of the residues at the fixed maps with a graph can be embedded in a
larger bundle.  Every bundle on which the torus acts without fixed vectors can be added to the
deformations and to the obstructions.

## Main definitions

* `GromovWitten.FixedMaps.stabilisedChart`: the chart of the residues with a further summand.

## Main results

* `GromovWitten.FixedMaps.isOfMaps_stabilisedChart`: it belongs to the obstruction theory of the
  maps.
-/

open Function Set Topology StableMappingClass.Moduli StableMappingClass.Recon
open GromovWitten.TorusKnotBrane GromovWitten.VertexChart GromovWitten.CurveBundle
open scoped Nat

noncomputable section

namespace GromovWitten.FixedMaps

/-- The action on the summands from the factor `v`. -/
def TorusBundle.partAction {V : Type} {g n : V → ℕ} (N : TorusBundle g n) (k : N.index → ℤ)
    (v : V) : (N.part v).TorusAction fun i => k i.1.1 :=
  .pi fun i : {i // N.vertex i = v} => .character _ (k i.1)

variable {g d a b e : ℕ} {hd : 0 < d} {Γ : FixedGraph g d 0 a b e}
  (ρ : ∀ v, (graphVertex hd Γ v).FibreResidue)
  (N : TorusBundle (fun v => (Γ.genus v : ℕ)) (numPoints Γ ![])) (k : N.index → ℤ)

variable (hd) in
/-- The deformations with a further summand. -/
abbrev stabilisedDeformations :=
  sides (fun v => (graphVertex hd Γ v).bundle.sum (N.part v))
    (sum_weight_pos (fun v => (graphVertex hd Γ v).weight_pos) fun _ _ => one_pos)
      (two_lt_numPoints Γ ![])

variable (hd) in
/-- The action of the torus on them. -/
abbrev stabilisedAction : (stabilisedDeformations hd N).LinearAction :=
  torusAction _ _ fun v => (TorusAction.dilation (graphVertex hd Γ v).bundle
    (if v.isRight then -1 else 1)).sum (N.partAction k v)

variable (d) in
/-- The obstructions with a further summand. -/
abbrev stabilisedForms :=
  sides (fun v => ((hodgeBundle (Γ.genus v) (numPoints Γ ![] v)).dual.power (d !)).sum (N.part v))
    (sum_weight_pos (fun _ _ => Nat.mul_pos d.factorial_pos one_pos) fun _ _ => one_pos)
      (two_lt_numPoints Γ ![])

variable (d) in
/-- The action of the torus on them. -/
abbrev stabilisedFormsAction : (stabilisedForms d N).LinearAction :=
  torusAction _ _ fun v => (TorusAction.dilation ((hodgeBundle (Γ.genus v)
    (numPoints Γ ![] v)).dual.power (d !)) (if v.isRight then -1 else 1)).sum (N.partAction k v)

/-- The residues, together with the identity of the further summand. -/
def stabilisedResidue : C((stabilisedDeformations hd N).Total, (stabilisedForms d N).Total) :=
  sidesMap _ _ _ fun v => ((ρ v).sumId (N.part v)).total (two_lt_numPoints Γ ![] v)

variable (hd) in
/-- The deformations as vectors of the larger bundle. -/
abbrev stabilisedInclusion :
    C((graphDeformations hd Γ).Total, (stabilisedDeformations hd N).Total) :=
  sidesInl (fun v => (graphVertex hd Γ v).bundle) N.part (fun v => (graphVertex hd Γ v).weight_pos)
    (fun _ _ => one_pos) (two_lt_numPoints Γ ![])

private theorem stabilizerCard_stabilisedInclusion (x : (graphDeformations hd Γ).Total) :
    (stabilisedDeformations hd N).stabilizerCard (stabilisedInclusion hd N x) =
      (graphDeformations hd Γ).stabilizerCard x :=
  stabilizerCard_sidesInl ..

private theorem stabilisedInclusion_act (t : ℂˣ) (x : (graphDeformations hd Γ).Total) :
    stabilisedInclusion hd N ((graphDeformationAction hd Γ).act t x) =
      (stabilisedAction hd N k).act t (stabilisedInclusion hd N x) := by
  have h := torusAction_dilation (V := fun v => (graphVertex hd Γ v).bundle)
    (fun v => (graphVertex hd Γ v).weight_pos) (two_lt_numPoints Γ ![])
  exact (congrArg (fun σ : (graphDeformations hd Γ).LinearAction =>
    stabilisedInclusion hd N (σ.act t x)) h.symm).trans (sidesInl_act ..)

private theorem stabilisedInclusion_zero (c) :
    stabilisedInclusion hd N ((graphDeformations hd Γ).zero c) =
      (stabilisedDeformations hd N).zero c :=
  sidesInl_zero ..

/-- The residues of the chart of the residues with a further summand. -/
def stabilisedEnlargement (hk : ∀ i, k i ≠ 0) : (residueObstructionChart hd Γ).Enlargement
    (stabilisedAction hd N k) (stabilisedFormsAction d N k) (stabilisedResidue ρ N) where
  eq_zero_of_act x h := by
    refine mem_range_zero_of_torusAction _ _ _ (fun v i => ?_) h
    rcases i with i | i
    · refine mul_ne_zero ?_ (Nat.cast_ne_zero.2 ((graphVertex hd Γ v).weight_pos i).ne')
      split_ifs <;> decide
    · exact hk _
  proj_apply x := proj_sidesMap _ _ _ (fun v y => ((ρ v).sumId (N.part v)).proj_total _ y) x
  apply_act t x := by
    refine sidesMap_torusAction _ _ _ _ _ (fun v y => ?_) x
    obtain ⟨C, y, rfl⟩ := y.exists_mk
    exact congrArg Total.mk (Prod.ext ((ρ v).dilate_toFun C _ y.1) rfl)
  inclusion := stabilisedInclusion hd N
  retraction := sidesFst (fun v => (graphVertex hd Γ v).bundle) N.part
    (fun v => (graphVertex hd Γ v).weight_pos) (fun _ _ => one_pos) (two_lt_numPoints Γ ![])
  retraction_inclusion x := sidesFst_sidesInl (fun v => (graphVertex hd Γ v).bundle) N.part
    (fun v => (graphVertex hd Γ v).weight_pos) (fun _ _ => one_pos) (two_lt_numPoints Γ ![]) x
  inclusion_act t x := stabilisedInclusion_act (hd := hd) N k t x
  inclusion_zero c := stabilisedInclusion_zero (hd := hd) N c
  stabilizerCard_inclusion x := stabilizerCard_stabilisedInclusion (hd := hd) N x
  mem_range_zero_iff x := by
    refine (sidesMap_sumId_mem_range_zero N.part (fun v => (graphVertex hd Γ v).weight_pos)
      (fun _ _ => Nat.mul_pos d.factorial_pos one_pos) (fun _ _ => one_pos) (two_lt_numPoints Γ ![])
        (fun v => (ρ v).toFibreMap)).trans (exists_congr fun y => and_congr_right fun _ => ?_)
    rw [← sideResidue_eq_sidesMap]
    rfl

/-- **The chart of the residues with a further summand** in the deformations and in the
obstructions, where the torus acts by the weights `k`. -/
def stabilisedChart (hk : ∀ i, k i ≠ 0) : GraphObstructionChart hd Γ :=
  (stabilisedEnlargement ρ N k hk).toChart

/-- The Euler class of the further summand. -/
private abbrev partEuler :=
  (torusAction (V := N.part) (fun _ _ => one_pos) (two_lt_numPoints Γ ![]) (N.partAction k)).euler

variable (hd) in
private theorem euler_stabilisedAction : (stabilisedAction hd N k).euler =
    (graphDeformationAction hd Γ).euler * partEuler N k := by
  have h := torusAction_dilation (V := fun v => (graphVertex hd Γ v).bundle)
    (fun v => (graphVertex hd Γ v).weight_pos) (two_lt_numPoints Γ ![])
  exact (euler_torusAction_sum ..).trans (congrArg (fun σ : (graphDeformations hd Γ).LinearAction =>
    σ.euler * partEuler N k) h)

variable (d) in
private theorem euler_stabilisedFormsAction : (stabilisedFormsAction d N k).euler =
    (sideFormsAction (two_lt_numPoints Γ ![]) d.factorial_pos).euler * partEuler N k := by
  have h := torusAction_dilation (V := fun v => (hodgeBundle (Γ.genus v)
    (numPoints Γ ![] v)).dual.power (d !)) (fun _ _ => Nat.mul_pos d.factorial_pos one_pos)
      (two_lt_numPoints Γ ![])
  exact (euler_torusAction_sum ..).trans (congrArg (fun σ : (sideForms (two_lt_numPoints Γ ![])
    d.factorial_pos).LinearAction => σ.euler * partEuler N k) h)

private theorem mul_eq_of_commute {R : Type*} [Ring R] {x y z a b : R} (h : x * a = y * b)
    (ha : Commute a z) (hb : Commute b z) : x * z * a = y * z * b := by
  rw [mul_assoc, ← ha.eq, ← mul_assoc, h, mul_assoc, hb.eq, ← mul_assoc]

/-- **The chart belongs to the obstruction theory of the maps.** -/
theorem isOfMaps_stabilisedChart (hk : ∀ i, k i ≠ 0) : (stabilisedChart ρ N k hk).IsOfMaps := by
  intro t ht
  have h := isOfMaps_residueObstructionChart hd Γ t ht
  have h1 : (stabilisedChart ρ N k hk).action.euler =
      (residueObstructionChart hd Γ).action.euler * partEuler N k := euler_stabilisedAction hd N k
  have h2 : (stabilisedChart ρ N k hk).obstructionAction.euler =
      (residueObstructionChart hd Γ).obstructionAction.euler * partEuler N k :=
    euler_stabilisedFormsAction d N k
  have h3 : (stabilisedChart ρ N k hk).power = (residueObstructionChart hd Γ).power := rfl
  rw [h1, h2, h3, eval_mul_algebraMap, eval_mul_algebraMap, map_mul, map_mul]
  exact mul_eq_of_commute h (IsEvenClass.commute (Subtype.prop _) _)
    (IsEvenClass.commute (Subtype.prop _) _)

end GromovWitten.FixedMaps
