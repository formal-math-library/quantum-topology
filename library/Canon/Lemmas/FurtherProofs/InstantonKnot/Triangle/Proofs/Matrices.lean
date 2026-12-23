/-
The surgery triangle from the matrices of the three bordisms.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.NumbersValues
import Canon.Lemmas.FurtherProofs.InstantonKnot.Euler.Diffeomorphism
import Canon.Lemmas.FurtherProofs.InstantonKnot.Parity.Official
import Canon.Lemmas.FurtherProofs.InstantonKnot.Triangle.ChainMaps
import Canon.Lemmas.FurtherProofs.InstantonKnot.Triangle.Proofs.Slices
import Canon.Lemmas.FurtherProofs.SurgeryFrame.Proofs.OrientedFrame

/-!
# The surgery triangle from matrices

The values of a bordism with one end on each side are those of the map of the homologies which
belongs to its matrix, up to a factor.  So the exactness of the surgery triangle is a statement on
matrices.

## Main definition

* `FurtherProofs.InstantonKnot.Numbers.IsExact D X X'`: the maps of two bordisms are exact.

## Main results

* `FurtherProofs.InstantonKnot.Numbers.exists_eq_smul_homologyMap`: the map of a bordism.
* `FurtherProofs.InstantonKnot.Numbers.triangleLaw`: the surgery triangle.
-/

open scoped Manifold ContDiff
open Set Function Module InstantonFloer.Admissible FurtherProofs.AdmissibleFloer

noncomputable section

namespace FurtherProofs.InstantonKnot

theorem finiteOrder_unit : finiteOrder Unit = 0 := funext fun i =>
  Nat.lt_one_iff.1 ((Finite.equivFin Unit i).isLt.trans_eq Nat.card_unique)

namespace Numbers

variable (D : Numbers) (ρ : ∀ N : FloerSlice, N.Retraction) {N N' N'' : FloerSlice}
  {X : Bordism (fun _ : Unit => N) fun _ : Unit => N'}
  {X' : Bordism (fun _ : Unit => N') fun _ : Unit => N''}

/-- **The map of a bordism** with one end on each side comes from its matrix, up to a factor. -/
theorem exists_eq_smul_homologyMap {c : Entries (fun _ : Unit => N) fun _ : Unit => N'}
    (hc : D.IsMatrix X 0 0 c)
    (h : N'.orientation.differential ∘ₗ c.chainMap = c.chainMap ∘ₗ N.orientation.differential)
    {m : N.homology →ₗ[ℂ] N'.homology} (hm : ∀ x ξ, D.value ρ X x ξ = ξ () (m (x ()))) :
    ∃ a : ℂ, a ≠ 0 ∧ m = a • homologyMap c.chainMap h := by
  obtain ⟨c₀, hc₀, h0⟩ := D.exists_value_eq ρ X
  rw [finiteOrder_unit] at hc₀
  obtain ⟨a, ha, h1⟩ := D.exists_value_eq_mul ρ X.isIsomorphism_refl hc hc₀
  refine ⟨a, ha, LinearMap.ext fun x => sub_eq_zero.1 ?_⟩
  refine (forall_dual_apply_eq_zero_iff ℂ _).1 fun ξ => ?_
  have h2 := (hm (fun _ => x) fun _ => ξ).symm.trans ((h0 _ _).trans (h1 _ _))
  rw [c.value_eq_homologyMap ρ h] at h2
  rw [map_sub, h2, sub_eq_zero]
  exact (map_smul ξ a _).symm

/-- The maps of the bordisms `X` and `X'` are exact at the slice between them, for one choice of
their matrices. -/
def IsExact (X : Bordism (fun _ : Unit => N) fun _ : Unit => N')
    (X' : Bordism (fun _ : Unit => N') fun _ : Unit => N'') : Prop :=
  ∃ (c : Entries (fun _ : Unit => N) fun _ : Unit => N')
    (c' : Entries (fun _ : Unit => N') fun _ : Unit => N'')
    (h : N'.orientation.differential ∘ₗ c.chainMap = c.chainMap ∘ₗ N.orientation.differential)
    (h' : N''.orientation.differential ∘ₗ c'.chainMap = c'.chainMap ∘ₗ N'.orientation.differential),
    D.IsMatrix X 0 0 c ∧ D.IsMatrix X' 0 0 c' ∧
      LinearMap.range (homologyMap c.chainMap h) = LinearMap.ker (homologyMap c'.chainMap h')

variable {D} in
theorem IsExact.range_eq_ker (h : D.IsExact X X') {m : N.homology →ₗ[ℂ] N'.homology}
    (hm : ∀ x ξ, D.value ρ X x ξ = ξ () (m (x ()))) {m' : N'.homology →ₗ[ℂ] N''.homology}
    (hm' : ∀ x ξ, D.value ρ X' x ξ = ξ () (m' (x ()))) :
    LinearMap.range m = LinearMap.ker m' := by
  obtain ⟨c, c', h, h', hc, hc', he⟩ := h
  obtain ⟨a, ha, rfl⟩ := D.exists_eq_smul_homologyMap ρ hc h hm
  obtain ⟨a', ha', rfl⟩ := D.exists_eq_smul_homologyMap ρ hc' h' hm'
  rw [LinearMap.range_smul _ _ ha, LinearMap.ker_smul _ _ ha', he]

open Circuit in
/-- **The surgery triangle from matrices**: it is enough that the maps of the three bordisms are
exact for twisted slices, and that the sum of the indices of real one-forms is odd. -/
theorem triangleLaw (L : OperatorLaws)
    (H : ∀ {N : Fin 3 → FloerSlice} {κ : ℝ × ℂ → (N 0).Space} {f : (N 0).Space → (N 1).Space}
      {ν : ℝ × ℂ → (N 1).Space} {f' : (N 0).Space → (N 2).Space} {ν' : ℝ × ℂ → (N 2).Space}
      {hτ : IsTube (unroll κ)} {ψ : ∀ k, PartialDiffeomorph (𝓡 3) (𝓡 3) (N 0).Space (N k).Space ∞}
      {τ' : ∀ k, Circle × ℂ → (N k).Space} (h : IsTriangle N κ f ν f' ν' hτ ψ τ') {b : Fin 3 → ℝ}
      {T : MetricFrame (𝓡 4) (Circuit hτ) 4} {F : QuaternionBundle T}
      {W : ∀ i, Bordism (fun _ : Unit => N i) fun _ : Unit => N (i + 1)}, h.IsTwisted b →
      h.IsBundle F → h.IsTrace F W →
      (∀ i, Nonempty (N i).data.CriticalClass → ∀ k : Fin 3 → ℤ,
        (∀ j, (W j).HasFormIndex (k j)) → Odd (∑ j, k j)) ∧
      ∀ i, D.IsExact (W i) (W (i + 1))) : TriangleLaw := by
  let V := D.values fun N => (D.nonempty_retraction N).some
  have hA (A : Marked) := SurgeryFrame.nonempty_orientedFrame A.orientation
  refine @triangleLaw_of_exact V (V.basicLaws L hA) (V.gradingLaws hA) fun h _ _ _ _ hb hF hW => ?_
  obtain ⟨h1, h2⟩ := H h hb hF hW
  exact ⟨h1, fun hm i => (h2 i).range_eq_ker _ (hm i) (hm (i + 1))⟩

end Numbers

end FurtherProofs.InstantonKnot
