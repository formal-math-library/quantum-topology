/-
The toric code on the half space has one ground state.
-/
import Canon.Lemmas.FurtherTheory.WalkerWang.ClosedLabellings

/-!
# The ground state of the toric code on the half space is unique

A state that satisfies the vertex terms sees a matrix unit of a volume only if both of its
configurations are admissible. If they agree near the edge of the volume, they differ by a closed
labelling with finitely many signs, that is by loops, which the plaquette terms absorb; and the
diagonal matrix units of any two admissible configurations have the same value, as the two differ
inside the volume by loops again. So the values of a state on the local operators are known.

## Main results

* `eq_of_isState`: two states of the quasi-local algebra with value one at all vertex and plaquette
  terms of the toric code on the half space are equal.
-/

namespace FurtherTheory.WalkerWang

open HigherFusion.WalkerWang HalfSpaceLattice LatticeConjectures LatticeConjectures.SignModel
  Quantum.Lattice

/-! ### Sites and configurations -/

/-- Every site belongs to a node over its point. -/
theorem exists_mem_nodeSites (s : Site) :
    ∃ x : Node, x.1 = sitePoint s ∧ s ∈ nodeSites exampleLattice x := by
  classical
  have key : ∀ (x : Node) (e : End), exampleLattice.IsEndAt x e →
      Sum.inl (endEdge x e) ∈ nodeSites exampleLattice x := fun x e he =>
    Finset.mem_insert_of_mem (Finset.mem_image_of_mem _
      (Finset.mem_filter.2 ⟨Finset.mem_univ _, he⟩))
  rcases s with (⟨p, d⟩ | ⟨p, k⟩) | x
  · exact ⟨⟨p, exampleLattice.nodeOf p (d, true)⟩, rfl,
      key _ (Sum.inl (d, true)) ⟨fun h => by simp at h, rfl⟩⟩
  · have hk := k.isLt
    have h := key ⟨p, ⟨k, by omega⟩⟩ (Sum.inr true) (by
      change (k : ℕ) + 1 < nodeCount p
      omega)
    have he : endEdge ⟨p, ⟨k, by omega⟩⟩ (Sum.inr true) = Sum.inr ⟨p, k⟩ := by
      simp only [endEdge, if_true, Sum.inr.injEq, Sigma.mk.inj_iff, heq_eq_eq, true_and,
        Fin.ext_iff]
      omega
    rw [he] at h
    exact ⟨_, rfl, h⟩
  · exact ⟨x, rfl, Finset.mem_insert_self _ _⟩

variable {Λ X : Finset Site}

/-- At the sites of a node where a configuration is admissible it is that of its labels. -/
theorem eq_toricConfig_of_isAdmissibleAt {x : Node} (hX : nodeSites exampleLattice x ⊆ Λ)
    {c : ∀ y : Λ, Fin (localDim (signTheory false) y)}
    (hc : IsAdmissibleAt exampleLattice (signTheory false) c x) {s : Site}
    (hs : s ∈ nodeSites exampleLattice x) :
    c ⟨s, hX hs⟩ = toricConfig (labelling c) Λ ⟨s, hX hs⟩ := by
  classical
  rcases Finset.mem_insert.1 hs with rfl | hs'
  · have hst := stateOn_node_eq c (labelling c) hX hc (isClosedAt_labelling hX hc) fun _ _ => rfl
    rw [nodeState, dif_pos (hX hs), nodeState, dif_pos (hX hs)] at hst
    exact (Fintype.equivFin _).symm.injective (Option.some.inj hst)
  · obtain ⟨e, -, rfl⟩ := Finset.mem_image.1 hs'
    exact apply_eq_of_flowLabel_eq (S := exampleLattice) (hX hs)
      (flowLabel_toricConfig (labelling c) _ (hX hs)).symm

/-! ### Flips of matrix units -/

/-- A flip moves the row of a matrix unit. -/
theorem flipOp_mul_matrixUnit (f : Edge → ℤˣ)
    (u v : ∀ y : X, Fin (localDim (signTheory false) y)) :
    flipOp f X * matrixUnit X u v = matrixUnit X (flipped f u) v := by
  classical
  refine opMatrix_injective (Matrix.ext fun a b => ?_)
  rw [(opMatrix_mul_flipOp f _ a b).2, opMatrix_matrixUnit, opMatrix_matrixUnit,
    Matrix.single_apply, Matrix.single_apply]
  refine if_congr (and_congr_left fun _ => ?_) rfl rfl
  exact ⟨fun h => by rw [h, flipped_flipped], fun h => by rw [← h, flipped_flipped]⟩

/-- A flip moves the column of a matrix unit. -/
theorem matrixUnit_mul_flipOp (f : Edge → ℤˣ)
    (u v : ∀ y : X, Fin (localDim (signTheory false) y)) :
    matrixUnit X u v * flipOp f X = matrixUnit X u (flipped f v) := by
  have h := congrArg star (flipOp_mul_matrixUnit f v u)
  rwa [star_mul, (flipOp_involution f).2, star_matrixUnit, star_matrixUnit] at h

/-- Flips around an operator of a smaller volume act there. -/
theorem flipOp_includeOp_flipOp (f : Edge → ℤˣ) (h : X ⊆ Λ)
    (t : VolumeOp (localDim (signTheory false)) X) :
    flipOp f Λ * includeOp h t * flipOp f Λ = includeOp h (flipOp f X * t * flipOp f X) := by
  classical
  refine opMatrix_injective (Matrix.ext fun a b => ?_)
  rw [(opMatrix_mul_flipOp f _ a b).1, (opMatrix_mul_flipOp f _ a _).2, opMatrix_includeOp,
    opMatrix_includeOp, (opMatrix_mul_flipOp f _ _ _).1, (opMatrix_mul_flipOp f _ _ _).2]
  refine if_congr (forall₂_congr fun i _ => ?_) rfl rfl
  have hc : ∀ c : ∀ y : Λ, Fin (localDim (signTheory false) y),
      Fintype.equivFin _ (siteFlip f i ((Fintype.equivFin _).symm (flipped f c i))) = c i :=
    fun c => congrFun (flipped_flipped f c) i
  refine ⟨fun hh => by rw [← hc a, hh, hc b], fun hh => ?_⟩
  exact congrArg (fun z => Fintype.equivFin _ (siteFlip f i ((Fintype.equivFin _).symm z))) hh

/-- A vertex term kills the matrix units whose row or column is not admissible. -/
theorem vertexTerm_mul_matrixUnit {x : Node} (hX : nodeSites exampleLattice x ⊆ Λ)
    {u : ∀ y : Λ, Fin (localDim (signTheory false) y)}
    (hu : ¬ IsAdmissibleAt exampleLattice (signTheory false) u x)
    (v : ∀ y : Λ, Fin (localDim (signTheory false) y)) :
    includeOp hX (vertexTerm exampleLattice (signTheory false) x) * matrixUnit Λ u v = 0 ∧
      matrixUnit Λ v u * includeOp hX (vertexTerm exampleLattice (signTheory false) x) = 0 := by
  classical
  have hmul : ∀ a b : VolumeOp (localDim (signTheory false)) Λ,
      opMatrix (a * b) = opMatrix a * opMatrix b := map_mul _
  have h0 : opMatrix (0 : VolumeOp (localDim (signTheory false)) Λ) = 0 := map_zero _
  constructor <;> refine opMatrix_injective (Matrix.ext fun a b => ?_) <;>
    rw [hmul, Matrix.mul_apply, h0] <;> refine Finset.sum_eq_zero fun w _ => ?_ <;>
    rw [opMatrix_matrixUnit, Matrix.single_apply] <;> split_ifs with h
  · rw [← h.1, (opMatrix_includeOp_vertexTerm_toric hX a _).2 fun h => hu h.1, zero_mul]
  · rw [mul_zero]
  · rw [← h.2, (opMatrix_includeOp_vertexTerm_toric hX u b).2 fun h' =>
      hu (by rw [h'.2]; exact h'.1), mul_zero]
  · rw [zero_mul]

/-! ### Ground states -/

variable {A : Type*} [CStarAlgebra A]
  {ι : ∀ X : Finset Site, VolumeOp (localDim (signTheory false)) X →⋆ₐ[ℂ] A}

/-- A product of loops before an operator is absorbed by the plaquette terms. -/
theorem apply_flipOp_mul (hι : IsQuasiLocalAlgebra (localDim (signTheory false)) ι)
    {ω : A →ₗ[ℂ] ℂ} (hω : CStarAlgebra.IsState ω)
    (hB : ∀ P, ω (ι _ (plaquetteTerm exampleLattice (signTheory false) (signBraiding false) P)) = 1)
    (F : Finset Plaquette) (hF : ∀ P ∈ F, plaquetteSites exampleLattice P ⊆ Λ) (a : A) :
    ω (ι Λ (flipOp (∏ P ∈ F, loopFlip P (-1)) Λ) * a) = ω a := by
  classical
  induction F using Finset.induction_on generalizing a with
  | empty => simp [flipOp_one]
  | insert P F hPF ih =>
    have hsub := hF P (Finset.mem_insert_self P F)
    rw [Finset.prod_insert hPF, ← flipOp_mul, map_mul (ι Λ), mul_assoc,
      ← (hω.apply_compress ((isStarProjection_plaquetteTerm _ _ _ P).map (ι _)) (hB P) _).1,
      ← hι.apply_includeOp hsub (plaquetteTerm exampleLattice _ (signBraiding false) P),
      ← mul_assoc, ← map_mul, plaquetteTerm_mul_flipOp, hι.apply_includeOp,
      (hω.apply_compress ((isStarProjection_plaquetteTerm _ _ _ P).map (ι _)) (hB P) _).1]
    exact ih (fun Q hQ => hF Q (Finset.mem_insert_of_mem hQ)) a

/-- **The values of a ground state on matrix units.** Let a volume consist of the sites of the nodes
of a box. If two configurations there agree at the sites of all nodes off the box, then either every
ground state vanishes on their matrix unit, or every ground state has there its value at the
configuration without signs. -/
theorem matrixUnit_dichotomy (hι : IsQuasiLocalAlgebra (localDim (signTheory false)) ι)
    {p q : Point} (hΛ : ∀ s, s ∈ Λ ↔ ∃ x : Node, x.1 ∈ Finset.Icc p q ∧
      s ∈ nodeSites exampleLattice x) {u v : ∀ y : Λ, Fin (localDim (signTheory false) y)}
    (huv : ∀ x : Node, x.1 ∉ Finset.Icc p q → ∀ y : Λ, (y : Site) ∈ nodeSites exampleLattice x →
      u y = v y) :
    (∀ ω : A →ₗ[ℂ] ℂ, CStarAlgebra.IsState ω →
      (∀ x, ω (ι _ (vertexTerm exampleLattice (signTheory false) x)) = 1) →
      ω (ι Λ (matrixUnit Λ u v)) = 0) ∨
    ∀ ω : A →ₗ[ℂ] ℂ, CStarAlgebra.IsState ω →
      (∀ P, ω (ι _ (plaquetteTerm exampleLattice (signTheory false) (signBraiding false) P)) = 1) →
      ω (ι Λ (matrixUnit Λ u v)) =
        ω (ι Λ (matrixUnit Λ (toricConfig 1 Λ) (toricConfig 1 Λ))) := by
  classical
  have hsub : ∀ x : Node, x.1 ∈ Finset.Icc p q → nodeSites exampleLattice x ⊆ Λ :=
    fun x hx s hs => (hΛ s).2 ⟨x, hx, hs⟩
  by_cases hu : ∀ x : Node, x.1 ∈ Finset.Icc p q →
    IsAdmissibleAt exampleLattice (signTheory false) u x
  swap
  · push Not at hu
    obtain ⟨x, hx, hux⟩ := hu
    refine Or.inl fun ω hω hA => ?_
    rw [← (hω.apply_compress ((isStarProjection_vertexTerm _ _ x).map (ι _)) (hA x) _).1,
      ← hι.apply_includeOp (hsub x hx) (vertexTerm _ _ x), ← map_mul,
      (vertexTerm_mul_matrixUnit _ hux _).1, map_zero, map_zero]
  by_cases hv : ∀ x : Node, x.1 ∈ Finset.Icc p q →
    IsAdmissibleAt exampleLattice (signTheory false) v x
  swap
  · push Not at hv
    obtain ⟨x, hx, hvx⟩ := hv
    refine Or.inl fun ω hω hA => ?_
    rw [← (hω.apply_compress ((isStarProjection_vertexTerm _ _ x).map (ι _)) (hA x) _).2,
      ← hι.apply_includeOp (hsub x hx) (vertexTerm _ _ x), ← map_mul,
      (vertexTerm_mul_matrixUnit _ hvx _).2, map_zero, map_zero]
  refine Or.inr fun ω hω hB => ?_
  have hconf : ∀ c : ∀ y : Λ, Fin (localDim (signTheory false) y), (∀ x : Node,
      x.1 ∈ Finset.Icc p q → IsAdmissibleAt exampleLattice (signTheory false) c x) →
      c = toricConfig (labelling c) Λ := fun c hc => funext fun ⟨s, hs⟩ => by
    obtain ⟨x, hx, h⟩ := (hΛ s).1 hs
    exact eq_toricConfig_of_isAdmissibleAt (hsub x hx) (hc x hx) h
  -- the two configurations differ by loops
  have hout : ∀ e : Edge, Sum.inl e ∉ Λ → (labelling v * labelling u) e = 1 := fun e he => by
    simp only [Pi.mul_apply, labelling, flowLabel, dif_neg he]
    exact Int.units_mul_self _
  have hfar : ∀ x : Node, x.1 ∉ Finset.Icc p q → ∀ e ∈ exampleLattice.ends x,
      (labelling v * labelling u) (endEdge x e) = 1 := fun x hx e he => by
    by_cases h : Sum.inl (endEdge x e) ∈ Λ
    · have := huv x hx ⟨_, h⟩ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ he))
      rw [Pi.mul_apply, show labelling u (endEdge x e) = labelling v (endEdge x e) from
        flowLabel_congr_site h this]
      exact Int.units_mul_self _
    · exact hout _ h
  obtain ⟨F, hF⟩ := exists_eq_prod_loopFlip (f := labelling v * labelling u)
    ((Λ.finite_toSet.preimage Sum.inl_injective.injOn).subset fun e he => by
      by_contra h
      exact he (hout e h))
    fun x => by
      by_cases hx : x.1 ∈ Finset.Icc p q
      · exact (isClosedAt_labelling (hsub x hx) (hv x hx)).mul
          (isClosedAt_labelling (hsub x hx) (hu x hx))
      · exact Finset.prod_eq_one (hfar x hx)
  have hflip : flipped (labelling v * labelling u) v = u := calc
    _ = flipped (labelling v * labelling u) (toricConfig (labelling v) Λ) := by rw [← hconf v hv]
    _ = toricConfig (labelling v * (labelling v * labelling u)) Λ :=
      funext (flipped_toricConfig _ _)
    _ = toricConfig (labelling u) Λ := by
      rw [← mul_assoc, show labelling v * labelling v = 1 from
        funext fun e => Int.units_mul_self _, one_mul]
    _ = u := (hconf u hu).symm
  have hU : Λ ⊆ Λ ∪ F.biUnion (plaquetteSites exampleLattice) := Finset.subset_union_left
  have hrow : ω (ι Λ (matrixUnit Λ u v)) = ω (ι Λ (matrixUnit Λ v v)) := by
    have h : ι Λ (flipOp (labelling v * labelling u) Λ) = ι _ (flipOp (labelling v * labelling u)
        (Λ ∪ F.biUnion (plaquetteSites exampleLattice))) := by
      rw [← hι.apply_includeOp hU, includeOp_flipOp hU]
      rintro ⟨e | x, hy⟩ hy'
      · exact hout e hy'
      · exact hfar x fun hx => hy' ((hΛ _).2 ⟨x, hx, Finset.mem_insert_self _ _⟩)
    nth_rw 1 [← hflip]
    rw [← flipOp_mul_matrixUnit, map_mul, h, hF]
    exact apply_flipOp_mul hι hω hB F (fun P hP s hs => Finset.mem_union_right _
      (Finset.mem_biUnion.2 ⟨P, hP, hs⟩)) _
  rw [hrow]
  -- the second one differs from that without signs by loops
  obtain ⟨G, hG⟩ := exists_isTrivialAt_mul_prod_loopFlip (u := p) (v := q)
    fun x hx => isClosedAt_labelling (hsub x hx) (hv x hx)
  have hloop : flipped (∏ P ∈ G, loopFlip P (-1)) v = toricConfig 1 Λ := by
    nth_rw 1 [hconf v hv]
    refine funext fun ⟨s, hs⟩ => ?_
    have ht : IsTrivialAt (labelling v * ∏ P ∈ G, loopFlip P (-1)) s := by
      obtain ⟨x, hx, h⟩ := (hΛ s).1 hs
      rcases Finset.mem_insert.1 h with rfl | h
      · exact hG _ hx
      · obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 h
        exact hG (Sum.inr x) hx e he
    rw [flipped_toricConfig, ← one_mul (labelling v * _), ← flipped_toricConfig,
      flipped_apply_of_isTrivialAt _ ht]
  have hU' : Λ ⊆ Λ ∪ G.biUnion (plaquetteSites exampleLattice) := Finset.subset_union_left
  rw [← apply_flipOp_conj hι hω hB G (fun P hP s hs => Finset.mem_union_right Λ
      (Finset.mem_biUnion.2 ⟨P, hP, hs⟩)), ← hι.apply_includeOp hU', ← map_mul, ← map_mul,
    flipOp_includeOp_flipOp, flipOp_mul_matrixUnit, matrixUnit_mul_flipOp, hι.apply_includeOp,
    hloop]

/-- **The ground state of the toric code on the half space is unique.** -/
theorem eq_of_isState (hι : IsQuasiLocalAlgebra (localDim (signTheory false)) ι)
    {ω ω' : A →ₗ[ℂ] ℂ} (hω : CStarAlgebra.IsState ω) (hω' : CStarAlgebra.IsState ω')
    (hA : ∀ x, ω (ι _ (vertexTerm exampleLattice (signTheory false) x)) = 1)
    (hB : ∀ P, ω (ι _ (plaquetteTerm exampleLattice (signTheory false) (signBraiding false) P)) = 1)
    (hA' : ∀ x, ω' (ι _ (vertexTerm exampleLattice (signTheory false) x)) = 1)
    (hB' : ∀ P,
      ω' (ι _ (plaquetteTerm exampleLattice (signTheory false) (signBraiding false) P)) = 1) :
    ω = ω' := by
  classical
  have hcont : ∀ {φ : A →ₗ[ℂ] ℂ}, CStarAlgebra.IsState φ → Continuous φ := fun {φ} h =>
    AddMonoidHomClass.continuous_of_bound φ 1 fun a => by simpa using h.norm_apply_le a
  refine LinearMap.ext (congrFun (Continuous.ext_on hι.dense (hcont hω) (hcont hω') ?_))
  rintro _ ⟨_, ⟨X, rfl⟩, a, rfl⟩
  -- a box round the volume
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ s ∈ X, |(sitePoint s).1| ≤ N ∧ |(sitePoint s).2.1| ≤ N ∧
      (sitePoint s).2.2 ≤ N := by
    refine ⟨∑ s ∈ X, ((sitePoint s).1.natAbs + (sitePoint s).2.1.natAbs + (sitePoint s).2.2),
      fun s hs => ?_⟩
    have hle := Finset.single_le_sum (f := fun s : Site =>
      (sitePoint s).1.natAbs + (sitePoint s).2.1.natAbs + (sitePoint s).2.2)
      (fun _ _ => Nat.zero_le _) hs
    simp only [abs_le]
    omega
  set Q : Finset Point := Finset.Icc (-N - 1, -N - 1, 0) (N + 1, N + 1, N + 1) with hQ
  set Λ : Finset Site := (Q.sigma fun _ => Finset.univ).biUnion (nodeSites exampleLattice) with hΛ'
  have hΛ : ∀ s, s ∈ Λ ↔ ∃ x : Node, x.1 ∈ Q ∧ s ∈ nodeSites exampleLattice x := fun s => by
    simp [hΛ']
  have hnear : ∀ x : Node, ∀ s ∈ X, s ∈ nodeSites exampleLattice x → x.1 ∈ Q := fun x s hs h => by
    obtain ⟨h₁, h₂, h₃⟩ := sitePoint_nodeSites exampleLattice x h
    obtain ⟨k₁, k₂, k₃⟩ := hN s hs
    simp only [abs_le] at h₁ h₂ h₃ k₁ k₂
    simp only [hQ, Finset.mem_Icc, Prod.le_def]
    omega
  have hX : X ⊆ Λ := fun s hs => by
    obtain ⟨x, -, hx⟩ := exists_mem_nodeSites s
    exact (hΛ s).2 ⟨x, hnear x s hs hx, hx⟩
  have key : ∀ u v : ∀ y : Λ, Fin (localDim (signTheory false) y),
      (∀ y : Λ, (y : Site) ∉ X → u y = v y) → ∃ t : ℂ,
        ω (ι Λ (matrixUnit Λ u v)) =
          t * ω (ι Λ (matrixUnit Λ (toricConfig 1 Λ) (toricConfig 1 Λ))) ∧
        ω' (ι Λ (matrixUnit Λ u v)) =
          t * ω' (ι Λ (matrixUnit Λ (toricConfig 1 Λ) (toricConfig 1 Λ))) := fun u v h => by
    rcases matrixUnit_dichotomy hι hΛ (u := u) (v := v)
      fun x hx y hy => h y fun hy' => hx (hnear x y hy' hy) with h | h
    · exact ⟨0, by rw [h ω hω hA, zero_mul], by rw [h ω' hω' hA', zero_mul]⟩
    · exact ⟨1, by rw [h ω hω hB, one_mul], by rw [h ω' hω' hB', one_mul]⟩
  -- the value at the configuration without signs is determined by the sum over all of them
  have hsum : ∀ {φ : A →ₗ[ℂ] ℂ}, CStarAlgebra.IsState φ →
      ∑ u, φ (ι Λ (matrixUnit Λ u u)) = 1 := fun {φ} h => by
    rw [← map_sum, ← map_sum, sum_matrixUnit_self, map_one, h.apply_one]
  have hone : ω (ι Λ (matrixUnit Λ (toricConfig 1 Λ) (toricConfig 1 Λ))) =
      ω' (ι Λ (matrixUnit Λ (toricConfig 1 Λ) (toricConfig 1 Λ))) := by
    choose t ht ht' using fun u => key u u fun _ _ => rfl
    have h := hsum hω
    have h' := hsum hω'
    rw [Finset.sum_congr rfl fun u _ => ht u, ← Finset.sum_mul] at h
    rw [Finset.sum_congr rfl fun u _ => ht' u, ← Finset.sum_mul] at h'
    exact mul_left_cancel₀ (left_ne_zero_of_mul_eq_one h) (h.trans h'.symm)
  rw [← hι.apply_includeOp hX, eq_sum_opMatrix_smul_matrixUnit (includeOp hX a)]
  simp only [map_sum, map_smul]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  by_cases h : ∀ y : Λ, (y : Site) ∉ X → u y = v y
  · obtain ⟨t, ht, ht'⟩ := key u v h
    rw [ht, ht', hone]
  · rw [opMatrix_includeOp, if_neg h, zero_smul, zero_smul]

end FurtherTheory.WalkerWang
