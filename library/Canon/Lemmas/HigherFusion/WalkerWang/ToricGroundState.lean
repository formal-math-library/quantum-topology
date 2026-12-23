/-
A ground state of the toric code Walker–Wang model on the half space.
-/
import Canon.Lemmas.HigherFusion.WalkerWang.BasisState
import Canon.Lemmas.HigherFusion.WalkerWang.SpoiledState
import Canon.Lemmas.HigherFusion.WalkerWang.ToricPlaquette

/-!
# A ground state of the toric code on the half space

On a finite volume the uniform superposition of the configurations of all products of flips of
finitely many loops is fixed by the vertex terms and by the plaquette terms of these loops.  A limit
of states supported on these vectors is a state with value one at every term.

## Main results

* `HigherFusion.WalkerWang.exists_toric_groundState`: the state.
-/

namespace HigherFusion.WalkerWang

open CombinatorialMapB LatticeConjectures LatticeConjectures.SignModel FusionTheory Quantum.Lattice
open Filter Topology
open scoped ComplexOrder

set_option synthInstance.maxSize 2000

/-- Flips of one loop multiply with their signs. -/
theorem loopFlip_mul (P : Plaquette) (t u : ℤˣ) :
    loopFlip P (t * u) = loopFlip P t * loopFlip P u := by
  funext e
  unfold loopFlip
  by_cases h : ∃ i, e = endEdge (visit exampleLattice P i).node (visit exampleLattice P i).forth <;>
    simp [h]

/-- A loop has no sign off the sites of its plaquette. -/
theorem loopFlip_eq_one (P : Plaquette) (t : ℤˣ) {e : Edge}
    (he : Sum.inl e ∉ plaquetteSites exampleLattice P) : loopFlip P t e = 1 := by
  refine if_neg fun ⟨i, hi⟩ => he (hi ▸ Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, ?_⟩)
  exact Finset.mem_insert_of_mem
    (Finset.mem_image_of_mem _ (visit_mem_ends (S := exampleLattice) P i).2.1)

/-- A flipped loop changes the configuration only at the sites of its plaquette. -/
theorem toricConfig_mul_loopFlip_apply (P : Plaquette) (t : ℤˣ) (lab : Edge → ℤˣ) {X : Finset Site}
    (y : X) (hy : (y : Site) ∉ plaquetteSites exampleLattice P) :
    toricConfig (lab * loopFlip P t) X y = toricConfig lab X y := by
  classical
  obtain ⟨e | x, hyX⟩ := y
  · have h : (lab * loopFlip P t) e = lab e := by
      rw [Pi.mul_apply, loopFlip_eq_one P t hy, mul_one]
    exact congrArg (Fintype.equivFin (SiteState (signTheory true) (Sum.inl e))) h
  · refine congrArg (Fintype.equivFin (SiteState (signTheory true) (Sum.inr x))) ?_
    change semionState (lab * loopFlip P t) x = semionState lab x
    obtain ⟨hE, -, -⟩ := orderedEnds_spec (decide (x.1.2.2 = 0))
      ⟨x.2, x.2.isLt.trans_eq (nodeTotal_eq x.1).symm⟩
    have h : ∀ e ∈ exampleLattice.ends x, loopFlip P t (endEdge x e) = 1 := fun e he =>
      if_neg fun ⟨i, hi⟩ => hy <| by
        rcases eq_visit_of_endEdge_eq P he hi with ⟨hx, -⟩ | ⟨hx, -⟩ <;>
          exact Finset.mem_biUnion.2 ⟨_, Finset.mem_univ _,
            Finset.mem_insert.2 (Or.inl (congrArg Sum.inr hx))⟩
    rw [ends_exampleLattice, hE] at h
    simp only [semionState, Pi.mul_apply,
      h (orderedEnds (decide (x.1.2.2 = 0)) x.2).2.1 (by simp),
      h (orderedEnds (decide (x.1.2.2 = 0)) x.2).2.2 (by simp), mul_one]

variable (F : Finset Plaquette) (Λ : Finset Site)

/-- The labelling of a family of flips. -/
noncomputable def flipsLabelling (σ : F → ℤˣ) : Edge → ℤˣ := ∏ P : F, loopFlip P.1 (σ P)

/-- It is closed at every node. -/
theorem isClosedAt_flipsLabelling (σ : F → ℤˣ) (x : Node) :
    IsClosedAt (flipsLabelling F σ) x :=
  Finset.prod_induction _ (IsClosedAt · x) (fun _ _ h h' => h.mul h')
    (Finset.prod_eq_one fun _ _ => rfl) fun P _ => prod_loopFlip P.1 _ x

/-- One more flip multiplies the signs. -/
theorem flipsLabelling_mul_single (σ : F → ℤˣ) (P : F) (s : ℤˣ) :
    flipsLabelling F (σ * Pi.mulSingle P s) = flipsLabelling F σ * loopFlip P.1 s := by
  classical
  simp only [flipsLabelling, Pi.mul_apply, loopFlip_mul, Finset.prod_mul_distrib]
  congr 1
  rw [Fintype.prod_eq_single P fun Q hQ => ?_, Pi.mulSingle_eq_same]
  rw [Pi.mulSingle_eq_of_ne hQ]
  funext e
  simp [loopFlip]

open scoped Classical in
/-- The uniform superposition over all families of flips. -/
noncomputable def flipsVector (a : ∀ y : Λ, Fin (localDim (signTheory false) y)) : ℂ :=
  ∑ σ : F → ℤˣ, if a = toricConfig (flipsLabelling F σ) Λ then 1 else 0

/-- The superposition is no zero vector. -/
theorem sum_flipsVector_sq_ne_zero : ∑ a, flipsVector F Λ a * flipsVector F Λ a ≠ 0 := by
  classical
  let n : (∀ y : Λ, Fin (localDim (signTheory false) y)) → ℕ := fun a =>
    (Finset.univ.filter fun σ : F → ℤˣ => a = toricConfig (flipsLabelling F σ) Λ).card
  have hn : ∀ a, flipsVector F Λ a = n a := fun a => Finset.sum_boole _ _
  have hpos : 0 < ∑ a, n a * n a := by
    have h0 : 0 < n (toricConfig (flipsLabelling F 1) Λ) :=
      Finset.card_pos.2 ⟨1, Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩⟩
    exact Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨_, Finset.mem_univ _, Nat.mul_pos h0 h0⟩
  simp only [hn, ← Nat.cast_mul, ← Nat.cast_sum]
  exact Nat.cast_ne_zero.2 hpos.ne'

/-- The configuration of a labelling restricts to that of the labelling. -/
theorem toricConfig_restrict (lab : Edge → ℤˣ) {X Λ : Finset Site} (h : X ⊆ Λ) :
    (fun y : X => toricConfig lab Λ ⟨y, h y.2⟩) = toricConfig lab X :=
  funext fun _ => rfl

open scoped Classical in
/-- A column of a plaquette term in a larger volume. -/
theorem includeOp_plaquetteTerm_toric_apply (P : Plaquette)
    (hΛ : plaquetteSites exampleLattice P ⊆ Λ) (lab : Edge → ℤˣ)
    (hlab : ∀ x, IsClosedAt lab x) (a : ∀ y : Λ, Fin (localDim (signTheory false) y)) :
    opMatrix (includeOp hΛ (plaquetteTerm exampleLattice (signTheory false) (signBraiding false) P))
        a (toricConfig lab Λ) =
      2⁻¹ * ∑ s : ℤˣ, if a = toricConfig (lab * loopFlip P s) Λ then 1 else 0 := by
  rw [opMatrix_includeOp, toricConfig_restrict lab hΛ]
  by_cases hout : ∀ y : Λ, (y : Site) ∉ plaquetteSites exampleLattice P → a y = toricConfig lab Λ y
  · rw [if_pos hout, plaquetteTerm_toric_apply P lab fun i => hlab _]
    refine congrArg _ (Finset.sum_congr rfl fun s _ => if_congr ⟨fun h => funext fun y => ?_,
      fun h => ?_⟩ rfl rfl)
    · by_cases hy : (y : Site) ∈ plaquetteSites exampleLattice P
      · exact (congrFun h ⟨y, hy⟩).trans
          (congrFun (toricConfig_restrict (lab * loopFlip P s) hΛ) ⟨y, hy⟩).symm
      · rw [hout y hy, toricConfig_mul_loopFlip_apply P s _ y hy]
    · subst h
      exact toricConfig_restrict _ hΛ
  · rw [if_neg hout, Finset.sum_eq_zero fun s _ => if_neg fun h => hout fun y hy => ?_, mul_zero]
    rw [h, toricConfig_mul_loopFlip_apply P s _ y hy]

/-- The plaquette term of a loop of the family fixes the superposition. -/
theorem plaquetteTerm_mulVec_flipsVector {P : Plaquette} (hP : P ∈ F)
    (hΛ : plaquetteSites exampleLattice P ⊆ Λ) :
    (opMatrix (includeOp hΛ (plaquetteTerm exampleLattice (signTheory false) (signBraiding false)
      P))).mulVec (flipsVector F Λ) = flipsVector F Λ := by
  classical
  funext a
  simp only [Matrix.mulVec, dotProduct, flipsVector, Finset.mul_sum, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have hcol : ∀ σ : F → ℤˣ, opMatrix (includeOp hΛ (plaquetteTerm exampleLattice (signTheory false)
      (signBraiding false) P)) a (toricConfig (flipsLabelling F σ) Λ) =
      2⁻¹ * ∑ s : ℤˣ,
        if a = toricConfig (flipsLabelling F (σ * Pi.mulSingle ⟨P, hP⟩ s)) Λ then 1 else 0 :=
      fun σ => by
    simp only [includeOp_plaquetteTerm_toric_apply Λ P hΛ _ (isClosedAt_flipsLabelling F σ),
      flipsLabelling_mul_single]
  simp only [hcol]
  rw [← Finset.mul_sum, Finset.sum_comm]
  have hre : ∀ s : ℤˣ, (∑ σ : F → ℤˣ,
      if a = toricConfig (flipsLabelling F (σ * Pi.mulSingle ⟨P, hP⟩ s)) Λ then (1 : ℂ) else 0) =
      ∑ σ : F → ℤˣ, if a = toricConfig (flipsLabelling F σ) Λ then 1 else 0 := fun s =>
    Fintype.sum_equiv (Equiv.mulRight (Pi.mulSingle ⟨P, hP⟩ s)) _ _ fun σ => by
      simp only [Equiv.coe_mulRight]
      exact if_congr Iff.rfl rfl rfl
  simp only [hre, Finset.sum_const, Finset.card_univ, Fintype.card_units_int, nsmul_eq_mul]
  ring

/-- Every vertex term fixes the superposition. -/
theorem vertexTerm_mulVec_flipsVector {x : Node} (hΛ : nodeSites exampleLattice x ⊆ Λ) :
    (opMatrix (includeOp hΛ (vertexTerm exampleLattice (signTheory false) x))).mulVec
      (flipsVector F Λ) = flipsVector F Λ := by
  classical
  funext a
  simp only [Matrix.mulVec, dotProduct, flipsVector, Finset.mul_sum, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
  refine Finset.sum_congr rfl fun σ _ => ?_
  set lab := flipsLabelling F σ
  have hadm : IsAdmissibleAt exampleLattice (signTheory false) (toricConfig lab _) x :=
    (isAdmissibleAt_toricConfig lab x subset_rfl).2 (isClosedAt_flipsLabelling F σ x)
  have hdiag : ∀ u, opMatrix (vertexTerm exampleLattice (signTheory false) x) u
      (toricConfig lab _) = if u = toricConfig lab _ then 1 else 0 := fun u => by
    rw [opMatrix, vertexTerm, StarAlgEquiv.symm_apply_apply, Matrix.diagonal_apply]
    split_ifs with h h'
    · rfl
    · exact absurd (h ▸ hadm) h'
    · rfl
  rw [opMatrix_includeOp, toricConfig_restrict lab hΛ, hdiag]
  refine (ite_and _ _ _ _).symm.trans (if_congr ⟨fun h => funext fun y => ?_, fun h => ?_⟩ rfl rfl)
  · by_cases hy : (y : Site) ∈ nodeSites exampleLattice x
    · exact congrFun h.2 ⟨y, hy⟩
    · exact h.1 y hy
  · subst h
    exact ⟨fun _ _ => rfl, toricConfig_restrict _ hΛ⟩

open scoped Classical in
/-- The projection onto the superposition. -/
noncomputable def flipsProjection : VolumeOp (localDim (signTheory false)) Λ :=
  Matrix.toEuclideanCLM (𝕜 := ℂ) ((∑ a, flipsVector F Λ a * flipsVector F Λ a)⁻¹ •
    Matrix.vecMulVec (flipsVector F Λ) (flipsVector F Λ))

/-- It is a projection. -/
theorem isStarProjection_flipsProjection : IsStarProjection (flipsProjection F Λ) := by
  classical
  refine IsStarProjection.map ⟨?_, ?_⟩ _
  · rw [IsIdempotentElem, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
      Matrix.vecMulVec_mul_vecMulVec, Matrix.vecMulVec_smul, smul_smul, smul_smul]
    congr 1
    have h := sum_flipsVector_sq_ne_zero F Λ
    simp only [dotProduct]
    field_simp
  · have hreal : ∀ a, star (flipsVector F Λ a) = flipsVector F Λ a := fun a => by
      simp only [flipsVector, star_sum, apply_ite star, star_one, star_zero]
    rw [IsSelfAdjoint, star_smul, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_vecMulVec,
      star_inv₀, star_sum]
    simp only [star_mul, hreal]
    rw [show star (flipsVector F Λ) = flipsVector F Λ from funext hreal]

/-- An operator that fixes the superposition fixes the projection from the left. -/
theorem mul_flipsProjection {B : VolumeOp (localDim (signTheory false)) Λ}
    (hB : (opMatrix B).mulVec (flipsVector F Λ) = flipsVector F Λ) :
    B * flipsProjection F Λ = flipsProjection F Λ := by
  classical
  refine opMatrix_injective ?_
  rw [show ∀ a b : VolumeOp (localDim (signTheory false)) Λ,
    opMatrix (a * b) = opMatrix a * opMatrix b from map_mul _]
  simp only [flipsProjection, opMatrix, StarAlgEquiv.symm_apply_apply, Algebra.mul_smul_comm,
    Matrix.mul_vecMulVec]
  rw [show (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm B = opMatrix B from rfl, hB]

/-- **A ground state of the toric code.** -/
theorem exists_toric_groundState {A : Type*} [CStarAlgebra A]
    {ι : ∀ X : Finset Site, VolumeOp (localDim (signTheory false)) X →⋆ₐ[ℂ] A}
    (hι : IsQuasiLocalAlgebra (localDim (signTheory false)) ι) :
    ∃ ω : A →ₗ[ℂ] ℂ, CStarAlgebra.IsState ω ∧
      (∀ x : Node, ω (ι _ (vertexTerm exampleLattice (signTheory false) x)) = 1) ∧
      ∀ P : Plaquette,
        ω (ι _ (plaquetteTerm exampleLattice (signTheory false) (signBraiding false) P)) = 1 := by
  classical
  have : Countable (Option (Node ⊕ Plaquette)) := inferInstance
  obtain ⟨f, hf⟩ := exists_surjective_nat (Option (Node ⊕ Plaquette))
  let sites : Option (Node ⊕ Plaquette) → Finset Site
    | none => ∅
    | some (Sum.inl x) => nodeSites exampleLattice x
    | some (Sum.inr P) => plaquetteSites exampleLattice P
  let loops : Option (Node ⊕ Plaquette) → Finset Plaquette
    | some (Sum.inr P) => {P}
    | _ => ∅
  let Λ : ℕ → Finset Site := fun k => (Finset.range (k + 1)).biUnion (sites ∘ f)
  let F : ℕ → Finset Plaquette := fun k => (Finset.range (k + 1)).biUnion (loops ∘ f)
  let p : ℕ → A := fun k => ι (Λ k) (flipsProjection (F k) (Λ k))
  have hne : ∀ k, p k ≠ 0 := fun k h0 => by
    have h1 := congrArg opMatrix (hι.injective _ (h0.trans (map_zero _).symm))
    have hd : ∀ a, (∑ b, flipsVector (F k) (Λ k) b * flipsVector (F k) (Λ k) b)⁻¹ *
        (flipsVector (F k) (Λ k) a * flipsVector (F k) (Λ k) a) = 0 := fun a => by
      have h2 := congrFun (congrFun h1 a) a
      simpa [opMatrix, flipsProjection, Matrix.vecMulVec_apply] using h2
    have hz := Finset.sum_eq_zero fun a (_ : a ∈ Finset.univ) => hd a
    rw [← Finset.mul_sum, inv_mul_cancel₀ (sum_flipsVector_sq_ne_zero _ _)] at hz
    exact one_ne_zero hz
  have := hι.separableSpace
  have hproj : ∀ k, IsStarProjection (p k) := fun k =>
    (isStarProjection_flipsProjection (F k) (Λ k)).map (ι (Λ k))
  obtain ⟨ω, m, η, hm, hη, hlim⟩ := exists_limit_of_supported hproj hne
  have hω : CStarAlgebra.IsState ω :=
    ⟨fun a => ge_of_tendsto' (hlim _) fun k => (hη k).1.apply_star_mul_self_nonneg a,
      tendsto_nhds_unique (hlim 1) (tendsto_const_nhds.congr fun k => (hη k).1.apply_one.symm)⟩
  have key : ∀ (X : Finset Site) (B : VolumeOp (localDim (signTheory false)) X),
      (∀ᶠ k in atTop, ∃ h : X ⊆ Λ k,
        (opMatrix (includeOp h B)).mulVec (flipsVector (F k) (Λ k)) = flipsVector (F k) (Λ k)) →
      ω (ι X B) = 1 := fun X B hB => by
    refine tendsto_nhds_unique (hlim _) (tendsto_const_nhds.congr' ?_)
    filter_upwards [hm.eventually hB] with k ⟨h, hk⟩
    rw [← ((hη k).1.apply_compress (hproj (m k)) (hη k).2 (ι X B)).2, ← hι.apply_includeOp h,
      ← map_mul, mul_flipsProjection _ _ hk, (hη k).2]
  refine ⟨ω, hω, fun x => key _ _ ?_, fun P => key _ _ ?_⟩
  · obtain ⟨n, hn⟩ := hf (some (Sum.inl x))
    filter_upwards [eventually_ge_atTop n] with k hk
    have hsub : nodeSites exampleLattice x ⊆ Λ k := fun y hy =>
      Finset.mem_biUnion.2 ⟨n, Finset.mem_range.2 (Nat.lt_succ_of_le hk), by
        simp only [Function.comp, hn]; exact hy⟩
    exact ⟨hsub, vertexTerm_mulVec_flipsVector _ _ hsub⟩
  · obtain ⟨n, hn⟩ := hf (some (Sum.inr P))
    filter_upwards [eventually_ge_atTop n] with k hk
    have hsub : plaquetteSites exampleLattice P ⊆ Λ k := fun y hy =>
      Finset.mem_biUnion.2 ⟨n, Finset.mem_range.2 (Nat.lt_succ_of_le hk), by
        simp only [Function.comp, hn]; exact hy⟩
    have hP : P ∈ F k := Finset.mem_biUnion.2 ⟨n, Finset.mem_range.2 (Nat.lt_succ_of_le hk), by
      simp only [Function.comp, hn]; exact Finset.mem_singleton_self _⟩
    exact ⟨hsub, plaquetteTerm_mulVec_flipsVector _ _ hP hsub⟩

end HigherFusion.WalkerWang
