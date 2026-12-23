/-
The invariants of the diagonal in a representation of two copies of a simple Lie algebra.
-/
import Canon.Lemmas.ConformalBlock.Factorisation.Separating
import Canon.Lemmas.FurtherProofs.AffineModules.Borel
import Canon.Lemmas.FurtherProofs.AffineModules.FiniteRepresentation
import Canon.Lemmas.FurtherProofs.AffineModules.Highest
import Canon.Lemmas.FurtherProofs.LevelVacua.TopLevel

/-!
# Invariants of the diagonal

Two copies of a simple Lie algebra act on a finite-dimensional space `W`.  If each highest weight
vector of the first copy is the image of the highest vector of a top level of an integrable module
of level `K`, then the invariants of the diagonal are counted by the highest weight vectors of the
weights `a` and `a*` of level at most `K`.

## Main definitions

* `LevelVacua.diagInvariants`: the vectors killed by the diagonal.
* `LevelVacua.highestPairs`: the highest weight vectors of two copies.
* `LevelVacua.HasTopMaps`: highest weight vectors of the first copy come from top levels.

## Main results

* `LevelVacua.finrank_diagInvariants_le`: the count.
-/

noncomputable section

open scoped TensorProduct
open CFT CFT.Propagation FarTopology.ConformalBlocks LieAlgebra Module

attribute [local instance 100] LieRing.ofAssociativeRing

namespace CFT

variable {g M N : Type*} [LieRing g] [LieAlgebra ℂ g] [AddCommGroup M] [Module ℂ M]
  [AddCommGroup N] [Module ℂ N] {R : g →ₗ⁅ℂ⁆ Module.End ℂ M} {S : g →ₗ⁅ℂ⁆ Module.End ℂ N}

/-- The contraction of tensors with linear forms on the first factor. -/
def contractLeft : Dual ℂ M →ₗ[ℂ] M ⊗[ℂ] N →ₗ[ℂ] N :=
  (TensorProduct.lid ℂ N).toLinearMap.compRight ℂ ∘ₗ LinearMap.rTensorHom N

@[simp]
theorem contractLeft_tmul (φ : Dual ℂ M) (m : M) (n : N) :
    contractLeft φ (m ⊗ₜ n) = φ m • n := by
  simp [contractLeft]

/-- The second copy on the contraction of an invariant tensor. -/
theorem apply_contractLeft {z : M ⊗[ℂ] N} (hz : ∀ x, factorsAction R S (x, x) z = 0)
    (φ : Dual ℂ M) (x : g) : S x (contractLeft φ z) = -contractLeft (φ ∘ₗ R x) z := by
  rw [← add_eq_zero_iff_eq_neg, add_comm]
  have h : contractLeft φ ∘ₗ factorsAction R S (x, x) =
      contractLeft (φ ∘ₗ R x) + S x ∘ₗ contractLeft φ :=
    TensorProduct.ext' fun m n => by simp [factorsAction_tmul]
  rw [← LinearMap.comp_apply, ← LinearMap.add_apply, ← h, LinearMap.comp_apply, hz, map_zero]

/-- An invariant tensor is determined by one contraction, if the first factor is simple. -/
theorem eq_zero_of_contractLeft_eq_zero [FiniteDimensional ℂ M]
    (hM : ∀ U : Submodule ℂ M, U ≠ ⊥ → (∀ x, ∀ u ∈ U, R x u ∈ U) → U = ⊤) {z : M ⊗[ℂ] N}
    (hz : ∀ x, factorsAction R S (x, x) z = 0) {φ : Dual ℂ M} (hφ : φ ≠ 0)
    (h0 : contractLeft φ z = 0) : z = 0 := by
  let Z : Submodule ℂ (Dual ℂ M) := LinearMap.ker (contractLeft.flip z)
  have hZ : Z.dualCoannihilator = ⊥ := by
    by_contra h
    refine hφ (LinearMap.ext fun m => (Submodule.mem_dualCoannihilator (Φ := Z) m).1 ?_ φ h0)
    rw [hM _ h fun x u hu => (Submodule.mem_dualCoannihilator _).2 fun ψ hψ =>
      (Submodule.mem_dualCoannihilator _).1 hu (ψ ∘ₗ R x) ?_]
    · trivial
    · change contractLeft (ψ ∘ₗ R x) z = 0
      rw [← neg_eq_zero, ← apply_contractLeft hz, show contractLeft ψ z = 0 from hψ, map_zero]
  have hZ' : Z = ⊤ := by
    rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := Z), hZ,
      Submodule.dualAnnihilator_bot]
  refine (TensorProduct.equivFinsuppOfBasisLeft (finBasis ℂ M)).map_eq_zero_iff.1
    (Finsupp.ext fun i => ?_)
  rw [TensorProduct.equivFinsuppOfBasisLeft_apply]
  exact (hZ'.ge trivial : (finBasis ℂ M).coord i ∈ Z)

end CFT

namespace LevelVacua

variable (D : LevelData) {W : Type*} [AddCommGroup W] [Module ℂ W]

/-- The vectors killed by the diagonal of two copies of the Lie algebra. -/
def diagInvariants (A : D.algebra × D.algebra →ₗ⁅ℂ⁆ Module.End ℂ W) : Submodule ℂ W :=
  ⨅ x : D.algebra, LinearMap.ker (A (x, x))

/-- The highest weight vectors of weights `a` and `b` of two copies of the Lie algebra. -/
abbrev highestPairs (A : D.algebra × D.algebra →ₗ⁅ℂ⁆ Module.End ℂ W) (a b : D.Label) :
    Submodule ℂ W :=
  highestForms A D.datum.borel (D.datum.weightForm fun i => a.1 i)
    (D.datum.weightForm fun i => b.1 i)

/-- Each highest weight vector of the first copy is the image of the highest vector of a top
level. -/
def HasTopMaps (A : D.algebra × D.algebra →ₗ⁅ℂ⁆ Module.End ℂ W) : Prop :=
  ∀ (θ : W) (c : D.index → ℂ), θ ≠ 0 → (∀ i, A (D.datum.gen.e i, 0) θ = 0 ∧
    A (D.datum.gen.h i, 0) θ = c i • θ) → ∃ (a : D.Label) (f : topSpace (D.rep a) →ₗ[ℂ] W),
      f (D.topVector a) = θ ∧ ∀ x u, f (topAction (D.rep a) x u) = A (x, 0) (f u)

variable {D} (A : D.algebra × D.algebra →ₗ⁅ℂ⁆ Module.End ℂ W) (a : D.Label)

/-- The equivariant maps from a top level for the first copy. -/
def topMaps : Submodule ℂ (topSpace (D.rep a) →ₗ[ℂ] W) where
  carrier := {f | ∀ x u, f (topAction (D.rep a) x u) = A (x, 0) (f u)}
  add_mem' hf hg x u := by simp [hf x u, hg x u]
  zero_mem' x u := by simp
  smul_mem' c f hf x u := by simp [hf x u]

/-- The two copies commute. -/
theorem apply_comm (x y : D.algebra) (w : W) : A (0, x) (A (y, 0) w) = A (y, 0) (A (0, x) w) := by
  have h : ⁅((0 : D.algebra), x), (y, (0 : D.algebra))⁆ = 0 := Prod.ext (zero_lie y) (lie_zero x)
  rw [← sub_eq_zero, ← rep_lie_apply, h, map_zero, LinearMap.zero_apply]

/-- The second copy acts on them. -/
def topMapsAction : D.algebra →ₗ⁅ℂ⁆ Module.End ℂ (topMaps A a) where
  toFun x := ((A.comp (LieHom.inr ℂ D.algebra D.algebra) x).compRight ℂ).restrict
    fun f hf y u => by simp [hf y u, apply_comm]
  map_add' x y := LinearMap.ext fun f => Subtype.ext <| LinearMap.ext fun u =>
    LinearMap.congr_fun (map_add (A.comp (LieHom.inr ℂ D.algebra D.algebra)) x y) (f.1 u)
  map_smul' c x := LinearMap.ext fun f => Subtype.ext <| LinearMap.ext fun u =>
    LinearMap.congr_fun (map_smul (A.comp (LieHom.inr ℂ D.algebra D.algebra)) c x) (f.1 u)
  map_lie' {x y} := LinearMap.ext fun f => Subtype.ext <| LinearMap.ext fun u =>
    LinearMap.congr_fun (LieHom.map_lie (A.comp (LieHom.inr ℂ D.algebra D.algebra)) x y) (f.1 u)

theorem topMapsAction_apply (x : D.algebra) (f : topMaps A a) (u : topSpace (D.rep a)) :
    (topMapsAction A a x f).1 u = A (0, x) (f.1 u) := rfl

/-- The values of the equivariant maps. -/
def topEval : topSpace (D.rep a) ⊗[ℂ] topMaps A a →ₗ[ℂ] W :=
  TensorProduct.lift ((topMaps A a).subtype.flip)

@[simp]
theorem topEval_tmul (u : topSpace (D.rep a)) (f : topMaps A a) :
    topEval A a (u ⊗ₜ f) = f.1 u := rfl

/-- Evaluation carries the two copies to the diagonal. -/
theorem topEval_factorsAction (x : D.algebra) (z : topSpace (D.rep a) ⊗[ℂ] topMaps A a) :
    topEval A a (factorsAction (topAction (D.rep a)) (topMapsAction A a) (x, x) z) =
      A (x, x) (topEval A a z) := by
  induction z with
  | zero => simp
  | tmul u f =>
    have h : A (x, x) = A (x, 0) + A (0, x) := by rw [← map_add]; simp
    rw [factorsAction_tmul, map_add, topEval_tmul, topEval_tmul, topEval_tmul, f.2 x u,
      topMapsAction_apply, h, LinearMap.add_apply]
  | add z z' h h' => simp only [map_add, h, h']

variable {A a}

/-- The action of the generators on the highest vector of a top level. -/
theorem topAction_topVector (i : D.index) :
    topAction (D.rep a) (D.datum.gen.e i) (D.topVector a) = 0 ∧
      topAction (D.rep a) (D.datum.gen.h i) (D.topVector a) = (a.1 i : ℂ) • D.topVector a :=
  ⟨Subtype.ext ((D.isIntegrable a).raise i), Subtype.ext ((D.isIntegrable a).weight i)⟩

theorem topVector_ne_zero : D.topVector a ≠ 0 := fun h =>
  (D.isIntegrable a).ne_zero (congrArg Subtype.val h)

/-- The value of an equivariant map at the highest vector determines it. -/
theorem eq_zero_of_apply_topVector {f : topMaps A a} (h : f.1 (D.topVector a) = 0) : f = 0 := by
  refine Subtype.ext (LinearMap.ker_eq_top.1 (LevelData.topSpace_eq_top a (fun h0 => ?_) ?_))
  · exact topVector_ne_zero ((Submodule.eq_bot_iff _).1 h0 _ h)
  · intro x u hu
    rw [LinearMap.mem_ker, f.2 x u, LinearMap.mem_ker.1 hu, map_zero]

variable {z : topSpace (D.rep a) ⊗[ℂ] topMaps A a}
  (hz : ∀ x, factorsAction (topAction (D.rep a)) (topMapsAction A a) (x, x) z = 0)
  {φ : Dual ℂ (topSpace (D.rep a))}

include hz

/-- The contraction of an invariant tensor gives highest weight vectors of dual weights. -/
theorem contractLeft_apply_mem (hφ : ∀ i u, φ (topAction (D.rep a) (D.datum.gen.e i) u) = 0 ∧
      φ (topAction (D.rep a) (D.datum.gen.h i) u) = -((D.dual a).1 i * φ u)) :
    (contractLeft φ z).1 (D.topVector a) ∈ highestPairs D A a (D.dual a) := by
  set f := contractLeft φ z with hf
  refine AffineDatum.mem_highestForms_iff.2 fun i => ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rw [← f.2, (topAction_topVector i).1, map_zero]
  · rw [← topMapsAction_apply, hf, apply_contractLeft hz,
      show φ ∘ₗ topAction (D.rep a) (D.datum.gen.e i) = 0 from LinearMap.ext fun u => (hφ i u).1,
      map_zero, LinearMap.zero_apply, neg_zero]
    rfl
  · rw [← f.2, (topAction_topVector i).2, map_smul]
  · rw [← topMapsAction_apply, hf, apply_contractLeft hz,
      show φ ∘ₗ topAction (D.rep a) (D.datum.gen.h i) = (-(D.dual a).1 i : ℂ) • φ from
        LinearMap.ext fun u => (hφ i u).2.trans (neg_mul _ _).symm,
      map_smul, LinearMap.smul_apply, neg_smul, neg_neg]
    rfl

/-- An invariant tensor with this value zero vanishes. -/
theorem eq_zero_of_contractLeft_apply (hφ : φ ≠ 0)
    (h0 : (contractLeft φ z).1 (D.topVector a) = 0) : z = 0 :=
  have := LevelData.finite_topSpace a
  eq_zero_of_contractLeft_eq_zero (fun _ => LevelData.topSpace_eq_top a) hz hφ
    (eq_zero_of_apply_topVector h0)

omit hz

/-- The values of the equivariant maps span. -/
theorem exists_eq_sum_topEval [FiniteDimensional ℂ W] [Fintype D.Label] (hA : HasTopMaps D A)
    (w : W) : ∃ z : ∀ a, topSpace (D.rep a) ⊗[ℂ] topMaps A a, ∑ a, topEval A a (z a) = w := by
  classical
  let F : (∀ a, topSpace (D.rep a) ⊗[ℂ] topMaps A a) →ₗ[ℂ] W :=
    ∑ a, topEval A a ∘ₗ LinearMap.proj a
  have hF : ∀ a z, topEval A a z ∈ LinearMap.range F := fun a z => ⟨Pi.single a z, by
    simp only [F, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply]
    rw [Finset.sum_eq_single a (fun b _ hb => by rw [Pi.single_eq_of_ne hb, map_zero])
      (fun h => absurd (Finset.mem_univ a) h), Pi.single_eq_same]⟩
  suffices h : LinearMap.range F = ⊤ by
    obtain ⟨z, hz⟩ := h.ge (Submodule.mem_top (x := w))
    exact ⟨z, by simpa [F] using hz⟩
  have hst : ∀ x, ∀ w ∈ LinearMap.range F, A.comp (LieHom.inl ℂ D.algebra D.algebra) x w ∈
      LinearMap.range F := by
    rintro x _ ⟨z, rfl⟩
    simp only [F, LinearMap.sum_apply, map_sum, LinearMap.comp_apply, LinearMap.proj_apply]
    refine sum_mem fun a _ => ?_
    induction z a with
    | zero => simp
    | tmul u f =>
      rw [topEval_tmul]
      exact f.2 x u ▸ hF a (topAction (D.rep a) x u ⊗ₜ f)
    | add z z' h h' => rw [map_add, map_add]; exact add_mem h h'
  obtain ⟨C, hC, hCst⟩ := (A.comp (LieHom.inl ℂ D.algebra D.algebra)).exists_isCompl_stable hst
  by_contra hne
  have hC0 : C ≠ ⊥ := fun h => hne (by simpa [h] using hC.sup_eq_top)
  obtain ⟨θ, hθ, hθ0, he, hh, -⟩ := D.datum.gen.exists_highest _
    (Module.Finite.iff_fg.1 inferInstance) hC0 hCst
  choose c hc using hh
  obtain ⟨a, f, rfl, hf⟩ := hA θ c hθ0 fun i => ⟨he i, hc i⟩
  exact hθ0 (Submodule.disjoint_def.1 hC.disjoint _ (hF a (D.topVector a ⊗ₜ ⟨f, hf⟩)) hθ)

variable (A) in
/-- The diagonal on the tensor products of top levels with their equivariant maps. -/
def topPairsAction : D.algebra →ₗ⁅ℂ⁆
    Module.End ℂ (∀ a : D.Label, topSpace (D.rep a) ⊗[ℂ] topMaps A a) where
  toFun x := LinearMap.pi fun a =>
    factorsAction (topAction (D.rep a)) (topMapsAction A a) (x, x) ∘ₗ LinearMap.proj a
  map_add' x y := LinearMap.ext fun z => funext fun a => LinearMap.congr_fun
    (map_add (factorsAction (topAction (D.rep a)) (topMapsAction A a)) (x, x) (y, y)) (z a)
  map_smul' c x := LinearMap.ext fun z => funext fun a => LinearMap.congr_fun
    (map_smul (factorsAction (topAction (D.rep a)) (topMapsAction A a)) c (x, x)) (z a)
  map_lie' {x y} := LinearMap.ext fun z => funext fun a => LinearMap.congr_fun
    (LieHom.map_lie (factorsAction (topAction (D.rep a)) (topMapsAction A a)) (x, x) (y, y)) (z a)

/-- **The diagonal invariants** are counted by the highest weight vectors of dual weights. -/
theorem finrank_diagInvariants_le [FiniteDimensional ℂ W] [Fintype D.Label] (hA : HasTopMaps D A) :
    finrank ℂ (diagInvariants D A) ≤ ∑ a, finrank ℂ (highestPairs D A a (D.dual a)) := by
  have := fun a : D.Label => LevelData.finite_topSpace a
  choose φ hφ0 hφ using fun a : D.Label => LevelData.exists_dualVector a
  let F : (∀ a, topSpace (D.rep a) ⊗[ℂ] topMaps A a) →ₗ[ℂ] W :=
    ∑ a, topEval A a ∘ₗ LinearMap.proj a
  let N : Submodule ℂ (∀ a, topSpace (D.rep a) ⊗[ℂ] topMaps A a) :=
    ⨅ x, LinearMap.ker (topPairsAction A x)
  have hN : ∀ z : N, ∀ a x, factorsAction (topAction (D.rep a)) (topMapsAction A a) (x, x)
      (z.1 a) = 0 := fun z a x => congrFun (Submodule.mem_iInf _ |>.1 z.2 x) a
  have hF : ∀ x z, F (topPairsAction A x z) = A (x, x) (F z) := fun x z => by
    simp only [F, LinearMap.sum_apply, map_sum, LinearMap.comp_apply, LinearMap.proj_apply]
    exact Finset.sum_congr rfl fun a _ => topEval_factorsAction A a x (z a)
  have hle : diagInvariants D A ≤ LinearMap.range (F ∘ₗ N.subtype) := fun w hw => by
    obtain ⟨z, rfl, hz⟩ := LieHom.exists_invariant (S := topPairsAction A) (F := F)
      (R := A.comp ((LieHom.id : D.algebra →ₗ⁅ℂ⁆ D.algebra).prod LieHom.id))
      (fun w => (exists_eq_sum_topEval hA w).imp fun z hz => by simpa [F] using hz)
      hF (w := w) fun x => Submodule.mem_iInf _ |>.1 hw x
    exact ⟨⟨z, Submodule.mem_iInf _ |>.2 hz⟩, rfl⟩
  let P : ∀ a, N →ₗ[ℂ] topSpace (D.rep a) ⊗[ℂ] topMaps A a := fun a =>
    LinearMap.proj a ∘ₗ N.subtype
  let G : N →ₗ[ℂ] ∀ a, highestPairs D A a (D.dual a) := LinearMap.pi fun a =>
    (LinearMap.applyₗ (D.topVector a) ∘ₗ (topMaps A a).subtype ∘ₗ contractLeft (φ a) ∘ₗ
      P a).codRestrict _ fun z => contractLeft_apply_mem (hN z a) (hφ a)
  have hG : Function.Injective G := LinearMap.ker_eq_bot.1 <| LinearMap.ker_eq_bot'.2 fun z hz =>
    Subtype.ext (funext fun a => eq_zero_of_contractLeft_apply (hN z a) (hφ0 a)
      (congrArg Subtype.val (congrFun hz a)))
  calc finrank ℂ (diagInvariants D A) ≤ finrank ℂ (LinearMap.range (F ∘ₗ N.subtype)) :=
        Submodule.finrank_mono hle
    _ ≤ finrank ℂ N := LinearMap.finrank_range_le _
    _ ≤ finrank ℂ (∀ a, highestPairs D A a (D.dual a)) :=
        LinearMap.finrank_le_finrank_of_injective hG
    _ = _ := finrank_pi_fintype ℂ

end LevelVacua
