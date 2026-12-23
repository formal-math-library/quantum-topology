import Canon.Algebra.PDG.Module
import Canon.Lemmas.Soergel.Internal

/-!
# Quotients of p-DG modules

The quotient of a p-DG module by a homogeneous submodule that the differential preserves is a p-DG
module.
-/

noncomputable section

open CategoryTheory

namespace PDG.Mod

universe u

variable {k : Type u} [CommRing k] {p : ℕ} {δ : ℤ} {A : Alg k p δ} (M : Mod A)
  (S : Submodule A.carrier M.carrier)

/-- The projection onto a quotient, over the ground ring. -/
def quotientMk : M.carrier →ₗ[k] M.carrier ⧸ S :=
  S.mkQ.restrictScalars k

variable {M S}

/-- The images of the pieces of the grading are a grading of the quotient. -/
theorem isInternal_quotient
    (hS : S.restrictScalars k ≤ ⨆ i, M.grading i ⊓ S.restrictScalars k) :
    DirectSum.IsInternal fun i => (M.grading i).map (M.quotientMk S) := by
  classical
  refine Soergel.Internal.isInternal_map _ M.isInternal _ S.mkQ_surjective fun i v hv => ?_
  have hker : LinearMap.ker (M.quotientMk S) = S.restrictScalars k := by
    ext x
    exact Submodule.Quotient.mk_eq_zero _
  rw [hker] at hv ⊢
  have hv' := hS hv
  clear hv
  induction hv' using Submodule.iSup_induction' with
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | mem j x hx =>
    rcases eq_or_ne i j with rfl | hij
    · rw [Soergel.Internal.proj_of_mem _ M.isInternal hx.1]
      exact hx.2
    · rw [Soergel.Internal.proj_of_mem_ne _ M.isInternal hij hx.1]
      exact zero_mem _

/-- The differential of a quotient. -/
def quotientD (hd : ∀ m ∈ S, M.d m ∈ S) : Module.End k (M.carrier ⧸ S) :=
  ((S.restrictScalars k).liftQ ((M.quotientMk S).comp M.d)
    fun _ hm => (Submodule.Quotient.mk_eq_zero _).2 (hd _ hm)).comp
      (Submodule.Quotient.restrictScalarsEquiv k S).symm.toLinearMap

/-- The iterates of the differential on classes. -/
theorem quotientD_pow_mk (hd : ∀ m ∈ S, M.d m ∈ S) (i : ℕ) (m : M.carrier) :
    (quotientD hd ^ i) (M.quotientMk S m) = M.quotientMk S ((M.d ^ i) m) := by
  induction i with
  | zero => rfl
  | succ i ih => rw [pow_succ', pow_succ', Module.End.mul_apply, ih, Module.End.mul_apply]; rfl

/-- The quotient of a p-DG module by a homogeneous submodule that the differential preserves. -/
def quotient (hS : S.restrictScalars k ≤ ⨆ i, M.grading i ⊓ S.restrictScalars k)
    (hd : ∀ m ∈ S, M.d m ∈ S) : Mod A where
  carrier := M.carrier ⧸ S
  grading i := (M.grading i).map (M.quotientMk S)
  d := quotientD hd
  isInternal := isInternal_quotient hS
  smul_mem i j a m ha hm := by
    obtain ⟨x, hx, rfl⟩ := hm
    exact ⟨a • x, M.smul_mem ha hx, map_smul S.mkQ a x⟩
  map_mem i m hm := by
    obtain ⟨x, hx, rfl⟩ := hm
    exact ⟨M.d x, M.map_mem i x hx, rfl⟩
  leibniz a m := by
    obtain ⟨x, rfl⟩ := S.mkQ_surjective m
    exact (congrArg (M.quotientMk S) (M.leibniz a x)).trans
      ((map_add (M.quotientMk S) _ _).trans (congrArg₂ (· + ·)
        (map_smul S.mkQ _ x) (map_smul S.mkQ _ _)))
  pow_eq_zero := LinearMap.ext fun m => by
    obtain ⟨x, rfl⟩ := S.mkQ_surjective m
    exact (quotientD_pow_mk hd p x).trans (congrArg (M.quotientMk S)
      (LinearMap.congr_fun M.pow_eq_zero x))

end PDG.Mod
