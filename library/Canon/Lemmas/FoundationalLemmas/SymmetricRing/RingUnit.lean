import Canon.Lemmas.FoundationalLemmas.SymmetricRing.Symmetry
import Mathlib.GroupTheory.Perm.Sign

/-!
# The unit maps of a symmetric ring spectrum

For a symmetric ring spectrum the unit maps `S^0 → R_0` and `S^1 → R_1` multiply to maps
`S^m → R_m`.  These are equivariant, by centrality, and are central.

## Main definitions

* `FoundationalLemmas.SymmetricRing.unitPow`: the product of the values of `ι₁` at the coordinates.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet
  SSet.SymmetricSpectrum SSet.OpenCube Equiv Equiv.Perm

namespace FoundationalLemmas.SymmetricRing

variable (R : SSet.SymmetricRingSpectrum.{u}) (j : SimplexCategoryᵒᵖ)

/-- The basepoint of `Rₙ` in simplicial degree `j`. -/
abbrev ringBasePt (n : ℕ) : (R.R n).obj j :=
  (R.base n).app j PUnit.unit

/-- The product of simplices of `R_a` and `R_b` in `R_k`, `k = a + b`. -/
abbrev ringMul {a b k : ℕ} (h : a + b = k) (x : (R.R a).obj j) (y : (R.R b).obj j) :
    (R.R k).obj j :=
  (R.μ a b k h).app j ⟨x, y⟩

/-- Associativity, in any level. -/
theorem ringMul_assoc {a b c ab bc k : ℕ} (h1 : a + b = ab) (h2 : b + c = bc) (h : ab + c = k)
    (x : (R.R a).obj j) (y : (R.R b).obj j) (z : (R.R c).obj j) :
    ringMul R j h (ringMul R j h1 x y) z =
      ringMul R j (show a + bc = k by omega) x (ringMul R j h2 y z) := by
  subst h1 h2 h
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (R.μ_assoc a b c) j) ⟨⟨x, y⟩, z⟩

/-- The multiplication is equivariant. -/
theorem ringMul_act {a b k : ℕ} (h : a + b = k) (γ : Perm (Fin a)) (τ : Perm (Fin b))
    (x : (R.R a).obj j) (y : (R.R b).obj j) :
    ringMul R j h ((R.act a γ).hom.app j x) ((R.act b τ).hom.app j y) =
      (R.act k ((finCongr h).permCongr (blockSum a b (γ, τ)))).hom.app j (ringMul R j h x y) :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (R.μ_equivariant a b k h γ τ) j) ⟨x, y⟩

/-- The action of the identity is trivial. -/
theorem ringAct_one (n : ℕ) (x : (R.R n).obj j) : (R.act n 1).hom.app j x = x :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (congrArg Iso.hom (map_one (R.act n))) j) x

/-- The action of a product. -/
theorem ringAct_mul (n : ℕ) (γ δ : Perm (Fin n)) (x : (R.R n).obj j) :
    (R.act n (γ * δ)).hom.app j x = (R.act n γ).hom.app j ((R.act n δ).hom.app j x) :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (congrArg Iso.hom (map_mul (R.act n) γ δ)) j) x

/-- Centrality, in any level. -/
theorem ringMul_central {n k : ℕ} (h : n + 1 = k) (x : (R.R n).obj j)
    (t : (Δ[1] : SSet.{u}).obj j) :
    ringMul R j (show 1 + n = k by omega) (R.ι₁.app j t) x =
      (R.act k (blockShuffleTo n 1 k h)).hom.app j (ringMul R j h x (R.ι₁.app j t)) := by
  subst h
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app (R.μ_central n) j) ⟨x, t⟩).symm.trans ?_
  exact congrArg (fun ρ => (R.act (n + 1) ρ).hom.app j (ringMul R j rfl x (R.ι₁.app j t)))
    (permCongr_finCongr_rfl rfl (blockShuffle n 1)).symm

/-- Multiplying by the basepoint gives the basepoint. -/
theorem ringMul_base_left {a b k : ℕ} (h : a + b = k) (y : (R.R b).obj j) :
    ringMul R j h (ringBasePt R j a) y = ringBasePt R j k :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (R.μ_base_left a b k h) j) ⟨PUnit.unit, y⟩

/-- Multiplying by the basepoint gives the basepoint. -/
theorem ringMul_base_right {a b k : ℕ} (h : a + b = k) (x : (R.R a).obj j) :
    ringMul R j h x (ringBasePt R j b) = ringBasePt R j k :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (R.μ_base_right a b k h) j) ⟨x, PUnit.unit⟩

/-- The unit `ι₁` at a boundary coordinate is the basepoint. -/
theorem ι₁_of_not_interior (t : (Δ[1] : SSet.{u}).obj j) (ht : ¬ CubeInterior j t) :
    R.ι₁.app j t = ringBasePt R j 1 :=
  ConcreteCategory.congr_hom (NatTrans.congr_app R.ι₁_boundary j) ⟨t, not_not.1 ht⟩

/-- The product `ι₁(v₁) ⋯ ι₁(v_m)` in `R_m`, which is `ι₀` for `m = 0`. -/
def unitPow (m : ℕ) : (Fin m → (Δ[1] : SSet.{u}).obj j) → (R.R m).obj j :=
  m.rec (fun _ => R.ι₀.app j PUnit.unit)
    fun m ih v => ringMul R j rfl (ih (Fin.init v)) (R.ι₁.app j (v (Fin.last m)))

/-- The product of the units at `(v, t)`. -/
theorem unitPow_succ (m : ℕ) (v : Fin (m + 1) → (Δ[1] : SSet.{u}).obj j) :
    unitPow R j (m + 1) v =
      ringMul R j rfl (unitPow R j m (Fin.init v)) (R.ι₁.app j (v (Fin.last m))) :=
  rfl

/-- The product of the units at coordinates one of which is on the boundary is the basepoint. -/
theorem unitPow_of_not_interior : ∀ (m : ℕ) (v : Fin m → (Δ[1] : SSet.{u}).obj j),
    (¬ ∀ i, CubeInterior j (v i)) → unitPow R j m v = ringBasePt R j m := by
  intro m
  induction m with
  | zero => exact fun _ h => absurd (fun i => i.elim0) h
  | succ m ih =>
    intro v h
    by_cases hl : CubeInterior j (v (Fin.last m))
    · rw [unitPow_succ, ih (Fin.init v) fun hall => h (Fin.lastCases hl hall), ringMul_base_left]
    · rw [unitPow_succ, ι₁_of_not_interior R j _ hl, ringMul_base_right]

/-- The product of the units is natural in the simplicial degree. -/
theorem unitPow_naturality {j' : SimplexCategoryᵒᵖ} (θ : j ⟶ j') :
    ∀ (m : ℕ) (v : Fin m → (Δ[1] : SSet.{u}).obj j),
      (R.R m).map θ (unitPow R j m v) =
        unitPow R j' m fun i => (Δ[1] : SSet.{u}).map θ (v i) := by
  intro m
  induction m with
  | zero => exact fun _ => (NatTrans.naturality_apply R.ι₀ θ PUnit.unit).symm
  | succ m ih =>
    intro v
    refine (NatTrans.naturality_apply (R.μ m 1 (m + 1) rfl) θ
      ⟨unitPow R j m (Fin.init v), R.ι₁.app j (v (Fin.last m))⟩).symm.trans ?_
    exact congrArg₂ (ringMul R j' rfl) (ih (Fin.init v))
      (NatTrans.naturality_apply R.ι₁ θ (v (Fin.last m))).symm

/-- The product of the units at one coordinate is `ι₁`. -/
theorem unitPow_one (v : Fin 1 → (Δ[1] : SSet.{u}).obj j) :
    unitPow R j 1 v = R.ι₁.app j (v 0) :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (R.μ_unit_left 1) j)
    ⟨PUnit.unit, R.ι₁.app j (v 0)⟩

/-- The product of the units is central: `μ(ι v, x) = χ_{p,q} μ(x, ι v)`. -/
theorem ringMul_unitPow_left (p : ℕ) (x : (R.R p).obj j) :
    ∀ (q : ℕ) (v : Fin q → (Δ[1] : SSet.{u}).obj j),
      ringMul R j (Nat.add_comm q p) (unitPow R j q v) x =
        (R.act (p + q) (blockShuffleTo p q (p + q) rfl)).hom.app j
          (ringMul R j rfl x (unitPow R j q v)) := by
  intro q
  induction q with
  | zero =>
    intro v
    rw [blockShuffleTo_zero_right, ringAct_one]
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app (R.μ_unit_left p) j)
      ⟨PUnit.unit, x⟩).trans (ConcreteCategory.congr_hom (NatTrans.congr_app (R.μ_unit_right p) j)
        ⟨x, PUnit.unit⟩).symm
  | succ q ih =>
    intro v
    have hperm : (finCongr (show q + (p + 1) = p + (q + 1) by omega)).permCongr
          (blockSum q (p + 1) (1, blockShuffleTo p 1 (p + 1) rfl)) *
        (finCongr (show p + q + 1 = p + (q + 1) by omega)).permCongr
          (blockSum (p + q) 1 (blockShuffleTo p q (p + q) rfl, 1)) =
        blockShuffleTo p (q + 1) (p + (q + 1)) rfl := by
      refine Equiv.ext fun i => Fin.ext ?_
      simp only [Perm.mul_apply, Equiv.permCongr_apply, finCongr_apply, finCongr_symm,
        Fin.val_cast, blockSum_val, Perm.one_apply, blockShuffleTo_val]
      have := i.isLt
      split_ifs <;> omega
    rw [unitPow_succ, ringMul_assoc R j rfl (Nat.add_comm 1 p) _ (unitPow R j q (Fin.init v))
      (R.ι₁.app j (v (Fin.last q))) x, ringMul_central R j rfl,
      ← ringAct_one R j q (unitPow R j q (Fin.init v)), ringMul_act,
      ← ringMul_assoc R j (Nat.add_comm q p) rfl (Nat.add_assoc p q 1), ih (Fin.init v),
      ← ringAct_one R j 1 (R.ι₁.app j (v (Fin.last q))), ringMul_act, ringAct_one, ringAct_one,
      ringMul_assoc R j rfl rfl, ← ringAct_mul, hperm]

/-- The product of the units is equivariant: `ι(v ∘ τ⁻¹) = τ ι(v)`. -/
theorem unitPow_perm : ∀ (m : ℕ) (τ : Perm (Fin m)) (v : Fin m → (Δ[1] : SSet.{u}).obj j),
    unitPow R j m (fun i => v (τ.symm i)) = (R.act m τ).hom.app j (unitPow R j m v) := by
  intro m
  induction m with
  | zero =>
    intro τ v
    rw [Subsingleton.elim τ 1, ringAct_one]
    rfl
  | succ m ih =>
    intro τ
    have hτ : τ ∈ Submonoid.closure _ :=
      (Equiv.Perm.mclosure_swap_castSucc_succ m).symm ▸ Submonoid.mem_top τ
    induction hτ using Submonoid.closure_induction with
    | one => intro v; rw [ringAct_one]; rfl
    | mul σ τ _ _ h h' =>
      intro v
      rw [ringAct_mul, ← h' v, ← h fun i => v (τ.symm i)]
      exact congrArg (unitPow R j (m + 1)) (funext fun i => rfl)
    | mem τ hτ =>
      obtain ⟨i, rfl⟩ := hτ
      intro v
      beta_reduce
      cases m with
      | zero => exact i.elim0
      | succ k =>
        induction i using Fin.lastCases with
        | cast i =>
          have hs : Equiv.swap i.castSucc.castSucc i.castSucc.succ =
              blockSum (k + 1) 1 (Equiv.swap i.castSucc i.succ, 1) := by
            refine Equiv.ext fun x => Fin.ext ?_
            have := i.isLt
            simp only [blockSum_val, Equiv.swap_apply_def, Perm.one_apply]
            split_ifs <;> simp_all [Fin.ext_iff]
          have h1 : Fin.init (fun x =>
              v ((Equiv.swap i.castSucc.castSucc i.castSucc.succ).symm x)) =
              fun x => Fin.init v ((Equiv.swap i.castSucc i.succ).symm x) := funext fun x => by
            refine congrArg v (Fin.ext ?_)
            simp only [Equiv.symm_swap, Equiv.swap_apply_def, apply_ite Fin.castSucc,
              apply_ite Fin.val]
            split_ifs <;> simp_all [Fin.ext_iff]
          have h2 : (Equiv.swap i.castSucc.castSucc i.castSucc.succ).symm (Fin.last (k + 1)) =
              Fin.last (k + 1) := by
            refine Fin.ext ?_
            have := i.isLt
            simp only [Equiv.symm_swap, Equiv.swap_apply_def]
            split_ifs <;> simp_all [Fin.ext_iff] <;> omega
          rw [unitPow_succ, h1, ih]
          beta_reduce
          rw [h2, ← ringAct_one R j 1 (R.ι₁.app j (v (Fin.last (k + 1)))), ringMul_act,
            permCongr_finCongr_rfl, ← hs, ← unitPow_succ]
        | last =>
          have hs : (finCongr (show k + (1 + 1) = k + 1 + 1 by omega)).permCongr
                (blockSum k (1 + 1) (1, blockShuffleTo 1 1 (1 + 1) rfl)) =
              Equiv.swap (Fin.last k).castSucc (Fin.last k).succ := by
            refine Equiv.ext fun x => Fin.ext ?_
            have := x.isLt
            simp only [Equiv.permCongr_apply, finCongr_apply, finCongr_symm, Fin.val_cast,
              blockSum_val, Perm.one_apply, blockShuffleTo_val, Equiv.swap_apply_def]
            split_ifs <;> simp_all [Fin.ext_iff] <;> omega
          have hd (w : Fin (k + 1 + 1) → (Δ[1] : SSet.{u}).obj j) :
              unitPow R j (k + 1 + 1) w =
                ringMul R j (show k + (1 + 1) = k + 1 + 1 by omega)
                  (unitPow R j k (Fin.init (Fin.init w)))
                  (ringMul R j rfl (R.ι₁.app j (w (Fin.last k).castSucc))
                    (R.ι₁.app j (w (Fin.last (k + 1))))) :=
            ringMul_assoc R j rfl rfl rfl _ _ _
          have h0 : Fin.init (Fin.init fun x =>
              v ((Equiv.swap (Fin.last k).castSucc (Fin.last k).succ).symm x)) =
                Fin.init (Fin.init v) := funext fun x => by
            refine congrArg v (Fin.ext ?_)
            have := x.isLt
            simp only [Equiv.symm_swap, Equiv.swap_apply_def]
            split_ifs <;> simp_all [Fin.ext_iff] <;> omega
          rw [hd, hd, h0]
          beta_reduce
          rw [Equiv.symm_swap, Equiv.swap_apply_left, show Fin.last (k + 1) = (Fin.last k).succ from
            (Fin.succ_last k).symm, Equiv.swap_apply_right, ringMul_central R j rfl,
            ← ringAct_one R j k (unitPow R j k (Fin.init (Fin.init v))), ringMul_act,
            ringAct_one, hs]

end FoundationalLemmas.SymmetricRing
