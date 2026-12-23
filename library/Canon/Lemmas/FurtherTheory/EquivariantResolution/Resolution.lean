import Canon.Lemmas.FurtherTheory.EquivariantResolution.Sections
import Canon.MatrixFactorization.Equivariant.Category

/-!
# The resolution of an equivariant factorization

The total differential of an equivariant factorization acts on the resolution
`U(𝔫^ℓ) ⊗ Λ 𝔫^ℓ ⊗ M`, with `M` the regular maps to the representation.
-/

noncomputable section

open CategoryTheory MatrixFactorization MatrixFactorization.BorelSpace TensorProduct

namespace FurtherTheory.EquivariantResolution

variable {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} {S : BorelSpace G R₀ n ℓ}
  {F : S.Point → ℂ} {graded : Bool}

theorem isRootFamily_lieLinear {W : Type*} [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ (EquivGroup G n ℓ) W} (hρ : IsRationalRep R₀ ρ) :
    IsRootFamily (lieLinear (S := S) hρ) := fun a b => LinearMap.ext fun m => Subtype.ext (by
  have h := lie_lie_sub hρ a b m.2
  have e : ∀ c d : Root n ℓ, ((if h : c.Composes d then lieLinear (S := S) hρ (c.comp d h) else 0)
      m).1 = if h : c.Composes d then S.lie ρ (c.comp d h) m.1 else 0 := fun c d => by
    split_ifs <;> rfl
  rw [LinearMap.sub_apply, LinearMap.sub_apply, Submodule.coe_sub, Submodule.coe_sub, e, e]
  exact h)

/-- The product of a form with values in linear maps and a form. -/
def evalForm {M M' : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup M'] [Module ℂ M']
    (σ : M →ₗ[ℂ] M) (σ' : M' →ₗ[ℂ] M') (f : Finset (Root n ℓ) → Unit → (M →ₗ[ℂ] M'))
    (m : Finset (Root n ℓ) → Unit → M) : Finset (Root n ℓ) → Unit → M' :=
  Forms.mul LinearMap.id (conjParity σ σ') f m

section Eval

variable {M M' M'' : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup M'] [Module ℂ M']
  [AddCommGroup M''] [Module ℂ M''] {σ : M →ₗ[ℂ] M} {σ' : M' →ₗ[ℂ] M'} {σ'' : M'' →ₗ[ℂ] M''}

theorem evalForm_compForm (hσ' : ∀ m, σ' (σ' m) = m)
    (g : Finset (Root n ℓ) → Unit → (M' →ₗ[ℂ] M'')) (f : Finset (Root n ℓ) → Unit → (M →ₗ[ℂ] M'))
    (m : Finset (Root n ℓ) → Unit → M) :
    evalForm σ σ'' (compForm σ' σ'' g f) m = evalForm σ' σ'' g (evalForm σ σ' f m) :=
  Forms.mul_assoc' _ _ _ _ _ _ _ (fun _ _ _ => rfl)
    (fun a b => LinearMap.ext fun w => by simp [hσ']) _ _ _

theorem ceForm_evalForm {x : Root n ℓ → Module.End ℂ M} {x' : Root n ℓ → Module.End ℂ M'}
    (hσ : ∀ m, σ (σ m) = m) (hσ' : ∀ m, σ' (σ' m) = m) (hσx : ∀ a m, σ (x a m) = x a (σ m))
    (hσx' : ∀ a m, σ' (x' a m) = x' a (σ' m)) (f : Finset (Root n ℓ) → Unit → (M →ₗ[ℂ] M'))
    (m : Finset (Root n ℓ) → Unit → M) :
    ceForm x' (evalForm σ σ' f m) = evalForm σ σ' (ceForm (homRoot x x') f) m +
      evalForm σ σ' (Forms.totalSign (conjParity σ σ') f) (ceForm x m) :=
  ceForm_mul _ (fun a f m => by simp) (fun f => by ext m; simp [hσ, hσ'])
    (fun a f => by ext m; simp [hσx, hσx']) f m

theorem eq_of_evalForm {f g : Finset (Root n ℓ) → Unit → (M →ₗ[ℂ] M')}
    (h : ∀ m, evalForm σ σ' f (Forms.single ∅ fun _ => m) =
      evalForm σ σ' g (Forms.single ∅ fun _ => m)) : f = g := by
  funext T u
  refine LinearMap.ext fun m => ?_
  have := congrFun (congrFun (h m) T) u
  rwa [evalForm, evalForm, Forms.mul_single_empty, Forms.mul_single_empty] at this

end Eval

/-! ### The forms of a factorization and of a map -/

variable (X : MixedFactorization S F graded)

/-- The root vectors on the regular maps to the representation of a factorization. -/
abbrev sectionRoot (a : Root n ℓ) : Module.End ℂ (regularMaps S.ring X.carrier) :=
  lieLinear X.rational a

/-- The parity of the regular maps to the representation of a factorization. -/
abbrev sectionParity : regularMaps S.ring X.carrier →ₗ[ℂ] regularMaps S.ring X.carrier :=
  sectionSign S X.sign

/-- The differential and the corrections of a factorization, as a form. -/
abbrev diffForm :
    Finset (Root n ℓ) → Unit → (regularMaps S.ring X.carrier →ₗ[ℂ] regularMaps S.ring X.carrier) :=
  fieldForm X.diff X.isTorusHomogeneous.1

theorem sectionParity_sectionParity (m : regularMaps S.ring X.carrier) :
    sectionParity X (sectionParity X m) = m :=
  Subtype.ext (funext fun z => X.sign_sign (m.1 z))

theorem sectionParity_sectionRoot (a : Root n ℓ) (m : regularMaps S.ring X.carrier) :
    sectionParity X (sectionRoot X a m) = sectionRoot X a (sectionParity X m) :=
  Subtype.ext (lie_linearMap X.rational X.sign X.sign_rep a m.2).symm

theorem total_points (m : Finset (Root n ℓ) → Unit → regularMaps S.ring X.carrier) :
    X.total (points m) = points (ceForm (sectionRoot X) m +
      evalForm (sectionParity X) (sectionParity X) (diffForm X) m) := by
  have h : X.total (points m) =
      S.ce X.rep (points m) + S.act X.sign X.sign X.diff (points m) := rfl
  rw [h, ce_points X.rational, act_points X.diff X.isTorusHomogeneous.1]
  rfl

theorem potential_mem (m : regularMaps S.ring X.carrier) :
    (fun z => F z • m.1 z) ∈ regularMaps S.ring X.carrier := by
  have hm := single_mem_cochains (S := S) (∅ : Finset (Root n ℓ)) m.2
  have h := X.total_mem_cochains (X.total_mem_cochains hm) ∅
  have e := congrFun (X.total_total _ hm) ∅
  rw [show S.potentialMul F (Forms.single ∅ m.1) ∅ = fun z => F z • m.1 z from
    funext fun z => by rw [potentialMul, Forms.single_apply_self]] at e
  exact e ▸ h

/-- The multiplication of the regular maps with the potential. -/
def potentialMap : regularMaps S.ring X.carrier →ₗ[ℂ] regularMaps S.ring X.carrier where
  toFun m := ⟨fun z => F z • m.1 z, potential_mem X m⟩
  map_add' _ _ := Subtype.ext (funext fun _ => smul_add _ _ _)
  map_smul' _ _ := Subtype.ext (funext fun _ => smul_comm _ _ _)

variable {X} {Y : MixedFactorization S F graded}

theorem totalSign_fieldForm {p : ℤ} {f : S.Field X.carrier Y.carrier}
    (hf : S.IsTorusHomogeneous X.rep X.sign Y.rep Y.sign p f) :
    Forms.totalSign (conjParity (sectionParity X) (sectionParity Y)) (fieldForm f hf.1) =
      (-1 : ℂ) ^ p • fieldForm f hf.1 := by
  funext T u
  refine LinearMap.ext fun m => Subtype.ext (funext fun z => ?_)
  show (-1 : ℂ) ^ T.card • Y.sign (f T z (X.sign (m.1 z))) = (-1 : ℂ) ^ p • f T z (m.1 z)
  rw [hf.2.1, X.sign_sign, smul_smul, zpow_add₀ (by norm_num), zpow_natCast]
  have h : (-1 : ℂ) ^ T.card * (-1 : ℂ) ^ T.card = 1 := by simp [← mul_pow]
  congr 1
  linear_combination (-1 : ℂ) ^ p * h

/-- The equation of a field with its differential, on forms. -/
theorem points_commutator {p : ℤ} {f : S.Field X.carrier Y.carrier}
    (hf : S.IsTorusHomogeneous X.rep X.sign Y.rep Y.sign p f)
    (m : Finset (Root n ℓ) → Unit → regularMaps S.ring X.carrier) :
    points (evalForm (sectionParity X) (sectionParity Y)
      (compForm (sectionParity Y) (sectionParity Y) (diffForm Y) (fieldForm f hf.1) +
        ceForm (homRoot (sectionRoot X) (sectionRoot Y)) (fieldForm f hf.1) -
        (-1 : ℂ) ^ p • compForm (sectionParity X) (sectionParity Y) (fieldForm f hf.1)
          (diffForm X)) m) =
      Y.total (S.act X.sign Y.sign f (points m)) -
        (-1 : ℂ) ^ p • S.act X.sign Y.sign f (X.total (points m)) := by
  rw [act_points f hf.1, total_points, total_points, act_points f hf.1]
  have h := ceForm_evalForm (sectionParity_sectionParity X) (sectionParity_sectionParity Y)
    (sectionParity_sectionRoot X) (sectionParity_sectionRoot Y) (fieldForm f hf.1) m
  rw [totalSign_fieldForm hf] at h
  have e : ∀ x y : Finset (Root n ℓ) → Unit → regularMaps S.ring Y.carrier,
      points x - (-1 : ℂ) ^ p • points y = points (x - (-1 : ℂ) ^ p • y) := fun _ _ => rfl
  change _ = points (ceForm _ (evalForm _ _ _ m) + evalForm _ _ _ (evalForm _ _ _ m)) -
    (-1 : ℂ) ^ p • points (evalForm _ _ _ _)
  have h' := evalForm_compForm (σ := sectionParity X) (σ'' := sectionParity Y)
    (sectionParity_sectionParity X) (fieldForm f hf.1) (diffForm X) m
  rw [e, h, ← evalForm_compForm (sectionParity_sectionParity Y)]
  congr 1
  simp only [evalForm, Forms.add_mul, Forms.sub_mul, Forms.mul_add, Forms.smul_const_mul] at h' ⊢
  rw [h', smul_add]
  abel

end FurtherTheory.EquivariantResolution
