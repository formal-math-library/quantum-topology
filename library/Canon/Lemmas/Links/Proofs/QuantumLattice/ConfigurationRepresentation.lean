/-
The representation of the operators of a finite volume on the functions of configurations.
-/
import Canon.Lemmas.Quantum.Lattice.QuasiLocalAlgebra
import Canon.Published.QuantumLattice.IncompleteTensorProduct

/-!
# The representation of a finite volume on the functions of configurations

The operators of a finite volume `X` of a quantum lattice system act on the square-summable
functions of the configurations that are zero away from finitely many sites. This Hilbert space is
the incomplete tensor product around the configuration zero, and the action is the representation
`A ↦ A ⊗ 1` of `X` on it. The incomplete tensor product around any other configuration `o` becomes
that around zero by permutations of the local bases that bring `e_0` to `e_{o x}` at each site `x`.
When one of the local spaces is zero, there are no configurations, and the first Hilbert space is
zero.

* `Published.Links.ConfigRep.spaceEquiv`: the isometry between the two spaces.
* `Published.Links.ConfigRep.configRep_eq`: the two representations agree around zero.
* `Published.Links.ConfigRep.configRep_permute`: they agree around any configuration, up to
  permutations of the local bases.
* `Published.Links.ConfigRep.subsingleton_of_eq_zero`: the case of a local space that is zero.
-/

open Quantum.Lattice Published.QuantumLattice

noncomputable section

namespace Published.Links.ConfigRep

/-- The isometry between the square-summable families on two index types that a bijection of the
index types induces. -/
def reindex {α β : Type*} (e : α ≃ β) :
    lp (fun _ : α => ℂ) 2 ≃ₗᵢ[ℂ] lp (fun _ : β => ℂ) 2 where
  toFun f := ⟨fun b => f (e.symm b),
    (memℓp_gen_iff (by norm_num)).2 (e.symm.summable_iff.2 ((memℓp_gen_iff (by norm_num)).1 f.2))⟩
  invFun g := ⟨fun a => g (e a),
    (memℓp_gen_iff (by norm_num)).2 (e.summable_iff.2 ((memℓp_gen_iff (by norm_num)).1 g.2))⟩
  left_inv f := lp.ext (funext fun a => congrArg f (e.symm_apply_apply a))
  right_inv g := lp.ext (funext fun b => congrArg g (e.apply_symm_apply b))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' f := by
    rw [lp.norm_eq_tsum_rpow (by norm_num), lp.norm_eq_tsum_rpow (by norm_num)]
    exact congrArg (· ^ _) (e.symm.tsum_eq fun a => ‖f a‖ ^ _)

variable {V : Type*} {d : V → ℕ} {o : ∀ x, Fin (d x)} (π : ∀ x, Equiv.Perm (Fin (d x)))
  (hπ : ∀ x i, π x i = o x ↔ (i : ℕ) = 0)

/-- The configurations that are zero away from finitely many sites are those that differ from `o` at
finitely many sites, after permutations of the values that bring `0` to `o x` at each site `x`. -/
def configurationEquiv : FiniteConfig d ≃ Configuration o where
  toFun σ := ⟨fun x => π x (σ.1 x), σ.2.subset fun x hx h => hx ((hπ x _).2 h)⟩
  invFun σ := ⟨fun x => (π x).symm (σ.1 x), σ.2.subset fun x hx h =>
    hx ((hπ x _).1 (((π x).apply_symm_apply _).trans h))⟩
  left_inv _ := Subtype.ext (funext fun x => (π x).symm_apply_apply _)
  right_inv _ := Subtype.ext (funext fun x => (π x).apply_symm_apply _)

/-- The isometry between the square-summable functions of the configurations that are zero away from
finitely many sites and the incomplete tensor product around `o`: it permutes the basis vectors at
each site `x`, so that `e_0` goes to `e_{o x}`. -/
def spaceEquiv : lp (fun _ : FiniteConfig d => ℂ) 2 ≃ₗᵢ[ℂ] IncompleteTensorProduct o :=
  reindex (configurationEquiv π hπ)

variable [DecidableEq V]

/-- The permutation of the basis vectors of the space of a volume that permutations at its sites
induce. -/
def permuteBasis (X : Finset V) :
    EuclideanSpace ℂ (∀ x : X, Fin (d x)) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (∀ x : X, Fin (d x)) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.piCongrRight fun x : X => π x)

theorem permuteBasis_apply (X : Finset V) (g : EuclideanSpace ℂ (∀ x : X, Fin (d x)))
    (u : ∀ x : X, Fin (d x)) : permuteBasis π X g u = g fun x => (π x).symm (u x) := by
  rw [permuteBasis, LinearIsometryEquiv.piLpCongrLeft_apply]
  rfl

theorem permuteBasis_symm_apply (X : Finset V) (g : EuclideanSpace ℂ (∀ x : X, Fin (d x)))
    (u : ∀ x : X, Fin (d x)) : (permuteBasis π X).symm g u = g fun x => π x (u x) := by
  rw [permuteBasis, LinearIsometryEquiv.piLpCongrLeft_symm,
    LinearIsometryEquiv.piLpCongrLeft_apply]
  rfl

/-- An operator of a volume acts on a function of configurations through the values at the sites of
the volume. -/
theorem configAction_eq {X : Finset V} (a : VolumeOp d X) (f : FiniteConfig d → ℂ)
    (σ : FiniteConfig d) :
    configAction a f σ = a (WithLp.toLp 2 fun u => f (σ.update u)) (σ.restrict X) := by
  conv_rhs => rw [← (Matrix.toEuclideanCLM (𝕜 := ℂ)).apply_symm_apply a]
  rfl

/-- The representation `Quantum.Lattice.configRep` of the operators of a finite volume is unitarily
equivalent to the representation `Published.QuantumLattice.volumeRep` on the incomplete tensor
product around any configuration `o`, after permutations of the local bases that bring `e_0` to
`e_{o x}` at each site `x`. -/
theorem configRep_permute (X : Finset V) (a : VolumeOp d X) :
    (spaceEquiv π hπ).conjStarAlgEquiv (configRep X a) =
      volumeRep o X ((permuteBasis π X).conjStarAlgEquiv a) := by
  refine ContinuousLinearMap.ext fun f => lp.ext (funext fun σ => ?_)
  change configAction a _ ((configurationEquiv π hπ).symm σ) =
    permuteBasis π X (a ((permuteBasis π X).symm (fibre f X σ))) fun x => σ.1 x
  rw [configAction_eq, permuteBasis_apply]
  refine congrArg (fun g => a g fun x => (π x).symm (σ.1 x)) ?_
  ext u
  rw [permuteBasis_symm_apply]
  refine congrArg f (Subtype.ext (funext fun x => ?_))
  change π x (if h : x ∈ X then u ⟨x, h⟩ else (π x).symm (σ.1 x)) =
    if h : x ∈ X then π x (u ⟨x, h⟩) else σ.1 x
  split_ifs <;> simp

/-- The representation `Quantum.Lattice.configRep` of the operators of a finite volume is the
representation `Published.QuantumLattice.volumeRep` on the incomplete tensor product around the
configuration `o` that is zero at every site: the isometry that carries one to the other only names
the configurations differently. -/
theorem configRep_eq (ho : ∀ x, (o x : ℕ) = 0) (X : Finset V) (a : VolumeOp d X) :
    (spaceEquiv (o := o) (fun x => Equiv.refl (Fin (d x)))
      fun x i => by simp [Fin.ext_iff, ho x]).conjStarAlgEquiv (configRep X a) =
        volumeRep o X a :=
  configRep_permute _ _ X a

omit [DecidableEq V] in
/-- When one of the local spaces is zero, so is the space of the square-summable functions of
configurations. -/
theorem subsingleton_of_eq_zero {x : V} (hx : d x = 0) :
    Subsingleton (lp (fun _ : FiniteConfig d => ℂ) 2) :=
  ⟨fun _ _ => lp.ext (funext fun σ => (Fin.cast hx (σ.1 x)).elim0)⟩

end Published.Links.ConfigRep
