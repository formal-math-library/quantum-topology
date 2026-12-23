/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.AltlandZirnbauer.Crystalline
import Canon.Lemmas.BandInsulator.FreedMooreIso
import Canon.Lemmas.FurtherTheory.SpaceGroup
import Canon.Lemmas.KTheory.ChiralChain

/-!
# The phases of the chiral chain are not its K-group

The printed claim says that the reduced phases of a crystal, its gapped systems up to homotopy
modulo those whose graded bundle has an odd automorphism, are its twisted equivariant K-group,
whatever the signs `φ` and `c` are.  For nontrivial `c` our formalisation of this claim fails in Lean.

**The witness** is the chain of class AIII.  Its symmetries are the integral translations of the
line and one unitary symmetry, which fixes every point and reverses the Hamiltonian.  This symmetry
commutes with all others, so that after the gradation it is an odd automorphism of the graded
bundle of every system, and there are no reduced phases.  The K-group, in Karoubi's form
`KTheory.KaroubiK`, is that of the integers, which count how often the Hamiltonian winds round the
circle of momenta.

The claim is true with the group of graded bundles of finite rank modulo those with an odd
automorphism in place of the K-group, `AltlandZirnbauer.crystalline_phases_proved`.  For trivial `c`
this is the K-group.

## Main results

* `FurtherProofs.exists_crystal_subsingleton_freedMooreK`: the witness.
* `FurtherProofs.not_crystallinePhases_as_printed`: **the printed claim, as we read and formalise it, fails in Lean.**
-/

noncomputable section

open AltlandZirnbauer KTheory FurtherTheory

namespace FurtherProofs

/-- The split extension for a sign without antiunitary elements. -/
abbrev splitExtension {A : Type} [Group A] {φ : A →* ℤˣ} (hφ : ∀ a, φ a = 1) :
    TwistedExtension φ where
  carrier := Circle × A
  ext :=
    { inl := MonoidHom.inl Circle A
      rightHom := MonoidHom.snd Circle A
      inl_injective := fun _ _ h => congrArg Prod.fst h
      range_inl_eq_ker_rightHom := by
        ext ⟨z, a⟩
        exact ⟨fun ⟨w, hw⟩ => (congrArg Prod.snd hw).symm, fun h => ⟨z, Prod.ext rfl (Eq.symm h)⟩⟩
      rightHom_surjective := fun a => ⟨(1, a), rfl⟩ }
  conj_inl e z := Prod.ext (by simp [hφ, signAct]) (by simp)

/-- The symmetries of class AIII are unitary. -/
theorem restrictedSign_AIII (a : CartanLabel.symmetries .AIII) :
    restrictedSign (CartanLabel.symmetries .AIII) a = 1 :=
  (Subgroup.zpowers_le (H := antiunitarySign.ker)).2 (MonoidHom.mem_ker.2 rfl) a.2

/-- The integers times the symmetries of class AIII. -/
def chiralLattice : LatticeSymmetry 1 where
  sym := Multiplicative (Fin 1 → ℤ) × CartanLabel.symmetries .AIII
  antiunitary := (restrictedSign _).comp (MonoidHom.snd _ _)
  hamiltonian := (hamiltonianSign.comp (Subgroup.subtype _)).comp (MonoidHom.snd _ _)
  translations :=
    (MonoidHom.snd (Multiplicative (Fin 1 → ℤ)) (CartanLabel.symmetries .AIII)).ker
  normal := MonoidHom.normal_ker _
  finiteIndex := Subgroup.finiteIndex_ker _
  basis :=
    { toFun := fun n => ⟨(n, 1), rfl⟩
      invFun := fun g => g.1.1
      left_inv := fun _ => rfl
      right_inv := fun g => Subtype.ext (Prod.ext rfl g.2.symm)
      map_mul' := fun _ _ => Subtype.ext (Prod.ext rfl (one_mul 1).symm) }
  antiunitary_translation g _ := restrictedSign_AIII g.2
  hamiltonian_translation g hg := by
    show hamiltonianSign (g.2 : KleinGroup) = 1
    rw [show g.2 = 1 from hg]
    rfl
  extension := splitExtension fun g => restrictedSign_AIII g.2
  splitting := (MonoidHom.inr Circle _).comp (Subgroup.subtype _)
  rightHom_splitting _ := rfl
  conj_splitting e n := Prod.ext (by simp) rfl

theorem isProductWithClass_chiralLattice : chiralLattice.IsProductWithClass .AIII :=
  ⟨MonoidHom.snd _ _,
    { toFun := fun g => ⟨(g.1, 1), rfl⟩
      map_one' := rfl
      map_mul' := fun _ _ => Subtype.ext (Prod.ext rfl (one_mul 1).symm) },
    ⟨fun _ _ h => Prod.ext (congrArg (fun x => x.1.1.1) h) (Prod.ext_iff.1 h).2,
      fun ⟨n, a⟩ => ⟨(n.1.1, a), Prod.ext (Subtype.ext (Prod.ext rfl n.2.symm)) rfl⟩⟩,
    fun n => ⟨Subtype.ext (Prod.ext rfl n.2.symm), n.2⟩, fun _ => rfl, fun _ => rfl,
    splitExtension restrictedSign_AIII, ⟨rfl, fun _ _ h => (Option.not_mem_none _ h).elim,
      fun _ _ h => (Option.not_mem_none _ h).elim⟩,
    (MonoidHom.id Circle).prodMap (MonoidHom.snd _ _), fun _ => rfl, fun _ => rfl,
    fun n => Prod.ext rfl n.2⟩

/-- The points of the line with an integral coordinate. -/
def integralPoint : Multiplicative (Fin 1 → ℤ) →* Multiplicative (EuclideanSpace ℝ (Fin 1)) where
  toFun n := .ofAdd (WithLp.toLp 2 fun j => (n.toAdd j : ℝ))
  map_one' := Multiplicative.toAdd.injective (PiLp.ext fun j => by simp)
  map_mul' m n := Multiplicative.toAdd.injective (PiLp.ext fun j => by simp)

/-- The integers translate the line, the symmetries of the class fix it. -/
def chainIsometry :
    chiralLattice.sym →* (EuclideanSpace ℝ (Fin 1) ≃ᵢ EuclideanSpace ℝ (Fin 1)) where
  toFun g := IsometryEquiv.addRight (integralPoint g.1).toAdd
  map_one' := IsometryEquiv.ext fun x => by
    show x + (integralPoint 1).toAdd = x
    simp
  map_mul' g h := IsometryEquiv.ext fun x => by
    show x + (integralPoint (g.1 * h.1)).toAdd =
      x + (integralPoint h.1).toAdd + (integralPoint g.1).toAdd
    rw [map_mul, toAdd_mul, add_assoc, add_comm (Multiplicative.toAdd _)]

/-- **The witness**: a crystal in dimension one that has no reduced phases, and over whose momenta
every graded bundle has class zero in Freed and Moore's K-group, while the K-group in Karoubi's form
is that of the integers. -/
theorem exists_crystal_subsingleton_freedMooreK :
    ∃ C : CrystallographicSymmetry 1, Subsingleton (FreedMoorePhases C.lattice) ∧
      Subsingleton (FreedMooreK C.lattice.twist) ∧ Nonempty (KaroubiK C.lattice.twist ≃+ ℤ) := by
  have hV : ∀ (n : chiralLattice.translations) (x : EuclideanSpace ℝ (Fin 1)),
      chainIsometry n x = x + (integralPoint n.1.1).toAdd := fun _ _ => rfl
  have hb : LinearIndependent ℝ fun j : Fin 1 => (integralPoint
      (chiralLattice.basis (Multiplicative.ofAdd (Pi.single j 1))).1.1).toAdd := by
    show LinearIndependent ℝ fun j : Fin 1 =>
      (integralPoint (Multiplicative.ofAdd (Pi.single j 1))).toAdd
    refine (linearIndependent_unique_iff ..).2 fun h => ?_
    simpa [integralPoint] using congrArg (fun v : EuclideanSpace ℝ (Fin 1) => v 0) h
  have := chiralLattice.finiteIndex
  obtain ⟨Φ, -⟩ := FreedMoorePhases.existsUnique_addEquiv_blochTransform (σ := chiralLattice)
  have := LatticeSymmetry.subsingleton_moduleClasses_AIII isProductWithClass_chiralLattice
  have h : AddMonoidHom.id (FreedMooreK chiralLattice.twist) = 0 := FreedMooreK.hom_ext fun P => by
    rw [← FreedMooreK.ofModuleClasses_mk, Subsingleton.elim (ModuleClasses.mk P) 0, map_zero,
      map_zero, map_zero]
  have : Subsingleton (FreedMooreK chiralLattice.twist) :=
    ⟨fun a b => (DFunLike.congr_fun h a).trans (DFunLike.congr_fun h b).symm⟩
  refine ⟨{ lattice := chiralLattice
            isometry := chainIsometry
            finite_ker := LatticeAction.finite_ker hV hb
            discrete_range := LatticeAction.finite_range hV hb
            cocompact_range := LatticeAction.exists_near hV hb
            vector := fun n => (integralPoint n.1.1).toAdd
            isometry_translation := hV
            linearIndependent_vector := hb
            exists_vector_eq := fun g v hv _ _ => ⟨⟨(g.1, 1), rfl⟩, add_left_cancel (hv 0)⟩ },
    Φ.toEquiv.subsingleton, this,
    LatticeSymmetry.karoubiK_line_AIII isProductWithClass_chiralLattice⟩

/-- **The printed claim, as we read and formalise it, fails in Lean**: reduced phases are not always the twisted equivariant
K-group. -/
theorem not_crystallinePhases_as_printed :
    ¬ ∀ (d : ℕ) (C : CrystallographicSymmetry d),
      Nonempty (FreedMoorePhases C.lattice ≃+ KaroubiK C.lattice.twist) := fun h => by
  obtain ⟨C, _, -, ⟨e⟩⟩ := exists_crystal_subsingleton_freedMooreK
  obtain ⟨Φ⟩ := h 1 C
  exact one_ne_zero ((Φ.trans e).symm.injective (Subsingleton.elim _ _) : (1 : ℤ) = 0)

end FurtherProofs

end

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
