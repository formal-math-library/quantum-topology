import Canon.LanglandsStatement.Satake.LatticeAmbient
import Canon.Lemmas.AlgebraicGeometry.Grassmannian.Representable
import Canon.Lemmas.LanglandsStatement.LatticeAmbientSmooth

/-!
# The ambient variety of level zero

Without coordinates a Grassmannian is a point, so the lattice ambient variety of level zero, the
base point of the affine Grassmannian, is a point.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry

namespace Grassmannian

variable (K ι : Type u) [Field K] [IsEmpty ι]

/-- The Grassmannian without coordinates is a point. -/
theorem isIso_toBase_of_isEmpty : IsIso (toBase K ι 0) := by
  let J : Fin 0 → ι := Fin.elim0
  let R := HomogeneousLocalization.Away (grading K ι 0) (coordinate (k := K) J)
  have hsurj : Function.Surjective (algebraMap K R) := fun z => by
    obtain ⟨p, rfl⟩ := aeval_chartMatrix_surjective (k := K) J z
    obtain ⟨c, rfl⟩ := MvPolynomial.C_surjective (Fin 0 × ι) p
    exact ⟨c, (MvPolynomial.aeval_C _ _).symm⟩
  let θ : R →ₐ[K] K := liftPoint (0 : Matrix (Fin 0) ι K)
    (isUnit_eval_coordinate (k := K) (J := J) (by simp))
  have hb : Function.Bijective (algebraMap K R) :=
    ⟨fun a b h => by simpa using congrArg θ h, hsurj⟩
  have : IsIso (CommRingCat.ofHom (algebraMap K R)) :=
    (ConcreteCategory.isIso_iff_bijective _).2 hb
  let g := Proj.awayι (grading K ι 0) _ (coordinate_mem_grading J) one_pos
  have htop : g.opensRange = ⊤ := by
    rw [Proj.opensRange_awayι, ← iSup_basicOpen_coordinate K ι 0]
    exact le_antisymm (le_iSup (fun J' : Fin 0 → ι => Proj.basicOpen (grading K ι 0) (coordinate J')) J)
      (iSup_le fun J' => by rw [Subsingleton.elim J' J])
  have : IsIso g := by
    have : Epi g.base := by
      refine (TopCat.epi_iff_surjective _).2 fun x => ?_
      exact (htop.ge (show x ∈ (⊤ : (scheme K ι 0).Opens) from trivial))
    exact IsOpenImmersion.isIso g
  have h : g ≫ toBase K ι 0 = Spec.map (CommRingCat.ofHom (algebraMap K R)) := by
    rw [toBase, Proj.awayι_toSpecZero_assoc, ← Spec.map_comp]
    rfl
  exact IsIso.of_isIso_fac_left h

end Grassmannian

namespace LanglandsStatement

variable (K ι : Type u) [Field K] [Fintype ι] [IsEmpty ι]

/-- The disjoint union of the Grassmannians without coordinates is a point. -/
theorem isIso_latticeFactor_hom_of_isEmpty : IsIso (latticeFactor K ι).hom := by
  let d : Fin (Fintype.card ι + 1) := 0
  have : Unique (Fin (Fintype.card ι + 1)) :=
    { default := d, uniq := fun e => Fin.ext (by have := e.2; simp [d] at this ⊢; omega) }
  let F : Fin (Fintype.card ι + 1) → Scheme.{u} := fun e => (grassmannianScheme K ι e).left
  have hι : IsIso (Sigma.ι (fun e : Fin (Fintype.card ι + 1) => (grassmannianScheme K ι e).left) d) := by
    refine ⟨Sigma.desc fun e => eqToHom (congrArg F (Subsingleton.elim e d)), ?_, ?_⟩
    · rw [Sigma.ι_desc, eqToHom_refl]
    · refine Sigma.hom_ext _ _ fun e => ?_
      obtain rfl := Subsingleton.elim e d
      rw [Sigma.ι_desc_assoc, eqToHom_refl, Category.id_comp, Category.comp_id]
  have := Grassmannian.isIso_toBase_of_isEmpty K ι
  have hh : IsIso (grassmannianScheme K ι d).hom := this
  have w : Sigma.ι (fun e : Fin (Fintype.card ι + 1) => (grassmannianScheme K ι e).left) d ≫
      (latticeFactor K ι).hom = (grassmannianScheme K ι d).hom :=
    Sigma.ι_desc (fun e : Fin (Fintype.card ι + 1) => (grassmannianScheme K ι e).hom) d
  exact @IsIso.of_isIso_fac_left _ _ _ _ _ _ _ _ hι hh w

namespace MatrixRealisation

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] (ρ : MatrixRealisation k H)

/-- Over a field the ambient of level zero is the terminal object. -/
def isTerminalAmbientZero : IsTerminal (ρ.latticeAmbient 0 K) :=
  IsTerminal.ofUniqueHom
    (fun Y => Pi.lift fun j =>
      haveI : IsEmpty (ρ.Slots j 0) := ⟨fun p => p.down.2.elim0⟩
      haveI := isIso_latticeFactor_hom_of_isEmpty K (ρ.Slots j 0)
      Over.homMk (Y.hom ≫ inv (latticeFactor K (ρ.Slots j 0)).hom) (by simp))
    fun Y m => Pi.hom_ext _ _ fun j => by
      have : IsEmpty (ρ.Slots j 0) := ⟨fun p => p.down.2.elim0⟩
      have := isIso_latticeFactor_hom_of_isEmpty K (ρ.Slots j 0)
      refine Over.OverMorphism.ext ((cancel_mono (latticeFactor K (ρ.Slots j 0)).hom).1 ?_)
      exact (Over.w _).trans (Over.w _).symm

/-- Over a field the ambient of level zero is a point. -/
theorem isIso_latticeAmbient_zero_hom : IsIso (ρ.latticeAmbient 0 K).hom := by
  let e := (ρ.isTerminalAmbientZero K).uniqueUpToIso Over.mkIdTerminal
  rw [← Over.w e.hom]
  change IsIso (e.hom.left ≫ 𝟙 _)
  rw [Category.comp_id]
  exact inferInstanceAs (IsIso ((Over.forget _).map e.hom))

end MatrixRealisation

end LanglandsStatement

end
