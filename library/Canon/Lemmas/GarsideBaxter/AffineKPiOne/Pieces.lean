import Canon.Lemmas.Coxeter.ArtinKPiOne.Amalgam
import Canon.Lemmas.Coxeter.ArtinKPiOne.ParabolicInjective
import Canon.Lemmas.GarsideBaxter.DualArtin.LiftProd
import Canon.Lemmas.GarsideBaxter.DualArtin.ToDual
import Canon.Lemmas.GarsideBaxter.NonCrossing.FiniteGerm
import Canon.Lemmas.GarsideBaxter.NonCrossing.ParabolicInterval
import Canon.Lemmas.GarsideBaxter.Polyhedron.FlagPieces
import Canon.Lemmas.GarsideBaxter.Polyhedron.IntervalCover
import Canon.Lemmas.GarsideBaxter.TubeLink

/-!
# The pieces of the dual Salvetti complex

A lift `L` of the interval `[1, c]` to the Artin group gives a complex on the Artin group: the
chains whose quotients are lifts of elements below `c_T` for one spherical `T`. It is covered by
the pieces over the cosets of the spherical parabolic subgroups. The dual Artin group of the
subsystem on `T` maps isomorphically onto the parabolic subgroup, so a piece is a translate of the
flag complex of a finite noncrossing lattice and is finitely null; every face has a least piece.

* `GarsideBaxter.parabolicSimples`, `GarsideBaxter.parabolicComplex`: the complex.
* `GarsideBaxter.exists_dualHom_parabolic`: the dual Artin group of a subsystem in the Artin group.
* `GarsideBaxter.isFinitelyNull_piece`: the pieces are finitely null.
* `GarsideBaxter.exists_least_piece`: the least piece of a face.
* `GarsideBaxter.isCompactlyNull_tubeCover_of_parabolicComplex`: a finitely null complex makes
  the covering space of the orbit space compactly null.
-/

namespace GarsideBaxter

open CoxeterMatrix Polyhedron Module

/-- The degree is positive on the values of a graded map other than the identity. -/
theorem Polyhedron.IsGradedMap.deg_pos {B W G : Type*} [Group W] [Group G] {M : CoxeterMatrix B}
    {cs : CoxeterSystem M W} {w : W} {φ : W → G} {deg : G → ℤ} (hφ : IsGradedMap cs w φ deg)
    {x : G} (hx : x ∈ φ '' reflectionInterval cs w) (hx1 : x ≠ 1) : 0 < deg x := by
  obtain ⟨u, hu, rfl⟩ := hx
  rw [hφ.deg_map u hu]
  exact Int.natCast_pos.2 <| Nat.pos_of_ne_zero fun h0 =>
    hx1 (by rw [eq_one_of_reflectionLength_eq_zero _ h0, hφ.map_one])

variable {B : Type*} (M : CoxeterMatrix B)

/-- The spherical sets of generators. -/
def sphericalTypes : Set (Set B) := {T | Finite (M.toCoxeterSystem.parabolicSubgroup T)}

/-- The lifts of the elements below the parabolic Coxeter element of `T`. -/
def parabolicSimples (l : List B) (L : M.Group → M.BraidGroup) (T : Set B) : Set M.BraidGroup :=
  L '' belowParabolic M l T

/-- The chains of lifts of elements below one spherical parabolic Coxeter element. -/
def parabolicComplex (l : List B) (L : M.Group → M.BraidGroup) :
    PreAbstractSimplicialComplex M.BraidGroup :=
  typedFlag (sphericalTypes M) (parabolicSimples M l L)

variable {M} [Fintype B] [DecidableEq B] {l : List B} (hl : l.Nodup) (hmem : ∀ b, b ∈ l)
variable (hker : finrank ℝ (LinearMap.ker (cartanForm M)) ≤ 1)
variable {L : M.Group → M.BraidGroup}
variable (hL : IsGradedMap M.toCoxeterSystem (M.toCoxeterSystem.wordProd l) L
  fun a => (BraidGroup.exponentSum M a).toAdd)

include hl hmem hker hL in
/-- The degree is positive on the simple elements other than the identity. -/
theorem exponentSum_pos_of_mem_parabolicSimples {T : Set B} {x : M.BraidGroup}
    (hx : x ∈ parabolicSimples M l L T) (hx1 : x ≠ 1) :
    0 < (BraidGroup.exponentSum M x).toAdd :=
  hL.deg_pos (Set.image_mono (belowParabolic_subset hl hmem hker T) hx) hx1

variable (hsimple : ∀ i, L (M.simple i) = M.braidGenerator i)

include hl hmem hker hL hsimple in
/-- **Compatibility of the lifts.**  The dual Artin group of the subsystem on `T` maps
isomorphically onto the parabolic subgroup, its simple elements onto those of `T`. -/
theorem exists_dualHom_parabolic (T : Set B) :
    ∃ f : DualArtinGroup (M.restrict T).toCoxeterSystem
        ((M.restrict T).toCoxeterSystem.wordProd (restrictList T l)) →* M.BraidGroup,
      Function.Injective f ∧ f.range = (M.restrictBraidHom T).range ∧
        parabolicSimples M l L T = f '' (dualLift (M.restrict T).toCoxeterSystem
          ((M.restrict T).toCoxeterSystem.wordProd (restrictList T l)) ''
            reflectionInterval (M.restrict T).toCoxeterSystem
              ((M.restrict T).toCoxeterSystem.wordProd (restrictList T l))) := by
  classical
  have hsub := fun w hw => reflectionLength_restrictHom_of_mem (w := w) hl hmem hker T hw
  have hin := fun w hw => belowParabolic_subset hl hmem hker T (hsub w hw).2
  have hF : IsIntervalMul (M.restrict T).toCoxeterSystem
      ((M.restrict T).toCoxeterSystem.wordProd (restrictList T l))
      (fun w => L (M.toCoxeterSystem.restrictHom T w)) := fun a ha b hb hab hlen => by
    simp only [map_mul]
    refine hL.map_mul _ (hin a ha) _ (hin b hb) (by rw [← map_mul]; exact hin _ hab) ?_
    rw [← map_mul, (hsub _ hab).1, (hsub a ha).1, (hsub b hb).1, hlen]
  obtain ⟨φ, hφ, hsurj⟩ := DualArtinGroup.exists_braidGroupHom_surjective
    (cs := (M.restrict T).toCoxeterSystem) (nodup_restrictList T hl) rfl
    fun t => (mem_restrictList T).2 (hmem t)
  have hcomp : (dualArtinLift hF).comp φ = M.restrictBraidHom T :=
    BraidGroup.hom_ext fun t => by
      simp [hφ, dualArtinLift_of, M.restrictBraidHom_braidGenerator, M.restrictHom_simple, hsimple]
  refine ⟨dualArtinLift hF, fun x y h => ?_, ?_, ?_⟩
  · obtain ⟨a, rfl⟩ := hsurj x
    obtain ⟨b, rfl⟩ := hsurj y
    exact congrArg φ (M.restrictBraidHom_injective T (by simpa [← hcomp] using h))
  · rw [← hcomp, MonoidHom.range_comp, MonoidHom.range_eq_top.2 hsurj, MonoidHom.range_eq_map]
  · rw [parabolicSimples, belowParabolic_eq_image hl hmem hker T, Set.image_image, Set.image_image]
    exact Set.image_congr fun w hw =>
      (dualArtinLift_apply hF (isGradedMap_dualLift _ _).map_mul dualLift_of hw).symm

include hl hmem hker hL hsimple in
/-- The simple elements of a type lie in its parabolic subgroup. -/
theorem parabolicSimples_subset_range (T : Set B) :
    parabolicSimples M l L T ⊆ (M.restrictBraidHom T).range := by
  obtain ⟨f, -, hrange, himage⟩ := exists_dualHom_parabolic hl hmem hker hL hsimple T
  rw [himage, ← hrange]
  rintro _ ⟨y, -, rfl⟩
  exact ⟨y, rfl⟩

include hl hmem hker hL hsimple in
/-- **Nullity of the pieces.**  Over a coset of a spherical parabolic subgroup the piece is finitely
null. -/
theorem isFinitelyNull_piece {T : Set B} (hT : T ∈ sphericalTypes M)
    (c : M.BraidGroup ⧸ (M.restrictBraidHom T).range) :
    IsFinitelyNull (cosetPiece (parabolicSimples M l L T) c) := by
  classical
  have : Finite (M.restrict T).Group := (M.finite_parabolicSubgroup_iff T).1 hT
  obtain ⟨f, hf, hrange, himage⟩ := exists_dualHom_parabolic hl hmem hker hL hsimple T
  exact isFinitelyNull_cosetPiece hf himage (NonCrossing.isFinitelyNull_flag_dualArtinGroup
    (M.restrict T) _ (nodup_restrictList T hl) fun t => (mem_restrictList T).2 (hmem t)) hrange c

include hl hmem hker hL hsimple in
/-- **The least piece of a face.**  The spherical types and cosets whose pieces contain a face
have a least one. -/
theorem exists_least_piece {σ : Finset M.BraidGroup} (hσ : σ ∈ (parabolicComplex M l L).faces) :
    ∃ T ∈ sphericalTypes M, ∃ c : M.BraidGroup ⧸ (M.restrictBraidHom T).range,
      σ ∈ (cosetPiece (parabolicSimples M l L T) c).faces ∧
        ∀ T' ∈ sphericalTypes M, ∀ c' : M.BraidGroup ⧸ (M.restrictBraidHom T').range,
          σ ∈ (cosetPiece (parabolicSimples M l L T') c').faces →
            T ⊆ T' ∧ ∀ g : M.BraidGroup, (g : M.BraidGroup ⧸ (M.restrictBraidHom T).range) = c →
              (g : M.BraidGroup ⧸ (M.restrictBraidHom T').range) = c' := by
  refine exists_least_type (H := fun T => (M.restrictBraidHom T).range)
    (deg := BraidGroup.exponentSum M) (fun T hT T' _ => ?_)
    (fun T _ => parabolicSimples_subset_range hl hmem hker hL hsimple T)
    (fun T T' h => M.range_restrictBraidHom_mono h)
    (fun T hT x hx hx1 => exponentSum_pos_of_mem_parabolicSimples hl hmem hker hL hx hx1) hσ
  have hfin : Finite (M.toCoxeterSystem.parabolicSubgroup (T ∩ T')) :=
    M.finite_parabolicSubgroup_of_subset Set.inter_subset_left hT
  have : Finite (M.restrict (T ∩ T' : Set B)).Group := (M.finite_parabolicSubgroup_iff _).1 hfin
  refine ⟨hfin, ?_⟩
  rw [parabolicSimples, belowParabolic_inter hl hmem hker]
  exact hL.injOn.image_inter (belowParabolic_subset hl hmem hker T)
    (belowParabolic_subset hl hmem hker T')

include hl hmem hker hL hsimple in
/-- **The covering space from a finitely null parabolic complex**: it is compactly null. -/
theorem isCompactlyNull_tubeCover_of_parabolicComplex
    (hnull : IsFinitelyNull (parabolicComplex M l L)) :
    IsCompactlyNull (Set.univ : Set M.TubeCover) := by
  refine isCompactlyNull_tubeCover_of_complex (parabolicComplex M l L) hnull
    (fun p => cosetPiece (parabolicSimples M l L p.set) p.coset)
    (fun p q h => cosetPiece_mono (Set.image_mono (belowParabolic_mono hl h.1)) h.2)
    (fun p => cosetPiece_le_typedFlag p.finite _)
    (fun p => isFinitelyNull_piece hl hmem hker hL hsimple p.finite _) fun σ hσ => ?_
  obtain ⟨T, hT, c, hσc, hle⟩ := exists_least_piece hl hmem hker hL hsimple hσ
  exact ⟨⟨T, hT, c⟩, hσc, fun q hq => hle q.set q.finite q.coset hq⟩

end GarsideBaxter
