import Canon.AlgebraicTopology.StableHomotopy.StableMadsenTillmann
import Canon.AlgebraicTopology.StableHomotopy.TypeP
import Canon.Lemmas.FurtherNotions.RotationSymmetry.Tower
import Canon.Lemmas.StableHomotopy.SphereFamilyNull

/-!
# The family of spheres of a symmetry type of rotations

The collapse map of the universal family of spheres is natural in the groups. A stabilization by
groups of rotations maps to that of the groups `SO(m)`, and the class of the sphere goes to the
class of the sphere. So its image under the collapse map is not trivial if that for `SO(m)` is not.

## Main results

* `FurtherNotions.RotationSymmetry.sphereFun_map_hom`: the collapse map is natural in the groups.
* `FurtherNotions.RotationSymmetry.homotopyGroupMap_sphereClass_ne_one`: the comparison with `SO(m)`.
-/

open Matrix CategoryTheory StiefelThom SymmetryType SymmetryType.Stabilization

noncomputable section

namespace FurtherNotions.RotationSymmetry

section Natural

variable {Γ₁ Γ₁' Γ₂ Γ₂' : Type} [Group Γ₁] [Group Γ₁'] [Group Γ₂] [Group Γ₂'] {n q : ℕ}
  {P₁ P₁' P₂ P₂' : Type} [MulAction Γ₁ P₁] [MulAction Γ₁' P₁'] [MulAction Γ₂ P₂]
  [MulAction Γ₂' P₂'] {ι₁ : Γ₁ →* Γ₁'} {ι₂ : Γ₂ →* Γ₂'}
  {ρ₁ : Γ₁ →* orthogonalGroup (Fin n) ℝ} {ρ₁' : Γ₁' →* orthogonalGroup (Fin (n + 1)) ℝ}
  {ρ₂ : Γ₂ →* orthogonalGroup (Fin n) ℝ} {ρ₂' : Γ₂' →* orthogonalGroup (Fin (n + 1)) ℝ}

/-- The collapse map of the universal family of spheres is natural in the groups. -/
theorem sphereFun_map_hom (H₁ : IsSphereQuotient ι₁ ρ₁ ρ₁') (H₂ : IsSphereQuotient ι₂ ρ₂ ρ₂')
    {f₁ : P₁' → P₁} (hf₁ : ∀ γ p, f₁ (ι₁ γ • p) = γ • f₁ p)
    {f₂ : P₂' → P₂} (hf₂ : ∀ γ p, f₂ (ι₂ γ • p) = γ • f₂ p)
    {φ : Γ₁ →* Γ₂} (hφ : ∀ γ, ρ₂ (φ γ) = ρ₁ γ) {φ' : Γ₁' →* Γ₂'} (hφ' : ∀ γ, ρ₂' (φ' γ) = ρ₁' γ)
    {t : P₁ → P₂} (ht : ∀ γ p, t (γ • p) = φ γ • t p)
    {t' : P₁' → P₂'} (ht' : ∀ γ p, t' (γ • p) = φ' γ • t' p)
    (h : ∀ p, f₂ (t' p) = t (f₁ p)) (x : Space ρ₁' P₁' false n q) :
    sphereFun H₂ hf₂ (Space.map hφ' ht' x) = Space.map hφ ht (sphereFun H₁ hf₁ x) := by
  rcases Space.exists_isAligned H₁ x with rfl | ⟨y, hy, rfl⟩
  · rfl
  · have hy' : Disc.IsAligned (Disc.map t' y) := hy
    refine (sphereFun_mk H₂ hf₂ hy').trans (Eq.trans ?_
      (congrArg (Space.map hφ ht) (sphereFun_mk H₁ hf₁ hy)).symm)
    exact congrArg (Space.mk ρ₂) (Subtype.ext (Prod.ext (h _) rfl))

/-- The class of the fibre sphere is natural in the groups. -/
theorem homotopyGroupMap_fibreClass [TopologicalSpace P₁'] [TopologicalSpace P₂']
    {φ' : Γ₁' →* Γ₂'} (hφ' : ∀ γ, ρ₂' (φ' γ) = ρ₁' γ)
    {t' : P₁' → P₂'} (ht' : ∀ γ p, t' (γ • p) = φ' γ • t' p) (htc : Continuous t') (p : P₁') :
    (spectrumMap hφ' ht' htc false).homotopyGroupMap n (fibreClass ρ₁' p) =
      fibreClass ρ₂' (t' p) :=
  rfl

end Natural

variable {n : ℕ} {H : Type} [Group H] [TopologicalSpace H] {S : SymmetryType n H}
  (T : S.Stabilization)
  (hT : ∀ k (g : T.group k), (T.ρ k g : Matrix (Fin (n + k)) (Fin (n + k)) ℝ).det = 1)

/-- The matrices of a stabilization by rotations, as elements of `SO(m)`. -/
def toSpecial (k : ℕ) : T.group k →ₜ* (Stabilization.special n).group k where
  toFun g := ⟨(T.ρ k g).1, mem_specialOrthogonalGroup_iff.2 ⟨(T.ρ k g).2, hT k g⟩⟩
  map_one' := Subtype.ext (congrArg (fun A : orthogonalGroup (Fin (n + k)) ℝ => A.1)
    (map_one (T.ρ k)))
  map_mul' a b := Subtype.ext (congrArg (fun A : orthogonalGroup (Fin (n + k)) ℝ => A.1)
    (map_mul (T.ρ k) a b))
  continuous_toFun := (continuous_subtype_val.comp (T.continuous_ρ k)).subtype_mk _

/-- The homomorphism of a stabilization by rotations to `SO(m)` on the extended groups. -/
def extendedToSpecial (k : ℕ) :
    T.extendedGroup k →ₜ* (Stabilization.special n).extendedGroup k where
  toFun x := ⟨(toSpecial T hT (k + 3) x.1.1, x.1.2), Subtype.ext (congrArg Subtype.val x.2)⟩
  map_one' := Subtype.ext (Prod.ext (map_one (toSpecial T hT (k + 3))) rfl)
  map_mul' a b := Subtype.ext (Prod.ext (map_mul (toSpecial T hT (k + 3)) a.1.1 b.1.1) rfl)
  continuous_toFun := (((toSpecial T hT (k + 3)).continuous_toFun.comp
    (continuous_fst.comp continuous_subtype_val)).prodMk
      (continuous_snd.comp continuous_subtype_val)).subtype_mk _

/-- The homomorphisms to the extended groups of `SO(m)` commute with the inclusions. -/
theorem extendedToSpecial_incl (k : ℕ) (x : T.extendedGroup k) :
    extendedToSpecial T hT (k + 1) (T.extendedIncl k x) =
      (Stabilization.special n).extendedIncl k (extendedToSpecial T hT k x) :=
  Subtype.ext (Prod.ext (Subtype.ext (congrArg
    (fun A : orthogonalGroup (Fin (n + (k + 3) + 1)) ℝ => A.1) (T.ρ_incl (k + 3) x.1.1))) rfl)

/-- A homomorphism takes the vertex `1` of Milnor's join to the vertex `1`. -/
theorem mapFun_vertex_one {G G' : Type} [Group G] [Group G'] (φ : G →* G') :
    MilnorJoin.mapFun φ (MilnorJoin.vertex 1) = MilnorJoin.vertex 1 := by
  refine MilnorJoin.Point.ext rfl (funext fun i => ?_)
  show φ (Pi.mulSingle (M := fun _ => G) 0 1 i) = Pi.mulSingle (M := fun _ => G') 0 1 i
  rw [Pi.mulSingle_one, Pi.mulSingle_one]
  exact map_one φ

/-- The source of the collapse map of the universal family of spheres. -/
abbrev sphereSource {n : ℕ} {H : Type} [Group H] [TopologicalSpace H] {S : SymmetryType n H}
    (T : S.Stabilization) (k : ℕ) : GSpectrum.{0} ℤˣ :=
  reflectionSpectrum (sign (T.extendedRep (k + 1))) (rotation (T.extendedRep (k + 1)))
    (MonoidHom.id (T.extendedGroup (k + 1))) false (n + k)

/-- The map of the sources of the collapse maps, from a stabilization by rotations to `SO(m)`. -/
def sourceToSpecial (k : ℕ) : (sphereSource T k).toSequentialSpectrum ⟶
    (sphereSource (Stabilization.special n) k).toSequentialSpectrum :=
  spectrumMap (φ := (extendedToSpecial T hT (k + 1)).toMonoidHom) (fun _ => rfl)
    (f := ReflectionJoin.map _ _ _ _ (extendedToSpecial T hT (k + 1)).toMonoidHom)
    (ReflectionJoin.map_smul (fun _ => rfl) fun _ => rfl)
    (ReflectionJoin.continuous_map (extendedToSpecial T hT (k + 1)).continuous_toFun) false

/-- The map of the sources takes the class of the sphere to the class of the sphere. -/
theorem homotopyGroupMap_sourceToSpecial (k : ℕ) :
    (sourceToSpecial T hT k).homotopyGroupMap (n + k : ℕ) (T.sphereClass k) =
      (Stabilization.special n).sphereClass k :=
  congrArg (fun e => fibreClass (P := ReflectionJoin
      (sign ((Stabilization.special n).extendedRep (k + 1)))
      (MonoidHom.id ((Stabilization.special n).extendedGroup (k + 1))))
    (rotation ((Stabilization.special n).extendedRep (k + 1))) (e, 1))
    (mapFun_vertex_one (extendedToSpecial T hT (k + 1)).toMonoidHom)

variable [NeZero n]

/-- The map of the spectra `Σᵐ MTH_m^β`, from a stabilization by rotations to `SO(m)`. -/
def suspensionToSpecial (k : ℕ) :
    (T.equivariantMadsenTillmannSuspension k).toSequentialSpectrum ⟶
      ((Stabilization.special n).equivariantMadsenTillmannSuspension k).toSequentialSpectrum :=
  spectrumMap (φ := (extendedToSpecial T hT k).toMonoidHom) (fun _ => rfl)
    (f := ReflectionJoin.map _ _ _ _ (extendedToSpecial T hT (k + 1)).toMonoidHom)
    (ReflectionJoin.map_smul (fun x => (extendedToSpecial_incl T hT k x).symm) fun _ => rfl)
    (ReflectionJoin.continuous_map (extendedToSpecial T hT (k + 1)).continuous_toFun) true

/-- The maps to the spectra of `SO(m)` commute with the collapse maps. -/
theorem sourceToSpecial_comp_sphereFamily (k : ℕ) :
    sourceToSpecial T hT k ≫ ((Stabilization.special n).sphereFamily k).hom =
      (T.sphereFamily k).hom ≫ suspensionToSpecial T hT k :=
  SequentialSpectrum.hom_ext fun _ x => sphereFun_map_hom (T.isSphereQuotient_extendedIncl k)
    ((Stabilization.special n).isSphereQuotient_extendedIncl k)
    (f₁ := ReflectionJoin.restrict _ _ (T.extendedEmbedding k).toMonoidHom)
    (ReflectionJoin.restrict_smul fun _ => rfl)
    (f₂ := ReflectionJoin.restrict _ _ ((Stabilization.special n).extendedEmbedding k).toMonoidHom)
    (ReflectionJoin.restrict_smul fun _ => rfl)
    (φ := (extendedToSpecial T hT k).toMonoidHom) (fun _ => rfl)
    (φ' := (extendedToSpecial T hT (k + 1)).toMonoidHom) (fun _ => rfl)
    (ReflectionJoin.map_smul (fun x => (extendedToSpecial_incl T hT k x).symm) fun _ => rfl)
    (ReflectionJoin.map_smul (fun _ => rfl) fun _ => rfl) (fun _ => rfl) x

include hT in
/-- If the image of the class of the sphere under the collapse map is not trivial for `SO(m)`, it is
not trivial for a stabilization by rotations. -/
theorem homotopyGroupMap_sphereClass_ne_one (k : ℕ)
    (h : ((Stabilization.special n).sphereFamily k).hom.homotopyGroupMap (n + k : ℕ)
      ((Stabilization.special n).sphereClass k) ≠ 1) :
    (T.sphereFamily k).hom.homotopyGroupMap (n + k : ℕ) (T.sphereClass k) ≠ 1 := fun h1 => h (by
  rw [← homotopyGroupMap_sourceToSpecial T hT k, ← SequentialSpectrum.Hom.homotopyGroupMap_comp,
    sourceToSpecial_comp_sphereFamily, SequentialSpectrum.Hom.homotopyGroupMap_comp, h1, map_one])

end FurtherNotions.RotationSymmetry
