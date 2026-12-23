/-
The second cohomology of the projective line.
-/
import Canon.Khovanov.UniversalFrobenius.Equivariant
import Canon.Lemmas.Khovanov.Equivariant.PointClass

/-!
# The class of a point generates the second cohomology of the projective line

The complement of a point of `ℂP¹` is contractible, so every class of `H²(ℂP¹; ℤ)` comes from one
relative to that complement, which by excision is a multiple of the class of the origin of `ℂ`.

## Main results

* `KhovanovB.exists_eq_smul_isPointClass`: the class of a point generates `H²(ℂP¹; ℤ)`.
-/

open AlgebraicTopology MulAction Topology DirectSum Set
open scoped LinearAlgebra.Projectivization

namespace OpenCochains

/-- Every class of degree two of `ℂ` relative to the complement of the origin is a multiple of the
class of the origin. -/
theorem exists_eq_smul_complexClass (c : relativeCohomology ℤ ℂ ℤ ({0}ᶜ : Set ℂ) 2) :
    ∃ r : ℤ, c = r • complexClass ℤ := by
  let snd : C(Unit × ℂ, ℂ) := ⟨Prod.snd, continuous_snd⟩
  obtain ⟨χ, hχ⟩ := Submodule.Quotient.mk_surjective _
    (relativeCohomology.map ℤ ℤ 2 snd mapsTo_snd_offSection c)
  obtain ⟨η, hη⟩ := Submodule.Quotient.mk_surjective _ (sectionClass ℤ Unit)
  obtain ⟨a, e, ha, he⟩ := CochainSystem.surjective_of_isExactAt_cone
    (thomHom (⟨Prod.fst, continuous_fst⟩ : C(Unit × ℂ, Unit)) η) (n := 1)
    (isExactAt_cone_section η hη 2) (c := ⟨χ.1, χ.2.1⟩) (mem_pairVanish_univ_iff.2 χ.2.2)
  have hχ' : χ.1 = cochainCupAux (LinearMap.mul ℤ ℤ) 0 2 2
      (singularCochainMap ℤ ℤ 0 (⟨Prod.fst, continuous_fst⟩ : C(Unit × ℂ, Unit)) a.1) η.1 +
        singularCoboundary ℤ (Unit × ℂ) ℤ 1 e.1 := by
    have h := mem_pairVanish_univ_iff.1 he
    change χ.1 - _ - _ = 0 at h
    rwa [sub_sub, sub_eq_zero] at h
  refine ⟨a.1 (SingularSimplex.vertexAt ()), ?_⟩
  set r := a.1 (SingularSimplex.vertexAt ())
  have hc : singularCochainMap ℤ ℤ 0 (⟨Prod.fst, continuous_fst⟩ : C(Unit × ℂ, Unit)) a.1 =
      fun _ => r := by
    rw [show a.1 = functionCochain ℤ fun _ : Unit => r from funext fun v => by
      obtain ⟨x, rfl⟩ := SingularSimplex.exists_vertexAt v
      rw [functionCochain_vertexAt], singularCochainMap_functionCochain]
    rfl
  have key : relativeCohomology.map ℤ ℤ 2 snd mapsTo_snd_offSection c =
      r • sectionClass ℤ Unit := by
    rw [← hχ, ← hη, ← Submodule.Quotient.mk_smul]
    refine (relativeCohomology.mk_eq_mk_iff _ _).2 (mem_relativeCoboundaries_succ_iff.2
      ⟨e.1, e.2, ?_⟩)
    change _ = χ.1 - r • η.1
    rw [hχ', hc, show cochainCupAux (LinearMap.mul ℤ ℤ) 0 2 2 (fun _ => r) η.1 = r • η.1 from
      funext fun s => cochainCupAux_one_const _ _ s]
    abel
  have h := congrArg (relativeCohomology.map ℤ ℤ 2 (fibreInclusion (X := Unit) ())
    (mapsTo_fibreInclusion ())) key
  rw [map_smul] at h
  exact (relativeCohomology.map_map_of_comp_eq_id ℤ ℤ 2 snd (fibreInclusion ())
    mapsTo_snd_offSection (mapsTo_fibreInclusion ()) rfl c).symm.trans h

end OpenCochains

namespace KhovanovB

/-- Forgetting the subspace is onto in degree `2` when the second cohomology of the subspace is
zero. -/
theorem surjective_forget_two {X : Type} [TopologicalSpace X] {S : Set X}
    (hS : Subsingleton (singularCohomologyB ℤ ↥S ℤ 2)) :
    Function.Surjective (relativeCohomology.forget ℤ X ℤ S 2) := by
  intro c
  obtain ⟨φ, rfl⟩ := singularCohomologyB.exists_mk_eq c
  let r := singularCochainMap ℤ ℤ 2 ((ContinuousMap.id X).restrict S) φ.1
  have hd : singularCoboundary ℤ ↥S ℤ 2 r = 0 := by
    rw [← singularCochainMap_singularCoboundary, LinearMap.mem_ker.1 φ.2, map_zero]
  obtain ⟨ζ, hζ⟩ := mem_singularCoboundaries_succ_iff.1 (singularCohomologyB.mk_eq_zero_iff.1
    (hS.elim (Submodule.Quotient.mk
      (⟨r, LinearMap.mem_ker.2 hd⟩ : singularCocyclesB ℤ ↥S ℤ 2) :
        singularCohomologyB ℤ ↥S ℤ 2) 0))
  let ψ := φ.1 - singularCoboundary ℤ X ℤ 1
    (singularCochainExtend ℤ ℤ 1 ((ContinuousMap.id X).restrict S) ζ)
  have hψ : ψ ∈ relativeCochains ℤ X ℤ S 2 := by
    rw [mem_relativeCochains_iff_restrict_eq_zero, map_sub, singularCochainMap_singularCoboundary,
      singularCochainMap_singularCochainExtend 1 _ (restrict_id_injective S), hζ, sub_self]
  have hψ' : singularCoboundary ℤ X ℤ 2 ψ = 0 := by
    rw [map_sub, LinearMap.mem_ker.1 φ.2, singularCoboundary_sq_apply, sub_zero]
  refine ⟨Submodule.Quotient.mk ⟨ψ, hψ, hψ'⟩, ?_⟩
  refine (singularCohomologyB.mk_eq_mk_iff (φ := ⟨ψ, LinearMap.mem_ker.2 hψ'⟩) (ψ := φ)).2
    (mem_singularCoboundaries_succ_iff.2
      ⟨-singularCochainExtend ℤ ℤ 1 ((ContinuousMap.id X).restrict S) ζ, ?_⟩)
  rw [map_neg]
  show _ = ψ - φ.1
  simp [ψ]

/-- **The class of a point generates `H²(ℂP¹; ℤ)`.** -/
theorem exists_eq_smul_isPointClass {w : singularCohomologyB ℤ (ℙ ℂ (Fin 2 → ℂ)) ℤ 2}
    (hw : IsPointClass w) (x : singularCohomologyB ℤ (ℙ ℂ (Fin 2 → ℂ)) ℤ 2) :
    ∃ k : ℤ, x = k • w := by
  have := contractibleSpace_compl_basePoint
  obtain ⟨v, rfl⟩ := surjective_forget_two (subsingleton_singularCohomology_of_contractibleSpace
    (R := ℤ) (A := ℤ) ↥({basePoint}ᶜ : Set (ℙ ℂ (Fin 2 → ℂ))) two_ne_zero) x
  obtain ⟨v₀, hv₀, rfl⟩ := hw
  let j : C(ℂ, Fin 1 → ℂ) := ⟨fun z _ => z, continuous_pi fun _ => continuous_id⟩
  have hj : MapsTo j ({0}ᶜ : Set ℂ) ({0}ᶜ : Set (Fin 1 → ℂ)) := fun _ hz h => hz (congrFun h 0)
  obtain ⟨r, hr⟩ := OpenCochains.exists_eq_smul_complexClass
    (relativeCohomology.map ℤ ℤ 2 j hj (relativeCohomology.map ℤ ℤ 2 baseChart mapsTo_baseChart v))
  refine ⟨r, ?_⟩
  rw [← map_smul]
  refine congrArg _ (bijective_map_baseChart.1 ?_)
  rw [map_smul, hv₀, OpenCochains.complexGenerator_one, ← map_smul, ← hr]
  refine (relativeCohomology.map_map_of_comp_eq_id ℤ ℤ 2 j OpenCochains.oneCoord hj
    OpenCochains.mapsTo_oneCoord ?_ _).symm
  ext z i
  rw [Subsingleton.elim i 0]
  rfl

end KhovanovB
