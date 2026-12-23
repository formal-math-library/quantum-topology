import Canon.AlgebraicTopology.Spectrum.SModule.RelativeSmash
import Canon.Lemmas.StableHomotopy.BasedSetRightModule
import Canon.Lemmas.StableHomotopy.SphereBraidUnit

/-!
# Unit laws and functoriality of the relative smash product

The right unit `ρ_M = λ_M ∘ τ` of a smash structure is coherent with the associativity isomorphism
on S-modules, so the relative smash product of a right module `M` with the algebra `R` over `R` is
`M`. When the unit `S → R` is an isomorphism, as for `R = S`, the relative smash product over `R`
is the smash product over `S`.

No coequalizers are assumed to exist, and the symmetry is not assumed to square to the identity.

## Main results

* `FoundationalLemmas.RelativeSmash.assoc_comp_map_rightUnit`: `ρ_{X ∧ Y} = (1 ∧ ρ_Y) ∘ α`.
* `FoundationalLemmas.RelativeSmash.exists_relativeSmash_selfRModule`: `M ∧_R R = M`.
* `FoundationalLemmas.RelativeSmash.isIso_π_of_isIso_unit`: `M ∧_S N → M ∧_R N` is an isomorphism
  when `S → R` is one.
* `FoundationalLemmas.RelativeSmash.existsUnique_map_left`: functoriality in the right module.
-/

universe u v

open CategoryTheory Limits CoordinateFree CoordinateFree.LSmashStructure.SAlgebra

noncomputable section

namespace FoundationalLemmas.RelativeSmash

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  {𝕃 : Monad (Spectrum.{u, v} (IndexingSet.univ : IndexingSet U))} {L : LSmashStructure 𝕃}

/-- The right unit `λ ∘ τ : M ∧ S → M` is natural. -/
theorem rightUnit_naturality {A B : 𝕃.Algebra} (f : A ⟶ B) :
    (L.smash.map f).app L.sphere ≫ (L.braid B L.sphere).hom ≫ L.unitMap.app B =
      ((L.braid A L.sphere).hom ≫ L.unitMap.app A) ≫ f := by
  have h := L.unitMap.naturality f
  simp only [Functor.id_obj, Functor.id_map] at h
  rw [← Category.assoc, L.braid_naturality_left f L.sphere, Category.assoc, h, ← Category.assoc]

/-- Smashing with the sphere is faithful on S-modules. -/
theorem eq_of_map_sphere_eq {A B : 𝕃.Algebra} (hA : L.IsSModule A) {f g : A ⟶ B}
    (h : (L.smash.map f).app L.sphere = (L.smash.map g).app L.sphere) : f = g := by
  have : IsIso (L.unitMap.app A) := hA
  have hf := rightUnit_naturality (L := L) f
  rw [h, rightUnit_naturality] at hf
  exact ((cancel_epi _).1 hf).symm

/-- On S-modules the right unit of a smash product is `(1 ∧ ρ) ∘ α`. -/
theorem assoc_comp_map_rightUnit {X : 𝕃.Algebra} (hX : L.IsSModule X) (Y : 𝕃.Algebra) :
    (L.assoc X Y L.sphere).hom ≫
        (L.smash.obj X).map ((L.braid Y L.sphere).hom ≫ L.unitMap.app Y) =
      (L.braid ((L.smash.obj X).obj Y) L.sphere).hom ≫
        L.unitMap.app ((L.smash.obj X).obj Y) := by
  refine eq_of_map_sphere_eq (L.isSModule_smash (L.isSModule_smash hX Y) L.sphere) ?_
  have h₁ := L.assoc_naturality_right X Y (L.unitMap.app L.sphere)
  have h₂ := L.assoc_comp_map_unitMap ((L.smash.obj X).obj Y) L.sphere
  have h₃ := L.assoc_naturality_middle X ((L.braid Y L.sphere).hom ≫ L.unitMap.app Y) L.sphere
  simp only [Functor.id_obj] at h₁ h₂ h₃ ⊢
  rw [← cancel_mono (L.assoc X Y L.sphere).hom, ← h₂, Category.assoc, h₁,
    ← reassoc_of% L.pentagon, ← Functor.map_comp, L.assoc_comp_map_unitMap, Functor.map_comp,
    NatTrans.comp_app, Category.assoc, h₃]

variable {R : L.SAlgebra}

/-- **`M ∧_R R = M`.** A right module `M`, with the action of `R` on it as quotient map, is a
relative smash product of `M` and the algebra `R`. -/
theorem exists_relativeSmash_selfRModule (M : R.RightMod) :
    ∃ (P : RelativeSmash M (L.selfRModule R)) (e : P.obj.obj ≅ M.carrier),
      P.π.hom ≫ e.hom = M.ract := by
  have : IsIso (L.unitMap.app M.carrier) := M.isSModule
  have : IsIso (L.unitMap.app ((L.smash.obj M.carrier).obj R.carrier.obj)) :=
    L.isSModule_smash M.isSModule _
  let s : M.carrier ⟶ (L.smash.obj M.carrier).obj R.carrier.obj :=
    inv ((L.braid M.carrier L.sphere).hom ≫ L.unitMap.app M.carrier) ≫
      (L.smash.obj M.carrier).map R.unit
  let t : (L.smash.obj M.carrier).obj R.carrier.obj ⟶
      (L.smash.obj ((L.smash.obj M.carrier).obj R.carrier.obj)).obj R.carrier.obj :=
    inv ((L.braid _ L.sphere).hom ≫ L.unitMap.app _) ≫ (L.smash.obj _).map R.unit
  have hs : s ≫ M.ract = 𝟙 _ := by
    rw [Category.assoc, M.ract_unit, IsIso.inv_hom_id]
  have ht₁ : t ≫ (L.smash.map M.ract).app R.carrier.obj = M.ract ≫ s := by
    rw [Category.assoc, IsIso.inv_comp_eq,
      (L.smash.map M.ract).naturality]
    have hn := (rightUnit_naturality (L := L) M.ract).symm
    simp only [Functor.id_obj] at hn
    refine Eq.trans ?_ ((congrArg (· ≫ s) hn.symm).trans (Category.assoc _ _ _))
    simp only [s, Category.assoc]
    simp
  have ht₂ : t ≫ (L.assoc M.carrier R.carrier.obj R.carrier.obj).hom ≫
      (L.smash.obj M.carrier).map R.mul = 𝟙 _ := by
    rw [Category.assoc, IsIso.inv_comp_eq, Category.comp_id,
      reassoc_of% (L.assoc_naturality_right M.carrier R.carrier.obj R.unit), ← Functor.map_comp,
      R.mul_unit, assoc_comp_map_rightUnit M.isSModule]
  refine ⟨{
    obj := ⟨M.carrier, M.isSModule⟩
    π := ObjectProperty.homMk M.ract
    condition := ObjectProperty.hom_ext _ (M.ract_assoc.trans (Category.assoc _ _ _).symm)
    isColimit := Cofork.IsColimit.mk' _ fun c =>
      ⟨ObjectProperty.homMk (s ≫ c.π.hom), ObjectProperty.hom_ext _ ?_, fun {m} hm => ?_⟩ },
    Iso.refl _, Category.comp_id _⟩
  · have hc := congrArg (fun φ => φ.hom) c.condition
    change (L.smash.map M.ract).app R.carrier.obj ≫ c.π.hom =
      ((L.assoc M.carrier R.carrier.obj R.carrier.obj).hom ≫
        (L.smash.obj M.carrier).map R.mul) ≫ c.π.hom at hc
    change M.ract ≫ s ≫ c.π.hom = c.π.hom
    exact (Category.assoc _ _ _).symm.trans <| (congrArg (· ≫ c.π.hom) ht₁.symm).trans <|
      (Category.assoc _ _ _).trans <| (congrArg (t ≫ ·) hc).trans <|
      (Category.assoc _ _ _).symm.trans <| (congrArg (· ≫ c.π.hom) ht₂).trans (Category.id_comp _)
  · refine ObjectProperty.hom_ext _ ?_
    change m.hom = s ≫ c.π.hom
    rw [← hm]
    exact (Category.id_comp _).symm.trans ((congrArg (· ≫ m.hom) hs.symm).trans
      (Category.assoc _ _ _))

/-- **Over the sphere.** When the unit of `R` is an isomorphism, the quotient map from the smash
product over `S` to the relative smash product over `R` is an isomorphism. -/
theorem isIso_π_of_isIso_unit [IsIso R.unit] {M : R.RightMod} {N : R.Mod}
    (P : RelativeSmash M N) : IsIso P.π.hom := by
  have key : smashActLeft M N = smashActRight M N := by
    refine ObjectProperty.hom_ext _
      ((cancel_epi ((L.smash.map ((L.smash.obj M.carrier).map R.unit)).app N.obj.carrier)).1 ?_)
    change (L.smash.map ((L.smash.obj M.carrier).map R.unit)).app N.obj.carrier ≫
        (L.smash.map M.ract).app N.obj.carrier =
      (L.smash.map ((L.smash.obj M.carrier).map R.unit)).app N.obj.carrier ≫
        (L.assoc M.carrier R.carrier.obj N.obj.carrier).hom ≫
          (L.smash.obj M.carrier).map N.obj.act
    rw [← NatTrans.comp_app, ← Functor.map_comp, M.ract_unit, ← L.assoc_comp_map_unitMap,
      reassoc_of% (L.assoc_naturality_middle M.carrier R.unit N.obj.carrier),
      ← Functor.map_comp, N.obj.act_unit]
  obtain ⟨g, hg, -⟩ := Cofork.IsColimit.existsUnique P.isColimit (𝟙 (smashSModule M N))
    (by rw [key])
  change P.π ≫ g = 𝟙 _ at hg
  have hg' : g ≫ P.π = 𝟙 _ := Cofork.IsColimit.hom_ext P.isColimit (by
    change P.π ≫ g ≫ P.π = P.π ≫ 𝟙 _
    rw [reassoc_of% hg, Category.comp_id])
  exact ⟨g.hom, congrArg (fun φ => φ.hom) hg, congrArg (fun φ => φ.hom) hg'⟩

/-- **Functoriality in the right module.** A map `f : M → M'` compatible with the actions of `R`
induces exactly one map `M ∧_R N → M' ∧_R N` under `f ∧ N`. -/
theorem existsUnique_map_left {M M' : R.RightMod} {N : R.Mod} (P : RelativeSmash M N)
    (Q : RelativeSmash M' N) (f : M.carrier ⟶ M'.carrier)
    (hf : M.ract ≫ f = (L.smash.map f).app R.carrier.obj ≫ M'.ract) :
    ∃! g : P.obj ⟶ Q.obj,
      P.π.hom ≫ g.hom = (L.smash.map f).app N.obj.carrier ≫ Q.π.hom := by
  let φ : smashSModule M N ⟶ smashSModule M' N :=
    ObjectProperty.homMk ((L.smash.map f).app N.obj.carrier)
  let ψ : smashSModule₃ M N ⟶ smashSModule₃ M' N :=
    ObjectProperty.homMk ((L.smash.map ((L.smash.map f).app R.carrier.obj)).app N.obj.carrier)
  have h₁ : smashActLeft M N ≫ φ = ψ ≫ smashActLeft M' N := by
    refine ObjectProperty.hom_ext _ ?_
    change (L.smash.map M.ract).app _ ≫ (L.smash.map f).app _ =
      (L.smash.map ((L.smash.map f).app _)).app _ ≫ (L.smash.map M'.ract).app _
    rw [← NatTrans.comp_app, ← Functor.map_comp, hf, Functor.map_comp, NatTrans.comp_app]
  have h₂ : smashActRight M N ≫ φ = ψ ≫ smashActRight M' N := by
    refine ObjectProperty.hom_ext _ ?_
    change ((L.assoc M.carrier R.carrier.obj N.obj.carrier).hom ≫
        (L.smash.obj M.carrier).map N.obj.act) ≫ (L.smash.map f).app N.obj.carrier =
      (L.smash.map ((L.smash.map f).app R.carrier.obj)).app N.obj.carrier ≫
        (L.assoc M'.carrier R.carrier.obj N.obj.carrier).hom ≫
          (L.smash.obj M'.carrier).map N.obj.act
    rw [reassoc_of% (L.assoc_naturality_left f R.carrier.obj N.obj.carrier), Category.assoc,
      (L.smash.map f).naturality]
  obtain ⟨g, hg, hu⟩ := Cofork.IsColimit.existsUnique P.isColimit (φ ≫ Q.π)
    (by rw [reassoc_of% h₁, Q.condition, reassoc_of% h₂])
  exact ⟨g, congrArg (fun φ => φ.hom) hg, fun g' hg' => hu g' (ObjectProperty.hom_ext _ hg')⟩

end FoundationalLemmas.RelativeSmash
