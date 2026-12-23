import Canon.LanglandsStatement.BunUnipotent
import Canon.Lemmas.ClassicalLanglands.BunUnipotent.RadicalPoints
import Canon.Lemmas.ClassicalLanglands.BunUnipotent.Transition
import Canon.Lemmas.ClassicalLanglands.SchemeTorsor.Equivariant
import Canon.Lemmas.LanglandsStatement.Whittaker.TorusGroup

/-!
# `Bun_N` for a torus is a point

For a group equal to its maximal torus a bundle for the Borel subgroup with fixed torus bundle is
that torus bundle: there is one over each algebra, with one morphism over each map of algebras.
A section of the torus bundle gives sections of all the induced bundles.

## Main results

* `LanglandsStatement.isEquivalence_bunUnipotentStack`: the stack is the point.
* `LanglandsStatement.exists_section_groupPoint`: the induced bundles have sections.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
  ClassicalLanglands HopfAlgebra HopfAlgebra.BorelTorus
open scoped MonObj

namespace AlgebraicGeometry.SchemeTorsor

variable {B : Scheme.{u}} {M N : Over B} [GrpObj M] [GrpObj N] {Y : Over B}

/-- The inverse of an isomorphism of group objects is a homomorphism. -/
theorem isMonHom_inv (f : M ⟶ N) [IsMonHom f] [IsIso f] : IsMonHom (inv f) :=
  asIso_inv f ▸ (inferInstance : IsMonHom (asIso f).inv)

/-- A torsor, as a torsor of an isomorphic group. -/
def alongIso (e : M ⟶ N) [IsMonHom e] [IsIso e] (Q : SchemeTorsor N Y) : SchemeTorsor M Y where
  tot := Q.tot
  proj := Q.proj
  action := Q.action.comap e
  act_proj := by
    change (lift (fst Q.tot M) (snd Q.tot M ≫ e) ≫ Q.act) ≫ Q.proj = _
    rw [Category.assoc, Q.act_proj, lift_fst_assoc]
  isPullback := by
    change IsPullback (lift (fst Q.tot M) (snd Q.tot M ≫ e) ≫ Q.act) _ _ _
    let i : Q.tot ⊗ M ≅ Q.tot ⊗ N :=
      { hom := lift (fst Q.tot M) (snd Q.tot M ≫ e)
        inv := lift (fst Q.tot N) (snd Q.tot N ≫ inv e)
        hom_inv_id := by apply CartesianMonoidalCategory.hom_ext <;> simp
        inv_hom_id := by apply CartesianMonoidalCategory.hom_ext <;> simp }
    exact Q.isPullback.of_iso i.symm (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (by simp only [i, Iso.symm_hom, Iso.refl_hom, Category.comp_id, comp_lift_assoc, lift_fst,
            lift_snd_assoc, Category.assoc, IsIso.inv_hom_id, lift_fst_snd, Category.id_comp])
      (by simp [i]) (by simp) (by simp)
  flat := Q.flat
  surjective := Q.surjective
  locallyOfFinitePresentation := Q.locallyOfFinitePresentation

end AlgebraicGeometry.SchemeTorsor

namespace LanglandsStatement

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] {P : BorelTorus k H X}
  {C : Over (Spec (CommRingCat.of k))} {F : SchemeTorsor P.torusGroup C}

/-- The map to the fixed bundle is equivariant along `B ≅ T`. -/
theorem toFixed_equivariant (hinj : Function.Injective P.torus) (A : BunUnipotentPoint P C F) :
    haveI := isIso_torusInclusion hinj
    A.borel.torsor.act ≫ A.toFixed =
      lift (fst _ _ ≫ A.toFixed) (snd _ _ ≫ inv P.torusInclusion) ≫ F.act := by
  have := isIso_torusInclusion hinj
  have h := lift (fst A.borel.torsor.tot P.borelGroup)
    (snd A.borel.torsor.tot P.borelGroup ≫ inv P.torusInclusion) ≫= A.fixed.torus_equivariant
  simp only [comp_lift_assoc, lift_fst, lift_snd, lift_fst_assoc, lift_snd_assoc, Category.assoc,
    IsIso.inv_hom_id, Category.comp_id, lift_fst_snd, Category.id_comp] at h
  exact h

/-- A point is the inverse image of the fixed bundle. -/
theorem isPullback_toFixed (hinj : Function.Injective P.torus) (A : BunUnipotentPoint P C F) :
    IsPullback A.toFixed A.borel.torsor.proj F.proj (fst C _) := by
  have := isIso_torusInclusion hinj
  exact SchemeTorsor.isPullback_of_equivariant (Q := A.borel.torsor.alongIso P.torusInclusion)
    A.toFixed A.fixed.comp_proj ((Category.assoc _ _ _).trans A.fixed.torus_equivariant)

/-- The map to the induced `G`-bundle is an isomorphism. -/
theorem isIso_toGroup (hinj : Function.Injective P.torus) (A : BunUnipotentPoint P C F) :
    IsIso A.toGroup := by
  have := isIso_borelInclusion hinj
  exact SchemeTorsor.isIso_hom (P := A.borel.torsor)
    (Q := A.group.alongIso P.borelInclusion)
    { hom := A.toGroup
      hom_proj := A.inducesGroup.comp_proj.trans (Category.comp_id _)
      act_hom := A.inducesGroup.equivariant.trans
        (GrpObj.RightAction.lift_comap P.borelInclusion A.group.action _ _).symm }

/-- For a torus there is one morphism of points over each map of algebras. -/
theorem existsUnique_hom_of_injective (hinj : Function.Injective P.torus)
    (A A' : BunUnipotentPoint P C F) (f : A.borel.algebra ⟶ A'.borel.algebra) :
    ∃! m : A ⟶ A', m.borel.map = f := by
  have := isIso_torusInclusion hinj
  have := isIso_toGroup hinj A'
  have hA := isPullback_toFixed hinj A
  have hA' := isPullback_toFixed hinj A'
  let g := C ◁ (algSpec (CommRingCat.of k)).map f.op
  let b : A'.borel.torsor.tot ⟶ A.borel.torsor.tot :=
    hA.lift A'.toFixed (A'.borel.torsor.proj ≫ g) (by rw [hA'.w, Category.assoc, whiskerLeft_fst])
  have hb₁ : b ≫ A.toFixed = A'.toFixed := hA.lift_fst _ _ _
  have hb₂ : b ≫ A.borel.torsor.proj = A'.borel.torsor.proj ≫ g := hA.lift_snd _ _ _
  have hb₃ : A'.borel.torsor.act ≫ b =
      lift (fst _ _ ≫ b) (snd _ _) ≫ A.borel.torsor.act := by
    refine hA.hom_ext ?_ ?_
    · simp only [Category.assoc, toFixed_equivariant hinj, comp_lift_assoc, lift_fst_assoc,
        lift_snd_assoc, hb₁]
    · simp only [Category.assoc, hb₂, A.borel.torsor.act_proj, lift_fst_assoc,
        reassoc_of% A'.borel.torsor.act_proj]
  let mB : SchemeTorsor.MapOver g A'.borel.torsor A.borel.torsor :=
    ⟨b, SchemeTorsor.isPullback_of_equivariant b hb₂ hb₃, hb₃⟩
  let v : A'.group.tot ⟶ A.group.tot := inv A'.toGroup ≫ b ≫ A.toGroup
  have hv₂ : v ≫ A.group.proj = A'.group.proj ≫ g := by
    rw [← cancel_epi A'.toGroup]
    simp only [v, Category.assoc, IsIso.hom_inv_id_assoc, A.inducesGroup.comp_proj,
      reassoc_of% A'.inducesGroup.comp_proj, Category.comp_id, hb₂]
  have hv₃ : A'.group.act ≫ v = lift (fst _ _ ≫ v) (snd _ _) ≫ A.group.act := by
    have := isIso_borelInclusion hinj
    let i : A'.borel.torsor.tot ⊗ P.borelGroup ⟶ A'.group.tot ⊗ P.ambientGroup :=
      lift (fst _ _ ≫ A'.toGroup) (snd _ _ ≫ P.borelInclusion)
    have : IsIso i := ⟨lift (fst _ _ ≫ inv A'.toGroup) (snd _ _ ≫ inv P.borelInclusion),
      by apply CartesianMonoidalCategory.hom_ext <;> simp [i],
      by apply CartesianMonoidalCategory.hom_ext <;> simp [i]⟩
    rw [← cancel_epi i]
    simp only [i, comp_lift_assoc, lift_fst_assoc, lift_snd, Category.assoc]
    rw [← reassoc_of% A'.inducesGroup.equivariant]
    simp only [v, Category.assoc, IsIso.hom_inv_id_assoc, reassoc_of% hb₃,
      A.inducesGroup.equivariant, comp_lift_assoc, lift_fst_assoc, lift_snd_assoc]
  refine ⟨{ borel := ⟨f, mB⟩
            group := ⟨f, ⟨v, SchemeTorsor.isPullback_of_equivariant v hv₂ hv₃, hv₃⟩⟩
            group_map := rfl
            hom_toFixed := hb₁
            hom_toGroup := by simp [mB, v] }, rfl, fun m hm ↦ ?_⟩
  have hmb : m.borel.torsor.hom = b := by
    refine hA.hom_ext (m.hom_toFixed.trans hb₁.symm) ?_
    rw [m.borel.torsor.isPullback.w, hb₂, hm]
  refine BunUnipotentPoint.Hom.ext (BunPoint.Hom.ext hm hmb)
    (BunPoint.Hom.ext (m.group_map.trans hm) ?_)
  change m.group.torsor.hom = inv A'.toGroup ≫ b ≫ A.toGroup
  rw [IsIso.eq_inv_comp, ← hmb, m.hom_toGroup]

/-- For a torus there is a point over each algebra. -/
theorem exists_point_of_injective (hinj : Function.Injective P.torus) (R : CommAlgCat.{u} k) :
    ∃ A : BunUnipotentPoint P C F, A.borel.algebra = R := by
  have := isIso_torusInclusion hinj
  have := isIso_borelInclusion hinj
  have := SchemeTorsor.isMonHom_inv P.torusInclusion
  have := SchemeTorsor.isMonHom_inv P.borelInclusion
  let q : C ⊗ (algSpec (CommRingCat.of k)).obj (op R) ⟶ C := fst _ _
  let Q := F.pullback q
  let E := Q.alongIso (inv P.torusInclusion)
  have h₁ : lift (fst Q.tot P.torusGroup) (snd Q.tot P.torusGroup ≫ P.torusInclusion) ≫ E.act =
      Q.act := by
    refine (GrpObj.RightAction.lift_comap _ _ _ _).trans ?_
    rw [Category.assoc, IsIso.hom_inv_id, Category.comp_id]
    exact (congrArg (· ≫ Q.action.act) lift_fst_snd).trans (Category.id_comp _)
  have h₂ : lift (fst Q.tot P.radicalGroup) (snd Q.tot P.radicalGroup ≫ P.radicalInclusion) ≫
      E.act = fst Q.tot P.radicalGroup := by
    refine (GrpObj.RightAction.lift_comap _ _ _ _).trans ?_
    rw [radicalInclusion_eq_one hinj, Category.assoc, MonObj.one_comp, MonObj.comp_one]
    exact Q.action.act_one_point _
  have hfix : InducesTorusTorsor q E F (F.pullbackFst q) :=
    ⟨F.pullbackFst_proj q,
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ F.pullbackFst q) h₁)).trans
        (F.act_pullbackFst q),
      (Category.assoc _ _ _).symm.trans (congrArg (· ≫ F.pullbackFst q) h₂)⟩
  have hind : InducesGroupTorsor (𝟙 _) E (E.alongIso (inv P.borelInclusion)) (𝟙 _) := by
    refine ⟨(Category.id_comp E.proj).trans (Category.comp_id E.proj).symm, ?_⟩
    refine (Category.comp_id _).trans (Eq.trans ?_ (GrpObj.RightAction.lift_comap _ _ _ _).symm)
    refine Eq.symm ((congrArg (· ≫ E.action.act) ?_).trans (Category.id_comp _))
    rw [Category.assoc, IsIso.hom_inv_id]
    exact (congrArg₂ lift (Category.comp_id _) (Category.comp_id _)).trans lift_fst_snd
  exact ⟨⟨⟨R, E⟩, F.pullbackFst q, hfix, E.alongIso (inv P.borelInclusion), 𝟙 _, hind⟩, rfl⟩

/-- **`Bun_N` for a torus is the point.** -/
theorem isEquivalence_bunUnipotentStack (hinj : Function.Injective P.torus) :
    (bunUnipotentStack P C F).p.IsEquivalence := by
  have : (BunUnipotentPoint.toAlgebra P C F).Faithful :=
    ⟨fun {A A'} m n h ↦ (existsUnique_hom_of_injective hinj A A' _).unique rfl h.symm⟩
  have : (BunUnipotentPoint.toAlgebra P C F).Full :=
    ⟨fun {A A'} f ↦ (existsUnique_hom_of_injective hinj A A' f).exists⟩
  have : (BunUnipotentPoint.toAlgebra P C F).EssSurj := ⟨fun R ↦ by
    obtain ⟨A, hA⟩ := exists_point_of_injective hinj R
    exact ⟨A, ⟨eqToIso hA⟩⟩⟩
  change (BunUnipotentPoint.toAlgebra P C F).IsEquivalence
  exact Functor.IsEquivalence.mk

/-- A section of the fixed bundle gives sections of the induced bundles. -/
theorem exists_section_groupPoint (hinj : Function.Injective P.torus) {σ : C ⟶ F.tot}
    (hσ : σ ≫ F.proj = 𝟙 C) (A : BunUnipotentPoint P C F) :
    ∃ s : C ⊗ (algSpec (CommRingCat.of k)).obj (op A.borel.algebra) ⟶ A.group.tot,
      s ≫ A.group.proj = 𝟙 _ := by
  have hA := isPullback_toFixed hinj A
  refine ⟨hA.lift (fst C _ ≫ σ) (𝟙 _) ((Category.assoc _ _ _).trans
      ((congrArg (fst C _ ≫ ·) hσ).trans ((Category.comp_id _).trans (Category.id_comp _).symm)))
    ≫ A.toGroup, ?_⟩
  exact (Category.assoc _ _ _).trans ((congrArg (hA.lift _ _ _ ≫ ·)
    (A.inducesGroup.comp_proj.trans (Category.comp_id _))).trans (hA.lift_snd _ _ _))

end LanglandsStatement
