import Canon.Lemmas.DerivedGeometry.FlatDescent.CoCartesianEdges
import Canon.Lemmas.DerivedGeometry.FlatDescent.CopowerHomology
import Canon.Lemmas.DerivedGeometry.DGModule.ResolutionLift
import Canon.Lemmas.DerivedGeometry.SingularSupport.EquivalenceTransport
import Canon.Lemmas.DerivedGeometry.SmoothDescent.SemilinearLift
import Canon.Lemmas.DerivedGeometry.SupportConditions.GlobalObjects.FunctorialKoszulBasis
import Canon.Lemmas.DerivedGeometry.SupportConditions.GlobalObjects.StrictPathDiagram

/-!
# Maps into restrictions along paths of algebras, by short kernel terms

A path of maps of algebras `A → L` moves a map out of a semifree `A`-module into the restriction
of an `L`-module from one end to the other without change on homology, and hence gives base
changes of resolutions along squares commuting up to a path.  The statements are those of
`Canon.Lemmas.DerivedGeometry.SupportConditions.GlobalObjects.HomotopicRestriction`; the final
computation is done once in an abstract group, so that the kernel does not normalise sums in a
concrete module.

## Main results

* `LanglandsTheory.KoszulCharts.exists_homotopic_restriction`
* `LanglandsTheory.KoszulCharts.exists_quasiIso_baseChange_of_path`
-/

universe u

open CategoryTheory CommDGAlgCat DerivedGeometry DerivedGeometry.DGModule

namespace LanglandsTheory.KoszulCharts

/-- Four terms that telescope to a difference. -/
theorem neg_sub_add_sub_add_sub {G : Type*} [AddCommGroup G] (z a b g : G) :
    -(z - a) + (z - b) + (b - g) = a - g := by
  abel

variable {k : Type u} [CommRing k] {A B L L' : CommDGAlgCat.{u} k}

/-- A module maps identically to itself restricted along two maps of algebras composing to the
identity.  The maps are variables, so that this is checked without unfolding them. -/
theorem exists_identityHom (f : A ⟶ B) (e : B ⟶ A)
    (h : ∀ a, e.hom.toAlgHom (f.hom.toAlgHom a) = a) (M : DGModule A.obj) :
    ∃ φ : M ⟶ (M.restrictScalars e.hom).restrictScalars f.hom,
      ∀ x, φ.toLinearMap x = x :=
  ⟨homOfAddHom (N := (M.restrictScalars e.hom).restrictScalars f.hom)
    (AddMonoidHom.id _) (fun a x => congrArg (· • x) (h a).symm) (fun hx => hx) fun _ => rfl,
    fun _ => rfl⟩

/-- Along a flat map a map out of a semifree module that is a base change on homology extends to
a quasi-isomorphism from the base change. -/
theorem quasiIsomorphisms_baseChangeLift_of_flat {f : A ⟶ B} (hf : IsFlatMap f)
    {X : SemifreeModule A.obj} {N : DGModule B.obj}
    (g : X.toDGModule ⟶ N.restrictScalars f.hom)
    (h : ∀ n, (homologyMapAlong f g n).IsSemilinearBaseChange) :
    quasiIsomorphisms B.obj (baseChangeLift f.hom g) := by
  rw [quasiIsomorphisms_iff_bijective_homologyMapDegree]
  intro n
  refine ((SemifreeModule.isSemilinearBaseChange_baseChangeHomology hf X n).bijective_iff
    (homologyMapDegree (baseChangeLift f.hom g) n) _ fun c => ?_).1 (h n)
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective c
  exact congrArg QuotientAddGroup.mk (Subtype.ext (congrArg (fun e => e.toLinearMap x.1)
    (toBaseChangeHom_baseChangeLift f.hom g)))

/-- Along a map bijective on homology the map to a base change is a quasi-isomorphism. -/
theorem quasiIsomorphisms_toBaseChangeHom_of_isHomologyBijective {f : A ⟶ B}
    (hf : IsHomologyBijective f) (X : SemifreeModule A.obj) :
    quasiIsomorphisms A.obj (toBaseChangeHom f.hom X) := by
  rw [quasiIsomorphisms_iff_bijective_homologyMapDegree]
  intro n
  have h := (SemifreeModule.isSemilinearBaseChange_baseChangeHomology
    (isFlatMap_of_isHomologyBijective hf) X n).bijective
      (CommDGAlgCat.bijective_zeroHomologyMap_of_isHomologyBijective hf)
  refine (congrArg Function.Bijective (funext fun c => ?_)).mpr h
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective c
  rfl

variable [Algebra ℚ k]

/-- **A map into a restriction moves along a path of maps of algebras**, without change on
homology. -/
theorem exists_homotopic_restriction {M : DGModule L.obj} {ρ₀ ρ₁ : A ⟶ L}
    (H : A ⟶ PathForms.obj L) (h₀ : H ≫ PathForms.eval L 0 = ρ₀)
    (h₁ : H ≫ PathForms.eval L 1 = ρ₁) {X : SemifreeModule A.obj}
    (g : X.toDGModule ⟶ M.restrictScalars ρ₀.hom) :
    ∃ g' : X.toDGModule ⟶ M.restrictScalars ρ₁.hom, ∀ n, ∀ x ∈ X.toDGModule.cycles n,
      ∃ b ∈ M.deg (n + 1), M.d b =
        (show M.carrier from g'.toLinearMap x) - (show M.carrier from g.toLinearMap x) := by
  subst h₀ h₁
  obtain ⟨Z, r, hr⟩ := exists_semifree_resolution M
  let ρ := fun v => (H ≫ PathForms.eval L v).hom
  have hr₀ : IsAcyclicSurjection (restrictHom (ρ 0) r) := ⟨hr.1, hr.2⟩
  obtain ⟨gZ, hgZ⟩ := hr₀.exists_lift g
  -- the module of paths
  let c := (PathForms.const L).hom
  choose unit hunit_apply using fun v : Fin 2 => exists_identityHom (PathForms.const L)
    (PathForms.eval L v) (PathForms.eval_const v) Z.toDGModule
  let E := fun v => baseChangeLift c (unit v)
  have hE : ∀ v x, (E v).toLinearMap (Z.toBaseChange c x) = x := fun v x =>
    (congrArg (fun e => e.toLinearMap x) (toBaseChangeHom_baseChangeLift c (unit v))).trans
      (hunit_apply v x)
  have hconst := PathForms.isHomologyBijective_const L
  have hto := quasiIsomorphisms_toBaseChangeHom_of_isHomologyBijective hconst Z
  have hunit : ∀ v, quasiIsomorphisms L.obj (unit v) := fun v =>
    quasiIsomorphisms_of_bijective
      ((funext (hunit_apply v) : ⇑(unit v).toLinearMap = id) ▸ Function.bijective_id)
      fun _ y hy => ⟨y, hy, hunit_apply v y⟩
  let P := (Z.baseChange c).toDGModule.restrictScalars H.hom
  let e : ∀ v, P ⟶ Z.toDGModule.restrictScalars (ρ v) := fun v => restrictHom H.hom (E v)
  have he : quasiIsomorphisms A.obj (e 0) :=
    quasiIsomorphisms_restrictHom _ (quasiIsomorphisms_baseChangeLift c hto (hunit 0))
  -- a lift to the paths, up to homotopy
  have hp : IsQuasiIsoMap (homCycleOfHom (e 0)) :=
    isQuasiIsoMap_of_homology _ (fun n y hy => (he n).1 y hy) fun n x hx hb => (he n).2 x hx hb
  obtain ⟨y, hy⟩ := (SemifreeModule.homComp_bijective (F := X) hp 0).2 (homClass (homCycleOfHom gZ))
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective y
  obtain ⟨s, hs, hds⟩ := AddSubgroup.mem_addSubgroupOf.1 (QuotientAddGroup.eq_iff_sub_mem.1 hy)
  let l : X.toDGModule ⟶ P := homOfAddHom y.1 (gradedHom_zero_smul y.2.1)
    (fun hx => homCycles_zero_mem y hx) fun x => homCycles_zero_d y x
  refine ⟨l ≫ e 1 ≫ restrictHom (ρ 1) r, fun n x hx => ?_⟩
  obtain ⟨z, hz, w, hw, hwz⟩ := (hto n).1 (l.toLinearMap x) (map_mem_cycles l hx)
  let w₁ : Z.toDGModule.carrier := (E 1).toLinearMap w
  let w₀ : Z.toDGModule.carrier := (E 0).toLinearMap w
  let sx : Z.toDGModule.carrier := s x
  have hsx : sx ∈ Z.toDGModule.deg (n + 1) := by
    have h : sx ∈ Z.toDGModule.deg (n + (0 + 1)) := hs.1 hx.1
    rwa [zero_add] at h
  refine ⟨r.toLinearMap (-w₁ + w₀ + sx),
    r.map_mem (add_mem (add_mem ((neg_mem ((E 1).map_mem hw) : -w₁ ∈ Z.toDGModule.deg (n + 1)))
      ((E 0).map_mem hw)) hsx), ?_⟩
  have hEd : ∀ v, Z.toDGModule.d ((E v).toLinearMap w) = (show Z.toDGModule.carrier from z) -
      (show Z.toDGModule.carrier from (E v).toLinearMap (l.toLinearMap x)) :=
    fun v => by
      have h : (E v).toLinearMap ((Z.baseChange c).toDGModule.d w) = (E v).toLinearMap
          ((show (Z.baseChange c).toDGModule.carrier from Z.toBaseChange c z) -
            (show (Z.baseChange c).toDGModule.carrier from l.toLinearMap x)) :=
        congrArg (E v).toLinearMap hwz
      exact ((E v).map_d w).symm.trans (h.trans ((map_sub (E v).toLinearMap
        (show (Z.baseChange c).toDGModule.carrier from Z.toBaseChange c z)
        (show (Z.baseChange c).toDGModule.carrier from l.toLinearMap x)).trans
          (congrArg (· - _) (hE v z))))
  have hsd : Z.toDGModule.d sx =
      (show Z.toDGModule.carrier from (E 0).toLinearMap (l.toLinearMap x)) -
      (show Z.toDGModule.carrier from gZ.toLinearMap x) := by
    have h := DFunLike.congr_fun hds x
    rw [homD_apply, show X.toDGModule.d x = 0 from hx.2, map_zero, smul_zero, sub_zero] at h
    exact h
  have hw₁ : Z.toDGModule.d w₁ = _ := hEd 1
  have hw₀ : Z.toDGModule.d w₀ = _ := hEd 0
  have hg : (show M.carrier from g.toLinearMap x) =
      r.toLinearMap (show Z.toDGModule.carrier from gZ.toLinearMap x) :=
    (congrArg (fun e : X.toDGModule ⟶ _ => e.toLinearMap x) hgZ).symm
  refine (r.map_d _).symm.trans (Eq.trans (congrArg r.toLinearMap ?_)
    ((map_sub r.toLinearMap (show Z.toDGModule.carrier from (E 1).toLinearMap (l.toLinearMap x))
      (show Z.toDGModule.carrier from gZ.toLinearMap x)).trans
        (congrArg₂ (· - ·) rfl hg.symm)))
  refine (map_add Z.toDGModule.d _ _).trans ?_
  refine (congrArg₂ (· + ·) ((map_add Z.toDGModule.d _ _).trans (congrArg₂ (· + ·)
    ((map_neg Z.toDGModule.d _).trans (congrArg Neg.neg hw₁)) hw₀)) hsd).trans ?_
  exact neg_sub_add_sub_add_sub _ _ _ _

/-- **Base change along a square commuting up to a path.**  A resolution of a restricted module
has as base change along a flat map a resolution of the restriction of a module that is a base
change on homology. -/
theorem exists_quasiIso_baseChange_of_path {ψ : A ⟶ B} (hψ : IsFlatMap ψ) (Ξ : L ⟶ L')
    {ρ : A ⟶ L} {ρ' : B ⟶ L'} (hρ : Function.Bijective (zeroHomologyMap ρ))
    (hρ' : Function.Bijective (zeroHomologyMap ρ')) (H : A ⟶ PathForms.obj L')
    (h₀ : H ≫ PathForms.eval L' 0 = ρ ≫ Ξ) (h₁ : H ≫ PathForms.eval L' 1 = ψ ≫ ρ')
    {M : DGModule L.obj} {N : DGModule L'.obj} (f : M ⟶ N.restrictScalars Ξ.hom)
    (hf : ∀ n, (homologyMapAlong Ξ f n).IsSemilinearBaseChange) {X : SemifreeModule A.obj}
    (q : X.toDGModule ⟶ M.restrictScalars ρ.hom) (hq : quasiIsomorphisms A.obj q) :
    ∃ q' : (X.baseChange ψ.hom).toDGModule ⟶ N.restrictScalars ρ'.hom,
      quasiIsomorphisms B.obj q' := by
  obtain ⟨g', hg'⟩ := exists_homotopic_restriction (M := N) H h₀ h₁
    (X := X) (q ≫ restrictHom ρ.hom f)
  let g : X.toDGModule ⟶ (N.restrictScalars ρ'.hom).restrictScalars ψ.hom := g'
  refine ⟨baseChangeLift ψ.hom g, quasiIsomorphisms_baseChangeLift_of_flat hψ g fun n => ?_⟩
  let μ := AddEquiv.ofBijective (homologyMapDegree q n).toAddMonoidHom
    ((quasiIsomorphisms_iff_bijective_homologyMapDegree q).1 hq n)
  let eA := RingEquiv.ofBijective (zeroHomologyMap ρ).toRingHom hρ
  let eB := RingEquiv.ofBijective (zeroHomologyMap ρ').toRingHom hρ'
  have hsq : ∀ a, zeroHomologyMap ρ' (zeroHomologyMap ψ a) =
      zeroHomologyMap Ξ (zeroHomologyMap ρ a) := fun a => by
    obtain ⟨z, rfl⟩ := DG.toZeroHomology_surjective a
    have hz : (zeroCyclesMap H z).1 = H.hom.toAlgHom z.1 := rfl
    have hcomp : ∀ v,
        zeroHomologyMap (H ≫ PathForms.eval L' v) (CommDGAlgCat.toZeroHomology A z) =
          zeroHomologyMap (PathForms.eval L' v)
            (zeroHomologyMap H (CommDGAlgCat.toZeroHomology A z)) := fun v => rfl
    have hev : ∀ c,
        zeroHomologyMap (PathForms.eval L' 1) c = zeroHomologyMap (PathForms.eval L' 0) c :=
      fun c => by
        obtain ⟨c, rfl⟩ :=
          (CommDGAlgCat.bijective_zeroHomologyMap_of_isHomologyBijective
            (PathForms.isHomologyBijective_const L')).2 c
        obtain ⟨c, rfl⟩ := DG.toZeroHomology_surjective c
        exact congrArg (CommDGAlgCat.toZeroHomology L')
          (Subtype.ext ((PathForms.eval_const 1 c.1).trans (PathForms.eval_const 0 c.1).symm))
    have h := (hcomp 1).trans ((hev _).trans (hcomp 0).symm)
    rw [h₀, h₁] at h
    exact h
  refine (hf n).of_equiv _ eA.symm.toRingHom eB.symm.toRingHom μ.symm.toAddMonoidHom
    (AddMonoidHom.id (N.homology n)) eB.symm.surjective μ.symm.surjective Function.bijective_id
    (fun r => ?_) (fun r m => ?_) (fun s y => ?_) fun m => ?_
  · obtain ⟨a, rfl⟩ := eA.surjective r
    refine eB.symm_apply_eq.2 ?_
    exact (congrArg (fun b => zeroHomologyMap ρ' (zeroHomologyMap ψ b))
      (eA.symm_apply_apply a)).trans (hsq a) |>.symm
  · obtain ⟨a, rfl⟩ := eA.surjective r
    obtain ⟨a, rfl⟩ := DG.toZeroHomology_surjective a
    obtain ⟨c, rfl⟩ := μ.surjective m
    refine μ.symm_apply_eq.2 ?_
    refine Eq.trans ?_ (congrArg (fun z => μ z) (congrArg₂ (· • ·)
      (eA.symm_apply_apply (CommDGAlgCat.toZeroHomology A a)) (μ.symm_apply_apply c))).symm
    obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective c
    exact congrArg QuotientAddGroup.mk (Subtype.ext (q.toLinearMap.map_smul a.1 z.1).symm)
  · obtain ⟨b, rfl⟩ := eB.surjective s
    obtain ⟨b, rfl⟩ := DG.toZeroHomology_surjective b
    obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective y
    refine Eq.trans ?_ (congrArg (fun c => c • (QuotientAddGroup.mk z :
      (N.restrictScalars ρ'.hom).homology n))
        (eB.symm_apply_apply (CommDGAlgCat.toZeroHomology B b))).symm
    rfl
  · obtain ⟨c, rfl⟩ := μ.surjective m
    refine Eq.trans ?_ (congrArg (homologyMapAlong ψ g n) (μ.symm_apply_apply c)).symm
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective c
    refine QuotientAddGroup.eq_iff_sub_mem.2 (AddSubgroup.mem_addSubgroupOf.2 ?_)
    obtain ⟨b, hb, hdb⟩ := hg' n x.1 x.2
    exact ⟨-b, neg_mem hb, ((map_neg N.d b).trans (congrArg (- ·) hdb)).trans (neg_sub _ _)⟩

end LanglandsTheory.KoszulCharts
