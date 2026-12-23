/-
Manifolds with a finite good cover among the manifolds of a class.
-/
import Canon.FactorizationHomology.DiskOperad
import Canon.Lemmas.FurtherTheory.GluedHomology.FamilyIso

/-!
# Manifolds with a finite good cover in a class of manifolds

The symmetric monoidal ∞-category `FactorizationHomology.MfldOp n` of manifolds with a finite good
cover is a full part of that of every class of manifolds that contains them.  Its disks are the
disks of every class.

## Main definitions and results

* `FurtherTheory.GluedHomology.goodCoverIncl h`: the inclusion of the ∞-category of manifolds with a
  finite good cover in that of a class that contains them.
* `FurtherTheory.GluedHomology.goodCoverDiskIso P`: the isomorphism of the ∞-category of disks
  `FactorizationHomology.DiskOp n` with the disks among the manifolds of a class `P`.
-/

universe u

open CategoryTheory SSet Simplicial Opposite Topology InfinityCat FactorizationHomology

noncomputable section

namespace FurtherTheory.GluedHomology

variable {n : ℕ} {P Q : ManifoldClass.{u} n}
  (h : ∀ (M : Type u) [TopologicalSpace M], IsFinitaryManifold n M → P.Mem M)

/-- The inclusion of the symmetric monoidal ∞-category of manifolds with a finite good cover in that
of a class that contains them. -/
def goodCoverIncl : FactorizationHomology.MfldOp.{u} n ⟶ MfldOp P :=
  CoherentNerve.mapOfEnriched (MfldOp.Fam.ofGoodCoverEnriched h)

/-- The inclusion is over the nerve of pointed finite sets. -/
theorem goodCoverIncl_comp_proj :
    goodCoverIncl h ≫ MfldOp.proj P = FactorizationHomology.MfldOp.proj n := by
  ext d S
  refine toNerveApp_comp_enriched (MfldOp.Fam.ofGoodCoverEnriched h)
    (FactorizationHomology.MfldOp.Fam.isConstantOnEdges_indexFunctor n)
    (OperadicNerve.Fam.isConstantOnEdges_indexFunctor _ _) ?_ d.unop.len S
  rw [MfldOp.Fam.underlying_ofGoodCoverEnriched]
  refine CategoryTheory.Functor.hext (fun _ => rfl) fun X Y f => heq_of_eq ?_
  exact congrArg (fun k : X ⟶ Y => k.1.1) (MfldOp.Fam.glue_membersEquiv f)

/-- The inclusion keeps the family at a vertex. -/
theorem family_goodCoverIncl_app (v : (FactorizationHomology.MfldOp.{u} n) _⦋0⦌) :
    OperadicNerve.family ((goodCoverIncl h).app _ v) =
      MfldOp.Fam.ofGoodCoverObj h (FactorizationHomology.MfldOp.family v) :=
  rfl

/-- The inclusion keeps the chains of embeddings. -/
theorem ofNerve_comp_goodCoverIncl :
    FactorizationHomology.MfldOp.ofNerve.{u} n ≫ goodCoverIncl h =
      nerveMap (ofGoodCover h) ≫ MfldOp.ofNerve P := by
  have hs : FactorizationHomology.MfldOp.Fam.single n ⋙ MfldOp.Fam.ofGoodCover h =
      ofGoodCover h ⋙ OperadicNerve.Fam.single (U := Mfld.forget P) (hC := Mfld.continuous_comp)
        (fun _ _ => Mfld.injective_forget_map) := by
    refine CategoryTheory.Functor.hext (fun _ => rfl) fun M N f => heq_of_eq ?_
    refine MfldOp.Fam.glue_injective ((MfldOp.Fam.glue_membersEquiv _).trans ?_)
    refine Subtype.ext (Prod.ext (funext fun i => ?_) (ContinuousMap.ext ?_))
    · exact congrArg some (Subsingleton.elim (α := Fin 1) _ _)
    · rintro (⟨i, x⟩ | _)
      · obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
        rfl
      · rfl
  refine (Category.assoc _ _ _).trans ((congrArg (nerveMap _ ≫ ·)
    (CoherentNerve.ofNerve_comp_mapOfEnriched (MfldOp.Fam.ofGoodCoverEnriched h))).trans ?_)
  rw [MfldOp.Fam.underlying_ofGoodCoverEnriched]
  exact congrArg (fun G => nerveMap G ≫ CoherentNerve.ofNerve (MfldOp.Fam P)) hs

/-- The inclusion in a larger class is the composite with the inclusion of the classes. -/
theorem goodCoverIncl_comp_incl (h' : ∀ (M : Type u) [TopologicalSpace M], P.Mem M → Q.Mem M) :
    goodCoverIncl h ≫ MfldOp.incl h' = goodCoverIncl fun M _ hM => h' M (h M hM) := by
  have key : ∀ {X Y : FactorizationHomology.MfldOp.Fam.{u} n} (f : X ⟶ Y),
      MfldOp.Fam.membersEquiv h X Y f =
        MfldOp.Fam.membersEquiv (fun M _ hM => h' M (h M hM)) X Y f := fun f =>
    MfldOp.Fam.glue_injective (h := fun M _ hM => h' M (h M hM))
      ((MfldOp.Fam.glue_membersEquiv f).trans (MfldOp.Fam.glue_membersEquiv f).symm)
  ext d S
  refine EnrichedFunctor.ext _ (fun _ => rfl) fun i j => (Category.comp_id _).trans ?_
  refine (Category.comp_id _).trans (congrArg (S.map i j ≫ TopCat.toSSet.map ·) ?_)
  ext f
  exact key f

/-- A family of manifolds with a finite good cover is determined by its image in a class. -/
theorem MfldOp.Fam.ofGoodCoverObj_injective :
    Function.Injective (MfldOp.Fam.ofGoodCoverObj h) := by
  rintro ⟨k, X⟩ ⟨k', X'⟩ hX
  obtain ⟨rfl, hX⟩ := Sigma.mk.inj hX
  refine congrArg (Sigma.mk k) (funext fun i => Subtype.ext ?_)
  exact congrArg (fun M : Mfld P => M.1) (congrFun (eq_of_heq hX) i)

/-- The inclusion is injective on simplices. -/
instance mono_goodCoverIncl : Mono (goodCoverIncl h) := by
  rw [NatTrans.mono_iff_mono_app]
  exact fun d => (mono_iff_injective _).2 (CoherentNerve.comp_injective
    (MfldOp.Fam.ofGoodCoverObj_injective h)
    fun _ _ L => (MfldOp.Fam.bijective_ofGoodCoverEnriched_map L).1)

/-- A simplex of families of manifolds of a class is one of families of manifolds with a finite good
cover as soon as the members of the families at its vertices have a finite good cover. -/
theorem mem_range_goodCoverIncl {d : SimplexCategoryᵒᵖ} (τ : (MfldOp P).obj d)
    (hτ : ∀ (v : ⦋0⦌ ⟶ d.unop) i,
      IsFinitaryManifold n ((OperadicNerve.family ((MfldOp P).map v.op τ)).2 i)) :
    τ ∈ Set.range ((goodCoverIncl h).app d) :=
  CoherentNerve.exists_comp_eq (G := MfldOp.Fam.ofGoodCoverEnriched h)
    (fun _ _ L => (MfldOp.Fam.bijective_ofGoodCoverEnriched_map L).1) τ
    (fun a => ⟨(τ.obj ⟨a⟩).1, fun i => ⟨((τ.obj ⟨a⟩).2 i).1,
      hτ (SimplexCategory.const ⦋0⦌ d.unop a.down) i⟩⟩) (fun _ => rfl) fun _ _ L _ =>
        (MfldOp.Fam.bijective_ofGoodCoverEnriched_map L).2 _

/-- If all members of the class have a finite good cover, the inclusion is an isomorphism. -/
theorem isIso_goodCoverIncl
    (h' : ∀ (M : Type u) [TopologicalSpace M], P.Mem M → IsFinitaryManifold n M) :
    IsIso (goodCoverIncl h) := by
  rw [NatTrans.isIso_iff_isIso_app]
  refine fun d => (isIso_iff_bijective _).2 ⟨?_, fun τ => mem_range_goodCoverIncl h τ fun v i => ?_⟩
  · exact (mono_iff_injective _).1 ((NatTrans.mono_iff_mono_app _).1 (mono_goodCoverIncl h) d)
  · exact h' _ ((OperadicNerve.family ((MfldOp P).map v.op τ)).2 i).2

/-! ### Disks -/

/-- A part of a simplicial set that is contained in the image of an injective map is isomorphic to
its preimage. -/
def preimageIso {X Y : SSet.{u}} (f : X ⟶ Y) [Mono f] (A : Y.Subcomplex)
    (hA : ∀ {d} {y : Y.obj d}, y ∈ A.obj d → y ∈ Set.range (f.app d)) :
    (A.preimage f : SSet.{u}) ≅ (A : SSet.{u}) :=
  have : IsIso (A.fromPreimage f) := by
    rw [NatTrans.isIso_iff_isIso_app]
    refine fun d => (isIso_iff_bijective _).2 ⟨fun x x' e => Subtype.ext ?_, fun y => ?_⟩
    · exact (mono_iff_injective _).1 ((NatTrans.mono_iff_mono_app f).1 inferInstance d)
        (congrArg Subtype.val e)
    · obtain ⟨x, hx⟩ := hA y.2
      exact ⟨⟨x, show f.app d x ∈ A.obj d from hx ▸ y.2⟩, Subtype.ext hx⟩
  asIso (A.fromPreimage f)

variable (n) in
/-- The topological manifolds of dimension `n`, without a condition of finiteness. -/
def allManifolds : ManifoldClass.{u} n where
  Mem M _ := T2Space M ∧
    ∀ x : M, ∃ g : EuclideanSpace ℝ (Fin n) → M, IsOpenEmbedding g ∧ x ∈ Set.range g
  t2Space h := h.1
  exists_chart h := h.2
  of_homeomorph h e := ⟨have := h.1; e.symm.isEmbedding.t2Space, fun y => by
    obtain ⟨g, hg, x, hx⟩ := h.2 (e.symm y)
    exact ⟨e ∘ g, e.isOpenEmbedding.comp hg, x, by simp [hx]⟩⟩
  of_disjoint_cover W ho hd hc h := by
    refine ⟨⟨fun x y hxy => ?_⟩, fun x => ?_⟩
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (hc ▸ Set.mem_univ x)
      obtain ⟨j, hj⟩ := Set.mem_iUnion.1 (hc ▸ Set.mem_univ y)
      by_cases hij : i = j
      · subst hij
        have := (h i).1
        have hne : (⟨x, hi⟩ : W i) ≠ ⟨y, hj⟩ := fun e => hxy (congrArg Subtype.val e)
        exact separated_by_isOpenEmbedding (ho i).isOpenEmbedding_subtypeVal hne
      · exact ⟨W i, W j, ho i, ho j, hi, hj, hd hij⟩
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (hc ▸ Set.mem_univ x)
      obtain ⟨g, hg, y, hy⟩ := (h i).2 ⟨x, hi⟩
      exact ⟨fun v => g v, (ho i).isOpenEmbedding_subtypeVal.comp hg, y, congrArg Subtype.val hy⟩
  disk := ⟨inferInstance, fun x => ⟨ULift.up, Homeomorph.ulift.symm.isOpenEmbedding, x.down, rfl⟩⟩

/-- The members of a class are topological manifolds. -/
theorem allManifolds_of_mem (M : Type u) [TopologicalSpace M] (hM : P.Mem M) :
    (allManifolds n).Mem M :=
  ⟨P.t2Space hM, P.exists_chart hM⟩

/-- The manifolds with a finite good cover are topological manifolds. -/
theorem allManifolds_of_isFinitaryManifold (M : Type u) [TopologicalSpace M]
    (hM : IsFinitaryManifold n M) : (allManifolds n).Mem M := by
  obtain ⟨hT, m, U, hU, hint⟩ := hM
  refine ⟨hT, fun x => ?_⟩
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.1
    (show x ∈ ⨆ i, U i from hU ▸ TopologicalSpace.Opens.mem_top x)
  have hxi : x ∈ ⋂ j ∈ ({i} : Finset (Fin m)), (U j : Set M) := by simpa using hi
  obtain ⟨ψ⟩ := hint {i} (Finset.singleton_nonempty i) ⟨x, hxi⟩
  exact ⟨fun v => (ψ.symm v : M), (isOpen_biInter_finset fun j _ =>
      (U j).isOpen).isOpenEmbedding_subtypeVal.comp ψ.symm.isOpenEmbedding,
    ψ ⟨x, hxi⟩, by simp⟩

/-- A finite disjoint union of copies of `ℝ^n` has a finite good cover. -/
theorem isFinitaryManifold_of_homeomorph_fin_prod {M : Type u} [TopologicalSpace M] {m : ℕ}
    (e : M ≃ₜ Fin m × EuclideanSpace ℝ (Fin n)) : IsFinitaryManifold n M := by
  refine ⟨e.isEmbedding.t2Space, m, fun i => ⟨e ⁻¹' (Prod.fst ⁻¹' {i}),
    ((isOpen_discrete {i}).preimage continuous_fst).preimage e.continuous⟩, ?_, ?_⟩
  · exact TopologicalSpace.Opens.ext (Set.eq_univ_of_forall fun x => by simp)
  · rintro s hs ⟨x, hx⟩
    obtain rfl : s = {(e x).1} := Finset.eq_singleton_iff_nonempty_unique_mem.2
      ⟨hs, fun i hi => (Set.mem_iInter₂.1 hx i hi).symm⟩
    have he : IsEmbedding fun v : EuclideanSpace ℝ (Fin n) => e.symm ((e x).1, v) :=
      e.symm.isEmbedding.comp (isEmbedding_prodMkRight _)
    refine ⟨(he.toHomeomorph.trans (Homeomorph.setCongr (Set.ext fun y => ?_))).symm⟩
    simp only [Finset.mem_singleton, Set.iInter_iInter_eq_left, Set.mem_range]
    exact ⟨by rintro ⟨v, rfl⟩; simp, fun hy => ⟨(e y).2, by
      rw [← show (e y).1 = (e x).1 from hy]
      exact e.symm_apply_apply y⟩⟩

variable (P) in
/-- The disks among the manifolds with a finite good cover are the disks of every class. -/
def goodCoverDiskIso : (FactorizationHomology.DiskOp.{u} n : SSet.{u + 1}) ≅ (DiskOp P : SSet) :=
  preimageIso (goodCoverIncl allManifolds_of_isFinitaryManifold) (DiskOp (allManifolds n))
      (fun hy => mem_range_goodCoverIncl _ _ fun v i =>
        isFinitaryManifold_of_homeomorph_fin_prod (hy v i).choose_spec.some) ≪≫
    (preimageIso (MfldOp.incl (allManifolds_of_mem (P := P))) (DiskOp (allManifolds n))
      fun hy => MfldOp.exists_incl_eq _ _ fun v i =>
        P.of_homeomorph_fin_prod (hy v i).choose_spec.some).symm

/-- Among all topological manifolds the isomorphism of disks is the identity. -/
theorem goodCoverDiskIso_hom_comp_incl :
    (goodCoverDiskIso P).hom ≫ (DiskOp P).ι ≫ MfldOp.incl allManifolds_of_mem =
      (FactorizationHomology.DiskOp n).ι ≫ goodCoverIncl allManifolds_of_isFinitaryManifold := by
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((Iso.inv_comp_eq _).2 ?_)).trans
    (Subcomplex.fromPreimage_ι (DiskOp (allManifolds n)) _))
  exact (Subcomplex.fromPreimage_ι (DiskOp (allManifolds n)) _).symm

variable (P) in
/-- The isomorphism of disks is over the nerve of pointed finite sets. -/
theorem goodCoverDiskIso_hom_comp_proj :
    (goodCoverDiskIso P).hom ≫ (DiskOp P).ι ≫ MfldOp.proj P =
      (FactorizationHomology.DiskOp n).ι ≫ FactorizationHomology.MfldOp.proj n := by
  have e := congrArg (· ≫ MfldOp.proj _) (goodCoverDiskIso_hom_comp_incl (P := P))
  simpa only [Category.assoc, MfldOp.incl_comp_proj, goodCoverIncl_comp_proj] using e

/-- On the disks the inclusion is the isomorphism of disks. -/
theorem ι_comp_goodCoverIncl :
    (FactorizationHomology.DiskOp.{u} n).ι ≫ goodCoverIncl h =
      (goodCoverDiskIso P).hom ≫ (DiskOp P).ι := by
  rw [← cancel_mono (MfldOp.incl (allManifolds_of_mem (P := P))), Category.assoc, Category.assoc,
    goodCoverDiskIso_hom_comp_incl, goodCoverIncl_comp_incl]

end FurtherTheory.GluedHomology

end
