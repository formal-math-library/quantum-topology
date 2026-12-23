import Canon.ClassicalLanglands.DModule.ComponentShift
import Canon.ClassicalLanglands.DModule.ExternalProduct
import Canon.Lemmas.LanglandsSatake.InverseImage.SheafTmul

/-!
# Projections onto open and closed parts

For an open and closed `W`, restriction to `W` followed by extension by zero is a natural
idempotent endomorphism of every sheaf of modules: it keeps the germs in `W` and kills the others.
These projections multiply as the parts intersect, are carried by tensor products with bimodules
along a map to the projections of the preimages, and by pairings to those of the preimages.

## Main definitions

* `LanglandsSatake.clopenProjection`

## Main results

* `LanglandsSatake.clopenProjection_comp`, `LanglandsSatake.clopenProjection_sup`,
  `LanglandsSatake.sum_clopenProjection`
* `LanglandsSatake.sheafTensorOnSheaves_map_clopenProjection`
* `LanglandsSatake.pairing_clopenProjection_left`,
  `LanglandsSatake.pairing_clopenProjection_right`
-/

noncomputable section

universe u

open CategoryTheory TopologicalSpace Opposite ClassicalLanglands
open ClassicalLanglands.RelativeBimodule (Nhds)

namespace LanglandsSatake

variable {T : TopCat.{u}} (R : Sheaf (Opens.grothendieckTopology T) RingCat.{u}) {W W' : Opens T}

/-- Restriction to an open and closed part followed by extension by zero. -/
def clopenProjection (hW : IsClosed (W : Set T)) :
    𝟭 (SheafOfModules.{u} R) ⟶ 𝟭 (SheafOfModules.{u} R) where
  app M := (extendFromOpenUnit W R).app M ≫ extendFromClopenSection R hW M
  naturality M N φ := by
    change φ ≫ (extendFromOpenUnit W R).app N ≫ extendFromClopenSection R hW N =
      ((extendFromOpenUnit W R).app M ≫ extendFromClopenSection R hW M) ≫ φ
    rw [Category.assoc, ← extendFromClopenSection_naturality, ← Category.assoc,
      show φ ≫ (extendFromOpenUnit W R).app N =
        (extendFromOpenUnit W R).app M ≫ (extendFromOpen W R).map φ from
          (extendFromOpenUnit W R).naturality φ, Category.assoc]

variable {R}

/-- The germ of a section of a sheaf of modules. -/
abbrev sectionGerm (M : SheafOfModules.{u} R) {U : Opens T} {x : T} (hx : x ∈ U)
    (a : M.val.obj (op U)) :=
  TopCat.Presheaf.germ M.val.presheaf U x hx a

/-- Restriction does not change germs. -/
theorem sectionGerm_resHom (M : SheafOfModules.{u} R) {U U' : Opens T} (h : U' ≤ U) {x : T}
    (hx : x ∈ U') (a : M.val.obj (op U)) :
    sectionGerm M hx (resHom M h a) = sectionGerm M (h hx) a :=
  TopCat.Presheaf.germ_res_apply M.val.presheaf (homOfLE h) x hx a

/-- The projection keeps the germs in the part. -/
theorem sectionGerm_clopenProjection_of_mem (hW : IsClosed (W : Set T))
    (M : SheafOfModules.{u} R) {U : Opens T} {x : T} (hx : x ∈ U) (hxW : x ∈ W)
    (a : M.val.obj (op U)) :
    sectionGerm M hx (((clopenProjection R hW).app M).val.app (op U) a) = sectionGerm M hx a := by
  have e : resHom M (inf_le_right : W ⊓ U ≤ U)
      (((clopenProjection R hW).app M).val.app (op U) a) = resHom M inf_le_right a :=
    res_extendByZeroApp R hW M U _
  rw [← sectionGerm_resHom M inf_le_right (show x ∈ W ⊓ U from ⟨hxW, hx⟩), e, sectionGerm_resHom]

/-- The projection kills the germs outside the part. -/
theorem sectionGerm_clopenProjection_of_notMem (hW : IsClosed (W : Set T))
    (M : SheafOfModules.{u} R) {U : Opens T} {x : T} (hx : x ∈ U) (hxW : x ∉ W)
    (a : M.val.obj (op U)) :
    sectionGerm M hx (((clopenProjection R hW).app M).val.app (op U) a) = 0 := by
  have e : resHom M (inf_le_right : (⟨(W : Set T)ᶜ, hW.isOpen_compl⟩ : Opens T) ⊓ U ≤ U)
      (((clopenProjection R hW).app M).val.app (op U) a) = 0 :=
    res_compl_extendByZeroApp R hW M U _
  rw [← sectionGerm_resHom M inf_le_right
    (show x ∈ (⟨(W : Set T)ᶜ, hW.isOpen_compl⟩ : Opens T) ⊓ U from ⟨hxW, hx⟩), e]
  exact map_zero _

/-- Maps of sheaves of modules with equal germs on all sections are equal. -/
theorem hom_ext_sectionGerm {M N : SheafOfModules.{u} R} {φ ψ : M ⟶ N}
    (h : ∀ (U : Opens T) (x : T) (hx : x ∈ U) (a : M.val.obj (op U)),
      sectionGerm N hx (φ.val.app (op U) a) = sectionGerm N hx (ψ.val.app (op U) a)) : φ = ψ :=
  SheafOfModules.hom_ext <| PresheafOfModules.hom_ext fun U => ModuleCat.hom_ext <|
    LinearMap.ext fun a => TopCat.Presheaf.section_ext (C := AddCommGrpCat.{u})
      ⟨N.val.presheaf, N.isSheaf⟩ U.unop _ _ fun x hx => h U.unop x hx a

/-- The projection is idempotent and the unit absorbs it. -/
theorem clopenProjection_unit (hW : IsClosed (W : Set T)) (M : SheafOfModules.{u} R) :
    (clopenProjection R hW).app M ≫ (extendFromOpenUnit W R).app M =
      (extendFromOpenUnit W R).app M := by
  change ((extendFromOpenUnit W R).app M ≫ extendFromClopenSection R hW M) ≫ _ = _
  rw [Category.assoc, extendFromClopenSection_unit]
  exact Category.comp_id _

/-- **The projections multiply as the parts intersect.** -/
theorem clopenProjection_comp (hW : IsClosed (W : Set T)) (hW' : IsClosed (W' : Set T)) :
    clopenProjection R hW ≫ clopenProjection R hW' =
      clopenProjection R (W := W ⊓ W') (hW.inter hW') := by
  ext M : 2
  refine hom_ext_sectionGerm (M := M) (N := M) fun U x hx a => ?_
  change sectionGerm M hx (((clopenProjection R hW').app M).val.app (op U)
      (((clopenProjection R hW).app M).val.app (op U) a)) =
    sectionGerm M hx (((clopenProjection R (W := W ⊓ W') (hW.inter hW')).app M).val.app (op U) a)
  by_cases h' : x ∈ W'
  · rw [sectionGerm_clopenProjection_of_mem hW' M hx h']
    by_cases h : x ∈ W
    · rw [sectionGerm_clopenProjection_of_mem hW M hx h,
        sectionGerm_clopenProjection_of_mem (W := W ⊓ W') (hW.inter hW') M hx ⟨h, h'⟩]
    · rw [sectionGerm_clopenProjection_of_notMem hW M hx h,
        sectionGerm_clopenProjection_of_notMem (W := W ⊓ W') (hW.inter hW') M hx
          fun e => h e.1]
  · rw [sectionGerm_clopenProjection_of_notMem hW' M hx h',
      sectionGerm_clopenProjection_of_notMem (W := W ⊓ W') (hW.inter hW') M hx fun e => h' e.2]

/-- The projection onto everything is the identity. -/
theorem clopenProjection_top (h : IsClosed ((⊤ : Opens T) : Set T)) :
    clopenProjection R h = 𝟙 _ := by
  ext M : 2
  exact hom_ext_sectionGerm fun U x hx a =>
    sectionGerm_clopenProjection_of_mem h M hx (Opens.mem_top x) a

/-- The projection onto nothing is zero. -/
theorem clopenProjection_bot (h : IsClosed ((⊥ : Opens T) : Set T)) :
    clopenProjection R h = 0 := by
  ext M : 2
  refine hom_ext_sectionGerm fun U x hx a => ?_
  exact (sectionGerm_clopenProjection_of_notMem h M hx (fun e => e) a).trans
    (map_zero (TopCat.Presheaf.germ M.val.presheaf U x hx).hom).symm

/-- The projection depends only on the part. -/
theorem clopenProjection_congr (e : W = W') (hW : IsClosed (W : Set T))
    (hW' : IsClosed (W' : Set T)) : clopenProjection R hW = clopenProjection R hW' := by
  subst e
  rfl

/-- **Disjoint parts add.** -/
theorem clopenProjection_sup (hW : IsClosed (W : Set T)) (hW' : IsClosed (W' : Set T))
    (hd : W ⊓ W' = ⊥) (h : IsClosed ((W ⊔ W' : Opens T) : Set T)) :
    clopenProjection R h = clopenProjection R hW + clopenProjection R hW' := by
  ext M : 2
  refine hom_ext_sectionGerm (M := M) (N := M) fun U x hx a => ?_
  change sectionGerm M hx (((clopenProjection R h).app M).val.app (op U) a) = _
  refine Eq.trans ?_ (map_add (TopCat.Presheaf.germ M.val.presheaf U x hx).hom _ _).symm
  change _ = sectionGerm M hx (((clopenProjection R hW).app M).val.app (op U) a) +
    sectionGerm M hx (((clopenProjection R hW').app M).val.app (op U) a)
  by_cases h₁ : x ∈ W
  · have h₂ : x ∉ W' := fun e => hd.le (show x ∈ W ⊓ W' from ⟨h₁, e⟩)
    rw [sectionGerm_clopenProjection_of_mem h M hx (Or.inl h₁),
      sectionGerm_clopenProjection_of_mem hW M hx h₁,
      sectionGerm_clopenProjection_of_notMem hW' M hx h₂, add_zero]
  · rw [sectionGerm_clopenProjection_of_notMem hW M hx h₁, zero_add]
    by_cases h₂ : x ∈ W'
    · rw [sectionGerm_clopenProjection_of_mem h M hx (Or.inr h₂),
        sectionGerm_clopenProjection_of_mem hW' M hx h₂]
    · rw [sectionGerm_clopenProjection_of_notMem (W := W ⊔ W') h M hx (fun e => e.elim h₁ h₂),
        sectionGerm_clopenProjection_of_notMem hW' M hx h₂]

/-- The projections of finitely many disjoint parts add up to that of their union. -/
theorem sum_clopenProjection {ι : Type*} (s : Finset ι) {P : ι → Opens T}
    (hP : ∀ i, IsClosed (P i : Set T)) (hd : Pairwise fun i j => P i ⊓ P j = ⊥)
    (h : IsClosed ((s.sup P : Opens T) : Set T)) :
    ∑ i ∈ s, clopenProjection R (hP i) = clopenProjection R h := by
  classical
  induction s using Finset.induction with
  | empty =>
    rw [Finset.sum_empty, clopenProjection_congr Finset.sup_empty h
      (by rw [Opens.coe_bot]; exact isClosed_empty), clopenProjection_bot]
  | insert i s hi ih =>
    have hs : IsClosed ((s.sup P : Opens T) : Set T) := by
      rw [Opens.coe_finset_sup]
      rw [Finset.sup_set_eq_biUnion]
      exact isClosed_biUnion_finset fun j _ => hP j
    have hi' : IsClosed ((P i ⊔ s.sup P : Opens T) : Set T) := (hP i).union hs
    rw [Finset.sum_insert hi, ih hs, clopenProjection_congr Finset.sup_insert h hi',
      clopenProjection_sup (hP i) hs ?_ hi']
    refine eq_bot_iff.2 fun x ⟨hx, hx'⟩ => ?_
    obtain ⟨j, hj⟩ : ∃ j ∈ s, x ∈ P j := by
      simpa [Opens.coe_finset_sup, Finset.sup_set_eq_biUnion] using (hx' : x ∈ (s.sup P : Opens T))
    exact (hd fun e : i = j => hi (e ▸ hj.1)).le (show x ∈ P i ⊓ P j from ⟨hx, hj.2⟩)

section Tensor

variable {X : TopCat.{u}} {f : X ⟶ T} {S : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
  (B : RelativeBimodule f S.obj R.obj)

/-- Elementary tensors commute with restriction. -/
theorem resHom_sheafTmul {M : SheafOfModules.{u} R} {U U' : Opens X} (h : U' ≤ U) (V : Nhds f U)
    (t : B.carrier.obj (op U)) (m : M.val.obj (op V.1)) :
    resHom (B.sheafTensorOnSheaves.obj M) h (sheafTmul B (M := M.val) V t m) =
      sheafTmul B (M := M.val) ⟨V.1, h.trans V.2⟩ (B.res (homOfLE h) t) m :=
  (PresheafOfModules.naturality_apply
    ((PresheafOfModules.sheafificationAdjunction (𝟙 S.obj)).unit.app (B.tensor.obj M.val))
      (homOfLE h).op _).symm.trans (congrArg _ (B.restrict_tmul (homOfLE h) V t m))

/-- An elementary tensor may be restricted on the right to a smaller neighbourhood. -/
theorem sheafTmul_resHom {M : SheafOfModules.{u} R} {U : Opens X} (V : Nhds f U) {V' : Nhds f U}
    (h : V'.1 ≤ V.1) (t : B.carrier.obj (op U)) (m : M.val.obj (op V.1)) :
    sheafTmul B (M := M.val) V' t (resHom M h m) = sheafTmul B (M := M.val) V t m :=
  congrArg _ (B.tmul_map V (V' := V') (homOfLE h) t m)

/-- An elementary tensor with zero is zero. -/
theorem sheafTmul_zero {M : SheafOfModules.{u} R} {U : Opens X} (V : Nhds f U)
    (t : B.carrier.obj (op U)) : sheafTmul B (M := M.val) V t 0 = 0 := by
  have e : B.tmul (M := M.val) V t 0 = 0 :=
    (AddMonoidHom.mk' (fun y => B.tmul V t y) fun a b => B.tmul_add V t a b).map_zero
  exact (congrArg _ e).trans (map_zero _)

/-- **A tensor product along a map carries the projection of a part to that of its preimage.** -/
theorem sheafTensorOnSheaves_map_clopenProjection (hW : IsClosed (W : Set T))
    (h : IsClosed (((Opens.map f).obj W : Opens X) : Set X)) (M : SheafOfModules.{u} R) :
    B.sheafTensorOnSheaves.map ((clopenProjection R hW).app M) =
      (clopenProjection S h).app (B.sheafTensorOnSheaves.obj M) := by
  refine hom_ext_sheafTmul B fun U V t m => ?_
  let pm : M.val.obj (op V.1) := ((clopenProjection R hW).app M).val.app (op V.1) m
  refine (sheafTensor_map_sheafTmul B V ((clopenProjection R hW).app M).val t m).trans ?_
  refine TopCat.Presheaf.section_ext (C := AddCommGrpCat.{u})
    ⟨(B.sheafTensorOnSheaves.obj M).val.presheaf, (B.sheafTensorOnSheaves.obj M).isSheaf⟩
      U _ _ fun x hx => ?_
  change sectionGerm (B.sheafTensorOnSheaves.obj M) hx (sheafTmul B (M := M.val) V t pm) =
    sectionGerm (B.sheafTensorOnSheaves.obj M) hx
      (((clopenProjection S h).app (B.sheafTensorOnSheaves.obj M)).val.app (op U)
        (sheafTmul B (M := M.val) V t m))
  by_cases hxW : f x ∈ W
  · refine Eq.trans ?_ (sectionGerm_clopenProjection_of_mem h _ hx hxW _).symm
    let U' : Opens X := (Opens.map f).obj W ⊓ U
    let V' : Nhds f U' := ⟨W ⊓ V.1, fun _ hy => ⟨hy.1, V.2 hy.2⟩⟩
    have key : ∀ n : M.val.obj (op V.1),
        sectionGerm (B.sheafTensorOnSheaves.obj M) hx (sheafTmul B (M := M.val) V t n) =
          sectionGerm (B.sheafTensorOnSheaves.obj M) (show x ∈ U' from ⟨hxW, hx⟩)
            (sheafTmul B (M := M.val) V' (B.res (homOfLE inf_le_right) t)
              (resHom M inf_le_right n)) := fun n => by
      refine (sectionGerm_resHom (B.sheafTensorOnSheaves.obj M) inf_le_right
        (show x ∈ U' from ⟨hxW, hx⟩) _).symm.trans (congrArg (sectionGerm _ _) ?_)
      exact (resHom_sheafTmul B inf_le_right V t n).trans
        (sheafTmul_resHom B ⟨V.1, inf_le_right.trans V.2⟩ (V' := V') inf_le_right _ n).symm
    refine (key pm).trans (Eq.trans ?_ (key m).symm)
    exact congrArg (fun z => sectionGerm (B.sheafTensorOnSheaves.obj M)
      (show x ∈ U' from ⟨hxW, hx⟩) (sheafTmul B (M := M.val) V' _ z))
        (res_extendByZeroApp R hW M V.1 _)
  · refine Eq.trans ?_ (sectionGerm_clopenProjection_of_notMem h _ hx hxW _).symm
    let W₀ : Opens T := ⟨(W : Set T)ᶜ, hW.isOpen_compl⟩
    let U' : Opens X := (Opens.map f).obj W₀ ⊓ U
    let V' : Nhds f U' := ⟨W₀ ⊓ V.1, fun _ hy => ⟨hy.1, V.2 hy.2⟩⟩
    refine (sectionGerm_resHom (B.sheafTensorOnSheaves.obj M) inf_le_right
      (show x ∈ U' from ⟨hxW, hx⟩) _).symm.trans ?_
    refine (congrArg (sectionGerm _ _) (((resHom_sheafTmul B inf_le_right V t pm).trans
      (sheafTmul_resHom B ⟨V.1, inf_le_right.trans V.2⟩ (V' := V') inf_le_right _ pm).symm).trans
        ((congrArg (sheafTmul B (M := M.val) V' _) (show resHom M
          (inf_le_right : W₀ ⊓ V.1 ≤ V.1) pm = 0 from res_compl_extendByZeroApp R hW M V.1 _)).trans
            (sheafTmul_zero B V' _)))).trans ?_
    exact map_zero _

end Tensor

end LanglandsSatake

namespace LanglandsSatake

open AlgebraicGeometry DerivedGeometry

variable {k : Type u} [CommRing k] {X Y Z : Over (Spec (CommRingCat.of k))} {p : Z ⟶ X}
  {q : Z ⟶ Y} {M : SheafOfModules.{u} (differentialOperatorSheaf X)}
  {N : SheafOfModules.{u} (differentialOperatorSheaf Y)}
  {E : SheafOfModules.{u} (differentialOperatorSheaf Z)} (φ : DModulePairing p q M N E)

/-- A pairing commutes with the projections of a part and of its preimage in the first variable. -/
theorem pairing_clopenProjection_left {W : X.left.Opens} (hW : IsClosed (W : Set X.left))
    (h : IsClosed ((p.left ⁻¹ᵁ W : Z.left.Opens) : Set Z.left)) {U : X.left.Opens}
    {V : Y.left.Opens} (m : DSections M U) (n : DSections N V) :
    φ.app U V (((clopenProjection _ hW).app M).val.app (op U) m) n =
      ((clopenProjection _ h).app E).val.app (op (p.left ⁻¹ᵁ U ⊓ q.left ⁻¹ᵁ V)) (φ.app U V m n) := by
  refine TopCat.Presheaf.section_ext (C := AddCommGrpCat.{u})
    ⟨E.val.presheaf, E.isSheaf⟩ _ _ _ fun x hx => ?_
  change sectionGerm E hx _ = sectionGerm E hx _
  have key : ∀ (U' : X.left.Opens) (hU : U' ≤ U) (hx' : p.left x ∈ U') (a : DSections M U),
      sectionGerm E hx (φ.app U V a n) =
        sectionGerm E (show x ∈ p.left ⁻¹ᵁ U' ⊓ q.left ⁻¹ᵁ V from ⟨hx', hx.2⟩)
          (φ.app U' V (restrictDSection M hU a) n) := fun U' hU hx' a => by
    have e := φ.app_restrict hU le_rfl a n
    rw [show restrictDSection N (le_refl V) n = n from
      ConcreteCategory.congr_hom (N.val.presheaf.map_id _) n] at e
    rw [e]
    exact (TopCat.Presheaf.germ_res_apply E.val.presheaf (homOfLE _) x _ _).symm
  by_cases hxW : p.left x ∈ W
  · refine Eq.trans ?_ (sectionGerm_clopenProjection_of_mem (W := p.left ⁻¹ᵁ W) h E hx hxW _).symm
    rw [key (W ⊓ U) inf_le_right ⟨hxW, hx.1⟩, key (W ⊓ U) inf_le_right ⟨hxW, hx.1⟩ m]
    exact congrArg (fun z => sectionGerm E _ (φ.app (W ⊓ U) V z n))
      (res_extendByZeroApp _ hW M U _)
  · refine Eq.trans ?_
      (sectionGerm_clopenProjection_of_notMem (W := p.left ⁻¹ᵁ W) h E hx hxW _).symm
    let W₀ : X.left.Opens := ⟨(W : Set X.left)ᶜ, hW.isOpen_compl⟩
    rw [key (W₀ ⊓ U) inf_le_right ⟨hxW, hx.1⟩,
      show restrictDSection M (inf_le_right : W₀ ⊓ U ≤ U)
        (((clopenProjection _ hW).app M).val.app (op U) m) = 0 from
          res_compl_extendByZeroApp _ hW M U _, map_zero, AddMonoidHom.zero_apply]
    exact map_zero _

/-- A pairing commutes with the projections of a part and of its preimage in the second
variable. -/
theorem pairing_clopenProjection_right {W : Y.left.Opens} (hW : IsClosed (W : Set Y.left))
    (h : IsClosed ((q.left ⁻¹ᵁ W : Z.left.Opens) : Set Z.left)) {U : X.left.Opens}
    {V : Y.left.Opens} (m : DSections M U) (n : DSections N V) :
    φ.app U V m (((clopenProjection _ hW).app N).val.app (op V) n) =
      ((clopenProjection _ h).app E).val.app (op (p.left ⁻¹ᵁ U ⊓ q.left ⁻¹ᵁ V)) (φ.app U V m n) := by
  refine TopCat.Presheaf.section_ext (C := AddCommGrpCat.{u})
    ⟨E.val.presheaf, E.isSheaf⟩ _ _ _ fun x hx => ?_
  change sectionGerm E hx _ = sectionGerm E hx _
  have key : ∀ (V' : Y.left.Opens) (hV : V' ≤ V) (hx' : q.left x ∈ V') (a : DSections N V),
      sectionGerm E hx (φ.app U V m a) =
        sectionGerm E (show x ∈ p.left ⁻¹ᵁ U ⊓ q.left ⁻¹ᵁ V' from ⟨hx.1, hx'⟩)
          (φ.app U V' m (restrictDSection N hV a)) := fun V' hV hx' a => by
    have e := φ.app_restrict le_rfl hV m a
    rw [show restrictDSection M (le_refl U) m = m from
      ConcreteCategory.congr_hom (M.val.presheaf.map_id _) m] at e
    rw [e]
    exact (TopCat.Presheaf.germ_res_apply E.val.presheaf (homOfLE _) x _ _).symm
  by_cases hxW : q.left x ∈ W
  · refine Eq.trans ?_ (sectionGerm_clopenProjection_of_mem (W := q.left ⁻¹ᵁ W) h E hx hxW _).symm
    rw [key (W ⊓ V) inf_le_right ⟨hxW, hx.2⟩, key (W ⊓ V) inf_le_right ⟨hxW, hx.2⟩ n]
    exact congrArg (fun z => sectionGerm E _ (φ.app U (W ⊓ V) m z))
      (res_extendByZeroApp _ hW N V _)
  · refine Eq.trans ?_
      (sectionGerm_clopenProjection_of_notMem (W := q.left ⁻¹ᵁ W) h E hx hxW _).symm
    let W₀ : Y.left.Opens := ⟨(W : Set Y.left)ᶜ, hW.isOpen_compl⟩
    rw [key (W₀ ⊓ V) inf_le_right ⟨hxW, hx.2⟩,
      show restrictDSection N (inf_le_right : W₀ ⊓ V ≤ V)
        (((clopenProjection _ hW).app N).val.app (op V) n) = 0 from
          res_compl_extendByZeroApp _ hW N V _, map_zero]
    exact map_zero _

end LanglandsSatake

end
