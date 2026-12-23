import Canon.InfinityCat.CorrespondenceFibre
import Canon.Lemmas.DerivedGeometry.DG.ZeroFamily
import Canon.Lemmas.InfinityCat.PointedObjectsZero
import Canon.Lemmas.InfinityCat.Stable.SquareDuality
import Canon.Lemmas.LanglandsSpectral.TORI.Collapse.ZeroReplacement

/-!
# The zero sections are initial among the sections over a tuple

In a family on correspondences with values in modules, the sections whose simplices all have a
position over every position are joined to the zero sections by a homotopy: it puts zero at the
parts whose level is at the start of the interval.  Over a tuple every section is of this kind, so
the zero section is initial in the fibre over the tuple, and in every full subcomplex of it that
contains the zero section.

## Main definitions and results

* `LanglandsSpectral.coveredSections`, `LanglandsSpectral.sectionReplacement`: the homotopy.
* `LanglandsSpectral.isHomInitial_of_proj_eq`: an object of such a fibre whose section is zero is
  initial.
-/

universe u

open CategoryTheory Limits Opposite SSet Simplicial MonoidalCategory CartesianMonoidalCategory
  InfinityCat DerivedGeometry

noncomputable section

namespace LanglandsSpectral

section Initial

variable {Y : SSet.{u}} [Quasicategory Y] {z : Y _⦋0⦌}

/-- A homotopy from the constant map at an object to the identity that is constant at the object
makes it initial. -/
theorem isHomInitial_of_transformation (H : Y ⊗ Δ[1] ⟶ Y) (h₀ : SSet.ι₀ ≫ H = SSet.const z)
    (h₁ : SSet.ι₁ ≫ H = 𝟙 Y)
    (hz : lift (SSet.const z) (𝟙 (Δ[1] : SSet.{u})) ≫ H = SSet.const z) : IsHomInitial Y z := by
  have : Quasicategory Y.op := SSet.JoyalHorn.quasicategory_op
  rw [isHomInitial_iff_isHomTerminal_op]
  let H' : Y.op ⊗ Δ[1] ⟶ Y.op := (Y.op ◁ (stdSimplexOpIso 1).inv) ≫ SSet.opFunctor.map H
  have e₀ : SSet.ι₀ ≫ H' = 𝟙 Y.op := by
    ext m x
    refine (congrArg (fun w => opObjEquiv.symm (H.app _ (opObjEquiv x, w)))
      (SSet.stdSimplex.ext _ _ fun _ => rfl)).trans
      (congrArg (fun f : Y ⟶ Y => opObjEquiv.symm (f.app _ (opObjEquiv x))) h₁)
  have e₁ : SSet.ι₁ ≫ H' = SSet.const (opObjEquiv.symm z) := by
    ext m x
    refine (congrArg (fun w => opObjEquiv.symm (H.app _ (opObjEquiv x, w)))
      (SSet.stdSimplex.ext _ _ fun _ => rfl)).trans
      ((congrArg (fun f : Y ⟶ Y => opObjEquiv.symm (f.app _ (opObjEquiv x))) h₀).trans ?_)
    rfl
  obtain ⟨I⟩ := (isInvertibleEdge_id (opObjEquiv.symm z : Y.op _⦋0⦌)).nonempty_invStruct
  refine isHomTerminal_of_transformation H' e₀ e₁ ⟨I.ofEq ?_⟩
  refine Eq.trans ?_ (congrArg (fun f : (Δ[1] : SSet.{u}) ⟶ Y =>
    opObjEquiv.symm (f.app (op ⦋1⦌) ((stdSimplexOpIso 1).inv.app (op ⦋1⦌)
      (SSet.stdSimplex.objEquiv.symm (𝟙 _))))) hz).symm
  exact congrArg (fun φ : ⦋1⦌ ⟶ ⦋0⦌ => opObjEquiv.symm (Y.map φ.op z)) (Subsingleton.elim _ _)

end Initial

variable {k : Type u} [CommRing k] [Algebra ℚ k] {O : Type (u + 1)} [Category.{0} O]
  {π : O ⥤ FinPtd.{u + 1}} {W : SSet.{u + 1}} (ω : W ⟶ nerve (InfinityCat.Operation π))
  (β : W ⟶ DGAlgebra k)

/-- The simplices of a family on correspondences in modules whose values are covered. -/
def coveredSections : (correspondenceFamily ω β (moduleFamilyProj k)).Subcomplex where
  obj _ := {x | ∀ m c, x.2.1.app m c ∈ (coveredSimplices k).obj m}
  map θ x hx := fun m c => hx m ((partPoints.restrict ω x.1 θ.unop.toOrderHom).app m c)

variable {ω β}

/-- The section of a simplex with covered values, as a map to the covered simplices. -/
def coveredSection {d : SimplexCategoryᵒᵖ} (x : (coveredSections ω β : SSet.{u + 1}).obj d) :
    partPoints ω x.1.1 ⟶ (coveredSimplices k : SSet.{u + 1}) :=
  SSet.Subcomplex.lift x.1.2.1 (by
    rintro m _ ⟨c, rfl⟩
    exact x.2 m c)

/-- The section with zero at the parts whose level is at the start of the interval. -/
def replacedSection {d : SimplexCategoryᵒᵖ} (x : (coveredSections ω β : SSet.{u + 1}).obj d)
    (t : (Δ[1] : SSet.{u + 1}).obj d) : partPoints ω x.1.1 ⟶ moduleFamily k :=
  lift (coveredSection x) ((pullback.fst _ _ ≫ SubOperation.levelMap x.1.1) ≫
    SSet.yonedaEquiv.symm t) ≫ zeroReplacement

omit [Algebra ℚ k] in
/-- The replaced section is the zero section where the time is zero. -/
theorem replacedSection_eq_zero {d : SimplexCategoryᵒᵖ}
    (x : (coveredSections ω β : SSet.{u + 1}).obj d) {m : SimplexCategoryᵒᵖ}
    (c : (partPoints ω x.1.1).obj m) (t : (Δ[1] : SSet.{u + 1}).obj d)
    (h : ((pullback.fst _ _ ≫ SubOperation.levelMap x.1.1) ≫ SSet.yonedaEquiv.symm t).app m c =
      (SSet.const (stdSimplex.obj₀Equiv.symm 0) : partPoints ω x.1.1 ⟶ Δ[1]).app m c) :
    (replacedSection x t).app m c =
      (partPoints.base ω β x.1.1 ≫ zeroTuples k).app m c := by
  refine (congrArg (fun u => zeroReplacement.app m ((coveredSection x).app m c, u)) h).trans ?_
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app ι₀_zeroReplacement m)
    ((coveredSection x).app m c)).trans ?_
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (x.1.2.2.1 =≫ zeroTuples k) m) c

omit [Algebra ℚ k] in
/-- The replaced section is the section itself where the time is one. -/
theorem replacedSection_eq_self {d : SimplexCategoryᵒᵖ}
    (x : (coveredSections ω β : SSet.{u + 1}).obj d) {m : SimplexCategoryᵒᵖ}
    (c : (partPoints ω x.1.1).obj m) (t : (Δ[1] : SSet.{u + 1}).obj d)
    (h : ((pullback.fst _ _ ≫ SubOperation.levelMap x.1.1) ≫ SSet.yonedaEquiv.symm t).app m c =
      (SSet.const (stdSimplex.obj₀Equiv.symm 1) : partPoints ω x.1.1 ⟶ Δ[1]).app m c) :
    (replacedSection x t).app m c = x.1.2.1.app m c :=
  (congrArg (fun u => zeroReplacement.app m ((coveredSection x).app m c, u)) h).trans
    (ConcreteCategory.congr_hom (NatTrans.congr_app ι₁_zeroReplacement m)
      ((coveredSection x).app m c))

/-- It is a section. -/
theorem isCorrespondenceSection_replacedSection {d : SimplexCategoryᵒᵖ}
    (x : (coveredSections ω β : SSet.{u + 1}).obj d) (t : (Δ[1] : SSet.{u + 1}).obj d) :
    IsCorrespondenceSection ω β (moduleFamilyProj k) x.1.1 (replacedSection x t) := by
  refine ⟨?_, fun e he => ?_⟩
  · rw [replacedSection, Category.assoc, zeroReplacement_proj, lift_fst_assoc]
    exact x.1.2.2.1
  let l := (((pullback.fst (nerveMap (SubOperation.toOperation x.1.1)) ω).app _ e).obj 0).level
  have h : ((pullback.fst _ _ ≫ SubOperation.levelMap x.1.1) ≫ SSet.yonedaEquiv.symm t).app _ e =
      (SSet.const (stdSimplex.obj₀Equiv.symm (stdSimplex.asOrderHom t l)) :
        partPoints ω x.1.1 ⟶ Δ[1]).app _ e := by
    refine (congrArg ((SSet.yonedaEquiv.symm t).app _)
      (SubOperation.levelMap_eq_of_isLevelEdge _ he)).trans (SSet.stdSimplex.ext _ _ fun _ => rfl)
  match hl : stdSimplex.asOrderHom t l with
  | 0 =>
    rw [replacedSection_eq_zero x e t (h.trans (by rw [hl]))]
    exact (isCorrespondenceSection_zero ω β x.1.1).2 e he
  | 1 =>
    rw [replacedSection_eq_self x e t (h.trans (by rw [hl]))]
    exact x.1.2.2.2 e he

omit [CommRing k] [Algebra ℚ k] in
/-- The time of a part restricts along maps of chains. -/
theorem levelTime_restrict (ω : W ⟶ nerve (InfinityCat.Operation π)) {m n : ℕ}
    (σ : ComposableArrows O n) (θ : ⦋m⦌ ⟶ ⦋n⦌) (t : (Δ[1] : SSet.{u + 1}) _⦋n⦌) :
    partPoints.restrict ω σ θ.toOrderHom ≫
        (pullback.fst _ _ ≫ SubOperation.levelMap σ) ≫ SSet.yonedaEquiv.symm t =
      (pullback.fst _ _ ≫ SubOperation.levelMap _) ≫
        SSet.yonedaEquiv.symm ((Δ[1] : SSet.{u + 1}).map θ.op t) := by
  rw [← SSet.yonedaEquiv_symm_naturality_left θ t, partPoints.restrict]
  simp only [Category.assoc, pullback.lift_fst_assoc]
  exact congrArg (pullback.fst _ _ ≫ ·)
    (congrArg (· ≫ SSet.yonedaEquiv.symm t) (SubOperation.restrict_levelMap σ θ))

variable (ω β)

/-- **The homotopy from the zero sections to the covered sections.** -/
def sectionReplacement :
    (coveredSections ω β : SSet.{u + 1}) ⊗ Δ[1] ⟶
      correspondenceFamily ω β (moduleFamilyProj k) where
  app d := ↾fun y => ⟨y.1.1.1, _, isCorrespondenceSection_replacedSection y.1 y.2⟩
  naturality d d' θ := ConcreteCategory.hom_ext _ _ fun y => by
    refine CorrespondenceSimplex.ext ω β _ rfl (Eq.trans ?_ (Category.id_comp _).symm)
    let τ := θ.unop.toOrderHom
    change lift _ _ ≫ zeroReplacement =
      partPoints.restrict ω y.1.1.1 τ ≫ lift _ _ ≫ zeroReplacement
    rw [← Category.assoc (partPoints.restrict ω y.1.1.1 τ), comp_lift]
    refine congrArg (fun z => lift _ z ≫ zeroReplacement) ?_
    exact (levelTime_restrict ω y.1.1.1 θ.unop y.2).symm

/-- It lies over the operators. -/
theorem sectionReplacement_proj :
    sectionReplacement ω β ≫ correspondenceFamily.proj ω β (moduleFamilyProj k) =
      fst _ _ ≫ (coveredSections ω β).ι ≫ correspondenceFamily.proj ω β (moduleFamilyProj k) := by
  ext d y
  rfl

/-- It starts at the zero sections. -/
theorem ι₀_sectionReplacement :
    SSet.ι₀ ≫ sectionReplacement ω β = (coveredSections ω β).ι ≫
      correspondenceFamily.proj ω β (moduleFamilyProj k) ≫ zeroFamily ω β := by
  ext d x
  refine CorrespondenceSimplex.ext ω β _ rfl (Eq.trans ?_ (Category.id_comp _).symm)
  refine NatTrans.ext (funext fun m => ConcreteCategory.hom_ext _ _ fun c => ?_)
  exact replacedSection_eq_zero x c _ (SSet.stdSimplex.ext _ _ fun _ => rfl)

/-- It ends at the sections themselves. -/
theorem ι₁_sectionReplacement :
    SSet.ι₁ ≫ sectionReplacement ω β = (coveredSections ω β).ι := by
  ext d x
  refine CorrespondenceSimplex.ext ω β _ rfl (Eq.trans ?_ (Category.id_comp _).symm)
  refine NatTrans.ext (funext fun m => ConcreteCategory.hom_ext _ _ fun c => ?_)
  exact replacedSection_eq_self x c _ (SSet.stdSimplex.ext _ _ fun _ => rfl)

omit [CommRing k] [Algebra ℚ k] in
/-- Where the maps of a chain reach every position, so do the maps of parts. -/
theorem fibre_leavesMap_nonempty {n : ℕ} {σ : ComposableArrows O n} {x y : SubOperation π σ}
    (f : x ⟶ y) (h : ∀ q, ∃ p, positionMap π (σ.map (homOfLE f.level_le)) p = some q)
    (i : Fin y.leaves.card) :
    (Koszul.fibre (q := y.leaves.card) (SubOperation.leavesMap f) i).Nonempty := by
  have hb := Finset.orderEmbOfFin_mem y.leaves rfl i
  obtain ⟨p, hp⟩ := h (y.leaves.orderEmbOfFin rfl i)
  have ha := SubOperation.mem_leaves_of_map f hp hb
  refine ⟨(x.leaves.orderIsoOfFin rfl).symm ⟨p, ha⟩, Koszul.mem_fibre.2 ?_⟩
  have hp' : x.leaves.orderEmbOfFin rfl ((x.leaves.orderIsoOfFin rfl).symm ⟨p, ha⟩) = p :=
    congrArg Subtype.val ((x.leaves.orderIsoOfFin rfl).apply_symm_apply ⟨p, ha⟩)
  rw [SubOperation.leavesMap, hp', hp, Option.bind_some, dif_pos hb,
    SubOperation.orderIsoOfFin_symm_orderEmbOfFin]

omit [Algebra ℚ k] in
/-- Along maps of positions that reach every position the values are covered. -/
theorem mem_coveredSections {d : SimplexCategoryᵒᵖ}
    (x : (correspondenceFamily ω β (moduleFamilyProj k)).obj d)
    (h : ∀ (a b : Fin (d.unop.len + 1)) (hab : a ≤ b) q,
      ∃ p, positionMap π (x.1.map (homOfLE hab)) p = some q) :
    x ∈ (coveredSections ω β).obj d := by
  have e : x.2.1 ≫ moduleFamilyToNFin k =
      pullback.fst _ _ ≫ (nerveMap (SubOperation.toFinPtd x.1) : _ ⟶ NFin.{u + 1}) := by
    refine (congrArg (x.2.1 ≫ ·) (show moduleFamilyProj k ≫ CartesianMonoidalCategory.snd _ _ =
      moduleFamilyToNFin k from lift_snd _ _)).symm.trans ?_
    exact (Category.assoc _ _ _).symm.trans
      ((x.2.2.1 =≫ CartesianMonoidalCategory.snd _ _).trans (lift_snd _ _))
  intro m c
  refine mem_coveredSimplices _ fun a b hab => ?_
  let F : ComposableArrows (SubOperation π x.1) m.unop.len :=
    (pullback.fst (nerveMap (SubOperation.toOperation x.1)) ω).app m c
  have key : ∀ G : ComposableArrows FinPtd.{u + 1} m.unop.len,
      G = F ⋙ SubOperation.toFinPtd x.1 →
        ∀ i, (Koszul.fibre (G.map (homOfLE hab)) i).Nonempty := by
    rintro G rfl i
    exact fibre_leavesMap_nonempty (F.map (homOfLE hab)) (h _ _ _) i
  exact key ((moduleFamilyToNFin k).app m (x.2.1.app m c))
    (ConcreteCategory.congr_hom (NatTrans.congr_app e m) c)

variable {ω β}

omit [Algebra ℚ k] in
/-- Over a constant chain the values are covered. -/
theorem mem_coveredSections_of_proj_eq {σ₀ : ComposableArrows O 0} {d : SimplexCategoryᵒᵖ}
    (x : (correspondenceFamily ω β (moduleFamilyProj k)).obj d)
    (hx : x.1 = σ₀.whiskerLeft (OrderHom.const _ (0 : Fin 1)).monotone.functor) :
    x ∈ (coveredSections ω β).obj d := by
  refine mem_coveredSections ω β x ?_
  revert hx
  generalize x.1 = σ
  rintro rfl a b hab q
  refine ⟨q, ?_⟩
  exact (congrArg (fun f => positionMap π f q) (σ₀.map_id (0 : Fin 1))).trans
    (congrFun (positionMap_id π _) q)

omit [Algebra ℚ k] in
/-- The operators of a simplex over a tuple. -/
theorem fst_eq_of_proj_eq {Y : SSet.{u + 1}} {σ₀ : ComposableArrows O 0}
    {j : Y ⟶ correspondenceFamily ω β (moduleFamilyProj k)}
    (hj : j ≫ correspondenceFamily.proj ω β (moduleFamilyProj k) =
      SSet.const (σ₀ : (nerve O) _⦋0⦌)) (d : SimplexCategoryᵒᵖ) (y : Y.obj d) :
    (j.app d y).1 = σ₀.whiskerLeft (OrderHom.const _ (0 : Fin 1)).monotone.functor := by
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app hj d) y
  exact h

omit [CommRing k] [Algebra ℚ k] in
/-- If a map takes vertices into a subcomplex, so it takes the vertices of simplices. -/
theorem vertex_mem {A C : SSet.{u + 1}} (f : A ⟶ C) (S : C.Subcomplex)
    (h : ∀ w : A _⦋0⦌, f.app _ w ∈ S.obj _) {d : SimplexCategoryᵒᵖ} (w : A.obj d)
    (v : ⦋0⦌ ⟶ d.unop) : C.map v.op (f.app d w) ∈ S.obj _ :=
  NatTrans.naturality_apply f v.op w ▸ h _

/-- Zero sections are replaced by themselves. -/
theorem sectionReplacement_eq_self {d : SimplexCategoryᵒᵖ}
    (x : (coveredSections ω β : SSet.{u + 1}).obj d) (t : (Δ[1] : SSet.{u + 1}).obj d)
    (σ : (nerve O).obj d) (h : x.1 = (zeroFamily ω β).app d σ) :
    (sectionReplacement ω β).app d (x, t) = x.1 := by
  obtain ⟨x, hx⟩ := x
  obtain rfl : x = (zeroFamily ω β).app d σ := h
  refine CorrespondenceSimplex.ext ω β _ rfl (Eq.trans ?_ (Category.id_comp _).symm)
  exact zeroReplacement_zeroTuples (partPoints.base ω β _) _ (SSet.Subcomplex.lift_ι _ _) _

/-- **A homotopy from the zero section to the identity** on every full part of the fibre over a
tuple that contains it, constant at the zero section. -/
theorem exists_homotopy_of_proj_eq {Y : SSet.{u + 1}} {σ₀ : ComposableArrows O 0}
    (j : Y ⟶ correspondenceFamily ω β (moduleFamilyProj k)) [Mono j]
    (hj : j ≫ correspondenceFamily.proj ω β (moduleFamilyProj k) =
      SSet.const (σ₀ : (nerve O) _⦋0⦌))
    (hfull : ∀ d (x : (correspondenceFamily ω β (moduleFamilyProj k)).obj d),
      x.1 = σ₀.whiskerLeft (OrderHom.const _ (0 : Fin 1)).monotone.functor →
      (∀ v : ⦋0⦌ ⟶ d.unop, (correspondenceFamily ω β (moduleFamilyProj k)).map v.op x ∈
        (SSet.Subcomplex.range j).obj _) → x ∈ (SSet.Subcomplex.range j).obj d)
    (z : Y _⦋0⦌) (hz : j.app _ z = (zeroFamily ω β).app (op ⦋0⦌) σ₀) :
    ∃ H : Y ⊗ Δ[1] ⟶ Y, SSet.ι₀ ≫ H = SSet.const z ∧ SSet.ι₁ ≫ H = 𝟙 Y ∧
      lift (SSet.const z) (𝟙 (Δ[1] : SSet.{u + 1})) ≫ H = SSet.const z := by
  have hσ := fst_eq_of_proj_eq hj
  have hc : SSet.Subcomplex.range j ≤ coveredSections ω β := by
    rintro d _ ⟨y, rfl⟩
    exact mem_coveredSections_of_proj_eq _ (hσ d y)
  let H₀ : Y ⊗ Δ[1] ⟶ correspondenceFamily ω β (moduleFamilyProj k) :=
    (SSet.Subcomplex.lift j hc ▷ Δ[1]) ≫ sectionReplacement ω β
  have e₀ : SSet.ι₀ ≫ H₀ = SSet.const z ≫ j := by
    rw [SSet.ι₀_comp_assoc, ι₀_sectionReplacement, SSet.Subcomplex.lift_ι_assoc, reassoc_of% hj,
      SSet.const_comp z j, hz]
    exact SSet.const_comp _ _
  have e₁ : SSet.ι₁ ≫ H₀ = j := by
    rw [SSet.ι₁_comp_assoc, ι₁_sectionReplacement, SSet.Subcomplex.lift_ι]
  have hv : ∀ w : (Y ⊗ Δ[1] : SSet.{u + 1}) _⦋0⦌, H₀.app _ w ∈ (SSet.Subcomplex.range j).obj _ := by
    rintro ⟨y, t⟩
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
    match i with
    | 0 => exact ⟨z, ((ConcreteCategory.congr_hom (NatTrans.congr_app e₀ (op ⦋0⦌)) y).trans
        (congrArg (fun a => j.app _ a) (show (SSet.const z : Y ⟶ Y).app (op ⦋0⦌) y = z by
          simp [SSet.const_app]))).symm⟩
    | 1 => exact ⟨y, (ConcreteCategory.congr_hom (NatTrans.congr_app e₁ (op ⦋0⦌)) y).symm⟩
  have hr : SSet.Subcomplex.range H₀ ≤ SSet.Subcomplex.range j := by
    rintro d _ ⟨w, rfl⟩
    refine hfull d _ (fst_eq_of_proj_eq (j := H₀) ?_ d w) fun v => ?_
    · rw [Category.assoc, sectionReplacement_proj, whiskerRight_fst_assoc,
        SSet.Subcomplex.lift_ι_assoc, hj]
      exact SSet.comp_const _ _
    · exact vertex_mem H₀ _ hv w v
  let H : Y ⊗ Δ[1] ⟶ Y := SSet.Subcomplex.lift H₀ hr ≫ inv (SSet.Subcomplex.toRange j)
  have hH : H ≫ j = H₀ := by
    rw [show j = SSet.Subcomplex.toRange j ≫ (SSet.Subcomplex.range j).ι from rfl, Category.assoc,
      IsIso.inv_hom_id_assoc, SSet.Subcomplex.lift_ι]
  refine ⟨H, ?_, ?_, ?_⟩
  · rw [← cancel_mono j, Category.assoc, hH, e₀]
  · rw [← cancel_mono j, Category.assoc, hH, e₁, Category.id_comp]
  · rw [← cancel_mono j, Category.assoc, hH]
    ext d t
    refine sectionReplacement_eq_self _ _ ((nerve O).map (d.unop.const ⦋0⦌ 0).op σ₀) ?_
    exact (NatTrans.naturality_apply j (d.unop.const ⦋0⦌ 0).op z).trans
      ((congrArg _ hz).trans
        (NatTrans.naturality_apply (zeroFamily ω β) (d.unop.const ⦋0⦌ 0).op σ₀).symm)

/-- **The zero section is initial** in every full part of the fibre over a tuple that contains
it and is a quasicategory. -/
theorem isHomInitial_of_proj_eq {Y : SSet.{u + 1}} [Quasicategory Y] {σ₀ : ComposableArrows O 0}
    (j : Y ⟶ correspondenceFamily ω β (moduleFamilyProj k)) [Mono j]
    (hj : j ≫ correspondenceFamily.proj ω β (moduleFamilyProj k) =
      SSet.const (σ₀ : (nerve O) _⦋0⦌))
    (hfull : ∀ d (x : (correspondenceFamily ω β (moduleFamilyProj k)).obj d),
      x.1 = σ₀.whiskerLeft (OrderHom.const _ (0 : Fin 1)).monotone.functor →
      (∀ v : ⦋0⦌ ⟶ d.unop, (correspondenceFamily ω β (moduleFamilyProj k)).map v.op x ∈
        (SSet.Subcomplex.range j).obj _) → x ∈ (SSet.Subcomplex.range j).obj d)
    (z : Y _⦋0⦌) (hz : j.app _ z = (zeroFamily ω β).app (op ⦋0⦌) σ₀) : IsHomInitial Y z := by
  obtain ⟨H, h₀, h₁, hc⟩ := exists_homotopy_of_proj_eq j hj hfull z hz
  exact isHomInitial_of_transformation H h₀ h₁ hc

end LanglandsSpectral

end
