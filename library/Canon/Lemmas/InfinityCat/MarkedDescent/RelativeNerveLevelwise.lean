import Canon.Lemmas.InfinityCat.LeftFibrationLocality
import Canon.Lemmas.InfinityCat.MappingSimplexCylinder
import Canon.Lemmas.InfinityCat.MarkedDescent.RelativeNerveShift
import Canon.Lemmas.InfinityCat.MarkedDescent.Simplices
import Canon.Lemmas.InfinityCat.MarkedSubcomplexExtension
import Canon.Lemmas.InfinityCat.UniversalMapRestriction

/-!
# Locality along a map of relative nerves is checked levelwise

Let `P` be a diagram of simplicial sets over `K` and `W` a left fibration over `B`.  Over a chain
in the index category the relative nerve of `P` deforms onto its value at the last object, so `W`
is local along the map of relative nerves of a map of diagrams as soon as it is local along every
component.

## Main results

* `InfinityCat.RelativeNerveShift.isLocalAlong_inclusion_of_isTerminal`.
* `InfinityCat.RelativeNerveShift.isLocalAlong_map_of_forall`.
-/

universe u

open CategoryTheory Limits SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open Export (RelativeNerveSimplex relativeNerve)
open InfinityCat.Monadicity (simplex_ext map_eqToHom_heq)
open InfinityCat.MarkedPair

noncomputable section

namespace InfinityCat.RelativeNerveShift

variable {I : Type u} [SmallCategory I] {P P' : I ⥤ SSet.{u}} {K B : SSet.{u}} {W : Over B}

/-- The inclusion of the value at a terminal object is a homotopy equivalence over the base, so
left fibrations are local along it. -/
theorem isLocalAlong_inclusion_of_isTerminal (hW : SSet.leftFibrations W.hom)
    (ε : P ⟶ (Functor.const I).obj K) (v : K ⟶ B) {t : I} (ht : IsTerminal t) :
    IsLocalAlong (Over.homMk (inclusion P t)
      ((Category.assoc _ _ _).symm.trans (inclusion_desc ε t =≫ v)) :
        Over.mk (ε.app t ≫ v) ⟶ Over.mk (desc ε ≫ v)) W := by
  let push : P ⟶ (Functor.const I).obj (P.obj t) :=
    { app := fun i => P.map (ht.from i)
      naturality := fun i j f => by
        change P.map f ≫ P.map (ht.from j) = P.map (ht.from i) ≫ 𝟙 _
        rw [← P.map_comp, Category.comp_id, ht.comp_from f] }
  let α₁ : P ⟶ (Functor.const I).obj t ⋙ P :=
    { app := fun i => P.map (ht.from i)
      naturality := fun i j f => by
        change P.map f ≫ P.map (ht.from j) = P.map (ht.from i) ≫ P.map (𝟙 t)
        rw [← P.map_comp, ← P.map_comp, Category.comp_id, ht.comp_from f] }
  obtain ⟨H, h₀, h₁, hH⟩ := exists_homotopy (Q := P) (F₀ := 𝟭 I)
    (F₁ := (Functor.const I).obj t)
    { app := fun i => ht.from i, naturality := fun i j f => ht.hom_ext _ _ } (𝟙 P) α₁
    (fun i => Category.id_comp _) ε ε (fun i => Category.id_comp _)
  have hg : desc push ≫ ε.app t = desc ε := by
    ext n s
    exact ConcreteCategory.congr_hom (NatTrans.congr_app
      ((ε.naturality (ht.from ((show RelativeNerveSimplex P n.unop from s).chain.obj
        (Fin.last n.unop.len)))).trans (Category.comp_id _)) n)
      ((show RelativeNerveSimplex P n.unop from s).family n.unop (𝟙 _))
  have hid : inclusion P t ≫ desc push = 𝟙 _ := by
    rw [inclusion_desc]
    change P.map (ht.from t) = _
    rw [ht.hom_ext (ht.from t) (𝟙 t), P.map_id]
  refine isLocalAlong_of_homotopyInverse hW _
    (Over.homMk (desc push) ((Category.assoc _ _ _).symm.trans (hg =≫ v))) (fst _ _)
    (ι₀_fst _) (by rw [ι₁_fst]; exact hid.symm) rfl H ?_ ?_ ?_
  · exact h₀.trans rfl
  · refine h₁.trans ?_
    refine (map_const push t (𝟙 _) α₁ fun i => (Category.comp_id _).symm).trans ?_
    rw [Category.id_comp]
    rfl
  · change H ≫ desc ε ≫ v = fst _ _ ≫ desc ε ≫ v
    rw [reassoc_of% hH]

/-- With a terminal index, locality along the component there gives locality along the map of
relative nerves. -/
theorem isLocalAlong_map_of_isTerminal (hW : SSet.leftFibrations W.hom) (α : P' ⟶ P)
    (ε : P ⟶ (Functor.const I).obj K) (v : K ⟶ B) {t : I} (ht : IsTerminal t)
    (h : IsLocalAlong (Over.homMk (α.app t) (Category.assoc _ _ _).symm :
      Over.mk ((α ≫ ε).app t ≫ v) ⟶ Over.mk (ε.app t ≫ v)) W) :
    IsLocalAlong (Over.homMk (map (𝟭 I) α) (by
      exact (Category.assoc _ _ _).symm.trans
        (map_desc (𝟭 I) α ε (α ≫ ε) (fun _ => rfl) =≫ v)) :
        Over.mk (desc (α ≫ ε) ≫ v) ⟶ Over.mk (desc ε ≫ v)) W := by
  refine (isLocalAlong_inclusion_of_isTerminal hW (α ≫ ε) v ht).of_comp_left ?_
  have e := h.comp (isLocalAlong_inclusion_of_isTerminal hW ε v ht)
  convert e using 1
  ext : 1
  change inclusion P' t ≫ map (𝟭 I) α = α.app t ≫ inclusion P t
  ext n x
  refine RelativeNerveSimplex.ext rfl (heq_of_eq (funext fun k => funext fun θ => ?_))
  exact NatTrans.naturality_apply (α.app t) θ.op x

/-- The chain of a simplex of the relative nerve over `Fin (n + 1)`, as a simplex of `Δ[n]`. -/
def chainSimplex {n : ℕ} (Q : AsSmall.{u} (Fin (n + 1)) ⥤ SSet.{u}) :
    relativeNerve Q ⟶ Δ[n] where
  app m := ↾fun s => stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
    ⟨fun i => AsSmall.down.obj ((show RelativeNerveSimplex Q m.unop from s).chain.obj i),
      fun _ _ h => leOfHom
        (AsSmall.down.map ((show RelativeNerveSimplex Q m.unop from s).chain.map (homOfLE h)))⟩)
  naturality _ _ _ := rfl

/-- The relative nerve of the diagram restricted to a chain is the part over the chain. -/
theorem exists_simplexPartIso (P : I ⥤ SSet.{u}) {n : ℕ} (σ : ComposableArrows I n) :
    ∃ φ : relativeNerve ((AsSmall.down ⋙ σ) ⋙ P) ⟶
        (simplexPart (Export.relativeNerve.proj P) (σ : (nerve I : SSet.{u}) _⦋n⦌) : SSet.{u}),
      IsIso φ ∧ φ ≫ simplexPartFst _ _ = map (AsSmall.down ⋙ σ) (𝟙 _) ∧
        φ ≫ simplexPartSnd _ _ = chainSimplex _ := by
  refine ⟨Subcomplex.lift (lift (map (AsSmall.down ⋙ σ) (𝟙 _)) (chainSimplex _)) ?_, ?_,
    rfl, rfl⟩
  · rintro m _ ⟨s, rfl⟩
    exact CategoryTheory.Functor.ext (fun _ => rfl)
      fun _ _ _ => ((Category.id_comp _).trans (Category.comp_id _)).symm
  refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ fun m => (isIso_iff_bijective _).2 ⟨?_, ?_⟩
  · intro s t hst
    have hc := congrArg (fun w => (w : (simplexPart _ _ : SSet.{u}).obj m).1.2) hst
    have hs := congrArg (fun w => (w : (simplexPart _ _ : SSet.{u}).obj m).1.1) hst
    obtain ⟨c, f, hf⟩ := s
    obtain ⟨c', f', hf'⟩ := t
    obtain rfl : c = c' := CategoryTheory.Functor.ext
      (fun i => ULift.ext _ _ (congrFun (congrArg (fun a => (stdSimplex.objEquiv a).toOrderHom.toFun)
        hc) i)) (fun _ _ _ => ULift.ext _ _ (Subsingleton.elim _ _))
    exact RelativeNerveSimplex.ext rfl (RelativeNerveSimplex.ext_iff.1 hs).2
  · rintro ⟨⟨⟨c, f, hf⟩, a⟩, hp⟩
    let d : ComposableArrows (AsSmall.{u} (Fin (n + 1))) m.unop.len :=
      (stdSimplex.objEquiv a).toOrderHom.monotone.functor ⋙ AsSmall.up
    have hd : c = d ⋙ AsSmall.down ⋙ σ := (hp : c = _)
    subst hd
    exact ⟨⟨d, f, hf⟩, Subtype.ext (Prod.ext rfl (stdSimplex.objEquiv.injective
      (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ => rfl)))))⟩

/-- Locality along a monomorphism is locality along the inclusion of its image, also after an
isomorphism over the base. -/
theorem isLocalAlong_range_ι {X Y₀ Y : SSet.{u}} (hW : SSet.leftFibrations W.hom) (ψ : X ⟶ Y₀)
    [Mono ψ] (φ : Y₀ ⟶ Y) [IsIso φ] (u : Y ⟶ B) {u₀ : Y₀ ⟶ B} {u₁ : X ⟶ B} (e₀ : φ ≫ u = u₀)
    (e₁ : ψ ≫ u₀ = u₁)
    (h : IsLocalAlong (Over.homMk ψ e₁ : Over.mk u₁ ⟶ Over.mk u₀) W) :
    IsLocalAlong (Over.homMk (Subcomplex.range (ψ ≫ φ)).ι rfl :
      Over.mk ((Subcomplex.range (ψ ≫ φ)).ι ≫ u) ⟶ Over.mk u) W := by
  subst e₀ e₁
  let φo : Over.mk (φ ≫ u) ⟶ Over.mk u := Over.homMk φ rfl
  have : IsIso φo :=
    have : IsIso ((Over.forget B).map φo) := inferInstanceAs (IsIso φ)
    isIso_of_reflects_iso φo (Over.forget B)
  let eo : Over.mk (ψ ≫ φ ≫ u) ⟶ Over.mk ((Subcomplex.range (ψ ≫ φ)).ι ≫ u) :=
    Over.homMk (Subcomplex.toRange (ψ ≫ φ)) (by
      change Subcomplex.toRange (ψ ≫ φ) ≫ (Subcomplex.range (ψ ≫ φ)).ι ≫ u = ψ ≫ φ ≫ u
      rw [reassoc_of% Subcomplex.toRange_ι (ψ ≫ φ)])
  have : IsIso eo :=
    have : IsIso ((Over.forget B).map eo) := inferInstanceAs (IsIso (Subcomplex.toRange (ψ ≫ φ)))
    isIso_of_reflects_iso eo (Over.forget B)
  refine (isLocalAlong_of_isIso hW eo).of_comp_left ?_
  have e : eo ≫ (Over.homMk (Subcomplex.range (ψ ≫ φ)).ι rfl :
      Over.mk ((Subcomplex.range (ψ ≫ φ)).ι ≫ u) ⟶ Over.mk u) =
      (Over.homMk ψ rfl : Over.mk (ψ ≫ φ ≫ u) ⟶ Over.mk (φ ≫ u)) ≫ φo :=
    Over.OverMorphism.ext (Subcomplex.toRange_ι (ψ ≫ φ))
  rw [e]
  exact h.comp (isLocalAlong_of_isIso hW φo)

/-- A levelwise monomorphism of diagrams gives a monomorphism of relative nerves. -/
theorem mono_map (α : P' ⟶ P) [∀ i, Mono (α.app i)] : Mono (map (𝟭 I) α) := by
  have : ∀ m, Mono ((map (𝟭 I) α).app m) := fun m => (mono_iff_injective _).2 fun s t hst => by
    obtain ⟨c, f, hf⟩ := s
    obtain ⟨c', f', hf'⟩ := t
    obtain rfl : c = c' := congrArg RelativeNerveSimplex.chain hst
    refine RelativeNerveSimplex.ext rfl (heq_of_eq (funext fun k => funext fun θ => ?_))
    exact (mono_iff_injective ((α.app _).app (op k))).1 inferInstance
      (congrFun (congrFun (eq_of_heq (RelativeNerveSimplex.ext_iff.1 hst).2) k) θ)
  exact NatTrans.mono_of_mono_app _

/-- The part over a chain of the image of a map of relative nerves is the image of the map over
the chain. -/
theorem preimage_range_map (α : P' ⟶ P) {n : ℕ} (σ : ComposableArrows I n)
    (φ : relativeNerve ((AsSmall.down ⋙ σ) ⋙ P) ⟶
      (simplexPart (Export.relativeNerve.proj P) (σ : (nerve I : SSet.{u}) _⦋n⦌) : SSet.{u}))
    (φ' : relativeNerve ((AsSmall.down ⋙ σ) ⋙ P') ⟶
      (simplexPart (Export.relativeNerve.proj P') (σ : (nerve I : SSet.{u}) _⦋n⦌) : SSet.{u}))
    [IsIso φ'] (hφ₁ : φ ≫ simplexPartFst _ _ = map (AsSmall.down ⋙ σ) (𝟙 _))
    (hφ₁' : φ' ≫ simplexPartFst _ _ = map (AsSmall.down ⋙ σ) (𝟙 _))
    (hφ₂ : φ ≫ simplexPartSnd _ _ = chainSimplex _)
    (hφ₂' : φ' ≫ simplexPartSnd _ _ = chainSimplex _) :
    (Subcomplex.range (map (𝟭 I) α)).preimage
        (simplexPartFst (Export.relativeNerve.proj P) (σ : (nerve I : SSet.{u}) _⦋n⦌)) =
      Subcomplex.range (map (𝟭 _) (Functor.whiskerLeft (AsSmall.down ⋙ σ) α) ≫ φ) := by
  let c : AsSmall.{u} (Fin (n + 1)) ⥤ I := AsSmall.down ⋙ σ
  let αc : c ⋙ P' ⟶ c ⋙ P := Functor.whiskerLeft c α
  let F := map (𝟭 I) α
  let ψ := map (𝟭 _) αc ≫ φ
  have hψ₁ : ψ ≫ simplexPartFst _ _ = map c (𝟙 _) ≫ F := by
    rw [Category.assoc, hφ₁]
    rfl
  refine le_antisymm (fun m x hx => ?_) ?_
  · obtain ⟨s', hs'⟩ := hx
    let y : (simplexPart (Export.relativeNerve.proj P') σ : SSet.{u}).obj m :=
      ⟨(s', x.1.2), (congrArg RelativeNerveSimplex.chain hs').trans x.2⟩
    obtain ⟨z, hz⟩ := ((isIso_iff_bijective (φ'.app m)).1 inferInstance).2 y
    have h₁ : (map c (𝟙 (c ⋙ P'))).app m z = s' :=
      (ConcreteCategory.congr_hom (NatTrans.congr_app hφ₁' m) z).symm.trans
        (congrArg (fun w : (simplexPart _ _ : SSet.{u}).obj m => w.1.1) hz)
    refine ⟨z, Subtype.ext (Prod.ext ?_ ?_)⟩
    · exact (ConcreteCategory.congr_hom (NatTrans.congr_app hψ₁ m) z).trans
        ((congrArg (F.app m) h₁).trans hs')
    · refine (ConcreteCategory.congr_hom (NatTrans.congr_app hφ₂ m)
        ((map (𝟭 _) αc).app m z)).trans ?_
      exact (ConcreteCategory.congr_hom (NatTrans.congr_app hφ₂' m) z).symm.trans
        (congrArg (fun w : (simplexPart _ _ : SSet.{u}).obj m => w.1.2) hz)
  · rintro m _ ⟨z, rfl⟩
    exact ⟨(map c (𝟙 (c ⋙ P'))).app m z,
      (ConcreteCategory.congr_hom (NatTrans.congr_app hψ₁ m) z).symm⟩

variable [Quasicategory B]

omit [Quasicategory B] in
/-- Over each chain, sections extend from the image of a levelwise local map of relative nerves. -/
theorem extends_simplexPart_range (hW : SSet.leftFibrations W.hom) (α : P' ⟶ P)
    [∀ i, Mono (α.app i)] (ε : P ⟶ (Functor.const I).obj K) (v : K ⟶ B)
    (h : ∀ i, IsLocalAlong (Over.homMk (α.app i) (Category.assoc _ _ _).symm :
      Over.mk ((α ≫ ε).app i ≫ v) ⟶ Over.mk (ε.app i ≫ v)) W) {n : ℕ}
    (σ : ComposableArrows I n) :
    Extends W.hom
      (simplexPartFst (Export.relativeNerve.proj P) (σ : (nerve I : SSet.{u}) _⦋n⦌) ≫ desc ε ≫ v)
      ((Subcomplex.range (map (𝟭 I) α)).preimage
        (simplexPartFst (Export.relativeNerve.proj P) (σ : (nerve I : SSet.{u}) _⦋n⦌))) ⊤ := by
  let c : AsSmall.{u} (Fin (n + 1)) ⥤ I := AsSmall.down ⋙ σ
  obtain ⟨φ, hφ, hφ₁, hφ₂⟩ := exists_simplexPartIso P σ
  obtain ⟨φ', hφ', hφ₁', hφ₂'⟩ := exists_simplexPartIso P' σ
  let αc : c ⋙ P' ⟶ c ⋙ P := Functor.whiskerLeft c α
  let εc : c ⋙ P ⟶ (Functor.const (AsSmall.{u} (Fin (n + 1)))).obj K :=
    { app := fun i => ε.app (c.obj i), naturality := fun _ _ f => ε.naturality (c.map f) }
  let u : (simplexPart (Export.relativeNerve.proj P) (σ : (nerve I : SSet.{u}) _⦋n⦌) :
      SSet.{u}) ⟶ B := simplexPartFst (Export.relativeNerve.proj P) σ ≫ desc ε ≫ v
  have hu : φ ≫ u = desc εc ≫ v := by
    rw [← Category.assoc, hφ₁]
    exact (Category.assoc _ _ _).symm.trans <| (map_desc c (𝟙 _) ε _ fun _ => Category.id_comp _) =≫ v
  have hlast : IsTerminal (AsSmall.up.obj (Fin.last n) : AsSmall.{u} (Fin (n + 1))) :=
    IsTerminal.ofUniqueHom (fun x => AsSmall.up.map (homOfLE (Fin.le_last (AsSmall.down.obj x))))
      fun _ _ => ULift.ext _ _ (Subsingleton.elim _ _)
  have hloc := isLocalAlong_map_of_isTerminal hW αc εc v hlast
    (h (c.obj (AsSmall.up.obj (Fin.last n))))
  have hrange := preimage_range_map α σ φ φ' hφ₁ hφ₁' hφ₂ hφ₂'
  rw [extends_iff_isStablyExtendable, ← isLocalAlong_iff_isStablyExtendable _ _ hW, hrange]
  have : ∀ i, Mono (αc.app i) := fun i => inferInstanceAs (Mono (α.app (c.obj i)))
  have := mono_map αc
  have e₁ : map (Q := c ⋙ P) (𝟭 _) αc ≫ desc εc ≫ v =
      desc (αc ≫ εc) ≫ v := by
    rw [← Category.assoc]
    exact (map_desc (P := c ⋙ P') (Q := c ⋙ P) (𝟭 _) αc εc (αc ≫ εc) fun i => rfl) =≫ v
  exact isLocalAlong_range_ι hW (map (Q := c ⋙ P) (𝟭 _) αc) φ
    (simplexPartFst (Export.relativeNerve.proj P) σ ≫ desc ε ≫ v) hu e₁ hloc

/-- Locality along the map of relative nerves of a levelwise monomorphism is checked levelwise. -/
theorem isLocalAlong_map_of_mono (hW : SSet.leftFibrations W.hom) (α : P' ⟶ P)
    [∀ i, Mono (α.app i)] (ε : P ⟶ (Functor.const I).obj K) (v : K ⟶ B)
    (h : ∀ i, IsLocalAlong (Over.homMk (α.app i) (Category.assoc _ _ _).symm :
      Over.mk ((α ≫ ε).app i ≫ v) ⟶ Over.mk (ε.app i ≫ v)) W) :
    IsLocalAlong (Over.homMk (map (𝟭 I) α) (by
      exact (Category.assoc _ _ _).symm.trans
        (map_desc (𝟭 I) α ε (α ≫ ε) (fun _ => rfl) =≫ v)) :
        Over.mk (desc (α ≫ ε) ≫ v) ⟶ Over.mk (desc ε ≫ v)) W := by
  let F := map (𝟭 I) α
  have hF : F ≫ desc ε = desc (α ≫ ε) := map_desc (𝟭 I) α ε (α ≫ ε) fun _ => rfl
  have : Mono F := mono_map α
  let A := Subcomplex.range F
  have hA : IsLocalAlong (Over.homMk A.ι rfl :
      Over.mk (A.ι ≫ desc ε ≫ v) ⟶ Over.mk (desc ε ≫ v)) W := by
    rw [isLocalAlong_iff_isStablyExtendable _ _ hW, ← extends_iff_isStablyExtendable]
    exact Extends.of_forall_simplex (hW.isCoCartesianFibration) (Export.relativeNerve.proj P)
      _ A fun n σ => extends_simplexPart_range hW α ε v h σ
  let eo : Over.mk (desc (α ≫ ε) ≫ v) ⟶ Over.mk (A.ι ≫ desc ε ≫ v) :=
    Over.homMk (Subcomplex.toRange F) (by
      change Subcomplex.toRange F ≫ A.ι ≫ desc ε ≫ v = _
      rw [reassoc_of% Subcomplex.toRange_ι F, reassoc_of% hF]
      rfl)
  have : IsIso eo :=
    have : IsIso ((Over.forget B).map eo) := inferInstanceAs (IsIso (Subcomplex.toRange F))
    isIso_of_reflects_iso eo (Over.forget B)
  have e := (isLocalAlong_of_isIso hW eo).comp hA
  convert e using 1
  exact Over.OverMorphism.ext (Subcomplex.toRange_ι F).symm

omit [Quasicategory B] in
/-- The maps of relative nerves of composable maps of diagrams compose. -/
theorem map_comp_map {P'' : I ⥤ SSet.{u}} (α : P'' ⟶ P') (β : P' ⟶ P) :
    map (𝟭 I) α ≫ map (𝟭 I) β = map (𝟭 I) (α ≫ β) := rfl

open diagramMappingSimplex in
/-- **Locality along a map of relative nerves is checked levelwise.** -/
theorem isLocalAlong_map_of_forall (hW : SSet.leftFibrations W.hom) (α : P' ⟶ P)
    (ε : P ⟶ (Functor.const I).obj K) (v : K ⟶ B)
    (h : ∀ i, IsLocalAlong (Over.homMk (α.app i) (Category.assoc _ _ _).symm :
      Over.mk ((α ≫ ε).app i ≫ v) ⟶ Over.mk (ε.app i ≫ v)) W) :
    IsLocalAlong (Over.homMk (map (𝟭 I) α) (by
      exact (Category.assoc _ _ _).symm.trans
        (map_desc (𝟭 I) α ε (α ≫ ε) (fun _ => rfl) =≫ v)) :
        Over.mk (desc (α ≫ ε) ≫ v) ⟶ Over.mk (desc ε ≫ v)) W := by
  let s := cylinderBottom α
  let t := cylinderTop α
  let r := cylinderRetraction α
  have hsr : s ≫ r = 𝟙 P := cylinderBottom_retraction α
  have htr : t ≫ r = α := cylinderTop_retraction α
  have : ∀ i, Mono (s.app i) := fun i => mono_of_mono_fac (NatTrans.congr_app hsr i)
  have : ∀ i, Mono (t.app i) := fun i => inferInstanceAs (Mono ((cylinderTop α).app i))
  have hs : ∀ i, IsLocalAlong (Over.homMk (s.app i) (Category.assoc _ _ _).symm :
      Over.mk ((s ≫ r ≫ ε).app i ≫ v) ⟶ Over.mk ((r ≫ ε).app i ≫ v)) W := fun i =>
    isLocalAlong_of_leftAnodyne _ (MorphismProperty.of_isPushout
      (P := SSet.leftFibrations.{u}.llp)
      (IsPushout.of_hasPushout (α.app i) (ι₀ : P'.obj i ⟶ P'.obj i ⊗ Δ[1]))
      (leftAnodyne_ι₀ _)) hW
  have hr : ∀ i, IsLocalAlong (Over.homMk (r.app i) (Category.assoc _ _ _).symm :
      Over.mk ((r ≫ ε).app i ≫ v) ⟶ Over.mk (ε.app i ≫ v)) W := fun i => by
    let g : Over.mk (ε.app i ≫ v) ⟶ Over.mk ((s ≫ r ≫ ε).app i ≫ v) :=
      Over.homMk (𝟙 _) (by rw [← Category.assoc s r ε, hsr, Category.id_comp ε]; exact Category.id_comp _)
    have : IsIso g :=
      have : IsIso ((Over.forget B).map g) := inferInstanceAs (IsIso (𝟙 (P.obj i)))
      isIso_of_reflects_iso g (Over.forget B)
    refine ((isLocalAlong_of_isIso hW g).comp (hs i)).of_comp_left ?_
    convert isLocalAlong_of_isIso hW (𝟙 (Over.mk (ε.app i ≫ v))) using 1
    ext : 1
    change (𝟙 _ ≫ s.app i) ≫ r.app i = 𝟙 _
    rw [Category.id_comp]
    exact NatTrans.congr_app hsr i
  have ht : ∀ i, IsLocalAlong (Over.homMk (t.app i) (Category.assoc _ _ _).symm :
      Over.mk ((t ≫ r ≫ ε).app i ≫ v) ⟶ Over.mk ((r ≫ ε).app i ≫ v)) W := fun i => by
    let g : Over.mk ((t ≫ r ≫ ε).app i ≫ v) ⟶ Over.mk ((α ≫ ε).app i ≫ v) :=
      Over.homMk (𝟙 _) (by rw [← Category.assoc t r ε, htr]; exact Category.id_comp _)
    have : IsIso g :=
      have : IsIso ((Over.forget B).map g) := inferInstanceAs (IsIso (𝟙 (P'.obj i)))
      isIso_of_reflects_iso g (Over.forget B)
    refine (hr i).of_comp_right ?_
    convert (isLocalAlong_of_isIso hW g).comp (h i) using 1
    ext : 1
    change t.app i ≫ r.app i = 𝟙 _ ≫ α.app i
    rw [Category.id_comp]
    exact NatTrans.congr_app htr i
  have hS := isLocalAlong_map_of_mono hW s (r ≫ ε) v hs
  have hT := isLocalAlong_map_of_mono hW t (r ≫ ε) v ht
  let R : Over.mk (desc (r ≫ ε) ≫ v) ⟶ Over.mk (desc ε ≫ v) :=
    Over.homMk (map (𝟭 I) r) ((Category.assoc _ _ _).symm.trans
      (map_desc (𝟭 I) r ε (r ≫ ε) (fun _ => rfl) =≫ v))
  have hR : IsLocalAlong R W := by
    let g : Over.mk (desc ε ≫ v) ⟶ Over.mk (desc (s ≫ r ≫ ε) ≫ v) :=
      Over.homMk (𝟙 _) (by rw [← Category.assoc s r ε, hsr, Category.id_comp ε]; exact Category.id_comp _)
    have : IsIso g :=
      have : IsIso ((Over.forget B).map g) := inferInstanceAs (IsIso (𝟙 (relativeNerve P)))
      isIso_of_reflects_iso g (Over.forget B)
    refine ((isLocalAlong_of_isIso hW g).comp hS).of_comp_left ?_
    convert isLocalAlong_of_isIso hW (𝟙 (Over.mk (desc ε ≫ v))) using 1
    ext : 1
    change (𝟙 _ ≫ map (𝟭 I) s) ≫ map (𝟭 I) r = 𝟙 _
    rw [Category.id_comp, map_comp_map, hsr]
    rfl
  let g : Over.mk (desc (α ≫ ε) ≫ v) ⟶ Over.mk (desc (t ≫ r ≫ ε) ≫ v) :=
    Over.homMk (𝟙 _) (by rw [← Category.assoc t r ε, htr]; exact Category.id_comp _)
  have : IsIso g :=
    have : IsIso ((Over.forget B).map g) := inferInstanceAs (IsIso (𝟙 (relativeNerve P')))
    isIso_of_reflects_iso g (Over.forget B)
  convert ((isLocalAlong_of_isIso hW g).comp hT).comp hR using 1
  ext : 1
  change map (𝟭 I) α = (𝟙 _ ≫ map (𝟭 I) t) ≫ map (𝟭 I) r
  rw [Category.id_comp, map_comp_map, htr]

end InfinityCat.RelativeNerveShift

end
