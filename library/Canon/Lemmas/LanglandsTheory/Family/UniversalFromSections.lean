import Canon.Lemmas.InfinityCat.Operators.ProjectionMap
import Canon.Lemmas.LanglandsTheory.Family.AdjointPush

/-!
# Universal arrows of objects from universal arrows of tuples

An arrow out of a tuple that is universal over the identity of `{*, 1}` factors through a
coCartesian arrow by an arrow that is universal among the underlying objects.  Universality also
comes back along fully faithful functors at the source that reach every object.

## Main results

* `LanglandsTheory.isUniversalOver_of_precomp`
* `LanglandsTheory.isUniversalArrowTo_underlying`
* `LanglandsTheory.exists_factor_isUniversalArrowTo`
-/

universe w

open CategoryTheory Simplicial SSet InfinityCat InfinityCat.Operators LanglandsSpectral
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)
open InfinityCat.SymmetricMonoidalInfinityCategory

noncomputable section

namespace LanglandsTheory

/-- Universality comes back along a fully faithful functor over the base at the source that is
surjective on objects. -/
theorem isUniversalOver_of_precomp {C C' C'' D : Type*} [Category* C] [Category* C']
    [Category* C''] [Category* D] {P : C ⥤ D} {P' : C' ⥤ D} {P'' : C'' ⥤ D} {R : C' ⥤ C}
    {a b c : D} {φ : a ⟶ b} {ψ : b ⟶ c} {x : C} (E : C'' ⥤ C') [E.Full] [E.Faithful]
    (hEs : Function.Surjective E.obj) (hE : E ⋙ P' = P'') {z : C''} {θ : x ⟶ R.obj (E.obj z)}
    (hθ : IsUniversalOver P P'' (E ⋙ R) φ ψ θ) : IsUniversalOver P P' R φ ψ θ := by
  subst hE
  intro W g hg
  obtain ⟨W, rfl⟩ := hEs W
  obtain ⟨f, ⟨hf, hfg⟩, huniq⟩ := hθ g hg
  refine ⟨E.map f, ⟨?_, hfg⟩, fun f' hf' => ?_⟩
  · exact IsHomLift.of_fac P' _ _ (IsHomLift.domain_eq (E ⋙ P') ψ f)
      (IsHomLift.codomain_eq (E ⋙ P') ψ f) (IsHomLift.fac (E ⋙ P') ψ f)
  · obtain ⟨f', rfl⟩ := E.map_surjective f'
    refine congrArg E.map (huniq f' ⟨?_, hf'.2⟩)
    have := hf'.1
    exact IsHomLift.of_fac (E ⋙ P') _ _ (IsHomLift.domain_eq P' ψ (E.map f'))
      (IsHomLift.codomain_eq P' ψ (E.map f')) (IsHomLift.fac P' ψ (E.map f'))

/-- The first arrow lies over the map below a composite with an arrow over an identity. -/
theorem isHomLift_of_comp_right {C D : Type*} [Category* C] [Category* D] {P : C ⥤ D} {a b : D}
    {φ : a ⟶ b} {x y z : C} {u : x ⟶ y} {d : y ⟶ z} (hd : P.IsHomLift (𝟙 b) d)
    (h : P.IsHomLift φ (u ≫ d)) : P.IsHomLift φ u := by
  have := hd
  have := h
  obtain rfl := IsHomLift.domain_eq P φ (u ≫ d)
  obtain rfl := IsHomLift.domain_eq P (𝟙 b) d
  have e := IsHomLift.fac' P φ (u ≫ d)
  rw [P.map_comp, IsHomLift.fac' P (𝟙 (P.obj y)) d] at e
  refine IsHomLift.of_fac' P φ u rfl rfl ?_
  rw [← cancel_mono (eqToHom (IsHomLift.codomain_eq P φ (u ≫ d)).symm)]
  simpa using e

variable {C D : SymmetricMonoidalInfinityCategory.{w}} {f : C.total ⟶ D.total}
  (hf : IsSymmetricMonoidalFunctor C D f)

/-- **An arrow universal over the identity factors by a universal arrow of underlying objects**
through every coCartesian arrow out of its source. -/
theorem isUniversalArrowTo_underlying {x : D.total _⦋0⦌}
    {m : (underlying D.proj : SSet.{w}) _⦋0⦌} {n : (underlying C.proj : SSet.{w}) _⦋0⦌}
    {u : Edge x m.1} (hu : IsCoCartesianEdge D.proj u.edge)
    (d : Edge m ((underlyingFunctor hf).hom.app _ n)) {g : Edge x (f.app _ n.1)}
    (c : Edge.CompStruct u (d.map (underlying D.proj).ι) g) {a : FinPtd.{w}}
    {φ : a ⟶ FinPtd.of.{w} 1}
    (hφ : (homotopyIndex D.proj).IsHomLift φ (HomotopyCategory.homMk g.toTruncated))
    (h : IsUniversalOver (homotopyIndex D.proj) (homotopyIndex C.proj)
      (mapHomotopyCategory ((truncation 2).map f)) (x := HomotopyCategory.mk x)
      (y := HomotopyCategory.mk n.1) φ (𝟙 _) (HomotopyCategory.homMk g.toTruncated)) :
    (HoCat.functor (underlyingFunctor hf)).IsUniversalArrowTo (N := HomotopyCategory.mk n)
      (HomotopyCategory.homMk d.toTruncated) := by
  let EC := underlyingToColours C
  let ED := underlyingToColours D
  have huniv := isUniversalArrow_edgeClass D hu
  have hdg : edgeClass D u ≫ (ED.map (HomotopyCategory.homMk d.toTruncated)).1 =
      edgeClass D g := (TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨c⟩
  intro W
  obtain ⟨w, rfl⟩ := Truncated.HomotopyCategory.mk_surjective W
  have hval : ∀ q : HomotopyCategory.mk n ⟶ HomotopyCategory.mk w,
      edgeClass D u ≫ (ED.map (HomotopyCategory.homMk d.toTruncated ≫
          (HoCat.functor (underlyingFunctor hf)).map q)).1 =
        edgeClass D g ≫ (mapHomotopyCategory ((truncation 2).map f)).map (EC.map q).1 := fun q => by
    have e : ∀ q : HomotopyCategory.mk n ⟶ HomotopyCategory.mk w,
        (ED.map ((HoCat.functor (underlyingFunctor hf)).map q)).1 =
          (mapHomotopyCategory ((truncation 2).map f)).map (EC.map q).1 := fun q => by
      obtain ⟨q, rfl⟩ := TwoCells.exists_homMk_eq q
      rfl
    refine (congrArg (edgeClass D u ≫ ·) (congrArg Subtype.val (ED.map_comp _ _))).trans ?_
    refine (Category.assoc _ _ _).symm.trans ?_
    exact congrArg₂ (fun p q => p ≫ q) hdg (e q)
  refine ⟨fun q q' hqq' => ?_, fun g' => ?_⟩
  · have hlift : ∀ q : HomotopyCategory.mk n ⟶ HomotopyCategory.mk w,
        (homotopyIndex D.proj).IsHomLift (φ ≫ 𝟙 _)
          (edgeClass D g ≫ (mapHomotopyCategory ((truncation 2).map f)).map (EC.map q).1) :=
      fun q => by
        exact @IsHomLift.comp _ _ _ _ (homotopyIndex D.proj) _ _ _ _ _ _ φ (𝟙 _) (edgeClass D g)
          ((mapHomotopyCategory ((truncation 2).map f)).map (EC.map q).1) hφ
          ((colourFunctor (isOperatorCategory_homotopyIndex C) (isOperatorCategory_homotopyIndex D)
            (ofSymMon hf)).map (EC.map q)).2
    obtain ⟨r, -, huniq⟩ := h _ (hlift q)
    refine EC.map_injective (Subtype.ext ((huniq _ ⟨(EC.map q).2, rfl⟩).trans
      (huniq _ ⟨(EC.map q').2, ?_⟩).symm))
    exact (hval q').symm.trans
      ((congrArg (fun a => edgeClass D u ≫ (ED.map a).1) hqq'.symm).trans (hval q))
  · have hlift : (homotopyIndex D.proj).IsHomLift (φ ≫ 𝟙 _)
        (edgeClass D u ≫ (ED.map g').1) := by
      have hd : (homotopyIndex D.proj).IsHomLift (𝟙 (FinPtd.of.{w} 1))
          (ED.map (HomotopyCategory.homMk d.toTruncated)).1 :=
        (ED.map (HomotopyCategory.homMk d.toTruncated)).2
      exact @IsHomLift.comp _ _ _ _ (homotopyIndex D.proj) _ _ _ _ _ _ φ (𝟙 _) (edgeClass D u)
        (ED.map g').1 (isHomLift_of_comp_right hd (hdg.symm ▸ hφ)) (ED.map g').2
    obtain ⟨r, ⟨hr, hrg⟩, -⟩ := h (W := (EC.obj (HomotopyCategory.mk w)).1)
      (edgeClass D u ≫ (ED.map g').1) hlift
    obtain ⟨q, hq⟩ := EC.map_surjective
      (⟨r, hr⟩ : EC.obj (HomotopyCategory.mk n) ⟶ EC.obj (HomotopyCategory.mk w))
    refine ⟨q, ED.map_injective (colourHom_ext huniv ?_)⟩
    exact (hval q).trans ((congrArg (fun a => edgeClass D g ≫
      (mapHomotopyCategory ((truncation 2).map f)).map a.1) hq).trans hrg)

/-- **An arrow universal over the identity of one position factors** by a coCartesian arrow and an
arrow that is universal among the underlying objects. -/
theorem exists_factor_isUniversalArrowTo {x : D.total _⦋0⦌}
    {n : (underlying C.proj : SSet.{w}) _⦋0⦌} (g : Edge x (f.app _ n.1)) {a b : FinPtd.{w}}
    {φ : a ⟶ b} (hb : b = FinPtd.of.{w} 1) (hg : D.proj.app _ g.edge = ComposableArrows.mk₁ φ)
    (h : IsUniversalOver (homotopyIndex D.proj) (homotopyIndex C.proj)
      (mapHomotopyCategory ((truncation 2).map f)) (x := HomotopyCategory.mk x)
      (y := HomotopyCategory.mk n.1) φ (𝟙 b) (HomotopyCategory.homMk g.toTruncated)) :
    ∃ (m : (underlying D.proj : SSet.{w}) _⦋0⦌) (θ : Edge x m.1)
      (d : Edge m ((underlyingFunctor hf).hom.app _ n)),
      D.proj.app _ θ.edge = ComposableArrows.mk₁ φ ∧ IsCoCartesianEdge D.proj θ.edge ∧
      Nonempty (Edge.CompStruct θ (d.map (underlying D.proj).ι) g) ∧
      (HoCat.functor (underlyingFunctor hf)).IsUniversalArrowTo (N := HomotopyCategory.mk n)
        (HomotopyCategory.homMk d.toTruncated) := by
  subst hb
  obtain ⟨e, he₁, hep, he⟩ := D.isSymmetricMonoidal.isCoCartesianFibration.2 x
    (D.proj.app _ g.edge) ((δ_naturality_apply _ _ _).symm.trans (congrArg _ g.src_eq))
  obtain ⟨t, ht₂, ht₁, htp⟩ := he.exists_two_simplex g.edge (g.src_eq.trans he₁.symm)
    (NFin.{w}.σ 1 (D.proj.app _ g.edge))
    ((δ_comp_σ_succ_apply (i := (1 : Fin 2)) _).trans hep.symm)
    (δ_comp_σ_self_apply (i := (1 : Fin 2)) _)
  have hd : D.total.δ 0 t ∈ (underlying D.proj).obj (Opposite.op ⦋1⦌) := by
    refine (Subcomplex.mem_ofSimplex_obj_iff _ _).2 ⟨SimplexCategory.σ 0, ?_⟩
    rw [δ_naturality_apply, htp, hg]
    exact ComposableArrows.ext₁ rfl rfl
      ((Category.id_comp _).trans (Category.comp_id _)).symm
  let m : (underlying D.proj : SSet.{w}) _⦋0⦌ :=
    ⟨_, (underlying D.proj).map (SimplexCategory.δ 1).op hd⟩
  let θ : Edge x m.1 := Edge.mk e he₁ ((congrArg _ ht₂.symm).trans
    (δ_comp_δ_apply (i := (0 : Fin 2)) (j := 1) (by decide) t))
  let d : Edge m ((underlyingFunctor hf).hom.app _ n) :=
    Edge.mk ⟨_, hd⟩ rfl (Subtype.ext ((δ_comp_δ_self_apply (i := (0 : Fin 2)) t).trans
      ((congrArg _ ht₁).trans g.tgt_eq)))
  let c : Edge.CompStruct θ (d.map (underlying D.proj).ι) g :=
    Edge.CompStruct.mk t ht₂ rfl ht₁
  exact ⟨m, θ, d, hep.trans hg, he, ⟨c⟩,
    isUniversalArrowTo_underlying hf (u := θ) he d c (isHomLift_homMk (projNerve D) g φ hg) h⟩

end LanglandsTheory

end
