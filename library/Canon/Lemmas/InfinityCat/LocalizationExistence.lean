import Canon.AlgebraicTopology.Quasicategory.SymmetricMonoidal.Basic
import Canon.Lemmas.InfinityCat.Boundary
import Canon.Lemmas.InfinityCat.InvertibleEdge
import Canon.Lemmas.InfinityCat.SubcomplexGlue
import Canon.Lemmas.InfinityCat.TwoCells
import Canon.Lemmas.InfinityTwo.HoVertex
import Canon.Lemmas.SSet.EdgeExtension.Basic
import Canon.Lemmas.SSet.FunctorComplexVertex
import Canon.Lemmas.SSet.HomSpaceKanComplex
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner.PushoutProduct
import Mathlib.CategoryTheory.SmallObject.Basic

/-!
# Existence of localizations of simplicial sets

Every simplicial set `X` has a localization at any set `S` of its edges.  A map `i : X ⟶ L` into a
quasicategory that inverts `S` is a localization as soon as, for every quasicategory `E`,
restriction along `i` lifts against boundary inclusions over the maps that invert `S`
(`InfinityCat.isLocalizationAt_of_liftsInverting`).  This lifting property composes, inner anodyne
maps have it, and so does the map that glues to every edge `f : x ⟶ y` of `S` a square with sides
`f` and two degenerate edges at `y`, the fourth side being a left inverse of `f`.  Gluing such
squares twice and then adding inner horns gives the localization.

## Main results

* `InfinityCat.exists_isLocalizationAt`: localizations exist.

See more: Joyal's special horns; Lurie, *Higher topos theory*, 3.1.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits Simplicial
  Opposite SSet

namespace InfinityCat.LocalizationExistence

variable {X Y Z E : SSet.{u}}

/-- A map sends every edge of a class to an invertible edge. -/
def InvertsEdges (S : X _⦋1⦌ → Prop) (G : X ⟶ E) : Prop :=
  ∀ e, S e → E.IsInvertibleEdge (G.app _ e)

/-- Lifting property of restriction along `i`, over the maps that invert `S`, against the
boundary inclusions. -/
def LiftsInverting (S : X _⦋1⦌ → Prop) (i : X ⟶ Y) : Prop :=
  ∀ (E : SSet.{u}) [Quasicategory E] (n : ℕ) (u : (∂Δ[n] : SSet.{u}) ⟶ (ihom Y).obj E)
    (v : Δ[n] ⟶ (ihom X).obj E), u ≫ (pre i).app E = ∂Δ[n].ι ≫ v →
    (∀ k, InvertsEdges S (homOfVertex (v.app _ k))) →
    ∃ w : Δ[n] ⟶ (ihom Y).obj E, ∂Δ[n].ι ≫ w = u ∧ w ≫ (pre i).app E = v

/-- A map sends invertible edges to invertible edges. -/
theorem isInvertibleEdge_app (f : X ⟶ Y) {e : X _⦋1⦌} (h : X.IsInvertibleEdge e) :
    Y.IsInvertibleEdge (f.app _ e) := by
  obtain ⟨I⟩ := h
  exact ⟨(I.map f).ofEq rfl⟩

/-- The lifting property composes: it is enough that the second map has it for a class that is
inverted as soon as the first class is. -/
theorem LiftsInverting.comp {S : X _⦋1⦌ → Prop} {T : Y _⦋1⦌ → Prop} {i : X ⟶ Y} {j : Y ⟶ Z}
    (hi : LiftsInverting S i) (hj : LiftsInverting T j)
    (h : ∀ (E : SSet.{u}) [Quasicategory E] (G : Y ⟶ E),
      InvertsEdges S (i ≫ G) → InvertsEdges T G) :
    LiftsInverting S (i ≫ j) := by
  intro E _ n u v huv hv
  have hpre : (pre (i ≫ j)).app E = (pre j).app E ≫ (pre i).app E := by
    rw [MonoidalClosed.pre_map]; rfl
  rw [hpre, ← Category.assoc] at huv
  obtain ⟨w₁, hu₁, hv₁⟩ := hi E n (u ≫ (pre j).app E) v huv hv
  obtain ⟨w, hu, hv'⟩ := hj E n u w₁ hu₁.symm fun k => h E _ (by
    rw [← homOfVertex_pre_app_vertex]
    rw [← hv₁] at hv
    exact hv k)
  exact ⟨w, hu, by rw [hpre, reassoc_of% hv', hv₁]⟩

/-- Inner anodyne maps have the lifting property for every class of edges. -/
theorem liftsInverting_of_innerAnodyne (S : X _⦋1⦌ → Prop) (i : X ⟶ Y)
    (hi : innerAnodyneExtensions i) : LiftsInverting S i := by
  intro E _ n u v huv _
  let sq := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet.{u}) i ∂Δ[n].ι
  have hw : (X ◁ ∂Δ[n].ι) ≫ uncurry v = (i ▷ _) ≫ uncurry u := by
    rw [← uncurry_natural_left, ← huv, uncurry_pre_app]
  let g : sq.pt ⟶ E := sq.isPushout.desc (uncurry u) (uncurry v) (by simpa using hw.symm)
  have hsq : innerAnodyneExtensions sq.ι := innerAnodyneExtensions_pushoutObjObjι' sq hi
  have := hsq _ (mem_innerFibrations (terminal.from E))
  have c : CommSq g sq.ι (terminal.from E) (terminal.from _) := ⟨Subsingleton.elim _ _⟩
  have h₁ : (Y ◁ ∂Δ[n].ι) ≫ c.lift = uncurry u :=
    ((congrArg (· ≫ c.lift) sq.inl_ι).symm.trans (Category.assoc _ _ _)).trans
      ((congrArg (sq.inl ≫ ·) c.fac_left).trans (sq.isPushout.inl_desc _ _ _))
  have h₂ : (i ▷ Δ[n]) ≫ c.lift = uncurry v :=
    ((congrArg (· ≫ c.lift) sq.inr_ι).symm.trans (Category.assoc _ _ _)).trans
      ((congrArg (sq.inr ≫ ·) c.fac_left).trans (sq.isPushout.inr_desc _ _ _))
  refine ⟨curry c.lift, ?_, ?_⟩
  · rw [← curry_natural_left, h₁, curry_uncurry]
  · rw [curry_pre_app, h₂, curry_uncurry]

/-! ### The corner of the square -/

/-- The sides of the square over the vertex `1` and over the two vertices of `Δ[1]`. -/
abbrev corner : (Δ[1] ⊗ Δ[1] : SSet.{u}).Subcomplex :=
  Subcomplex.unionProd Λ[1, 1] ∂Δ[1]

/-- A simplex of the corner is over the vertex `1` or constant in the second coordinate. -/
theorem corner_cases {m : SimplexCategoryᵒᵖ} (x : (corner.{u} : SSet.{u}).obj m) :
    (∀ l, stdSimplex.asOrderHom x.1.1 l = 1) ∨
      ∃ i, ∀ l, stdSimplex.asOrderHom x.1.2 l = i := by
  rcases x.2 with h | h
  · exact .inr (SSet.HomSpaceKan.exists_boundary_eq ⟨x.1.2, h.2⟩)
  · refine .inl fun l => ?_
    have e := congrArg Subtype.val (horn_one_one_eq ⟨x.1.1, h.1⟩)
    rw [show x.1.1 = _ from e]
    rfl

/-- The map of the corner onto `Δ[1]` that collapses the side over `1` and the side over `0` of
the second coordinate to the vertex `1`. -/
def cornerMap : (corner.{u} : SSet.{u}) ⟶ Δ[1] where
  app m := ↾fun x => stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
    { toFun := fun l => if stdSimplex.asOrderHom x.1.2 l = 1 then
        stdSimplex.asOrderHom x.1.1 l else 1
      monotone' := fun a b hab => by
        rcases corner_cases x with h | ⟨i, hi⟩
        · simp [h]
        · simp only [hi]
          split_ifs
          exacts [(stdSimplex.asOrderHom x.1.1).monotone hab, le_rfl] })
  naturality _ _ _ := rfl

/-- The square glued to an edge: its corner is sent to the edge and degenerate edges. -/
def attachMap {X : SSet.{u}} (e : X _⦋1⦌) : (corner.{u} : SSet.{u}) ⟶ X :=
  cornerMap ≫ SSet.yonedaEquiv.symm e

/-- A map out of the corner of `e` whose value on `e` is invertible extends over the square,
relatively to the boundary of a simplex. -/
theorem exists_square_extension [Quasicategory E] (e : X _⦋1⦌) {n : ℕ}
    (V : X ⊗ Δ[n] ⟶ E) (U : (Δ[1] ⊗ Δ[1]) ⊗ (∂Δ[n] : SSet.{u}) ⟶ E)
    (hUV : (corner.ι ▷ _) ≫ U = (attachMap e ▷ _) ≫ ((X ◁ ∂Δ[n].ι) ≫ V))
    (hV : ∀ k, E.IsInvertibleEdge ((lift (𝟙 X) (const k) ≫ V).app _ e)) :
    ∃ ψ : (Δ[1] ⊗ Δ[1]) ⊗ Δ[n] ⟶ E,
      ((Δ[1] ⊗ Δ[1]) ◁ ∂Δ[n].ι) ≫ ψ = U ∧ (corner.ι ▷ _) ≫ ψ = (attachMap e ▷ _) ≫ V := by
  let πab : (Δ[1] ⊗ (Δ[1] ⊗ Δ[n]) : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1] :=
    lift (fst _ _) (snd _ _ ≫ fst _ _)
  let πc : (Δ[1] ⊗ (Δ[1] ⊗ Δ[n]) : SSet.{u}) ⟶ Δ[n] := snd _ _ ≫ snd _ _
  let P₁ : (Δ[1] ⊗ (Δ[1] ⊗ Δ[n]) : SSet.{u}).Subcomplex := corner.preimage πab
  let P₂ : (Δ[1] ⊗ (Δ[1] ⊗ Δ[n]) : SSet.{u}).Subcomplex :=
    Subcomplex.preimage ∂Δ[n] πc
  let r₁ : (P₁ : SSet.{u}) ⟶ (corner : SSet.{u}) :=
    { app := fun m => ↾fun x => ⟨πab.app m x.1, x.2⟩
      naturality := fun _ _ _ => rfl }
  let r₂ : (P₂ : SSet.{u}) ⟶ (∂Δ[n] : SSet.{u}) :=
    { app := fun m => ↾fun x => ⟨πc.app m x.1, x.2⟩
      naturality := fun _ _ _ => rfl }
  let f₁ : (P₁ : SSet.{u}) ⟶ E := lift (r₁ ≫ attachMap e) (P₁.ι ≫ πc) ≫ V
  let f₂ : (P₂ : SSet.{u}) ⟶ E := lift (P₂.ι ≫ πab) r₂ ≫ U
  let A : (Δ[1] ⊗ Δ[n] : SSet.{u}).Subcomplex := Subcomplex.unionProd ∂Δ[1] ∂Δ[n]
  have hT : Subcomplex.unionProd Λ[1, 1] A ≤ P₁ ⊔ P₂ := by
    rintro m ⟨a, b, c⟩ (h | h)
    · rcases h.2 with h' | h'
      · exact .inr h'.2
      · exact .inl (.inl ⟨Set.mem_univ _, h'.1⟩)
    · exact .inl (.inr ⟨h.1, Set.mem_univ _⟩)
  obtain ⟨g, hg₁, hg₂⟩ := exists_glue P₁ P₂ (Subcomplex.unionProd Λ[1, 1] A) hT f₁ f₂
    fun m x h₁ h₂ => (congrArg (fun φ : (corner : SSet.{u}) ⊗ (∂Δ[n] : SSet.{u}) ⟶ E =>
      φ.app m (r₁.app m ⟨x, h₁⟩, r₂.app m ⟨x, h₂⟩)) hUV).symm
  have hA : ∀ w, w ∈ A.obj (op ⦋0⦌) := fun w => by
    refine .inr ⟨?_, Set.mem_univ _⟩
    rw [boundary_obj_eq_univ 0 1]
    exact Set.mem_univ _
  obtain ⟨φ, hφ⟩ := SSet.EdgeExtension.exists_extension hA g fun d b hb hbA x hx₀ hx₁ hx₂ => by
    have hb₁ : b.1 ∉ (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).obj _ :=
      fun h => hbA (.inr ⟨h, Set.mem_univ _⟩)
    have hb₂ : b.2 ∉ (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).obj _ :=
      fun h => hbA (.inl ⟨Set.mem_univ _, h⟩)
    rw [mem_boundary_iff_notMem_range] at hb₁ hb₂
    push Not at hb₁ hb₂
    have hlast₁ : stdSimplex.asOrderHom b.1 (Fin.last (d + 1)) = 1 := by
      obtain ⟨j, hj⟩ := hb₁ 1
      exact le_antisymm (Fin.le_last _)
        (hj.ge.trans ((stdSimplex.asOrderHom b.1).monotone (Fin.le_last j)))
    have hlast₂ : stdSimplex.asOrderHom b.2 (Fin.last (d + 1)) = Fin.last n := by
      obtain ⟨j, hj⟩ := hb₂ (Fin.last n)
      exact le_antisymm (Fin.le_last _)
        (hj.ge.trans ((stdSimplex.asOrderHom b.2).monotone (Fin.le_last j)))
    have hb' : ∀ l, stdSimplex.asOrderHom x.1.2.1 l = 1 := fun l => by
      rw [hx₂]; exact hlast₁
    have hc' : ∀ l, stdSimplex.asOrderHom x.1.2.2 l = Fin.last n := fun l => by
      rw [hx₂]; exact hlast₂
    have hmem : x.1 ∈ P₁.obj (op ⦋1⦌) := by
      refine .inl ⟨Set.mem_univ _, fun hsurj => ?_⟩
      obtain ⟨l, hl⟩ := hsurj 0
      exact absurd (hl.symm.trans (hb' l)) (by decide)
    obtain ⟨I⟩ := hV (stdSimplex.obj₀Equiv.symm (Fin.last n))
    refine ⟨I.ofEq ?_⟩
    refine Eq.trans ?_ (hg₁ _ x.1 x.2 hmem).symm
    refine congrArg (V.app (op ⦋1⦌)) (Prod.ext ?_ (SSet.stdSimplex.ext _ _ fun l => (hc' l).symm))
    refine (Equiv.apply_symm_apply SSet.yonedaEquiv e).symm.trans
      (congrArg ((SSet.yonedaEquiv.symm e).app (op ⦋1⦌)) (SSet.stdSimplex.ext _ _ fun l => ?_))
    refine Eq.trans ?_ (if_pos (hb' l)).symm
    fin_cases l
    exacts [hx₀.symm, hx₁.symm]
  refine ⟨(α_ _ _ _).hom ≫ φ, ?_, ?_⟩
  · ext m ⟨⟨a, b⟩, c⟩
    have hmem : ((a, b, c.1) : (Δ[1] ⊗ (Δ[1] ⊗ Δ[n]) : SSet.{u}).obj m) ∈
        (Subcomplex.unionProd Λ[1, 1] A).obj m :=
      .inl ⟨Set.mem_univ _, .inl ⟨Set.mem_univ _, c.2⟩⟩
    exact (congrArg (fun k => k.app m ⟨(a, b, c.1), hmem⟩) hφ).trans
      (hg₂ m _ hmem c.2)
  · ext m ⟨⟨⟨a, b⟩, hab⟩, c⟩
    have hmem : ((a, b, c) : (Δ[1] ⊗ (Δ[1] ⊗ Δ[n]) : SSet.{u}).obj m) ∈
        (Subcomplex.unionProd Λ[1, 1] A).obj m := by
      rcases hab with h | h
      · exact .inl ⟨Set.mem_univ _, .inr ⟨h.2, Set.mem_univ _⟩⟩
      · exact .inr ⟨h.1, Set.mem_univ _⟩
    exact (congrArg (fun k => k.app m ⟨(a, b, c), hmem⟩) hφ).trans
      (hg₁ m _ hmem hab)

/-- The family of simplicial sets constant on an index type. -/
abbrev discrete (ι : Type u) : SSet.{u} :=
  (Functor.const SimplexCategoryᵒᵖ).obj ι

/-- The maps of the corners of a family of edges. -/
def attachMaps {ι : Type u} (e : ι → X _⦋1⦌) : discrete ι ⊗ (corner.{u} : SSet.{u}) ⟶ X where
  app m := ↾fun x => (attachMap (e x.1)).app m x.2
  naturality _ _ θ := ConcreteCategory.hom_ext _ _ fun x =>
    NatTrans.naturality_apply (attachMap (e x.1)) θ x.2

/-- Gluing squares to a family of edges has the lifting property over the maps that invert the
edges. -/
theorem liftsInverting_attach {ι : Type u} (e : ι → X _⦋1⦌) {X' : SSet.{u}} {j : X ⟶ X'}
    {sq : discrete ι ⊗ (Δ[1] ⊗ Δ[1]) ⟶ X'}
    (h : IsPushout (attachMaps e) (discrete ι ◁ corner.ι) j sq) :
    LiftsInverting (fun a => ∃ t, e t = a) j := by
  intro E _ n u v huv hv
  have hw : (X ◁ ∂Δ[n].ι) ≫ uncurry v = (j ▷ _) ≫ uncurry u := by
    rw [← uncurry_natural_left, ← huv, uncurry_pre_app]
  let single : ∀ (K : SSet.{u}), ι → (K ⟶ discrete ι ⊗ K) := fun K t =>
    lift { app := fun _ => ↾fun _ => t } (𝟙 K)
  have hψ : ∀ t : ι, ∃ ψ : (Δ[1] ⊗ Δ[1]) ⊗ Δ[n] ⟶ E,
      ((Δ[1] ⊗ Δ[1]) ◁ ∂Δ[n].ι) ≫ ψ = ((single _ t ≫ sq) ▷ _) ≫ uncurry u ∧
        (corner.ι ▷ _) ≫ ψ = (attachMap (e t) ▷ _) ≫ uncurry v := fun t => by
    refine exists_square_extension (e t) (uncurry v) _ ?_ fun k => ?_
    · ext m ⟨c, d⟩
      refine (congrArg (fun z => (uncurry u).app m (z, d))
        (congrArg (fun φ => φ.app m (t, c)) h.w).symm).trans ?_
      exact (congrArg (fun φ => φ.app m ((attachMap (e t)).app m c, d)) hw).symm
    · have he : lift (𝟙 X) (const k) ≫ uncurry v = homOfVertex (v.app _ k) := by
        rw [homOfVertex, uncurry_eq, uncurry_eq, lift_whiskerLeft_assoc, lift_whiskerLeft_assoc,
          const_comp, SSet.yonedaEquiv_symm_zero, comp_const]
      rw [he]
      exact hv k (e t) ⟨t, rfl⟩
  choose ψ hψu hψv using hψ
  let Ψ : (discrete ι ⊗ (Δ[1] ⊗ Δ[1])) ⊗ Δ[n] ⟶ E :=
    { app := fun m => ↾fun x => (ψ x.1.1).app m (x.1.2, x.2)
      naturality := fun m m' θ => ConcreteCategory.hom_ext _ _ fun x =>
        NatTrans.naturality_apply (ψ x.1.1) θ
          ((x.1.2, x.2) : ((Δ[1] ⊗ Δ[1]) ⊗ Δ[n] : SSet.{u}).obj m) }
  let T := h.desc (curry ((β_ _ _).hom ≫ uncurry v)) (curry ((β_ _ _).hom ≫ Ψ)) (by
    rw [← curry_natural_left, ← curry_natural_left,
      CategoryTheory.BraidedCategory.braiding_naturality_right_assoc,
      CategoryTheory.BraidedCategory.braiding_naturality_right_assoc]
    congr 2
    ext m ⟨⟨t, c⟩, d⟩
    exact (congrArg (fun φ => φ.app m (c, d)) (hψv t)).symm)
  have h₁ : (j ▷ _) ≫ (β_ X' Δ[n]).hom ≫ uncurry T = uncurry v := by
    rw [CategoryTheory.BraidedCategory.braiding_naturality_left_assoc, ← uncurry_natural_left,
      h.inl_desc, uncurry_curry, SymmetricCategory.symmetry_assoc]
  have h₂ : (sq ▷ _) ≫ (β_ X' Δ[n]).hom ≫ uncurry T = Ψ := by
    rw [CategoryTheory.BraidedCategory.braiding_naturality_left_assoc, ← uncurry_natural_left,
      h.inr_desc, uncurry_curry, SymmetricCategory.symmetry_assoc]
  refine ⟨curry ((β_ X' Δ[n]).hom ≫ uncurry T), ?_, by rw [curry_pre_app, h₁, curry_uncurry]⟩
  apply uncurry_injective
  rw [uncurry_natural_left, uncurry_curry]
  refine (cancel_epi (β_ X' (∂Δ[n] : SSet.{u})).inv).1 (curry_injective ?_)
  refine h.hom_ext ?_ ?_
  · rw [← curry_natural_left, ← curry_natural_left,
      CategoryTheory.BraidedCategory.braiding_inv_naturality_right_assoc,
      CategoryTheory.BraidedCategory.braiding_inv_naturality_right_assoc,
      ← whisker_exchange_assoc, h₁, hw]
  · rw [← curry_natural_left, ← curry_natural_left,
      CategoryTheory.BraidedCategory.braiding_inv_naturality_right_assoc,
      CategoryTheory.BraidedCategory.braiding_inv_naturality_right_assoc,
      ← whisker_exchange_assoc, h₂]
    congr 1
    congr 1
    ext m ⟨⟨t, c⟩, d⟩
    exact congrArg (fun φ => φ.app m (c, d)) (hψu t)

/-- Gluing squares to the edges of a class has the lifting property, and any map into a
quasicategory that inverts the edges inverts the new sides. -/
theorem exists_attach (T : X _⦋1⦌ → Prop) :
    ∃ (X' : SSet.{u}) (j : X ⟶ X') (sq : ∀ e, T e → (Δ[1] ⊗ Δ[1] ⟶ X')),
      (∀ e he, corner.ι ≫ sq e he = attachMap e ≫ j) ∧ LiftsInverting T j := by
  let e : {e : X _⦋1⦌ // T e} → X _⦋1⦌ := Subtype.val
  let top := attachMaps e
  let left := discrete {e : X _⦋1⦌ // T e} ◁ (corner.{u}).ι
  have h := IsPushout.of_hasPushout top left
  refine ⟨pushout top left, pushout.inl top left,
    fun a ha => lift { app := fun _ => ↾fun _ => (⟨a, ha⟩ : {e : X _⦋1⦌ // T e}) } (𝟙 _) ≫
      pushout.inr top left,
    fun a ha => ?_, fun E _ n u v huv hv => liftsInverting_attach e h E n u v huv
      fun k a ⟨t, ht⟩ => hv k a (ht ▸ t.2)⟩
  ext m c
  exact (congrArg (fun φ => φ.app m ((⟨a, ha⟩ : {e : X _⦋1⦌ // T e}), c)) h.w).symm

/-! ### The sides of a square -/

/-- A vertex of the square. -/
abbrev sqVertex (a b : Fin 2) : (Δ[1] ⊗ Δ[1] : SSet.{u}) _⦋0⦌ :=
  (SSet.stdSimplex.obj₀Equiv.symm a, SSet.stdSimplex.obj₀Equiv.symm b)

/-- An edge of the square. -/
def sqEdge {a b a' b' : Fin 2} (ha : a ≤ a') (hb : b ≤ b') :
    Edge (sqVertex.{u} a b) (sqVertex a' b') :=
  Edge.mk (SSet.stdSimplex.edge 1 a a' ha, SSet.stdSimplex.edge 1 b b' hb)
    (Prod.ext (SSet.stdSimplex.ext _ _ fun l => by fin_cases l; rfl)
      (SSet.stdSimplex.ext _ _ fun l => by fin_cases l; rfl))
    (Prod.ext (SSet.stdSimplex.ext _ _ fun l => by fin_cases l; rfl)
      (SSet.stdSimplex.ext _ _ fun l => by fin_cases l; rfl))

/-- A triangle of the square. -/
def sqTriangle {a b a' b' a'' b'' : Fin 2} (ha : a ≤ a') (ha' : a' ≤ a'') (hb : b ≤ b')
    (hb' : b' ≤ b'') :
    Edge.CompStruct (sqEdge.{u} ha hb) (sqEdge ha' hb') (sqEdge (ha.trans ha') (hb.trans hb')) :=
  Edge.CompStruct.mk
    (SSet.stdSimplex.triangle a a' a'' ha ha', SSet.stdSimplex.triangle b b' b'' hb hb')
    (Prod.ext (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl)
      (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl))
    (Prod.ext (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl)
      (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl))
    (Prod.ext (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl)
      (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl))

/-- The side of the square that is not in the corner, in an arbitrary square of a
quasicategory: if the other three sides are invertible, so is it. -/
theorem isInvertibleEdge_newSide [Quasicategory E] (H : Δ[1] ⊗ Δ[1] ⟶ E)
    (h₀ : E.IsInvertibleEdge ((sqEdge zero_le_one (le_refl 0)).map H).edge)
    (h₁ : E.IsInvertibleEdge ((sqEdge (le_refl 1) zero_le_one).map H).edge)
    (h₂ : E.IsInvertibleEdge ((sqEdge zero_le_one (le_refl 1)).map H).edge) :
    E.IsInvertibleEdge ((sqEdge (le_refl 0) zero_le_one).map H).edge := by
  rw [isInvertibleEdge_iff_isIso_homMk] at h₀ h₁ h₂ ⊢
  have e₁ := Truncated.HomotopyCategory.homMk_comp_homMk
    ((sqTriangle (le_refl (0 : Fin 2)) zero_le_one zero_le_one (le_refl 1)).map H).toTruncated
  have e₂ := Truncated.HomotopyCategory.homMk_comp_homMk
    ((sqTriangle (zero_le_one (α := Fin 2)) (le_refl 1) (le_refl 0) zero_le_one).map H).toTruncated
  exact IsIso.of_isIso_fac_right (h := _) (f := _)
    (hh := inferInstanceAs (IsIso (_ ≫ _))) (e₁.trans e₂.symm)

/-- In a quasicategory, if an edge `l` can be composed with an edge `f` to an invertible edge and
some `l'` with `l` likewise, then `f` is invertible. -/
theorem isInvertibleEdge_of_two_squares [Quasicategory E] (H H' : Δ[1] ⊗ Δ[1] ⟶ E)
    (hH₀ : E.IsInvertibleEdge ((sqEdge zero_le_one (le_refl 0)).map H).edge)
    (hH₁ : E.IsInvertibleEdge ((sqEdge (le_refl 1) zero_le_one).map H).edge)
    (hH₀' : E.IsInvertibleEdge ((sqEdge zero_le_one (le_refl 0)).map H').edge)
    (hH₁' : E.IsInvertibleEdge ((sqEdge (le_refl 1) zero_le_one).map H').edge)
    (h : ((sqEdge zero_le_one (le_refl 1)).map H').edge =
      ((sqEdge (le_refl 0) zero_le_one).map H).edge) :
    E.IsInvertibleEdge ((sqEdge zero_le_one (le_refl 1)).map H).edge := by
  rw [isInvertibleEdge_iff_isIso_homMk] at hH₀ hH₁ hH₀' hH₁' ⊢
  have mk := fun (H : Δ[1] ⊗ Δ[1] ⟶ E) =>
    (Truncated.HomotopyCategory.homMk_comp_homMk ((sqTriangle (le_refl (0 : Fin 2)) zero_le_one
        zero_le_one (le_refl 1)).map H).toTruncated).trans
      (Truncated.HomotopyCategory.homMk_comp_homMk ((sqTriangle (zero_le_one (α := Fin 2))
        (le_refl 1) (le_refl 0) zero_le_one).map H).toTruncated).symm
  set l := Truncated.HomotopyCategory.homMk
    (((sqEdge.{u} (le_refl (0 : Fin 2)) zero_le_one).map H).toTruncated)
  have hl : IsIso l := by
    have hs : IsIso (l ≫ Truncated.HomotopyCategory.homMk
        ((sqEdge.{u} zero_le_one (le_refl (1 : Fin 2))).map H).toTruncated) := by
      rw [mk H]; infer_instance
    have hs' : IsIso (Truncated.HomotopyCategory.homMk
          ((sqEdge.{u} (le_refl (0 : Fin 2)) zero_le_one).map H').toTruncated ≫
        Truncated.HomotopyCategory.homMk
          ((sqEdge.{u} zero_le_one (le_refl (1 : Fin 2))).map H').toTruncated) := by
      rw [mk H']; infer_instance
    have hmono : IsSplitMono l := ⟨⟨⟨Truncated.HomotopyCategory.homMk
        ((sqEdge.{u} zero_le_one (le_refl (1 : Fin 2))).map H).toTruncated ≫ @inv _ _ _ _ _ hs,
      (Category.assoc _ _ _).symm.trans (@IsIso.hom_inv_id _ _ _ _ _ hs)⟩⟩⟩
    have hepi : Epi (Truncated.HomotopyCategory.homMk
        ((sqEdge.{u} zero_le_one (le_refl (1 : Fin 2))).map H').toTruncated) :=
      epi_of_epi (Truncated.HomotopyCategory.homMk
        ((sqEdge.{u} (le_refl (0 : Fin 2)) zero_le_one).map H').toTruncated) _
    have hx₀ := ((sqEdge.{u} zero_le_one (le_refl (1 : Fin 2))).map H').src_eq.symm.trans
      ((congrArg _ h).trans ((sqEdge.{u} (le_refl (0 : Fin 2)) zero_le_one).map H).src_eq)
    have hx₁ := ((sqEdge.{u} zero_le_one (le_refl (1 : Fin 2))).map H').tgt_eq.symm.trans
      ((congrArg _ h).trans ((sqEdge.{u} (le_refl (0 : Fin 2)) zero_le_one).map H).tgt_eq)
    have e := InfinityCat.TwoCells.eqToHom_homMk_eqToHom
      ((sqEdge.{u} zero_le_one (le_refl (1 : Fin 2))).map H').toTruncated
      ((sqEdge.{u} (le_refl (0 : Fin 2)) zero_le_one).map H).toTruncated h
      (congrArg (Truncated.HomotopyCategory.mk (V := (truncation 2).obj E)) hx₀.symm)
      (congrArg (Truncated.HomotopyCategory.mk (V := (truncation 2).obj E)) hx₁)
    have : Epi l := by
      show Epi (Truncated.HomotopyCategory.homMk _)
      rw [← e]
      infer_instance
    exact isIso_of_epi_of_isSplitMono l
  exact IsIso.of_isIso_fac_left (hh := inferInstanceAs (IsIso (_ ≫ _))) (mk H)

/-- The three sides of the square that lie in the corner. -/
theorem side_mem_corner :
    (sqEdge.{u} zero_le_one (le_refl (0 : Fin 2))).edge ∈ corner.obj (op ⦋1⦌) ∧
      (sqEdge.{u} (le_refl (1 : Fin 2)) zero_le_one).edge ∈ corner.obj (op ⦋1⦌) ∧
      (sqEdge.{u} zero_le_one (le_refl (1 : Fin 2))).edge ∈ corner.obj (op ⦋1⦌) := by
  refine ⟨.inl ⟨Set.mem_univ _, fun h => ?_⟩, .inr ⟨?_, Set.mem_univ _⟩,
    .inl ⟨Set.mem_univ _, fun h => ?_⟩⟩
  · obtain ⟨l, hl⟩ := h 1
    fin_cases l <;> exact absurd hl (by decide)
  · refine (mem_horn_iff _ _).2 fun h => ?_
    obtain ⟨l, hl⟩ | h0 := h.symm ▸ Set.mem_univ (0 : Fin 2)
    · fin_cases l <;> exact absurd hl (by decide)
    · exact absurd h0 (by decide)
  · obtain ⟨l, hl⟩ := h 0
    fin_cases l <;> exact absurd hl (by decide)

/-- A degenerate edge is invertible. -/
theorem isInvertibleEdge_degenerate (e : X _⦋1⦌) (v : Fin 2) :
    X.IsInvertibleEdge (X.map (SimplexCategory.const ⦋1⦌ ⦋1⦌ v).op e) := by
  refine ⟨(Edge.InvStruct.invStructId (X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ v).op e)).ofEq ?_⟩
  rw [Edge.id_edge, SimplicialObject.σ, ← CategoryTheory.Functor.map_comp_apply, ← op_comp,
    show SimplexCategory.σ (0 : Fin 1) ≫ SimplexCategory.const ⦋0⦌ ⦋1⦌ v =
      SimplexCategory.const ⦋1⦌ ⦋1⦌ v from by ext; rfl]
  rfl

/-- In a square glued to an edge, the side over the vertex `1` is the edge and the other two
sides in the corner are invertible. -/
theorem sides_attach {e : X _⦋1⦌} {j : X ⟶ Y} {sq : Δ[1] ⊗ Δ[1] ⟶ Y}
    (h : corner.ι ≫ sq = attachMap e ≫ j) :
    Y.IsInvertibleEdge ((sqEdge zero_le_one (le_refl 0)).map sq).edge ∧
      Y.IsInvertibleEdge ((sqEdge (le_refl 1) zero_le_one).map sq).edge ∧
      ((sqEdge zero_le_one (le_refl 1)).map sq).edge = j.app _ e := by
  obtain ⟨h₀, h₁, h₂⟩ := side_mem_corner.{u}
  have key : ∀ x : (corner.{u} : SSet.{u}) _⦋1⦌, sq.app _ x.1 = j.app _
      ((SSet.yonedaEquiv.symm e).app _ (cornerMap.app _ x)) := fun x =>
    ConcreteCategory.congr_hom (NatTrans.congr_app h _) x
  have hdeg : ∀ x : (corner.{u} : SSet.{u}) _⦋1⦌,
      (∀ l, stdSimplex.asOrderHom (cornerMap.app _ x) l = 1) →
        Y.IsInvertibleEdge (sq.app _ x.1) := fun x hx => by
    rw [key]
    refine isInvertibleEdge_app j ?_
    have : (SSet.yonedaEquiv.symm e).app _ (cornerMap.app _ x) =
        X.map (SimplexCategory.const ⦋1⦌ ⦋1⦌ 1).op e := by
      rw [show cornerMap.app _ x = (Δ[1] : SSet.{u}).map (SimplexCategory.const ⦋1⦌ ⦋1⦌ 1).op
          (SSet.yonedaEquiv (𝟙 Δ[1])) from SSet.stdSimplex.ext _ _ fun l => hx l,
        NatTrans.naturality_apply]
      exact congrArg _ (Equiv.apply_symm_apply SSet.yonedaEquiv e)
    rw [this]
    exact isInvertibleEdge_degenerate e 1
  refine ⟨hdeg ⟨_, h₀⟩ fun l => if_neg ?_, hdeg ⟨_, h₁⟩ fun l => ?_, ?_⟩
  · fin_cases l <;> exact fun h => absurd (show (0 : Fin 2) = 1 from h) (by decide)
  · change (if _ then _ else (1 : Fin 2)) = 1
    split_ifs
    · fin_cases l <;> rfl
    · rfl
  · refine (key ⟨_, h₂⟩).trans (congrArg _ ?_)
    refine (congrArg ((SSet.yonedaEquiv.symm e).app _)
      (show _ = SSet.yonedaEquiv (𝟙 Δ[1]) from SSet.stdSimplex.ext _ _ fun l => ?_)).trans
        (Equiv.apply_symm_apply SSet.yonedaEquiv e)
    refine (if_pos ?_).trans ?_
    · fin_cases l <;> rfl
    · fin_cases l <;> rfl

/-- A map into a quasicategory that inverts an edge inverts the new side of a square glued to
it. -/
theorem isInvertibleEdge_newSide_attach [Quasicategory E] {e : X _⦋1⦌} {j : X ⟶ Y}
    {sq : Δ[1] ⊗ Δ[1] ⟶ Y} (h : corner.ι ≫ sq = attachMap e ≫ j) (G : Y ⟶ E)
    (hG : E.IsInvertibleEdge ((j ≫ G).app _ e)) :
    E.IsInvertibleEdge (G.app _ ((sqEdge (le_refl 0) zero_le_one).map sq).edge) := by
  obtain ⟨s₀, s₁, s₂⟩ := sides_attach h
  refine isInvertibleEdge_newSide (sq ≫ G) (isInvertibleEdge_app G s₀)
    (isInvertibleEdge_app G s₁) ?_
  have hG' : E.IsInvertibleEdge (G.app _ ((sqEdge zero_le_one (le_refl 1)).map sq).edge) := by
    rw [s₂]; exact hG
  exact hG'

/-- Every simplicial set maps to a quasicategory that inverts a given class of edges, by a map
with the lifting property over the maps that invert the class. -/
theorem exists_liftsInverting (S : X _⦋1⦌ → Prop) :
    ∃ (L : SSet.{u}) (i : X ⟶ L), Quasicategory L ∧ InvertsEdges S i ∧ LiftsInverting S i := by
  obtain ⟨X₁, j₁, sq₁, h₁, hl₁⟩ := exists_attach S
  obtain ⟨X₂, j₂, sq₂, h₂, hl₂⟩ := exists_attach (X := X₁)
    (fun e' => ∃ e he, ((sqEdge (le_refl 0) zero_le_one).map (sq₁ e he)).edge = e')
  let fd := MorphismProperty.factorizationData innerHornInclusions.{u}.rlp.llp
    innerHornInclusions.{u}.rlp (terminal.from X₂)
  have hq : Quasicategory fd.Z :=
    (quasicategory_iff_of_isTerminal fd.p terminalIsTerminal).2 ⟨fd.hp⟩
  refine ⟨fd.Z, j₁ ≫ j₂ ≫ fd.i, hq, fun e he => ?_, hl₁.comp (hl₂.comp
    (liftsInverting_of_innerAnodyne (fun _ => False) fd.i fd.hi) fun _ _ _ _ _ h => h.elim) ?_⟩
  · obtain ⟨s₀, s₁, s₂⟩ := sides_attach (h₁ e he)
    obtain ⟨t₀, t₁, t₂⟩ := sides_attach (h₂ _ ⟨e, he, rfl⟩)
    have := isInvertibleEdge_of_two_squares (sq₁ e he ≫ j₂ ≫ fd.i) (sq₂ _ ⟨e, he, rfl⟩ ≫ fd.i)
      (isInvertibleEdge_app (j₂ ≫ fd.i) s₀) (isInvertibleEdge_app (j₂ ≫ fd.i) s₁)
      (isInvertibleEdge_app fd.i t₀) (isInvertibleEdge_app fd.i t₁) (congrArg (fd.i.app _) t₂)
    have e' := congrArg ((j₂ ≫ fd.i).app _) s₂
    exact e' ▸ this
  · rintro E _ G hG _ ⟨e, he, rfl⟩
    exact isInvertibleEdge_newSide_attach (h₁ e he) G (hG e he)

/-! ### From the lifting property to localizations -/

/-- The edge of a product of two edges. -/
def pairEdge {A B : SSet.{u}} {a a' : A _⦋0⦌} {b b' : B _⦋0⦌} (p : Edge a a') (q : Edge b b') :
    Edge (X := A ⊗ B) (a, b) (a', b') :=
  Edge.mk (X := A ⊗ B) (x₀ := (a, b)) (x₁ := (a', b')) (p.edge, q.edge)
    (Prod.ext p.src_eq q.src_eq) (Prod.ext p.tgt_eq q.tgt_eq)

/-- The triangle of a product of two triangles. -/
def pairCompStruct {A B : SSet.{u}} {a a' a'' : A _⦋0⦌} {b b' b'' : B _⦋0⦌} {p : Edge a a'}
    {p' : Edge a' a''} {p'' : Edge a a''} {q : Edge b b'} {q' : Edge b' b''} {q'' : Edge b b''}
    (c : Edge.CompStruct p p' p'') (d : Edge.CompStruct q q' q'') :
    Edge.CompStruct (pairEdge p q) (pairEdge p' q') (pairEdge p'' q'') :=
  Edge.CompStruct.mk (X := A ⊗ B) (c.simplex, d.simplex)
    (Prod.ext c.d₂ d.d₂) (Prod.ext c.d₀ d.d₀) (Prod.ext c.d₁ d.d₁)

/-- A product of two edges is composed in both orders: the square commutes. -/
theorem homMk_square {A B : SSet.{u}} [Quasicategory E] (F : A ⊗ B ⟶ E) {a a' : A _⦋0⦌}
    {b b' : B _⦋0⦌} (p : Edge a a') (q : Edge b b') :
    Truncated.HomotopyCategory.homMk ((pairEdge p (Edge.id b)).map F).toTruncated ≫
        Truncated.HomotopyCategory.homMk ((pairEdge (Edge.id a') q).map F).toTruncated =
      Truncated.HomotopyCategory.homMk ((pairEdge (Edge.id a) q).map F).toTruncated ≫
        Truncated.HomotopyCategory.homMk ((pairEdge p (Edge.id b')).map F).toTruncated :=
  (Truncated.HomotopyCategory.homMk_comp_homMk ((pairCompStruct (Edge.CompStruct.compId p)
      (Edge.CompStruct.idComp q)).map F).toTruncated).trans
    (Truncated.HomotopyCategory.homMk_comp_homMk ((pairCompStruct (Edge.CompStruct.idComp p)
      (Edge.CompStruct.compId q)).map F).toTruncated).symm

/-- Isomorphic objects of the homotopy category of maps invert the same edges. -/
theorem invertsEdges_of_iso [Quasicategory E] {S : X _⦋1⦌ → Prop}
    {G G' : ((ihom X).obj E) _⦋0⦌}
    (m : Truncated.HomotopyCategory.mk (V := (truncation 2).obj ((ihom X).obj E)) G ≅
      Truncated.HomotopyCategory.mk G')
    (hG : InvertsEdges S (homOfVertex G)) : InvertsEdges S (homOfVertex G') := by
  intro s hs
  obtain ⟨ε, hε⟩ := TwoCells.exists_homMk_eq m.hom
  have hεinv : ((ihom X).obj E).IsInvertibleEdge ε.edge := by
    rw [isInvertibleEdge_iff_isIso_homMk, hε]
    infer_instance
  let ev : X ⊗ (ihom X).obj E ⟶ E := (ihom.ev X).app E
  have hval : ∀ H : ((ihom X).obj E) _⦋0⦌,
      ev.app _ (s, (Edge.id H).edge) = (homOfVertex H).app _ s := fun H => by
    rw [homOfVertex, uncurry_eq, lift_whiskerLeft_assoc, SSet.yonedaEquiv_symm_zero, comp_const]
    change ev.app (op ⦋1⦌) (s, ((ihom X).obj E).map (SimplexCategory.σ (0 : Fin 1)).op H) =
      ev.app (op ⦋1⦌) (s, ((ihom X).obj E).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op H)
    rw [Subsingleton.elim (SimplexCategory.σ (0 : Fin 1)) (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)]
  have hcomp : ∀ x : X _⦋0⦌, E.IsInvertibleEdge (ev.app _ ((Edge.id x).edge, ε.edge)) := fun x => by
    refine isInvertibleEdge_app ev ?_
    obtain ⟨I⟩ := hεinv
    let I' : ε.InvStruct := I.ofEq rfl
    exact ⟨Edge.InvStruct.ofEq
      (hom := pairEdge (Edge.id x) ε)
      { inv := pairEdge (Edge.id x) I'.inv
        homInvId := Edge.CompStruct.ofEq (pairCompStruct (Edge.CompStruct.idCompId x) I'.homInvId)
          rfl rfl rfl
        invHomId := Edge.CompStruct.ofEq (pairCompStruct (Edge.CompStruct.idCompId x) I'.invHomId)
          rfl rfl rfl } rfl⟩
  let p : Edge (X.δ 1 s) (X.δ 0 s) := Edge.mk' s
  have h₁ : IsIso (Truncated.HomotopyCategory.homMk
      ((pairEdge p (Edge.id G)).map ev).toTruncated) := by
    refine (isInvertibleEdge_iff_isIso_homMk _).1 ?_
    change E.IsInvertibleEdge (ev.app _ (s, (Edge.id G).edge))
    rw [hval]
    exact hG s hs
  have h₂ : ∀ x : X _⦋0⦌, IsIso (Truncated.HomotopyCategory.homMk
      ((pairEdge (Edge.id x) ε).map ev).toTruncated) := fun x =>
    (isInvertibleEdge_iff_isIso_homMk _).1 (hcomp x)
  have hsq := homMk_square ev p ε
  have := h₂ (X.δ 1 s)
  have h₃ := IsIso.of_isIso_fac_left (hh := @IsIso.comp_isIso _ _ _ _ _ _ _ h₁ (h₂ _)) hsq.symm
  rw [← hval]
  exact (isInvertibleEdge_iff_isIso_homMk ((pairEdge p (Edge.id G')).map ev)).2 h₃

/-- A map into a quasicategory that inverts `S` and has the lifting property over the maps that
invert `S` is a localization at `S`. -/
theorem isLocalizationAt_of_liftsInverting {S : X _⦋1⦌ → Prop} {L : SSet.{u}} [Quasicategory L]
    (i : X ⟶ L) (hS : InvertsEdges S i) (hi : LiftsInverting S i) : IsLocalizationAt S i := by
  refine ⟨hS, fun E hE => ?_⟩
  let P := (pre i).app E
  have himage : ∀ w : ((ihom L).obj E) _⦋0⦌, InvertsEdges S (homOfVertex (P.app _ w)) :=
    fun w e he => by
      rw [homOfVertex_pre_app_vertex]
      exact isInvertibleEdge_app (homOfVertex w) (hS e he)
  have hmem : ∀ {n : ℕ} (v : Δ[n] ⟶ (ihom X).obj E) (u : (∂Δ[n] : SSet.{u}) ⟶ (ihom L).obj E),
      u ≫ P = ∂Δ[n].ι ≫ v → ∀ k, (∃ z, ∂Δ[n].ι.app _ z = k) →
        InvertsEdges S (homOfVertex (v.app _ k)) := by
    rintro n v u huv _ ⟨z, rfl⟩
    have := (ConcreteCategory.congr_hom (NatTrans.congr_app huv (op ⦋0⦌)) z)
    exact this ▸ himage _
  have hall : ∀ {n : ℕ}, 0 < n → ∀ k : (Δ[n] : SSet.{u}) _⦋0⦌, ∃ z, ∂Δ[n].ι.app _ z = k :=
    fun hn k => (boundary_ι_app_bijective hn).2 k
  let F := (hoFunctor.map P).toFunctor
  refine ⟨⟨fun {a b} m => ?_⟩, ⟨fun {a b} m m' hm => ?_⟩, fun G => ⟨?_, fun hG => ?_⟩⟩
  · obtain ⟨w, rfl⟩ := exists_hoFunctor_obj_eq _ a
    obtain ⟨w', rfl⟩ := exists_hoFunctor_obj_eq _ b
    obtain ⟨e, he⟩ := TwoCells.exists_homMk_eq (x := P.app _ w) (y := P.app _ w') m
    obtain ⟨σ, hσ₀, hσ₁⟩ := exists_boundary_one w w'
    have huv : σ ≫ P = ∂Δ[1].ι ≫ SSet.yonedaEquiv.symm e.edge := by
      refine ((boundary_ι_comp_eq_iff _ _).2 fun j => ?_).symm
      rw [Equiv.apply_symm_apply, yonedaEquiv_zero, NatTrans.comp_app, ConcreteCategory.comp_apply,
        NatTrans.comp_app, ConcreteCategory.comp_apply, boundary_ι_app_vertex]
      fin_cases j
      · exact e.tgt_eq.trans (congrArg (P.app _) hσ₁.symm)
      · exact e.src_eq.trans (congrArg (P.app _) hσ₀.symm)
    obtain ⟨τ, hτ, hτv⟩ := hi E 1 σ _ huv fun k => hmem _ σ huv k (hall one_pos k)
    have hf := (boundary_ι_comp_eq_iff σ τ).1 hτ
    have h0 : ((ihom L).obj E).δ 1 (SSet.yonedaEquiv τ) = w := by
      rw [hf 1, yonedaEquiv_zero, NatTrans.comp_app, ConcreteCategory.comp_apply,
        boundary_ι_app_vertex]
      exact hσ₀
    have h1 : ((ihom L).obj E).δ 0 (SSet.yonedaEquiv τ) = w' := by
      rw [hf 0, yonedaEquiv_zero, NatTrans.comp_app, ConcreteCategory.comp_apply,
        boundary_ι_app_vertex]
      exact hσ₁
    refine ⟨Truncated.HomotopyCategory.homMk (Edge.mk (SSet.yonedaEquiv τ) h0 h1).toTruncated, ?_⟩
    refine Eq.trans ?_ he
    refine congrArg Truncated.HomotopyCategory.homMk (Truncated.Edge.ext ?_)
    exact (SSet.yonedaEquiv_comp τ P).symm.trans
      ((congrArg SSet.yonedaEquiv hτv).trans (Equiv.apply_symm_apply _ _))
  · obtain ⟨w, rfl⟩ := exists_hoFunctor_obj_eq _ a
    obtain ⟨w', rfl⟩ := exists_hoFunctor_obj_eq _ b
    obtain ⟨e, rfl⟩ := TwoCells.exists_homMk_eq m
    obtain ⟨e', rfl⟩ := TwoCells.exists_homMk_eq m'
    obtain ⟨c⟩ := (TwoCells.nonempty_compStruct_iff (Edge.id (P.app _ w)) (e.map P) (e'.map P)).2
      ((congrArg (· ≫ _) (Truncated.HomotopyCategory.homMk_id _)).trans
        ((Category.id_comp _).trans hm))
    obtain ⟨σ, hσ⟩ := boundary.exists_desc (n := 0)
      ![SSet.yonedaEquiv.symm e.edge, SSet.yonedaEquiv.symm e'.edge,
        SSet.yonedaEquiv.symm (Edge.id w).edge] (by
      intro j k hjk
      apply SSet.yonedaEquiv.injective
      rw [yonedaEquiv_δ_comp, yonedaEquiv_δ_comp]
      fin_cases j <;> fin_cases k <;> simp [e.src_eq, e.tgt_eq, e'.src_eq, e'.tgt_eq] at hjk ⊢
      exacts [(Edge.id w).tgt_eq.symm, (Edge.id w).src_eq.symm])
    have hface : ∀ j, SSet.yonedaEquiv (boundary.ι j ≫ σ) =
        (![e.edge, e'.edge, (Edge.id w).edge] : Fin 3 → ((ihom L).obj E) _⦋1⦌) j := fun j => by
      rw [hσ]
      fin_cases j <;> exact Equiv.apply_symm_apply _ _
    have huv : σ ≫ P = ∂Δ[2].ι ≫ SSet.yonedaEquiv.symm c.simplex := by
      refine ((boundary_ι_comp_eq_iff _ _).2 fun j => ?_).symm
      rw [Equiv.apply_symm_apply, ← Category.assoc, SSet.yonedaEquiv_comp, hface]
      fin_cases j
      exacts [c.d₀, c.d₁, c.d₂.trans (congrArg Edge.edge (Edge.map_id w P)).symm]
    obtain ⟨τ, hτ, -⟩ := hi E 2 σ _ huv fun k => hmem _ σ huv k (hall two_pos k)
    have hf := (boundary_ι_comp_eq_iff σ τ).1 hτ
    have h := (TwoCells.nonempty_compStruct_iff (Edge.id w) e e').1
      ⟨Edge.CompStruct.mk (SSet.yonedaEquiv τ) ((hf 2).trans (hface 2)) ((hf 0).trans (hface 0))
        ((hf 1).trans (hface 1))⟩
    exact ((congrArg (· ≫ _) (Truncated.HomotopyCategory.homMk_id _)).trans
      (Category.id_comp _)).symm.trans h
  · rintro ⟨Y', ⟨m⟩⟩
    obtain ⟨w, rfl⟩ := exists_hoFunctor_obj_eq _ Y'
    exact invertsEdges_of_iso m (himage w)
  · have hempty : IsEmpty ((∂Δ[0] : SSet.{u}) _⦋0⦌) := ⟨fun z => by
      exact z.2 fun i => ⟨0, Subsingleton.elim (α := Fin 1) _ _⟩⟩
    obtain ⟨u⟩ := nonempty_hom_of_isEmpty (X := (∂Δ[0] : SSet.{u})) ((ihom L).obj E)
    obtain ⟨τ, -, hτ⟩ := hi E 0 u (SSet.yonedaEquiv.symm G) (by ext) fun k => by
        have : (SSet.yonedaEquiv.symm G).app _ k = G := by
          rw [SSet.yonedaEquiv_symm_zero]
          exact const_app_vertex _ _
        rw [this]
        exact hG
    refine ⟨hoObj (SSet.yonedaEquiv τ), ⟨eqToIso ?_⟩⟩
    change hoObj (P.app _ (SSet.yonedaEquiv τ)) = hoObj G
    refine congrArg hoObj ?_
    exact (SSet.yonedaEquiv_comp τ P).symm.trans
      ((congrArg SSet.yonedaEquiv hτ).trans (Equiv.apply_symm_apply _ _))

end InfinityCat.LocalizationExistence

namespace InfinityCat

open LocalizationExistence in
/-- Localizations exist: for every simplicial set and every class of its edges there is a map to
a quasicategory that is a localization at the class. -/
theorem exists_isLocalizationAt {X : SSet.{u}} (S : X _⦋1⦌ → Prop) :
    ∃ (L : SSet.{u}) (i : X ⟶ L), Quasicategory L ∧ IsLocalizationAt S i := by
  obtain ⟨L, i, hL, hS, hi⟩ := exists_liftsInverting S
  exact ⟨L, i, hL, isLocalizationAt_of_liftsInverting i hS hi⟩

end InfinityCat
