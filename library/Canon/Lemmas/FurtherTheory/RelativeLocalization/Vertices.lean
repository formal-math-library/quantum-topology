import Canon.InfinityCat.RelativeLocalization
import Canon.Lemmas.FurtherTheory.NerveCodiscreteHom
import Canon.Lemmas.InfinityCat.CodiscreteNerveProduct
import Canon.Lemmas.InfinityCat.InnerFactorisation
import Canon.Lemmas.InfinityCat.RelativeLocalization.Strict

/-!
# The vertices of a relative localization

Gluing coherent isomorphisms and then inner horns adds no vertices and identifies none: the unit
of a relative localization is bijective on vertices. For injectivity the vertices are recorded in
the nerve of the codiscrete category on them, a quasicategory with every edge invertible.

## Main results

* `FurtherTheory.RelativeLocalization.bijective_unit_app_zero`.
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet

namespace FurtherTheory.RelativeLocalization

open InfinityCat

/-- The forward edge is surjective on vertices. -/
theorem surjective_forwardEdge_app_zero :
    Function.Surjective (forwardEdge.{u}.app (op ⦋0⦌)) := fun j => by
  obtain ⟨c, rfl⟩ : ∃ c, ComposableArrows.mk₀ c = j := ⟨j.obj 0, ComposableArrows.ext₀ rfl⟩
  induction c
  · exact ⟨stdSimplex.obj₀Equiv.symm 0, CategoryTheory.Functor.ext
      (fun l => by obtain rfl := Subsingleton.elim (α := Fin 1) l 0; rfl)
      fun _ _ _ => Subsingleton.elim (α := Unit) _ _⟩
  · exact ⟨stdSimplex.obj₀Equiv.symm 1, CategoryTheory.Functor.ext
      (fun l => by obtain rfl := Subsingleton.elim (α := Fin 1) l 0; rfl)
      fun _ _ _ => Subsingleton.elim (α := Unit) _ _⟩

variable {C S : SSet.{u}} (q : C ⟶ S) (W : Set (C _⦋1⦌))

/-- No vertex is added by gluing coherent isomorphisms. -/
theorem exists_vertex_withInverses (y : (withInverses q W) _⦋0⦌) :
    ∃ c : C _⦋0⦌, (pushout.inl (verticalEdges q W) (intervalsToIsos q W)).app _ c = y := by
  let j : C ⟶ withInverses q W := pushout.inl _ _
  let P : Set ((withInverses q W) _⦋0⦌) := Set.range (j.app (op ⦋0⦌))
  let b := fun e : VerticalEdge q W =>
    Sigma.ι (fun _ : VerticalEdge q W => (coherentIso.{u} : SSet.{u})) e ≫
      pushout.inr (verticalEdges q W) (intervalsToIsos q W)
  have hC : Subcomplex.range j ≤ InfinityCat.fullSubcomplex (withInverses q W) P := by
    rintro k _ ⟨a, rfl⟩ v
    exact ⟨C.map v.op a, NatTrans.naturality_apply j v.op a⟩
  have hJ : ∀ e, Subcomplex.range (b e) ≤ InfinityCat.fullSubcomplex (withInverses q W) P := by
    rintro e k _ ⟨a, rfl⟩ v
    obtain ⟨t, ht⟩ := surjective_forwardEdge_app_zero (coherentIso.{u}.map v.op a)
    refine ⟨(SSet.yonedaEquiv.symm e.1).app _ t, ?_⟩
    rw [← NatTrans.naturality_apply, ← ht]
    exact congrArg (fun φ => φ.app _ t) (verticalEdge_comp_inl q W e)
  let r : withInverses q W ⟶ (InfinityCat.fullSubcomplex (withInverses q W) P : SSet.{u}) :=
    pushout.desc (Subcomplex.lift j hC) (Sigma.desc fun e => Subcomplex.lift (b e) (hJ e))
      (by
        rw [← cancel_mono (InfinityCat.fullSubcomplex (withInverses q W) P).ι]
        refine Sigma.hom_ext _ _ fun e => ?_
        simp only [verticalEdges, intervalsToIsos, Category.assoc, Sigma.ι_desc_assoc,
          Limits.Sigma.ι_map_assoc, Subcomplex.lift_ι]
        refine (verticalEdge_comp_inl q W e).trans ?_
        refine congrArg (forwardEdge ≫ ·) ?_
        erw [Sigma.ι_desc_assoc, Subcomplex.lift_ι])
  have hr : r ≫ (InfinityCat.fullSubcomplex (withInverses q W) P).ι = 𝟙 _ := by
    refine pushout.hom_ext ?_ (Sigma.hom_ext _ _ fun e => ?_)
    · simp only [r, pushout.inl_desc_assoc, Subcomplex.lift_ι, Category.comp_id]
      rfl
    · simp only [r, pushout.inr_desc_assoc, Sigma.ι_desc_assoc, Subcomplex.lift_ι,
        Category.comp_id]
      rfl
  have h := (r.app _ y).2 (𝟙 _)
  rw [op_id, Functor.map_id_apply] at h
  have hy : (r.app _ y).1 = y := congrArg (fun φ : withInverses q W ⟶ _ => φ.app _ y) hr
  rwa [hy] at h

/-- **The unit of a relative localization is bijective on vertices.** -/
theorem bijective_unit_app_zero :
    Function.Bijective ((relativeLocalization.unit q W).app (op ⦋0⦌)) := by
  have hi : innerAnodyneExtensions (relativeLocalizationData q W).i := by
    rw [innerAnodyneExtensions_eq_llp_rlp]
    exact (relativeLocalizationData q W).hi
  constructor
  · intro a b hab
    let B : SSet.{u} := nerve (Codiscrete (C _⦋0⦌))
    let g := fun e : VerticalEdge q W => (toNerveCodiscrete fun x : coherentIso.{u} _⦋0⦌ =>
      if WalkingIso.equivBool (x.obj 0) then C.δ 0 e.1 else C.δ 1 e.1 : coherentIso.{u} ⟶ B)
    let G : withInverses q W ⟶ B := pushout.desc (toNerveCodiscrete id) (Sigma.desc g)
      (Sigma.hom_ext _ _ fun e => SSet.hom_ext_nerve_codiscrete fun t => by
        rw [verticalEdges, intervalsToIsos, Sigma.ι_desc_assoc, Limits.Sigma.ι_map_assoc,
          Sigma.ι_desc]
        refine Codiscrete.equivFun.injective (funext fun l => ?_)
        obtain rfl := Subsingleton.elim (α := Fin 1) l 0
        obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
        change (nerveEquiv ((toNerveCodiscrete id).app (op ⦋0⦌)
            ((SSet.yonedaEquiv.symm e.1).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i)))).as =
          (nerveEquiv ((g e).app (op ⦋0⦌)
            (forwardEdge.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i)))).as
        refine (nerveEquiv_toNerveCodiscrete _ _).trans (Eq.trans ?_ (nerveEquiv_toNerveCodiscrete _ _).symm)
        fin_cases i
        · change (SSet.yonedaEquiv.symm e.1).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
            C.map (SimplexCategory.δ (1 : Fin 2)).op e.1
          exact congrArg (fun φ : ⦋0⦌ ⟶ ⦋1⦌ => C.map φ.op e.1) (by ext l; fin_cases l; rfl)
        · change (SSet.yonedaEquiv.symm e.1).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) =
            C.map (SimplexCategory.δ (0 : Fin 2)).op e.1
          exact congrArg (fun φ : ⦋0⦌ ⟶ ⦋1⦌ => C.map φ.op e.1) (by ext l; fin_cases l; rfl))
    have := hi _ (mem_innerFibrations (terminal.from B))
    have sq : CommSq G (relativeLocalizationData q W).i (terminal.from B) (terminal.from _) :=
      ⟨terminal.hom_ext _ _⟩
    have h : relativeLocalization.unit q W ≫ sq.lift = toNerveCodiscrete id :=
      (Category.assoc _ _ _).trans
        ((congrArg (pushout.inl _ _ ≫ ·) sq.fac_left).trans (pushout.inl_desc _ _ _))
    have hx : ∀ x : C _⦋0⦌, sq.lift.app _ ((relativeLocalization.unit q W).app _ x) =
        (toNerveCodiscrete (id : C _⦋0⦌ → C _⦋0⦌)).app _ x := fun x =>
      congrArg (fun φ : C ⟶ B => φ.app (op ⦋0⦌) x) h
    have e := (hx a).symm.trans ((congrArg (sq.lift.app _) hab).trans (hx b))
    have e' := congrArg (fun z => Codiscrete.equivFun z 0) e
    exact (nerveEquiv_toNerveCodiscrete id a).symm.trans (e'.trans (nerveEquiv_toNerveCodiscrete id b))
  · intro y
    obtain ⟨z, rfl⟩ := exists_vertex_of_innerAnodyne hi y
    obtain ⟨c, rfl⟩ := exists_vertex_withInverses q W z
    exact ⟨c, rfl⟩

end FurtherTheory.RelativeLocalization
