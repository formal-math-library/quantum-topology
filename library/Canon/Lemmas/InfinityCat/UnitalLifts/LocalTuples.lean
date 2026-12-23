import Canon.Lemmas.InfinityCat.FreeLinear.EquivalenceLifting
import Canon.Lemmas.InfinityCat.NFinIsofibration
import Canon.Lemmas.InfinityCat.NFinOperad
import Canon.Lemmas.InfinityCat.Operators.ModuleAction
import Canon.Lemmas.InfinityCat.UnitalLifts.Basic

/-!
# Tuples of local objects

For a map `e : 1 ⟶ E` in the symmetric monoidal homotopy category of a symmetric monoidal
infinity-category `C`, a tuple is *local* if `e` becomes invertible after tensoring with each of
its components. Local tuples are closed under inert transport and under equivalence, a tuple
with local components is local, invertibility of maps over an identity is detected by the
components, and the tuples over `{*}` form a contractible space.

See more: Lurie, *Higher algebra*, Proposition 4.8.2.7.

## Main results

* `InfinityCat.Operators.localTuples`: the set of local tuples.
* `InfinityCat.Operators.mem_localTuples_iff`: over `{*, 1}` it is the set of local objects.
* `InfinityCat.Operators.exists_inert_lift_localTuples`,
  `InfinityCat.Operators.mem_localTuples_of_projections`,
  `InfinityCat.Operators.mem_localTuples_of_isInvertibleEdge`: the closure properties.
* `InfinityCat.Operators.isIso_of_projections`: detection of invertibility.
* `InfinityCat.Operators.exists_extension_fibre_zero`: tuples without components.
-/

universe u v w

open CategoryTheory SSet Simplicial MonoidalCategory Opposite Limits
open SSet.Truncated (HomotopyCategory)

namespace InfinityCat

namespace Operators

section Abstract

variable {E : Type u} [Category.{v} E] {P : E ⥤ FinPtd.{w}} (hP : IsOperatorCategory P)

/-- An inert map between objects over `{*, 1}` keeps the point. -/
theorem map_eq_eqToHom_of_isInert {x y : Colour P} {f : x.1 ⟶ y.1}
    (hi : FinPtd.IsInert (P.map f)) : P.map f = eqToHom (x.2.trans y.2.symm) := by
  have hi' : FinPtd.IsInert (eqToHom x.2.symm ≫ P.map f ≫ eqToHom y.2) :=
    (FinPtd.IsInert.of_isIso _).comp (hi.comp (FinPtd.IsInert.of_isIso _))
  obtain ⟨i, hi₀, -⟩ := hi' (0 : Fin 1)
  obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  calc P.map f = eqToHom x.2 ≫ (eqToHom x.2.symm ≫ P.map f ≫ eqToHom y.2) ≫ eqToHom y.2.symm := by
        simp
    _ = eqToHom (x.2.trans y.2.symm) := by
        rw [finOne_hom_ext (f := eqToHom x.2.symm ≫ P.map f ≫ eqToHom y.2) (f' := 𝟙 _) hi₀]
        simp

/-- An inert map to `{*, 1}` is one of the maps `ρ^i`. -/
theorem exists_eq_rho_of_isInert {n : ℕ} {φ : FinPtd.of.{w} n ⟶ FinPtd.of.{w} 1}
    (h : FinPtd.IsInert φ) : ∃ i : Fin n, φ = FinPtd.rho.{w} n i := by
  obtain ⟨i, hi, hu⟩ := h (0 : Fin 1)
  refine ⟨i, funext fun k => ?_⟩
  change φ k = if k = i then some (0 : Fin 1) else none
  split_ifs with hk
  · exact hk ▸ hi
  · exact Option.eq_none_iff_forall_ne_some.2 fun j hj =>
      hk (hu k (hj.trans (congrArg some (Subsingleton.elim (α := Fin 1) j 0))))

include hP in
/-- A morphism over an invertible map into a tuple, whose components are invertible and lie
below the components of a second tuple, is invertible. -/
theorem isIso_of_components {n : ℕ} {a a' : E} {x x' : Fin n → E} {π : ∀ i, a ⟶ x i}
    {π' : ∀ i, a' ⟶ x' i} (hπ : ∀ i, IsUniversalArrow P (π i))
    (hπ' : IsOperatorTuple P π') (ha' : P.obj a' = FinPtd.of n) {h : a ⟶ a'}
    [IsIso (P.map h)] (r : ∀ i, x i ⟶ x' i) [∀ i, IsIso (r i)]
    (comm : ∀ i, π i ≫ r i = h ≫ π' i) : IsIso h := by
  refine IsUniversalArrow.isIso (hπ'.isUniversalArrow_of_components hP ha' h fun i => ?_)
  exact comm i ▸ (hπ i).comp (isUniversalArrow_of_isIso (r i))

end Abstract

variable (C : SymmetricMonoidalInfinityCategory.{u})

/-- The class of an edge over an inert edge lies over an inert map. -/
theorem isInert_map_edgeClass {a b : C.total _⦋0⦌} (c : Edge a b)
    (h : NFin.IsInertEdge (C.proj.app _ c.edge)) :
    FinPtd.IsInert ((homotopyIndex C.proj).map (edgeClass C c)) := by
  rw [homotopyIndex_map_edgeClass]
  exact (congrArg NFin.IsInertEdge (mk₁_arrowBelow (projNerve C) c)).mpr h

variable {E : Colours (isOperatorCategory_homotopyIndex C)}

/-- The local tuples: the components have the unit `e` invertible after tensoring with them. -/
def localTuples (e : 𝟙_ (Colours (isOperatorCategory_homotopyIndex C)) ⟶ E) :
    Set (C.total _⦋0⦌) :=
  {x | ∀ (v : Colours (isOperatorCategory_homotopyIndex C))
    (f : HomotopyCategory.mk (V := (truncation 2).obj C.total) x ⟶ v.1),
      IsUniversalArrow (homotopyIndex C.proj) f → FinPtd.IsInert ((homotopyIndex C.proj).map f) →
        IsIso (e ▷ v)}

variable {C} {e : 𝟙_ (Colours (isOperatorCategory_homotopyIndex C)) ⟶ E}

/-- An object over `{*, 1}` is a local tuple exactly when it is local. -/
theorem mem_localTuples_iff {x : C.total _⦋0⦌}
    (hx : (homotopyIndex C.proj).obj (HomotopyCategory.mk x) = FinPtd.of 1) :
    x ∈ localTuples C e ↔
      IsIso (e ▷ (⟨HomotopyCategory.mk x, hx⟩ : Colours (isOperatorCategory_homotopyIndex C))) := by
  refine ⟨fun h => h ⟨_, hx⟩ (𝟙 _) (isUniversalArrow_of_isIso _)
    (FinPtd.IsInert.of_isIso _), fun h v f hf hi => ?_⟩
  let c : Colours (isOperatorCategory_homotopyIndex C) := ⟨HomotopyCategory.mk x, hx⟩
  have h' : IsIso (e ▷ c) := h
  exact isIso_whiskerRight_of_retract (Retract.ofIso (descIso (f := f) (g := 𝟙 c.1) hf
    (isUniversalArrow_of_isIso _) (by
      simp [selection, map_eq_eqToHom_of_isInert (x := c) hi]; rfl))) h'

/-- Local tuples are closed under transport along inert maps. -/
theorem exists_inert_lift_localTuples {x : C.total _⦋0⦌} (hx : x ∈ localTuples C e)
    (f : NFin.{u} _⦋1⦌) (hf : NFin.IsInertEdge f) (hs : NFin.{u}.δ 1 f = C.proj.app _ x) :
    ∃ c : C.total _⦋1⦌, C.total.δ 1 c = x ∧ C.proj.app _ c = f ∧ IsCoCartesianEdge C.proj c ∧
      C.total.δ 0 c ∈ localTuples C e := by
  obtain ⟨c, hc₁, hcp, hc⟩ := C.isSymmetricMonoidal.isCoCartesianFibration.2 x f hs
  refine ⟨c, hc₁, hcp, hc, fun v g hg hi => ?_⟩
  let c' : Edge x (C.total.δ 0 c) := Edge.mk c hc₁ rfl
  refine hx v (edgeClass C c' ≫ g) ((isUniversalArrow_edgeClass C (e := c') hc).comp hg) ?_
  rw [Functor.map_comp]
  exact (isInert_map_edgeClass C c' ((congrArg NFin.IsInertEdge hcp).mpr hf)).comp hi

/-- A tuple whose components are local is local. -/
theorem mem_localTuples_of_projections {n : ℕ} {y : C.total _⦋0⦌}
    (hy : C.proj.app _ y = NFin.pt n)
    (h : ∀ i : Fin n, ∃ c : C.total _⦋1⦌, C.total.δ 1 c = y ∧
      C.proj.app _ c = (NFin.rho n i).edge ∧ IsCoCartesianEdge C.proj c ∧
        C.total.δ 0 c ∈ localTuples C e) :
    y ∈ localTuples C e := by
  intro v g hg hi
  have hy' : (homotopyIndex C.proj).obj (HomotopyCategory.mk y) = FinPtd.of n :=
    (congrArg nerveEquiv hy).trans (nerveEquiv.apply_symm_apply _)
  obtain ⟨i, hφ⟩ := exists_eq_rho_of_isInert (φ := eqToHom hy'.symm ≫ selection g)
    ((FinPtd.IsInert.of_isIso _).comp (hi.comp (FinPtd.IsInert.of_isIso _)))
  obtain ⟨c, hc₁, hcp, hc, hmem⟩ := h i
  let c' : Edge y (C.total.δ 0 c) := Edge.mk c hc₁ rfl
  have hb : (homotopyIndex C.proj).obj (HomotopyCategory.mk (C.total.δ 0 c)) = FinPtd.of 1 :=
    (congrArg nerveEquiv ((δ_naturality_apply C.proj 0 c).trans
      ((congrArg _ hcp).trans (NFin.rho n i).tgt_eq))).trans (nerveEquiv.apply_symm_apply _)
  let b : Colours (isOperatorCategory_homotopyIndex C) :=
    ⟨HomotopyCategory.mk (C.total.δ 0 c), hb⟩
  have hlift : (homotopyIndex C.proj).IsHomLift (FinPtd.rho.{u} n i) (edgeClass C c') :=
    isHomLift_homMk (projNerve C) c' _ hcp
  have hloc : IsIso (e ▷ b) := (mem_localTuples_iff hb).1 hmem
  refine isIso_whiskerRight_of_retract (Retract.ofIso (descIso (f := g) (g := edgeClass C c')
    (y := b) hg (isUniversalArrow_edgeClass C (e := c') hc) ?_)) hloc
  rw [← cancel_epi (eqToHom hy'.symm), hφ]
  change _ = eqToHom hy'.symm ≫ (homotopyIndex C.proj).map (edgeClass C c') ≫ eqToHom b.2
  rw [IsHomLift.fac' (homotopyIndex C.proj) (FinPtd.rho.{u} n i) (edgeClass C c')]
  simp

/-- Local tuples are closed under equivalence. -/
theorem mem_localTuples_of_isInvertibleEdge (l : C.total _⦋1⦌)
    (hl : C.total.IsInvertibleEdge l) (h : C.total.δ 1 l ∈ localTuples C e) :
    C.total.δ 0 l ∈ localTuples C e := by
  intro v g hg hi
  let l' : Edge (C.total.δ 1 l) (C.total.δ 0 l) := Edge.mk l rfl rfl
  have : IsIso (edgeClass C l') := (isInvertibleEdge_iff_isIso_homMk l').1 hl
  refine h v (edgeClass C l' ≫ g) ((isUniversalArrow_of_isIso _).comp hg) ?_
  rw [Functor.map_comp]
  exact (FinPtd.IsInert.of_isIso _).comp hi

variable (C) in
/-- A map of tuples over an identity is invertible if its components are. -/
theorem isIso_of_projections (n : ℕ) {a a' : C.total _⦋0⦌} (l : Edge a a')
    (hl : C.proj.app _ l.edge = NFin.{u}.σ 0 (NFin.pt n))
    (h : ∀ i : Fin n, ∃ (b b' : C.total _⦋0⦌) (c : Edge a b) (c' : Edge a' b') (r : Edge b b'),
      IsCoCartesianEdge C.proj c.edge ∧ IsCoCartesianEdge C.proj c'.edge ∧
      C.proj.app _ c.edge = (NFin.rho n i).edge ∧ C.proj.app _ c'.edge = (NFin.rho n i).edge ∧
      C.proj.app _ r.edge = NFin.{u}.σ 0 (NFin.pt 1) ∧
      HomotopyCategory.homMk c.toTruncated ≫ HomotopyCategory.homMk r.toTruncated =
        HomotopyCategory.homMk l.toTruncated ≫ HomotopyCategory.homMk c'.toTruncated ∧
      IsIso (HomotopyCategory.homMk r.toTruncated)) :
    IsIso (HomotopyCategory.homMk l.toTruncated) := by
  choose b b' c c' r hc hc' hpc hpc' _ hcomm hr using h
  have ha' : (homotopyIndex C.proj).obj (HomotopyCategory.mk a') = FinPtd.of n :=
    (congrArg nerveEquiv (((congrArg (C.proj.app _) l.tgt_eq).symm.trans
      (δ_naturality_apply C.proj 0 l.edge)).trans ((congrArg _ hl).trans
        (δ_comp_σ_self_apply (n := 0) 0 _)))).trans (nerveEquiv.apply_symm_apply _)
  have : (homotopyIndex C.proj).IsHomLift (𝟙 (FinPtd.of.{u} n)) (edgeClass C l) :=
    isHomLift_homMk (projNerve C) l _ (hl.trans (congrArg Edge.edge (nerve.edgeMk_id _).symm))
  have : IsIso ((homotopyIndex C.proj).map (edgeClass C l)) := by
    rw [IsHomLift.fac' (homotopyIndex C.proj) (𝟙 (FinPtd.of.{u} n)) (edgeClass C l)]
    infer_instance
  exact isIso_of_components (isOperatorCategory_homotopyIndex C)
    (π := fun i => edgeClass C (c i)) (π' := fun i => edgeClass C (c' i))
    (fun i => isUniversalArrow_edgeClass C (hc i))
    (fun i => (isUniversalArrow_edgeClass C (hc' i)).isStronglyCocartesian
      (isHomLift_homMk (projNerve C) (c' i) _ (hpc' i)))
    ha' (fun i => edgeClass C (r i)) hcomm

variable (C) in
/-- The tuples without components form a contractible space. -/
theorem exists_extension_fibre_zero {K L : SSet.{u}} (i : K ⟶ L) [Mono i]
    (f : K ⟶ (fibre C.proj (NFin.pt 0) : SSet.{u})) : ∃ g, i ≫ g = f := by
  obtain ⟨F, -, hF⟩ := C.isSymmetricMonoidal.segal 0
  let Y : SSet.{u} := ∏ᶜ fun _ : Fin 0 => (fibre C.proj (NFin.pt 1) : SSet.{u})
  have hY : IsTerminal Y := IsTerminal.ofUniqueHom (fun _ => Pi.lift fun k => k.elim0)
    fun _ _ => Limits.Pi.hom_ext _ _ fun k => k.elim0
  have hsub : ∀ {Δ : SimplexCategoryᵒᵖ} (a b : Y.obj Δ), a = b := fun a b =>
    SSet.yonedaEquiv.symm.injective (hY.hom_ext _ _)
  have : Quasicategory (fibre C.proj (NFin.pt 0) : SSet.{u}) := inferInstance
  have : InnerFibration (Pi.lift F) := (quasicategory_iff_of_isTerminal _ hY).1 this
  have hb : ∀ n : ℕ, HasLiftingProperty (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι (Pi.lift F) :=
    fun n => ⟨fun {a τ} sq => by
      obtain ⟨σ, h₁, h₂⟩ := hF.exists_lift_boundary
        (fun x e _ _ => ⟨(fibre C.proj (NFin.pt 0) : SSet.{u}).σ 0 x,
          δ_comp_σ_succ_apply (n := 0) 0 x, hsub _ _⟩) a τ sq.w
      exact ⟨⟨⟨σ, h₁, h₂⟩⟩⟩⟩
  have hmono : (MorphismProperty.monomorphisms SSet.{u}).rlp (Pi.lift F) := by
    rw [SSet.rlp_monomorphisms]
    rintro _ _ _ ⟨n⟩
    exact hb n
  have := hmono _ (MorphismProperty.monomorphisms.infer_property i)
  have sq : CommSq f i (Pi.lift F) (hY.from L) := ⟨hY.hom_ext _ _⟩
  exact ⟨sq.lift, sq.fac_left⟩

end Operators

end InfinityCat
