import Canon.Lemmas.InfinityCat.CoCartesian
import Canon.Lemmas.InfinityCat.CoCartesianTransport
import Canon.Lemmas.InfinityCat.EquivalentOver
import Canon.Lemmas.InfinityCat.HomotopyIndex
import Mathlib.CategoryTheory.FiberedCategory.Fiber

/-!
# Fibres and the homotopy category

For an inner fibration `p : X ⟶ N(D)` the homotopy category of the fibre over an object `d` is the
fibre over `d` of the functor from the homotopy category of `X` to `D`: a homotopy in `X` between
edges of the fibre lies in the fibre, as a 2-simplex of a nerve is determined by two of its faces.

## Main results

* `InfinityCat.fibreToFiber p s`: the comparison functor.
* `InfinityCat.isEquivalence_fibreToFiber`: it is an equivalence.
-/

universe v u

open CategoryTheory Simplicial Opposite SSet
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

namespace InfinityCat

/-- An arrow and the arrow of the base that it lifts have the same image in the category of
arrows. -/
theorem arrowMk_eq_of_isHomLift {𝒳 𝒮 : Type*} [Category 𝒳] [Category 𝒮] (P : 𝒳 ⥤ 𝒮) {R S : 𝒮}
    (f : R ⟶ S) {a b : 𝒳} (φ : a ⟶ b) [P.IsHomLift f φ] :
    Arrow.mk (P.map φ) = Arrow.mk f := by
  subst_hom_lift P f φ
  rfl

variable {D : Type u} [Category.{v} D] {X : SSet.{max u v}} (p : X ⟶ nerve D)
  (s : (nerve D) _⦋0⦌)

/-- An edge of the fibre lies over the degenerate edge. -/
theorem app_fibre_edge (e : (fibre p s : SSet.{max u v}) _⦋1⦌) :
    p.app _ e.1 = (nerve D).σ 0 s := by
  obtain ⟨f, hf⟩ := (Subcomplex.mem_ofSimplex_obj_iff s _).1 e.2
  obtain rfl := Subsingleton.elim f (SimplexCategory.σ 0)
  exact hf.symm

/-- The edge of an identity is the degenerate edge. -/
theorem mk₁_id_eq : ComposableArrows.mk₁ (𝟙 (nerveEquiv s)) = (nerve D).σ 0 s :=
  (nerve.σ₀_mk₀_eq _).symm.trans (congrArg ((nerve D).σ 0) (nerveEquiv.symm_apply_apply s))

/-- The arrow below an edge of the fibre is an identity. -/
theorem arrowMk_map_fibre_edge {x y : (fibre p s : SSet.{max u v}) _⦋0⦌} (e : Edge x y) :
    Arrow.mk ((indexFunctor p).map
        (HomotopyCategory.homMk (e.map (fibre p s).ι).toTruncated)) =
      Arrow.mk (𝟙 (nerveEquiv s)) := by
  rw [indexFunctor_map]
  exact ComposableArrows.arrowEquiv.symm.injective
    ((mk₁_arrowBelow p _).trans ((app_fibre_edge p s e.edge).trans (mk₁_id_eq s).symm))

/-- The functor of a constant map to the nerve is constant. -/
theorem indexFunctor_fibre :
    mapHomotopyCategory ((truncation 2).map (fibre p s).ι) ⋙ indexFunctor p =
      (CategoryTheory.Functor.const _).obj (nerveEquiv s) := by
  refine HomotopyCategory.functor_ext
    (fun x => congrArg nerveEquiv ((vertex_mem_fibre_iff p s x.1).1 x.2)) (fun x y e => ?_)
  obtain ⟨_, _, h⟩ := (Arrow.mk_eq_mk_iff _ _).1
    (arrowMk_map_fibre_edge p s (x := x) (y := y) (Edge.ofTruncated e))
  exact h

/-- The comparison of the homotopy category of a fibre with the fibre of the homotopy
category. -/
noncomputable def fibreToFiber :
    ((truncation 2).obj (fibre p s : SSet.{max u v})).HomotopyCategory ⥤
      (indexFunctor p).Fiber (nerveEquiv s) :=
  Functor.Fiber.inducedFunctor (indexFunctor_fibre p s)

variable [Quasicategory X]

/-- Edges of the fibre that are homotopic in `X` are homotopic in the fibre. -/
theorem homMk_eq_of_map_fibre_ι {x y : (fibre p s : SSet.{max u v}) _⦋0⦌} (e e' : Edge x y)
    (h : HomotopyCategory.homMk (e.map (fibre p s).ι).toTruncated =
      HomotopyCategory.homMk (e'.map (fibre p s).ι).toTruncated) :
    HomotopyCategory.homMk e.toTruncated = HomotopyCategory.homMk e'.toTruncated := by
  obtain ⟨t⟩ := (TwoCells.nonempty_compStruct_iff (e.map (fibre p s).ι)
    ((Edge.id y).map (fibre p s).ι) (e'.map (fibre p s).ι)).2
    ((congrArg (_ ≫ ·) ((congrArg (fun z => HomotopyCategory.homMk (Edge.toTruncated z))
      (Edge.map_id y (fibre p s).ι)).trans (HomotopyCategory.homMk_id _))).trans
      ((Category.comp_id _).trans h))
  have ht : p.app _ t.simplex = (nerve D).σ 1 ((nerve D).σ 0 s) := by
    refine nerve_ext_two ?_ ?_
    · rw [← δ_naturality_apply, t.d₂]
      exact (app_fibre_edge p s e.edge).trans (δ_comp_σ_succ_apply (1 : Fin 2) _).symm
    · rw [← δ_naturality_apply, t.d₀]
      exact (app_fibre_edge p s (Edge.id y).edge).trans
        ((δ_comp_σ_of_le_apply (n := 0) (i := 0) (j := 0) le_rfl _).trans
          (congrArg ((nerve D).σ 0) (δ_comp_σ_self_apply (0 : Fin 1) _))).symm
  let t' : Edge.CompStruct e (Edge.id y) e' := Edge.CompStruct.mk
    ⟨t.simplex, mem_fibre_of_app_eq (SimplexCategory.σ (1 : Fin 2) ≫ SimplexCategory.σ 0)
      (by rw [ht, op_comp, Functor.map_comp_apply]; rfl)⟩
    (Subtype.ext t.d₂) (Subtype.ext t.d₀) (Subtype.ext t.d₁)
  exact ((Category.comp_id _).symm.trans (congrArg (_ ≫ ·) (HomotopyCategory.homMk_id _).symm)
    ).trans (HomotopyCategory.homMk_comp_homMk t'.toTruncated)

omit [Quasicategory X] in
/-- An edge between vertices of the fibre over an identity is an edge of the fibre. -/
theorem exists_fibre_edge {x y : (fibre p s : SSet.{max u v}) _⦋0⦌} (e : Edge x.1 y.1)
    [(indexFunctor p).IsHomLift (𝟙 (nerveEquiv s)) (HomotopyCategory.homMk e.toTruncated)] :
    ∃ e' : Edge x y, e'.map (fibre p s).ι = e := by
  have hp : p.app _ e.edge = (nerve D).σ 0 s :=
    (mk₁_arrowBelow p e).symm.trans
      ((congrArg ComposableArrows.mk₁ (indexFunctor_map p e).symm).trans ((congrArg
        ComposableArrows.arrowEquiv.symm (arrowMk_eq_of_isHomLift (indexFunctor p)
          (𝟙 (nerveEquiv s)) (HomotopyCategory.homMk e.toTruncated))).trans (mk₁_id_eq s)))
  exact ⟨Edge.mk ⟨e.edge, mem_fibre_of_app_eq (SimplexCategory.σ 0) hp⟩
      (Subtype.ext e.src_eq) (Subtype.ext e.tgt_eq), Edge.ext rfl⟩

variable [InnerFibration p]

/-- The comparison is an equivalence. -/
theorem isEquivalence_fibreToFiber : (fibreToFiber p s).IsEquivalence where
  faithful := ⟨fun {a b} φ ψ h => by
    have : Quasicategory (fibre p s : SSet.{max u v}) := quasicategory_fibre p s
    obtain ⟨x, rfl⟩ := HomotopyCategory.mk_surjective a
    obtain ⟨y, rfl⟩ := HomotopyCategory.mk_surjective b
    obtain ⟨e, rfl⟩ := TwoCells.exists_homMk_eq φ
    obtain ⟨e', rfl⟩ := TwoCells.exists_homMk_eq ψ
    exact homMk_eq_of_map_fibre_ι p s e e' (congrArg Functor.Fiber.fiberInclusion.map h)⟩
  full := ⟨fun {a b} φ => by
    obtain ⟨x, rfl⟩ := HomotopyCategory.mk_surjective a
    obtain ⟨y, rfl⟩ := HomotopyCategory.mk_surjective b
    obtain ⟨e, he⟩ := TwoCells.exists_homMk_eq (Functor.Fiber.fiberInclusion.map φ)
    have : (indexFunctor p).IsHomLift (𝟙 (nerveEquiv s))
        (HomotopyCategory.homMk e.toTruncated) := he ▸ φ.2
    obtain ⟨e', he'⟩ := @exists_fibre_edge _ _ _ p s x y e this
    exact ⟨HomotopyCategory.homMk e'.toTruncated, Functor.Fiber.hom_ext
      ((congrArg (fun z => HomotopyCategory.homMk (Edge.toTruncated z)) he').trans he)⟩⟩
  essSurj := ⟨fun a => by
    obtain ⟨a, ha⟩ := a
    obtain ⟨x, rfl⟩ := HomotopyCategory.mk_surjective a
    exact ⟨HomotopyCategory.mk ⟨x, (vertex_mem_fibre_iff p s x).2 (nerveEquiv.injective ha)⟩,
      ⟨Iso.refl _⟩⟩⟩

end InfinityCat
