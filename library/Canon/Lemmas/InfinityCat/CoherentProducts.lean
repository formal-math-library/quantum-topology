import Canon.Lemmas.InfinityCat.CoherentVertices
import Canon.Lemmas.InfinityCat.CoherentSliceNerve
import Canon.Lemmas.InfinityCat.Limits.DiscreteLimit

/-!
# Strict products in a simplicial category

If the maps into an object `X` of a simplicial category are the families of maps into objects `Y s`,
as simplicial sets, then `X` is the product of the `Y s` in the homotopy category of the coherent
nerve.

See more: Lurie, *Higher topos theory*, Theorem 4.2.4.1.

## Main results

* `CoherentNerve.homMk_morphismEdge_eq_iff`: morphisms of the same class.
* `CoherentNerve.isHomotopyProduct_morphismEdge`: strict products.
-/

universe v u

open CategoryTheory SSet Simplicial SimplicialCategory Opposite InfinityCat

namespace CoherentNerve

open SSet.Truncated (HomotopyCategory)

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] {X Y Z : C}

/-- Every edge of a coherent nerve is the edge of a morphism. -/
theorem exists_morphismEdge_eq (e : SSet.Edge (vertexOf X) (vertexOf Y)) :
    ∃ f : X ⟶ Y, morphismEdge f = e := by
  obtain ⟨e, h₀, h₁⟩ := e
  let S : EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin 2))) C := e
  have hX : S.obj ⟨⟨0⟩⟩ = X :=
    congrArg (fun v : EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin 1))) C =>
      v.obj ⟨⟨0⟩⟩) h₀
  have hY : S.obj ⟨⟨1⟩⟩ = Y :=
    congrArg (fun v : EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin 1))) C =>
      v.obj ⟨⟨0⟩⟩) h₁
  subst hX hY
  exact ⟨_, SSet.Edge.ext (eq_ofOrderFunctor_mk₁ S).symm⟩

/-- The class of a composite is the composite of the classes. -/
theorem homMk_morphismEdge_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    HomotopyCategory.homMk (morphismEdge f).toTruncated ≫
        HomotopyCategory.homMk (morphismEdge g).toTruncated =
      HomotopyCategory.homMk (morphismEdge (f ≫ g)).toTruncated := by
  obtain ⟨h⟩ := (nerve.nonempty_compStruct_iff f g (f ≫ g)).2 rfl
  exact HomotopyCategory.homMk_comp_homMk (h.map (ofNerve C)).toTruncated

variable [Quasicategory (SimplicialNerve C)]

/-- Morphisms have the same class exactly when an edge of the mapping object joins them. -/
theorem homMk_morphismEdge_eq_iff (f g : X ⟶ Y) :
    HomotopyCategory.homMk (morphismEdge f).toTruncated =
        HomotopyCategory.homMk (morphismEdge g).toTruncated ↔
      ∃ e : (sHom X Y) _⦋1⦌,
        (sHom X Y).δ 1 e = homEquiv' X Y g ∧ (sHom X Y).δ 0 e = homEquiv' X Y f := by
  rw [← exists_two_simplex_iff g f]
  refine (Iff.trans ?_ (TwoCells.nonempty_compStruct_iff (morphismEdge f) (morphismEdge (𝟙 Y))
    (morphismEdge g)).symm).trans ⟨?_, ?_⟩
  · exact iff_of_eq (congrArg (· = _) ((homMk_morphismEdge_comp f (𝟙 Y)).trans
      (congrArg (fun h : X ⟶ Y => HomotopyCategory.homMk (morphismEdge h).toTruncated)
        (Category.comp_id f))).symm)
  · rintro ⟨s⟩
    exact ⟨s.simplex, s.d₀, s.d₁, s.d₂⟩
  · rintro ⟨S, h₀, h₁, h₂⟩
    exact ⟨SSet.Edge.CompStruct.mk S h₂ h₀ h₁⟩

/-- **A strict product is a product in the homotopy category of the coherent nerve.** -/
theorem isHomotopyProduct_morphismEdge {S : Type (max u v)} {Y : S → C} (p : ∀ s, X ⟶ Y s)
    (hp : ∀ (T : C) (d : SimplexCategoryᵒᵖ), Function.Bijective fun (x : (sHom T X).obj d) s =>
      sComp x (constSimplex (p s) d)) :
    DiscreteDiagram.IsHomotopyProduct fun s => morphismEdge (p s) := by
  intro w
  obtain ⟨T, rfl⟩ := exists_eq_vertexOf w
  have h₀ (s : S) (f : T ⟶ X) :
      sComp (homEquiv' T X f) (constSimplex (p s) _) = homEquiv' T (Y s) (f ≫ p s) := by
    rw [← constSimplex_zero, ← constSimplex_zero]
    exact sHomComp_constSimplex f (p s) _
  refine ⟨fun v v' hv => ?_, fun m => ?_⟩
  · obtain ⟨v, rfl⟩ := TwoCells.exists_homMk_eq v
    obtain ⟨v', rfl⟩ := TwoCells.exists_homMk_eq v'
    obtain ⟨f, rfl⟩ := exists_morphismEdge_eq v
    obtain ⟨f', rfl⟩ := exists_morphismEdge_eq v'
    choose e he₁ he₀ using fun s => (homMk_morphismEdge_eq_iff (f ≫ p s) (f' ≫ p s)).1
      ((homMk_morphismEdge_comp f (p s)).symm.trans
        ((congrFun hv s).trans (homMk_morphismEdge_comp f' (p s))))
    obtain ⟨x, hx⟩ := (hp T _).2 e
    have key (i : Fin 2) (g : T ⟶ X) (h : ∀ s, (sHom T (Y s)).δ i (e s) = homEquiv' _ _ (g ≫ p s)) :
        (sHom T X).δ i x = homEquiv' T X g := by
      refine (hp T _).1 (funext fun s => Eq.trans ?_ (h₀ s g).symm)
      refine Eq.trans ?_ ((congrArg ((sHom T (Y s)).δ i) (congrFun hx s)).trans (h s))
      exact ((sComp_map _ x _).trans (congrArg _ (map_constSimplex _ _))).symm
    exact (homMk_morphismEdge_eq_iff f f').2 ⟨x, key 1 f' he₁, key 0 f he₀⟩
  · choose e he using fun s => TwoCells.exists_homMk_eq (m s)
    choose g hg using fun s => exists_morphismEdge_eq (e s)
    obtain ⟨x, hx⟩ := (hp T (op ⦋0⦌)).2 fun s => homEquiv' T (Y s) (g s)
    refine ⟨HomotopyCategory.homMk (morphismEdge ((homEquiv' T X).symm x)).toTruncated,
      funext fun s => (homMk_morphismEdge_comp _ (p s)).trans (Eq.trans ?_ (he s))⟩
    have : (homEquiv' T X).symm x ≫ p s = g s := (homEquiv' T (Y s)).injective
      ((h₀ s _).symm.trans ((congrArg (sComp · _) ((homEquiv' T X).apply_symm_apply x)).trans
        (congrFun hx s)))
    exact congrArg (fun e => HomotopyCategory.homMk e.toTruncated)
      ((congrArg (fun g => morphismEdge g) this).trans (hg s))

end CoherentNerve
