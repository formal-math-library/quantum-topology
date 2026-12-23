/-
Simplicial sets in which every map extends from any part with all the vertices.
-/
import Canon.InfinityCat.Equivalence
import Canon.InfinityCat.Colimit
import Canon.Lemmas.InfinityCat.ColimitUnique
import Canon.Lemmas.InfinityCat.Cylinder
import Canon.Lemmas.InfinityCat.CoCartesian

/-!
# Extension from the vertices

In a simplicial set in which every map extends from a simplicial subset with all the vertices,
every vertex is strongly initial and any two maps into it are naturally equivalent.

* `InfinityCat.ExtendsFromVertices`: the extension property;
* `InfinityCat.ExtendsFromVertices.quasicategory`: such a simplicial set is a quasicategory;
* `InfinityCat.ExtendsFromVertices.areNaturallyEquivalent`, `.isEquivalence`.
-/

universe u

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory Limits

noncomputable section

namespace InfinityCat

/-- Every map to `X` extends along every map that is bijective on vertices and injective on
edges and above. -/
def ExtendsFromVertices (X : SSet.{u}) : Prop :=
  ∀ ⦃K L : SSet.{u}⦄ (i : K ⟶ L), Mono i → Function.Bijective (i.app (op ⦋0⦌)) →
    ∀ σ : K ⟶ X, ∃ F : L ⟶ X, i ≫ F = σ

namespace ExtendsFromVertices

variable {X : SSet.{u}}

/-- The inclusion of the boundary of a simplex of positive dimension is bijective on vertices. -/
theorem bijective_boundary_ι (n : ℕ) :
    Function.Bijective ((∂Δ[n + 1] : Subcomplex _).ι.app (op ⦋0⦌) :
      (∂Δ[n + 1] : SSet.{u}) _⦋0⦌ → (Δ[n + 1] : SSet.{u}) _⦋0⦌) :=
  ⟨fun _ _ h => Subtype.ext h, fun x => ⟨⟨x, by simp [boundary_obj_eq_univ]⟩, rfl⟩⟩

/-- The inclusion of a horn of dimension at least two is bijective on vertices. -/
theorem bijective_horn_ι (n : ℕ) (j : Fin (n + 3)) :
    Function.Bijective ((Λ[n + 2, j] : Subcomplex _).ι.app (op ⦋0⦌) :
      (Λ[n + 2, j] : SSet.{u}) _⦋0⦌ → (Δ[n + 2] : SSet.{u}) _⦋0⦌) := by
  refine ⟨fun _ _ h => Subtype.ext h, fun x => ⟨⟨x, ?_⟩, rfl⟩⟩
  obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective x
  refine (mem_horn_iff _ _).2 fun h => ?_
  obtain ⟨a, ha, hai⟩ : ∃ a : Fin (n + 3), a ≠ j ∧ a ≠ i := by
    obtain ⟨a, ha⟩ : ∃ a, a ∉ ({i, j} : Finset (Fin (n + 3))) :=
      not_forall.1 fun h => absurd ((Finset.card_le_card (fun a _ => h a)).trans
        Finset.card_le_two : (Finset.univ : Finset (Fin (n + 3))).card ≤ 2) (by simp)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
    exact ⟨a, ha.2, ha.1⟩
  rcases h.symm ▸ Set.mem_univ a with ⟨l, hl⟩ | hj
  · exact hai hl.symm
  · exact ha hj

/-- Every vertex is strongly initial. -/
theorem isStronglyInitial (hX : ExtendsFromVertices X) (x : X _⦋0⦌) : IsStronglyInitial x :=
  fun n σ _ => hX _ inferInstance (bijective_boundary_ι n) σ

/-- Every edge is invertible. -/
theorem isInvertibleEdge (hX : ExtendsFromVertices X) {x y : X _⦋0⦌} (e : Edge x y) :
    IsInvertibleEdge e :=
  (hX.isStronglyInitial x).isInvertibleEdge (hX.isStronglyInitial y) e

/-- The simplicial set is a quasicategory. -/
theorem quasicategory (hX : ExtendsFromVertices X) : Quasicategory X where
  hornFilling' n i σ₀ _ _ := by
    obtain ⟨F, hF⟩ := hX _ inferInstance (bijective_horn_ι n i) σ₀
    exact ⟨F, hF.symm⟩

/-- A product has the property when its factors have it. -/
theorem pi {ι : Type*} (Z : ι → SSet.{u}) [HasProduct Z]
    (hZ : ∀ i, ExtendsFromVertices (Z i)) : ExtendsFromVertices (∏ᶜ Z) := by
  intro K L i _ hi σ
  choose F hF using fun j => hZ j i inferInstance hi (σ ≫ Pi.π Z j)
  exact ⟨Pi.lift F, Pi.hom_ext _ _ fun j => by rw [Category.assoc, Pi.lift_π, hF]⟩

/-- Two copies of a simplicial set. -/
def twice (K : SSet.{u}) : SSet.{u} where
  obj d := K.obj d × ULift.{u} Bool
  map f := ↾fun p => (K.map f p.1, p.2)

/-- The copies at the ends of the cylinder. -/
def ends (K : SSet.{u}) : twice K ⟶ K ⊗ Δ[1] where
  app d := ↾fun p => (p.1, (const (stdSimplex.obj₀Equiv.symm (if p.2.down then 1 else 0)) :
    K ⟶ Δ[1]).app d p.1)
  naturality d d' f := by
    refine ConcreteCategory.hom_ext _ _ fun p => ?_
    exact Prod.ext rfl (NatTrans.naturality_apply
      (const (stdSimplex.obj₀Equiv.symm (if p.2.down then 1 else 0)) : K ⟶ Δ[1]) f p.1)

/-- Two maps out of the copies. -/
def pair {K : SSet.{u}} (f g : K ⟶ X) : twice K ⟶ X where
  app d := ↾fun p => if p.2.down then g.app d p.1 else f.app d p.1
  naturality d d' φ := by
    refine ConcreteCategory.hom_ext _ _ fun p => ?_
    obtain ⟨x, ⟨_ | _⟩⟩ := p
    · exact NatTrans.naturality_apply f φ x
    · exact NatTrans.naturality_apply g φ x

/-- The copies lie in the cylinder. -/
theorem mono_ends (K : SSet.{u}) : Mono (ends K) := by
  have : ∀ d, Function.Injective ((ends K).app d) := by
    rintro ⟨⟨m⟩⟩ ⟨x, ⟨b⟩⟩ ⟨y, ⟨c⟩⟩ h
    obtain rfl : x = y := congrArg Prod.fst h
    have h₂ := congrArg (fun p : (K ⊗ Δ[1]).obj _ => stdSimplex.objEquiv p.2) h
    have h₃ := congrArg (fun φ : ⦋m⦌ ⟶ ⦋1⦌ => φ.toOrderHom 0) h₂
    cases b <;> cases c
    · rfl
    · exact absurd (show (0 : Fin 2) = 1 from h₃) (by decide)
    · exact absurd (show (1 : Fin 2) = 0 from h₃) (by decide)
    · rfl
  have : ∀ d, Mono ((ends K).app d) := fun d => (CategoryTheory.mono_iff_injective _).2 (this d)
  exact NatTrans.mono_of_mono_app _

/-- The copies have all the vertices of the cylinder. -/
theorem bijective_ends (K : SSet.{u}) : Function.Bijective ((ends K).app (op ⦋0⦌)) := by
  have := mono_ends K
  refine ⟨(CategoryTheory.mono_iff_injective _).1 inferInstance, fun p => ?_⟩
  obtain ⟨x, t⟩ := p
  obtain ⟨l, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
  fin_cases l
  · exact ⟨⟨x, ⟨false⟩⟩, Prod.ext rfl (const_app_vertex (X := K) _ x)⟩
  · exact ⟨⟨x, ⟨true⟩⟩, Prod.ext rfl (const_app_vertex (X := K) _ x)⟩

/-- The first copy is the start of the cylinder. -/
theorem ι₀_eq (K : SSet.{u}) :
    (ι₀ : K ⟶ K ⊗ Δ[1]) =
      (⟨fun _ => ↾fun x => (x, ⟨false⟩), fun _ _ _ => rfl⟩ : K ⟶ twice K) ≫ ends K := by
  ext _ x
  all_goals rfl

/-- The second copy is the end of the cylinder. -/
theorem ι₁_eq (K : SSet.{u}) :
    (ι₁ : K ⟶ K ⊗ Δ[1]) =
      (⟨fun _ => ↾fun x => (x, ⟨true⟩), fun _ _ _ => rfl⟩ : K ⟶ twice K) ≫ ends K := by
  ext _ x
  all_goals rfl

/-- Any two maps are naturally equivalent. -/
theorem areNaturallyEquivalent (hX : ExtendsFromVertices X) {K : SSet.{u}} (f g : K ⟶ X) :
    AreNaturallyEquivalent f g := by
  obtain ⟨h, hh⟩ := hX (ends K) (mono_ends K) (bijective_ends K) (pair f g)
  refine ⟨h, ?_, ?_, fun x => hX.isInvertibleEdge _⟩
  · rw [ι₀_eq, Category.assoc, hh]
    rfl
  · rw [ι₁_eq, Category.assoc, hh]
    rfl

/-- Two maps over the ends of an edge make a map over the cylinder. -/
theorem pair_comp_eq {S K : SSet.{u}} (p : X ⟶ S) (f g : K ⟶ X) (T : Δ[1] ⟶ S)
    (h₀ : f ≫ p = const (T.app _ (stdSimplex.obj₀Equiv.symm 0)))
    (h₁ : g ≫ p = const (T.app _ (stdSimplex.obj₀Equiv.symm 1))) :
    pair f g ≫ p = ends K ≫ snd K Δ[1] ≫ T := by
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun q => ?_)
  obtain ⟨y, ⟨_ | _⟩⟩ := q
  · exact (congrArg (fun φ => φ.app d y) h₀).trans
      (congrArg (fun φ => φ.app d y) (const_comp (g := T) _)).symm
  · exact (congrArg (fun φ => φ.app d y) h₁).trans
      (congrArg (fun φ => φ.app d y) (const_comp (g := T) _)).symm

/-- A map between two such simplicial sets with a vertex in the source is an equivalence. -/
theorem isEquivalence {Y : SSet.{u}} (hX : ExtendsFromVertices X) (hY : ExtendsFromVertices Y)
    (x : X _⦋0⦌) (F : X ⟶ Y) : IsEquivalence F :=
  ⟨hX.quasicategory, hY.quasicategory, const x, hX.areNaturallyEquivalent _ _,
    hY.areNaturallyEquivalent _ _⟩

end ExtendsFromVertices

end InfinityCat

end
