import Canon.HigherCat.NUple
import Canon.InfinityCat.ClassifyingDiagram
import Canon.InfinityCat.CoCartesian
import Canon.InfinityCat.FullSubcomplex
import Canon.InfinityCat.SymmetricMonoidal
import Canon.Lemmas.InfinityCat.CoCartesian

/-!
# Simplicial subsets of the levels of an uple space

A family of simplicial subsets of the levels of an uple simplicial space that is stable under
the structure maps is the family of the images of a levelwise injective map.  For the uple
spaces whose levels are simplicial sets of maps, stability is checked with the lemmas on
restriction collected here: restriction sends cores of simplicial sets of maps into each other,
and it sends the simplices over a vertex all of whose vertices have a property to simplices of
the same kind.

## Main results

* `HigherCat.exists_hom_range_eq`: a stable family of simplicial subsets is a family of images.
* `HigherCat.vertex_mem_core`: every vertex lies in the core.
* `HigherCat.image_range_core_ihom_le`: restriction of the cores of simplicial sets of maps.
* `HigherCat.image_fibre_inf_fullSubcomplex_pre_le`: restriction of the simplices over a vertex
  all of whose vertices have a property.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory Opposite InfinityCat

namespace HigherCat

variable {n : ℕ} {C : SSet.{u}}

/-! ### Families of simplicial subsets stable under the structure maps -/

/-- A family of simplicial subsets of the levels of an uple space that is stable under the
structure maps is the family of the images of a levelwise injective map of uple spaces. -/
theorem exists_hom_range_eq {X : NUpleSimplicialSpace.{u} n}
    (S : ∀ K : Fin n → SimplexCategory, (X.obj (op K)).Subcomplex)
    (h : ∀ {K K' : Fin n → SimplexCategory} (f : K ⟶ K'), (S K').image (X.map f.op) ≤ S K) :
    ∃ (Y : NUpleSimplicialSpace.{u} n) (ι : Y ⟶ X),
      ∀ K, Mono (ι.app (op K)) ∧ Subcomplex.range (ι.app (op K)) = S K := by
  have hr : ∀ {K K' : (Fin n → SimplexCategory)ᵒᵖ} (f : K ⟶ K'),
      Subcomplex.range ((S K.unop).ι ≫ X.map f) ≤ S K'.unop := fun f =>
    (Subcomplex.image_eq_range _ _).symm.le.trans (h f.unop)
  let Y : NUpleSimplicialSpace.{u} n :=
    { obj := fun K => (S K.unop : SSet.{u})
      map := fun f => Subcomplex.lift _ (hr f)
      map_id := fun K => by
        rw [← cancel_mono (S K.unop).ι, Subcomplex.lift_ι, X.map_id, Category.comp_id,
          Category.id_comp]
      map_comp := fun f g => by
        rw [← cancel_mono (S _).ι, Subcomplex.lift_ι, Category.assoc, Subcomplex.lift_ι,
          ← Category.assoc, Subcomplex.lift_ι, X.map_comp, Category.assoc] }
  refine ⟨Y, { app := fun K => (S K.unop).ι, naturality := fun _ _ f => rfl }, fun K => ⟨?_, ?_⟩⟩
  · exact inferInstanceAs (Mono (S K).ι)
  · exact Subfunctor.range_ι _

/-! ### Cores of simplicial sets of maps -/

/-- Every vertex of a simplicial set lies in its core: its degenerate edge is invertible. -/
theorem vertex_mem_core (X : SSet.{u}) (s : X _⦋0⦌) : s ∈ (core X).obj (op ⦋0⦌) := by
  intro e
  obtain rfl : e = SimplexCategory.σ 0 := SimplexCategory.isTerminalZero.hom_ext _ _
  have hs : (Edge.id s).edge = X.map (SimplexCategory.σ 0).op s := by
    rw [Edge.id_edge]
    rfl
  exact isInvertibleEdge_of_edge_eq hs (isInvertibleEdge_id _)

/-- If a map `ρ` from `X'` to `X` sends the simplicial subset `A'` of `X'` into the simplicial
subset `A` of `X`, then for every map `θ` from `D` to `D'`, composition with `ρ` and with `θ`
sends the image of the core of the simplicial set of maps from `D'` to `A'` into the image of
the core of the simplicial set of maps from `D` to `A`. -/
theorem image_range_core_ihom_le {X X' : SSet.{u}} {A : X.Subcomplex} {A' : X'.Subcomplex}
    {ρ : X' ⟶ X} (hρ : A'.image ρ ≤ A) {D D' : SSet.{u}} (θ : D ⟶ D') :
    (Subcomplex.range ((core ((ihom D').obj (A' : SSet.{u}))).ι ≫ (ihom D').map A'.ι)).image
        ((ihom D').map ρ ≫ (MonoidalClosed.pre θ).app X) ≤
      Subcomplex.range ((core ((ihom D).obj (A : SSet.{u}))).ι ≫ (ihom D).map A.ι) := by
  have hρ' : Subcomplex.range (A'.ι ≫ ρ) ≤ A := (Subcomplex.image_eq_range _ _).symm.le.trans hρ
  let r : (A' : SSet.{u}) ⟶ (A : SSet.{u}) := Subcomplex.lift _ hρ'
  have hr : r ≫ A.ι = A'.ι ≫ ρ := Subcomplex.lift_ι _ _
  let j' : (core ((ihom D').obj (A' : SSet.{u})) : SSet.{u}) ⟶ (ihom D').obj X' :=
    (core ((ihom D').obj (A' : SSet.{u}))).ι ≫ (ihom D').map A'.ι
  let j : (core ((ihom D).obj (A : SSet.{u})) : SSet.{u}) ⟶ (ihom D).obj X :=
    (core ((ihom D).obj (A : SSet.{u}))).ι ≫ (ihom D).map A.ι
  let F : (ihom D').obj X' ⟶ (ihom D).obj X := (ihom D').map ρ ≫ (MonoidalClosed.pre θ).app _
  let cm : (core ((ihom D').obj (A' : SSet.{u})) : SSet.{u}) ⟶
      (core ((ihom D).obj (A : SSet.{u})) : SSet.{u}) :=
    coreMap ((ihom D').map r ≫ (MonoidalClosed.pre θ).app (A : SSet.{u}))
  have e1 : (ihom D').map A'.ι ≫ (ihom D').map ρ = (ihom D').map r ≫ (ihom D').map A.ι :=
    ((ihom D').map_comp _ _).symm.trans
      ((congrArg (ihom D').map hr.symm).trans ((ihom D').map_comp _ _))
  have e2 : (ihom D').map A.ι ≫ (MonoidalClosed.pre θ).app _ =
      (MonoidalClosed.pre θ).app (A : SSet.{u}) ≫ (ihom D).map A.ι :=
    (MonoidalClosed.pre θ).naturality A.ι
  have key : j' ≫ F = cm ≫ j :=
    calc j' ≫ F
        = (core ((ihom D').obj (A' : SSet.{u}))).ι ≫
            ((ihom D').map A'.ι ≫ (ihom D').map ρ) ≫ (MonoidalClosed.pre θ).app _ := by
          simp only [j', F, Category.assoc]
      _ = (core ((ihom D').obj (A' : SSet.{u}))).ι ≫
            (ihom D').map r ≫ (ihom D').map A.ι ≫ (MonoidalClosed.pre θ).app _ := by
          rw [e1, Category.assoc]
      _ = ((core ((ihom D').obj (A' : SSet.{u}))).ι ≫
            (ihom D').map r ≫ (MonoidalClosed.pre θ).app (A : SSet.{u})) ≫ (ihom D).map A.ι := by
          rw [e2]
          simp only [Category.assoc]
      _ = cm ≫ j := by
          rw [← coreMap_ι]
          simp only [cm, j, Category.assoc]
  have h2 : (Subcomplex.range j').image F = Subcomplex.range (j' ≫ F) :=
    (Subcomplex.range_comp j' F).symm
  have h3 : Subcomplex.range (cm ≫ j) ≤ Subcomplex.range j :=
    (Subcomplex.range_comp cm j).le.trans (Subcomplex.image_le_range _ _)
  exact h2.le.trans ((congrArg Subcomplex.range key).le.trans h3)

/-! ### Restriction of simplices of the simplicial set of maps -/

/-- Restriction along a map `F` sends the vertex of a map `M` to the vertex of `F ≫ M`. -/
theorem pre_app_homVertexEquiv {A B : SSet.{u}} (F : B ⟶ A) (C : SSet.{u}) (M : A ⟶ C) :
    ((MonoidalClosed.pre F).app C).app _ (homVertexEquiv A C M) = homVertexEquiv B C (F ≫ M) :=
  rfl

/-- The map that the restriction along `F` of a vertex of the simplicial set of maps stands
for is the composite of `F` with the map that the vertex stands for. -/
theorem homVertexEquiv_symm_pre_app {A B : SSet.{u}} (F : B ⟶ A) (C : SSet.{u})
    (x : ((ihom A).obj C) _⦋0⦌) :
    (homVertexEquiv B C).symm (((MonoidalClosed.pre F).app C).app _ x) =
      F ≫ (homVertexEquiv A C).symm x :=
  (Equiv.symm_apply_eq _).2 ((congrArg (((MonoidalClosed.pre F).app C).app _)
    ((homVertexEquiv A C).apply_symm_apply x).symm).trans (pre_app_homVertexEquiv F C _))

/-- Restriction along a map `F` sends the fibre over the vertex of a map `π`, for the map
given by composition with `q`, into the fibre over the vertex of `F ≫ π`. -/
theorem image_fibre_pre_le {A B N : SSet.{u}} (F : B ⟶ A) (q : C ⟶ N) (π : A ⟶ N) :
    (fibre ((ihom A).map q) (homVertexEquiv A N π)).image ((MonoidalClosed.pre F).app C) ≤
      fibre ((ihom B).map q) (homVertexEquiv B N (F ≫ π)) := by
  refine (Subcomplex.image_le_iff _ _ _).2 ?_
  intro Δ s hs
  obtain ⟨f, hf⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1 hs
  refine (Subcomplex.mem_ofSimplex_obj_iff _ _).2 ⟨f, ?_⟩
  have h2 : ((ihom B).map q).app Δ (((MonoidalClosed.pre F).app C).app Δ s) =
      ((MonoidalClosed.pre F).app N).app Δ (((ihom A).map q).app Δ s) :=
    (congrArg (fun φ => φ.app Δ s) ((MonoidalClosed.pre F).naturality q)).symm
  refine Eq.trans ?_ h2.symm
  rw [← hf]
  exact (congrArg (((ihom B).obj N).map f.op) (pre_app_homVertexEquiv F N π).symm).trans
    (NatTrans.naturality_apply ((MonoidalClosed.pre F).app N) f.op _).symm

/-- A map of simplicial sets that sends the vertices in `P` to vertices in `Q` sends the full
simplicial subset spanned by `P` into the one spanned by `Q`. -/
theorem image_fullSubcomplex_le {X Y : SSet.{u}} (φ : X ⟶ Y) {P : Set (X _⦋0⦌)}
    {Q : Set (Y _⦋0⦌)} (h : ∀ x ∈ P, φ.app _ x ∈ Q) :
    (fullSubcomplex X P).image φ ≤ fullSubcomplex Y Q := by
  refine (Subcomplex.image_le_iff _ _ _).2 ?_
  intro Δ s hs v
  have h1 := h _ (hs v)
  rwa [NatTrans.naturality_apply] at h1

/-- Restriction along a map `F` from `B` to `A` sends the simplices over the vertex of `π` all
of whose vertices stand for maps with the property `P` to simplices over the vertex of `F ≫ π`
all of whose vertices stand for maps with the property `Q`, as soon as `F ≫ M` has the
property `Q` for every map `M` with the property `P`. -/
theorem image_fibre_inf_fullSubcomplex_pre_le {A B N : SSet.{u}} (F : B ⟶ A) (q : C ⟶ N)
    (π : A ⟶ N) {P : (A ⟶ C) → Prop} {Q : (B ⟶ C) → Prop} (h : ∀ M, P M → Q (F ≫ M)) :
    (fibre ((ihom A).map q) (homVertexEquiv A N π) ⊓
        fullSubcomplex ((ihom A).obj C) {x | P ((homVertexEquiv A C).symm x)}).image
        ((MonoidalClosed.pre F).app C) ≤
      fibre ((ihom B).map q) (homVertexEquiv B N (F ≫ π)) ⊓
        fullSubcomplex ((ihom B).obj C) {x | Q ((homVertexEquiv B C).symm x)} :=
  le_inf ((Subcomplex.image_monotone _ inf_le_left).trans (image_fibre_pre_le F q π))
    ((Subcomplex.image_monotone _ inf_le_right).trans (image_fullSubcomplex_le _ fun x hx =>
      (congrArg Q (homVertexEquiv_symm_pre_app F C x)).mpr (h _ hx)))

end HigherCat
