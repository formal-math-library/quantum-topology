import Canon.Lemmas.FoundationalLemmas.SigmaInfinity.SolutionSet
import Canon.Lemmas.FoundationalLemmas.SigmaInfinity.SquareReplacement
import Canon.Lemmas.FoundationalLemmas.SigmaInfinity.SubdiagramSaturation
import Canon.Lemmas.InfinityCat.LocalObjects.LocalEquivalence

/-!
# Small subdiagrams of spectrum diagrams of spaces

Each pullback square of spaces is joined by a cylinder of equivalences to a strict fibre square of
Kan fibrations.  In a small shape that carries the diagram and all these cylinders, subobjects
that keep contractible values, equivalences, fibrations and fibre products cut out a spectrum
diagram, and they can be chosen of bounded size around given seeds.

## Main results

* `exists_bounded_spectrumDiagrams`.
-/

universe w u

open CategoryTheory Simplicial SimplicialCategory MonoidalCategory CartesianMonoidalCategory
  Opposite SSet InfinityCat CoherentNerve CoherentNerve.Subdiagram
open InfinityFoundations (spectrumDiagrams bandSquare)

noncomputable section

namespace FoundationalLemmas.SigmaInfinity

attribute [local instance 2000] Preorder.smallCategory

/-- The cylinder on the square. -/
abbrev squareCylinder : SSet.{w} := ((Δ[1] : SSet.{w}) ⊗ Δ[1]) ⊗ Δ[1]

/-- A shape beside countably many cylinders on the square. -/
def withSquareCylinders (B : SSet.{w}) : SSet.{w} where
  obj n := B.obj n ⊕ ℕ × squareCylinder.{w}.obj n
  map θ := ↾(Sum.map (B.map θ) (Prod.map id (squareCylinder.{w}.map θ)))
  map_id n := by
    ext (x | ⟨k, x⟩)
    · exact congrArg Sum.inl (Functor.map_id_apply B n x)
    · exact congrArg (fun y => Sum.inr (k, y)) (Functor.map_id_apply squareCylinder.{w} n x)
  map_comp θ θ' := by
    ext (x | ⟨k, x⟩)
    · exact congrArg Sum.inl (Functor.map_comp_apply B θ θ' x)
    · exact congrArg (fun y => Sum.inr (k, y))
        (Functor.map_comp_apply squareCylinder.{w} θ θ' x)

namespace withSquareCylinders

variable {B Y : SSet.{w}}

/-- The shape. -/
def incl : B ⟶ withSquareCylinders B where
  app _ := ↾Sum.inl

/-- The cylinders. -/
def cylinderIncl (k : ℕ) : squareCylinder.{w} ⟶ withSquareCylinders B where
  app _ := ↾fun x => Sum.inr (k, x)

/-- A diagram on the shape and diagrams on the cylinders together. -/
def desc (p : B ⟶ Y) (H : ℕ → (squareCylinder.{w} ⟶ Y)) : withSquareCylinders B ⟶ Y where
  app n := ↾Sum.elim (p.app n) (fun x => (H x.1).app n x.2)
  naturality n n' θ := by
    ext (x | ⟨k, x⟩)
    · exact NatTrans.naturality_apply p θ x
    · exact NatTrans.naturality_apply (H k) θ x

/-- The shape has small sets of simplices if the given one has. -/
theorem small_obj {B : SSet.{u + 1}} (hB : ∀ n, Small.{u} (B.obj n)) (n : SimplexCategoryᵒᵖ) :
    Small.{u} ((withSquareCylinders B).obj n) := by
  have := hB n
  have := InfinityCat.small_obj_stdSimplex.{u, u + 1} 1 n
  have : Small.{u} (squareCylinder.{u + 1}.obj n) :=
    inferInstanceAs (Small.{u} (((Δ[1] : SSet.{u + 1}).obj n × (Δ[1] : SSet.{u + 1}).obj n) ×
      (Δ[1] : SSet.{u + 1}).obj n))
  exact inferInstanceAs (Small.{u} (B.obj n ⊕ ℕ × squareCylinder.{u + 1}.obj n))

end withSquareCylinders

open withSquareCylinders

/-- A small set of Kan complexes bounds subdiagrams of spectrum diagrams of spaces around
`I`-indexed seeds that are again spectrum diagrams. -/
theorem exists_bounded_spectrumDiagrams (I : Type u) :
    ∃ V : Set InfinityCat.Kan.{u}, Small.{u} V ∧
      ∀ p : nerve InfinityCat.Band.{u + 1} ⊗ Δ[1] ⟶ SimplicialNerve InfinityCat.Kan.{u},
        diagramVertex p ∈ (spectrumDiagrams infinityCategoryOfSpaces.{u}).obj (op ⦋0⦌) →
        ∀ s : I → Element p, ∃ (F : Family p) (hF : F.IsClosed),
          (∀ a, F.obj a ∈ V) ∧ (∀ a e, Function.Injective ((F.hom a).hom.app e)) ∧
            (∀ i, s i ∈ F.image) ∧ diagramVertex (diagramMap hF) ∈
              (spectrumDiagrams infinityCategoryOfSpaces.{u}).obj (op ⦋0⦌) := by
  obtain ⟨V, hV, key⟩ := exists_bounded_subobjects
    (withSquareCylinders (nerve InfinityCat.Band.{u + 1} ⊗ Δ[1]))
    (small_obj small_bandCylinder) I
  refine ⟨V, hV, fun p hp s => ?_⟩
  have hp' := (InfinityCat.vertex_mem_fullSubcomplex_iff _).1 hp
  simp only [Set.mem_ofPred_eq, homOfVertex_diagramVertex_eq] at hp'
  obtain ⟨hend, hsq⟩ := hp'
  choose S H hS h₀ h₁ hH using fun k => exists_fibrantPullback_cylinder
    (bandSquare k ≫ p) (hsq k).2.2
  let q : withSquareCylinders (nerve InfinityCat.Band.{u + 1} ⊗ Δ[1]) ⟶
      SimplicialNerve InfinityCat.Kan.{u} := desc p H
  obtain ⟨A, ι, hι, hV, hq, hs, hcontr, hrestr, hkeep, hpb⟩ :=
    key q fun i => ⟨incl.app _ (s i).1, (s i).2⟩
  have hp₀ : (objectFamily A ι p).IsClosed :=
    (show incl ≫ q = p from rfl) ▸ hq.comap incl
  have hHk : ∀ k, (objectFamily A ι (H k)).IsClosed := fun k =>
    (show cylinderIncl k ≫ q = H k from rfl) ▸ hq.comap (cylinderIncl k)
  refine ⟨objectFamily A ι p, hp₀, fun a => hV (incl.app _ a), fun a => hι _, hs, ?_⟩
  have hterm : ∀ v, IsHomTerminal infinityCategoryOfSpaces.{u} (p.app _ v) →
      IsHomTerminal infinityCategoryOfSpaces.{u} ((diagramMap hp₀).app _ v) := by
    intro v hv
    have hobj : InfinityCat.vertexKan ((diagramMap hp₀).app _ v) = A (objAt p v) :=
      objAt_diagramMap hp₀ v
    refine (isHomTerminal_iff_exists_contraction _).2 ?_
    exact hobj.symm ▸ hcontr (incl.app _ v) ((isHomTerminal_iff_exists_contraction _).1 hv)
  have heq : ∀ {X Y : InfinityCat.Kan.{u}} {g g' : A X ⟶ A Y}, g ≫ ι Y = g' ≫ ι Y → g = g' := by
    intro X Y g g' h
    refine ObjectProperty.hom_ext _ ?_
    ext e z
    exact hι Y e (congrArg (fun φ : A X ⟶ Y => φ.hom.app e z) h)
  refine (InfinityCat.vertex_mem_fullSubcomplex_iff _).2 ?_
  simp only [Set.mem_ofPred_eq, homOfVertex_diagramVertex_eq]
  refine ⟨fun b => hterm _ (hend b), fun k => ⟨hterm _ (hsq k).1, hterm _ (hsq k).2.1, ?_⟩⟩
  -- the strict square and its subobjects
  have hocc : ∀ {c c' : Fin 2 × Fin 2} (h : c ≤ c'), Occurs q ((S k).map (homOfLE h)) := by
    intro c c' h
    have ho := occurs_strictSquare (S k) h
    rw [← h₁ k] at ho
    exact Occurs.of_comp (g := ι₁ ≫ cylinderIncl k) ho
  choose r hr using fun (c c' : Fin 2 × Fin 2) (f : c ⟶ c') =>
    hrestr ((S k).map f) (by
      rw [Subsingleton.elim f (homOfLE (leOfHom f))]
      exact hocc _)
  let S' : Fin 2 × Fin 2 ⥤ InfinityCat.Kan.{u} :=
    { obj := fun c => A ((S k).obj c)
      map := fun {c c'} f => r c c' f
      map_id := fun c => heq (by rw [hr, Category.id_comp, (S k).map_id, Category.comp_id])
      map_comp := fun {c c' c''} f g => heq (by
        rw [hr, Category.assoc, hr, ← Category.assoc, hr, Category.assoc, (S k).map_comp]) }
  have hrk : ∀ {c c' : Fin 2 × Fin 2} (h : c ≤ c'),
      S'.map (homOfLE h) ≫ ι _ = ι _ ≫ (S k).map (homOfLE h) := fun h => hr _ _ _
  have hS' : IsFibrantPullback S' :=
    ⟨hpb (hocc _) (hocc _) (hS k).isPullback (hrk _) (hrk _) (hrk _) (hrk _),
      (hkeep _ _ (hocc _) (hrk _)).2 (hS k).fibration_right,
      (hkeep _ _ (hocc _) (hrk _)).2 (hS k).fibration_bottom⟩
  -- the cylinder
  have hs₀ : (objectFamily A ι (bandSquare k ≫ p)).IsClosed := hp₀.comap (bandSquare k)
  have hs₁ : (objectFamily A ι (CoherentNerve.strictSquare (S k))).IsClosed :=
    (h₁ k) ▸ (hHk k).comap ι₁
  refine (isPullbackSquare_iff_of_cylinder (diagramMap (hHk k))
    ((comp_diagramMap_objectFamily ι₀ (h₀ k) (hHk k) hs₀).trans
      (comp_diagramMap_objectFamily (bandSquare k) rfl hp₀ hs₀).symm)
    ((comp_diagramMap_objectFamily ι₁ (h₁ k) (hHk k) hs₁).trans
      (diagramMap_strictSquare (S' := S') hs₁ (fun _ => rfl) fun {c c'} f => ?_))
    (fun i j => ?_)).2 (isPullbackSquare_strictSquare hS')
  · simp only [eqToHom_refl, Category.id_comp]
    exact hr c c' f
  · let σ₀ : squareCylinder.{u + 1} _⦋1⦌ :=
      SSet.yonedaEquiv (lift (SSet.const (unitSquareVertex i j)) (𝟙 Δ[1]))
    have hσ := hH k i j
    rw [SSet.yonedaEquiv_comp] at hσ ⊢
    obtain ⟨f, hf₁, hf₂⟩ := edgeMap_diagramMap (hHk k) σ₀
    rw [hf₁]
    refine (hkeep (edgeHom (H k) σ₀) f (Occurs.of_comp (g := cylinderIncl k) ⟨σ₀, rfl⟩)
      (ObjectProperty.hom_ext _ hf₂)).1 ?_
    exact edgeHom_of_edgeMap (fun g => IsHomotopyEquivalence g) (H k) σ₀ hσ

end FoundationalLemmas.SigmaInfinity

end
