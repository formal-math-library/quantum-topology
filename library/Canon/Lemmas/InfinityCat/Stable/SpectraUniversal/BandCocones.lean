import Canon.Lemmas.InfinityCat.Colimit
import Canon.Lemmas.InfinityCat.ColimitHigher
import Canon.Lemmas.InfinityCat.HomInitialStronglyInitial
import Canon.Lemmas.InfinityCat.OperadicNervePostcomp
import Canon.Lemmas.InfinityCat.Stable.SpectraUniversal.BandUniverse
import Canon.Lemmas.InfinityCat.Stable.SpectraUniversal.SpectrumDiagrams
import Canon.Lemmas.InfinityCat.Stable.SquareDuality

/-!
# The cocones that cut out spectrum diagrams

Read backwards, a diagram on the cylinder of the band is a spectrum diagram exactly when it
carries a small family of cocones on the opposite of that cylinder to colimit cocones: the empty
cocones at the end `0` and at the corners, and the cocones on spans that the squares give.

## Main results

* `InfinityFoundations.exists_bandCocones`: in the universe above the small one and in larger ones.
-/

universe v w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet

noncomputable section

namespace InfinityFoundations

open InfinityCat (Band)

/-- The reversal of squares is natural. -/
theorem opSquare_comp {X Y : SSet.{u}} (z : (Δ[1] ⊗ Δ[1] : SSet.{u}) ⟶ X) (F : X ⟶ Y) :
    InfinityCat.opSquare (z ≫ F) = InfinityCat.opSquare z ≫ opFunctor.map F := by
  simp only [InfinityCat.opSquare, Functor.map_comp, Category.assoc]

/-- A vertex is terminal exactly when it is strongly initial in the opposite. -/
theorem isHomTerminal_iff_isStronglyInitial_op {X : SSet.{u}} [Quasicategory X] (v : X _⦋0⦌) :
    IsHomTerminal X v ↔ InfinityCat.IsStronglyInitial (opObjEquiv.symm v : X.op _⦋0⦌) := by
  have : Quasicategory X.op := JoyalHorn.quasicategory_op
  rw [isHomTerminal_iff_isHomInitial_op]
  exact ⟨InfinityCat.isStronglyInitial_of_isHomInitial, fun h => h.isHomInitial⟩

/-- An empty cocone is a colimit cocone in the opposite exactly when its apex is terminal. -/
theorem isColimitCocone_iff_isHomTerminal_of_isEmpty {O X : SSet.{u}} [Quasicategory X]
    [IsEmpty (O _⦋0⦌)] (g : O ⊗ Δ[1] ⟶ X.op) (v : X _⦋0⦌) :
    InfinityCat.IsColimitCocone g (opObjEquiv.symm v) ↔ IsHomTerminal X v :=
  (InfinityCat.isColimitCocone_iff_isStronglyInitial_of_isEmpty g _).trans
    (isHomTerminal_iff_isStronglyInitial_op v).symm

/-- A square of the band goes to a pullback square exactly when the collapsed reversed square is
a colimit cocone in the opposite. -/
theorem isColimitCocone_opSquare_iff {X : SSet.{u}} [Quasicategory X]
    (G : nerve Band.{u} ⊗ Δ[1] ⟶ X) (k : ℕ) :
    InfinityCat.IsColimitCocone
        ((InfinityCat.spanCollapse ≫ InfinityCat.opSquare (bandSquare k)) ≫ opFunctor.map G)
        ((opFunctor.map G).app _
          ((InfinityCat.opSquare (bandSquare k)).app _ (unitSquareVertex 1 1))) ↔
      IsPullbackSquare ((unitSquareTriangle 0 1).map (bandSquare k ≫ G))
        ((unitSquareTriangle 1 0).map (bandSquare k ≫ G)) := by
  have : Quasicategory X.op := JoyalHorn.quasicategory_op
  rw [InfinityCat.isPullbackSquare_iff_opSquare,
    InfinityCat.isPushoutSquare_iff_isColimitCocone, opSquare_comp, Category.assoc]
  rfl

/-- **The cocones that cut out spectrum diagrams**, in the universe above the small one and in
every larger one. -/
theorem exists_bandCocones :
    ∃ (ι : Type (w + 1)) (U : ι → SSet.{w + 1})
      (h : ∀ i, U i ⊗ Δ[1] ⟶ (nerve Band.{w + 1} ⊗ Δ[1]).op)
      (x : ι → (nerve Band.{w + 1} ⊗ Δ[1]).op _⦋0⦌),
      Small.{w} ι ∧ (∀ i n, Small.{w} ((U i).obj n)) ∧
        (∀ i, ι₁ ≫ h i = SSet.const (x i)) ∧
        (∀ (X : SSet.{w + 1}) [Quasicategory X] (G : nerve Band.{w + 1} ⊗ Δ[1] ⟶ X),
          (∀ i, InfinityCat.IsColimitCocone (h i ≫ opFunctor.map G)
              ((opFunctor.map G).app _ (x i))) ↔
            diagramVertex G ∈ (spectrumDiagrams X).obj (op ⦋0⦌)) ∧
        ∀ (X : SSet.{max (w + 1) v}) [Quasicategory X]
          (G : nerve Band.{max (w + 1) v} ⊗ Δ[1] ⟶ X),
          (∀ i, InfinityCat.IsColimitCocone
              (InfinityCat.uliftCylinder.{v} (h i) ≫ bandOpIso.{v, w + 1}.hom ≫ opFunctor.map G)
              ((opFunctor.map G).app _ (bandOpIso.{v, w + 1}.hom.app _ (ULift.up (x i))))) ↔
            diagramVertex G ∈ (spectrumDiagrams X).obj (op ⦋0⦌) := by
  let B := nerve Band.{w + 1} ⊗ Δ[1]
  let O : SSet.{w + 1} := ((⊥ : (Δ[0] : SSet.{w + 1}).Subcomplex) : SSet.{w + 1})
  have hO : ∀ n, IsEmpty (O.obj n) := fun n => ⟨fun s => s.2⟩
  have : IsEmpty ((O ⊗ Δ[1]) _⦋0⦌) := ⟨fun s => (hO _).false s.1⟩
  obtain ⟨e⟩ := InfinityCat.nonempty_hom_of_isEmpty (X := O ⊗ Δ[1]) B.op
  let ι := (nerve Band.{w + 1}) _⦋0⦌ ⊕ (ULift.{w + 1} (ℕ × Fin 2) ⊕ ULift.{w + 1} ℕ)
  let U : ι → SSet.{w + 1} := Sum.elim (fun _ => O)
    (Sum.elim (fun _ => O) (fun _ => (Λ[2, 0] : SSet.{w + 1})))
  let z : ℕ → ((Δ[1] ⊗ Δ[1] : SSet.{w + 1}) ⟶ B.op) := fun k =>
    InfinityCat.opSquare (bandSquare k)
  let h : ∀ i, U i ⊗ Δ[1] ⟶ B.op := fun i => match i with
    | .inl _ => e
    | .inr (.inl _) => e
    | .inr (.inr ⟨k⟩) => InfinityCat.spanCollapse ≫ z k
  let x : ι → B.op _⦋0⦌ := fun i => match i with
    | .inl p => opObjEquiv.symm (p, stdSimplex.obj₀Equiv.symm 0)
    | .inr (.inl ⟨k, a⟩) => opObjEquiv.symm ((bandSquare k).app _ (unitSquareVertex a.rev a))
    | .inr (.inr ⟨k⟩) => (z k).app _ (unitSquareVertex 1 1)
  refine ⟨ι, U, h, x, ?_, ?_, ?_, fun X _ G => ?_, fun X _ G => ?_⟩
  · have : Countable ((nerve Band.{w + 1}) _⦋0⦌) :=
      Countable.of_equiv _ nerveEquiv.symm
    exact Countable.toSmall _
  · rintro (p | a | k) n
    · exact inferInstanceAs (Small.{w} (O.obj n))
    · exact inferInstanceAs (Small.{w} (O.obj n))
    · exact inferInstanceAs (Small.{w} ((Λ[2, 0] : SSet.{w + 1}).obj n))
  · have : IsEmpty (O _⦋0⦌) := hO _
    rintro (p | a | k)
    · exact InfinityCat.hom_ext_of_isEmpty_vertex (X := O) _ _
    · exact InfinityCat.hom_ext_of_isEmpty_vertex (X := O) _ _
    · exact InfinityCat.ι₁_spanCollapse_comp (z k.down)
  · have : Quasicategory X.op := JoyalHorn.quasicategory_op
    have : IsEmpty (O _⦋0⦌) := hO _
    have hempty : ∀ (g : O ⊗ Δ[1] ⟶ X.op) (v : X _⦋0⦌),
        InfinityCat.IsColimitCocone g (opObjEquiv.symm v) ↔ IsHomTerminal X v :=
      fun g v => isColimitCocone_iff_isHomTerminal_of_isEmpty g v
    rw [spectrumDiagrams, InfinityCat.vertex_mem_fullSubcomplex_iff]
    simp only [Set.mem_ofPred_eq, homOfVertex_diagramVertex_eq]
    refine ⟨fun hc => ⟨fun p =>
        (hempty _ _).1 (hc (.inl p)), fun k =>
      ⟨(hempty _ _).1 (hc (.inr (.inl ⟨k, 1⟩))),
        (hempty _ _).1 (hc (.inr (.inl ⟨k, 0⟩))),
        (isColimitCocone_opSquare_iff G k).1 (hc (.inr (.inr ⟨k⟩)))⟩⟩, ?_⟩
    rintro ⟨h₀, hk⟩ (p | ⟨⟨k, a⟩⟩ | k)
    · exact (hempty _ _).2 (h₀ p)
    · refine (hempty _ _).2 ?_
      fin_cases a
      · exact (hk k).2.1
      · exact (hk k).1
    · exact (isColimitCocone_opSquare_iff G k.down).2 (hk k.down).2.2
  · have : Quasicategory X.op := JoyalHorn.quasicategory_op
    have : IsEmpty ((uliftFunctor.{v}.obj O) _⦋0⦌) := ⟨fun s => (hO _).false s.down⟩
    have hempty : ∀ (g : uliftFunctor.{v}.obj O ⊗ Δ[1] ⟶ X.op) (v : X _⦋0⦌),
        InfinityCat.IsColimitCocone g (opObjEquiv.symm v) ↔ IsHomTerminal X v :=
      fun g v => isColimitCocone_iff_isHomTerminal_of_isEmpty g v
    have hsq : ∀ k, InfinityCat.IsColimitCocone
        (InfinityCat.uliftCylinder.{v} (InfinityCat.spanCollapse ≫ z k) ≫
          bandOpIso.{v, w + 1}.hom ≫ opFunctor.map G)
        ((opFunctor.map G).app _
          (bandOpIso.{v, w + 1}.hom.app _ (ULift.up ((z k).app _ (unitSquareVertex 1 1))))) ↔
        IsPullbackSquare ((unitSquareTriangle 0 1).map (bandSquare k ≫ G))
          ((unitSquareTriangle 1 0).map (bandSquare k ≫ G)) := fun k => by
      rw [bandOpIso_app_opSquare, ← Category.assoc, uliftCylinder_spanCollapse_bandSquare,
        Category.assoc,
        ← isColimitCocone_opSquare_iff]
      refine ⟨fun hc => ?_, fun hc => hc.iso_comp spanUliftIso⟩
      have h' := hc.iso_comp spanUliftIso.{v, w + 1}.symm
      rwa [Iso.symm_hom, ← comp_whiskerRight_assoc, Iso.inv_hom_id, id_whiskerRight,
        Category.id_comp] at h'
    rw [spectrumDiagrams, InfinityCat.vertex_mem_fullSubcomplex_iff]
    simp only [Set.mem_ofPred_eq, homOfVertex_diagramVertex_eq]
    have hv := bandOpIso_app_bandSquare.{v, w + 1}
    refine ⟨fun hc => ⟨fun p => ?_, fun k => ⟨?_, ?_,
        (hsq k).1 (hc (.inr (.inr ⟨k⟩)))⟩⟩, ?_⟩
    · refine (hempty
        (InfinityCat.uliftCylinder.{v} e ≫ bandOpIso.{v, w + 1}.hom ≫ opFunctor.map G) _).1 ?_
      have h' := hc (.inl (p ⋙ (bandMapInv_monotone.{v, w + 1}).functor))
      simp only [x] at h'
      exact h'
    · refine (hempty
        (InfinityCat.uliftCylinder.{v} e ≫ bandOpIso.{v, w + 1}.hom ≫ opFunctor.map G) _).1 ?_
      have h' := hc (.inr (.inl ⟨k, 1⟩))
      simp only [x, hv] at h'
      exact h'
    · refine (hempty
        (InfinityCat.uliftCylinder.{v} e ≫ bandOpIso.{v, w + 1}.hom ≫ opFunctor.map G) _).1 ?_
      have h' := hc (.inr (.inl ⟨k, 0⟩))
      simp only [x, hv] at h'
      exact h'
    rintro ⟨h₀, hk⟩ (p | ⟨⟨k, a⟩⟩ | k)
    · exact (hempty _ _).2
        (h₀ (p ⋙ (bandMap_monotone.{v, w + 1}).functor))
    · refine (congrArg (InfinityCat.IsColimitCocone _ ∘ (opFunctor.map G).app _)
        (hv k a.rev a)).mpr ((hempty _ _).2 ?_)
      fin_cases a
      · exact (hk k).2.1
      · exact (hk k).1
    · exact (hsq k.down).2 (hk k.down).2.2

end InfinityFoundations
