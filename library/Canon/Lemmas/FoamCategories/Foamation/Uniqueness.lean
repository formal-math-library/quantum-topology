/-
Two foamations give isomorphic complexes of webs.
-/
import Canon.FoamCategories.LadderComplex
import Canon.Lemmas.FoamCategories.Foamation.ImageOfDiagram

/-!
# A foamation is determined by its values

The conditions on a foamation fix it on each category of 1-morphisms between two weights up to
natural isomorphism: on a summand they are the ladders, on a diagram the foam of the diagram, and
sums are carried to sums.

* `FoamCat.nonempty_natIso_of_images`: additive functors with these values are isomorphic.
* `FoamCat.IsFoamation.nonempty_image_iso`: two foamations carry a complex of the completed
  categorified quantum group to isomorphic complexes.
-/

universe u

open CategoryTheory CategoryTheory.Bicategory PresentedBicategory KacMoody

noncomputable section

namespace FoamCat

section Mat

variable {C : Type*} [Category C] [Preadditive C] {D : Type*} [Category D] [Preadditive D]

open Limits in
/-- Additive functors on formal sums that agree naturally on the summands are isomorphic. -/
theorem nonempty_iso_of_embedding {F G : Mat_ C ⥤ D} [F.Additive] [G.Additive]
    (α : ∀ X : C, F.obj ((Mat_.embedding C).obj X) ≅ G.obj ((Mat_.embedding C).obj X))
    (hα : ∀ (X Y : C) (φ : X ⟶ Y), F.map ((Mat_.embedding C).map φ) ≫ (α Y).hom =
      (α X).hom ≫ G.map ((Mat_.embedding C).map φ)) : Nonempty (F ≅ G) := by
  classical
  let p (M : Mat_ C) (i : M.ι) : M ⟶ (Mat_.embedding C).obj (M.X i) :=
    (Mat_.isoBiproductEmbedding M).hom ≫ biproduct.π _ i
  let q (M : Mat_ C) (i : M.ι) : (Mat_.embedding C).obj (M.X i) ⟶ M :=
    biproduct.ι (fun i => (Mat_.embedding C).obj (M.X i)) i ≫ (Mat_.isoBiproductEmbedding M).inv
  have total : ∀ M : Mat_ C, ∑ i, p M i ≫ q M i = 𝟙 M := fun M => by
    simp only [p, q, Category.assoc, ← Preadditive.comp_sum]
    simp only [← Category.assoc (biproduct.π _ _), ← Preadditive.sum_comp, biproduct.total,
      Category.id_comp]
    exact (Mat_.isoBiproductEmbedding M).hom_inv_id
  have diag : ∀ (M : Mat_ C) (i j : M.ι), q M i ≫ p M j =
      if h : i = j then eqToHom (congrArg (fun l => (Mat_.embedding C).obj (M.X l)) h) else 0 :=
    fun M i j => by
    simp only [p, q, Category.assoc, Iso.inv_hom_id_assoc, biproduct.ι_π]
  have full : ∀ (X Y : C) (g : (Mat_.embedding C).obj X ⟶ (Mat_.embedding C).obj Y),
      F.map g ≫ (α Y).hom = (α X).hom ≫ G.map g := fun X Y g => by
    obtain ⟨φ, rfl⟩ := (Mat_.embedding C).map_surjective g
    exact hα X Y φ
  let c (M : Mat_ C) : F.obj M ⟶ G.obj M :=
    ∑ i, F.map (p M i) ≫ (α (M.X i)).hom ≫ G.map (q M i)
  let d (M : Mat_ C) : G.obj M ⟶ F.obj M :=
    ∑ i, G.map (p M i) ≫ (α (M.X i)).inv ≫ F.map (q M i)
  have hc : ∀ (M : Mat_ C) (i : M.ι), c M ≫ G.map (p M i) = F.map (p M i) ≫ (α (M.X i)).hom :=
    fun M i => by
      rw [Preadditive.sum_comp, Finset.sum_eq_single i]
      · simp [← G.map_comp, diag]
      · intro j _ hj
        simp [← G.map_comp, diag, hj]
      · simp
  have hd : ∀ (M : Mat_ C) (i : M.ι), F.map (q M i) ≫ c M = (α (M.X i)).hom ≫ G.map (q M i) :=
    fun M i => by
      rw [Preadditive.comp_sum, Finset.sum_eq_single i]
      · simp [← F.map_comp_assoc, diag]
      · intro j _ hj
        simp [← F.map_comp_assoc, diag, Ne.symm hj]
      · simp
  refine ⟨NatIso.ofComponents (fun M => ⟨c M, d M, ?_, ?_⟩) fun {M N} f => ?_⟩
  · rw [Preadditive.comp_sum]
    simp only [reassoc_of% (hc M), Iso.hom_inv_id_assoc, ← F.map_comp, ← F.map_sum, total, F.map_id]
  · rw [Preadditive.sum_comp]
    simp only [Category.assoc, hd M, Iso.inv_hom_id_assoc, ← G.map_comp, ← G.map_sum, total,
      G.map_id]
  · dsimp
    calc F.map f ≫ c N = ∑ i, F.map (p M i) ≫ F.map (q M i ≫ f) ≫ c N := by
          simp only [← F.map_comp_assoc, ← Category.assoc (p M _), ← Preadditive.sum_comp,
            ← F.map_sum, total, Category.id_comp]
      _ = ∑ i, F.map (p M i) ≫ (α (M.X i)).hom ≫ G.map (q M i ≫ f) := by
          refine Finset.sum_congr rfl fun i _ => congrArg (F.map (p M i) ≫ ·) ?_
          rw [Preadditive.comp_sum]
          have e : ∀ j, F.map (q M i ≫ f) ≫ F.map (p N j) ≫ (α (N.X j)).hom ≫ G.map (q N j) =
              (α (M.X i)).hom ≫ G.map ((q M i ≫ f ≫ p N j) ≫ q N j) := fun j => by
            rw [← F.map_comp_assoc]
            refine ((Category.assoc _ _ _).symm.trans
              (congrArg (· ≫ G.map (q N j)) (full _ _ ((q M i ≫ f) ≫ p N j)))).trans ?_
            simp [Category.assoc]
          simp only [e, ← Preadditive.comp_sum, ← G.map_sum, Category.assoc, total,
            Category.comp_id]
      _ = c M ≫ G.map f := by
          simp [c, Preadditive.sum_comp, Category.assoc]

end Mat

variable {k : Type u} [CommRing k] {n m : ℕ} {lam mu : Fin m → ℤ} {A B : NFoam k n}

/-- The isomorphisms of the values of `F` on words with ladders carry each diagram to its foam. -/
def HasDiagramImages (F : (glWeight k lam ⟶ glWeight k mu) ⥤ (A ⟶ B))
    (ι : ∀ w (hw : wordAct (act (glRoot m)) w lam = mu) (t : ℤ),
      F.obj (glWord k w lam mu hw t) ≅ webSum A B (rungWord n w lam) t) : Prop :=
  ∀ x y hx hy (s t : ℤ) (γ : GlCell k m), γ ∈ glCells k lam x y →
    γ ∈ PreCell.homogeneousPart k (glDegree m) (s - t) →
      (ι x hx s).inv ≫ F.map (glMatrix γ (glWord k x lam mu hx s) (glWord k y lam mu hy t)) ≫
          (ι y hy t).hom =
        foamMatrix (diagramFoam n k lam γ) (webSum A B (rungWord n x lam) s)
          (webSum A B (rungWord n y lam) t)

/-- Additive functors with the ladders and foams of diagrams as values are isomorphic. -/
theorem nonempty_natIso_of_images {F G : (glWeight k lam ⟶ glWeight k mu) ⥤ (A ⟶ B)}
    [F.Additive] [G.Additive] {ι : ∀ w (hw : wordAct (act (glRoot m)) w lam = mu) (t : ℤ),
      F.obj (glWord k w lam mu hw t) ≅ webSum A B (rungWord n w lam) t}
    {κ : ∀ w (hw : wordAct (act (glRoot m)) w lam = mu) (t : ℤ),
      G.obj (glWord k w lam mu hw t) ≅ webSum A B (rungWord n w lam) t}
    (hι : HasDiagramImages F ι) (hκ : HasDiagramImages G κ) : Nonempty (F ≅ G) := by
  let C := FormalSums.as (C := Shifted (CategorifiedGl.Diagrams k m)) (glWeight k lam) ⟶
    FormalSums.as (C := Shifted (CategorifiedGl.Diagrams k m)) (glWeight k mu)
  let F' : Mat_ C ⥤ (A ⟶ B) := F
  let G' : Mat_ C ⥤ (A ⟶ B) := G
  have : F'.Additive := inferInstanceAs F.Additive
  have : G'.Additive := inferInstanceAs G.Additive
  let α : ∀ X : C, (Mat_.embedding C ⋙ F').obj X ≅ (Mat_.embedding C ⋙ G').obj X := fun X =>
    ι X.1.1 X.1.2 X.2 ≪≫ (κ X.1.1 X.1.2 X.2).symm
  suffices h : ∀ (X Y : C) (φ : X ⟶ Y), F'.map ((Mat_.embedding C).map φ) ≫ (α Y).hom =
      (α X).hom ≫ G'.map ((Mat_.embedding C).map φ) by
    exact nonempty_iso_of_embedding (F := F') (G := G') α h
  intro X Y φ
  obtain ⟨γ, hγ, hγd, he⟩ := Hom₂.mem_degree_iff.1 φ.2
  have hm : (Mat_.embedding _).map φ = glMatrix γ (glWord k X.1.1 lam mu X.1.2 X.2)
      (glWord k Y.1.1 lam mu Y.1.2 Y.2) := Mat_.hom_ext _ _ fun p q => Subtype.ext
    ((glMatrix_glWord_apply X.1.2 Y.1.2 hγ hγd p q).trans he).symm
  have h := (hι _ _ X.1.2 Y.1.2 X.2 Y.2 γ hγ hγd).trans
    (hκ _ _ X.1.2 Y.1.2 X.2 Y.2 γ hγ hγd).symm
  rw [← hm] at h
  rw [Iso.inv_comp_eq] at h
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (κ Y.1.1 Y.1.2 Y.2).inv) h).trans ?_)
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  exact (Category.assoc _ _ _).symm

/-- Equal end points and isomorphic functors give isomorphic complexes of images. -/
theorem nonempty_image_iso_of_images {A' B' : NFoam k n} (hA : A = A') (hB : B = B')
    (F : (glWeight k lam ⟶ glWeight k mu) ⥤ (A ⟶ B))
    (G : (glWeight k lam ⟶ glWeight k mu) ⥤ (A' ⟶ B')) [F.Additive] [G.Additive]
    {ι : ∀ w (hw : wordAct (act (glRoot m)) w lam = mu) (t : ℤ),
      F.obj (glWord k w lam mu hw t) ≅ webSum A B (rungWord n w lam) t}
    {κ : ∀ w (hw : wordAct (act (glRoot m)) w lam = mu) (t : ℤ),
      G.obj (glWord k w lam mu hw t) ≅ webSum A' B' (rungWord n w lam) t}
    (hι : HasDiagramImages F ι) (hκ : HasDiagramImages G κ)
    [((Idempotents.functorExtension₂ _ _).obj F).Additive]
    [((Idempotents.functorExtension₂ _ _).obj G).Additive]
    (K : CochainComplex (GlCompletedHom (k := k) lam mu) ℤ)
    (L : BoundedHomComplex (LocalIdempotentCompletion.of A) (LocalIdempotentCompletion.of B))
    (L' : BoundedHomComplex (LocalIdempotentCompletion.of A') (LocalIdempotentCompletion.of B'))
    (hL : L.1 = (((Idempotents.functorExtension₂ _ _).obj F).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj K)
    (hL' : L'.1 = (((Idempotents.functorExtension₂ _ _).obj G).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj K) :
    Nonempty ((castHomComplex (congrArg LocalIdempotentCompletion.of hA)
      (congrArg LocalIdempotentCompletion.of hB) L).1 ≅ L'.1) := by
  subst hA hB
  obtain ⟨e⟩ := nonempty_natIso_of_images hι hκ
  exact ⟨eqToIso hL ≪≫ (NatIso.mapHomologicalComplex
    ((Idempotents.functorExtension₂ _ _).mapIso e) (ComplexShape.up ℤ)).app K ≪≫ eqToIso hL'.symm⟩

/-- Two foamations send a weight to the same object. -/
theorem IsFoamation.obj_eq {Φ Ψ : Pseudofunctor (CategorifiedGl k m) (NFoam k n)}
    (hΦ : IsFoamation n Φ) (hΨ : IsFoamation n Ψ) (nu : Fin m → ℤ) :
    completedObj Φ nu = completedObj Ψ nu :=
  congrArg LocalIdempotentCompletion.of ((hΦ.obj_weight nu).trans (hΨ.obj_weight nu).symm)

/-- Two foamations carry a complex between two weights to isomorphic complexes. -/
theorem IsFoamation.nonempty_image_iso
    {Φ Ψ : Pseudofunctor (CategorifiedGl k m) (NFoam k n)}
    (hΦ : IsFoamation n Φ) (hΨ : IsFoamation n Ψ)
    (K : CochainComplex (GlCompletedHom (k := k) lam mu) ℤ)
    (L : BoundedHomComplex (completedObj Φ lam) (completedObj Φ mu))
    (L' : BoundedHomComplex (completedObj Ψ lam) (completedObj Ψ mu))
    (hL : haveI := completedFunctor_additive Φ hΦ.additive lam mu
      L.1 = ((completedFunctor Φ lam mu).mapHomologicalComplex (ComplexShape.up ℤ)).obj K)
    (hL' : haveI := completedFunctor_additive Ψ hΨ.additive lam mu
      L'.1 = ((completedFunctor Ψ lam mu).mapHomologicalComplex (ComplexShape.up ℤ)).obj K) :
    Nonempty ((castHomComplex (hΦ.obj_eq hΨ lam) (hΦ.obj_eq hΨ mu) L).1 ≅ L'.1) := by
  obtain ⟨ι, hι⟩ := hΦ.exists_isCoherent
  obtain ⟨κ, hκ⟩ := hΨ.exists_isCoherent
  have := hΦ.additive (glWeight k lam) (glWeight k mu)
  have := hΨ.additive (glWeight k lam) (glWeight k mu)
  have := completedFunctor_additive Φ hΦ.additive lam mu
  have := completedFunctor_additive Ψ hΨ.additive lam mu
  have : ((Idempotents.functorExtension₂ _ _).obj
      (Φ.mapFunctor (glWeight k lam) (glWeight k mu))).Additive :=
    completedFunctor_additive Φ hΦ.additive lam mu
  have : ((Idempotents.functorExtension₂ _ _).obj
      (Ψ.mapFunctor (glWeight k lam) (glWeight k mu))).Additive :=
    completedFunctor_additive Ψ hΨ.additive lam mu
  exact nonempty_image_iso_of_images ((hΦ.obj_weight lam).trans (hΨ.obj_weight lam).symm)
    ((hΦ.obj_weight mu).trans (hΨ.obj_weight mu).symm) (Φ.mapFunctor _ _) (Ψ.mapFunctor _ _)
    (ι := fun w hw t => ι w lam mu hw t) (κ := fun w hw t => κ w lam mu hw t)
    (fun x y hx hy s t γ hγ hγd => (isImage_diagramFoam hι hx hy hγ hγd).2.2)
    (fun x y hx hy s t γ hγ hγd => (isImage_diagramFoam hκ hx hy hγ hγd).2.2) K L L' hL hL'

end FoamCat

end
