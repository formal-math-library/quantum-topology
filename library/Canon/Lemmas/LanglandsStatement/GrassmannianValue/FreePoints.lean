import Canon.Lemmas.LanglandsStatement.GrassmannianValue.PositionFunction
import Canon.Lemmas.SatakeTheory.Existence.Rigidity.SmoothRoots
import Canon.Lemmas.SatakeTheory.HeckeColourSheaf.TorusRoots

/-!
# Points of the Grassmannian of a torus with free roots

For a torus the relative determinants are trivial, so every point of the Grassmannian has a copy
with free roots.  Morphisms to it are those of the chains with maps of the roots to the algebra.  So
smooth locally every point has a morphism to one with free roots, and points with free roots of one
position over one rational point are related by morphisms.

## Main definitions and results

* `LanglandsStatement.freePoint`: the point with free roots;
* `LanglandsStatement.exists_hom_freePoint`: the morphisms to it;
* `LanglandsStatement.exists_hom_freePoint_freePoint`, `exists_smooth_hom_freePoint`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands InfinityCat HopfAlgebra LanglandsTheory
  SatakeTheory
open scoped TensorProduct

/-- The values of a semilinear form with square a surjective form generate the algebra. -/
theorem span_range_eq_top_of_mul {R W M : Type*} [CommRing R] [CommRing W] [AddCommGroup M]
    [Module R M] {σ : R →+* W} (r : M →ₛₗ[σ] W) {q : M ⊗[R] M →ₗ[R] R} (hq : Function.Surjective q)
    (h : ∀ x y, r x * r y = σ (q (x ⊗ₜ y))) : Submodule.span W (Set.range r) = ⊤ := by
  have key (t) : σ (q t) ∈ Submodule.span W (Set.range r) := by
    induction t with
    | zero => simp
    | add a b ha hb => simpa using add_mem ha hb
    | tmul x y => exact h x y ▸ Submodule.smul_mem _ (r x) (Submodule.subset_span ⟨y, rfl⟩)
  obtain ⟨t, ht⟩ := hq 1
  exact (Ideal.eq_top_iff_one _).2 (map_one σ ▸ ht ▸ key t)

namespace LanglandsStatement

open FactorisationOperation

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} {n : ℕ}

section FreePoint

variable [IsProper X.hom] (F : FreeRuns.{u, u + 1} k H X)

/-- The point of the Grassmannian with free roots. -/
abbrev freePoint (A : RootedGrassmannianPoint k H X n) : RootedGrassmannianPoint k H X n where
  point := F.rootedOf A.point.chain
  operation_eq := A.operation_eq
  frame := A.frame
  frame_proj := A.frame_proj

/-- A point with free roots is its own copy. -/
theorem freePoint_eq {A : RootedGrassmannianPoint k H X n}
    {C : ChainPoint.{u, u + 1} X (hopfGroup k H)} (h : A.point = F.rootedOf C) :
    freePoint F A = A := by
  obtain ⟨p, o, f, hf⟩ := A
  obtain rfl : p = F.rootedOf C := h
  rfl

end FreePoint

variable [IsAlgClosed k] [CharZero k] [ConnectedSpace (PrimeSpectrum H)]
  [IsSmoothProjectiveCurve X.hom] (F : FreeRuns.{u, u + 1} k H X)
  {A B : RootedGrassmannianPoint k H X n}

/-- Images of relative determinants along a morphism of chains are read on their values. -/
theorem isRunPushed_freeSquare (hH : IsReductive k H)
    {B C : ChainPoint.{u, u + 1} X (hopfGroup k H)} (φ : ChainPoint.Hom B C)
    {D : RootSet B.operation} {D' : RootSet C.operation} (h : RootSet.IsComap φ.operation D D')
    {a : B.RunDet D} {u v : C.algebra} (huv : u * v = φ.map.hom (F.line B D a)) :
    ChainPoint.IsRunPushed φ h a (F.freeSquare C D' (u ⊗ₜ v)) := by
  obtain ⟨p, -, hp⟩ := exists_runPushMap hH φ h
  have h₁ := F.line_of_isRunPushed φ h ((hp a (p a)).2 rfl)
  have h₂ := F.line_freeSquare C D' u v
  exact (hp _ _).2 ((F.line C D').injective (h₂.trans (huv.trans h₁.symm)))

/-- Morphisms to a chain with free roots. -/
theorem exists_rootedHom_rootedOf (hH : IsReductive k H) {P : RootedChainPoint.{u, u + 1} k H X}
    {C : ChainPoint.{u, u + 1} X (hopfGroup k H)} (φ : ChainPoint.Hom P.chain C)
    (hs : ∀ D₁ D₂ D₃ : RootSet P.chain.operation, ¬ RootSet.IsSplit D₁ D₂ D₃)
    (r : ∀ D, P.root D →ₛₗ[φ.map.hom.toRingHom] C.algebra)
    (hsq : ∀ D x y, r D x * r D y = φ.map.hom (F.line _ D (P.square D (x ⊗ₜ y)))) :
    ∃ f : P ⟶ F.rootedOf C, RootedChainPoint.Hom.chain f = φ := by
  have key {D D'} (h : RootSet.IsComap φ.operation D D') (x y : P.root D) :
      ChainPoint.IsRunPushed φ h (P.square D (x ⊗ₜ y)) (F.freeSquare C D' (r D x ⊗ₜ r D y)) :=
    isRunPushed_freeSquare F hH φ h (hsq D x y)
  exact ⟨{ chain := φ
           root := fun {D _} _ => r D
           span_root := fun {D _} _ => span_range_eq_top_of_mul (r D)
             (q := (F.line P.chain D).toLinearMap ∘ₗ P.square D)
             ((F.line P.chain D).surjective.comp (P.square_bijective D).2) (hsq D)
           root_square := key
           root_mul := fun _ _ _ h => (hs _ _ _ h).elim }, rfl⟩

/-- **Morphisms to a point with free roots** are those of the chains with maps of the roots to the
algebra. -/
theorem exists_hom_freePoint (hH : IsReductive k H)
    (φ : ChainPoint.Hom A.point.chain B.point.chain)
    (ho : φ.operation = eqToHom (A.operation_eq.trans B.operation_eq.symm))
    (hf : B.frame ≫ (ChainPoint.pushTorsor φ (L := Set.univ) (L' := Set.univ)
          (n := ChainPoint.startNode A.isHecke) (n' := ChainPoint.startNode B.isHecke)
          (start_le_lift A.isHecke B.isHecke A.not_precedes φ.operation)).hom =
        functionsTestHom X (ChainPoint.pushDiscHom φ (L := Set.univ) (L' := Set.univ)
          (Set.subset_univ _)) ≫ A.frame)
    (r : ∀ D, A.point.root D →ₛₗ[φ.map.hom.toRingHom] B.point.chain.algebra)
    (hsq : ∀ D x y, r D x * r D y = φ.map.hom (F.line _ D (A.point.square D (x ⊗ₜ y)))) :
    ∃ f : A ⟶ freePoint F B, f.hom.chain = φ := by
  obtain ⟨m, rfl⟩ := exists_rootedHom_rootedOf F hH φ (fun _ _ _ => not_isSplit) r hsq
  exact ⟨⟨m, ho, hf⟩, rfl⟩

/-- **The points with free roots of one position** are related by morphisms. -/
theorem exists_hom_freePoint_freePoint [IsCommMonObj (hopfGroup k H)] {Λ : Type u} [AddCommGroup Λ]
    [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {P : BorelTorus k H Λ} {l : Λ →+ ℤ} (hH : IsReductive k H)
    {A B : RootedGrassmannianPoint k H X 0} (g : A.point.chain.algebra ⟶ B.point.chain.algebra)
    (hp : ∀ i, B.point.chain.points i = testHom g ≫ A.point.chain.points
      (labelMap (eqToHom (A.operation_eq.trans B.operation_eq.symm)) i))
    (hA : HasPositionShape A P l) (hB : HasPositionShape B P l) :
    Nonempty (freePoint F A ⟶ freePoint F B) := by
  obtain ⟨f, ho, rfl⟩ := exists_chainHom_of_hasPositionShape P l g hp hA hB
  obtain ⟨s, hs, -⟩ := hA
  obtain ⟨φ, ho', hφ, hf⟩ := Tori.exists_framed_chainHom f ho hs
  obtain ⟨m, -⟩ := exists_hom_freePoint F (A := freePoint F A) (B := B) hH φ ho' hf
    (fun D => φ.map.hom.toRingHom.toSemilinearMap)
    fun D x y =>
      (map_mul φ.map.hom x y).symm.trans (congrArg φ.map.hom (F.line_freeSquare _ D x y).symm)
  exact ⟨m⟩

/-- **Smooth locally a point has a morphism to one with free roots.** -/
theorem exists_smooth_hom_freePoint (hH : IsReductive k H) (A : RootedGrassmannianPoint k H X 0)
    (p : PrimeSpectrum A.point.chain.algebra) :
    ∃ (B : RootedGrassmannianPoint k H X 0) (f : A ⟶ freePoint F B),
      f.hom.chain.map.hom.toRingHom.Smooth ∧
        p ∈ Set.range (PrimeSpectrum.comap f.hom.chain.map.hom.toRingHom) := by
  have := TrivialGroupChain.subsingleton_rootSet A
  have := A.point.invertible
  let q D : A.point.root D ⊗[A.point.chain.algebra] A.point.root D →ₛₗ[RingHom.id _]
    A.point.chain.algebra := (F.line _ D).toLinearMap ∘ₗ A.point.square D
  have hq D : Function.Surjective (q D) :=
    (F.line _ D).surjective.comp (A.point.square_bijective D).2
  obtain ⟨S, f, hf, ⟨p, rfl⟩, h⟩ := SatakeTheory.exists_smooth_roots q
    (fun D => by rw [(hq D).range_eq, Ideal.span_univ]) p
  choose r hr using h
  obtain ⟨B, g, e, hg⟩ := exists_pointHom hH A f
  have : RingHomCompTriple (f.hom.toRingHom.comp (RingHom.id _)) e.hom.hom.toRingHom
    g.hom.chain.map.hom.toRingHom := ⟨by rw [hg]; rfl⟩
  obtain ⟨m, hm⟩ := exists_hom_freePoint F hH g.hom.chain g.operation_eq g.frame_eq
    (fun D => e.hom.hom.toRingHom.toSemilinearMap.comp (r D)) fun D x y =>
      (map_mul e.hom.hom _ _).symm.trans ((congrArg e.hom.hom (hr D x y)).trans
        (congrArg (fun u => u.hom (q D (x ⊗ₜ y))) hg).symm)
  have hm' : m.hom.chain.map = f ≫ e.hom := (congrArg ChainPoint.Hom.map hm).trans hg
  refine ⟨B, m, hm' ▸ hf.comp ((RingHom.etale_iff_formallyUnramified_and_smooth _).1
    (.of_bijective (ConcreteCategory.bijective_of_isIso e.hom))).2,
      PrimeSpectrum.comap e.inv.hom.toRingHom p, ?_⟩
  have h : m.hom.chain.map ≫ e.inv = f := by
    rw [hm', Category.assoc, e.hom_inv_id, Category.comp_id]
  exact congrArg (fun u => PrimeSpectrum.comap u.hom.toRingHom p) h

end LanglandsStatement
