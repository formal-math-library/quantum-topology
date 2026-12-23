import Canon.LanglandsStatement.SatakeFunctor.GrassmannianPoint.Gerbe
import Canon.Lemmas.LanglandsTheory.RunPush.RunPushMap
import Canon.Lemmas.LanglandsSpectral.HK.RootLines.RootedPointPush
import Canon.Lemmas.LanglandsSpectral.HK.RootLines.RunDetLine

/-!
# Every point of the Beilinson–Drinfeld Grassmannian has base changes

A chain with roots has an image along a map of algebras and the trivialisation of its first bundle
is carried there by the cartesian map of bundles at the start.  Over the identity operation no run
splits, so this needs only that relative determinants of runs are lines with images along
morphisms of chains, which for a connected reductive group they are: the prestack of points with
base changes keeps all points of the Grassmannian with roots.

## Main results

* `LanglandsTheory.Grassmannian.hasBaseChanges_point`: every point has base changes.
* `LanglandsTheory.Grassmannian.essSurj_hasBaseChanges`: no point is left out.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands InfinityCat LanglandsStatement
  LanglandsStatement.FactorisationOperation
open scoped TensorProduct

namespace LanglandsTheory.Grassmannian

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom] {n : ℕ}
  {A B C : RootedGrassmannianPoint k H X n}

/-- A point of the Grassmannian on a chain with roots over the identity operation that receives a
morphism of chains with roots from one: its trivialisation is the pullback of that one. -/
theorem exists_point_hom (A : RootedGrassmannianPoint k H X n)
    {P : RootedChainPoint.{u, u + 1} k H X}
    (m : A.point ⟶ P) (hP : P.chain.operation = identity (FactorisationColour.whole n true))
    (hm : m.chain.operation = eqToHom (A.operation_eq.trans hP.symm)) :
    ∃ (B : RootedGrassmannianPoint k H X n) (φ : A ⟶ B) (hB : B.point = P),
      φ.hom ≫ eqToHom hB = m := by
  let s := ChainPoint.pushTorsor m.chain (L := Set.univ) (L' := Set.univ)
    (n := ChainPoint.startNode A.isHecke) (n' := ChainPoint.startNode (hP ▸ rfl))
    (start_le_lift A.isHecke (hP ▸ rfl) A.not_precedes m.chain.operation)
  let j := functionsTestHom X (ChainPoint.pushDiscHom m.chain (L := Set.univ) (L' := Set.univ)
    (Set.subset_univ _))
  have w : (j ≫ A.frame) ≫ (A.point.chain.torsor _).proj = 𝟙 _ ≫ j := by
    rw [Category.assoc, A.frame_proj, Category.comp_id, Category.id_comp]
  exact ⟨⟨P, hP, s.isPullback.lift (j ≫ A.frame) (𝟙 _) w, s.isPullback.lift_snd _ _ _⟩,
    ⟨m, hm, s.isPullback.lift_fst _ _ _⟩, rfl, Category.comp_id _⟩

/-- A morphism out of a point factors uniquely through another one when its map of algebras
does, as relative determinants have one image along every morphism of chains. -/
theorem existsUnique_factor
    (hpush : ∀ {P Q : ChainPoint.{u, u + 1} X (hopfGroup k H)} (f : ChainPoint.Hom P Q)
      {D : RootSet P.operation} {E : RootSet Q.operation}
      (h : RootSet.IsComap f.operation D E),
      ∃ p : P.RunDet D →ₛₗ[f.map.hom.toRingHom] Q.RunDet E,
        Submodule.span Q.algebra (Set.range p) = ⊤ ∧
          ∀ a b, ChainPoint.IsRunPushed f h a b ↔ b = p a)
    (φ : A ⟶ B) (φ' : A ⟶ C) (g : B.point.chain.algebra ⟶ C.point.chain.algebra)
    (hg : φ'.hom.chain.map = φ.hom.chain.map ≫ g) :
    ∃! χ : B ⟶ C, χ.hom.chain.map = g ∧ φ ≫ χ = φ' := by
  obtain ⟨l, hlo, hlf⟩ := φ'
  obtain ⟨χ, ⟨hχo, hχm, hχ⟩, huniq⟩ := LanglandsSpectral.rootedChainPoint_existsUnique_factor hpush
    φ.hom l (eqToHom (B.operation_eq.trans C.operation_eq.symm)) g
    (by rw [φ.operation_eq, hlo, eqToHom_trans]) hg.symm
  have hf : C.frame ≫ (RootedGrassmannianPoint.startMap χ).hom =
      functionsTestHom X (ChainPoint.pushDiscHom χ.chain (L := Set.univ) (L' := Set.univ)
        (Set.subset_univ _)) ≫ B.frame := by
    apply (RootedGrassmannianPoint.startMap φ.hom).isPullback.hom_ext
    · subst hχ
      rw [Category.assoc, Category.assoc, φ.frame_eq]
      refine (congrArg (C.frame ≫ ·) (ChainPoint.pushTorsor_comp φ.hom.chain χ.chain
        (start_le_lift A.isHecke B.isHecke A.not_precedes _)
        (start_le_lift B.isHecke C.isHecke B.not_precedes _)
        (start_le_lift A.isHecke C.isHecke A.not_precedes _))).trans ?_
      refine hlf.trans ?_
      refine Eq.trans ?_ (Category.assoc _ _ _)
      exact congrArg (· ≫ A.frame) (ChainPoint.functionsTestHom_comp _ _ _ rfl).symm
    · rw [Category.assoc, (RootedGrassmannianPoint.startMap χ).isPullback.w,
        reassoc_of% C.frame_proj, Category.assoc, B.frame_proj, Category.comp_id]
  refine ⟨⟨χ, hχo, hf⟩, ⟨hχm, RootedGrassmannianPoint.Hom.ext hχ⟩, fun ψ hψ => ?_⟩
  exact RootedGrassmannianPoint.Hom.ext (huniq ψ.hom
    ⟨ψ.operation_eq, hψ.1, congrArg RootedGrassmannianPoint.Hom.hom hψ.2⟩)

/-- Over the identity of a colour no run splits. -/
theorem not_isSplit_identity {c : FactorisationColour.{u + 1}} {ρ : FactorisationOperation.{u + 1}}
    (hρ : ρ = identity c) {D₁ D₂ D₃ : RootSet ρ} : ¬ RootSet.IsSplit D₁ D₂ D₃ := by
  subst hρ
  intro h
  obtain ⟨a, ha⟩ := D₁.nonempty
  obtain ⟨b, hb⟩ := D₂.nonempty
  obtain rfl : a = b := Subsingleton.elim (α := Fin 1) _ _
  exact Set.disjoint_left.1 h.disjoint ha hb

/-- The image of a chain with roots along a map to an operation without splittings. -/
theorem exists_push_of_not_isSplit
    (hinv : ∀ (P : ChainPoint.{u, u + 1} X (hopfGroup k H)) (D : RootSet P.operation),
      Module.Invertible P.algebra (P.RunDet D))
    (hpush : ∀ {P Q : ChainPoint.{u, u + 1} X (hopfGroup k H)} (f : ChainPoint.Hom P Q)
      {D : RootSet P.operation} {E : RootSet Q.operation}
      (h : RootSet.IsComap f.operation D E),
      ∃ p : P.RunDet D →ₛₗ[f.map.hom.toRingHom] Q.RunDet E,
        Submodule.span Q.algebra (Set.range p) = ⊤ ∧
          ∀ a b, ChainPoint.IsRunPushed f h a b ↔ b = p a)
    (A : RootedChainPoint.{u, u + 1} k H X) {ρ : FactorisationOperation.{u + 1}}
    (hρ : ∀ {D₁ D₂ D₃ : RootSet ρ}, ¬ RootSet.IsSplit D₁ D₂ D₃)
    (o : A.chain.operation ⟶ ρ) {R : CommAlgCat.{u} k} (φ : A.chain.algebra ⟶ R) :
    ∃ (B : RootedChainPoint.{u, u + 1} k H X) (m : A ⟶ B) (hB : B.chain.operation = ρ)
      (hR : B.chain.algebra = R),
      (RootedChainPoint.Hom.chain m).operation ≫ eqToHom hB = o ∧
        (RootedChainPoint.Hom.chain m).map ≫ eqToHom hR = φ := by
  let Q := LanglandsSpectral.ChainPoint.push A.chain o φ
  let f : ChainPoint.Hom A.chain Q := LanglandsSpectral.ChainPoint.toPush A.chain o φ
  have : ∀ D, Module.Invertible A.chain.algebra (A.root D) := A.invertible
  have hf : ∀ c : RootSet Q.operation,
      RootSet.IsComap f.operation (RootSet.comap f.operation c) c := fun c =>
    RootSet.isComap_comap _ c
  have hQ : ∀ {D₁ D₂ D₃ : RootSet Q.operation}, ¬ RootSet.IsSplit D₁ D₂ D₃ := hρ
  choose N i hN hi using fun c : RootSet Q.operation =>
    LanglandsSpectral.exists_baseChange_line f.map.hom.toRingHom
      (A.root (RootSet.comap f.operation c))
  choose p hp hp' using fun c : RootSet Q.operation => hpush f (hf c)
  choose sq hsq using fun c =>
    LanglandsSpectral.exists_tensor_extension (hi c) (hi c) (A.square _) (p c)
  let B : RootedChainPoint.{u, u + 1} k H X :=
    { chain := Q
      root := N
      invertible := hN
      square := sq
      square_bijective := fun c => by
        have := hinv Q c
        exact LanglandsSpectral.bijective_of_tensor_extension (A.square_bijective _).surjective
          (hp c) (hsq c)
      mul := fun h => absurd h hQ
      mul_bijective := fun h => absurd h hQ
      square_mul := fun h => absurd h hQ
      mul_mul := fun h => absurd h hQ
      mul_swap := fun h => absurd h hQ }
  let m : A ⟶ B :=
    { chain := f
      root := fun {E c} h => (i c).comp (A.rootCast h.eq_comap)
      span_root := fun {E c} h => by
        obtain rfl := h.eq_comap
        exact hi c
      root_square := fun {E c} h => by
        obtain rfl := h.eq_comap
        intro x y
        exact (hp' c _ _).2 (hsq c x y)
      root_mul := fun _ _ _ _ h' _ _ => absurd h' hQ }
  exact ⟨B, m, rfl, rfl, Category.comp_id _, Category.comp_id _⟩

section Reductive

variable [IsAlgClosed k] [CharZero k] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]

/-- **Every point of the Grassmannian with roots has base changes** for a connected reductive
group on a smooth projective curve. -/
theorem hasBaseChanges_point (hH : HopfAlgebra.IsReductive k H)
    (A : RootedGrassmannianPoint k H X n) :
    DerivedGeometry.ClassicalPrestack.hasBaseChanges
      (RootedGrassmannianPoint.toAlgebra k H X n) A := by
  refine ⟨fun {S} f => ?_, fun B φ =>
    DerivedGeometry.ClassicalPrestack.isStronglyCocartesian_of_unique _ φ
      fun g φ' h => existsUnique_factor (fun {_ _} f {_ _} h => exists_runPushMap hH f h) φ φ' g h⟩
  obtain ⟨P, m, hρ, hR, h₁, h₂⟩ := exists_push_of_not_isSplit
    (LanglandsSpectral.invertible_runDet_chainPoint hH)
    (fun {_ _} f {_ _} h => exists_runPushMap hH f h)
    A.point (ρ := identity (FactorisationColour.whole n true)) (not_isSplit_identity rfl)
    (eqToHom A.operation_eq) f
  subst hR
  obtain ⟨B, φ, hB, hφ⟩ := exists_point_hom A m hρ (by
    rw [← cancel_mono (eqToHom hρ), h₁, eqToHom_trans])
  subst hB
  rw [eqToHom_refl, Category.comp_id] at hφ
  subst hφ
  obtain rfl : (RootedGrassmannianPoint.toAlgebra k H X n).map φ = f :=
    (Category.comp_id _).symm.trans h₂
  exact ⟨B, φ, IsHomLift.map _ φ⟩

/-- **The prestack of points with base changes leaves out no point** of the Grassmannian with
roots, so it is the whole category of these points over algebras. -/
theorem essSurj_hasBaseChanges (hH : HopfAlgebra.IsReductive k H) :
    (DerivedGeometry.ClassicalPrestack.hasBaseChanges
      (RootedGrassmannianPoint.toAlgebra k H X n)).ι.EssSurj where
  mem_essImage A := ⟨⟨A, hasBaseChanges_point hH A⟩, ⟨Iso.refl _⟩⟩

end Reductive

end LanglandsTheory.Grassmannian

end
