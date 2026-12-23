import Canon.LanglandsStatement.HalfTwist
import Canon.LanglandsStatement.RhoTorsor
import Canon.LanglandsStatement.RootSection
import Canon.LanglandsStatement.TwistedCohomology
import Canon.Lemmas.DerivedGeometry.BaseChange.PathSquare
import Canon.Lemmas.DerivedGeometry.DG.ModuleFamilySegal
import Canon.Lemmas.DerivedGeometry.IndCoherent.CoherentRetract
import Canon.Lemmas.DerivedGeometry.AnimatedDG.MappingKan
import Canon.Lemmas.DerivedGeometry.PullbackHomotopyComp
import Canon.Lemmas.DerivedGeometry.PullbackHomotopyInvertible
import Canon.Lemmas.LanglandsTheory.Tori.TrivialBundle
import Canon.Lemmas.LanglandsStatement.SquareRootGerbe.Trivial
import Canon.Lemmas.LanglandsStatement.Whittaker.TorusRhoTorsor
import Canon.Lemmas.LanglandsStatement.Whittaker.TorusCase

/-!
# The vacuum coefficient of a torus is the fibre at the trivial bundle

For a torus `Bun_{N,ρ(ω)}` is a point and goes to the trivial bundle.  A trivialisation of a line
on the stack of bundles identifies every lift of that point to the gerbe of square roots with the
trivial root, so a coefficient that is pullback to the point along `Bun_{N,ρ(ω)}` is the pullback
to the trivial bundle after untwisting.

## Main results

* `LanglandsTheory.exists_pointSection`: the point of `Bun_{N,F}` over the trivial bundle.
* `LanglandsTheory.nonempty_natTrans_sqrtSection`: roots over one point are isomorphic.
* `LanglandsTheory.isPullbackToPoint_trivialBundle`: the coefficient.
* `LanglandsTheory.areNaturallyEquivalent_rootSection_trivialBundle`: pullback to `Bun_{N,ρ(ω)}` is
  untwisting read at the trivial bundle.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
  ClassicalLanglands DerivedGeometry InfinityCat HopfAlgebra SSet LanglandsStatement

namespace LanglandsTheory

section Pullback

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- Morphisms related by a transformation have naturally equivalent pullbacks of crystals. -/
theorem areNaturallyEquivalent_underlyingPullback_deRhamMap {X Y : ClassicalPrestack k}
    {F G : X.toBasedCategory ⥤ᵇ Y.toBasedCategory} (α : F ⟶ G) :
    AreNaturallyEquivalent (Prestack.underlyingPullback (ClassicalPrestack.deRhamMap F))
      (Prestack.underlyingPullback (ClassicalPrestack.deRhamMap G)) :=
  have := quasicategory_dgAlgebra k
  ⟨Prestack.pullbackHomotopy (ClassicalPrestack.deRhamHomotopy α)
      (ClassicalPrestack.deRhamHomotopy_proj α),
    Prestack.lift_const_pullbackHomotopy _ _ _ _ (ClassicalPrestack.ι₀_deRhamHomotopy α),
    Prestack.lift_const_pullbackHomotopy _ _ _ _ (ClassicalPrestack.ι₁_deRhamHomotopy α),
    Prestack.isInvertibleTransformation_pullbackHomotopy (isCoCartesianFamily_moduleFamilyProj k)
      _ (ClassicalPrestack.deRhamHomotopy_proj α)⟩

/-- A coefficient that reads `Q` at the point reads every pullback of `Q` at the point. -/
theorem isPullbackToPoint_comp {A : SSet.{u + 1}} {Z W : Prestack k} {Q : A ⟶ Prestack.QCoh Z}
    {c : A ⟶ Prestack.QCoh (Prestack.point k)} (h : IsPullbackToPoint Q c) (f : W ⟶ Z) :
    IsPullbackToPoint (Q ≫ Prestack.underlyingPullback f) c := by
  have h' := h.comp_right (Prestack.underlyingPullback f)
  rwa [Category.assoc, ← Prestack.underlyingPullback_comp,
    show f ≫ Prestack.toPoint Z = Prestack.toPoint W from
      ObjectProperty.hom_ext _ (Over.OverMorphism.ext (Prestack.Hom.points_proj f))] at h'

end Pullback

/-- A prestack equivalent to the final one by a projection that is surjective on objects has a
point over the final one. -/
theorem nonempty_section {k : Type u} [CommRing k] (X : ClassicalPrestack k)
    (hX : X.p.IsEquivalence) (h : Function.Surjective X.p.obj) :
    Nonempty ((ClassicalPrestack.base k).toBasedCategory ⥤ᵇ X.toBasedCategory) := by
  choose A hA using h
  let S : CommAlgCat.{u} k ⥤ X.obj :=
    { obj R := A R
      map f := X.p.preimage (eqToHom (hA _) ≫ f ≫ eqToHom (hA _).symm)
      map_id R := X.p.map_injective (by simp)
      map_comp f g := X.p.map_injective (by simp) }
  have hS : S ⋙ X.p = 𝟭 (CommAlgCat.{u} k) :=
    CategoryTheory.Functor.ext hA fun R T f => by simp [S]
  exact ⟨⟨S, hS⟩⟩

/-- The point is the de Rham prestack of the final prestack. -/
theorem nonempty_pointToBase (k : Type u) [CommRing k] :
    Nonempty (Prestack.point k ⟶ (ClassicalPrestack.base k).deRham) := by
  have : IsIso (ClassicalPrestack.base k).pointsProjection :=
    inferInstanceAs (IsIso (𝟙 (nerve (CommAlgCat.{u} k))))
  have hi : IsIso (ClassicalPrestack.base k).deRham.proj :=
    (isPullback_fibreProduct (ClassicalPrestack.base k).pointsProjection
      (animatedAlgebras.reducedPiZero k)).isIso_snd_of_isIso
  exact ⟨ObjectProperty.homMk
    (Over.homMk (@inv _ _ _ _ (ClassicalPrestack.base k).deRham.proj hi)
      (@IsIso.inv_hom_id _ _ _ _ (ClassicalPrestack.base k).deRham.proj hi))⟩

/-- Maps to the de Rham prestack of the final prestack are equal. -/
theorem hom_deRham_base_ext {k : Type u} [CommRing k] {Z : Prestack k}
    (f g : Z ⟶ (ClassicalPrestack.base k).deRham) : f = g := by
  have : IsIso (ClassicalPrestack.base k).pointsProjection :=
    inferInstanceAs (IsIso (𝟙 (nerve (CommAlgCat.{u} k))))
  have : IsIso (ClassicalPrestack.base k).deRham.proj :=
    (isPullback_fibreProduct (ClassicalPrestack.base k).pointsProjection
      (animatedAlgebras.reducedPiZero k)).isIso_snd_of_isIso
  exact ObjectProperty.hom_ext _ (Over.OverMorphism.ext
    ((cancel_mono (ClassicalPrestack.base k).deRham.proj).1
      ((Prestack.Hom.points_proj f).trans (Prestack.Hom.points_proj g).symm)))

/-- A morphism out of a prestack equivalent to the final one goes through any point of it. -/
theorem nonempty_natTrans_toFinal_comp {k : Type u} [CommRing k] {X Y : ClassicalPrestack k}
    (hX : X.p.IsEquivalence) (s : (ClassicalPrestack.base k).toBasedCategory ⥤ᵇ X.toBasedCategory)
    (G : X.toBasedCategory ⥤ᵇ Y.toBasedCategory) :
    Nonempty ((X.toFinal.comp s).comp G ⟶ G) := by
  let χ : ∀ A : X.obj, s.obj (X.p.obj A) ⟶ A := fun A =>
    X.p.preimage (eqToHom (s.w_obj (X.p.obj A)))
  have hχ : ∀ A, X.p.map (χ A) = eqToHom (s.w_obj (X.p.obj A)) := fun A => X.p.map_preimage _
  refine ⟨{ app := fun A => G.map (χ A), naturality := fun A B φ => ?_, isHomLift' := fun A => ?_ }⟩
  · change G.map (s.map (X.p.map φ)) ≫ G.map (χ B) = G.map (χ A) ≫ G.map φ
    rw [← G.map_comp, ← G.map_comp]
    refine congrArg G.map (X.p.map_injective ?_)
    have hs : X.p.map (s.map (X.p.map φ)) = eqToHom (s.w_obj (X.p.obj A)) ≫ X.p.map φ ≫
        eqToHom (s.w_obj (X.p.obj B)).symm := Functor.congr_hom s.w (X.p.map φ)
    refine (X.p.map_comp _ _).trans ((congrArg₂ (· ≫ ·) hs (hχ B)).trans (Eq.trans ?_
      ((congrArg (· ≫ X.p.map φ) (hχ A)).symm.trans (X.p.map_comp _ _).symm)))
    exact (by
      intro a b a' b' h h' f g
      subst h h'
      simp : ∀ {a b a' b' : CommAlgCat.{u} k} (h : a' = a) (h' : b = b') (f : a ⟶ b) (g : b' = b),
        (eqToHom h ≫ f ≫ eqToHom h') ≫ eqToHom g = eqToHom h ≫ f) _ _ _ _
  · exact (G.isHomLift_iff _ _).2 (IsHomLift.of_fac' _ _ _ (s.w_obj _) rfl (by
      refine (hχ A).trans ?_
      rw [Category.id_comp, eqToHom_refl, Category.comp_id]
      rfl))

variable {k : Type u} [Field k] [IsAlgClosed k]

/-- **Roots over one point of the stack are isomorphic**, the ground field having square roots. -/
theorem nonempty_natTrans_sqrtSection {Y : ClassicalPrestack k} {L : StackLine Y}
    (e : StackLine.Iso (StackLine.trivial Y) L)
    (u : (ClassicalPrestack.base k).toBasedCategory ⥤ᵇ (squareRootGerbe L).toBasedCategory)
    {t : (ClassicalPrestack.base k).toBasedCategory ⥤ᵇ Y.toBasedCategory}
    (β : t ⟶ u.comp (squareRootGerbeProj L)) :
    Nonempty (t.comp (sqrtSection e) ⟶ u) := by
  let q : SquareRootPoint L := u.obj (CommAlgCat.of k k)
  have hq : Y.p.obj q.point = CommAlgCat.of k k := u.w_obj _
  let R := Y.p.obj q.point
  let j : R ≃ₐ[k] k := CommAlgCat.algEquivOfIso (eqToIso hq)
  obtain ⟨v, hv⟩ : ∃ v : q.root, q.square v v = trivialisingVector e q.point := by
    have : IsLocalRing R := j.symm.toRingEquiv.isLocalRing
    have := q.invertible
    obtain ⟨g⟩ := Module.Invertible.free_iff_linearEquiv.1
      (Module.free_of_flat_of_isLocalRing : Module.Free R q.root)
    let w : q.root := g.symm 1
    have hw : ∀ x : q.root, x = g x • w := fun x => g.injective (by simp [w])
    obtain ⟨c, hc⟩ : ∃ c : R, trivialisingVector e q.point = c • q.square w w := by
      obtain ⟨z, hz⟩ := q.square_surjective (trivialisingVector e q.point)
      rw [← hz]
      clear hz
      induction z using TensorProduct.induction_on with
      | zero => exact ⟨0, by simp⟩
      | tmul x y =>
        refine ⟨g x * g y, ?_⟩
        rw [TensorProduct.lift.tmul]
        conv_lhs => rw [hw x, hw y]
        simp [smul_smul, mul_comm]
      | add x y hx hy =>
        obtain ⟨c, hc⟩ := hx
        obtain ⟨c', hc'⟩ := hy
        exact ⟨c + c', by rw [map_add, hc, hc', add_smul]⟩
    obtain ⟨a, ha⟩ := IsAlgClosed.exists_eq_mul_self (j c)
    refine ⟨j.symm a • w, ?_⟩
    simp only [hc, map_smul, LinearMap.smul_apply, smul_smul, ← map_mul, ← ha, j.symm_apply_apply]
  obtain ⟨f, hf, -⟩ := exists_hom_sqrtSection e q v hv
  let α : (t.comp (sqrtSection e)).obj (CommAlgCat.of k k) ⟶ q :=
    (sqrtSection e).map (β.toNatTrans.app (CommAlgCat.of k k)) ≫ f
  have : (squareRootGerbe L).p.IsHomLift (𝟙 (CommAlgCat.of k k)) α := by
    have hβ := β.isHomLift' (CommAlgCat.of k k)
    have h₁ : (squareRootGerbe L).p.IsHomLift (𝟙 (CommAlgCat.of k k))
        ((sqrtSection e).map (β.toNatTrans.app (CommAlgCat.of k k))) :=
      ((sqrtSection e).isHomLift_iff _ _).2 hβ
    have h₂ : (squareRootGerbe L).p.IsHomLift (𝟙 (CommAlgCat.of k k)) f :=
      IsHomLift.of_fac' _ _ _ hq hq (by
        change Y.p.map f.point = _
        refine ((congrArg Y.p.map hf).trans (Y.p.map_id _)).trans ?_
        rw [Category.id_comp]
        exact (eqToHom_trans hq hq.symm).symm)
    exact @IsHomLift.comp_of_lift_id (CommAlgCat.{u} k) (squareRootGerbe L).obj _ _
      (squareRootGerbe L).p (CommAlgCat.of k k) _ _ _
      ((sqrtSection e).map (β.toNatTrans.app (CommAlgCat.of k k))) f h₁ h₂
  exact nonempty_natTrans_base _ _ α

variable {H : Type u} [CommRing H] [HopfAlgebra k H] {Λ : Type u} [AddCommGroup Λ]
  [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {P : BorelTorus k H Λ}
  {C : Over (Spec (CommRingCat.of k))} {F : SchemeTorsor P.torusGroup C}
  [Flat P.ambientGroup.hom] [LocallyOfFinitePresentation P.ambientGroup.hom]

/-- **The point of `Bun_{N,F}` over the trivial bundle**, for a torus and a bundle with a
section. -/
theorem exists_pointSection (hT : Function.Injective P.torus) {σ : C ⟶ F.tot}
    (hσ : σ ≫ F.proj = 𝟙 C) :
    ∃ s : (ClassicalPrestack.base k).toBasedCategory ⥤ᵇ
        (bunUnipotentStack P C F).toBasedCategory,
      Nonempty (trivialBundle C P.ambientGroup ⟶ s.comp (bunUnipotentToBunGroup P C F)) := by
  obtain ⟨s⟩ := nonempty_section (bunUnipotentStack P C F)
    (isEquivalence_bunUnipotentStack (P := P) (C := C) (F := F) hT) fun R => by
      obtain ⟨A, hA⟩ := exists_point_of_injective (P := P) (C := C) (F := F) hT R
      exact ⟨A, hA⟩
  exact ⟨s, (exists_section_groupPoint hT hσ (s.obj (CommAlgCat.of k k))).elim fun ρ hρ =>
    nonempty_natTrans_trivialBundle (s.comp (bunUnipotentToBunGroup P C F))
      (q := (s.obj (CommAlgCat.of k k)).groupPoint) rfl (σ := ρ) hρ⟩

/-- **The vacuum coefficient of a torus is the fibre at the trivial bundle**: after untwisting by
a trivialisation of the line, it reads a twisted crystal by pullback along the trivial bundle. -/
theorem isPullbackToPoint_trivialBundle [CharZero k] [IsLocallyNoetherian C.left]
    (hT : Function.Injective P.torus) {θ : C.left.Modules} (hF : IsRhoTorsor P θ F)
    {L : StackLine (bunStack C P.ambientGroup)}
    (e : StackLine.Iso (StackLine.trivial (bunStack C P.ambientGroup)) L)
    {M : StackLine (bunUnipotentStack P C F)}
    (i : StackLine.Iso (M.tensor M) (L.pullback (bunUnipotentToBunGroup P C F)))
    {coeff : (halfTwisted L : SSet.{u + 1}) ⟶ Prestack.QCoh (Prestack.point k)}
    (hc : IsPullbackToPoint ((halfTwisted L).ι ≫ Prestack.underlyingPullback
      (ClassicalPrestack.deRhamMap (rootSection (bunUnipotentToBunGroup P C F) i))) coeff) :
    IsPullbackToPoint ((halfTwisted L).ι ≫ Prestack.underlyingPullback
      (ClassicalPrestack.deRhamMap ((trivialBundle C P.ambientGroup).comp (sqrtSection e))))
      coeff := by
  obtain ⟨σ, hσ⟩ := hF.exists_section_of_injective hT
  obtain ⟨s, ⟨β⟩⟩ := exists_pointSection hT hσ
  obtain ⟨α⟩ := nonempty_natTrans_sqrtSection e
    (s.comp (rootSection (bunUnipotentToBunGroup P C F) i)) β
  have h := isPullbackToPoint_comp hc (ClassicalPrestack.deRhamMap s)
  rw [Category.assoc, ← Prestack.underlyingPullback_comp] at h
  have := Prestack.quasicategory_qcoh (ClassicalPrestack.base k).deRham
  exact h.trans ((areNaturallyEquivalent_underlyingPullback_deRhamMap α).comp_left _).symm

/-- **Pullback to `Bun_{N,ρ(ω)}` of a torus is untwisting read at the trivial bundle**: the
untwisting followed by pullback along the map through the trivial bundle. -/
theorem areNaturallyEquivalent_rootSection_trivialBundle [CharZero k]
    [IsLocallyNoetherian C.left] (hT : Function.Injective P.torus) {θ : C.left.Modules}
    (hF : IsRhoTorsor P θ F) {L : StackLine (bunStack C P.ambientGroup)}
    (e : StackLine.Iso (StackLine.trivial (bunStack C P.ambientGroup)) L)
    {M : StackLine (bunUnipotentStack P C F)}
    (i : StackLine.Iso (M.tensor M) (L.pullback (bunUnipotentToBunGroup P C F)))
    (r : Prestack.point k ⟶ (ClassicalPrestack.base k).deRham) :
    AreNaturallyEquivalent ((halfTwisted L).ι ≫ Prestack.underlyingPullback
        (ClassicalPrestack.deRhamMap (rootSection (bunUnipotentToBunGroup P C F) i)))
      (((halfTwisted L).ι ≫ Prestack.underlyingPullback
          (ClassicalPrestack.deRhamMap (sqrtSection e))) ≫
        Prestack.underlyingPullback (Prestack.toPoint (bunUnipotentStack P C F).deRham ≫
          r ≫ ClassicalPrestack.deRhamMap (trivialBundle C P.ambientGroup))) := by
  obtain ⟨σ, hσ⟩ := hF.exists_section_of_injective hT
  obtain ⟨s, ⟨β⟩⟩ := exists_pointSection hT hσ
  obtain ⟨α⟩ := nonempty_natTrans_sqrtSection e
    (s.comp (rootSection (bunUnipotentToBunGroup P C F) i)) β
  obtain ⟨γ⟩ := nonempty_natTrans_toFinal_comp
    (isEquivalence_bunUnipotentStack (P := P) (C := C) (F := F) hT) s
    (rootSection (bunUnipotentToBunGroup P C F) i)
  let a := (bunUnipotentStack P C F).toFinal
  have h₁ := (areNaturallyEquivalent_underlyingPullback_deRhamMap α).comp_right
    (Prestack.underlyingPullback (ClassicalPrestack.deRhamMap a))
  have h₂ := areNaturallyEquivalent_underlyingPullback_deRhamMap γ
  rw [← Prestack.underlyingPullback_comp, ← Prestack.underlyingPullback_comp] at h₁
  have := Prestack.quasicategory_qcoh (bunUnipotentStack P C F).deRham
  refine ((h₁.trans h₂).comp_left (halfTwisted L).ι).symm.trans ?_
  refine (congrArg (fun f => AreNaturallyEquivalent _ f) ?_).mpr (areNaturallyEquivalent_refl _)
  rw [Category.assoc, ← Prestack.underlyingPullback_comp, ← Category.assoc (Prestack.toPoint _) r,
    hom_deRham_base_ext (Prestack.toPoint _ ≫ r) (ClassicalPrestack.deRhamMap a)]
  rfl

end LanglandsTheory

end
