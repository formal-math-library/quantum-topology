/-
The half slide in gl_m without unbounded weights.
-/
import Canon.Lemmas.FoamCategories.Invariance.BifunctorCone
import Canon.Lemmas.FoamCategories.Invariance.HalfSlideUpstairs
import Canon.Lemmas.FoamCategories.Invariance.KilledWords
import Canon.Lemmas.FoamCategories.Invariance.SlideTwoTerm

/-!
# The half slide

A thin strand `E_j` slides through the Rickard complex of a neighbouring node `i` into the
crossing of `E_j` and `E_i`, as a complex in two degrees, in `gl_m` without unbounded weights
(`FoamCat.nonempty_halfSlide`).

## Main results

* `FoamCat.nonempty_halfSlide`.
-/

universe u

open CategoryTheory CategoryTheory.Bicategory PresentedBicategory KacMoody QuantumGroup Limits
  Idempotents HomologicalComplex

noncomputable section

namespace FoamCat

section Idem

variable {B : Type*} [Bicategory B] [∀ a b : B, Preadditive (a ⟶ b)] [Grading B] {a b : B}

/-- Images of idempotents with equal shifts and idempotents are equal. -/
theorem idemObj_congr {f : a ⟶ b} {t t' : ℤ} (ht : t = t') {e e' : f ⟶ f} (he' : e = e')
    {he hd he₂ hd₂} :
    Shifted.idemObj f t e he hd = Shifted.idemObj f t' e' he₂ hd₂ := by
  subst ht he'
  rfl

/-- A morphism between such images moved along the equalities keeps its entry. -/
theorem eqToHom_idemMap {f g : a ⟶ b} {t t' s s' : ℤ} (ht : t = s) (ht' : t' = s') {e d : f ⟶ f}
    {e' d' : g ⟶ g} (he₀ : e = d) (he₁ : e' = d') {he hd he' hd' he₂ hd₂ he₂' hd₂'}
    (φ : Shifted.idemObj f t e he hd ⟶ Shifted.idemObj g t' e' he' hd') {η : f ⟶ g}
    {hη : η ∈ Grading.deg f g (s - s')} {hfix : d ≫ η ≫ d' = η} (hφ : singleEntry φ = η) :
    idemMap (he := he₂) (hd := hd₂) (he' := he₂') (hd' := hd₂') η hη hfix ≫
        eqToHom (idemObj_congr ht' he₁ (he := he') (hd := hd')).symm =
      eqToHom (idemObj_congr ht he₀ (he := he) (hd := hd)).symm ≫ φ := by
  subst ht ht' he₀ he₁
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  exact singleEntry_injective hφ.symm

end Idem

/-- A multiple by one between two identities. -/
theorem eq_of_sandwich_id {k : Type*} [CommRing k] {D : Type*} [Category D] [Preadditive D]
    [Linear k D] {X Y : D} {e : X ⟶ X} {e' : Y ⟶ Y} (he : e = 𝟙 X) (he' : e' = 𝟙 Y)
    {x y : X ⟶ Y} (h : y = e ≫ ((1 : k) • x) ≫ e') : y = x := by
  subst he he'
  simpa using h

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts
  hasZeroObject_of_hasFiniteBiproducts

variable {k : Type u} [Field k] {n m : ℕ}

/-- A product of first divided powers has the identity as its idempotent. -/
theorem divIdem_eq_id {w : List (ℤˣ × Fin (m - 1) × ℕ)} {lam mu : Fin m → ℤ}
    (hw : lam + Udot.wtDiv (glRoot m) w = mu)
    (h1 : (seqIdem k (glRoot m) lam w [] : PreCell k (Letter (Fin (m - 1)))
      (Gen (Fin (m - 1)) (Fin m → ℤ) (LeftGen (Fin (m - 1)) (Fin m → ℤ)))) = 1) :
    KacMoody.U.divIdem k (glRoot m) (ReductiveDatum.gl m).coroot (glQ k m) (glBubble k m) w lam mu
      hw = 𝟙 _ :=
  (cell_congr h1).trans (id_eq_cell _).symm

/-- A product of first divided powers is its word. -/
theorem divPowObj_eq_shiftObj {w : List (ℤˣ × Fin (m - 1) × ℕ)} {lam mu : Fin m → ℤ}
    (hw : lam + Udot.wtDiv (glRoot m) w = mu)
    (h1 : (seqIdem k (glRoot m) lam w [] : PreCell k (Letter (Fin (m - 1)))
      (Gen (Fin (m - 1)) (Fin m → ℤ) (LeftGen (Fin (m - 1)) (Fin m → ℤ)))) = 1)
    (hs : divShift (glCartan m) w = 0) (t : ℤ) :
    (U.divPowObj k (glRoot m) (ReductiveDatum.gl m).coroot (glQ k m) (glBubble k m) (glCartan m)
        (fun a b => (ReductiveDatum.gl m).coroot_root a b) (fun a => glQ_self k a)
        (glQ_isWeightedHomogeneous k) w lam mu hw t : GlCompletedHom (k := k) lam mu) =
      Shifted.shiftObj (B := CategorifiedGl.Diagrams k m)
        (U.word k (glRoot m) (ReductiveDatum.gl m).coroot (glQ k m) (glBubble k m) w lam mu hw)
        t :=
  idemObj_congr (by rw [hs, zero_add]) (divIdem_eq_id hw h1)
    (he := U.divIdem_comp_self k (glRoot m) (ReductiveDatum.gl m).coroot (glQ k m) (glBubble k m)
      (fun a => glQ_self k a) w lam mu hw)
    (hd := U.divIdem_mem_deg k (glRoot m) (ReductiveDatum.gl m).coroot (glQ k m) (glBubble k m)
      (glCartan m) (fun a b => (ReductiveDatum.gl m).coroot_root a b) (fun a => glQ_self k a)
      (glQ_isWeightedHomogeneous k) w lam mu hw)

/-- Composites in the completed categorified quantum group are composites of matrices. -/
def glCompIso {lam mu nu : Fin m → ℤ} (P : GlCompletedHom (k := k) lam mu)
    (Q : GlCompletedHom (k := k) mu nu) :
    karoubiHComp P Q ≅ karComp (B := Shifted (CategorifiedGl.Diagrams k m)) P Q where
  hom := ⟨(karComp (B := Shifted (CategorifiedGl.Diagrams k m)) P Q).p,
    (congrArg (fun x => x ≫ _ ≫ _) (hcomp₂_eq_matCompMap (k := k) P.p Q.p)).trans
      ((congrArg (_ ≫ ·) (karComp (B := Shifted (CategorifiedGl.Diagrams k m)) P Q).idem).trans
        (karComp (B := Shifted (CategorifiedGl.Diagrams k m)) P Q).idem)⟩
  inv := ⟨(karComp (B := Shifted (CategorifiedGl.Diagrams k m)) P Q).p,
    (congrArg (fun x => _ ≫ _ ≫ x) (hcomp₂_eq_matCompMap (k := k) P.p Q.p)).trans
      ((congrArg (_ ≫ ·) (karComp (B := Shifted (CategorifiedGl.Diagrams k m)) P Q).idem).trans
        (karComp (B := Shifted (CategorifiedGl.Diagrams k m)) P Q).idem)⟩
  hom_inv_id := Karoubi.hom_ext _ _
    ((karComp (B := Shifted (CategorifiedGl.Diagrams k m)) P Q).idem.trans
    (hcomp₂_eq_matCompMap (k := k) P.p Q.p).symm)
  inv_hom_id := Karoubi.hom_ext _ _ (karComp (B := Shifted (CategorifiedGl.Diagrams k m)) P Q).idem

/-- The comparison of the composites is natural. -/
theorem glCompIso_natural {lam mu nu : Fin m → ℤ} {P P' : GlCompletedHom (k := k) lam mu}
    {Q Q' : GlCompletedHom (k := k) mu nu} (η : P ⟶ P') (θ : Q ⟶ Q') :
    hcomp₂ η.f θ.f ≫ (glCompIso P' Q').hom.f =
      (glCompIso P Q).hom.f ≫ (karCompMap (B := Shifted (CategorifiedGl.Diagrams k m)) η θ).f :=
  (congrArg (· ≫ _) (hcomp₂_eq_matCompMap (k := k) η.f θ.f)).trans
    ((Karoubi.comp_p (karCompMap (B := Shifted (CategorifiedGl.Diagrams k m)) η θ)).trans
      (Karoubi.p_comp (karCompMap (B := Shifted (CategorifiedGl.Diagrams k m)) η θ)).symm)

section Killed

variable {lam mu nu : Fin m → ℤ}

variable (n)

/-- Composition after a fixed 1-morphism, before and after killing weights. -/
def precomposingKilledIso (V : GlCompletedHom (k := k) lam mu) :
    toKilled (k := k) n mu nu ⋙ (precomposing (killedWeight n lam) (killedWeight n mu)
        (killedWeight n nu)).obj ((toKilled n lam mu).obj V) ≅
      karCompLeft (B := Shifted (CategorifiedGl.Diagrams k m)) V _ ⋙ toKilled n lam nu :=
  NatIso.ofComponents (fun P => (toKilled n lam nu).mapIso (glCompIso V P)) fun θ =>
    ((toKilled n lam nu).map_comp _ _).symm.trans ((congrArg (toKilled n lam nu).map
      (Karoubi.hom_ext _ _ (glCompIso_natural (𝟙 V) θ))).trans ((toKilled n lam nu).map_comp _ _))

/-- Composition before a fixed 1-morphism, before and after killing weights. -/
def postcomposingKilledIso (V : GlCompletedHom (k := k) mu nu) :
    toKilled (k := k) n lam mu ⋙ (precomposing (killedWeight n lam) (killedWeight n mu)
        (killedWeight n nu)).flip.obj ((toKilled n mu nu).obj V) ≅
      karCompRight (B := Shifted (CategorifiedGl.Diagrams k m)) _ V ⋙ toKilled n lam nu :=
  NatIso.ofComponents (fun P => (toKilled n lam nu).mapIso (glCompIso P V)) fun η =>
    ((toKilled n lam nu).map_comp _ _).symm.trans ((congrArg (toKilled n lam nu).map
      (Karoubi.hom_ext _ _ (glCompIso_natural η (𝟙 V)))).trans ((toKilled n lam nu).map_comp _ _))

/-- The comparison is natural in the fixed 1-morphism. -/
theorem postcomposingKilledIso_natural {V V' : GlCompletedHom (k := k) mu nu} (θ : V ⟶ V')
    (P : GlCompletedHom (k := k) lam mu) :
    ((precomposing (killedWeight n lam) (killedWeight n mu) (killedWeight n nu)).obj
          ((toKilled (k := k) n lam mu).obj P)).map ((toKilled n mu nu).map θ) ≫
        (postcomposingKilledIso n V').hom.app P =
      (postcomposingKilledIso n V).hom.app P ≫
        (toKilled n lam nu).map
          ((karCompRightMap (B := Shifted (CategorifiedGl.Diagrams k m)) _ θ).app P) :=
  ((toKilled n lam nu).map_comp _ _).symm.trans ((congrArg (toKilled n lam nu).map
    (Karoubi.hom_ext _ _ (glCompIso_natural (𝟙 P) θ))).trans ((toKilled n lam nu).map_comp _ _))

/-- A composite with a fixed 1-morphism first, on complexes. -/
def precomposingKilledComplexIso (V : GlCompletedHom (k := k) lam mu)
    (K : CochainComplex (GlCompletedHom (k := k) mu nu) ℤ) :
    haveI := precomposing_obj_additive (killedWeight (k := k) n lam) (killedWeight n mu)
      (killedWeight n nu) ((toKilled n lam mu).obj V)
    (((precomposing (killedWeight n lam) (killedWeight n mu) (killedWeight n nu)).obj
        ((toKilled n lam mu).obj V)).mapHomologicalComplex (ComplexShape.up ℤ)).obj
      (((toKilled n mu nu).mapHomologicalComplex (ComplexShape.up ℤ)).obj K) ≅
      ((toKilled n lam nu).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (((karCompLeft (B := Shifted (CategorifiedGl.Diagrams k m)) V _).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj K) :=
  Hom.isoOfComponents (fun p => (precomposingKilledIso n V).app (K.X p))
    fun p p' _ => ((precomposingKilledIso n V).hom.naturality (K.d p p')).symm

/-- A composite with a fixed 1-morphism last, on complexes. -/
def postcomposingKilledComplexIso (V : GlCompletedHom (k := k) mu nu)
    (K : CochainComplex (GlCompletedHom (k := k) lam mu) ℤ) :
    haveI := precomposing_additive (killedWeight (k := k) n lam) (killedWeight n mu)
      (killedWeight n nu)
    rowComplex (precomposing (killedWeight n lam) (killedWeight n mu) (killedWeight n nu))
      (((toKilled n lam mu).mapHomologicalComplex (ComplexShape.up ℤ)).obj K)
      ((toKilled n mu nu).obj V) ≅
      ((toKilled n lam nu).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (((karCompRight (B := Shifted (CategorifiedGl.Diagrams k m)) _ V).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj K) :=
  Hom.isoOfComponents (fun p => (postcomposingKilledIso n V).app (K.X p))
    fun p p' _ => ((postcomposingKilledIso n V).hom.naturality (K.d p p')).symm

/-- **The cone of a row map** is the image of the cone before killing weights. -/
theorem nonempty_rowCone_iso {V V' : GlCompletedHom (k := k) mu nu} (θ : V ⟶ V')
    (K : CochainComplex (GlCompletedHom (k := k) lam mu) ℤ) :
    haveI := precomposing_additive (killedWeight (k := k) n lam) (killedWeight n mu)
      (killedWeight n nu)
    Nonempty (CochainComplex.mappingCone (rowMap (precomposing (killedWeight n lam)
        (killedWeight n mu) (killedWeight n nu))
          (((toKilled n lam mu).mapHomologicalComplex (ComplexShape.up ℤ)).obj K)
          ((toKilled n mu nu).map θ)) ≅
      ((toKilled n lam nu).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (CochainComplex.mappingCone ((NatTrans.mapHomologicalComplex
          (karCompRightMap (B := Shifted (CategorifiedGl.Diagrams k m)) _ θ)
            (ComplexShape.up ℤ)).app K))) := by
  refine ⟨coneIsoOfIso _ _ (postcomposingKilledComplexIso n V K)
    (postcomposingKilledComplexIso n V' K) ?_ ≪≫
      (CochainComplex.mappingCone.mapHomologicalComplexIso _ (toKilled n lam nu)).symm⟩
  exact HomologicalComplex.hom_ext _ _ fun p => postcomposingKilledIso_natural n θ (K.X p)

/-- **A complex followed by a crossing in the degrees `-1`, `0`** is the image of a cone. -/
theorem nonempty_hcompComplex_double {K : BoundedHomComplex (killedWeight (k := k) n lam)
      (killedWeight n mu)} {J : CochainComplex (GlCompletedHom (k := k) lam mu) ℤ}
    (e : K.1 ≅ ((toKilled n lam mu).mapHomologicalComplex (ComplexShape.up ℤ)).obj J)
    {V V' : GlCompletedHom (k := k) mu nu} (θ : V ⟶ V')
    {Y Y' : killedWeight (k := k) n mu ⟶ killedWeight n nu} (φ : Y ⟶ Y')
    (eY : Y = (toKilled n mu nu).obj V) (eY' : Y' = (toKilled n mu nu).obj V')
    (hφ : φ ≫ eqToHom eY' = eqToHom eY ≫ (toKilled n mu nu).map θ) {a b : ℤ}
    (hab : (ComplexShape.up ℤ).Rel a b) (hD : (double φ hab).IsBounded) (ha : a = -1) :
    Nonempty (HomotopyEquiv (hcompComplex K ⟨double φ hab, hD⟩).1
      (((toKilled n lam nu).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (CochainComplex.mappingCone ((NatTrans.mapHomologicalComplex
          (karCompRightMap (B := Shifted (CategorifiedGl.Diagrams k m)) _ θ)
            (ComplexShape.up ℤ)).app J)))) := by
  subst eY eY' ha
  obtain rfl : (0 : ℤ) = b := by simpa using hab
  obtain rfl : φ = (toKilled n mu nu).map θ := by simpa using hφ
  have hJ : (((toKilled (k := k) n lam mu).mapHomologicalComplex (ComplexShape.up ℤ)).obj
      J).IsBounded :=
    K.2.subset fun p hp hz => hp (hz.of_iso ((HomologicalComplex.eval _ _ p).mapIso e).symm)
  let K' : BoundedHomComplex (killedWeight (k := k) n lam) (killedWeight n mu) := ⟨_, hJ⟩
  have := precomposing_additive (killedWeight (k := k) n lam) (killedWeight n mu)
    (killedWeight n nu)
  have : ∀ f, ((precomposing (killedWeight (k := k) n lam) (killedWeight n mu)
    (killedWeight n nu)).obj f).Additive := precomposing_obj_additive _ _ _
  have := hasMapBifunctor_of_isBounded (precomposing (killedWeight (k := k) n lam)
    (killedWeight n mu) (killedWeight n nu)) hJ hD
  refine (nonempty_rowCone_iso n θ J).map fun c => ?_
  exact (hcompComplexHomotopyEquiv (K' := K') (HomotopyEquiv.ofIso e) (.refl _)).trans
    (HomotopyEquiv.ofIso ((mapBifunctorDoubleIso _ K'.1 _).symm ≪≫ c))

/-- **A complex followed by a crossing in the degrees `0`, `1`** is the image of a cone shifted
by `-1`. -/
theorem nonempty_hcompComplex_double_shift {K : BoundedHomComplex (killedWeight (k := k) n lam)
      (killedWeight n mu)} {J : CochainComplex (GlCompletedHom (k := k) lam mu) ℤ}
    (e : K.1 ≅ ((toKilled n lam mu).mapHomologicalComplex (ComplexShape.up ℤ)).obj J)
    {V V' : GlCompletedHom (k := k) mu nu} (θ : V ⟶ V')
    {Y Y' : killedWeight (k := k) n mu ⟶ killedWeight n nu} (φ : Y ⟶ Y')
    (eY : Y = (toKilled n mu nu).obj V) (eY' : Y' = (toKilled n mu nu).obj V')
    (hφ : φ ≫ eqToHom eY' = eqToHom eY ≫ (toKilled n mu nu).map θ) {a b : ℤ}
    (hab : (ComplexShape.up ℤ).Rel a b) (hD : (double φ hab).IsBounded) (ha : a = 0) :
    Nonempty (HomotopyEquiv (hcompComplex K ⟨double φ hab, hD⟩).1
      (((toKilled n lam nu).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        ((CochainComplex.mappingCone ((NatTrans.mapHomologicalComplex
          (karCompRightMap (B := Shifted (CategorifiedGl.Diagrams k m)) _ θ)
            (ComplexShape.up ℤ)).app J))⟦(-1 : ℤ)⟧))) := by
  subst eY eY' ha
  obtain rfl : (1 : ℤ) = b := by simpa using hab
  obtain rfl : φ = (toKilled n mu nu).map θ := by simpa using hφ
  have hJ : (((toKilled (k := k) n lam mu).mapHomologicalComplex (ComplexShape.up ℤ)).obj
      J).IsBounded :=
    K.2.subset fun p hp hz => hp (hz.of_iso ((HomologicalComplex.eval _ _ p).mapIso e).symm)
  let K' : BoundedHomComplex (killedWeight (k := k) n lam) (killedWeight n mu) := ⟨_, hJ⟩
  have := precomposing_additive (killedWeight (k := k) n lam) (killedWeight n mu)
    (killedWeight n nu)
  have : ∀ f, ((precomposing (killedWeight (k := k) n lam) (killedWeight n mu)
    (killedWeight n nu)).obj f).Additive := precomposing_obj_additive _ _ _
  have h' : (ComplexShape.up ℤ).Rel (-1) (0 : ℤ) := by simp
  have := hasMapBifunctor_of_isBounded (precomposing (killedWeight (k := k) n lam)
    (killedWeight n mu) (killedWeight n nu)) hJ hD
  have := hasMapBifunctor_of_isBounded (precomposing (killedWeight (k := k) n lam)
    (killedWeight n mu) (killedWeight n nu)) hJ
    ((Set.finite_Icc (-1 : ℤ) 0).subset fun p hp => by
      by_contra hc
      refine hp (isZero_double_X ((toKilled n mu nu).map θ) h' p ?_ ?_) <;>
        · rintro rfl
          simp at hc : (double ((toKilled n mu nu).map θ) h').IsBounded)
  refine (nonempty_rowCone_iso n θ J).elim fun c => ?_
  refine (nonempty_mapBifunctor_double_iso_shift (precomposing _ _ _) K'.1
    ((toKilled n mu nu).map θ) h').map fun d => ?_
  exact (hcompComplexHomotopyEquiv (K' := K') (HomotopyEquiv.ofIso e) (.refl _)).trans
    (HomotopyEquiv.ofIso (d ≪≫ (shiftFunctor _ (-1 : ℤ)).mapIso c ≪≫
      ((((toKilled n lam nu).mapHomologicalComplex (ComplexShape.up ℤ)).commShiftIso
        (-1 : ℤ)).app _).symm))

/-- **A complex after a 1-morphism in degree zero** is the image of the composite. -/
theorem nonempty_hcompComplex_single_left {Y : killedWeight (k := k) n lam ⟶ killedWeight n mu}
    {V : GlCompletedHom (k := k) lam mu} (eY : Y = (toKilled n lam mu).obj V)
    {K : BoundedHomComplex (killedWeight (k := k) n mu) (killedWeight n nu)}
    {J : CochainComplex (GlCompletedHom (k := k) mu nu) ℤ}
    (e : K.1 ≅ ((toKilled n mu nu).mapHomologicalComplex (ComplexShape.up ℤ)).obj J) :
    Nonempty ((hcompComplex (singleComplex Y) K).1 ≅
      ((toKilled n lam nu).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (((karCompLeft (B := Shifted (CategorifiedGl.Diagrams k m)) V _).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj J)) := by
  subst eY
  have := precomposing_additive (killedWeight (k := k) n lam) (killedWeight n mu)
    (killedWeight n nu)
  have : ∀ f, ((precomposing (killedWeight (k := k) n lam) (killedWeight n mu)
    (killedWeight n nu)).obj f).Additive := precomposing_obj_additive _ _ _
  have : HasMapBifunctor ((single _ (ComplexShape.up ℤ) 0).obj ((toKilled (k := k) n lam mu).obj V))
      K.1 (precomposing (killedWeight (k := k) n lam) (killedWeight n mu) (killedWeight n nu))
      (ComplexShape.up ℤ) :=
    hasMapBifunctor_of_isBounded _ (singleComplex ((toKilled (k := k) n lam mu).obj V)).2 K.2
  exact ⟨(mapBifunctorSingleIso (precomposing _ _ _) ((toKilled n lam mu).obj V) K.1).symm ≪≫
    (((precomposing (killedWeight n lam) (killedWeight n mu) (killedWeight n nu)).obj
      ((toKilled n lam mu).obj V)).mapHomologicalComplex (ComplexShape.up ℤ)).mapIso e ≪≫
      precomposingKilledComplexIso n V J⟩

end Killed

/-- The Rickard complex without unbounded weights in the form with `E_i` on the left. -/
theorem nonempty_killedRickard_iso_eString (n : ℕ) (i : Fin (m - 1)) {lam mu : Fin m → ℤ}
    {a b : ℕ} (hab : (ReductiveDatum.gl m).coroot i lam = (b : ℤ) - a) (h0 : a = 0 ∨ b = 0)
    (hmu : lam + ((a : ℤ) - b) • glRoot m i = mu) (h : glReflect i lam = mu) :
    Nonempty ((killedRickard (k := k) n i lam mu h false).1 ≅
      ((toKilled n lam mu).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (eString (c := glBubble k m) (C := glCartan m)
          (fun a b => (ReductiveDatum.gl m).coroot_root a b) (fun a => glQ_self k a)
          (glQ_isWeightedHomogeneous k) i hab hmu)) := by
  subst h
  obtain ⟨e⟩ := nonempty_rickardComplex_iso_eString (c := glBubble k m) (C := glCartan m)
    (fun a b => (ReductiveDatum.gl m).coroot_root a b) (fun a => glQ_self k a)
    (glQ_isWeightedHomogeneous k) i hab h0 hmu
  exact ⟨((toKilled n lam (glReflect i lam)).mapHomologicalComplex (ComplexShape.up ℤ)).mapIso e⟩

variable (k) in
/-- The half slide of `gl_m` at a weight and two neighbouring nodes. -/
def glSlideCase (i j : Fin (m - 1)) (hij : (glCartan m).cartan i j = -1)
    (hji : (glCartan m).cartan j i = -1) (lam : Fin m → ℤ) :
    SlideCase (ReductiveDatum.gl m).coroot (glQ k m) (glCartan m) where
  i := i
  j := j
  hij := by
    rintro rfl
    rw [(glCartan m).cartan_diag] at hij
    omega
  unit := -glScalar k m i j
  coeff := (glScalar k m j i : k)
  linear := by
    have hne : i ≠ j := by
      rintro rfl
      rw [(glCartan m).cartan_diag] at hij
      omega
    have hd : (j : ℕ) = i + 1 ∨ (i : ℕ) = j + 1 := by
      by_contra hc
      change CartanMatrix.A (m - 1) i j = -1 at hij
      simp [CartanMatrix.A, Fin.ext_iff] at hij
      omega
    rw [glQ, if_neg hne, if_pos hd]
    simp
  d_eq := rfl
  cartan_ij := hij
  cartan_ji := hji
  base := lam
  l := (-(ReductiveDatum.gl m).coroot i lam).toNat
  r := ((ReductiveDatum.gl m).coroot i lam).toNat
  hlr := by omega
  hbase := by omega
  shift := if (ReductiveDatum.gl m).coroot i lam ≤ 0 then 1 else 0

/-- The crossing of the two strands without unbounded weights. -/
theorem killedCross_eq_map_crossPair {i j : Fin (m - 1)} (n : ℕ)
    (S : SlideCase (ReductiveDatum.gl m).coroot (glQ k m) (glCartan m)) (hi : S.i = i)
    (hj : S.j = j)
    (hij : (glCartan m).cartan j i = -1)
    (hw : wordAct (act (glRoot m)) [((1 : ℤˣ), j), (1, i)] (S.upper (glRoot m)) =
      S.target (glRoot m)) :
    ∃ (eY : killedWord (k := k) n [((1 : ℤˣ), j), (1, i)] (S.upper (glRoot m))
        (S.target (glRoot m)) hw S.shift = (toKilled n _ _).obj (U.divPowObj k (glRoot m)
          (ReductiveDatum.gl m).coroot (glQ k m) (glBubble k m) (glCartan m)
          (fun a b => (ReductiveDatum.gl m).coroot_root a b) (fun a => glQ_self k a)
          (glQ_isWeightedHomogeneous k) [((1 : ℤˣ), S.j, 1), (1, S.i, 1)] (S.upper (glRoot m))
          (S.target (glRoot m)) S.add_wtDiv_pair S.shift))
      (eY' : killedWord (k := k) n [((1 : ℤˣ), i), (1, j)] (S.upper (glRoot m))
        (S.target (glRoot m)) (wordAct_swap_pair i j _ _ hw) (S.shift - 1) =
          (toKilled n _ _).obj (U.divPowObj k (glRoot m)
          (ReductiveDatum.gl m).coroot (glQ k m) (glBubble k m) (glCartan m)
          (fun a b => (ReductiveDatum.gl m).coroot_root a b) (fun a => glQ_self k a)
          (glQ_isWeightedHomogeneous k) [((1 : ℤˣ), S.i, 1), (1, S.j, 1)] (S.upper (glRoot m))
          (S.target (glRoot m)) S.add_wtDiv_pair' (S.shift - (glCartan m).d S.i))),
      killedCross n i j (S.upper (glRoot m)) (S.target (glRoot m)) hij hw S.shift ≫ eqToHom eY' =
        eqToHom eY ≫ (toKilled n _ _).map (S.crossPair (c := glBubble k m)
          (fun a b => (ReductiveDatum.gl m).coroot_root a b) (fun a => glQ_self k a)
          (glQ_isWeightedHomogeneous k)) := by
  subst hi hj
  have h1 : ∀ (a b : Fin (m - 1)) (lam : Fin m → ℤ),
      (seqIdem k (glRoot m) lam [((1 : ℤˣ), a, 1), (1, b, 1)] [] : PreCell k
        (Letter (Fin (m - 1))) (Gen (Fin (m - 1)) (Fin m → ℤ)
          (LeftGen (Fin (m - 1)) (Fin m → ℤ)))) = 1 := fun a b lam => by
    simp [seqIdem, blockIdem_one]
  have hs : ∀ a b : Fin (m - 1), divShift (glCartan m) [((1 : ℤˣ), a, 1), (1, b, 1)] = 0 :=
    fun a b => by simp [divShift]
  refine ⟨congrArg (toKilled n _ _).obj
      (divPowObj_eq_shiftObj S.add_wtDiv_pair (h1 _ _ _) (hs _ _) S.shift).symm,
    congrArg (toKilled n _ _).obj
      (divPowObj_eq_shiftObj S.add_wtDiv_pair' (h1 _ _ _) (hs _ _) (S.shift - 1)).symm, ?_⟩
  have hspec := opOf_injective ((S.exists_crossPair (c := glBubble k m)
    (fun a b => (ReductiveDatum.gl m).coroot_root a b) (fun a => glQ_self k a)
    (glQ_isWeightedHomogeneous k)).choose_spec)
  have hη := eq_of_sandwich_id (divIdem_eq_id S.add_wtDiv_pair (h1 _ _ _))
    (divIdem_eq_id S.add_wtDiv_pair' (h1 _ _ _)) hspec
  refine (congrArg (_ ≫ ·) (eqToHom_map (toKilled n _ _)
    (divPowObj_eq_shiftObj S.add_wtDiv_pair' (h1 _ _ _) (hs _ _) (S.shift - 1)).symm).symm).trans
    (Eq.trans ?_ (congrArg (· ≫ _) (eqToHom_map (toKilled n _ _)
      (divPowObj_eq_shiftObj S.add_wtDiv_pair (h1 _ _ _) (hs _ _) S.shift).symm)))
  refine ((toKilled n _ _).map_comp _ _).symm.trans
    (Eq.trans (congrArg (toKilled n _ _).map ?_) ((toKilled n _ _).map_comp _ _))
  exact eqToHom_idemMap (B := CategorifiedGl.Diagrams k m)
    (show divShift (glCartan m) [((1 : ℤˣ), S.j, 1), (1, S.i, 1)] + S.shift = S.shift by
      rw [hs, zero_add])
    (show divShift (glCartan m) [((1 : ℤˣ), S.i, 1), (1, S.j, 1)] +
      (S.shift - (glCartan m).d S.i) = S.shift - 1 by rw [hs, zero_add]; rfl)
    (divIdem_eq_id S.add_wtDiv_pair (h1 _ _ _)) (divIdem_eq_id S.add_wtDiv_pair' (h1 _ _ _))
    (S.crossPair (c := glBubble k m)
      (fun a b => (ReductiveDatum.gl m).coroot_root a b) (fun a => glQ_self k a)
      (glQ_isWeightedHomogeneous k)) hη

/-- The half slide of a datum of a slide between the weights written in any way. -/
theorem nonempty_halfSlide_of_case (n : ℕ)
    (S : SlideCase (ReductiveDatum.gl m).coroot (glQ k m) (glCartan m)) {i j : Fin (m - 1)}
    (hi : S.i = i) (hj : S.j = j) (hji : (glCartan m).cartan j i = -1) {nu mu' nu' : Fin m → ℤ}
    (hnu : S.inner (glRoot m) = nu) (hu : S.upper (glRoot m) = mu')
    (hv : S.target (glRoot m) = nu') (hl : wordAct (act (glRoot m)) [((1 : ℤˣ), j)] S.base = nu)
    (hw : wordAct (act (glRoot m)) [((1 : ℤˣ), j), (1, i)] mu' = nu')
    (h₁ : glReflect i nu = nu') (h₂ : glReflect i S.base = mu') {t : ℤ} (ht : S.shift = t)
    (hshift : (S.r = 0 → S.shift = 1) ∧ (S.r ≠ 0 → S.shift = 0)) :
    Nonempty (HomotopyEquiv
      (hcompComplex (singleComplex (killedWord (k := k) n [((1 : ℤˣ), j)] S.base nu hl 0))
        (killedRickard n i nu nu' h₁ false)).1
      (hcompComplex (killedRickard n i S.base mu' h₂ false)
        (slideTwoTerm k n i j mu' nu' hji hw t)).1) := by
  subst hi hj hnu hu hv ht
  have hc : ∀ a : Fin (m - 1), ((glCartan m).d a : ℤ) = 1 := fun a => rfl
  have h1 : (seqIdem k (glRoot m) S.base [((1 : ℤˣ), S.j, 1)] [] : PreCell k
      (Letter (Fin (m - 1))) (Gen (Fin (m - 1)) (Fin m → ℤ)
        (LeftGen (Fin (m - 1)) (Fin m → ℤ)))) = 1 := by
    simp [seqIdem, blockIdem_one]
  have eY := congrArg (toKilled (k := k) n S.base (S.inner (glRoot m))).obj
    (divPowObj_eq_shiftObj S.add_wtDiv_strand h1 (by simp [divShift]) 0).symm
  obtain ⟨eR, eR', hφ⟩ := killedCross_eq_map_crossPair n S rfl rfl hji hw
  refine (nonempty_killedRickard_iso_eString (k := k) n S.i S.hbase S.hlr rfl h₂).elim fun eK => ?_
  by_cases hr : S.r = 0
  · refine (nonempty_killedRickard_iso_eString (k := k) n S.i
      (S.coroot_inner (α := glRoot m) (fun a b => (ReductiveDatum.gl m).coroot_root a b)
        (S.exponents_zero hr)) (Or.inr rfl) (S.inner_add (S.exponents_zero hr)) h₁).elim
          fun eJ => ?_
    refine (nonempty_hcompComplex_single_left n eY eJ).elim fun eL => ?_
    refine (S.nonempty_halfSlide_zero (c := glBubble k m)
      (fun a b => (ReductiveDatum.gl m).coroot_root a b) (fun a => glQ_self k a)
      (glQ_isWeightedHomogeneous k) (fun a b => glQ_eq_rename_swap k b a) hr
      ((hshift.1 hr).trans (hc S.i).symm)).elim fun eS => ?_
    refine (nonempty_hcompComplex_double n eK _ _ eR eR' hφ
      (show (ComplexShape.up ℤ).Rel (-S.shift) (1 - S.shift) by simp; omega)
      (slideTwoTerm k n S.i S.j _ _ hji hw S.shift).2
      (by rw [hshift.1 hr])).map fun eD => ?_
    exact (HomotopyEquiv.ofIso eL).trans
      ((Functor.mapHomotopyEquiv (toKilled (k := k) n S.base (S.target (glRoot m)))
        (by exact eS)).trans
        eD.symm)
  · refine (nonempty_killedRickard_iso_eString (k := k) n S.i
      (S.coroot_inner (α := glRoot m) (fun a b => (ReductiveDatum.gl m).coroot_root a b)
        (S.exponents_pos hr)) (Or.inl rfl) (S.inner_add (S.exponents_pos hr)) h₁).elim
          fun eJ => ?_
    refine (nonempty_hcompComplex_single_left n eY eJ).elim fun eL => ?_
    refine (S.nonempty_halfSlide_pos (c := glBubble k m)
      (fun a b => (ReductiveDatum.gl m).coroot_root a b) (fun a => glQ_self k a)
      (glQ_isWeightedHomogeneous k) (fun a b => glQ_eq_rename_swap k b a) hr
      (hshift.2 hr)).elim fun eS => ?_
    refine (nonempty_hcompComplex_double_shift n eK _ _ eR eR' hφ
      (show (ComplexShape.up ℤ).Rel (-S.shift) (1 - S.shift) by simp; omega)
      (slideTwoTerm k n S.i S.j _ _ hji hw S.shift).2
      (by rw [hshift.2 hr, neg_zero])).map fun eD => ?_
    exact (HomotopyEquiv.ofIso eL).trans
      ((Functor.mapHomotopyEquiv (toKilled (k := k) n S.base (S.target (glRoot m)))
        (by exact eS)).trans
        eD.symm)

variable (n) in
/-- **The half slide.**  For neighbouring nodes `i`, `j` the strand `E_j`, then the Rickard complex
of `i`, is homotopy equivalent to the Rickard complex, then the two crossing strands. -/
theorem nonempty_halfSlide (i j : Fin (m - 1)) (hij : (glCartan m).cartan i j = -1)
    (hji : (glCartan m).cartan j i = -1) (mu nu : Fin m → ℤ)
    (hl : wordAct (act (glRoot m)) [((1 : ℤˣ), j)] mu = nu)
    (hw : wordAct (act (glRoot m)) [((1 : ℤˣ), j), (1, i)] (glReflect i mu) = glReflect i nu) :
    Nonempty (HomotopyEquiv
      (hcompComplex (singleComplex (killedWord (k := k) n [((1 : ℤˣ), j)] mu nu hl 0))
        (killedRickard n i nu (glReflect i nu) rfl false)).1
      (hcompComplex (killedRickard n i mu (glReflect i mu) rfl false)
        (slideTwoTerm k n i j (glReflect i mu) (glReflect i nu) hji hw
          (if (ReductiveDatum.gl m).coroot i mu ≤ 0 then 1 else 0))).1) := by
  have hnu : mu + glRoot m j = nu := by rw [← hl]; simp [act]
  have hu : mu + (((-(ReductiveDatum.gl m).coroot i mu).toNat : ℤ) -
      ((ReductiveDatum.gl m).coroot i mu).toNat) • glRoot m i = glReflect i mu := by
    rw [show (((-(ReductiveDatum.gl m).coroot i mu).toNat : ℤ) -
      ((ReductiveDatum.gl m).coroot i mu).toNat) = -(ReductiveDatum.gl m).coroot i mu by omega,
      glReflect, neg_smul, sub_eq_add_neg]
  have hv : mu + (glRoot m j + (((-(ReductiveDatum.gl m).coroot i mu).toNat : ℤ) + 1 -
      ((ReductiveDatum.gl m).coroot i mu).toNat) • glRoot m i) = glReflect i nu := by
    rw [show (((-(ReductiveDatum.gl m).coroot i mu).toNat : ℤ) + 1 -
      ((ReductiveDatum.gl m).coroot i mu).toNat) = -(ReductiveDatum.gl m).coroot i mu + 1 by omega,
      glReflect, ← hnu, map_add, (ReductiveDatum.gl m).coroot_root,
      show (ReductiveDatum.gl m).cartan.cartan i j = -1 from hij]
    simp [add_smul]
    abel
  refine nonempty_halfSlide_of_case n (glSlideCase k i j hij hji mu) rfl rfl hji hnu hu hv hl hw
    rfl rfl rfl ⟨fun hr => if_pos ?_, fun hr => if_neg ?_⟩ <;>
  · simp only [glSlideCase] at hr; omega

end FoamCat

end
