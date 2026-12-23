import Canon.LanglandsStatement.Satake.ConvolutionStructure.Monoidal
import Canon.Lemmas.LanglandsSatake.Convolution.ConvolutionMembers

/-!
# The tensor product of a convolution structure is `m_! (A ⊠~ B)`

For a connected reductive group the direct images `m_! (A ⊠~ B)` of the twisted exterior products
carry classes on the torsors of loops that are natural, universal and the same for all convolution
structures. The classes of a structure are those of exactly one isomorphism `A ⊗ B ≅ m_! (A ⊠~ B)`,
natural in `A` and `B`, and a map between the products of two structures respects the classes if and
only if it respects these isomorphisms.

## Main definitions

* `LanglandsStatement.MatrixRealisation.convolutionModule`: the functor `(M, N) ↦ H^0 m_! (M ⊠~ N)`.

## Main results

* `LanglandsStatement.MatrixRealisation.exists_universal_convolution_class`
* `LanglandsStatement.MatrixRealisation.ConvolutionStructure.exists_isos_directImage`
* `LanglandsStatement.MatrixRealisation.ConvolutionStructure.exists_isos_directImage_comp`
-/

noncomputable section

universe e v₁ v₂ v₃ u₁ u₂ u₃ u

open CategoryTheory CategoryTheory.MonoidalCategory AlgebraicGeometry ClassicalLanglands
  DerivedGeometry LanglandsSatake

namespace LanglandsStatement.MatrixRealisation

section General

variable {D : Type u₁} [Category.{v₁} D] {D' : Type u₂} [Category.{v₂} D'] {A : Type u₃}
  [Category.{v₃} A] [Abelian A] [HasExt.{e} A] (L : D ⥤ D') (F : D' ⥤ A)

/-- Two objects with universal families of the same classes are isomorphic by exactly one map that
takes one family to the other. -/
theorem exists_iso_of_universal_classes {N : A}
    {K : ∀ Z : D, Set (∀ n, Abelian.Ext (F.obj (L.obj Z)) N n)} {S : D → Prop} {T Q : D} (hT : S T)
    (hQ : S Q) {ψ : ∀ n, Abelian.Ext (F.obj (L.obj T)) N n}
    {κ : ∀ n, Abelian.Ext (F.obj (L.obj Q)) N n}
    (hψ : ∀ Y, S Y → Set.BijOn (fun f : Y ⟶ T => gradedPre (F.map (L.map f)) ψ) Set.univ (K Y))
    (hκ : ∀ Y, S Y → Set.BijOn (fun f : Y ⟶ Q => gradedPre (F.map (L.map f)) κ) Set.univ (K Y)) :
    ∃ e : T ≅ Q, ∀ f, gradedPre (F.map (L.map f)) κ = ψ ↔ f = e.hom := by
  have self : ψ ∈ K T := by
    simpa [gradedPre_id] using (hψ T hT).mapsTo (Set.mem_univ (𝟙 _))
  have self' : κ ∈ K Q := by
    simpa [gradedPre_id] using (hκ Q hQ).mapsTo (Set.mem_univ (𝟙 _))
  obtain ⟨a, -, ha⟩ := (hκ T hT).surjOn self
  obtain ⟨b, -, hb⟩ := (hψ Q hQ).surjOn self'
  dsimp only at ha hb
  refine ⟨⟨a, b, (hψ T hT).injOn trivial trivial ?_, (hκ Q hQ).injOn trivial trivial ?_⟩,
    fun f => ⟨fun h => (hκ T hT).injOn trivial trivial (h.trans ha.symm), fun h => h ▸ ha⟩⟩
  · rw [L.map_comp, F.map_comp, ← gradedPre_gradedPre, L.map_id, F.map_id, gradedPre_id, hb, ha]
  · rw [L.map_comp, F.map_comp, ← gradedPre_gradedPre, L.map_id, F.map_id, gradedPre_id, ha, hb]

/-- Maps that take universal classes to given ones respect the maps of the classes. -/
private theorem comp_eq_comp_of_gradedPre {N N' : A} {T T' Q Q' : D}
    {ψ : ∀ n, Abelian.Ext (F.obj (L.obj T)) N n} {ψ' : ∀ n, Abelian.Ext (F.obj (L.obj T')) N' n}
    {κ : ∀ n, Abelian.Ext (F.obj (L.obj Q)) N n} {κ' : ∀ n, Abelian.Ext (F.obj (L.obj Q')) N' n}
    {x : N ⟶ N'} {t : T ⟶ T'} {q : Q ⟶ Q'} {e : T ⟶ Q} {e' : T' ⟶ Q'}
    (hinj : Function.Injective fun f : T ⟶ Q' => gradedPre (F.map (L.map f)) κ')
    (ht : gradedPre (F.map (L.map t)) ψ' = gradedPost ψ x)
    (hq : gradedPre (F.map (L.map q)) κ' = gradedPost κ x)
    (he : gradedPre (F.map (L.map e)) κ = ψ) (he' : gradedPre (F.map (L.map e')) κ' = ψ') :
    t ≫ e' = e ≫ q := by
  refine hinj ?_
  dsimp only
  rw [L.map_comp, L.map_comp, F.map_comp, F.map_comp, ← gradedPre_gradedPre,
    ← gradedPre_gradedPre, he', ht, hq, ← gradedPre_gradedPost, he]

end General

attribute [local instance] smooth_latticeAmbient smooth_graphAmbient_prod SheafOfModules.hasExt

variable {k : Type u} [Field k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] (ρ : MatrixRealisation k H)

/-- The convolution `m_! (M ⊠~ N)` in degree zero. -/
def convolutionModule (a b : ℕ) :
    SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient b k)) ⥤
      SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient a k)) ⥤
        SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient b k)) :=
  letI := HasDerivedCategory.standard
    (SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient b k)))
  convolution ρ a b ⋙ (Functor.whiskeringRight _ _ _).obj (DerivedCategory.homologyFunctor _ 0)

/-- The convolution of two maps in degree zero. -/
theorem convolutionModule_map (a b : ℕ)
    {M M' : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient b k))}
    {N N' : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient a k))} (u : M ⟶ M')
    (v : N ⟶ N') :
    let := HasDerivedCategory.standard
      (SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient b k)))
    ((ρ.convolutionModule a b).map u).app N ≫ ((ρ.convolutionModule a b).obj M').map v =
      (DerivedCategory.homologyFunctor _ 0).map
        (((convolution ρ a b).map u).app N ≫ ((convolution ρ a b).obj M').map v) :=
  let := HasDerivedCategory.standard
    (SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient b k)))
  (Functor.map_comp _ _ _).symm

variable [IsAlgClosed k] {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  (P : HopfAlgebra.BorelTorus k H X)

variable {ρ P} in
/-- At levels far apart the classes of a convolution structure are universal and its members lie in
the windows. -/
theorem ConvolutionStructure.exists_isUniversalFromZero (c : ρ.ConvolutionStructure P)
    (A B : ρ.SatakeCategory P) :
    let := c.toMonoidalCategory
    ∃ n₀, ∀ a b, n₀ ≤ a → a + n₀ ≤ b → IsUniversalFromZero c.pairing A B a b :=
  let := c.toMonoidalCategory
  (c.isConvolutionPairing.2.1.exists_bijOn A B).elim fun n₁ h₁ =>
    ⟨n₁ + satakeLevel ρ P A + satakeLevel ρ P B + satakeLevel ρ P (A ⊗ B), fun a b ha hb =>
      ⟨by omega, by omega, by omega, by omega, fun Y hY =>
        h₁ 0 a b (by omega) (by omega) Y hY (vanishesOffLevel_self ρ P hY)⟩⟩

variable [ConnectedSpace (PrimeSpectrum H)] (hG : HopfAlgebra.IsReductive k H)

section Window

variable {a b : ℕ} (hab : a ≤ b)

include hG hab in
/-- The convolutions `m_! (M ⊠~ N)` of modules of two windows are modules of the Satake category. -/
theorem isSatakeModule_convolutionModule (M : (windowModules ρ P a b).FullSubcategory)
    (N : (windowModules ρ P 0 a).FullSubcategory) :
    ρ.IsSatakeModule P b (((ρ.convolutionModule a b).obj M.obj).obj N.obj) :=
  isSatakeModule_homology_convolution hG hab
    (CategoryTheory.Prod.fst (windowModules ρ P a b).FullSubcategory
      (windowModules ρ P 0 a).FullSubcategory)
    (CategoryTheory.Prod.snd (windowModules ρ P a b).FullSubcategory
      (windowModules ρ P 0 a).FullSubcategory) (M, N)

set_option maxHeartbeats 400000 in
-- the types of the classes are long
include hG hab in
/-- **The direct image of the twisted product has universal classes**, naturally in both factors,
in the window of level `a ≤ b`. -/
theorem exists_universal_convolution_class :
    ∃ κ : ∀ (M : (windowModules ρ P a b).FullSubcategory)
        (N : (windowModules ρ P 0 a).FullSubcategory) (n : ℕ),
        Abelian.Ext ((modulePullback (graphComp ρ 0 a b)).obj
          ((graphLift ρ 0 b).obj (((ρ.convolutionModule a b).obj M.obj).obj N.obj)))
          (liftProduct ρ 0 a b M.obj N.obj) n,
      (∀ (M : (windowModules ρ P a b).FullSubcategory)
          (N : (windowModules ρ P 0 a).FullSubcategory)
          (Y : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient b k))),
        ρ.IsSatakeModule P b Y → Set.BijOn
          (fun f : Y ⟶ ((ρ.convolutionModule a b).obj M.obj).obj N.obj => gradedPre
            ((modulePullback (graphComp ρ 0 a b)).map ((graphLift ρ 0 b).map f)) (κ M N))
          Set.univ (codimensionClasses (graphComp ρ 0 a b) (jetsDimension k H (2 * a))
            ((graphLift ρ 0 b).obj Y) (liftProduct ρ 0 a b M.obj N.obj) : Set _)) ∧
      ∀ {M M' : (windowModules ρ P a b).FullSubcategory}
        {N N' : (windowModules ρ P 0 a).FullSubcategory} (u : M ⟶ M') (v : N ⟶ N'),
        gradedPre ((modulePullback (graphComp ρ 0 a b)).map ((graphLift ρ 0 b).map
          (((ρ.convolutionModule a b).map u.hom).app _ ≫
            ((ρ.convolutionModule a b).obj _).map v.hom))) (κ M' N') =
          gradedPost (κ M N) (((externalProduct (graphAmbient ρ a b) (graphAmbient ρ 0 a)).map
            ((graphLift ρ a b).map u.hom)).app _ ≫
              ((externalProduct (graphAmbient ρ a b) (graphAmbient ρ 0 a)).obj _).map
                ((graphLift ρ 0 a).map v.hom)) := by
  obtain ⟨ψ, hψ, hnat⟩ := exists_natural_universal_windows (P := P) (ρ := ρ) hG hab
    (CategoryTheory.Prod.fst (windowModules ρ P a b).FullSubcategory
      (windowModules ρ P 0 a).FullSubcategory)
    (CategoryTheory.Prod.snd (windowModules ρ P a b).FullSubcategory
      (windowModules ρ P 0 a).FullSubcategory)
  refine ⟨fun M N => ψ (M, N), fun M N => hψ (M, N), fun {M M' N N'} u v => ?_⟩
  refine Eq.trans ?_ (hnat (x := (M, N)) (y := (M', N')) (u, v))
  exact congrArg (fun t => gradedPre ((modulePullback (graphComp ρ 0 a b)).map
    ((graphLift ρ 0 b).map t)) (ψ (M', N'))) (convolutionModule_map ρ a b u.hom v.hom)

include hG hab in
/-- A module with universal classes for two modules of the windows is the direct image of their
twisted product, by exactly one map of the classes. -/
theorem exists_iso_convolutionModule (M : (windowModules ρ P a b).FullSubcategory)
    (N : (windowModules ρ P 0 a).FullSubcategory)
    {T : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient b k))}
    (hT : ρ.IsSatakeModule P b T)
    {κ : ∀ n, Abelian.Ext ((modulePullback (graphComp ρ 0 a b)).obj
      ((graphLift ρ 0 b).obj (((ρ.convolutionModule a b).obj M.obj).obj N.obj)))
      (liftProduct ρ 0 a b M.obj N.obj) n}
    (hκ : ∀ Y, ρ.IsSatakeModule P b Y → Set.BijOn
      (fun f : Y ⟶ ((ρ.convolutionModule a b).obj M.obj).obj N.obj => gradedPre
        ((modulePullback (graphComp ρ 0 a b)).map ((graphLift ρ 0 b).map f)) κ)
      Set.univ (codimensionClasses (graphComp ρ 0 a b) (jetsDimension k H (2 * a))
        ((graphLift ρ 0 b).obj Y) (liftProduct ρ 0 a b M.obj N.obj) : Set _))
    {ψ : ∀ n, Abelian.Ext ((modulePullback (graphComp ρ 0 a b)).obj ((graphLift ρ 0 b).obj T))
      (liftProduct ρ 0 a b M.obj N.obj) n}
    (hψ : ∀ Y, ρ.IsSatakeModule P b Y → Set.BijOn
      (fun f : Y ⟶ T => gradedPre
        ((modulePullback (graphComp ρ 0 a b)).map ((graphLift ρ 0 b).map f)) ψ)
      Set.univ (codimensionClasses (graphComp ρ 0 a b) (jetsDimension k H (2 * a))
        ((graphLift ρ 0 b).obj Y) (liftProduct ρ 0 a b M.obj N.obj) : Set _)) :
    ∃ e : T ≅ ((ρ.convolutionModule a b).obj M.obj).obj N.obj, ∀ f,
      gradedPre ((modulePullback (graphComp ρ 0 a b)).map ((graphLift ρ 0 b).map f)) κ = ψ ↔
        f = e.hom :=
  exists_iso_of_universal_classes (graphLift ρ 0 b) (modulePullback (graphComp ρ 0 a b)) hT
    (ρ.isSatakeModule_convolutionModule P hG hab M N) hψ hκ

end Window

include hG in
/-- **The tensor product of a convolution structure is the direct image of the twisted product**:
there are classes of `m_! (A ⊠~ B)`, the same for all structures, such that those of `A ⊗ B` belong
to exactly one map to `m_! (A ⊠~ B)`, an isomorphism that is natural in `A` and `B`. -/
theorem ConvolutionStructure.exists_isos_directImage :
    ∃ κ : ∀ (A B : ρ.SatakeCategory P) (a b n : ℕ),
        Abelian.Ext ((modulePullback (graphComp ρ 0 a b)).obj ((graphLift ρ 0 b).obj
          (((ρ.convolutionModule a b).obj (StableSystem.obj A.obj b)).obj
            (StableSystem.obj B.obj a)))) (liftPair ρ P A B 0 a b) n,
      ∀ c : ρ.ConvolutionStructure P,
        ∃ e : ∀ (A B : ρ.SatakeCategory P) (a b : ℕ),
            StableSystem.obj (c.tensorObj A B).obj b ⟶
              ((ρ.convolutionModule a b).obj (StableSystem.obj A.obj b)).obj
                (StableSystem.obj B.obj a),
          (∀ A B, ∃ n₀, ∀ a b, n₀ ≤ a → a + n₀ ≤ b → IsIso (e A B a b) ∧
            ∀ f, gradedPre ((modulePullback (graphComp ρ 0 a b)).map ((graphLift ρ 0 b).map f))
              (κ A B a b) = c.pairing A B 0 a b ↔ f = e A B a b) ∧
          ∀ {A A' B B' : ρ.SatakeCategory P} (f : A ⟶ A') (g : B ⟶ B')
            (fs : StableSystem.compatibleFamilies k A.obj A'.obj)
            (gs : StableSystem.compatibleFamilies k B.obj B'.obj)
            (hs : StableSystem.compatibleFamilies k (c.tensorObj A B).obj (c.tensorObj A' B').obj),
            StableSystem.Hom.mk fs = f.hom → StableSystem.Hom.mk gs = g.hom →
            StableSystem.Hom.mk hs = (c.tensorHom f g).hom → ∃ n₀, ∀ a b, n₀ ≤ a → a + n₀ ≤ b →
              hs.1 b ≫ e A' B' a b = e A B a b ≫ ((ρ.convolutionModule a b).map (fs.1 b)).app _ ≫
                ((ρ.convolutionModule a b).obj _).map (gs.1 a) := by
  classical
  choose K hK hnat using fun (a b : ℕ) (h : a ≤ b) => ρ.exists_universal_convolution_class P hG h
  let W (A B : ρ.SatakeCategory P) (a b : ℕ) : Prop := a ≤ b ∧
    windowModules ρ P a b (StableSystem.obj A.obj b) ∧
      windowModules ρ P 0 a (StableSystem.obj B.obj a)
  let κ (A B : ρ.SatakeCategory P) (a b : ℕ) : ∀ n,
      Abelian.Ext ((modulePullback (graphComp ρ 0 a b)).obj ((graphLift ρ 0 b).obj
        (((ρ.convolutionModule a b).obj (StableSystem.obj A.obj b)).obj
          (StableSystem.obj B.obj a)))) (liftPair ρ P A B 0 a b) n :=
    if h : W A B a b then K a b h.1 ⟨_, h.2.1⟩ ⟨_, h.2.2⟩ else 0
  have hκ (A B a b) (h : W A B a b) : κ A B a b = K a b h.1 ⟨_, h.2.1⟩ ⟨_, h.2.2⟩ := dif_pos h
  refine ⟨κ, fun c => ?_⟩
  let := c.toMonoidalCategory
  choose N hN using c.exists_isUniversalFromZero
  have hW (A B a b) (ha : N A B ≤ a) (hb : a + N A B ≤ b) : W A B a b :=
    have h := hN A B a b ha hb
    ⟨h.le, windowModules_member h.le h.level_left,
      windowModules_member (Nat.zero_le a) h.level_right⟩
  have key (A B a b) : ∃ e : StableSystem.obj (A ⊗ B).obj b ⟶
      ((ρ.convolutionModule a b).obj (StableSystem.obj A.obj b)).obj (StableSystem.obj B.obj a),
        N A B ≤ a → a + N A B ≤ b → IsIso e ∧
          ∀ f, gradedPre ((modulePullback (graphComp ρ 0 a b)).map ((graphLift ρ 0 b).map f))
            (κ A B a b) = c.pairing A B 0 a b ↔ f = e := by
    by_cases hab : N A B ≤ a ∧ a + N A B ≤ b
    · have h := hN A B a b hab.1 hab.2
      have w := hW A B a b hab.1 hab.2
      rw [hκ A B a b w]
      obtain ⟨e, he⟩ := ρ.exists_iso_convolutionModule P hG w.1 ⟨_, w.2.1⟩ ⟨_, w.2.2⟩
        (windowModules_member (Nat.zero_le b) h.level_tensor).1 (hK a b w.1 _ _) h.bijOn
      exact ⟨e.hom, fun _ _ => ⟨inferInstance, he⟩⟩
    · exact ⟨0, fun ha hb => (hab ⟨ha, hb⟩).elim⟩
  choose e he using key
  refine ⟨e, fun A B => ⟨N A B, fun a b => he A B a b⟩, fun {A A' B B'} f g fs gs hs hf hg hh => ?_⟩
  obtain ⟨n, hn⟩ := c.isConvolutionPairing.1.exists_eq hf hg hh
  refine ⟨N A B + N A' B' + n, fun a b ha hb => ?_⟩
  have w := hW A B a b (by omega) (by omega)
  have w' := hW A' B' a b (by omega) (by omega)
  have h := ((he A B a b (by omega) (by omega)).2 _).2 rfl
  have h' := ((he A' B' a b (by omega) (by omega)).2 _).2 rfl
  have hT := (windowModules_member (Nat.zero_le b)
    (hN A B a b (by omega) (by omega)).level_tensor).1
  rw [hκ A B a b w] at h
  rw [hκ A' B' a b w'] at h'
  have hq := hnat a b w.1 (M := ⟨_, w.2.1⟩) (M' := ⟨_, w'.2.1⟩) (N := ⟨_, w.2.2⟩)
    (N' := ⟨_, w'.2.2⟩) ⟨fs.1 b⟩ ⟨gs.1 a⟩
  have hinj := (hK a b w'.1 ⟨_, w'.2.1⟩ ⟨_, w'.2.2⟩ _ hT).injOn
  dsimp only at hq
  exact comp_eq_comp_of_gradedPre (graphLift ρ 0 b) (modulePullback (graphComp ρ 0 a b))
    (Set.injOn_univ.1 hinj) (hn 0 a b (by omega) (by omega)) hq h h'

include hG in
/-- **The tensor products of all convolution structures are `m_! (A ⊠~ B)`**, naturally and so that
a map between those of two structures respects the classes if and only if it respects the
isomorphisms with `m_! (A ⊠~ B)`. -/
theorem ConvolutionStructure.exists_isos_directImage_comp :
    ∃ e : ∀ (c : ρ.ConvolutionStructure P) (A B : ρ.SatakeCategory P) (a b : ℕ),
        StableSystem.obj (c.tensorObj A B).obj b ⟶
          ((ρ.convolutionModule a b).obj (StableSystem.obj A.obj b)).obj (StableSystem.obj B.obj a),
      (∀ c A B, ∃ n₀, ∀ a b, n₀ ≤ a → a + n₀ ≤ b → IsIso (e c A B a b)) ∧
      (∀ (c : ρ.ConvolutionStructure P) {A A' B B' : ρ.SatakeCategory P} (f : A ⟶ A') (g : B ⟶ B')
        (fs : StableSystem.compatibleFamilies k A.obj A'.obj)
        (gs : StableSystem.compatibleFamilies k B.obj B'.obj)
        (hs : StableSystem.compatibleFamilies k (c.tensorObj A B).obj (c.tensorObj A' B').obj),
        StableSystem.Hom.mk fs = f.hom → StableSystem.Hom.mk gs = g.hom →
        StableSystem.Hom.mk hs = (c.tensorHom f g).hom → ∃ n₀, ∀ a b, n₀ ≤ a → a + n₀ ≤ b →
          hs.1 b ≫ e c A' B' a b = e c A B a b ≫ ((ρ.convolutionModule a b).map (fs.1 b)).app _ ≫
            ((ρ.convolutionModule a b).obj _).map (gs.1 a)) ∧
      ∀ (c c' : ρ.ConvolutionStructure P) (A B : ρ.SatakeCategory P), ∃ n₀, ∀ a b, n₀ ≤ a →
        a + n₀ ≤ b → ∀ h : StableSystem.obj (c.tensorObj A B).obj b ⟶
          StableSystem.obj (c'.tensorObj A B).obj b,
          gradedPre ((modulePullback (graphComp ρ 0 a b)).map ((graphLift ρ 0 b).map h))
              (c'.pairing A B 0 a b) = c.pairing A B 0 a b ↔ h ≫ e c' A B a b = e c A B a b := by
  obtain ⟨κ, hκ⟩ := exists_isos_directImage ρ P hG
  choose e he hnat using hκ
  choose N hN using he
  refine ⟨e, fun c A B => ⟨N c A B, fun a b ha hb => (hN c A B a b ha hb).1⟩, hnat,
    fun c c' A B => ⟨N c A B + N c' A B, fun a b ha hb h => ?_⟩⟩
  rw [← ((hN c' A B a b (by omega) (by omega)).2 _).2 rfl, gradedPre_gradedPre,
    ← (modulePullback (graphComp ρ 0 a b)).map_comp, ← (graphLift ρ 0 b).map_comp]
  exact (hN c A B a b (by omega) (by omega)).2 _

end LanglandsStatement.MatrixRealisation

end
