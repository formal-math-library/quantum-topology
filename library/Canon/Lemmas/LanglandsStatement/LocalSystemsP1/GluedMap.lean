import Canon.Lemmas.InfinityCat.PathFibreProduct.DiagonalMap
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.ChartGluing
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.TrivialLocalSystemUnique

/-!
# The map from the self-intersection of the origin to glued local systems

Let a scheme be covered by two opens and let `c` be a family of local systems on their
intersection, parametrised by a prestack `Q`, that is trivial along `z : Z ⟶ Q`.  A trivial local
system on the whole scheme restricts to the two opens, and the triviality moves the paths of the
self-intersection of `z` to paths on the intersection, constant on the diagonal.  By gluing this is
a map from the self-intersection to the local systems, under which the diagonal is a trivial local
system.

## Main results

* `LanglandsStatement.exists_gluedMap`
* `LanglandsStatement.areNaturallyEquivalentOver_uncurry_of_trivial`: on a chart the glued map is
  evaluated to the projection.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits AlgebraicGeometry Simplicial
open DerivedGeometry InfinityCat SSet.ArrowRetraction

noncomputable section

namespace InfinityCat

variable {S : SSet.{u}}

/-- The map of a strict cone to a fibre product by paths is natural in the cone. -/
theorem pathFibreProduct.comp_lift {T T' X U V : Over S} {f : X ⟶ V} {g : U ⟶ V} (t : T' ⟶ T)
    (a : T ⟶ X) (b : T ⟶ U) (h : a ≫ f = b ≫ g) (h' : (t ≫ a) ≫ f = (t ≫ b) ≫ g) :
    t ≫ lift a b h = lift (t ≫ a) (t ≫ b) h' := by
  obtain ⟨h₁, h₂, h₃⟩ := lift_projections a b h
  obtain ⟨h₁', h₂', h₃'⟩ := lift_projections (t ≫ a) (t ≫ b) h'
  refine Over.OverMorphism.ext (pathFibreProduct.hom_ext ?_ ?_ ?_)
  · rw [h₁', Over.comp_left, Category.assoc, h₁]; rfl
  · rw [h₂', Over.comp_left, Category.assoc, h₂]; rfl
  · rw [h₃', Over.comp_left, comp_whiskerRight_assoc, h₃, whiskerRight_fst_assoc]
    rfl

/-- The adjunct of a map restricted along `j` is the restricted adjunct. -/
theorem mappingFibration.uncurry_precomp_left {N N' W T : Over S} (j : N' ⟶ N)
    (f : T ⟶ mappingFibration N W) :
    (uncurry (f ≫ precomp j W)).left = pairsEnd j T ≫ (uncurry f).left := by
  rw [← constTriple_adjunctMap, ← constTriple_adjunctMap, adjunctMap_precomp, ← Category.assoc,
    constTriple_endMap, Category.assoc]

/-- Maps into a mapping object that are homotopic over the base have homotopic adjuncts. -/
theorem mappingFibration.areNaturallyEquivalentOver_uncurry [SSet.Quasicategory S] {N W T : Over S}
    (hW : SSet.leftFibrations W.hom) {f g : T ⟶ mappingFibration N W}
    (h : AreNaturallyEquivalentOver (mappingFibration N W).hom f.left g.left) :
    AreNaturallyEquivalentOver W.hom (uncurry f).left (uncurry g).left := by
  obtain ⟨-, H, h₀, h₁, hH, -⟩ := h
  rw [Over.w f] at hH
  let m : pullback T.hom N.hom ⊗ Δ[1] ⟶ pullback (mappingFibration N W).hom N.hom :=
    pullback.lift ((pullback.fst _ _ ▷ Δ[1]) ≫ H) (fst _ _ ≫ pullback.snd _ _) (by
      rw [Category.assoc, hH, whiskerRight_fst_assoc, pullback.condition, Category.assoc])
  refine SSet.areNaturallyEquivalentOver_of_overHomotopy
    (T := Over.mk (pullback.snd T.hom N.hom ≫ N.hom)) hW (m ≫ (eval N W).left) ?_ ?_ ?_
  · refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ (eval N W).left) ?_)
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, pullback.lift_fst, SSet.ι₀_comp_assoc, h₀]
      exact (pullback.lift_fst _ _ _).symm
    · rw [Category.assoc, pullback.lift_snd]
      exact (SSet.ι₀_fst_assoc _ _).trans (pullback.lift_snd _ _ _).symm
  · refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ (eval N W).left) ?_)
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, pullback.lift_fst, SSet.ι₁_comp_assoc, h₁]
      exact (pullback.lift_fst _ _ _).symm
    · rw [Category.assoc, pullback.lift_snd]
      exact (SSet.ι₁_fst_assoc _ _).trans (pullback.lift_snd _ _ _).symm
  · exact (Category.assoc _ _ _).trans ((congrArg (m ≫ ·) (Over.w (eval N W))).trans
      ((pullback.lift_snd_assoc _ _ _ _).trans (Category.assoc _ _ _)))

end InfinityCat

namespace LanglandsStatement

variable {k : Type u} [CommRing k] {X U U₁ U₂ : Over (Spec (CommRingCat.of k))}

/-- **The glued map.** A family `c` on the intersection of two opens that is trivial along `z`
gives a map `g` from the self-intersection of `z` to the local systems that takes the diagonal to
a trivial local system.  It is an equivalence as soon as the map `φ` to the fibre product of the
local systems on the opens is, which is a trivial local system followed by the restrictions on
both projections.  Followed by the two restrictions `g` is `φ`, and the path of `φ` is, up to the
homotopy `L`, the image under `c` of the path of `z`, carried along the triviality `H`. -/
theorem exists_gluedMap {a : U ⟶ U₁} {b : U ⟶ U₂} {c : U₁ ⟶ X} {d : U₂ ⟶ X}
    [IsOpenImmersion c.left] [IsOpenImmersion d.left] (hab : IsPullback a b c d)
    (hcov : Set.range c.left ∪ Set.range d.left = Set.univ) (Z : Prestack k)
    (hbasic : ∀ (s : (animatedAlgebras k) _⦋0⦌) (n : ℕ)
      (f : Fin n → pointRing (animatedAlgebras.piZero k) (𝟙 (animatedAlgebras k)) s),
      Ideal.span (Set.range f) = ⊤ →
        LeftLocalization.Restricts (LeftLocalization.subι (LeftLocalization.sliceEnd s)
          (fullSubcomplex _ (unitArrows (animatedAlgebras.piZero k) f))) Z.obj)
    {Q : Over (animatedAlgebras k : SSet.{u + 1})} (hQ : SSet.leftFibrations Q.hom) (z : Z.obj ⟶ Q)
    (cQ : Q ⟶ mappingFibration (schemeDeRham U).obj Z.obj)
    (hc : AreNaturallyEquivalentOver Z.obj.hom
      (pullback.map Z.obj.hom (schemeDeRham U).obj.hom (localSystems U Z).obj.hom
          (schemeDeRham U).obj.hom (z ≫ cQ).left (𝟙 _) (𝟙 _)
          ((Category.comp_id _).trans (Over.w (z ≫ cQ)).symm) (by simp) ≫
        (universalLocalSystem U Z).left)
      (pullback.fst Z.obj.hom (schemeDeRham U).obj.hom)) :
    ∃ (τ : Z.obj ⟶ (localSystems X Z).obj)
      (φ : pathFibreProduct z z ⟶ pathFibreProduct
        (mappingFibration.precomp (chartDeRhamMap a) Z.obj)
        (mappingFibration.precomp (chartDeRhamMap b) Z.obj))
      (g : pathFibreProduct z z ⟶ (localSystems X Z).obj),
      (mappingFibration.uncurry τ).left = pullback.fst Z.obj.hom (schemeDeRham X).obj.hom ∧
      φ ≫ pathFibreProduct.fst _ _ = pathFibreProduct.fst z z ≫ τ ≫
          mappingFibration.precomp (chartDeRhamMap c) Z.obj ∧
      φ ≫ pathFibreProduct.snd _ _ = pathFibreProduct.snd z z ≫ τ ≫
          mappingFibration.precomp (chartDeRhamMap d) Z.obj ∧
      AreNaturallyEquivalentOver (localSystems U₁ Z).obj.hom
        (g ≫ mappingFibration.precomp (chartDeRhamMap c) Z.obj).left
        (pathFibreProduct.fst z z ≫ τ ≫
          mappingFibration.precomp (chartDeRhamMap c) Z.obj).left ∧
      AreNaturallyEquivalentOver (localSystems U₂ Z).obj.hom
        (g ≫ mappingFibration.precomp (chartDeRhamMap d) Z.obj).left
        (pathFibreProduct.snd z z ≫ τ ≫
          mappingFibration.precomp (chartDeRhamMap d) Z.obj).left ∧
      (IsEquivalenceOver (pathFibreProduct z z).hom
          (pathFibreProduct (mappingFibration.precomp (chartDeRhamMap a) Z.obj)
            (mappingFibration.precomp (chartDeRhamMap b) Z.obj)).hom φ.left →
        IsEquivalenceOver (pathFibreProduct z z).hom (localSystems X Z).obj.hom g.left) ∧
      AreNaturallyEquivalentOver Z.obj.hom
        (pullback.map Z.obj.hom (schemeDeRham X).obj.hom (localSystems X Z).obj.hom
            (schemeDeRham X).obj.hom (pathFibreProduct.lift (𝟙 Z.obj) (𝟙 Z.obj) rfl ≫ g).left
            (𝟙 _) (𝟙 _) (by simp) (by simp) ≫
          (universalLocalSystem X Z).left)
        (pullback.fst Z.obj.hom (schemeDeRham X).obj.hom) ∧
      AreNaturallyEquivalentOver
        (pathFibreProduct (mappingFibration.precomp (chartDeRhamMap a) Z.obj)
          (mappingFibration.precomp (chartDeRhamMap b) Z.obj)).hom
        (g ≫ pathFibreProduct.lift (mappingFibration.precomp (chartDeRhamMap c) Z.obj)
          (mappingFibration.precomp (chartDeRhamMap d) Z.obj)
          ((mappingFibration.precomp_comp' _ _ _).symm.trans
            ((congrArg (fun m => mappingFibration.precomp m Z.obj)
              ((chartDeRhamMap_comp a c).symm.trans
                ((congrArg chartDeRhamMap hab.w).trans (chartDeRhamMap_comp b d)))).trans
              (mappingFibration.precomp_comp' _ _ _)))).left φ.left ∧
      ∃ (H : Z.obj.left ⊗ Δ[1] ⟶ (mappingFibration (schemeDeRham U).obj Z.obj).left)
        (L : (pathFibreProduct z z).left ⊗ Δ[1] ⟶
          SSet.VerticalPath (mappingFibration (schemeDeRham U).obj Z.obj).hom),
        SSet.ι₀ ≫ H = (z ≫ cQ).left ∧
          SSet.ι₁ ≫ H = ((τ ≫ mappingFibration.precomp (chartDeRhamMap c) Z.obj) ≫
            mappingFibration.precomp (chartDeRhamMap a) Z.obj).left ∧
          H ≫ (mappingFibration (schemeDeRham U).obj Z.obj).hom = fst _ _ ≫ Z.obj.hom ∧
          L ≫ SSet.VerticalPath.source _ = (pathFibreProduct.fst z z).left ▷ Δ[1] ≫ H ∧
          L ≫ SSet.VerticalPath.target _ = (pathFibreProduct.snd z z).left ▷ Δ[1] ≫ H ∧
          (SSet.ι₀ ≫ L) ▷ Δ[1] ≫ SSet.VerticalPath.ev _ = pathFibreProduct.homotopy z z ≫ cQ.left ∧
          (SSet.ι₁ ≫ L) ▷ Δ[1] ≫ SSet.VerticalPath.ev _ =
            φ.left ▷ Δ[1] ≫ pathFibreProduct.homotopy _ _ := by
  have := animatedAlgebras.quasicategory k
  have hL : SSet.leftFibrations (localSystems X Z).obj.hom := (localSystems X Z).property
  have hq := SSet.leftFibrations.isCoCartesianFibration Z.property
  have hqL := SSet.leftFibrations.isCoCartesianFibration hL
  obtain ⟨τ, hτ⟩ := mappingFibration.exists_uncurry_eq_fst (schemeDeRham X).obj Z.obj Z.property
  let pa := mappingFibration.precomp (chartDeRhamMap a) Z.obj
  let pb := mappingFibration.precomp (chartDeRhamMap b) Z.obj
  let pc := mappingFibration.precomp (chartDeRhamMap c) Z.obj
  let pd := mappingFibration.precomp (chartDeRhamMap d) Z.obj
  have hcd : pc ≫ pa = pd ≫ pb := by
    rw [← mappingFibration.precomp_comp', ← mappingFibration.precomp_comp', ← chartDeRhamMap_comp,
      ← chartDeRhamMap_comp, hab.w]
  have hw : (τ ≫ pc) ≫ pa = (τ ≫ pd) ≫ pb := by rw [Category.assoc, Category.assoc, hcd]
  have hu : (mappingFibration.uncurry ((τ ≫ pc) ≫ pa)).left =
      pullback.fst Z.obj.hom (schemeDeRham U).obj.hom := by
    rw [Category.assoc, ← mappingFibration.precomp_comp', mappingFibration.uncurry_precomp_left, hτ]
    exact pullback.lift_fst _ _ _
  have hz : AreNaturallyEquivalentOver (mappingFibration (schemeDeRham U).obj Z.obj).hom
      (z ≫ cQ).left ((τ ≫ pc) ≫ pa).left :=
    mappingFibration.areNaturallyEquivalentOver_of_uncurry Z.property Z.property (by
      rw [hu]
      have e : (mappingFibration.uncurry (z ≫ cQ)).left =
          pullback.map Z.obj.hom (schemeDeRham U).obj.hom (localSystems U Z).obj.hom
              (schemeDeRham U).obj.hom (z ≫ cQ).left (𝟙 _) (𝟙 _)
              ((Category.comp_id _).trans (Over.w (z ≫ cQ)).symm) (by simp) ≫
            (universalLocalSystem U Z).left := by
        refine congrArg (· ≫ (universalLocalSystem U Z).left) (pullback.hom_ext ?_ ?_)
        · exact (pullback.lift_fst _ _ _).trans (pullback.lift_fst _ _ _).symm
        · exact (pullback.lift_snd _ _ _).trans
            ((pullback.lift_snd _ _ _).trans (Category.comp_id _)).symm
      exact e.symm ▸ hc)
  obtain ⟨φ, hφ₁, hφ₂, hφd, hdata⟩ := pathFibreProduct.exists_map_of_homotopy
    (mappingFibration.leftFibrations_hom Z.property) z cQ (τ ≫ pc) (τ ≫ pd) hw hz
  obtain ⟨hΓ, s, hs, hΓs, hsΓ⟩ := isEquivalenceOver_chartGluing hab hcov Z.property hbasic
  let s' : pathFibreProduct pa pb ⟶ (localSystems X Z).obj := Over.homMk s hs
  let Γ : (localSystems X Z).obj ⟶ pathFibreProduct pa pb := pathFibreProduct.lift pc pd hcd
  have hproj : ∀ {V : Over (animatedAlgebras k : SSet.{u + 1})} (_ : SSet.leftFibrations V.hom)
      (q : pathFibreProduct pa pb ⟶ V) (r : (localSystems X Z).obj ⟶ V)
      (t : pathFibreProduct z z ⟶ V), Γ ≫ q = r → φ ≫ q = t →
        AreNaturallyEquivalentOver V.hom ((φ ≫ s') ≫ r).left t.left := by
    intro V hV q r t hr ht
    subst hr ht
    have := SSet.leftFibrations.innerFibration hV
    have h := CatTransfer.areNaturallyEquivalentOver_comp_left φ.left
      (CatTransfer.areNaturallyEquivalentOver_comp_right (r := V.hom) q.left (Over.w q) hsΓ)
    have e₁ : φ.left ≫ (s ≫ Γ.left) ≫ q.left = ((φ ≫ s') ≫ Γ ≫ q).left := by
      simp only [Over.comp_left, Category.assoc]
      rfl
    erw [Category.id_comp] at h
    exact e₁ ▸ h
  refine ⟨τ, φ, φ ≫ s', hτ, hφ₁, hφ₂,
    hproj (localSystems U₁ Z).property (pathFibreProduct.fst pa pb) pc _ ?_ hφ₁,
    hproj (localSystems U₂ Z).property (pathFibreProduct.snd pa pb) pd _ ?_ hφ₂, ?_, ?_, ?_, hdata⟩
  · exact Over.OverMorphism.ext (pathFibreProduct.lift_projections pc pd hcd).1
  · exact Over.OverMorphism.ext (pathFibreProduct.lift_projections pc pd hcd).2.1
  · rintro ⟨-, ψ, hψ, hφψ, hψφ⟩
    let ψ' : pathFibreProduct pa pb ⟶ pathFibreProduct z z := Over.homMk ψ hψ
    have := hΓs.innerFibration
    have := hφψ.innerFibration
    have hqP := SSet.leftFibrations.isCoCartesianFibration
      (pathFibreProduct.leftFibrations_hom z z Z.property Z.property hQ)
    refine ⟨Over.w (φ ≫ s'), (Γ ≫ ψ').left, Over.w (Γ ≫ ψ'), ?_, ?_⟩
    · refine CatTransfer.areNaturallyEquivalentOver_trans hqP hφψ ?_
      refine CatTransfer.areNaturallyEquivalentOver_symm hqP ?_
      have h := CatTransfer.areNaturallyEquivalentOver_comp_left φ.left
        (CatTransfer.areNaturallyEquivalentOver_comp_right (r := (pathFibreProduct z z).hom) ψ hψ
          hsΓ)
      have e₁ : φ.left ≫ (s ≫ Γ.left) ≫ ψ = (φ ≫ s').left ≫ (Γ ≫ ψ').left := by
        simp only [Over.comp_left, Category.assoc]
        rfl
      rw [Category.id_comp] at h
      exact e₁ ▸ h
    · have := SSet.leftFibrations.innerFibration hL
      have h := CatTransfer.areNaturallyEquivalentOver_comp_left Γ.left
        (CatTransfer.areNaturallyEquivalentOver_comp_right (r := (localSystems X Z).obj.hom) s hs
          hψφ)
      have e₁ : Γ.left ≫ (ψ ≫ φ.left) ≫ s = (Γ ≫ ψ').left ≫ (φ ≫ s').left := by
        simp only [Over.comp_left, Category.assoc]
        rfl
      erw [Category.id_comp] at h
      refine CatTransfer.areNaturallyEquivalentOver_trans hqL (e₁ ▸ h) ?_
      exact CatTransfer.areNaturallyEquivalentOver_symm hqL hΓs
  · let σ : Z.obj ⟶ (localSystems X Z).obj := τ ≫ pathFibreProduct.lift pc pd hcd ≫ s'
    have hd : pathFibreProduct.lift (𝟙 Z.obj) (𝟙 Z.obj) rfl ≫ φ ≫ s' = σ := by
      rw [← Category.assoc, hφd, ← pathFibreProduct.comp_lift τ pc pd hcd hw, Category.assoc]
    have h : AreNaturallyEquivalentOver (localSystems X Z).obj.hom τ.left σ.left := by
      have h := CatTransfer.areNaturallyEquivalentOver_comp_left τ.left hΓs
      rw [Category.comp_id] at h
      exact h
    suffices AreNaturallyEquivalentOver Z.obj.hom
        (pullback.map Z.obj.hom (schemeDeRham X).obj.hom (localSystems X Z).obj.hom
            (schemeDeRham X).obj.hom σ.left (𝟙 _) (𝟙 _) (by simp) (by simp) ≫
          (universalLocalSystem X Z).left)
        (pullback.fst Z.obj.hom (schemeDeRham X).obj.hom) by
      convert this using 4
    have key : pullback.map Z.obj.hom (schemeDeRham X).obj.hom (localSystems X Z).obj.hom
          (schemeDeRham X).obj.hom σ.left (𝟙 _) (𝟙 _) (by simp) (by simp) ≫
        (universalLocalSystem X Z).left = (mappingFibration.uncurry σ).left := by
      refine congrArg (· ≫ (universalLocalSystem X Z).left) (pullback.hom_ext ?_ ?_)
      · exact (pullback.lift_fst _ _ _).trans (pullback.lift_fst _ _ _).symm
      · exact ((pullback.lift_snd _ _ _).trans (Category.comp_id _)).trans
          (pullback.lift_snd _ _ _).symm
    refine key ▸ ?_
    rw [← hτ]
    exact mappingFibration.areNaturallyEquivalentOver_uncurry Z.property (f := σ) (g := τ)
      (CatTransfer.areNaturallyEquivalentOver_symm hqL h)
  · have h := CatTransfer.areNaturallyEquivalentOver_comp_left φ.left hsΓ
    erw [Category.comp_id] at h
    have e : φ.left ≫ s ≫ Γ.left = ((φ ≫ s') ≫ Γ).left := by
      simp only [Over.comp_left, Category.assoc]
      rfl
    exact e ▸ h

/-- A family of local systems on `U₁` homotopic to a trivial local system composed with a map `q`
to the target has `q` as its adjunct, up to homotopy: evaluated at any point of `U₁` it is `q`. -/
theorem areNaturallyEquivalentOver_uncurry_of_trivial (c : U₁ ⟶ X) (Z : Prestack k)
    {τ : Z.obj ⟶ (localSystems X Z).obj}
    (hτ : (mappingFibration.uncurry τ).left = pullback.fst Z.obj.hom (schemeDeRham X).obj.hom)
    {T : Over (animatedAlgebras k : SSet.{u + 1})} (q : T ⟶ Z.obj)
    (f : T ⟶ (localSystems U₁ Z).obj)
    (h : AreNaturallyEquivalentOver (localSystems U₁ Z).obj.hom f.left
      (q ≫ τ ≫ mappingFibration.precomp (chartDeRhamMap c) Z.obj).left) :
    AreNaturallyEquivalentOver Z.obj.hom (mappingFibration.uncurry f).left
      (pullback.fst T.hom (schemeDeRham U₁).obj.hom ≫ q.left) := by
  have := animatedAlgebras.quasicategory k
  refine Eq.subst (motive := fun m ↦ AreNaturallyEquivalentOver Z.obj.hom _ m) ?_
    (mappingFibration.areNaturallyEquivalentOver_uncurry Z.property
      (f := f) (g := q ≫ τ ≫ mappingFibration.precomp (chartDeRhamMap c) Z.obj) h)
  refine (congrArg (fun m ↦ (mappingFibration.uncurry m).left) (Category.assoc q τ
    (mappingFibration.precomp (chartDeRhamMap c) Z.obj)).symm).trans
      ((mappingFibration.uncurry_precomp_left (chartDeRhamMap c) (q ≫ τ)).trans ?_)
  have e : (mappingFibration.uncurry (q ≫ τ)).left =
      pullback.lift (pullback.fst T.hom (schemeDeRham X).obj.hom ≫ q.left)
          (pullback.snd _ _) (by rw [Category.assoc, Over.w q, pullback.condition]) ≫
        (mappingFibration.uncurry τ).left := by
    simp only [mappingFibration.uncurry, Over.comp_left, Over.homMk_left]
    refine Eq.trans ?_ (Category.assoc _ _ _)
    refine congrArg (· ≫ (mappingFibration.eval _ _).left) (pullback.hom_ext ?_ ?_)
    · simp only [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc]
      rfl
    · simp only [Category.assoc, pullback.lift_snd]
  rw [e, hτ, pullback.lift_fst]
  exact pullback.lift_fst_assoc _ _ _ _

end LanglandsStatement
