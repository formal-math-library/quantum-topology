import Canon.Lemmas.LanglandsSatake.GLTwoReductive
import Canon.Lemmas.LanglandsStatement.RhoTorsor.GLTwo
import Canon.Lemmas.LanglandsStatement.Whittaker.AtlasPoint
import Canon.Lemmas.FurtherNotions.BunUnipotentPoints.Frames
import Canon.Lemmas.FurtherNotions.BunUnipotentPoints.Radical

/-!
# The points of `Bun_{N,ρ(ω)}` for `GL₂`

For `GL₂` the unipotent group `N` is the additive group, and the torus bundle `ρ(ω)` twists it into
the canonical bundle `ω` of the curve. So the points of `Bun_{N,ρ(ω)}` over `k` are the torsors of
`ω`: their classes form `H¹(C, ω) = k`, and each has the automorphisms `H⁰(C, ω)`.

## Main results

* `FurtherNotions.BunUnipotent.exists_endomorphisms`: endomorphisms of points from gluing data.
* `FurtherNotions.BunUnipotent.exists_points`: the points for `GL₂`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands ClassicalLanglands.CurveBridge
open HopfAlgebra HopfAlgebra.BorelTorus GLTwoBorelTorus PositiveGradedBialgebra
open LanglandsStatement BunUnipotent BunUnipotent.Cospan
open scoped TensorProduct
open AlgebraicGeometry.Scheme.Modules (tensorObj)

namespace FurtherNotions.BunUnipotent

section Endomorphisms

variable {k H X : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] {P : BorelTorus k H X} [CharZero k]
  [Algebra.FiniteType k H] [DecidableEq X] {deg : X →+ ℤ}
  (hA : IsPositiveGrading deg (CharacterAction.conjugation P.isNormalised_radical).grading)
  {r : AddMonoidAlgebra k X →ₐc[k] H ⧸ P.borel} (hinj : Function.Injective P.productHom)
  (hr : ∀ f, P.productHom (r f) = f ⊗ₜ[k] 1)
  {C : Over (Spec (CommRingCat.of k))} {F : SchemeTorsor P.torusGroup C}
  {R₀ R₁ R : CommAlgCat.{u} k} {a₀ : R₀ ⟶ R} {a₁ : R₁ ⟶ R}
  (c : TwoCharts X C F R₀ R₁ R a₀ a₁) {d : Cospan k}
  (π : Presentation (BunFixedTorus.toBase (P := P) (C := C) (F := F)) d)

include hA hinj hr c in
/-- If the algebra of a presented point has no endomorphism but the identity, the endomorphisms of
the point are the arrows of its gluing datum to itself. -/
theorem exists_endomorphisms {y : BunUnipotentPoint P C F} {g : d.M.obj y.borel.algebra}
    (φ : π.obj y.borel.algebra g ≅ BunUnipotentPoint.fixedBundle y)
    (hφ : φ.hom.bundle.base = eqToHom (π.obj_base y.borel.algebra g))
    [Subsingleton (y.borel.algebra ⟶ y.borel.algebra)] :
    ∃ a : {q // d.Carries g g q} → (y ⟶ y), Function.Bijective a ∧
      ∀ q q' q'', q''.1 = q.1 * q'.1 → a q'' = a q ≫ a q' := by
  have hid : ∀ {q}, d.Carries g g q → d.Carries g (d.M.map (𝟙 y.borel.algebra) g) q := fun h => by
    rwa [map_id_apply]
  choose a ha₁ ha₂ using fun q : {q // d.Carries g g q} =>
    BunUnipotentPoint.exists_hom_of_arrow hA hinj hr c π φ φ hφ hφ (𝟙 _) q.1
      (hid q.2)
  refine ⟨a, ⟨fun q q' h => Subtype.ext ?_, fun m => ?_⟩, fun q q' q'' h => ?_⟩
  · have e := congrArg BunUnipotentPoint.bundleMap h
    rw [ha₂, ha₂, Iso.cancel_iso_inv_left, cancel_mono] at e
    exact (π.arrow_inj e).2
  · obtain ⟨q, hq, hm⟩ :=
      BunUnipotentPoint.exists_arrow_of_hom π φ φ hφ hφ m
    have e : m.borel.map = 𝟙 _ := Subsingleton.elim _ _
    have hq' : d.Carries g g q := by rwa [e, map_id_apply] at hq
    refine ⟨⟨q, hq'⟩, BunUnipotentPoint.bundleMap_injective hA hinj hr c ?_⟩
    rw [ha₂, hm]
    exact congrArg (φ.inv ≫ · ≫ φ.hom) (π.arrow_congr _ _ e.symm rfl)
  · refine BunUnipotentPoint.bundleMap_injective hA hinj hr c ?_
    rw [BunUnipotentPoint.bundleMap_comp, ha₂, ha₂, ha₂]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [← Category.assoc (π.arrow _ q'.1 _), π.arrow_comp _ _ _ _ _ _
      ((hid q.2).mul_mapArrow (hid q'.2))]
    refine congrArg (φ.inv ≫ · ≫ φ.hom) (π.arrow_congr _ _ (Category.comp_id _).symm ?_)
    rw [h]
    exact congrArg (· * q'.1) (Prod.ext (map_id_apply d.L _) (map_id_apply d.R _)).symm

end Endomorphisms

section Points

variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k] {C : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve C.hom]

/-- **The points of `Bun_{N,ρ(ω)}` for `GL₂`.** Up to isomorphism its points over `k` are the
numbers, the elements of `H¹(C, ω)`, and the endomorphisms of each are the elements of
`H⁰(C, ω)`. -/
theorem exists_points {θ : C.left.Modules}
    (hθ : Nonempty (tensorObj θ θ ≅ Scheme.canonicalBundle C.hom))
    {F : SchemeTorsor (glTwo k).torusGroup C} (hF : IsRhoTorsor (glTwo k) θ F) :
    ∃ E : k → BunUnipotentPoint (glTwo k) C F,
      (∀ s, (E s).borel.algebra = CommAlgCat.of k k) ∧
        (∀ A : BunUnipotentPoint (glTwo k) C F, A.borel.algebra = CommAlgCat.of k k →
          ∃! s, Nonempty (A ≅ E s)) ∧
        ∀ s, ∃ a : Γ(Scheme.canonicalBundle C.hom, ⊤) → (E s ⟶ E s), Function.Bijective a ∧
          ∀ x y, a (x + y) = a x ≫ a y := by
  have : IsIntegral C.left := CurveBridge.isIntegral C.hom
  obtain ⟨eθ⟩ := hθ
  obtain ⟨eF⟩ := hF (1, -1)
  have h2 : (∑ᶠ l ∈ (glTwo k).positiveCoroots, l (1, -1)) = ((2 : ℕ) : ℤ) := by
    rw [positiveCoroots_eq, finsum_mem_singleton]
    rfl
  obtain ⟨U₀, U₁, h₀, h₁, hcov, h₀₁, _, c, hc₀, hc₁⟩ := BunUnipotent.exists_curveTwoCharts F
  obtain ⟨e₀, e₁, he₀, he₁, hD⟩ := exists_frames h₀ h₁ h₀₁ c hc₀ hc₁ ((1, -1) : ℤ × ℤ)
  let L := F.associatedBundle (FDComod.character k ((1, -1) : ℤ × ℤ))
  have : L.IsQuasicoherent := SchemeTorsor.isQuasicoherent_associatedBundle F _
  let eL : L ≅ Scheme.canonicalBundle C.hom :=
    eF ≪≫ eqToIso (congrArg (integralPower θ) h2) ≪≫ (nonempty_integralPower_two_iso θ).some ≪≫ eθ
  obtain ⟨l, hsurj, hker⟩ := exists_functional ⟨eL⟩ h₀ h₁ hcov he₀ he₁ hD
  obtain ⟨κ⟩ := nonempty_sections_equiv hcov he₀ he₁ hD
  have hG := LanglandsSatake.isReductive_glTwo k
  have := LanglandsSatake.connectedSpace_glTwo k
  obtain ⟨π⟩ := (glTwo k).nonempty_presentation_of_twoCharts hG c
  obtain ⟨deg, hA, -⟩ := (glTwo k).exists_isPositiveGrading_radical hG
  have hinj := (glTwo k).productHom_injective ((glTwo k).injective_torus_radical hG)
  obtain ⟨r, hr⟩ := (glTwo k).exists_torusRetraction hinj hA
  let K : CommAlgCat.{0} k := CommAlgCat.of k k
  have hK : Subsingleton (K ⟶ K) := ⟨fun f g => CommAlgCat.hom_ext (Subsingleton.elim _ _)⟩
  choose T v hv E w hw φ hφ using
    BunUnipotentPoint.exists_presented hA hinj hr c π K
  let pt := fun g => (⟨⟨K, T g⟩, v g, hv g, E g, w g, hw g⟩ : BunUnipotentPoint (glTwo k) C F)
  have hIso : ∀ {y y' : BunUnipotentPoint (glTwo k) C F} (m : y ⟶ y'), IsIso m.borel.map →
      IsIso m := fun m h => by
    have : IsIso ((BunUnipotentPoint.toAlgebra (glTwo k) C F).map m) := h
    have := BunUnipotentPoint.isStronglyCocartesian m
    exact Functor.IsStronglyCocartesian.isIso_of_base_isIso (BunUnipotentPoint.toAlgebra _ C F)
      ((BunUnipotentPoint.toAlgebra _ C F).map m) m
  have hpt : ∀ g g', Nonempty (pt g ≅ pt g') ↔ ∃ q, ((glTwo k).radicalCospan
      (chartAlgRes C.hom inf_le_left) (chartAlgRes C.hom inf_le_right) c.point).Carries g' g q := by
    refine fun g g' => ⟨fun ⟨i⟩ => ?_, fun ⟨q, hq⟩ => ?_⟩
    · obtain ⟨q, hq, -⟩ := BunUnipotentPoint.exists_arrow_of_hom π
        (y := pt g) (y' := pt g') (φ g) (φ g') (hφ g) (hφ g') i.hom
      have e : i.hom.borel.map = 𝟙 K := hK.elim _ _
      exact ⟨q, by rwa [e, map_id_apply] at hq⟩
    · obtain ⟨m, hm, -⟩ := BunUnipotentPoint.exists_hom_of_arrow hA hinj hr c π
        (y := pt g) (y' := pt g') (φ g) (φ g') (hφ g) (hφ g') (𝟙 K) q (by rwa [map_id_apply])
      have := hIso m (by rw [hm]; infer_instance)
      exact ⟨asIso m⟩
  have hsurj' : ∀ A : BunUnipotentPoint (glTwo k) C F, A.borel.algebra = K →
      ∃ g, Nonempty (A ≅ pt g) := fun A hAK => by
    obtain ⟨y, g, ψ, hψ, ⟨i⟩⟩ :=
      BunUnipotentPoint.exists_iso_presented hA hinj hr c π A
    let f : y.borel.algebra ⟶ K := i.hom.borel.map ≫ eqToHom hAK
    have : IsIso i.hom.borel.map :=
      inferInstanceAs (IsIso ((BunUnipotentPoint.toAlgebra (glTwo k) C F).map i.hom))
    obtain ⟨m, hm, -⟩ := BunUnipotentPoint.exists_hom_of_arrow hA hinj hr c π
      (y := y) (y' := pt _) ψ (φ (((glTwo k).radicalCospan _ _ c.point).M.map f g)) hψ (hφ _) f 1
      (carries_one _)
    have := hIso m (by rw [hm]; infer_instance)
    exact ⟨_, ⟨i.symm ≪≫ asIso m⟩⟩
  choose x hx using hsurj
  choose g hg using (chartEntry_bijective (chartAlg C.hom (U₀ ⊓ U₁))).surjective
  refine ⟨fun s => pt (g (x s)), fun s => rfl, fun A hAK => ?_, fun s => ?_⟩
  · obtain ⟨g', ⟨i⟩⟩ := hsurj' A hAK
    have key : ∀ s, Nonempty (A ≅ pt (g (x s))) ↔ l (chartEntry _ g') = s := fun s => by
      have e : l (chartEntry _ g') = s ↔ chartEntry _ g' - x s ∈ LinearMap.ker l := by
        rw [LinearMap.mem_ker, map_sub, hx, sub_eq_zero]
      rw [e, hker]
      refine ⟨fun ⟨j⟩ => ?_, fun ⟨⟨p₀, p₁⟩, hp⟩ => ?_⟩
      · obtain ⟨q, hq⟩ := (hpt g' (g (x s))).1 ⟨i.symm ≪≫ j⟩
        exact ⟨_, ((carries_iff_chartEntry _ _ _ _ _ q).1 hq).trans (congrArg (_ - ·) (hg (x s)))⟩
      · obtain ⟨q₀, rfl⟩ := (chartEntry_bijective (chartAlg C.hom U₀)).surjective p₀
        obtain ⟨q₁, rfl⟩ := (chartEntry_bijective (chartAlg C.hom U₁)).surjective p₁
        obtain ⟨j⟩ := (hpt g' (g (x s))).2 ⟨(q₀, q₁), (carries_iff_chartEntry _ _ _ _ _ _).2
          (hp.trans (congrArg (_ - ·) (hg (x s)).symm))⟩
        exact ⟨i ≪≫ j⟩
    exact ⟨_, (key _).2 rfl, fun s hs => ((key s).1 hs).symm⟩
  · obtain ⟨a, ha, ha'⟩ := exists_endomorphisms hA hinj hr c π (y := pt (g (x s))) (φ (g (x s)))
      (hφ (g (x s)))
    let σ : Γ(Scheme.canonicalBundle C.hom, ⊤) ≃ Γ(L, ⊤) :=
      { toFun := fun z => eL.inv.app ⊤ z
        invFun := fun z => eL.hom.app ⊤ z
        left_inv := fun z =>
          ConcreteCategory.congr_hom (congrArg (fun f => f.app ⊤) eL.inv_hom_id) z
        right_inv := fun z =>
          ConcreteCategory.congr_hom (congrArg (fun f => f.app ⊤) eL.hom_inv_id) z }
    let ε₀ := Equiv.ofBijective _ (chartEntry_bijective (chartAlg C.hom U₀))
    let ε₁ := Equiv.ofBijective _ (chartEntry_bijective (chartAlg C.hom U₁))
    let b : Γ(Scheme.canonicalBundle C.hom, ⊤) → {q // ((glTwo k).radicalCospan
        (chartAlgRes C.hom inf_le_left) (chartAlgRes C.hom inf_le_right) c.point).Carries
          (g (x s)) (g (x s)) q} := fun z =>
      ⟨(ε₀.symm (κ (σ z)).1.1, ε₁.symm (κ (σ z)).1.2), (carries_iff_chartEntry _ _ _ _ _ _).2
        ((congrArg _ (Prod.ext (ε₀.apply_symm_apply _) (ε₁.apply_symm_apply _))).trans
          ((κ (σ z)).2.trans (sub_self _).symm))⟩
    refine ⟨a ∘ b, ha.comp ⟨fun z z' h => ?_, fun ⟨⟨q₀, q₁⟩, hq⟩ => ?_⟩, fun z z' => ha' _ _ _ ?_⟩
    · have e := congrArg Subtype.val h
      exact σ.injective (κ.injective (Subtype.ext (Prod.ext
        (ε₀.symm.injective (congrArg Prod.fst e)) (ε₁.symm.injective (congrArg Prod.snd e)))))
    · have hk := ((carries_iff_chartEntry _ _ _ _ _ _).1 hq).trans (sub_self _)
      refine ⟨σ.symm (κ.symm ⟨_, hk⟩), Subtype.ext (Prod.ext ?_ ?_)⟩
      · refine ε₀.symm_apply_eq.2 ?_
        rw [Equiv.apply_symm_apply, AddEquiv.apply_symm_apply]
        rfl
      · refine ε₁.symm_apply_eq.2 ?_
        rw [Equiv.apply_symm_apply, AddEquiv.apply_symm_apply]
        rfl
    · have e : κ (σ (z + z')) = κ (σ z) + κ (σ z') :=
        (congrArg κ (map_add (eL.inv.app ⊤).hom z z')).trans (map_add κ _ _)
      refine Prod.ext (ε₀.symm_apply_eq.2 ?_) (ε₁.symm_apply_eq.2 ?_)
      · refine Eq.trans ?_ (chartEntry_mul _ _ _).symm
        exact (congrArg (fun p => p.1.1) e).trans (congrArg₂ (· + ·)
          (ε₀.apply_symm_apply _).symm (ε₀.apply_symm_apply _).symm)
      · refine Eq.trans ?_ (chartEntry_mul _ _ _).symm
        exact (congrArg (fun p => p.1.2) e).trans (congrArg₂ (· + ·)
          (ε₁.apply_symm_apply _).symm (ε₁.apply_symm_apply _).symm)

end Points

end FurtherNotions.BunUnipotent

end
