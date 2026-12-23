import Canon.Lemmas.LanglandsStatement.RankOne.PoincareUnique.Proofs.DegreeClasses
import Canon.Lemmas.LanglandsStatement.RankOne.PoincareUnique.Proofs.TestSeesaw

/-!
# Multiplicative line bundles on one degree over a family

Let `J` be a perfect stack with a point and only constant functions, `O` a derived point and `A` an
abelian variety whose de Rham prestack is an atlas of the part of degree `d` of the Picard stack.
A line bundle on `(J × O) × Pic_d` that is multiplicative over `A_dR` does not depend there on `O`.
So it is trivial if it is so along `A` over `J`, along `A_dR` at the points, and, up to the family,
along a test map on which some other line bundle depends on `O`.

See more: Laumon, *Transformation de Fourier généralisée*, §2.

## Main definitions and results

* `LanglandsSpectral.RK1.IsMultiplicativeAlong α c`: the class `c` is multiplicative along `α`.
* `LanglandsSpectral.RK1.exists_point_eq_pullbackClass`: rigidity along the derived point.
* `LanglandsSpectral.RK1.eq_one_of_family`: triviality over a family.
-/

universe u

open CategoryTheory Simplicial Opposite SSet MonoidalCategory CartesianMonoidalCategory
open AlgebraicGeometry SatakeTheory.RankOne.AlgebraicGeometry DerivedGeometry
  SatakeTheory.RankOne.DerivedGeometry DerivedGeometry.Prestack
  SatakeTheory.RankOne.DerivedGeometry.Prestack InfinityCat InfinityFoundations
open ClassicalLanglands LanglandsStatement SatakeTheory.RankOne.LanglandsStatement
  LanglandsStatement.RankOne SatakeTheory.RankOne.LanglandsStatement.RankOne LanglandsSpectral.RankOne
  SatakeTheory.RankOne.LanglandsSpectral.RankOne
open scoped MonObj

noncomputable section

namespace SatakeTheory.RankOne.LanglandsSpectral.RK1

open _root_.LanglandsSpectral

attribute [local instance] DivisionRing.toRatAlgebra

/-- A class of sheaves on `S × E` is multiplicative along a map from the de Rham prestack of a group
`A` to `E` if its pullback to `S × A_dR` is multiplicative. -/
def IsMultiplicativeAlong {k : Type u} [Field k] [CharZero k]
    {A : Over (AlgebraicGeometry.Spec (CommRingCat.of k))} [GrpObj A] {S E : Prestack k}
    (α : pointsDeRham A ⟶ E) (c : SheafClasses (Prestack.prod S E)) : Prop :=
  let b := pullbackClass (Prestack.prod.map (𝟙 S) α) c
  pullbackClass (Prestack.prod.map (𝟙 S) (pointsDeRhamMap μ[A])) b =
    pullbackClass (Prestack.prod.map (𝟙 S) (pointsDeRhamMap (fst A A))) b *
      pullbackClass (Prestack.prod.map (𝟙 S) (pointsDeRhamMap (snd A A))) b

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] [Quasicategory (DGAlgebra k)]
  {hq : IsCoCartesianFamily (moduleFamilyProj k)} {J O : Prestack k} (D : DerivedPoint hq O)
  [(hoPullback (toPoint J)).Full] [(hoPullback (toPoint J)).Faithful] (u₀ : Prestack.point k ⟶ J)

include D u₀ in
/-- **Multiplicative line bundles do not depend on the derived point.** -/
theorem exists_point_eq_pullbackClass
    (A : Over (AlgebraicGeometry.Spec (CommRingCat.of k))) [GrpObj A] [IsAbelianVariety A] {n : ℕ}
    (hdim : topologicalKrullDim A.left = n) :
    ∃ o : Prestack.point k ⟶ O,
      ∀ {c : SheafClasses (Prestack.prod (Prestack.prod J O) (pointsDeRham A))}, IsUnit c →
      pullbackClass (Prestack.prod.map (𝟙 _) (pointsDeRhamMap μ[A])) c =
        pullbackClass (Prestack.prod.map (𝟙 _) (pointsDeRhamMap (fst A A))) c *
          pullbackClass (Prestack.prod.map (𝟙 _) (pointsDeRhamMap (snd A A))) c →
      c = pullbackClass (Prestack.prod.map (Prestack.prod.fst J O) (𝟙 _))
        (pullbackClass (Prestack.prod.map (Prestack.prod.lift (𝟙 J) (toPoint J ≫ o)) (𝟙 _)) c) := by
  have := IsAbelianVariety.isIntegral A
  have := IsAbelianVariety.smooth A
  have := smoothOfRelativeDimension_of_topologicalKrullDim_eq A.hom hdim
  obtain ⟨ψ, hψ, hψ₁, hψ₂⟩ := exists_iso_pointProduct J O
  obtain ⟨o, ho⟩ := D.exists_point_rigid A n (U := J)
  refine ⟨o, fun {c} hc hμ => ?_⟩
  let B := pointsDeRham A
  let i₀ := Prestack.prod.lift (𝟙 J) (toPoint J ≫ o)
  let c₁ := pullbackClass (Prestack.prod.map (inv ψ) (𝟙 B)) c
  have hc₁ : ∀ {V : Prestack k} (g : V ⟶ B),
      pullbackClass (Prestack.prod.map (𝟙 (pointProduct J O)) g) c₁ =
        pullbackClass (Prestack.prod.map (inv ψ) (𝟙 V))
          (pullbackClass (Prestack.prod.map (𝟙 (Prestack.prod J O)) g) c) := fun {V} g => by
    simp only [c₁, pullbackClass_pullbackClass, Prestack.prod.map_map, Category.id_comp,
      Category.comp_id]
  have hrig := ho (IsAbelianVariety.bijective_appTop A) μ[A] u₀ (i₀ ≫ ψ) (hc.map _ : IsUnit c₁)
    (by rw [Category.assoc, hψ₁, Prestack.prod.lift_fst])
    (by rw [Category.assoc, hψ₂, Prestack.prod.lift_snd])
    (by rw [hc₁, hc₁, hc₁, ← map_mul]; exact congrArg _ hμ)
  have h := congrArg (pullbackClass (Prestack.prod.map ψ (𝟙 B))) hrig
  simp only [pullbackClass_pullbackClass, Prestack.prod.map_map, Category.id_comp,
    Category.comp_id, Category.assoc, IsIso.hom_inv_id, Prestack.prod.map_id_id,
    DerivedPoint.pullbackClass_id_apply] at h
  rw [pullbackClass_pullbackClass, Prestack.prod.map_map, Category.id_comp]
  refine h.trans (congrArg (fun f => pullbackClass (Prestack.prod.map f (𝟙 B)) c) ?_)
  rw [← Category.assoc, hψ₁]

variable {A : Over (AlgebraicGeometry.Spec (CommRingCat.of k))} [GrpObj A] [IsAbelianVariety A]
  {E : Prestack k} {α : pointsDeRham A ⟶ E} (hα : IsConservative (underlyingPullback α))
  (hk : KillsOneClass α)

include D u₀ hα hk in
/-- **Triviality over a family**, for a covering of `E` by the de Rham prestack of an abelian
variety. -/
theorem eq_one_of_family {n : ℕ} (hdim : topologicalKrullDim A.left = n)
    (hJ : IsPerfectArtinStack J) (hO : IsPerfectArtinStack O) {F : Prestack k}
    {g : F ⟶ pointsDeRham A} (hg : IsConservative (underlyingPullback g))
    {c : SheafClasses (Prestack.prod (Prestack.prod J O) E)} (hc : IsUnit c)
    (hμ : IsMultiplicativeAlong α c)
    (hF : ∀ o : Prestack.point k ⟶ O, pullbackClass
      (Prestack.prod.map (Prestack.prod.lift (𝟙 J) (toPoint J ≫ o)) (g ≫ α)) c = 1)
    (hpt : ∀ σ : Prestack.point k ⟶ Prestack.prod J O,
      pullbackClass (Prestack.prod.lift (toPoint (pointsDeRham A) ≫ σ) α) c = 1)
    {c' : SheafClasses (Prestack.prod (Prestack.prod J O) E)} (hc' : IsUnit c')
    (hμ' : IsMultiplicativeAlong α c') {Y : Prestack k} (y : Prestack.point k ⟶ Y) (t : Y ⟶ E)
    {v : SheafClasses (Prestack.prod J O)}
    (ht : pullbackClass (Prestack.prod.map (𝟙 _) t) c = pullbackClass (Prestack.prod.fst _ Y) v)
    (ht' : ∀ w : SheafClasses Y,
      pullbackClass (Prestack.prod.map (Prestack.prod.lift (toPoint O ≫ u₀) (𝟙 O)) t) c' ≠
        pullbackClass (Prestack.prod.snd O Y) w) :
    c = 1 := by
  let B := pointsDeRham A
  have hend := (unit_conditions_pointsDeRham A).2
  obtain ⟨o, ho⟩ := exists_point_eq_pullbackClass D u₀ A hdim
  let i₀ := Prestack.prod.lift (𝟙 J) (toPoint J ≫ o)
  let j := Prestack.prod.lift (toPoint O ≫ u₀) (𝟙 O)
  have hrig : ∀ {c} (_ : IsUnit c) (_ : IsMultiplicativeAlong α c) {V S : Prestack k}
      (h : S ⟶ Prestack.prod J O) (f : V ⟶ B),
      pullbackClass (Prestack.prod.map h (f ≫ α)) c =
        pullbackClass (Prestack.prod.map (h ≫ Prestack.prod.fst J O ≫ i₀) (f ≫ α)) c :=
    fun {c} hc hμ {V S} h f => by
      dsimp only [IsMultiplicativeAlong] at hμ
      have e := congrArg (pullbackClass (Prestack.prod.map h f))
        (ho (hc.map (pullbackClass (Prestack.prod.map (𝟙 _) α))) hμ)
      simpa only [pullbackClass_pullbackClass, Prestack.prod.map_map, Category.id_comp,
        Category.comp_id, Category.assoc] using e
  have hsnd : ∀ {S V : Prestack k} (σ : Prestack.point k ⟶ Prestack.prod J O) (f : V ⟶ E),
      Prestack.prod.map (toPoint S ≫ σ) f =
        Prestack.prod.snd S V ≫ Prestack.prod.lift (toPoint V ≫ σ) f := fun {S V} σ f =>
    Prestack.prod.hom_ext
      (by rw [Prestack.prod.map_fst, Category.assoc, Prestack.prod.lift_fst, ← Category.assoc,
        ← Category.assoc, toPoint_ext (Prestack.prod.fst S V ≫ toPoint S)
          (Prestack.prod.snd S V ≫ toPoint V)])
      (by rw [Prestack.prod.map_snd, Category.assoc, Prestack.prod.lift_snd])
  -- the slices at the point of `J`
  have hm : ∀ (c) {V : Prestack k} (f : V ⟶ E),
      pullbackClass (Prestack.prod.map (𝟙 O) f) (pullbackClass (Prestack.prod.map j (𝟙 E)) c) =
        pullbackClass (Prestack.prod.map j f) c := fun c {V} f => by
    rw [pullbackClass_pullbackClass, Prestack.prod.map_map, Category.id_comp, Category.comp_id]
  have hmα : ∀ {c} (hc : IsUnit c) (hμ : IsMultiplicativeAlong α c),
      pullbackClass (Prestack.prod.map j α) c = pullbackClass (Prestack.prod.snd O B)
        (pullbackClass (Prestack.prod.lift (toPoint B ≫ u₀ ≫ i₀) α) c) := fun {c} hc hμ => by
    have h := hrig hc hμ j (𝟙 B)
    rwa [Category.id_comp, ← Category.assoc j, Prestack.prod.lift_fst, Category.assoc, hsnd,
      ← pullbackClass_pullbackClass] at h
  have hm₁ : pullbackClass (Prestack.prod.map j (𝟙 E)) c = 1 := by
    refine eq_one_of_derivedPoint hα hk hend D
      (hc'.map (pullbackClass (Prestack.prod.map j (𝟙 E)))) (fun o' => ?_) ?_
      ((hm c' α).trans (hmα hc' hμ')) y t (v := pullbackClass j v) ?_
      fun w => (hm c' t).symm ▸ ht' w
    · refine eq_one_of_pullbackClass_eq_one hα hk ?_
      refine Eq.trans ?_ (hpt (Prestack.prod.lift u₀ o'))
      rw [pullbackClass_pullbackClass, pullbackClass_pullbackClass]
      refine congrArg (fun f => pullbackClass f c) (Prestack.prod.hom_ext ?_ ?_)
      · rw [Category.assoc, Category.assoc, Prestack.prod.map_fst, Prestack.prod.lift_fst]
        refine Prestack.prod.hom_ext ?_ ?_
        · simp only [j, Category.assoc, Prestack.prod.lift_fst]
          rw [← Category.assoc (Prestack.prod.lift _ _), Prestack.prod.lift_fst]
          simp only [← Category.assoc]
          exact congrArg (· ≫ u₀) (toPoint_ext _ _)
        · simp only [j, Category.assoc, Prestack.prod.lift_snd, Category.comp_id,
            Prestack.prod.lift_fst]
          rw [← Category.assoc]
          exact congrArg (· ≫ o') (toPoint_ext _ _)
      · rw [Category.assoc, Category.assoc, Prestack.prod.map_snd, Category.comp_id,
          Prestack.prod.lift_snd, Prestack.prod.lift_snd, Category.comp_id]
    · exact (hm c α).trans ((hmα hc hμ).trans ((congrArg _ (hpt (u₀ ≫ i₀))).trans (map_one _)))
    · refine (hm c t).trans ?_
      have h := congrArg (pullbackClass (Prestack.prod.map j (𝟙 Y))) ht
      rw [pullbackClass_pullbackClass, pullbackClass_pullbackClass, Prestack.prod.map_map,
        Category.comp_id, Category.id_comp, Prestack.prod.map_fst, ← pullbackClass_pullbackClass]
        at h
      exact h
  have hcons : IsConservative (underlyingPullback (g ≫ α)) := by
    rw [underlyingPullback_comp]
    exact isConservative_comp hα hg
  have := quasicategory_hoSheaves E
  have := quasicategory_hoSheaves F
  refine eq_one_of_test hJ u₀ (π := g ≫ α) hcons.reflectsIsomorphisms_hoFunctor hO ?_ hm₁
  have h := hrig hc hμ (𝟙 (Prestack.prod J O)) g
  rw [Category.id_comp, show Prestack.prod.map (Prestack.prod.fst J O ≫ i₀) (g ≫ α) =
    Prestack.prod.map (Prestack.prod.fst J O) (𝟙 F) ≫ Prestack.prod.map i₀ (g ≫ α) by
      rw [Prestack.prod.map_map, Category.id_comp], ← pullbackClass_pullbackClass,
    show pullbackClass (Prestack.prod.map i₀ (g ≫ α)) c = 1 from hF o, map_one] at h
  exact h

end SatakeTheory.RankOne.LanglandsSpectral.RK1

end
