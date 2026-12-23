import Canon.Lemmas.InfinityCat.CompactObjects.Transport
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.ArrowsFromSection
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.Pushforward
import Canon.Lemmas.InfinityCat.RelativeAdjoint.VerticalBaseChange

/-!
# Maps out of the comma of a coCartesian section are determined by the section

Let `p : N ⟶ B` be a coCartesian fibration, `h : A ⟶ B`, and `Φ` a family over `T` of sections
of `p` that are coCartesian at each vertex of `T`. The triples of a point `(b, τ)`, an arrow
`Φ (b, τ) ⟶ n` and a point `(n, a)` of the pullback of `N` to `A` contain the constant ones
`(h a, τ)`. The arrow of a triple factors through the coCartesian arrow
`Φ (b, τ) ⟶ Φ (h a, τ)` by a vertical one, coherently and relative to the constant triples. So
maps from the triples to a left fibration over the pullback, over the ends, restrict to the
constant triples with contractible choice: they exist, and two with the same restriction are
homotopic over the ends.

This is the Yoneda lemma in each fibre that makes the pushforward to `N` a space of compatible
families over the commas of `h`.

## Main results

* `InfinityCat.sectionComma.exists_comparison`: the factorisation.
* `InfinityCat.sectionComma.exists_extension`: existence.
* `InfinityCat.sectionComma.exists_homotopy`: uniqueness up to homotopy.
-/

universe u

open CategoryTheory SSet SSet.ArrowRetraction Simplicial MonoidalCategory
open CartesianMonoidalCategory MonoidalClosed Opposite Limits

noncomputable section

namespace InfinityCat

variable {A B N T W : SSet.{u}}

/-- The end `ε` of the cylinder of a family of arrows. -/
theorem endIncl_uncurry {M : SSet.{u}} (ε : Fin 2) (g : M ⟶ (ihom Δ[1]).obj N) :
    endIncl ε M ≫ uncurry g = g ≫ SSet.evalAt N (stdSimplex.obj₀Equiv.symm ε) := by
  rw [SSet.evalAt, uncurry_eq, lift_whiskerLeft_assoc, Category.id_comp,
    ← Category.assoc g, comp_lift, Category.comp_id, comp_const]

/-- The first end of the cylinder of a family of arrows is its source. -/
theorem endIncl_uncurry_zero {M : SSet.{u}} (g : M ⟶ (ihom Δ[1]).obj N) :
    endIncl 0 M ≫ uncurry g = g ≫ source N := endIncl_uncurry 0 g

/-- The last end of the cylinder of a family of arrows is its target. -/
theorem endIncl_uncurry_one {M : SSet.{u}} (g : M ⟶ (ihom Δ[1]).obj N) :
    endIncl 1 M ≫ uncurry g = g ≫ target N := endIncl_uncurry 1 g

/-- The cylinder of constant arrows is constant. -/
theorem uncurry_comp_constArrow {M : SSet.{u}} (f : M ⟶ N) :
    uncurry (f ≫ constArrow N) = snd _ _ ≫ f := by
  rw [uncurry_natural_left, constArrow, toArrows, uncurry_curry, braiding_hom_fst,
    whiskerLeft_snd]

namespace sectionComma

variable (p : N ⟶ B) (h : A ⟶ B) (Φ : B ⊗ T ⟶ N)

/-- The point of the pullback at the value of the family. -/
def endPoint (hΦ : Φ ≫ p = fst B T) : A ⊗ T ⟶ pullback p h :=
  pullback.lift (h ▷ T ≫ Φ) (fst A T) (by rw [Category.assoc, hΦ, whiskerRight_fst])

/-- The constant triples. -/
def constPoint (hΦ : Φ ≫ p = fst B T) : A ⊗ T ⟶ arrowTriples Φ (pullback.fst p h) :=
  triplesLift Φ (pullback.fst p h) (h ▷ T) ((h ▷ T ≫ Φ) ≫ constArrow N) (endPoint p h Φ hΦ)
    (by rw [Category.assoc (h ▷ T ≫ Φ), constArrow_source, Category.comp_id])
    (by rw [Category.assoc (h ▷ T ≫ Φ), constArrow_target, Category.comp_id, endPoint,
      pullback.lift_fst])

/-- The point of `A` and the parameter of a triple. -/
def forget : arrowTriples Φ (pullback.fst p h) ⟶ A ⊗ T :=
  CartesianMonoidalCategory.lift (tripleEnd Φ _ ≫ pullback.snd p h) (triplePoint Φ _ ≫ snd B T)

variable {p h Φ}

/-- A constant triple is given by its point and parameter. -/
@[reassoc]
theorem constPoint_forget (hΦ : Φ ≫ p = fst B T) :
    constPoint p h Φ hΦ ≫ forget p h Φ = 𝟙 _ := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · simp only [forget, constPoint, Category.assoc, lift_fst, Category.id_comp,
      triplesLift_end_assoc, endPoint, pullback.lift_snd]
  · simp only [forget, constPoint, Category.assoc, lift_snd, Category.id_comp,
      triplesLift_point_assoc, whiskerRight_snd]

/-- The constant triples are natural in the parameter. -/
theorem constPoint_naturality {T' : SSet.{u}} (k : T' ⟶ T) {Φ' : B ⊗ T' ⟶ N}
    (e : B ◁ k ≫ Φ = Φ') (hΦ' : Φ' ≫ p = fst B T') (hΦ : Φ ≫ p = fst B T) :
    constPoint p h Φ' hΦ' ≫ arrowTriplesMap (B ◁ k) e (pullback.fst p h) =
      A ◁ k ≫ constPoint p h Φ hΦ := by
  subst e
  refine triples_ext ?_ ?_ ?_
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (arrowTriplesMap_point _ _ _)).trans
      (((Category.assoc _ _ _).symm.trans (congrArg (· ≫ B ◁ k)
        (triplesLift_point _ _ _ _ _ _ _))).trans ?_))
    exact (whisker_exchange h k).symm.trans ((congrArg (A ◁ k ≫ ·)
      (triplesLift_point Φ (pullback.fst p h) _ _ _ _ _)).symm.trans (Category.assoc _ _ _).symm)
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (arrowTriplesMap_arrow _ _ _)).trans
      ((triplesLift_arrow _ _ _ _ _ _ _).trans ?_))
    refine Eq.trans ?_ ((congrArg (A ◁ k ≫ ·)
      (triplesLift_arrow Φ (pullback.fst p h) _ _ _ _ _)).symm.trans (Category.assoc _ _ _).symm)
    simp only [Category.assoc, whisker_exchange_assoc]
  · rw [Category.assoc, arrowTriplesMap_end, constPoint, constPoint, triplesLift_end,
      Category.assoc, triplesLift_end]
    refine pullback.hom_ext ?_ ?_
    · simp only [endPoint, Category.assoc, pullback.lift_fst, whisker_exchange_assoc]
    · simp only [endPoint, Category.assoc, pullback.lift_snd, whiskerLeft_fst]

/-- **The arrows of the triples factor through coCartesian ones.** There are a homotopy from the
end of the constant triple to the end, constant on the constant triples, and homotopies of
triples over it and over the constant end, from one triple to the given and the constant one. -/
theorem exists_comparison (hp : IsCoCartesianFibration p) (hΦ : Φ ≫ p = fst B T)
    (hΦe : ∀ (e : B _⦋1⦌) (τ : T _⦋0⦌), IsCoCartesianEdge p (Φ.app _ (e, T.σ 0 τ))) :
    ∃ (K : Δ[1] ⊗ arrowTriples Φ (pullback.fst p h) ⟶ pullback p h)
      (H₁ H₂ : Δ[1] ⊗ arrowTriples Φ (pullback.fst p h) ⟶ arrowTriples Φ (pullback.fst p h)),
      endIncl 0 _ ≫ K = forget p h Φ ≫ endPoint p h Φ hΦ ∧
      endIncl 1 _ ≫ K = tripleEnd Φ _ ∧
      (Δ[1] : SSet.{u}) ◁ constPoint p h Φ hΦ ≫ K = snd _ _ ≫ endPoint p h Φ hΦ ∧
      endIncl 1 _ ≫ H₂ = 𝟙 _ ∧ H₂ ≫ tripleEnd Φ _ = K ∧
      endIncl 1 _ ≫ H₁ = forget p h Φ ≫ constPoint p h Φ hΦ ∧
      H₁ ≫ tripleEnd Φ _ = snd _ _ ≫ forget p h Φ ≫ endPoint p h Φ hΦ ∧
      endIncl 0 _ ≫ H₁ = endIncl 0 _ ≫ H₂ := by
  have := hp.1
  let X := arrowTriples Φ (pullback.fst p h)
  let x : X ⟶ B ⊗ T := triplePoint Φ _
  let g : X ⟶ (ihom Δ[1]).obj N := tripleArrow Φ _
  let w : X ⟶ pullback p h := tripleEnd Φ _
  let β : Δ[1] ⊗ X ⟶ B := uncurry g ≫ p
  let y : Δ[1] ⊗ X ⟶ B ⊗ T := CartesianMonoidalCategory.lift β (snd _ _ ≫ x ≫ snd B T)
  let R := forget p h Φ
  let v : A ⊗ T ⟶ B ⊗ T := h ▷ T
  let c₀ := constPoint p h Φ hΦ
  have hg₀ : endIncl 0 X ≫ uncurry g = x ≫ Φ :=
    (endIncl_uncurry 0 g).trans (triplePoint_comp Φ _).symm
  have hg₁ : endIncl 1 X ≫ uncurry g = w ≫ pullback.fst p h :=
    (endIncl_uncurry 1 g).trans (tripleArrow_comp Φ _)
  have hy₀ : endIncl 0 X ≫ y = x := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · simp only [y, β, Category.assoc, lift_fst]
      rw [reassoc_of% hg₀, hΦ]
    · simp only [y, Category.assoc, lift_snd, lift_snd_assoc, Category.id_comp]
  have hy₁ : endIncl 1 X ≫ y = R ≫ v := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · simp only [y, β, v, R, forget, Category.assoc, lift_fst, whiskerRight_fst, lift_fst_assoc]
      rw [reassoc_of% hg₁, pullback.condition]
    · simp only [y, v, R, forget, Category.assoc, lift_snd, lift_snd_assoc, Category.id_comp,
        whiskerRight_snd]
      simp only [x, Category.assoc]
  -- the constant triples
  let A' : X.Subcomplex := Subcomplex.range c₀
  have hA : A'.ι = A'.ι ≫ R ≫ c₀ := by
    refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun z => ?_)
    obtain ⟨z, a, rfl⟩ := z
    exact (congrArg (c₀.app d)
      (ConcreteCategory.congr_hom (NatTrans.congr_app (constPoint_forget hΦ) d) a)).symm
  have hcx : c₀ ≫ x = v := triplesLift_point _ _ _ _ _ _ _
  have hcg : (Δ[1] : SSet.{u}) ◁ c₀ ≫ uncurry g = snd _ _ ≫ v ≫ Φ := by
    rw [← uncurry_natural_left, show c₀ ≫ g = (v ≫ Φ) ≫ constArrow N from
      triplesLift_arrow _ _ _ _ _ _ _, uncurry_comp_constArrow]
  have hcy : (Δ[1] : SSet.{u}) ◁ c₀ ≫ y = snd _ _ ≫ v := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · simp only [y, β, Category.assoc, lift_fst, reassoc_of% hcg, hΦ]
    · simp only [y, Category.assoc, lift_snd]
      rw [whiskerLeft_snd_assoc, reassoc_of% hcx]
  have hconst : ∀ {D : SSet.{u}} (f : Δ[1] ⊗ X ⟶ D) (f₀ : X ⟶ D),
      (Δ[1] : SSet.{u}) ◁ c₀ ≫ f = snd _ _ ≫ c₀ ≫ f₀ →
        (Δ[1] : SSet.{u}) ◁ A'.ι ≫ f = snd _ _ ≫ A'.ι ≫ f₀ := fun f f₀ hf => by
    rw [hA, MonoidalCategory.whiskerLeft_comp_assoc, MonoidalCategory.whiskerLeft_comp_assoc, hf,
      whiskerLeft_snd_assoc, whiskerLeft_snd_assoc]
    simp only [Category.assoc]
  let u : Fin 2 → (Δ[1] ⊗ X ⟶ N) := ![y ≫ Φ, uncurry g]
  let a : Δ[1] ⊗ X ⟶ N := snd _ _ ≫ x ≫ Φ
  obtain ⟨H, hHp, hHu, hHc, hHa⟩ := exists_lift_square_zero_of_source (q := p) A' u
    ((Δ[1] : SSet.{u}) ◁ ((Δ[1] : SSet.{u}) ◁ A'.ι) ≫ snd _ _ ≫ a) a
    ((Δ[1] : SSet.{u}) ◁ snd _ _ ≫ β)
    (fun ε => by
      rw [← MonoidalCategory.whiskerLeft_comp_assoc, ← endIncl_naturality,
        MonoidalCategory.whiskerLeft_comp_assoc, whiskerLeft_snd_assoc]
      refine Eq.trans ?_ (hconst (u ε) (x ≫ Φ) ?_).symm
      · simp only [a]
        rw [reassoc_of% (lift_snd (SSet.const (X := X) (stdSimplex.obj₀Equiv.symm ε)) (𝟙 X)),
          whiskerLeft_snd_assoc]
      · match ε with
        | 0 => change _ ≫ y ≫ Φ = _; rw [reassoc_of% hcy, reassoc_of% hcx]
        | 1 => change _ ≫ uncurry g = _; rw [hcg, reassoc_of% hcx])
    (fun ε => by
      rw [show endIncl ε X ≫ a = x ≫ Φ by simp only [a, lift_snd_assoc, Category.id_comp]]
      match ε with
      | 0 => change endIncl 0 X ≫ y ≫ Φ = _; rw [reassoc_of% hy₀]
      | 1 => exact hg₀)
    (by
      refine ((endIncl_naturality_assoc 0 ((Δ[1] : SSet.{u}) ◁ A'.ι) _).symm).trans ?_
      rw [lift_snd_assoc, Category.id_comp])
    (fun ε => by
      rw [← MonoidalCategory.whiskerLeft_comp_assoc, lift_snd, MonoidalCategory.whiskerLeft_id,
        Category.id_comp]
      match ε with
      | 0 => change (y ≫ Φ) ≫ p = _; rw [Category.assoc, hΦ, lift_fst]
      | 1 => rfl)
    (by
      simp only [a, Category.assoc, hΦ]
      rw [whiskerLeft_snd_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, whiskerLeft_snd,
        MonoidalCategory.whiskerLeft_comp_assoc]
      have hβ : (Δ[1] : SSet.{u}) ◁ A'.ι ≫ β = snd _ _ ≫ A'.ι ≫ x ≫ fst B T :=
        hconst β (x ≫ fst B T) (by
          simp only [β, reassoc_of% hcg, hΦ, reassoc_of% hcx])
      rw [hβ, whiskerLeft_snd_assoc]
      simp only [← Category.assoc]
      refine congrArg (· ≫ fst B T) (congrArg (· ≫ x) (congrArg (· ≫ A'.ι) ?_))
      simp)
    (by
      simp only [a, Category.assoc, hΦ]
      refine Eq.trans ?_ (endIncl_naturality_assoc 0 (snd Δ[1] X) β)
      change _ = snd _ _ ≫ endIncl 0 X ≫ uncurry g ≫ p
      rw [reassoc_of% hg₀, hΦ])
    (fun b => by
      change IsCoCartesianEdge p (cylinderEdge (y ≫ Φ) b)
      rw [cylinderEdge_comp]
      have hy : cylinderEdge y b = (cylinderEdge β b, T.σ 0 ((x ≫ snd B T).app _ b)) :=
        Prod.ext ((cylinderEdge_comp y (fst B T) b).symm.trans (by rw [lift_fst]))
          ((cylinderEdge_comp y (snd B T) b).symm.trans
            (by rw [lift_snd]; exact cylinderEdge_snd _ b))
      rw [hy]
      exact hΦe _ _)
  have hu₀ : (Δ[1] : SSet.{u}) ◁ endIncl 0 X ≫ H = y ≫ Φ := hHu 0
  have hu₁ : (Δ[1] : SSet.{u}) ◁ endIncl 1 X ≫ H = uncurry g := hHu 1
  let e : Δ[1] ⊗ X ⟶ N := endIncl 1 _ ≫ H
  have he : e ≫ p = snd _ _ ≫ (w ≫ pullback.snd p h) ≫ h := by
    simp only [e, Category.assoc, hHp]
    refine (endIncl_naturality_assoc 1 (snd Δ[1] X) β).symm.trans ?_
    rw [show endIncl 1 X ≫ β = w ≫ pullback.fst p h ≫ p from (reassoc_of% hg₁) p]
    simp only [pullback.condition]
  let K : Δ[1] ⊗ X ⟶ pullback p h :=
    pullback.lift e (snd _ _ ≫ w ≫ pullback.snd p h) (by rw [he]; simp only [Category.assoc])
  have hK₀ : endIncl 0 X ≫ K = R ≫ endPoint p h Φ hΦ := by
    refine pullback.hom_ext ?_ ?_
    · simp only [K, e, endPoint, Category.assoc, pullback.lift_fst]
      refine (endIncl_naturality_assoc 1 (endIncl 0 X) H).trans ?_
      rw [hu₀, reassoc_of% hy₁]
    · simp only [K, endPoint, R, forget, Category.assoc, pullback.lift_snd, lift_snd_assoc,
        Category.id_comp, lift_fst]
      rfl
  have hK₁ : endIncl 1 X ≫ K = w := by
    refine pullback.hom_ext ?_ ?_
    · simp only [K, e, Category.assoc, pullback.lift_fst]
      refine (endIncl_naturality_assoc 1 (endIncl 1 X) H).trans ?_
      rw [hu₁, hg₁]
    · simp only [K, Category.assoc, pullback.lift_snd, lift_snd_assoc, Category.id_comp]
  have hKc : (Δ[1] : SSet.{u}) ◁ c₀ ≫ K = snd _ _ ≫ endPoint p h Φ hΦ := by
    refine pullback.hom_ext ?_ ?_
    · simp only [K, e, endPoint, Category.assoc, pullback.lift_fst]
      have hc : c₀ = (Subcomplex.toRange c₀) ≫ A'.ι := (Subcomplex.toRange_ι c₀).symm
      refine (endIncl_naturality_assoc 1 ((Δ[1] : SSet.{u}) ◁ c₀) H).trans ?_
      rw [hc, MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_comp_assoc, hHc,
        ← MonoidalCategory.whiskerLeft_comp_assoc, ← MonoidalCategory.whiskerLeft_comp, ← hc]
      refine (endIncl_naturality_assoc 1 ((Δ[1] : SSet.{u}) ◁ c₀) _).symm.trans ?_
      simp only [a]
      change (Δ[1] : SSet.{u}) ◁ c₀ ≫ endIncl 1 _ ≫ snd _ _ ≫ snd _ _ ≫ x ≫ Φ = _
      rw [reassoc_of% (lift_snd (SSet.const (X := Δ[1] ⊗ X) (stdSimplex.obj₀Equiv.symm (1 : Fin 2)))
        (𝟙 (Δ[1] ⊗ X))), whiskerLeft_snd_assoc, reassoc_of% hcx]
    · simp only [K, endPoint, Category.assoc, pullback.lift_snd]
      rw [whiskerLeft_snd_assoc]
      refine congrArg (snd _ _ ≫ ·) ?_
      rw [← Category.assoc, show c₀ ≫ w = endPoint p h Φ hΦ from triplesLift_end _ _ _ _ _ _ _]
      simp only [endPoint, pullback.lift_snd]
  -- the homotopies of triples
  let g₂ : Δ[1] ⊗ X ⟶ (ihom Δ[1]).obj N := curry H
  let H₂ : Δ[1] ⊗ X ⟶ X := triplesLift Φ _ (snd _ _ ≫ x) g₂ K
    (by rw [← endIncl_uncurry_zero, uncurry_curry, hHa]; simp only [a, Category.assoc])
    (by rw [← endIncl_uncurry_one, uncurry_curry, pullback.lift_fst])
  let m := squareToCylinder intervalMax.{u} X
  let g₁ : Δ[1] ⊗ X ⟶ (ihom Δ[1]).obj N := curry (m ≫ y ≫ Φ)
  let H₁ : Δ[1] ⊗ X ⟶ X := triplesLift Φ _ y g₁ (snd _ _ ≫ R ≫ endPoint p h Φ hΦ)
    (by rw [← endIncl_uncurry_zero, uncurry_curry, reassoc_of% (endIncl_zero_squareToCylinder_max X)])
    (by
      rw [← endIncl_uncurry_one, uncurry_curry, reassoc_of% (endIncl_one_squareToCylinder_max X), reassoc_of% hy₁]
      simp only [endPoint, v, Category.assoc, pullback.lift_fst])
  refine ⟨K, H₁, H₂, hK₀, hK₁, hKc, ?_, triplesLift_end _ _ _ _ _ _ _, ?_,
    triplesLift_end _ _ _ _ _ _ _, ?_⟩
  · refine triples_ext ?_ ?_ ?_
    · rw [Category.assoc, triplesLift_point, lift_snd_assoc]
    · rw [Category.assoc, triplesLift_arrow, Category.id_comp]
      exact uncurry_injective (by rw [uncurry_natural_left, uncurry_curry, hu₁])
    · rw [Category.assoc, triplesLift_end, Category.id_comp, hK₁]
  · refine triples_ext ?_ ?_ ?_
    · rw [Category.assoc, triplesLift_point, hy₁, Category.assoc]
      exact congrArg (R ≫ ·) hcx.symm
    · rw [Category.assoc, triplesLift_arrow, Category.assoc,
        show c₀ ≫ tripleArrow Φ _ = (v ≫ Φ) ≫ constArrow N from triplesLift_arrow _ _ _ _ _ _ _]
      refine uncurry_injective ?_
      rw [uncurry_natural_left, uncurry_curry,
        reassoc_of% (whiskerLeft_endIncl_one_squareToCylinder_max X), reassoc_of% hy₁]
      exact (uncurry_comp_constArrow (R ≫ v ≫ Φ)).symm
    · rw [Category.assoc, triplesLift_end, lift_snd_assoc, Category.id_comp, Category.assoc,
        show c₀ ≫ tripleEnd Φ _ = _ from triplesLift_end _ _ _ _ _ _ _]
  · refine triples_ext ?_ ?_ ?_
    · rw [Category.assoc, Category.assoc, triplesLift_point, triplesLift_point, hy₀,
        lift_snd_assoc, Category.id_comp]
    · rw [Category.assoc, Category.assoc, triplesLift_arrow, triplesLift_arrow]
      exact uncurry_injective (by
        rw [uncurry_natural_left, uncurry_natural_left, uncurry_curry, uncurry_curry,
          reassoc_of% (whiskerLeft_endIncl_zero_squareToCylinder_max X), hu₀])
    · rw [Category.assoc, Category.assoc, triplesLift_end, triplesLift_end, lift_snd_assoc,
        Category.id_comp, hK₀]

variable {π : W ⟶ pullback p h}

/-- A homotopy of the triples with the parameter on the right. -/
abbrev swap {D : SSet.{u}} (K : Δ[1] ⊗ T ⟶ D) : T ⊗ Δ[1] ⟶ D :=
  (β_ T Δ[1]).hom ≫ K

/-- The start of a swapped homotopy. -/
theorem ι₀_swap {D : SSet.{u}} (K : Δ[1] ⊗ T ⟶ D) : ι₀ ≫ swap K = endIncl 0 T ≫ K := by
  rw [← Category.assoc]
  refine congrArg (· ≫ K) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
  · simp only [Category.assoc, braiding_hom_fst, ι₀_snd, lift_fst]
  · simp only [Category.assoc, braiding_hom_snd, ι₀_fst, lift_snd]

/-- The end of a swapped homotopy. -/
theorem ι₁_swap {D : SSet.{u}} (K : Δ[1] ⊗ T ⟶ D) : ι₁ ≫ swap K = endIncl 1 T ≫ K := by
  rw [← Category.assoc]
  refine congrArg (· ≫ K) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
  · simp only [Category.assoc, braiding_hom_fst, ι₁_snd, lift_fst]
  · simp only [Category.assoc, braiding_hom_snd, ι₁_fst, lift_snd]

/-- **Maps on the constant triples extend over the ends.** -/
theorem exists_extension (hp : IsCoCartesianFibration p) (hπ : SSet.leftFibrations π)
    (hΦ : Φ ≫ p = fst B T)
    (hΦe : ∀ (e : B _⦋1⦌) (τ : T _⦋0⦌), IsCoCartesianEdge p (Φ.app _ (e, T.σ 0 τ)))
    (w : A ⊗ T ⟶ W) (hw : w ≫ π = endPoint p h Φ hΦ) :
    ∃ D : arrowTriples Φ (pullback.fst p h) ⟶ W,
      D ≫ π = tripleEnd Φ _ ∧ constPoint p h Φ hΦ ≫ D = w := by
  obtain ⟨K, -, -, hK₀, hK₁, hKc, -⟩ := exists_comparison (h := h) hp hΦ hΦe
  have : Mono (constPoint p h Φ hΦ) :=
    mono_of_mono_fac (constPoint_forget hΦ)
  obtain ⟨L, hLπ, hLc, hL₀⟩ := hπ.exists_homotopy_lift (constPoint p h Φ hΦ) (swap K)
    (fst _ _ ≫ w) (forget p h Φ ≫ w)
    (by rw [Category.assoc, hw, BraidedCategory.braiding_naturality_left_assoc, hKc,
      braiding_hom_snd_assoc])
    (by rw [ι₀_swap, hK₀, Category.assoc, hw])
    (by rw [ι₀_fst_assoc, constPoint_forget_assoc])
  refine ⟨ι₁ ≫ L, by rw [Category.assoc, hLπ, ι₁_swap, hK₁], ?_⟩
  rw [← ι₁_comp_assoc, hLc, ι₁_fst_assoc]

/-- **Extensions with the same constant part are homotopic over the ends.** -/
theorem exists_homotopy (hp : IsCoCartesianFibration p) (hπ : SSet.leftFibrations π)
    (hΦ : Φ ≫ p = fst B T)
    (hΦe : ∀ (e : B _⦋1⦌) (τ : T _⦋0⦌), IsCoCartesianEdge p (Φ.app _ (e, T.σ 0 τ)))
    (D D' : arrowTriples Φ (pullback.fst p h) ⟶ W) (hD : D ≫ π = tripleEnd Φ _)
    (hD' : D' ≫ π = tripleEnd Φ _)
    (hDD' : constPoint p h Φ hΦ ≫ D = constPoint p h Φ hΦ ≫ D') :
    ∃ G : arrowTriples Φ (pullback.fst p h) ⊗ Δ[1] ⟶ W,
      G ≫ π = fst _ _ ≫ tripleEnd Φ _ ∧ ι₀ ≫ G = D ∧ ι₁ ≫ G = D' := by
  obtain ⟨K, H₁, H₂, hK₀, hK₁, -, hH₂, hH₂K, hH₁, hH₁K, hH₀⟩ :=
    exists_comparison (h := h) hp hΦ hΦe
  have hσ₀ : (stdSimplex.δ (0 : Fin 3) : (Δ[1] : SSet.{u}) ⟶ Δ[2]) ≫ stdSimplex.σ (0 : Fin 2) =
        𝟙 _ ∧
      (stdSimplex.δ (1 : Fin 3) : (Δ[1] : SSet.{u}) ⟶ Δ[2]) ≫ stdSimplex.σ (0 : Fin 2) = 𝟙 _ ∧
      (stdSimplex.δ (2 : Fin 3) : (Δ[1] : SSet.{u}) ⟶ Δ[2]) ≫ stdSimplex.σ (0 : Fin 2) =
        SSet.const (stdSimplex.obj₀Equiv.symm 0) := by
    refine ⟨?_, ?_, ?_⟩ <;>
      exact SSet.yonedaEquiv.injective (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl)
  have hσ₁ : (stdSimplex.δ (0 : Fin 3) : (Δ[1] : SSet.{u}) ⟶ Δ[2]) ≫ stdSimplex.σ (1 : Fin 2) =
        SSet.const (stdSimplex.obj₀Equiv.symm 1) ∧
      (stdSimplex.δ (1 : Fin 3) : (Δ[1] : SSet.{u}) ⟶ Δ[2]) ≫ stdSimplex.σ (1 : Fin 2) = 𝟙 _ ∧
      (stdSimplex.δ (2 : Fin 3) : (Δ[1] : SSet.{u}) ⟶ Δ[2]) ≫ stdSimplex.σ (1 : Fin 2) = 𝟙 _ := by
    refine ⟨?_, ?_, ?_⟩ <;>
      exact SSet.yonedaEquiv.injective (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl)
  let X := arrowTriples Φ (pullback.fst p h)
  have hconst : ∀ (ε : Fin 2) (f : X ⊗ Δ[1] ⟶ pullback p h),
      (X ◁ (SSet.const (stdSimplex.obj₀Equiv.symm ε) : (Δ[1] : SSet.{u}) ⟶ Δ[1])) ≫ f =
        fst _ _ ≫ lift (𝟙 X) (SSet.const (stdSimplex.obj₀Equiv.symm ε)) ≫ f := fun ε f => by
    rw [← Category.assoc (fst X Δ[1])]
    exact congrArg (· ≫ f) (CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp))
  let G₀ : X ⊗ Δ[2] ⟶ pullback p h := X ◁ stdSimplex.σ (0 : Fin 2) ≫ swap K
  -- the edges out of the constant part over the homotopy of ends
  have key : ∀ (E : X ⟶ W), E ≫ π = tripleEnd Φ _ → ∃ e : X ⊗ Δ[1] ⟶ W, e ≫ π = swap K ∧
      ι₀ ≫ e = forget p h Φ ≫ constPoint p h Φ hΦ ≫ E ∧ ι₁ ≫ e = E := by
    intro E hE
    obtain ⟨L, hL, hL₂, hL₁⟩ := hπ.exists_triangle_lift₀ G₀ (swap H₁ ≫ E) (swap H₂ ≫ E)
      (by
        simp only [G₀, Category.assoc, hE]
        rw [← MonoidalCategory.whiskerLeft_comp_assoc, hσ₀.2.2, hconst, hH₁K,
          braiding_hom_snd_assoc]
        refine congrArg (fst X Δ[1] ≫ ·) ?_
        change _ = ι₀ ≫ swap K
        rw [ι₀_swap, hK₀])
      (by
        simp only [G₀, Category.assoc, hE]
        rw [← MonoidalCategory.whiskerLeft_comp_assoc, hσ₀.2.1, MonoidalCategory.whiskerLeft_id,
          Category.id_comp, hH₂K])
      (by rw [← Category.assoc, ι₀_swap, ← Category.assoc, ι₀_swap, hH₀])
    refine ⟨X ◁ stdSimplex.δ 0 ≫ L, ?_, ?_, ?_⟩
    · simp only [G₀, Category.assoc, hL]
      rw [← MonoidalCategory.whiskerLeft_comp_assoc, hσ₀.1, MonoidalCategory.whiskerLeft_id,
        Category.id_comp]
    · rw [ι₀_whiskerLeft_δ_triangleVertex_assoc, show (0 : Fin 3).succAbove 0 = (2 : Fin 3).succAbove 1 from rfl,
        ← ι₁_whiskerLeft_δ_triangleVertex_assoc, hL₂, ← Category.assoc, ι₁_swap, hH₁, Category.assoc]
    · rw [ι₁_whiskerLeft_δ_triangleVertex_assoc, show (0 : Fin 3).succAbove 1 = (1 : Fin 3).succAbove 1 from rfl,
        ← ι₁_whiskerLeft_δ_triangleVertex_assoc, hL₁, ← Category.assoc, ι₁_swap, hH₂, Category.id_comp]
  obtain ⟨e, he, he₀, he₁⟩ := key D hD
  obtain ⟨e', he', he'₀, he'₁⟩ := key D' hD'
  obtain ⟨L, hL, hL₂, hL₁⟩ := hπ.exists_triangle_lift₀ (X ◁ stdSimplex.σ (1 : Fin 2) ≫ swap K) e e'
    (by rw [he, ← MonoidalCategory.whiskerLeft_comp_assoc, hσ₁.2.2,
      MonoidalCategory.whiskerLeft_id, Category.id_comp])
    (by rw [he', ← MonoidalCategory.whiskerLeft_comp_assoc, hσ₁.2.1,
      MonoidalCategory.whiskerLeft_id, Category.id_comp])
    (by rw [he₀, he'₀, hDD'])
  refine ⟨X ◁ stdSimplex.δ 0 ≫ L, ?_, ?_, ?_⟩
  · rw [Category.assoc, hL, ← MonoidalCategory.whiskerLeft_comp_assoc, hσ₁.1, hconst]
    refine congrArg (fst X Δ[1] ≫ ·) ?_
    change ι₁ ≫ swap K = _
    rw [ι₁_swap, hK₁]
  · rw [ι₀_whiskerLeft_δ_triangleVertex_assoc, show (0 : Fin 3).succAbove 0 = (2 : Fin 3).succAbove 1 from rfl,
      ← ι₁_whiskerLeft_δ_triangleVertex_assoc, hL₂, he₁]
  · rw [ι₁_whiskerLeft_δ_triangleVertex_assoc, show (0 : Fin 3).succAbove 1 = (1 : Fin 3).succAbove 1 from rfl,
      ← ι₁_whiskerLeft_δ_triangleVertex_assoc, hL₁, he'₁]

end sectionComma

end InfinityCat
