import Canon.Lemmas.InfinityCat.LeftStraighten.FaceSystems
import Canon.Lemmas.InfinityCat.LeftStraighten.FamilyLift
import Canon.Lemmas.InfinityCat.TrivialFibrationSpan

/-!
# Forgetting systems is a trivial fibration

A boundary of a simplex of systems is the same as compatible simplices with systems on the faces.
So forgetting objects and transports lifts against all monomorphisms once every family over
`S × Δ[0]` has a system and compatible systems on the faces of a family extend.  For left
families both hold: this is the first trivial fibration of straightening.

## Main results

* `InfinityCat.LeftStraighten.trivialFibrations_systemCategoryForget`: the criterion.
* `InfinityCat.LeftStraighten.trivialFibrations_leftSystemsToFunctors`: the case of left
  fibrations.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet

namespace InfinityCat.LeftStraighten

variable {S : SSet.{u}}

section Criterion

variable {P : ∀ n : SimplexCategory, SystemSimplex S n → Prop}
  {hP : ∀ {m n : SimplexCategory} (θ : m ⟶ n) (q : SystemSimplex S n),
    P n q → P m (q.restrict θ)}
  {F : ∀ n : SimplexCategory, Family (SSet.stdSimplex.{u}.obj n) → Prop}

/-- A map from a boundary to systems takes common faces to equal systems. -/
theorem faces_restrict_eq {n : ℕ} (f : (∂Δ[n + 1] : SSet.{u + 1}) ⟶ systemCategory P hP)
    {m : SimplexCategory} (v w : Fin (n + 2)) (θ θ' : m ⟶ ⦋n⦌)
    (h : θ ≫ SimplexCategory.δ v = θ' ≫ SimplexCategory.δ w) :
    (SSet.yonedaEquiv (boundary.ι v ≫ f)).1.restrict θ =
      (SSet.yonedaEquiv (boundary.ι w ≫ f)).1.restrict θ' := by
  have hι : SSet.stdSimplex.map θ ≫ boundary.ι.{u + 1} v =
      SSet.stdSimplex.map θ' ≫ boundary.ι w := by
    rw [← cancel_mono (∂Δ[n + 1] : (Δ[n + 1] : SSet.{u + 1}).Subcomplex).ι, Category.assoc,
      Category.assoc, boundary.ι_ι, boundary.ι_ι]
    exact (SSet.stdSimplex.map_comp _ _).symm.trans
      ((congrArg SSet.stdSimplex.map h).trans (SSet.stdSimplex.map_comp _ _))
  exact congrArg Subtype.val ((SSet.yonedaEquiv_naturality θ _).trans
    ((congrArg SSet.yonedaEquiv ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ f) hι).trans (Category.assoc _ _ _)))).trans
        (SSet.yonedaEquiv_naturality θ' _).symm))

/-- **The criterion.** Forgetting is a trivial fibration if families over `S × Δ[0]` have systems
and compatible systems on the faces of a family extend. -/
theorem trivialFibrations_systemCategoryForget
    (hF : ∀ (n : SimplexCategory) (q : SystemSimplex S n),
      P n q → Family.OnSimplices F q.family)
    (hzero : ∀ e : Family (S ⊗ Δ[0]), Family.OnSimplices F e →
      ∃ q : SystemSimplex S ⦋0⦌, P ⦋0⦌ q ∧ q.family = e)
    (hsucc : ∀ (n : ℕ) (e : Family (S ⊗ Δ[n + 1])), Family.OnSimplices F e →
      ∀ q : Fin (n + 2) → SystemSimplex S ⦋n⦌, (∀ v, P ⦋n⦌ (q v)) →
        (∀ v, (q v).family = e.pull (S ◁ SSet.stdSimplex.map (SimplexCategory.δ v))) →
        (∀ (m : SimplexCategory) (v w : Fin (n + 2)) (θ θ' : m ⟶ ⦋n⦌),
          θ ≫ SimplexCategory.δ v = θ' ≫ SimplexCategory.δ w →
            (q v).restrict θ = (q w).restrict θ') →
        ∃ r : SystemSimplex S ⦋n + 1⦌, P ⦋n + 1⦌ r ∧ r.family = e ∧
          ∀ v, r.restrict (SimplexCategory.δ v) = q v) :
    SSet.trivialFibrations (systemCategoryForget P hP hF) := by
  rw [SSet.trivialFibrations, SSet.rlp_monomorphisms]
  rintro _ _ _ ⟨n⟩
  refine ⟨fun {u b} sq => ?_⟩
  let e := SSet.yonedaEquiv b
  cases n with
  | zero =>
    obtain ⟨r, hr, hre⟩ := hzero e.1 e.2
    let r' : (systemCategory P hP).obj (op ⦋0⦌) := ⟨r, hr⟩
    refine ⟨⟨⟨SSet.yonedaEquiv.symm r', SSet.boundary.hom_ext₀, ?_⟩⟩⟩
    rw [SSet.yonedaEquiv_symm_comp]
    exact (Equiv.symm_apply_eq _).2 (Subtype.ext hre)
  | succ n =>
    let q : Fin (n + 2) → (systemCategory P hP).obj (op ⦋n⦌) := fun v =>
      SSet.yonedaEquiv (SSet.boundary.ι v ≫ u)
    have hq : ∀ v, SSet.boundary.ι v ≫ u = SSet.yonedaEquiv.symm (q v) :=
      fun v => (Equiv.symm_apply_apply _ _).symm
    have hfam : ∀ v, (q v).1.family = e.1.pull (S ◁ SSet.stdSimplex.map (SimplexCategory.δ v)) := by
      intro v
      have h : SSet.boundary.ι v ≫ u ≫ systemCategoryForget P hP hF =
          SSet.stdSimplex.map (SimplexCategory.δ v) ≫ b := by
        rw [sq.w, SSet.boundary.ι_ι_assoc]
        rfl
      have h' := (congrArg SSet.yonedaEquiv h).trans (SSet.yonedaEquiv_naturality _ b).symm
      rw [← Category.assoc, hq, SSet.yonedaEquiv_symm_comp, Equiv.apply_symm_apply] at h'
      exact congrArg Subtype.val h'
    obtain ⟨r, hr, hre, hrq⟩ := hsucc n e.1 e.2 (fun v => (q v).1) (fun v => (q v).2) hfam
      fun _ => faces_restrict_eq u
    let r' : (systemCategory P hP).obj (op ⦋n + 1⦌) := ⟨r, hr⟩
    refine ⟨⟨⟨SSet.yonedaEquiv.symm r', ?_, ?_⟩⟩⟩
    · refine SSet.boundary.hom_ext fun v => ?_
      rw [hq, SSet.boundary.ι_ι_assoc]
      refine SSet.yonedaEquiv.injective ?_
      rw [Equiv.apply_symm_apply]
      refine (SSet.yonedaEquiv_naturality (SimplexCategory.δ v)
        (SSet.yonedaEquiv.symm r')).symm.trans ?_
      rw [Equiv.apply_symm_apply]
      exact Subtype.ext (hrq v)
    · rw [SSet.yonedaEquiv_symm_comp]
      exact (Equiv.symm_apply_eq _).2 (Subtype.ext hre)

end Criterion

variable (S)

/-- Left families with systems forget to left families by a trivial fibration. -/
theorem trivialFibrations_leftSystemsToFamilies :
    SSet.trivialFibrations (leftSystemsToFamilies S) := by
  refine trivialFibrations_systemCategoryForget _ (fun e he => ?_)
    fun n e he q hq hfam hcompat => ?_
  · have he' : e.IsLeft := (Family.onSimplices_isLeft_iff e).1 he
    exact ⟨⟨e, System.totalOver e, System.ofTotalZero e⟩,
      ⟨he', System.leftFibrations_totalOver he'⟩, rfl⟩
  · have he' : e.IsLeft := (Family.onSimplices_isLeft_iff e).1 he
    obtain ⟨X, p, hX, hp⟩ := SystemSimplex.exists_partialSystem e q hfam hcompat
    obtain ⟨σ, hσ⟩ := p.exists_system he'
    refine ⟨⟨e, X, σ⟩, ⟨he', fun i => ?_⟩, rfl, hp σ hσ⟩
    obtain ⟨v, hv⟩ := exists_ne i
    obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq hv.symm
    change SSet.leftFibrations (X ((SimplexCategory.δ v).toOrderHom a)).hom
    rw [← hX v a]
    exact (hq v).2 a

/-- Left systems map to functors into the universe of left families by a trivial fibration. -/
theorem trivialFibrations_leftSystemsToFunctors :
    SSet.trivialFibrations (leftSystemsToFunctors S) := by
  have e : Arrow.mk (leftSystemsToFamilies S) ≅ Arrow.mk (leftSystemsToFunctors S) :=
    Arrow.isoMk (Iso.refl _) (Family.familyCategoryIso S) (Category.id_comp _)
  exact ((MorphismProperty.monomorphisms SSet.{u + 1}).rlp.arrow_mk_iso_iff e).1
    (trivialFibrations_leftSystemsToFamilies S)

end InfinityCat.LeftStraighten
