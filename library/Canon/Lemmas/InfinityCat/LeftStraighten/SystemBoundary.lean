/-
Boundaries of simplices of systems.
-/
import Canon.Lemmas.InfinityCat.LeftStraighten.FamilyCategoryMaps
import Canon.Lemmas.InfinityCat.LeftStraighten.StepA
import Canon.Lemmas.InfinityCat.LeftStraighten.SystemVertex

/-!
# Boundary problems for systems over the coherent nerve

A map from `∂Δ[n + 1]` to a simplicial set of systems over `S` is a family over `S ⊗ ∂Δ[n + 1]`
with compatible systems on its faces.  A left system over a simplex `z` of the nerve of left
fibrations has the objects of `z` and transports by the functions of `z` along paths.  So the
map from left systems to the nerve is a trivial fibration as soon as such boundary data have
fillers over every simplex of the nerve.

## Main results

* `InfinityCat.LeftStraighten.exists_boundaryFamily`.
* `InfinityCat.LeftStraighten.exists_system_of_toNerve_eq`.
* `InfinityCat.LeftStraighten.trivialFibrations_leftSystemsToNerve_of`: the criterion.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  InfinityFoundations
open CoherentNerve (Chains chainValue)

namespace InfinityCat.LeftStraighten

variable {S : SSet.{u}} {n : ℕ}

section Generic

variable {P : ∀ n : SimplexCategory, SystemSimplex S n → Prop}
  {hP : ∀ {m n : SimplexCategory} (θ : m ⟶ n) (q : SystemSimplex S n),
    P n q → P m (q.restrict θ)}
  {F : ∀ n : SimplexCategory, Family (SSet.stdSimplex.{u}.obj n) → Prop}

/-- A face of a lifted boundary is the face of the boundary. -/
theorem uliftStdSimplexIso_inv_ι (v : Fin (n + 2)) :
    (Family.uliftStdSimplexIso.{u} ⦋n⦌).inv ≫
        SSet.uliftFunctor.{u + 1, u}.map (boundary.ι v) ≫ (Family.uliftBoundaryIso (n + 1)).hom =
      boundary.ι.{u + 1} v := by
  rw [← cancel_mono (∂Δ[n + 1] : (Δ[n + 1] : SSet.{u + 1}).Subcomplex).ι, boundary.ι_ι]
  rfl

/-- A map from a boundary to systems gives a family over the product with the boundary, from
which the families of its faces are restricted. -/
theorem exists_boundaryFamily
    (hFP : ∀ {m n : SimplexCategory} (θ : m ⟶ n) (e : Family (SSet.stdSimplex.{u}.obj n)),
      F n e → F m (e.pull (SSet.stdSimplex.map θ)))
    (hF : ∀ (n : SimplexCategory) (q : SystemSimplex S n),
      P n q → Family.OnSimplices F q.family)
    (f : (∂Δ[n + 1] : SSet.{u + 1}) ⟶ systemCategory P hP) :
    ∃ e : Family (S ⊗ (∂Δ[n + 1] : SSet.{u})), Family.OnSimplices F e ∧
      ∀ v, (SSet.yonedaEquiv (boundary.ι v ≫ f)).1.family = e.pull (S ◁ boundary.ι v) := by
  let G := (Family.uliftBoundaryIso (n + 1)).hom ≫ f ≫ systemCategoryForget P hP hF
  refine ⟨(Family.familyCategoryMapEquiv hFP G).1, (Family.familyCategoryMapEquiv hFP G).2,
    fun v => ?_⟩
  rw [← Family.familyCategoryMapEquiv_map, Family.familyCategoryMapEquiv_stdSimplex,
    ← Category.assoc, ← Category.assoc, Category.assoc (Family.uliftStdSimplexIso ⦋n⦌).inv,
    uliftStdSimplexIso_inv_ι, ← Category.assoc]
  exact (congrArg Subtype.val (SSet.yonedaEquiv_comp (boundary.ι v ≫ f)
    (systemCategoryForget P hP hF))).symm

end Generic

/-- A left system over a restriction of a simplex of the nerve has the objects of the simplex
and its functions along paths as transports. -/
theorem exists_system_of_toNerve_eq {m : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌)
    (z : EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin (n + 1))))
      (SSet.LFib S))
    (q : (leftSystems S).obj (op ⦋m⦌))
    (h : (leftSystemsToNerve S).app (op ⦋m⦌) q = (SSet.LFib.nerve S).map θ.op z) :
    ∃ σ : System q.1.family (fun a => (z.obj ⟨⟨θ.toOrderHom a⟩⟩).obj),
      q.1 = ⟨_, _, σ⟩ ∧
      ∀ (a b : ULift.{u} (Fin (m + 1))) (d : SimplexCategoryᵒᵖ) (s : (Chains a b).obj d)
        (x : (z.obj ⟨θ.toOrderHom.uliftMap a⟩).obj.left.obj d),
        σ.along s x = pathValue z (Chains.push θ.toOrderHom.uliftMap s) x := by
  obtain ⟨⟨e, X, σ⟩, hq⟩ := q
  obtain rfl : X = fun a => (z.obj ⟨⟨θ.toOrderHom a⟩⟩).obj :=
    funext fun a => congrArg (fun F : EnrichedFunctor SSet.{u}
      (SimplicialThickening (ULift.{u} (Fin (m + 1)))) (SSet.LFib S) => (F.obj ⟨⟨a⟩⟩).obj) h
  refine ⟨σ, rfl, fun a b d s x => ?_⟩
  have hs := (System.chainValue_toNerve
      (X := fun a => z.obj ⟨⟨θ.toOrderHom a⟩⟩) σ s).symm.trans
    ((congrArg (fun F => chainValue F d ⟨a, b, s⟩) h).trans
      (CoherentNerve.chainValue_map (C := SSet.LFib S) z θ d (i := a) (j := b) s))
  have hv := eq_of_heq (Sigma.mk.inj_iff.1 (eq_of_heq (Sigma.mk.inj_iff.1 hs).2)).2
  refine Eq.trans ?_ (congrArg (fun v : (SSet.overSHom
    (z.obj ⟨θ.toOrderHom.uliftMap a⟩).obj (z.obj ⟨θ.toOrderHom.uliftMap b⟩).obj).obj d =>
      v.1.app d (𝟙 d) x) hv)
  refine (congrArg (σ.along · x) ?_).trans (System.value_app σ s d (𝟙 d) x).symm
  exact (Functor.map_id_apply (Chains a b) d s).symm

/-- **The criterion for the second trivial fibration.** Left systems form a trivial fibration
over the nerve of left fibrations if compatible left systems on the faces of a family over
`S ⊗ ∂Δ[n + 1]`, lying over the faces of a simplex of the nerve, have a common filler over it. -/
theorem trivialFibrations_leftSystemsToNerve_of
    (hsucc : ∀ (n : ℕ) (e : Family (S ⊗ (∂Δ[n + 1] : SSet.{u}))), e.IsLeft →
      ∀ q : Fin (n + 2) → (leftSystems S).obj (op ⦋n⦌),
        (∀ v, (q v).1.family = e.pull (S ◁ boundary.ι v)) →
        (∀ (m : SimplexCategory) (v w : Fin (n + 2)) (θ θ' : m ⟶ ⦋n⦌),
          θ ≫ SimplexCategory.δ v = θ' ≫ SimplexCategory.δ w →
            (q v).1.restrict θ = (q w).1.restrict θ') →
        ∀ z : (leftFibrationCategory S).obj (op ⦋n + 1⦌),
          (∀ v, (leftSystemsToNerve S).app (op ⦋n⦌) (q v) =
            (leftFibrationCategory S).map (SimplexCategory.δ v).op z) →
          ∃ r : (leftSystems S).obj (op ⦋n + 1⦌),
            (∀ v, r.1.restrict (SimplexCategory.δ v) = (q v).1) ∧
              (leftSystemsToNerve S).app (op ⦋n + 1⦌) r = z) :
    SSet.trivialFibrations (leftSystemsToNerve S) := by
  rw [SSet.trivialFibrations, SSet.rlp_monomorphisms]
  rintro _ _ _ ⟨n⟩
  refine ⟨fun {f g} sq => ?_⟩
  cases n with
  | zero =>
    obtain ⟨r, hr⟩ := exists_leftSystems_vertex (SSet.yonedaEquiv g)
    refine ⟨⟨⟨SSet.yonedaEquiv.symm r, boundary.hom_ext₀, ?_⟩⟩⟩
    rw [SSet.yonedaEquiv_symm_comp]
    exact (Equiv.symm_apply_eq _).2 hr
  | succ n =>
    obtain ⟨e, he, hfam⟩ := exists_boundaryFamily Family.IsLeft.property
      IsLeftSimplex.onSimplices f
    have hz : ∀ v, (leftSystemsToNerve S).app (op ⦋n⦌) (SSet.yonedaEquiv (boundary.ι v ≫ f)) =
        (leftFibrationCategory S).map (SimplexCategory.δ v).op (SSet.yonedaEquiv g) := fun v => by
      rw [← SSet.yonedaEquiv_comp, Category.assoc, sq.w, boundary.ι_ι_assoc]
      exact (SSet.yonedaEquiv_naturality _ _).symm
    obtain ⟨r, hrq, hrz⟩ := hsucc n e ((Family.onSimplices_isLeft_iff e).1 he) _ hfam
      (fun _ => faces_restrict_eq f) _ hz
    refine ⟨⟨⟨SSet.yonedaEquiv.symm r, boundary.hom_ext fun v => ?_, ?_⟩⟩⟩
    · refine SSet.yonedaEquiv.injective ?_
      rw [boundary.ι_ι_assoc]
      refine (SSet.yonedaEquiv_naturality _ _).symm.trans ?_
      rw [SSet.yonedaEquiv.apply_symm_apply]
      exact Subtype.ext (hrq v)
    · rw [SSet.yonedaEquiv_symm_comp]
      exact (Equiv.symm_apply_eq _).2 hrz

end InfinityCat.LeftStraighten
