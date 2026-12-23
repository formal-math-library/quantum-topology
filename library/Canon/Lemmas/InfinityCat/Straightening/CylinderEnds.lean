import Canon.Lemmas.InfinityCat.LeftStraighten.EndsFamily
import Canon.Lemmas.InfinityCat.Straightening.CylinderFibration

/-!
# A map of coCartesian families as a family over the cylinder

A map of coCartesian families over `K` that preserves coCartesian edges is a coCartesian family
over `K ⊗ Δ[1]` with exactly the two families at the ends and a map to the target over the
projection to `K`.

## Main results

* `InfinityCat.Straightening.exists_family_of_hom`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat.Straightening

open LeftStraighten Family

variable {K : SSet.{u}} {E₀ E₁ : Family K}

/-- The map of total objects of the map of families of a map over the base is that map. -/
theorem totalMap_ofTotalMap (χ : E₀.total ⟶ E₁.total) (h : χ ≫ E₁.proj = E₀.proj) :
    (Family.Hom.ofTotalMap χ h).totalMap = χ :=
  SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun t => by
    have ht : (χ.app d t).1 = t.1 := congrArg (fun ψ : E₀.total ⟶ K => ψ.app d t) h
    exact E₁.mk_transport ht (χ.app d t).2

/-- **A map of coCartesian families is a coCartesian family over the cylinder.** -/
theorem exists_family_of_hom (hE₀ : IsCoCartesianFamily E₀) (hE₁ : IsCoCartesianFamily E₁)
    (χ : Family.Hom E₀ E₁)
    (hχ : ∀ a, IsCoCartesianEdge E₀.proj a → IsCoCartesianEdge E₁.proj (χ.totalMap.app _ a)) :
    ∃ (E : Family (K ⊗ Δ[1] : SSet.{u})) (h₀ : E.pull ι₀ = E₀) (h₁ : E.pull ι₁ = E₁)
      (π : E.total ⟶ E₁.total),
      IsCoCartesianFamily E ∧ π ≫ E₁.proj = E.proj ≫ fst _ _ ∧
        (∀ a, IsCoCartesianEdge E.proj a → IsCoCartesianEdge E₁.proj (π.app _ a)) ∧
        E.pullMap ι₀ ≫ π = eqToHom (congrArg Family.total h₀) ≫ χ.totalMap ∧
        E.pullMap ι₁ ≫ π = eqToHom (congrArg Family.total h₁) := by
  let τ : (K ⊗ Δ[1] : SSet.{u}) ⟶ Δ[1] := snd _ _
  let z := (zeroPart τ).ι
  let F : Family (zeroPart τ : SSet.{u}) := E₀.pull (z ≫ fst _ _)
  let G : Family (K ⊗ Δ[1] : SSet.{u}) := E₁.pull (fst _ _)
  let φ : Family.Hom F (G.pull z) :=
    { app := fun b v => χ.app _ v
      app_act := fun θ _ v => χ.app_act θ _ v }
  have hF : IsCoCartesianFamily F := hE₀.pull _
  have hG : IsCoCartesianFamily G := hE₁.pull _
  have hφ : ∀ a, IsCoCartesianEdge F.proj a →
      IsCoCartesianEdge (G.pull z).proj (φ.totalMap.app _ a) := fun a ha =>
    (isCoCartesianEdge_app_iff_of_isPullback hE₁ (isPullback_pullMap E₁ (z ≫ fst _ _)) _).1
      (hχ _ ((isCoCartesianEdge_app_iff_of_isPullback hE₀ (isPullback_pullMap E₀ _) a).2 ha))
  -- the ends of the cylinder
  have hz : Subcomplex.range (ι₀ : K ⟶ K ⊗ Δ[1]) ≤ zeroPart τ := by
    rintro d _ ⟨b, rfl⟩ i
    rfl
  let c₀ : K ⟶ (zeroPart τ : SSet.{u}) := Subcomplex.lift ι₀ hz
  let φ₀ : Family.Iso E₀ ((cylinder φ).pull ι₀) := ((cylinderZeroIso φ).pull c₀).symm
  have hne : ∀ {d : SimplexCategoryᵒᵖ} (b : K.obj d),
      stdSimplex.asOrderHom (τ.app d ((ι₁ : K ⟶ K ⊗ Δ[1]).app d b)) 0 ≠ 0 :=
    fun b h => Fin.zero_ne_one (show (0 : Fin 2) = 1 from h.symm)
  let φ₁' : Family.Iso ((cylinder φ).pull ι₁) E₁ :=
    { equiv := fun {d} b => Equiv.ofBijective
        ((cylinderToTarget φ).app ((ι₁ : K ⟶ K ⊗ Δ[1]).app d b))
        (cylinderTargetBijective φ _ (hne b))
      equiv_act := fun θ h v => (cylinderToTarget φ).app_act θ
        ((NatTrans.naturality_apply (ι₁ : K ⟶ K ⊗ Δ[1]) θ _).symm.trans (congrArg _ h)) v }
  obtain ⟨E, ψ, h₀, h₁, e₀, e₁⟩ := exists_pull_ends_eq (cylinder φ) E₀ E₁ φ₀ φ₁'.symm
  let σ := (cylinderToTarget φ).totalMap ≫ E₁.pullMap (fst K Δ[1])
  refine ⟨E, h₀, h₁, ψ.totalMap ≫ σ, (isCoCartesianFamily_cylinder hF hG hφ).of_iso ψ, ?_,
    fun a ha => ?_, ?_, ?_⟩
  · exact rfl
  · have : IsPullback ψ.totalMap E.proj (cylinder φ).proj (𝟙 _) :=
      have : IsIso ψ.totalMap := inferInstanceAs (IsIso ψ.totalIso.hom)
      IsPullback.of_horiz_isIso ⟨(ψ.totalMap_proj).trans (Category.comp_id _).symm⟩
    refine (isCoCartesianEdge_app_iff_of_isPullback hE₁ (isPullback_pullMap E₁ _) _).2 ?_
    exact isCoCartesianEdge_cylinderToTarget hF hG hφ
      ((isCoCartesianEdge_app_iff_of_isPullback (isCoCartesianFamily_cylinder hF hG hφ) this a).2 ha)
  · rw [reassoc_of% e₀]
    refine congrArg (eqToHom (congrArg Family.total h₀) ≫ ·) ?_
    exact SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun t => rfl
  · rw [reassoc_of% e₁]
    refine (congrArg (eqToHom (congrArg Family.total h₁) ≫ ·) ?_).trans (Category.comp_id _)
    exact SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun t =>
      congrArg (Sigma.mk t.1) ((φ₁'.equiv t.1).apply_symm_apply t.2)

end InfinityCat.Straightening
