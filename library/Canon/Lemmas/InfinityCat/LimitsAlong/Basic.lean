import Canon.Lemmas.InfinityCat.CartesianHomotopy
import Canon.Lemmas.InfinityCat.FullSubfamily
import Canon.Lemmas.FurtherNotions.ModuleTensor.InvertingSections

/-!
# Limits along a Cartesian fibration

Let `t : T ⟶ S` be a Cartesian fibration and `p : E ⟶ T` a coCartesian fibration, a diagram of
infinity-categories on `T`.  The coCartesian sections of `p` over the fibres of `t`, the limits of
this diagram over the fibres, form a coCartesian fibration over `S`.  It is the right Kan extension
of the diagram along `t`.

See more: Lurie, *Higher topos theory*, Corollaries 3.2.2.13 and 3.3.3.2.

## Main definitions and results

* `InfinityCat.limitsAlong t p`, with its projection `InfinityCat.limitsAlong.proj`.
* `InfinityCat.limitsAlong.isCoCartesianFibration_proj`
* `InfinityCat.limitsAlong.isCoCartesianEdge_eval`: coCartesian edges have coCartesian values.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

open SatakeTheory FurtherNotions FurtherNotions.SectionsAlong FurtherNotions.InvertingSections

variable {S T E : SSet.{u}} (t : T ⟶ S) (p : E ⟶ T)

/-- The sections over the fibres of `t` that send all edges to coCartesian ones. -/
def limitsAlong.vertices : Set ((sectionFamily t p) _⦋0⦌) :=
  {σ | ∀ (y : T _⦋1⦌)
    (h : t.app _ y = (SectionFamily.proj t p).app _ ((sectionFamily t p).σ 0 σ)),
      IsCoCartesianEdge p (SectionFamily.eval ((sectionFamily t p).σ 0 σ) y h)}

/-- The family over `S` of the coCartesian sections of `p` over the fibres of `t`. -/
abbrev limitsAlong : (sectionFamily t p).Subcomplex :=
  fullSubcomplex _ (limitsAlong.vertices t p)

namespace limitsAlong

/-- The projection of the family of coCartesian sections. -/
abbrev proj : (limitsAlong t p : SSet.{u}) ⟶ S :=
  (limitsAlong t p).ι ≫ SectionFamily.proj t p

variable {t p} [Quasicategory S] [Quasicategory T]

omit [Quasicategory S] [Quasicategory T] in
/-- When a value of a map to the family of sections is coCartesian. -/
theorem isCoCartesianEdge_valueMap_iff {K : SSet.{u}} {f : K ⟶ sectionFamily t p} {b : K ⟶ T}
    (hV : f ≫ SectionFamily.proj t p = b ≫ t) {z : K _⦋1⦌} {x : (sectionFamily t p) _⦋1⦌}
    {y : T _⦋1⦌} (hx : f.app _ z = x) (hy : b.app _ z = y) (h) :
    IsCoCartesianEdge p ((SectionFamily.valueMap f b hV).app _ z) ↔
      IsCoCartesianEdge p (SectionFamily.eval x y h) := by
  subst hx hy
  rfl

/-- CoCartesian sections go to coCartesian sections. -/
theorem isPushforwardClosed_vertices (ht : IsCartesianFibration t) (hp : IsCoCartesianFibration p) :
    IsPushforwardClosed (SectionFamily.proj t p) (vertices t p) := by
  intro e he hs y hy
  let o : (Δ[1] : SSet.{u}) _⦋1⦌ := SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u}))
  let c : (Δ[1] ⊗ Δ[1] : SSet.{u}) ⟶ sectionFamily t p := snd _ _ ≫ SSet.yonedaEquiv.symm e
  have h₀ : (ι₀ ≫ c).app _ o = (sectionFamily t p).σ 0 ((sectionFamily t p).δ 1 e) := by
    rw [ι₀_snd_assoc, const_comp, yonedaEquiv_symm_app_zero]
    exact const_app_one _ _
  have h₁ : (ι₁ ≫ c).app _ o = (sectionFamily t p).σ 0 ((sectionFamily t p).δ 0 e) := by
    rw [ι₁_snd_assoc, const_comp, yonedaEquiv_symm_app_one]
    exact const_app_one _ _
  obtain ⟨b, hb, hb₁, hbe⟩ := exists_cartesian_transport
    (isCoCartesianFibration_op_of_isCartesianFibration ht) (SSet.yonedaEquiv.symm y)
    (c ≫ SectionFamily.proj t p) (SSet.yonedaEquiv.injective (by
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, hy, ← h₁]
      rfl))
  have hV {z : (Δ[1] ⊗ Δ[1] : SSet.{u}) _⦋1⦌} := SectionFamily.app_eq_of_comp_eq hb.symm z
  have hy' : b.app _ (ι₁.app _ o) = y := (congrArg (fun φ => φ.app _ o) hb₁).trans
    (SSet.yonedaEquiv.apply_symm_apply y)
  refine (isCoCartesianEdge_valueMap_iff hb.symm h₁ hy' hy).1
    (isCoCartesianEdge_app_end hp.1 (SectionFamily.valueMap c b hb.symm) o
      ((isCoCartesianEdge_valueMap_iff hb.symm h₀ rfl (hV.trans (congrArg _ h₀))).2 (hs _ _))
      fun k => ?_)
  have hk : c.app _ (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]))) = e :=
    SSet.yonedaEquiv.apply_symm_apply e
  exact (isCoCartesianEdge_valueMap_iff hb.symm hk rfl (hV.trans (congrArg _ hk))).2
    (isTransport_of_isCoCartesianEdge ht hp he _ _ (hbe k))

/-- **The limits along a Cartesian fibration form a coCartesian fibration.** -/
theorem isCoCartesianFibration_proj (ht : IsCartesianFibration t) (hp : IsCoCartesianFibration p) :
    IsCoCartesianFibration (proj t p) :=
  isCoCartesianFibration_fullSubfamily (SectionsAlong.isCoCartesianFibration_proj ht hp)
    (isPushforwardClosed_vertices ht hp)

/-- **CoCartesian edges of the family have coCartesian values at all edges of `T`.** -/
theorem isCoCartesianEdge_eval (ht : IsCartesianFibration t) (hp : IsCoCartesianFibration p)
    {e : (limitsAlong t p : SSet.{u}) _⦋1⦌} (he : IsCoCartesianEdge (proj t p) e) (y : T _⦋1⦌)
    (h : t.app _ y = (SectionFamily.proj t p).app _ e.1) :
    IsCoCartesianEdge p (SectionFamily.eval e.1 y h) := by
  have hte := isTransport_of_isCoCartesianEdge ht hp (isCoCartesianEdge_of_fullSubfamily
    (SectionsAlong.isCoCartesianFibration_proj ht hp) (isPushforwardClosed_vertices ht hp) he)
  obtain ⟨w, hw₀, hw, hwc⟩ := ht.2 (T.δ 0 y) (t.app _ y) (δ_naturality_apply t 0 y).symm
  have hσ (i : Fin 3) (hi : S.δ i.rev (S.σ 0 (t.app _ y)) = t.app _ y) :
      S.op.δ i (opObjEquiv.symm (S.σ 0 (t.app _ y))) = opObjEquiv.symm (t.app _ y) :=
    (op_δ S i _).trans (congrArg opObjEquiv.symm hi)
  obtain ⟨τ', hτ₀, hτ₁, hτ⟩ := hwc.exists_two_simplex (opObjEquiv.symm y)
    ((op_δ T 1 _).trans ((congrArg opObjEquiv.symm hw₀.symm).trans (op_δ T 1 _).symm))
    (opObjEquiv.symm (S.σ 0 (t.app _ y)))
    ((hσ 2 (δ_comp_σ_self_apply 0 _)).trans (congrArg opObjEquiv.symm hw.symm))
    (hσ 1 (δ_comp_σ_succ_apply 0 _))
  obtain ⟨τ, rfl⟩ := opObjEquiv.symm.surjective τ'
  have h₀ : T.δ 0 τ = w := opObjEquiv.symm.injective ((op_δ T 2 _).symm.trans hτ₀)
  have h₁ : T.δ 1 τ = y := opObjEquiv.symm.injective ((op_δ T 1 _).symm.trans hτ₁)
  have hτ' : t.app _ τ = (SectionFamily.proj t p).app _ ((sectionFamily t p).σ 0 e.1) :=
    (opObjEquiv.symm.injective hτ).trans ((congrArg (S.σ 0) h).trans
      (σ_naturality_apply (SectionFamily.proj t p) 0 e.1).symm)
  have hf (i : Fin 3) {x : (sectionFamily t p) _⦋1⦌} {v : T _⦋1⦌}
      (hx : (sectionFamily t p).δ i ((sectionFamily t p).σ 0 e.1) = x) (hv : T.δ i τ = v) :
      ∃ h', E.δ i (SectionFamily.eval _ τ hτ') = SectionFamily.eval x v h' := by
    subst hx hv
    exact ⟨(δ_naturality_apply t i τ).trans ((congrArg (S.δ i) hτ').trans
      (δ_naturality_apply (SectionFamily.proj t p) i _).symm),
      SectionFamily.map_eval _ (SimplexCategory.δ i).op τ hτ' _⟩
  obtain ⟨h', e₁⟩ := hf 1 (δ_comp_σ_succ_apply 0 _) h₁
  obtain ⟨h₂', e₂⟩ := hf 2 (δ_comp_σ_of_gt_apply (i := 1) (j := 0) (by decide) e.1) rfl
  obtain ⟨h₀', e₀⟩ := hf 0 (δ_comp_σ_self_apply 0 _) h₀
  rw [← e₁]
  exact IsCoCartesianEdge.long_of_triangle hp.1 _ (e₂ ▸ (vertex_mem_fullSubcomplex_iff _).1
    ((limitsAlong t p : SSet.{u}).δ 1 e).2 _ _) (e₀ ▸ hte w _ hwc)

end limitsAlong

end InfinityCat
