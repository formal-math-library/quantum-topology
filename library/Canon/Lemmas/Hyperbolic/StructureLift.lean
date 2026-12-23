/-
Lifts of loops of a complete hyperbolic manifold to hyperbolic space.
-/
import Canon.Lemmas.Hyperbolic.FibreLift
import Canon.Lemmas.Hyperbolic.PuncturedPlaneTorus

/-!
# Lifts of loops to hyperbolic space

Loops of an orbit space `H³/Γ` lift to `H³`; for a group of orientation preserving isometries the
inverse deck transformations at the ends of the lifts form an injective homomorphism to
`PSL(2, ℂ)` with image `Γ`.

* `Hyperbolic.CompleteStructure.exists_loop_lift`, `Hyperbolic.CompleteStructure.monodromy_loop`.
* `Hyperbolic.CompleteStructure.exists_loopHom`, `eq_of_loop_lift`, `injective_of_loop_lift`,
  `exists_loop_of_mem`.
* `Hyperbolic.glideStructure`: the orbit space of a glide reflection.
* `Hyperbolic.fibreLoop`: the unit circle in the fibre of the cusp over the punctured plane.
-/

noncomputable section

namespace Hyperbolic.CompleteStructure

variable {X : Type*} [TopologicalSpace X] (S : CompleteStructure X) {x : X} {q₀ : UpperHalfSpace}

/-- Every loop lifts from every point over its base point. -/
theorem exists_loop_lift (hq : S.proj q₀ = x) (γ : Path x x) :
    ∃ L : C(unitInterval, UpperHalfSpace), L 0 = q₀ ∧ ∀ t, S.proj (L t) = γ t := by
  have hc := S.proj_isQuotientCoveringMap.isCoveringMap
  have h0 : γ.toContinuousMap 0 = S.proj q₀ := γ.source.trans hq.symm
  exact ⟨hc.liftPath γ.toContinuousMap q₀ h0, hc.liftPath_zero _ q₀ h0,
    fun t => congrFun (hc.liftPath_lifts γ.toContinuousMap q₀ h0) t⟩

/-- The end of a lift of a loop is the monodromy of its class. -/
theorem monodromy_loop (hq : S.proj q₀ = x) (γ : Path x x) (L : C(unitInterval, UpperHalfSpace))
    (h0 : L 0 = q₀) (hL : ∀ t, S.proj (L t) = γ t) :
    (S.proj_isQuotientCoveringMap.isCoveringMap.monodromy
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) ⟨q₀, hq⟩).1 = L 1 := by
  have h1 : S.proj (L 1) = x := by rw [hL, γ.target]
  refine congrArg Subtype.val ((S.proj_isQuotientCoveringMap.isCoveringMap.monodromy_eq_of_map_eq
    (ey := ⟨L 1, h1⟩)
    (Path.Homotopic.Quotient.mk (⟨L, h0, rfl⟩ : Path q₀ (L 1))) ?_))
  exact congrArg Path.Homotopic.Quotient.mk (Path.ext (funext hL))

/-- The inverse deck transformations at the ends of the lifts form a homomorphism to the group of
the structure. -/
theorem exists_deckHom (hq : S.proj q₀ = x) :
    ∃ h : FundamentalGroup X x →* S.Γ, ∀ γ : Path x x,
      ∀ L : C(unitInterval, UpperHalfSpace), L 0 = q₀ → (∀ t, S.proj (L t) = γ t) →
        L 1 = ((h (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) :
          UpperHalfSpace ≃ᵢ UpperHalfSpace))⁻¹ q₀ := by
  have hp := S.proj_isQuotientCoveringMap
  let e : S.proj ⁻¹' {x} := ⟨q₀, hq⟩
  refine ⟨((MulEquiv.inv' S.Γ).symm.toMonoidHom).comp (hp.fundamentalGroupToMulOpposite e),
    fun γ L h0 hL => ?_⟩
  rw [← S.monodromy_loop hq γ L h0 hL]
  set c := FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)
  have h1 := hp.unop_fundamentalGroupToMulOpposite_smul (e := e) (γ := c)
  show _ = ((((MulOpposite.unop (hp.fundamentalGroupToMulOpposite e c))⁻¹ : S.Γ) :
    UpperHalfSpace ≃ᵢ UpperHalfSpace))⁻¹ q₀
  rw [InvMemClass.coe_inv, inv_inv]
  exact h1.symm

/-- With an orientation preserving group the inverse deck transformations of the lifts form a
homomorphism to `PSL(2, ℂ)`. -/
theorem exists_loopHom (hS : S.Γ ≤ orientationPreserving) (hq : S.proj q₀ = x) :
    ∃ r : FundamentalGroup X x →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ,
      ∀ γ : Path x x,
        pslIsometry (r (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))) ∈ S.Γ ∧
        ∀ L : C(unitInterval, UpperHalfSpace), L 0 = q₀ → (∀ t, S.proj (L t) = γ t) →
          L 1 = (pslIsometry (r (FundamentalGroup.fromPath
            (Path.Homotopic.Quotient.mk γ))))⁻¹ q₀ := by
  obtain ⟨h, hh⟩ := S.exists_deckHom hq
  refine ⟨(pslOfMem hS).comp h, fun γ => ⟨?_, fun L h0 hL => ?_⟩⟩
  · rw [MonoidHom.comp_apply, pslIsometry_pslOfMem]
    exact SetLike.coe_mem _
  · rw [MonoidHom.comp_apply, pslIsometry_pslOfMem]
    exact hh γ L h0 hL

/-- Moving the point over the base point by an element of the group conjugates the
homomorphism. -/
theorem conj_loop_lift
    {r : FundamentalGroup X x →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ}
    (h : ∀ γ : Path x x,
      pslIsometry (r (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))) ∈ S.Γ ∧
      ∀ L : C(unitInterval, UpperHalfSpace), L 0 = q₀ → (∀ t, S.proj (L t) = γ t) →
        L 1 = (pslIsometry (r (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))))⁻¹ q₀)
    {A : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ} (hA : pslIsometry A ∈ S.Γ)
    (γ : Path x x) :
    pslIsometry (((MulAut.conj A).toMonoidHom.comp r)
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))) ∈ S.Γ ∧
      ∀ L : C(unitInterval, UpperHalfSpace), L 0 = pslIsometry A q₀ →
        (∀ t, S.proj (L t) = γ t) →
          L 1 = (pslIsometry (((MulAut.conj A).toMonoidHom.comp r)
            (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))))⁻¹
              (pslIsometry A q₀) := by
  rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, map_mul, map_mul, map_inv]
  refine ⟨S.Γ.mul_mem (S.Γ.mul_mem hA (h γ).1) (S.Γ.inv_mem hA), fun L h0 hL => ?_⟩
  set a := pslIsometry A
  have h1 := (h γ).2 ((⟨⇑(a⁻¹ : UpperHalfSpace ≃ᵢ UpperHalfSpace), a.symm.continuous⟩ :
      C(UpperHalfSpace, UpperHalfSpace)).comp L)
    (show a⁻¹ (L 0) = q₀ by rw [h0, IsometryEquiv.inv_apply_self]) fun t => by
      show S.proj (a⁻¹ (L t)) = _
      rw [S.proj_apply_of_mem (S.Γ.inv_mem hA), hL t]
  have h2 : a⁻¹ (L 1) = (pslIsometry (r (FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk γ))))⁻¹ q₀ := h1
  simp only [mul_inv_rev, inv_inv, IsometryEquiv.mul_apply, IsometryEquiv.inv_apply_self]
  rw [← h2, IsometryEquiv.apply_inv_self]

/-- Two homomorphisms given by the ends of the lifts from one point agree. -/
theorem eq_of_loop_lift (hq : S.proj q₀ = x)
    {r r' : FundamentalGroup X x →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ}
    (h : ∀ γ : Path x x,
      pslIsometry (r (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))) ∈ S.Γ ∧
      ∀ L : C(unitInterval, UpperHalfSpace), L 0 = q₀ → (∀ t, S.proj (L t) = γ t) →
        L 1 = (pslIsometry (r (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))))⁻¹ q₀)
    (h' : ∀ γ : Path x x,
      pslIsometry (r' (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))) ∈ S.Γ ∧
      ∀ L : C(unitInterval, UpperHalfSpace), L 0 = q₀ → (∀ t, S.proj (L t) = γ t) →
        L 1 = (pslIsometry (r' (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))))⁻¹ q₀) :
    r = r' := by
  refine MonoidHom.ext fun g => ?_
  induction g using Quotient.inductionOn with
  | h γ =>
    obtain ⟨L, h0, hL⟩ := S.exists_loop_lift hq γ
    refine pslIsometry_injective_of_moebius ?_
    set a := pslIsometry (r (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)))
    set b := pslIsometry (r' (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)))
    have e : a⁻¹ q₀ = b⁻¹ q₀ := ((h γ).2 L h0 hL).symm.trans ((h' γ).2 L h0 hL)
    have hfix : (b * a⁻¹) q₀ = q₀ := by
      rw [IsometryEquiv.mul_apply, e, IsometryEquiv.apply_inv_self]
    exact (mul_inv_eq_one.1 (S.free _ (S.Γ.mul_mem (h' γ).1 (S.Γ.inv_mem (h γ).1)) q₀ hfix)).symm

/-- Such a homomorphism is injective. -/
theorem injective_of_loop_lift (hq : S.proj q₀ = x)
    {r : FundamentalGroup X x →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ}
    (h : ∀ γ : Path x x,
      pslIsometry (r (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))) ∈ S.Γ ∧
      ∀ L : C(unitInterval, UpperHalfSpace), L 0 = q₀ → (∀ t, S.proj (L t) = γ t) →
        L 1 = (pslIsometry (r (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))))⁻¹ q₀) :
    Function.Injective r := by
  refine (injective_iff_map_eq_one r).2 fun g hg => ?_
  induction g using Quotient.inductionOn with
  | h γ =>
    obtain ⟨L, h0, hL⟩ := S.exists_loop_lift hq γ
    have h1 := (h γ).2 L h0 hL
    have hg' : pslIsometry (r (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))) = 1 :=
      (congrArg pslIsometry hg).trans (map_one pslIsometry)
    rw [hg', inv_one] at h1
    refine S.proj_isQuotientCoveringMap.fundamentalGroupToMulOpposite_injective ⟨q₀, hq⟩
      (Eq.trans ?_ (map_one _).symm)
    refine (IsQuotientCoveringMap.fundamentalGroupToMulOpposite_eq_one_iff _).2 ?_
    exact Subtype.ext ((S.monodromy_loop hq γ L h0 hL).trans h1)

/-- Every covering isometry is at the end of the lift of some loop. -/
theorem exists_loop_of_mem (hq : S.proj q₀ = x) {g : UpperHalfSpace ≃ᵢ UpperHalfSpace}
    (hg : g ∈ S.Γ) :
    ∃ (γ : Path x x) (L : C(unitInterval, UpperHalfSpace)),
      L 0 = q₀ ∧ (∀ t, S.proj (L t) = γ t) ∧ L 1 = g⁻¹ q₀ := by
  have : PathConnectedSpace UpperHalfSpace := inferInstance
  let p := PathConnectedSpace.somePath q₀ (g⁻¹ q₀)
  have hend : S.proj (g⁻¹ q₀) = x := (S.proj_apply_of_mem (S.Γ.inv_mem hg) q₀).trans hq
  exact ⟨(p.map S.proj_isQuotientCoveringMap.isCoveringMap.continuous).cast hq.symm hend.symm,
    p.toContinuousMap, p.source, fun t => rfl, p.target⟩

end Hyperbolic.CompleteStructure

namespace Hyperbolic

/-- The orbit space of the glide reflection, with the structure it is given by. -/
def glideStructure :
    CompleteStructure (MulAction.orbitRel.Quotient (Subgroup.zpowers glide) UpperHalfSpace) where
  Γ := Subgroup.zpowers glide
  free := eq_one_of_mem_zpowers_glide_of_fixed
  properlyDiscontinuous := finite_zpowers_glide_closedBall_inter
  homeomorph := Homeomorph.refl _

/-- The unit circle in the fibre of the cusp over the punctured plane. -/
def fibreLoop : Path (fibreInclusion (Homeomorph.refl punctured) puncturedBase)
    (fibreInclusion (Homeomorph.refl punctured) puncturedBase) :=
  puncturedLoop.map (fibreInclusion (Homeomorph.refl punctured)).continuous

end Hyperbolic

end
