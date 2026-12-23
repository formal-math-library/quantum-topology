/-
Mostow rigidity for compact quotients of the upper half-space.
-/
import Canon.AlgebraicTopology.FundamentalGroupoid.Realized
import Canon.Lemmas.Hyperbolic.Rigidity.DeckIsometries
import Canon.Lemmas.Hyperbolic.Rigidity.ModelRigidity

/-!
# Compact quotients of hyperbolic space with isomorphic fundamental groups

* `Hyperbolic.HalfSpaceModel.exists_homeomorph_isRealizedBy_of_conj`: an isometry of hyperbolic
  space that conjugates the deck actions descends to a homeomorphism realising the isomorphism.
* `Hyperbolic.HalfSpaceModel.exists_homeomorph_isRealizedBy`: an isomorphism of the fundamental
  groups of two compact quotients of hyperbolic space of dimension at least three is realised by a
  homeomorphism that an isometry of hyperbolic space covers.
-/

open Function Set Topology

noncomputable section

namespace Hyperbolic.HalfSpaceModel

variable {n : ℕ}

/-- The upper half-space is locally path connected. -/
instance instLocallyPathConnectedSpaceHalfSpace : LocallyPathConnectedSpace (HalfSpaceModel n) :=
  isOpenEmbedding_val.locallyPathConnectedSpace

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N] [T1Space M] [T1Space N]
  [CompactSpace M] [CompactSpace N] {p : HalfSpaceModel n → M} {q : HalfSpaceModel n → N}

omit [T1Space M] [T1Space N] [CompactSpace M] [CompactSpace N] in
/-- The lift of a map moves the end of a lifted path to the end of the lifted image. -/
theorem monodromy_map_lift (hp : IsCoveringMap p) (hq : IsCoveringMap q) {f : C(M, N)}
    {G : C(HalfSpaceModel n, HalfSpaceModel n)} (hG : ∀ z, f (p z) = q (G z)) {x x' : M}
    (α : Path x x') (e : p ⁻¹' {x}) :
    (hq.monodromy (.mk (α.map f.continuous))
      ⟨G e, (hG e).symm.trans (congrArg f e.2)⟩ : HalfSpaceModel n) =
        G (hp.monodromy (.mk α) e) := by
  have h0 : α.toContinuousMap 0 = p e := α.source.trans e.2.symm
  have h0' : (α.map f.continuous).toContinuousMap 0 = q (G e) :=
    ((congrArg f h0).trans (hG e))
  have h : G.comp (hp.liftPath α e h0) =
      hq.liftPath (α.map f.continuous).toContinuousMap (G e) h0' := by
    rw [hq.eq_liftPath_iff']
    refine ⟨?_, congrArg G (hp.liftPath_zero α e h0)⟩
    funext t
    exact (hG _).symm.trans (congrArg f (congrFun (hp.liftPath_lifts α e h0) t))
  exact (congrArg (fun Γ : C(unitInterval, HalfSpaceModel n) => Γ 1) h).symm

omit [T1Space M] [T1Space N] [CompactSpace M] [CompactSpace N] in
/-- An isometry of hyperbolic space that carries the deck action of one quotient to that of another
along an isomorphism of their fundamental groups covers a homeomorphism realising the
isomorphism. -/
theorem exists_homeomorph_isRealizedBy_of_conj (hp : IsCoveringMap p) (hps : Surjective p)
    (hq : IsCoveringMap q) (hqs : Surjective q) {x : M} {y : N}
    (φ : FundamentalGroup M x ≃* FundamentalGroup N y)
    {r : FundamentalGroup M x →* (HalfSpaceModel n ≃ᵢ HalfSpaceModel n)}
    {s : FundamentalGroup N y →* (HalfSpaceModel n ≃ᵢ HalfSpaceModel n)}
    (hrp : ∀ α z, p (r α z) = p z) (hrtrans : ∀ z z', p z = p z' → ∃ α, r α z = z')
    (hsq : ∀ β z, q (s β z) = q z) (hstrans : ∀ z z', q z = q z' → ∃ β, s β z = z')
    {x₀ y₀ : HalfSpaceModel n} (hx₀ : p x₀ = x) (hy₀ : q y₀ = y)
    (hre : ∀ α, r α x₀ = (hp.monodromy (α⁻¹ : FundamentalGroup M x) ⟨x₀, hx₀⟩ : HalfSpaceModel n))
    (hse : ∀ β, s β y₀ = (hq.monodromy (β⁻¹ : FundamentalGroup N y) ⟨y₀, hy₀⟩ : HalfSpaceModel n))
    {Φ : HalfSpaceModel n ≃ᵢ HalfSpaceModel n}
    (hΦ' : ∀ α z, Φ (r α z) = s (φ α) (Φ z)) :
    ∃ f : M ≃ₜ N, (∀ z, f (p z) = q (Φ z)) ∧
      FundamentalGroup.IsRealizedBy φ.toMonoidHom ⟨f, f.continuous⟩ := by
  have hfib : ∀ z z', p z = p z' → q (Φ z) = q (Φ z') := fun z z' h => by
    obtain ⟨α, rfl⟩ := hrtrans z z' h
    rw [hΦ', hsq]
  have hfib' : ∀ w w', q w = q w' → p (Φ.symm w) = p (Φ.symm w') := fun w w' h => by
    obtain ⟨β, rfl⟩ := hstrans w w' h
    rw [← Φ.apply_symm_apply w, ← φ.apply_symm_apply β, ← hΦ']
    simp only [IsometryEquiv.symm_apply_apply, hrp]
  have hf : ∀ z, q (Φ (surjInv hps (p z))) = q (Φ z) := fun z => hfib _ _ (surjInv_eq hps _)
  have hf' : ∀ w, p (Φ.symm (surjInv hqs (q w))) = p (Φ.symm w) :=
    fun w => hfib' _ _ (surjInv_eq hqs _)
  let f : M ≃ₜ N :=
    { toFun := fun a => q (Φ (surjInv hps a))
      invFun := fun b => p (Φ.symm (surjInv hqs b))
      left_inv := fun a => by
        show p (Φ.symm (surjInv hqs (q (Φ (surjInv hps a))))) = a
        rw [hf', Φ.symm_apply_apply, surjInv_eq hps]
      right_inv := fun b => by
        show q (Φ (surjInv hps (p (Φ.symm (surjInv hqs b))))) = b
        rw [hf, Φ.apply_symm_apply, surjInv_eq hqs]
      continuous_toFun := (hp.isOpenMap.isQuotientMap hp.continuous hps).continuous_iff.2
        ((hq.continuous.comp Φ.continuous).congr fun z => (hf z).symm)
      continuous_invFun := (hq.isOpenMap.isQuotientMap hq.continuous hqs).continuous_iff.2
        ((hp.continuous.comp Φ.symm.continuous).congr fun w => (hf' w).symm) }
  refine ⟨f, hf, ?_⟩
  have hfx : f x = q (Φ x₀) := (congrArg f hx₀.symm).trans (hf x₀)
  have δ : Path (Φ x₀) y₀ := PathConnectedSpace.somePath _ _
  refine ⟨(δ.map hq.continuous).cast hfx hy₀.symm, fun α => ?_⟩
  refine hq.eq_of_monodromy_eq ⟨y₀, hy₀⟩ (Subtype.ext ?_)
  set a : FundamentalGroup M x := .mk α with ha
  have hγ : hq.monodromy (.mk ((δ.map hq.continuous).cast hfx hy₀.symm)) ⟨Φ x₀, hfx.symm⟩ =
      ⟨y₀, hy₀⟩ := hq.monodromy_eq_of_map_eq (ey := ⟨y₀, hy₀⟩) (.mk δ) rfl
  have hγ' : hq.monodromy (.mk ((δ.map hq.continuous).cast hfx hy₀.symm).symm) ⟨y₀, hy₀⟩ =
      ⟨Φ x₀, hfx.symm⟩ := hq.monodromy_eq_of_map_eq (ey := ⟨Φ x₀, hfx.symm⟩) (.mk δ.symm) rfl
  have hmid : (hq.monodromy (.mk (α.map f.continuous)) ⟨Φ x₀, hfx.symm⟩ : HalfSpaceModel n) =
      s (φ a⁻¹) (Φ x₀) := by
    refine (monodromy_map_lift hp hq (f := ⟨f, f.continuous⟩) (G := ⟨Φ, Φ.continuous⟩) hf α
      ⟨x₀, hx₀⟩).trans ?_
    show Φ _ = _
    rw [← hΦ', show (r a⁻¹) x₀ = _ from hre a⁻¹, inv_inv]
  rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans,
    hq.monodromy_trans_apply, hq.monodromy_trans_apply]
  erw [hγ', show hq.monodromy (Path.Homotopic.Quotient.mk (α.map f.continuous))
      ⟨Φ x₀, hfx.symm⟩ = ⟨s (φ a⁻¹) (Φ x₀), (hsq _ _).trans hfx.symm⟩ from Subtype.ext hmid,
    hq.monodromy_deck (hsq (φ a⁻¹)) _ ⟨Φ x₀, hfx.symm⟩, hγ]
  show (hq.monodromy (φ a) ⟨y₀, hy₀⟩ : HalfSpaceModel n) = s (φ a⁻¹) y₀
  rw [map_inv, show (s (φ a)⁻¹) y₀ = _ from hse (φ a)⁻¹, inv_inv]


/-- **Mostow rigidity**, topological form: an isomorphism of the fundamental groups of two compact
quotients of hyperbolic space of dimension at least three by deck isometries is realised by a
homeomorphism covered by an isometry of hyperbolic space. -/
theorem exists_homeomorph_isRealizedBy (hn : 2 ≤ n)
    (hp : IsCoveringMap p) (hps : Surjective p)
    (hpd : ∀ a b, p a = p b → ∃ T : HalfSpaceModel n ≃ᵢ HalfSpaceModel n,
      T a = b ∧ ∀ z, p (T z) = p z)
    (hq : IsCoveringMap q) (hqs : Surjective q)
    (hqd : ∀ a b, q a = q b → ∃ T : HalfSpaceModel n ≃ᵢ HalfSpaceModel n,
      T a = b ∧ ∀ z, q (T z) = q z)
    {x : M} {y : N} (φ : FundamentalGroup M x ≃* FundamentalGroup N y) :
    ∃ (Φ : HalfSpaceModel n ≃ᵢ HalfSpaceModel n) (f : M ≃ₜ N), (∀ z, f (p z) = q (Φ z)) ∧
      FundamentalGroup.IsRealizedBy φ.toMonoidHom ⟨f, f.continuous⟩ := by
  obtain ⟨x₀, hx₀⟩ := hps x
  obtain ⟨y₀, hy₀⟩ := hqs y
  obtain ⟨r, hrp, hrfree, hrtrans, hre⟩ := hp.exists_deckHom hpd ⟨x₀, hx₀⟩
  obtain ⟨s, hsq, hsfree, hstrans, hse⟩ := hq.exists_deckHom hqd ⟨y₀, hy₀⟩
  obtain ⟨R, hR⟩ := hp.exists_lift_dist_le hps x₀
  obtain ⟨R', hR'⟩ := hq.exists_lift_dist_le hqs y₀
  obtain ⟨Φ, hΦ⟩ := exists_conj_isometry hn r (s.comp φ.toMonoidHom) x₀ y₀ hrfree
    ⟨R, fun z => by
      obtain ⟨z', hz', hd⟩ := hR z
      obtain ⟨α, hα⟩ := hrtrans z' z hz'
      exact ⟨α, by rw [← hα, IsometryEquiv.dist_eq]; exact hd⟩⟩
    (fun R => ((hp.finite_fiber_inter_closedBall x x₀ R).preimage
      (f := fun α => r α x₀) (fun α _ β _ h => by
        replace h : r α x₀ = r β x₀ := h
        refine (inv_mul_eq_one.1 (hrfree (β⁻¹ * α) x₀ ?_)).symm
        rw [map_mul, map_inv, IsometryEquiv.mul_apply, h, IsometryEquiv.inv_apply_self])).subset
          fun α hα => ⟨(hrp α x₀).trans hx₀, hα⟩)
    ⟨R', fun z => by
      obtain ⟨z', hz', hd⟩ := hR' z
      obtain ⟨β, hβ⟩ := hstrans z' z hz'
      refine ⟨φ.symm β, ?_⟩
      simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, φ.apply_symm_apply]
      rwa [← hβ, IsometryEquiv.dist_eq]⟩
    (fun R => ((hq.finite_fiber_inter_closedBall y y₀ R).preimage
      (f := fun α => s (φ α) y₀) (fun α _ β _ h => by
        replace h : s (φ α) y₀ = s (φ β) y₀ := h
        refine φ.injective (inv_mul_eq_one.1 (hsfree ((φ β)⁻¹ * φ α) y₀ ?_)).symm
        rw [map_mul, map_inv, IsometryEquiv.mul_apply, h, IsometryEquiv.inv_apply_self])).subset
          fun α hα => ⟨(hsq _ y₀).trans hy₀, hα⟩)
  obtain ⟨f, hf⟩ := exists_homeomorph_isRealizedBy_of_conj hp hps hq hqs φ hrp hrtrans hsq
    hstrans hx₀ hy₀ hre hse (Φ := Φ) hΦ
  exact ⟨Φ, f, hf⟩

end Hyperbolic.HalfSpaceModel

end
