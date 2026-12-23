import Canon.FurtherTheory.StolzTeichner.FermionicTwist.Pairing
import Canon.Lemmas.FurtherTheory.StolzTeichner.DomainMap
import Canon.Lemmas.FurtherTheory.StolzTeichner.OddCoordinates

/-!
# Spinors on the core of a collar

On the core of a collar over the point the odd coordinate `θ` of a chart vanishes nowhere, so that
the coefficients of spinors `f θ` are well defined.

## Main results

* `FurtherTheory.Collar.eval_theta_ne_zero`: the coordinate does not vanish.
* `FurtherTheory.Collar.hasCoefficient_unique`: the coefficients are unique.
-/

open TopologicalSpace Set

noncomputable section

universe u

namespace FurtherTheory

open CSManifold

section

variable {n : ℕ} (hn : n = 1)

include hn

theorem ι_mul_ι_eq_zero (v w : Fin n → ℂ) : ExteriorAlgebra.ι ℂ v * ExteriorAlgebra.ι ℂ w = 0 := by
  subst hn
  have hv : v = v 0 • Pi.single 0 1 := funext fun i => by rw [Subsingleton.elim i 0]; simp
  have hw : w = w 0 • Pi.single 0 1 := funext fun i => by rw [Subsingleton.elim i 0]; simp
  rw [hv, hw, map_smul, map_smul, smul_mul_smul_comm, ExteriorAlgebra.ι_sq_zero, smul_zero]

/-- The exterior algebra of a line consists of numbers and vectors. -/
theorem exists_eq_algebraMap_add_ι (e : ExteriorAlgebra ℂ (Fin n → ℂ)) :
    ∃ (c : ℂ) (v : Fin n → ℂ), e = algebraMap ℂ _ c + ExteriorAlgebra.ι ℂ v := by
  induction e using ExteriorAlgebra.induction with
  | algebraMap r => exact ⟨r, 0, by simp⟩
  | ι v => exact ⟨0, v, by simp⟩
  | mul a b ha hb =>
    obtain ⟨c, v, rfl⟩ := ha
    obtain ⟨d, w, rfl⟩ := hb
    refine ⟨c * d, c • w + d • v, ?_⟩
    rw [add_mul, mul_add, mul_add, ι_mul_ι_eq_zero hn, map_mul, map_add, map_smul, map_smul,
      Algebra.smul_def, Algebra.smul_def, ← Algebra.commutes d (ExteriorAlgebra.ι ℂ v)]
    abel
  | add a b ha hb =>
    obtain ⟨c, v, rfl⟩ := ha
    obtain ⟨d, w, rfl⟩ := hb
    exact ⟨c + d, v + w, by rw [map_add, map_add]; abel⟩

theorem eq_algebraMap_of_involute {e : ExteriorAlgebra ℂ (Fin n → ℂ)}
    (h : CliffordAlgebra.involute e = e) : ∃ c : ℂ, e = algebraMap ℂ _ c := by
  obtain ⟨c, v, rfl⟩ := exists_eq_algebraMap_add_ι hn e
  refine ⟨c, ?_⟩
  have h' : ExteriorAlgebra.ι ℂ v = -ExteriorAlgebra.ι ℂ v := by
    rw [map_add, AlgHom.commutes, add_right_inj] at h
    exact h.symm.trans (CliffordAlgebra.involute_ι v)
  rw [eq_zero_of_eq_neg h', add_zero]

theorem eq_ι_of_involute {e : ExteriorAlgebra ℂ (Fin n → ℂ)}
    (h : CliffordAlgebra.involute e = -e) : ∃ v : Fin n → ℂ, e = ExteriorAlgebra.ι ℂ v := by
  obtain ⟨c, v, rfl⟩ := exists_eq_algebraMap_add_ι hn e
  refine ⟨v, ?_⟩
  have h' : algebraMap ℂ (ExteriorAlgebra ℂ (Fin n → ℂ)) c = -algebraMap ℂ _ c := by
    rw [map_add, AlgHom.commutes, neg_add] at h
    exact add_right_cancel (h.trans (congrArg _ (CliffordAlgebra.involute_ι v).symm))
  rw [eq_zero_of_eq_neg h', zero_add]

theorem mul_eq_smul_of_involute (e : ExteriorAlgebra ℂ (Fin n → ℂ))
    {θ : ExteriorAlgebra ℂ (Fin n → ℂ)} (h : CliffordAlgebra.involute θ = -θ) :
    e * θ = ExteriorAlgebra.algebraMapInv e • θ := by
  obtain ⟨v, rfl⟩ := eq_ι_of_involute hn h
  obtain ⟨c, w, rfl⟩ := exists_eq_algebraMap_add_ι hn e
  have h' : ExteriorAlgebra.algebraMapInv (ExteriorAlgebra.ι ℂ w) = 0 := by
    simp [ExteriorAlgebra.algebraMapInv]
  rw [add_mul, ι_mul_ι_eq_zero hn, add_zero, map_add, AlgHom.commutes, h', add_zero,
    Algebra.smul_def]
  rfl

end

/-- The functions on a point are even. -/
theorem CSManifold.IsPoint.parity_eq {S : CSManifold.{u}} (hS : S.IsPoint) {U : Opens S.space}
    (a : S.functions U) : (S.functions U).parity a = a := by
  have : IsEmpty (Fin S.oddDim) := by
    rw [hS.2.1]
    infer_instance
  have e : CliffordAlgebra.involute = AlgHom.id ℂ (ExteriorAlgebra ℂ (Fin S.oddDim → ℂ)) :=
    ExteriorAlgebra.hom_ext (Subsingleton.elim _ _)
  exact S.ext_eval fun t x hx hxU =>
    (t.eval_parity hx hxU a).trans (congrArg (fun f => f (t.eval hx hxU a)) e)

variable {S T : CSManifold.{0}}

/-- There is only one morphism to a point. -/
theorem CSManifold.IsPoint.hom_ext (hS : S.IsPoint) (f g : Hom T S) : f = g := by
  obtain ⟨he, ho, ⟨hu⟩⟩ := hS
  obtain ⟨t, ht⟩ := S.locallyTrivial hu.default
  have h : ∀ (f : Hom T S) x, f x ∈ t.domain := fun f x => (hu.uniq (f x)).symm ▸ ht
  obtain ⟨f', hf, -⟩ := t.isIsoOnto_ofDomain.2 T f (h f)
  obtain ⟨g', hg, -⟩ := t.isIsoOnto_ofDomain.2 T g (h g)
  rw [← hf, ← hg]
  exact congrArg t.ofDomain.comp
    (CSManifold.hom_ext (fun i => (Fin.cast he i).elim0) fun j => (Fin.cast ho j).elim0)

section

variable {M : CSManifold.{0}} {p q : ℕ} (t : M.Trivialization p q) {x : M.space} (hx : x ∈ t.domain)

/-- The morphism from a point with odd coordinates to a point of a supermanifold that is given by a
linear map of the odd coordinates. -/
def SuperTrivialization.pointHom (l : (Fin q → ℂ) →ₗ[ℂ] Fin q → ℂ) : Hom (superPoint q) M :=
  t.ofDomain.comp (pointMap (t.chart ⟨x, hx⟩) l)

theorem SuperTrivialization.pointHom_apply (l : (Fin q → ℂ) →ₗ[ℂ] Fin q → ℂ) (y) :
    t.pointHom hx l y = x :=
  congrArg Subtype.val (t.chart.symm_apply_apply ⟨x, hx⟩)

end

namespace Collar

variable (hS : S.IsPoint) {Y : Collar S}

include hS

theorem eval_theta_ne_zero (t : Y.core.Trivialization Y.core.evenDim Y.core.oddDim)
    {x : Y.core.space} (hx : x ∈ t.domain) {c : PlaneChart Y.total} (hc : c ∈ Y.atlas)
    (hxc : Y.incl x ∈ c.domain) :
    t.eval hx (U := Opens.comap Y.incl.toContinuousMap c.domain) hxc
      (Y.incl.pullback c.domain c.coords.θ) ≠ 0 := by
  intro h0
  have hn : Y.core.oddDim = 1 := by rw [Y.oddDim_core, hS.2.1]
  have hxc' : x ∈ Opens.comap Y.incl.toContinuousMap c.domain := hxc
  let f := fun l => Y.incl.comp (t.pointHom hx l)
  have hf : ∀ l y, f l y ∈ c.domain := fun l y => by
    change Y.incl (t.pointHom hx l y) ∈ c.domain
    rwa [t.pointHom_apply]
  have key : ∀ l b y, ((f l).onOpen c.domain (hf l) b).1 y = ExteriorAlgebra.map l
      (t.eval hx hxc' (Y.incl.pullback c.domain b)) := fun l b y => rfl
  have even : ∀ b, (Y.total.functions c.domain).parity b = b →
      (f 0).onOpen c.domain (hf 0) b = (f .id).onOpen c.domain (hf .id) b := fun b hb => by
    obtain ⟨d, hd⟩ := eq_algebraMap_of_involute hn ((t.eval_parity hx hxc' _).symm.trans
      (congrArg (t.eval hx hxc') (((Y.incl.pullback c.domain).map_parity b).symm.trans
        (congrArg (Y.incl.pullback c.domain).toAlgHom hb))))
    refine Subtype.ext (funext fun y => ?_)
    rw [key, key, hd, AlgHom.commutes, AlgHom.commutes]
  have hθ : ∀ l, (f l).onOpen c.domain (hf l) c.coords.θ = 0 := fun l => Subtype.ext
    (funext fun _ => (congrArg (ExteriorAlgebra.map l) h0).trans (map_zero _))
  obtain ⟨O, -, hcO, huniv⟩ := Y.isOpenEmbedding c hc
  have e : f 0 = f .id := by
    refine (huniv _ (Y.proj.comp (f .id))
      ((c.coords.pullback (f .id)).restrict (top_le_comap (hf .id))) fun y => ?_).unique
        ⟨hf 0, hS.hom_ext _ _, (pullback_eq_restrict_iff c.coords _ (hf 0) _).2
          ⟨even _ c.coords.parity_z, even _ c.coords.parity_zbar, (hθ 0).trans (hθ .id).symm⟩⟩
        ⟨hf .id, rfl, (pullback_eq_restrict_iff c.coords _ (hf .id) _).2 ⟨rfl, rfl, rfl⟩⟩
    obtain ⟨w, hw, hwO⟩ := hcO (f .id y) (hf .id y)
    exact ⟨w, (hw.pullback (f .id)).restrict _ trivial, hwO⟩
  have e₁ : t.pointHom hx 0 = t.pointHom hx .id :=
    (Y.isEmbedding_incl.existsUnique_comp_eq (f := f .id) (fun y => ⟨t.pointHom hx .id y, rfl⟩)
      fun W a h => (congrArg ((t.pointHom hx .id).pullback _).toAlgHom h).trans (map_zero _)).unique
        e rfl
  have e₂ := (t.isIsoOnto_ofDomain.2 _ (t.pointHom hx .id) fun y =>
    (t.pointHom_apply hx _ y).symm ▸ hx).unique e₁ rfl
  let j : Fin Y.core.oddDim := Fin.cast hn.symm 0
  have e₃ : ExteriorAlgebra.ι ℂ (0 : Fin Y.core.oddDim → ℂ) = ExteriorAlgebra.ι ℂ (Pi.single j 1) :=
    (pointMap_oddCoord _ _ j _).symm.trans ((congrArg (fun g => (g.onGlobal (oddCoord j)).1
      ⟨0, ⟨0, trivial⟩, trivial, rfl⟩) e₂).trans (pointMap_oddCoord _ _ j _))
  simpa using congrFun (ExteriorAlgebra.ι_leftInverse.injective e₃) j

/-- The coefficients of spinors on the core are unique. -/
theorem hasCoefficient_unique {U : Opens Y.core.space} {a : Y.core.functions U} {x : Y.core.space}
    {c : PlaneChart Y.total} (hc : c ∈ Y.atlas) (hxc : Y.incl x ∈ c.domain) {f g : ℂ}
    (hf : HasCoefficient a (Y.incl.pullback c.domain c.coords.θ) x f)
    (hg : HasCoefficient a (Y.incl.pullback c.domain c.coords.θ) x g) : f = g := by
  obtain ⟨t, hx⟩ := Y.core.locallyTrivial x
  have hn : Y.core.oddDim = 1 := by rw [Y.oddDim_core, hS.2.1]
  have hxc' : x ∈ Opens.comap Y.incl.toContinuousMap c.domain := hxc
  have hθ := (t.eval_parity hx hxc' (Y.incl.pullback c.domain c.coords.θ)).symm.trans
    (congrArg (t.eval hx hxc') (((Y.incl.pullback c.domain).map_parity _).symm.trans
      (congrArg (Y.incl.pullback c.domain).toAlgHom c.coords.parity_θ)))
  rw [map_neg, map_neg] at hθ
  have key : ∀ {f}, HasCoefficient a (Y.incl.pullback c.domain c.coords.θ) x f → ∃ hxU : x ∈ U,
      t.eval hx hxU a = f • t.eval hx hxc' (Y.incl.pullback c.domain c.coords.θ) := by
    rintro f ⟨W, h, h', b, hxW, hb, e⟩
    refine ⟨h hxW, ?_⟩
    rw [← t.eval_restrict h hx hxW, e, map_mul, t.eval_restrict h' hx hxW,
      mul_eq_smul_of_involute hn _ hθ, (hasValue_iff t hx hxW).1 hb]
  obtain ⟨hxU, ef⟩ := key hf
  obtain ⟨_, eg⟩ := key hg
  exact smul_left_injective ℂ (eval_theta_ne_zero hS t hx hc hxc) (ef.symm.trans eg)

/-- Near each point of the core a spinor is a multiple of the coordinate `θ`. -/
theorem exists_eq_mul_theta {U : Opens Y.core.space} {a : Y.core.functions U}
    (ha : a ∈ Y.core.oddFunctions U) {x : Y.core.space} (hxU : x ∈ U) {c : PlaneChart Y.total}
    (hc : c ∈ Y.atlas) (hxc : Y.incl x ∈ c.domain) :
    ∃ (W : Opens Y.core.space) (h : W ≤ U) (h' : W ≤ Opens.comap Y.incl.toContinuousMap c.domain)
      (b : Y.core.functions W), x ∈ W ∧ Y.core.restrict h a =
        b * Y.core.restrict h' (Y.incl.pullback c.domain c.coords.θ) := by
  obtain ⟨t, hx⟩ := Y.core.locallyTrivial x
  have hn : Y.core.oddDim = 1 := by rw [Y.oddDim_core, hS.2.1]
  let O := U ⊓ Opens.comap Y.incl.toContinuousMap c.domain
  let θ := Y.incl.pullback c.domain c.coords.θ
  have hθ : (Y.core.functions (Opens.comap Y.incl.toContinuousMap c.domain)).parity θ = -θ :=
    ((Y.incl.pullback c.domain).map_parity _).symm.trans
      ((congrArg (Y.incl.pullback c.domain).toAlgHom c.coords.parity_θ).trans (map_neg _ _))
  let j : Fin Y.core.oddDim := Fin.cast hn.symm 0
  have hj : ∀ v : Fin Y.core.oddDim → ℂ, v = v j • Pi.single j 1 := fun v => funext fun i => by
    rw [Fin.ext (by omega : (i : ℕ) = j)]
    simp
  let l : ExteriorAlgebra ℂ (Fin Y.core.oddDim → ℂ) →ₗ[ℂ] ℂ :=
    (LinearMap.proj (φ := fun _ => ℂ) j).comp ExteriorAlgebra.ιInv
  have hl : ∀ {e}, CliffordAlgebra.involute e = -e →
      e = l e • ExteriorAlgebra.ι ℂ (Pi.single j 1 : Fin Y.core.oddDim → ℂ) := fun {e} he => by
    obtain ⟨v, rfl⟩ := eq_ι_of_involute hn he
    rw [← map_smul]
    exact congrArg _ ((hj v).trans (congrArg (· j • _) (ExteriorAlgebra.ι_leftInverse v).symm))
  let A := t.onCoords O (Y.core.restrict inf_le_left a)
  let Θ := t.onCoords O (Y.core.restrict inf_le_right θ)
  have hA : ∀ y, CliffordAlgebra.involute (A.1 y) = -A.1 y := fun y => by
    obtain ⟨z, hz, hzO, e⟩ := t.exists_eval y
    rw [e, ← t.eval_parity, ← (Y.core.restrict _).map_parity, show _ = -a from ha, map_neg, map_neg]
  have hΘ : ∀ y, CliffordAlgebra.involute (Θ.1 y) = -Θ.1 y := fun y => by
    obtain ⟨z, hz, hzO, e⟩ := t.exists_eval y
    rw [e, ← t.eval_parity, ← (Y.core.restrict _).map_parity, hθ, map_neg, map_neg]
  have h0 : ∀ y, l (Θ.1 y) ≠ 0 := fun y h => by
    obtain ⟨z, hz, hzO, e⟩ := t.exists_eval y
    refine eval_theta_ne_zero hS t hz hc hzO.2 ?_
    rw [← t.eval_restrict inf_le_right hz hzO, ← e]
    exact (hl (hΘ y)).trans (by rw [h, zero_smul])
  obtain ⟨u, hu⟩ : IsUnit (ofSmooth Y.core.oddDim (applyForm l Θ)) :=
    isUnit_of_forall_ne _ fun y => (AlgHom.commutes _ _).trans_ne (h0 y)
  have e : ofSmooth Y.core.oddDim (applyForm l A) * Θ = u * A := by
    rw [hu]
    refine Subtype.ext (funext fun y => ?_)
    change algebraMap ℂ _ (l (A.1 y)) * Θ.1 y = algebraMap ℂ _ (l (Θ.1 y)) * A.1 y
    rw [← Algebra.smul_def, ← Algebra.smul_def]
    conv_lhs => rw [hl (hΘ y)]
    conv_rhs => rw [hl (hA y)]
    rw [smul_comm]
  refine ⟨_, (t.preimage_coords_le O).trans inf_le_left,
    (t.preimage_coords_le O).trans inf_le_right,
    (t.triv _ (t.coords_le O)).symm (↑u⁻¹ * ofSmooth Y.core.oddDim (applyForm l A)),
    t.mem_preimage_coords hx ⟨hxU, hxc⟩, (t.triv _ (t.coords_le O)).injective ?_⟩
  have eA : A = _ := congrArg (t.triv _ (t.coords_le O)) (Y.core.restrict_restrict _ _ a)
  have eΘ : Θ = _ := congrArg (t.triv _ (t.coords_le O)) (Y.core.restrict_restrict _ _ θ)
  rw [map_mul, AlgEquiv.apply_symm_apply, ← eA, ← eΘ, mul_assoc, e, Units.inv_mul_cancel_left]

end Collar

end FurtherTheory

end
