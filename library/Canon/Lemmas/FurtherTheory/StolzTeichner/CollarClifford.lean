import Canon.Lemmas.FurtherTheory.StolzTeichner.CompleteClifford
import Canon.Lemmas.FurtherTheory.StolzTeichner.CorePairing
import Canon.Lemmas.FurtherTheory.StolzTeichner.PointAlgebra

/-!
# The Clifford algebra of a collar

## Main results

* `FurtherTheory.Collar.exists_isCliffordAlgebra`: every collar over a point has a Clifford algebra.
-/

open TopologicalSpace Set

noncomputable section

universe u

namespace FurtherTheory

open CSManifold ModuleSheaf

/-- The unit of an algebra is even. -/
theorem ModuleSheaf.Bilinear.parity_one {S : CSManifold.{u}} {V : ModuleSheaf S}
    {m : Bilinear V V V} {e : V.sections ⊤} (h : ∀ x, m.app ⊤ e x = x ∧ m.app ⊤ x e = x) :
    V.parity ⊤ e = e := by
  have h' := m.app_parity ⊤ e (V.parity ⊤ e)
  rwa [(h _).1, V.parity_parity, (h _).2, eq_comm] at h'

variable {S : CSManifold.{0}}

/-- The functions on a point are complex numbers. -/
theorem CSManifold.IsPoint.exists_eq_algebraMap (hS : S.IsPoint) (a : S.functions ⊤) :
    ∃ c : ℂ, a = algebraMap ℂ _ c := by
  obtain ⟨-, ho, ⟨s⟩⟩ := hS
  have : IsEmpty (Fin S.oddDim) := by rw [ho]; infer_instance
  obtain ⟨c, hc⟩ := exists_hasValue (U := ⊤) (x := s.default) trivial a
  refine ⟨c, S.ext_eval fun t x hx hxU => ?_⟩
  have hx' : S.HasValue a x c := s.uniq x ▸ hc
  rw [AlgHom.commutes, ← (hasValue_iff t hx hxU).1 hx']
  exact (DFunLike.congr_fun (f := (Algebra.ofId ℂ _).comp ExteriorAlgebra.algebraMapInv)
    (g := AlgHom.id ℂ _) (ExteriorAlgebra.hom_ext (Subsingleton.elim _ _)) _).symm

section

variable {H : Type} [AddCommGroup H] [Module ℂ H] [TopologicalSpace H] (Q : QuadraticForm ℂ H)

/-- The continuous odd linear map `j` sends vectors to an associative algebra in which their squares
are the values of a quadratic form. -/
structure ModuleSheaf.IsCliffordMap {V : ModuleSheaf S} (m : Bilinear V V V) (e : V.sections ⊤)
    (j : H →ₗ[ℂ] V.sections ⊤) : Prop where
  assoc : ∀ x y z, m.app ⊤ (m.app ⊤ x y) z = m.app ⊤ x (m.app ⊤ y z)
  one : ∀ x, m.app ⊤ e x = x ∧ m.app ⊤ x e = x
  continuous : Continuous j
  parity : ∀ a, V.parity ⊤ (j a) = -j a
  sq : ∀ a, m.app ⊤ (j a) (j a) = Q a • e

/-- Over a point there is a universal algebra with a map of this kind, in which the Clifford algebra
has a dense image. -/
theorem ModuleSheaf.exists_cliffordAlgebra (hS : S.IsPoint) :
    ∃ (V : ModuleSheaf S) (m : Bilinear V V V) (e : V.sections ⊤) (j : H →ₗ[ℂ] V.sections ⊤),
      IsCliffordMap Q m e j ∧ (∃ Φ : CliffordAlgebra Q →ₗ[ℂ] V.sections ⊤, DenseRange Φ ∧ Φ 1 = e ∧
        (∀ x y, Φ (x * y) = m.app ⊤ (Φ x) (Φ y)) ∧ ∀ a, Φ (CliffordAlgebra.ι Q a) = j a) ∧
      ∀ {W : ModuleSheaf S} (m' : Bilinear W W W) (e' : W.sections ⊤)
        (j' : H →ₗ[ℂ] W.sections ⊤), IsCliffordMap Q m' e' j' →
          ∃! L : Hom (.id S) V W, L.app ⊤ e = e' ∧ (∀ x y, L.app ⊤ (m.app ⊤ x y) =
            m'.app ⊤ (L.app ⊤ x) (L.app ⊤ y)) ∧ ∀ a, L.app ⊤ (j a) = j' a := by
  obtain ⟨P, hPc, hPι, hP⟩ := CompleteClifford.exists_involute Q
  obtain ⟨s⟩ := hS.2.2
  have hS' (U : Opens S.space) (x) (hx : x ∈ U) : U = ⊤ :=
    top_unique fun y _ => Subsingleton.elim x y ▸ hx
  obtain ⟨t, ht⟩ := S.locallyTrivial s.default
  let f := t.pointHom ht 0
  let w₀ : Opens.comap f.toContinuousMap ⊤ := ⟨⟨0, trivial⟩, trivial⟩
  refine ⟨ofAlgebra f hPc hP, mulAlgebra f hPc hP, (1 : Opens.comap f.toContinuousMap ⊤ → _),
    LinearMap.pi fun _ => CompleteClifford.ι Q, ⟨fun x y z => mul_assoc (G := _ → _) x y z,
      fun x => ⟨one_mul (M := _ → _) x, mul_one (M := _ → _) x⟩,
      continuous_pi fun _ => CompleteClifford.continuous_ι Q, fun a => funext fun _ => hPι a,
      fun a => funext fun _ => ?_⟩, ⟨LinearMap.pi fun _ => (CompleteClifford.ofRing Q).toLinearMap,
        ?_, rfl, fun x y => funext fun _ => map_mul (CompleteClifford.ofRing Q) x y, fun _ => rfl⟩,
          ?_⟩
  · exact (CompleteClifford.ι_mul_ι Q a).trans (Algebra.algebraMap_eq_smul_one _)
  · refine Function.Surjective.denseRange (f := fun y _ => y) (fun x => ⟨x w₀, ?_⟩) |>.comp
      (CompleteClifford.isDenseInducing_ofRing Q).dense (continuous_pi fun _ => continuous_id)
    exact funext fun w => congrArg x (Subtype.ext (Subtype.ext (Subsingleton.elim _ _)))
  · intro W m' e' j' h
    obtain ⟨L, hL, hL1, hLmul, hLι⟩ := CompleteClifford.exists_lift_of_bilinear Q
      (m'.continuous ⊤) h.assoc h.one h.continuous h.sq
    have hLP (y) : L (P y) = W.parity ⊤ (L y) := by
      refine CompleteClifford.induction (p := fun y => L (P y) = W.parity ⊤ (L y)) (isClosed_eq
        (hL.comp hPc) ((W.continuous_parity ⊤).comp hL)) (fun c => ?_) (fun v => ?_)
          (fun x y hx hy => ?_) (fun x y hx hy => ?_) y
      · rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, map_smul, map_smul, hL1,
          m'.parity_one h.one]
      · rw [hPι, map_neg, hLι, h.parity]
      · rw [map_mul, hLmul, hLmul, hx, hy, m'.app_parity]
      · rw [map_add, map_add, map_add, map_add, hx, hy]
    obtain ⟨M, hM, huniq⟩ := existsUnique_hom_point (V := ofAlgebra f hPc hP) (W := W)
      (F := L.comp (LinearMap.proj w₀)) hS' hS.exists_eq_algebraMap
        (hL.comp (continuous_apply w₀)) fun x => hLP (x w₀)
    refine ⟨M, ⟨(hM _).trans hL1, fun x y => ?_, fun a => (hM _).trans (hLι a)⟩, fun M' hM' => ?_⟩
    · exact (hM _).trans ((hLmul (x w₀) (y w₀)).trans
        (congrArg₂ (fun a b => m'.app ⊤ a b) (hM x).symm (hM y).symm))
    · have key (y) : M'.app ⊤ (fun _ => y) = L y := by
        refine CompleteClifford.induction (p := fun y => M'.app ⊤ (fun _ => y) = L y) (isClosed_eq
          ((M'.continuous ⊤).comp (continuous_pi fun _ => continuous_id)) hL) (fun c => ?_)
            (fun v => (hM'.2.2 v).trans (hLι v).symm) (fun x y hx hy => ?_) (fun x y hx hy => ?_) y
        · have h₁ : L (algebraMap ℂ _ c) = c • e' := by
            rw [Algebra.algebraMap_eq_smul_one, map_smul, hL1]
          exact (congrArg (M'.app ⊤) (funext fun _ => Algebra.algebraMap_eq_smul_one c)).trans
            (((M'.linearMap ⊤).map_smul_of_tower c _).trans
              ((congrArg (c • ·) hM'.1).trans h₁.symm))
        · exact (hM'.2.1 _ _).trans ((congrArg₂ (fun a b => m'.app ⊤ a b) hx hy).trans
            (hLmul x y).symm)
        · exact (map_add (M'.app ⊤) _ _).trans
            ((congrArg₂ (· + ·) hx hy).trans (map_add L x y).symm)
      exact huniq M' fun x => (congrArg (M'.app ⊤) (funext fun w => congrArg x
        (Subtype.ext (Subtype.ext (Subsingleton.elim _ _))))).trans (key (x w₀))

theorem ModuleSheaf.IsCliffordMap.add_swap {Q} {V : ModuleSheaf S} {m : Bilinear V V V}
    {e : V.sections ⊤} {j : H →ₗ[ℂ] V.sections ⊤} (h : IsCliffordMap Q m e j) (a b : H) :
    m.app ⊤ (j a) (j b) + m.app ⊤ (j b) (j a) = QuadraticMap.polar Q a b • e := by
  have h' := h.sq (a + b)
  rw [map_add, map_add, LinearMap.map_add₂, LinearMap.map_add₂, h.sq, h.sq] at h'
  rw [QuadraticMap.polar, sub_smul, sub_smul, ← h']
  abel

end

variable (hS : S.IsPoint) {Y : Collar S}

include hS

/-- The quadratic form `½ ∮ a a` on the spinors is nondegenerate, with the polar form `∮ a b`. -/
theorem Collar.isPairing_iff_polar {Q : QuadraticForm ℂ (Y.core.oddFunctions ⊤)}
    (hQ : ∀ a, Y.IsPairing a a (2 * Q a)) : Q.polarBilin.Nondegenerate ∧
      ∀ a b w, Y.IsPairing a b w ↔ QuadraticMap.polar Q a b = w := by
  obtain ⟨B, hB, hB', hBp⟩ := exists_pairingForm hS (Y := Y)
  have h : Q.polarBilin = B := LinearMap.ext₂ fun a b => by
    have e (a) := (hBp a a _).1 (hQ a)
    have e' := e (a + b)
    rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, e, e, hB.eq b a] at e'
    rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar]
    linear_combination -2⁻¹ * e'
  exact ⟨h ▸ hB', fun a b w => by rw [hBp, ← h, QuadraticMap.polarBilin_apply_apply]⟩

/-- Algebras with the relations of the Clifford algebra of a collar are those of this quadratic
form. -/
theorem Collar.isCliffordMap_iff {Q : QuadraticForm ℂ (Y.core.oddFunctions ⊤)}
    (hQ : ∀ a, Y.IsPairing a a (2 * Q a)) {V : ModuleSheaf S} {m : Bilinear V V V}
    {e : V.sections ⊤} {j : Y.core.oddFunctions ⊤ →ₗ[ℂ] V.sections ⊤} : Y.IsCliffordMap m e j ↔
      let _ := (Y.core.functionsTopology ⊤).induced (Subtype.val : Y.core.oddFunctions ⊤ → _)
      ModuleSheaf.IsCliffordMap Q m e j := by
  let _ := (Y.core.functionsTopology ⊤).induced (Subtype.val : Y.core.oddFunctions ⊤ → _)
  refine ⟨fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun a => ?_⟩,
    fun h => ⟨h.assoc, h.one, h.continuous, h.parity, fun a b w hw => ?_⟩⟩
  · have h' := h.2.2.2.2 a a _ (hQ a)
    rwa [← two_smul ℂ, mul_smul, smul_right_inj two_ne_zero] at h'
  · rw [h.add_swap, ((isPairing_iff_polar hS hQ).2 a b w).1 hw]

variable (Y) in
theorem Collar.exists_quadraticForm :
    ∃ Q : QuadraticForm ℂ (Y.core.oddFunctions ⊤), ∀ a, Y.IsPairing a a (2 * Q a) :=
  let ⟨B, _, _, hB⟩ := exists_pairingForm hS (Y := Y)
  ⟨(2⁻¹ : ℂ) • B.toQuadraticMap, fun a => (hB a a _).2 (mul_inv_cancel_left₀ two_ne_zero _).symm⟩

variable (Y) in
/-- Every collar over a point has a Clifford algebra. -/
theorem Collar.exists_isCliffordAlgebra :
    ∃ (V : ModuleSheaf S) (m : Bilinear V V V) (e : V.sections ⊤)
      (j : Y.core.oddFunctions ⊤ →ₗ[ℂ] V.sections ⊤), Y.IsCliffordAlgebra m e j := by
  obtain ⟨Q, hQ⟩ := Y.exists_quadraticForm hS
  let _ := (Y.core.functionsTopology ⊤).induced (Subtype.val : Y.core.oddFunctions ⊤ → _)
  obtain ⟨V, m, e, j, h, -, huniv⟩ := exists_cliffordAlgebra Q hS
  exact ⟨V, m, e, j, hS, (isCliffordMap_iff hS hQ).2 h,
    fun m' e' j' h' => huniv m' e' j' ((isCliffordMap_iff hS hQ).1 h')⟩

end FurtherTheory

end
