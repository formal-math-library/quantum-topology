/-
The action of isometries on the operators of Fock spaces.
-/
import Canon.Lemmas.ConformalNet.PairNetAxioms
import Canon.Lemmas.FurtherNotions.FockNet.Fock
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# Second quantisation

An isometry `V : H → L` of real Hilbert spaces makes the Fock space of `L` the tensor product of
that of `H` and that of the rest of `L`. So every operator on the Fock space of `H` gives one on
that of `L`. Orthogonal images act by commuting operators, and an image and its complement generate
everything.

## Main definitions

* `FurtherNotions.FockNet.quant`: the homomorphism of operators of an isometry.
* `FurtherNotions.FockNet.joinHom`: two isometries with orthogonal images, on the tensor product.

## Main results

* `FurtherNotions.FockNet.inner_quant`: its coefficients at exponential vectors.
* `FurtherNotions.FockNet.quant_comp`, `FurtherNotions.FockNet.isNormalMap_quant`: it is compatible with
  composition, and normal.
* `FurtherNotions.FockNet.quant_commute`, `FurtherNotions.FockNet.exists_eq_smul_one`: orthogonal images
  commute; what commutes with an image and with its complement is a scalar.
* `FurtherNotions.FockNet.exists_unitary_quant_eq`: surjective isometries act by unitaries.
* `FurtherNotions.FockNet.eventually_inner_quant`: it is continuous in the isometry.
* `FurtherNotions.FockNet.exists_doubleHom`: two halves act on the two sides of a square.
-/

open GroupVonNeumann VonNeumannAlgebra Filter Topology
open scoped InnerProductSpace

noncomputable section

namespace FurtherNotions.FockNet

variable {H K L : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
  [NormedAddCommGroup L] [InnerProductSpace ℝ L] [CompleteSpace L]

omit [CompleteSpace H] in
/-- Operators with the same coefficients at exponential vectors are equal. -/
theorem ext_exponential {S T : Fock H →L[ℂ] Fock H}
    (h : ∀ k k' : H, ⟪exponential k, S (exponential k')⟫_ℂ =
      ⟪exponential k, T (exponential k')⟫_ℂ) :
    S = T := by
  refine ContinuousLinearMap.ext_on dense_span_exponential ?_
  rintro _ ⟨k', rfl⟩
  refine dense_span_exponential.eq_of_inner_right ℂ fun v hv => ?_
  induction hv using Submodule.span_induction with
  | mem v hv => obtain ⟨k, rfl⟩ := hv; exact h k k'
  | zero => simp
  | add a b _ _ ha hb => simp [inner_add_left, ha, hb]
  | smul c a _ ha => simp [inner_smul_left, ha]

/-- The adjoint of an isometry. -/
abbrev coproj (V : H →ₗᵢ[ℝ] L) : L →L[ℝ] H := ContinuousLinearMap.adjoint V.toContinuousLinearMap

/-- The adjoint of an isometry is a left inverse. -/
theorem coproj_apply (V : H →ₗᵢ[ℝ] L) (f : H) : coproj V (V f) = f := by
  refine ext_inner_right ℝ fun g => ?_
  rw [ContinuousLinearMap.adjoint_inner_left]
  exact V.inner_map_map f g

/-- The part of the target that is orthogonal to the image of an isometry. -/
abbrev Rest (V : H →ₗᵢ[ℝ] L) : Type := ↥(LinearMap.range V.toLinearMap)ᗮ

omit [CompleteSpace H] [CompleteSpace L] in
/-- The image of an isometry is orthogonal to the rest. -/
theorem inner_apply_rest (V : H →ₗᵢ[ℝ] L) (f : H) (g : Rest V) : ⟪V f, (g : L)⟫_ℝ = 0 :=
  (Submodule.mem_orthogonal _ _).1 g.2 _ ⟨f, rfl⟩

/-- The component of a vector in the rest. -/
def rest (V : H →ₗᵢ[ℝ] L) (k : L) : Rest V :=
  ⟨k - V (coproj V k), by
    rintro _ ⟨f, rfl⟩
    show ⟪V f, k - V (coproj V k)⟫_ℝ = 0
    rw [inner_sub_right, V.inner_map_map, ContinuousLinearMap.adjoint_inner_right, sub_eq_zero]
    rfl⟩

/-- A vector is the sum of its component in the image and its component in the rest. -/
theorem apply_coproj_add_rest (V : H →ₗᵢ[ℝ] L) (k : L) : V (coproj V k) + (rest V k : L) = k :=
  add_sub_cancel _ _

/-- The inner product of the components in the rest is that of the vectors minus that of the
components in the image. -/
theorem inner_rest (V : H →ₗᵢ[ℝ] L) (k k' : L) :
    ⟪rest V k, rest V k'⟫_ℝ = ⟪k, k'⟫_ℝ - ⟪coproj V k, coproj V k'⟫_ℝ := by
  have h1 : ⟪k, k'⟫_ℝ = ⟪V (coproj V k) + (rest V k : L), V (coproj V k') + (rest V k' : L)⟫_ℝ := by
    rw [apply_coproj_add_rest, apply_coproj_add_rest]
  rw [h1, inner_add_left, inner_add_right, inner_add_right, inner_apply_rest, V.inner_map_map,
    real_inner_comm (V (coproj V k')) (rest V k : L), inner_apply_rest, add_zero, zero_add,
    add_sub_cancel_left]
  rfl

/-- The tensor decomposition of the Fock space of `L`. -/
theorem exists_factor (V : H →ₗᵢ[ℝ] L) :
    ∃ U : GroupL2 (Index H × Index (Rest V)) ≃ₗᵢ[ℂ] Fock L, ∀ (f : H) (g : Rest V),
      U (EllTwo.pairing (Equiv.refl _) (exponential f) (exponential g)) =
        exponential (V f + g) := by
  obtain ⟨U, hU⟩ := exists_factorisation V (Submodule.subtypeₗᵢ _)
    (inner_apply_rest V) fun l => ⟨coproj V l, rest V l, apply_coproj_add_rest V l⟩
  refine ⟨(EllTwo.splitting (Equiv.refl _)).symm.trans U, fun f g => ?_⟩
  rw [LinearIsometryEquiv.trans_apply, ← EllTwo.splitting_tensorVector,
    LinearIsometryEquiv.symm_apply_apply, hU]
  rfl

/-- The tensor decomposition of the Fock space of `L`. -/
def factor (V : H →ₗᵢ[ℝ] L) : GroupL2 (Index H × Index (Rest V)) ≃ₗᵢ[ℂ] Fock L :=
  (exists_factor V).choose

/-- The tensor decomposition takes the product of the exponential vectors of `f` and `g` to that of
`V f + g`. -/
theorem factor_pairing (V : H →ₗᵢ[ℝ] L) (f : H) (g : Rest V) :
    factor V (EllTwo.pairing (Equiv.refl _) (exponential f) (exponential g)) =
      exponential (V f + g) :=
  (exists_factor V).choose_spec f g

/-- An exponential vector is the product of those of its two components. -/
theorem exponential_eq (V : H →ₗᵢ[ℝ] L) (k : L) :
    exponential k = factor V
      (EllTwo.pairing (Equiv.refl _) (exponential (coproj V k)) (exponential (rest V k))) := by
  rw [factor_pairing, apply_coproj_add_rest]

/-- **The homomorphism of operators of an isometry.** -/
def quant (V : H →ₗᵢ[ℝ] L) : (Fock H →L[ℂ] Fock H) →⋆ₐ[ℂ] (Fock L →L[ℂ] Fock L) :=
  ((factor V).conjStarAlgEquiv : _ →⋆ₐ[ℂ] _).comp
    (EllTwo.amp (Equiv.refl (Index H × Index (Rest V))))

/-- The coefficients at exponential vectors. -/
theorem inner_quant (V : H →ₗᵢ[ℝ] L) (x : Fock H →L[ℂ] Fock H) (k k' : L) :
    ⟪exponential k, quant V x (exponential k')⟫_ℂ =
      ⟪exponential (coproj V k), x (exponential (coproj V k'))⟫_ℂ *
        Real.exp (⟪k, k'⟫_ℝ - ⟪coproj V k, coproj V k'⟫_ℝ) := by
  show ⟪_, factor V (EllTwo.amp (Equiv.refl _) x ((factor V).symm (exponential k')))⟫_ℂ = _
  rw [exponential_eq V k, exponential_eq V k', LinearIsometryEquiv.symm_apply_apply,
    LinearIsometryEquiv.inner_map_map, EllTwo.amp_pairing, EllTwo.inner_pairing, inner_exponential,
    inner_rest]

/-- **Second quantisation is compatible with composition.** -/
theorem quant_comp (V : K →ₗᵢ[ℝ] L) (W : H →ₗᵢ[ℝ] K) (x : Fock H →L[ℂ] Fock H) :
    quant (V.comp W) x = quant V (quant W x) := ext_exponential fun k k' => by
  have h : ∀ k, coproj (V.comp W) k = coproj W (coproj V k) := fun k =>
    congrArg (fun T : L →L[ℝ] H => T k)
      (ContinuousLinearMap.adjoint_comp V.toContinuousLinearMap W.toContinuousLinearMap)
  rw [inner_quant, inner_quant, inner_quant, h, h, mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
  congr 3
  ring

/-- The identity acts as the identity. -/
theorem quant_id (x : Fock H →L[ℂ] Fock H) : quant LinearIsometry.id x = x :=
  ext_exponential fun k k' => by
    have h : ∀ k : H, coproj LinearIsometry.id k = k := fun k => coproj_apply LinearIsometry.id k
    rw [inner_quant, h, h, sub_self, Real.exp_zero, Complex.ofReal_one, mul_one]

/-- The homomorphism of operators of an isometry does not increase norms. -/
theorem norm_quant_le (V : H →ₗᵢ[ℝ] L) (x : Fock H →L[ℂ] Fock H) : ‖quant V x‖ ≤ ‖x‖ :=
  NonUnitalStarAlgHom.norm_apply_le (quant V) x

/-- The homomorphism of operators of an isometry is injective. -/
theorem quant_injective (V : H →ₗᵢ[ℝ] L) : Function.Injective (quant V) := fun x y h => by
  refine ext_exponential fun k k' => ?_
  have h' := congrArg (fun T => ⟪exponential (V k), T (exponential (V k'))⟫_ℂ) h
  simp only [inner_quant, coproj_apply, V.inner_map_map, sub_self, Real.exp_zero,
    Complex.ofReal_one, mul_one] at h'
  exact h'

/-- Transposition commutes with second quantisation. -/
theorem quant_transpose (V : H →ₗᵢ[ℝ] L) (x : Fock H →L[ℂ] Fock H) :
    quant V (transpose (EllTwo.conj _) x) = transpose (EllTwo.conj _) (quant V x) :=
  ext_exponential fun k k' => by
    rw [inner_quant, inner_transpose_apply EllTwo.conj_conj, inner_transpose_apply EllTwo.conj_conj,
      conj_exponential, conj_exponential, conj_exponential, conj_exponential, inner_quant,
      real_inner_comm k k', real_inner_comm (coproj V k)]

/-! ### Orthogonal images -/

section Pairs

variable {P Q : Type}

/-- A product may be read in either order. -/
theorem pairing_swap (u : GroupL2 P) (v : GroupL2 Q) : EllTwo.pairing (Equiv.refl (P × Q)) u v =
    EllTwo.pairing (Equiv.prodComm Q P) v u :=
  lp.ext (funext fun _ => mul_comm _ _)

/-- The action on the second factor. -/
theorem amp_swap_pairing (y : GroupL2 Q →L[ℂ] GroupL2 Q) (u : GroupL2 P) (v : GroupL2 Q) :
    EllTwo.amp (Equiv.prodComm Q P) y (EllTwo.pairing (Equiv.refl (P × Q)) u v) =
      EllTwo.pairing (Equiv.refl (P × Q)) u (y v) := by
  rw [pairing_swap, EllTwo.amp_pairing, ← pairing_swap]

/-- Operators on the two factors commute. -/
theorem amp_mul_amp_swap (x : GroupL2 P →L[ℂ] GroupL2 P) (y : GroupL2 Q →L[ℂ] GroupL2 Q) :
    EllTwo.amp (Equiv.refl (P × Q)) x * EllTwo.amp (Equiv.prodComm Q P) y =
      EllTwo.amp (Equiv.prodComm Q P) y * EllTwo.amp (Equiv.refl (P × Q)) x := by
  refine ContinuousLinearMap.ext_on (EllTwo.dense_span_pairing (Equiv.refl (P × Q))) ?_
  rintro _ ⟨⟨u, v⟩, rfl⟩
  show EllTwo.amp _ x (EllTwo.amp _ y (EllTwo.pairing (Equiv.refl _) u v)) =
    EllTwo.amp _ y (EllTwo.amp _ x (EllTwo.pairing (Equiv.refl _) u v))
  rw [amp_swap_pairing, EllTwo.amp_pairing, EllTwo.amp_pairing, amp_swap_pairing]

/-- What commutes with the operators on both factors is a scalar. -/
theorem exists_eq_smul_one_of_amp [Nonempty P] [Nonempty Q]
    (T : GroupL2 (P × Q) →L[ℂ] GroupL2 (P × Q))
    (h1 : ∀ x, EllTwo.amp (Equiv.refl (P × Q)) x * T = T * EllTwo.amp (Equiv.refl (P × Q)) x)
    (h2 : ∀ y, EllTwo.amp (Equiv.prodComm Q P) y * T = T * EllTwo.amp (Equiv.prodComm Q P) y) :
    ∃ c : ℂ, T = c • 1 := by
  obtain ⟨y, hy⟩ := EllTwo.exists_amp_swap_eq (Equiv.refl (P × Q)) T h1
  obtain ⟨c, hc⟩ := exists_eq_smul_one_of_commute_rankOne y fun u v =>
    EllTwo.amp_injective (Equiv.prodComm Q P) (by
      have h := h2 (InnerProductSpace.rankOne ℂ u v)
      rw [← hy] at h
      exact (map_mul _ _ _).trans (h.trans (map_mul _ _ _).symm))
  refine ⟨c, ?_⟩
  rw [← hy, hc]
  exact (map_smul (EllTwo.amp (Equiv.prodComm Q P)) c 1).trans (congrArg (c • ·) (map_one _))

end Pairs

omit [CompleteSpace H] [CompleteSpace L] in
/-- The rest, as a subspace. -/
abbrev restIncl (V : H →ₗᵢ[ℝ] L) : Rest V →ₗᵢ[ℝ] L := Submodule.subtypeₗᵢ _

/-- The adjoint of the inclusion of the rest gives the component in the rest. -/
theorem coproj_restIncl (V : H →ₗᵢ[ℝ] L) (k : L) : coproj (restIncl V) k = rest V k := by
  refine ext_inner_right ℝ fun g => ?_
  rw [ContinuousLinearMap.adjoint_inner_left]
  show ⟪k, (g : L)⟫_ℝ = ⟪(rest V k : L), (g : L)⟫_ℝ
  conv_lhs => rw [← apply_coproj_add_rest V k, inner_add_left, inner_apply_rest, zero_add]

/-- The operators of the rest act on the second factor. -/
theorem quant_restIncl (V : H →ₗᵢ[ℝ] L) (y : Fock (Rest V) →L[ℂ] Fock (Rest V)) :
    quant (restIncl V) y = (factor V).conjStarAlgEquiv
      (EllTwo.amp (Equiv.prodComm (Index (Rest V)) (Index H)) y) := ext_exponential fun k k' => by
  show _ = ⟪_, factor V (EllTwo.amp _ y ((factor V).symm (exponential k')))⟫_ℂ
  rw [inner_quant, exponential_eq V k, exponential_eq V k', LinearIsometryEquiv.symm_apply_apply,
    LinearIsometryEquiv.inner_map_map, amp_swap_pairing, EllTwo.inner_pairing,
    inner_exponential, coproj_restIncl, coproj_restIncl, inner_rest, sub_sub_cancel, mul_comm]

/-- **Isometries with orthogonal images act by commuting operators.** -/
theorem quant_commute (V : H →ₗᵢ[ℝ] L) (W : K →ₗᵢ[ℝ] L) (h : ∀ f g, ⟪V f, W g⟫_ℝ = 0)
    (x : Fock H →L[ℂ] Fock H) (y : Fock K →L[ℂ] Fock K) :
    quant V x * quant W y = quant W y * quant V x := by
  let W' : K →ₗᵢ[ℝ] Rest V :=
    ⟨W.toLinearMap.codRestrict _ fun g => (Submodule.mem_orthogonal _ _).2 (by
      rintro _ ⟨f, rfl⟩; exact h f g), fun g => W.norm_map g⟩
  have hW : quant W y = quant (restIncl V) (quant W' y) := by
    rw [← quant_comp]
    rfl
  rw [hW, quant_restIncl]
  exact (map_mul (factor V).conjStarAlgEquiv _ _).symm.trans
    ((congrArg _ (amp_mul_amp_swap x (quant W' y))).trans (map_mul _ _ _))

omit [CompleteSpace H] in
/-- An isometry into the image of another factors through it. -/
theorem exists_comp_eq (V : H →ₗᵢ[ℝ] L) (W : K →ₗᵢ[ℝ] L) (h : ∀ f, ∃ g, W g = V f) :
    ∃ U : H →ₗᵢ[ℝ] K, W.comp U = V := by
  have hW : ∀ f, W (coproj W (V f)) = V f := fun f => by
    obtain ⟨g, hg⟩ := h f
    rw [← hg, coproj_apply]
  refine ⟨⟨(coproj W).toLinearMap ∘ₗ V.toLinearMap, fun f => ?_⟩, LinearIsometry.ext hW⟩
  exact (W.norm_map _).symm.trans ((congrArg norm (hW f)).trans (V.norm_map f))

omit [CompleteSpace H] in
/-- Exponential vectors are nonzero. -/
theorem exponential_ne_zero (f : H) : exponential f ≠ 0 := fun h => by
  have h' := inner_exponential f f
  rw [h, inner_zero_left] at h'
  exact (Real.exp_pos _).ne (by exact_mod_cast h')

instance : Nonempty (Index H) := not_isEmpty_iff.1 fun _ =>
  exponential_ne_zero (0 : H) (lp.ext (funext fun i => isEmptyElim i))

/-- What commutes with the operators of an image and of its complement is a scalar. -/
theorem exists_eq_smul_one (V : H →ₗᵢ[ℝ] L) (T : Fock L →L[ℂ] Fock L)
    (h1 : ∀ x, quant V x * T = T * quant V x)
    (h2 : ∀ y, quant (restIncl V) y * T = T * quant (restIncl V) y) : ∃ c : ℂ, T = c • 1 := by
  let e := (factor V).conjStarAlgEquiv
  obtain ⟨c, hc⟩ := exists_eq_smul_one_of_amp (e.symm T)
    (fun x => by
      have h := congrArg e.symm (h1 x)
      rw [map_mul, map_mul] at h
      rwa [show e.symm (quant V x) = EllTwo.amp (Equiv.refl _) x from e.symm_apply_apply _] at h)
    fun y => by
      have h := congrArg e.symm (h2 y)
      rw [map_mul, map_mul, quant_restIncl] at h
      rwa [show e.symm (e (EllTwo.amp (Equiv.prodComm _ _) y)) = EllTwo.amp (Equiv.prodComm _ _) y
        from e.symm_apply_apply _] at h
  refine ⟨c, ?_⟩
  rw [← e.apply_symm_apply T, hc]
  exact (map_smul e c 1).trans (congrArg (c • ·) (map_one e))

/-- The isometry of Fock spaces of an isometry. -/
def fockMap (V : H →ₗᵢ[ℝ] L) : Fock H →ₗᵢ[ℂ] Fock L where
  toLinearMap := (factor V).toLinearEquiv.toLinearMap ∘ₗ
    (EllTwo.pairing (Equiv.refl (Index H × Index (Rest V)))).flip (exponential 0)
  norm_map' ξ := by
    have h0 : ‖(exponential 0 : Fock (Rest V))‖ = 1 := by
      rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), inner_exponential]
      simp
    show ‖factor V (EllTwo.pairing (Equiv.refl _) ξ (exponential 0))‖ = ‖ξ‖
    rw [LinearIsometryEquiv.norm_map, norm_eq_sqrt_re_inner (𝕜 := ℂ), EllTwo.inner_pairing,
      inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, h0]
    norm_cast
    simp

/-- The isometry of Fock spaces takes exponential vectors to exponential vectors. -/
theorem fockMap_exponential (V : H →ₗᵢ[ℝ] L) (f : H) :
    fockMap V (exponential f) = exponential (V f) :=
  (factor_pairing V f 0).trans (by simp)

/-- **An isometry onto its target acts by a unitary.** -/
theorem exists_unitary_quant_eq (V : H →ₗᵢ[ℝ] H) (hV : Function.Surjective V) :
    ∃ U : Fock H →L[ℂ] Fock H, star U * U = 1 ∧ U * star U = 1 ∧
      ∀ x, quant V x = U * x * star U := by
  let U := (fockMap V).toContinuousLinearMap
  have hU : star U * U = 1 := ContinuousLinearMap.ext fun ξ => ext_inner_right ℂ fun η => by
    show ⟪ContinuousLinearMap.adjoint U (U ξ), η⟫_ℂ = ⟪ξ, η⟫_ℂ
    rw [ContinuousLinearMap.adjoint_inner_left]
    exact (fockMap V).inner_map_map ξ η
  have hUe : ∀ k, star U (exponential (V k)) = exponential k := fun k => by
    rw [← fockMap_exponential]
    exact congrArg (fun T : Fock H →L[ℂ] Fock H => T (exponential k)) hU
  refine ⟨U, hU, ext_exponential fun k k' => ?_, fun x => ext_exponential fun k k' => ?_⟩
  · obtain ⟨f, rfl⟩ := hV k'
    show ⟪_, U (star U (exponential (V f)))⟫_ℂ = _
    rw [hUe]
    exact congrArg _ (fockMap_exponential V f)
  · obtain ⟨f, rfl⟩ := hV k
    obtain ⟨f', rfl⟩ := hV k'
    rw [inner_quant, coproj_apply, coproj_apply, V.inner_map_map, sub_self, Real.exp_zero,
      Complex.ofReal_one, mul_one]
    show _ = ⟪_, U (x (star U (exponential (V f'))))⟫_ℂ
    rw [hUe, ← ContinuousLinearMap.adjoint_inner_left U]
    exact congrArg (fun v => ⟪v, x (exponential f')⟫_ℂ) (hUe f).symm

/-- An isometry that misses a direction does not reach all operators. -/
theorem not_surjective_quant (V : H →ₗᵢ[ℝ] L) {k : L} (hk : k ≠ 0) (h : ∀ f, ⟪V f, k⟫_ℝ = 0) :
    ¬ Function.Surjective (quant V) := fun hs => by
  obtain ⟨x, hx⟩ := hs (InnerProductSpace.rankOne ℂ (exponential 0) (exponential 0))
  have h0 : coproj V k = 0 := ext_inner_left ℝ fun f => by
    rw [ContinuousLinearMap.adjoint_inner_right, inner_zero_right]
    exact h f
  have e1 := inner_quant V x 0 0
  have e2 := inner_quant V x k k
  rw [hx, InnerProductSpace.rankOne_apply, inner_smul_right] at e1 e2
  simp only [inner_exponential, h0, map_zero, inner_zero_left, inner_zero_right, sub_zero,
    Real.exp_zero, Complex.ofReal_one, mul_one] at e1 e2
  rw [← e1, one_mul] at e2
  have e3 : Real.exp ⟪k, k⟫_ℝ = 1 := by exact_mod_cast e2.symm
  exact hk (inner_self_eq_zero.1 ((Real.exp_eq_one_iff _).1 e3))

/-! ### Continuity -/

section Limit

variable {V : ℕ → H →ₗᵢ[ℝ] L} {W : H →ₗᵢ[ℝ] L} {ξ η : Fock L}

/-- A coefficient of second quantisation converges uniformly on the unit ball. -/
def Converges (V : ℕ → H →ₗᵢ[ℝ] L) (W : H →ₗᵢ[ℝ] L) (ξ η : Fock L) : Prop :=
  ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ x : Fock H →L[ℂ] Fock H, ‖x‖ ≤ 1 →
    ‖⟪ξ, quant (V n) x η⟫_ℂ - ⟪ξ, quant W x η⟫_ℂ‖ ≤ ε

/-- The convergence of a coefficient is symmetric in the two vectors. -/
theorem Converges.swap (h : Converges V W ξ η) : Converges V W η ξ := fun ε hε =>
  (h ε hε).mono fun n hn x hx => by
    have key : ∀ U : H →ₗᵢ[ℝ] L, ⟪η, quant U x ξ⟫_ℂ = starRingEnd ℂ ⟪ξ, quant U (star x) η⟫_ℂ :=
      fun U => by
        rw [map_star, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
          inner_conj_symm]
    rw [key, key, ← map_sub, RCLike.norm_conj]
    exact hn (star x) ((norm_star x).trans_le hx)

/-- A coefficient that converges at the exponential vectors converges at all vectors. -/
theorem converges_of_exponential (h : ∀ k, Converges V W ξ (exponential k)) :
    Converges V W ξ η := by
  have hs : ∀ v ∈ Submodule.span ℂ (Set.range (exponential : L → Fock L)), Converges V W ξ v :=
    fun v hv => by
      induction hv using Submodule.span_induction with
      | mem v hv => obtain ⟨k, rfl⟩ := hv; exact h k
      | zero => exact fun ε hε => Eventually.of_forall fun n x _ => by simpa using hε.le
      | add a b _ _ ha hb =>
        refine fun ε hε => ((ha _ (half_pos hε)).and (hb _ (half_pos hε))).mono fun n hn x hx => ?_
        rw [map_add, map_add, inner_add_right, inner_add_right, add_sub_add_comm]
        exact (norm_add_le _ _).trans ((add_le_add (hn.1 x hx) (hn.2 x hx)).trans_eq (add_halves ε))
      | smul c a _ ha =>
        refine fun ε hε => (ha (ε / (‖c‖ + 1)) (by positivity)).mono fun n hn x hx => ?_
        rw [map_smul, map_smul, inner_smul_right, inner_smul_right, ← mul_sub, norm_mul]
        refine (mul_le_mul_of_nonneg_left (hn x hx) (norm_nonneg c)).trans ?_
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]
        nlinarith [norm_nonneg c]
  intro ε hε
  obtain ⟨v, hv, hd⟩ := Metric.dense_iff.1 dense_span_exponential η (ε / (3 * (‖ξ‖ + 1)))
    (by positivity)
  refine (hs v hd (ε / 3) (by positivity)).mono fun n hn x hx => ?_
  have hb : ∀ U : H →ₗᵢ[ℝ] L, ‖⟪ξ, quant U x (η - v)⟫_ℂ‖ ≤ ε / 3 := fun U => by
    refine (norm_inner_le_norm _ _).trans ?_
    have h1 : ‖quant U x (η - v)‖ ≤ ε / (3 * (‖ξ‖ + 1)) := by
      refine (ContinuousLinearMap.le_of_opNorm_le _ ((norm_quant_le U x).trans hx) _).trans ?_
      rw [one_mul, ← dist_eq_norm, dist_comm]
      exact (Metric.mem_ball.1 hv).le
    refine (mul_le_mul_of_nonneg_left h1 (norm_nonneg ξ)).trans ?_
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [norm_nonneg ξ]
  have he : ∀ U : H →ₗᵢ[ℝ] L, ⟪ξ, quant U x η⟫_ℂ = ⟪ξ, quant U x (η - v)⟫_ℂ + ⟪ξ, quant U x v⟫_ℂ :=
    fun U => by rw [← inner_add_right, ← map_add, sub_add_cancel]
  rw [he (V n), he W]
  calc _ = ‖⟪ξ, quant (V n) x (η - v)⟫_ℂ - ⟪ξ, quant W x (η - v)⟫_ℂ +
        (⟪ξ, quant (V n) x v⟫_ℂ - ⟪ξ, quant W x v⟫_ℂ)‖ := by ring_nf
    _ ≤ ε / 3 + ε / 3 + ε / 3 := (norm_add_le _ _).trans
        (add_le_add ((norm_sub_le _ _).trans (add_le_add (hb _) (hb _))) (hn x hx))
    _ = ε := by ring

/-- The coefficient of two vectors, as a functional of the operator. -/
def vectorForm {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (p : E × E) :
    (E →L[ℂ] E) →L[ℂ] ℂ :=
  (innerSL ℂ p.1).comp (ContinuousLinearMap.apply ℂ E p.2)

/-- The coefficient of two vectors depends continuously on the vectors. -/
theorem continuous_vectorForm {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] :
    Continuous (vectorForm : E × E → (E →L[ℂ] E) →L[ℂ] ℂ) :=
  ((innerSL ℂ).continuous.comp continuous_fst).clm_comp
    ((ContinuousLinearMap.apply ℂ E).continuous.comp continuous_snd)

/-- **Second quantisation is continuous**: if the adjoints of isometries converge at every vector,
its coefficients converge uniformly on the unit ball. -/
theorem eventually_inner_quant
    (h : ∀ k, Tendsto (fun n => coproj (V n) k) atTop (𝓝 (coproj W k))) (ξ η : Fock L) :
    Converges V W ξ η := by
  refine converges_of_exponential fun k => (converges_of_exponential fun k' => ?_).swap
  let F : H × H → (Fock H →L[ℂ] Fock H) →L[ℂ] ℂ := fun p =>
    (Real.exp (⟪k, k'⟫_ℝ - ⟪p.1, p.2⟫_ℝ) : ℂ) • vectorForm (exponential p.1, exponential p.2)
  have he : Continuous fun p : H × H => (Real.exp (⟪k, k'⟫_ℝ - ⟪p.1, p.2⟫_ℝ) : ℂ) := by fun_prop
  have hF : Continuous F := he.smul (continuous_vectorForm.comp
    ((continuous_exponential.comp continuous_fst).prodMk
      (continuous_exponential.comp continuous_snd)))
  have hlim := (hF.tendsto _).comp ((h k).prodMk_nhds (h k'))
  have hU : ∀ (U : H →ₗᵢ[ℝ] L) x, ⟪exponential k, quant U x (exponential k')⟫_ℂ =
      F (coproj U k, coproj U k') x := fun U x => (inner_quant U x k k').trans (mul_comm _ _)
  intro ε hε
  refine (((tendsto_iff_norm_sub_tendsto_zero (E := (Fock H →L[ℂ] Fock H) →L[ℂ] ℂ)).1
    hlim).eventually_le_const hε).mono fun n hn x hx => ?_
  rw [hU, hU]
  exact (ContinuousLinearMap.le_of_opNorm_le _ hn x).trans (mul_le_of_le_one_right hε.le hx)

end Limit

/-! ### Normality -/

/-- Second quantisation keeps normal families of operators normal. -/
theorem isNormalMap_quant_comp {Z : Type} [NormedAddCommGroup Z] [InnerProductSpace ℂ Z]
    [CompleteSpace Z] (V : H →ₗᵢ[ℝ] L) (U : Z ≃ₗᵢ[ℂ] Fock H) (M : VonNeumannAlgebra Z) :
    IsNormalMap fun x : M.toStarSubalgebra => quant V (U.conjStarAlgEquiv x.1) := by
  refine isNormalMap_of_dense _ (fun x => (norm_quant_le V _).trans
    (NonUnitalStarAlgHom.norm_apply_le U.conjStarAlgEquiv x.1)) dense_span_exponential fun x _ => ?_
  rintro _ ⟨k', rfl⟩ _ ⟨k, rfl⟩
  have h : ∀ y : M.toStarSubalgebra, ⟪exponential k, quant V (U.conjStarAlgEquiv y.1)
      (exponential k')⟫_ℂ = ⟪U.symm (exponential (coproj V k)),
        y.1 (U.symm (exponential (coproj V k')))⟫_ℂ *
          Real.exp (⟪k, k'⟫_ℝ - ⟪coproj V k, coproj V k'⟫_ℝ) := fun y => by
    rw [inner_quant, ← U.inner_map_map, U.apply_symm_apply]
    rfl
  simp only [h]
  refine Tendsto.mul_const _ (Tendsto.mono_left ?_ inf_le_left)
  exact ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto.1
    (tendsto_comap (f := (toWOT : M.toStarSubalgebra → Z →WOT[ℂ] Z))) _ _

/-- **Second quantisation is normal.** -/
theorem isNormalMap_quant (V : H →ₗᵢ[ℝ] L) (M : VonNeumannAlgebra (Fock H)) :
    IsNormalMap fun x : M.toStarSubalgebra => quant V x.1 :=
  isNormalMap_quant_comp V (LinearIsometryEquiv.refl ℂ (Fock H)) M

/-- Conjugation by a unitary keeps it normal. -/
theorem isNormalMap_conj_quant {Z : Type} [NormedAddCommGroup Z] [InnerProductSpace ℂ Z]
    [CompleteSpace Z] (V : H →ₗᵢ[ℝ] L) (U : Fock L ≃ₗᵢ[ℂ] Z) (M : VonNeumannAlgebra (Fock H)) :
    IsNormalMap fun x : M.toStarSubalgebra => U.conjStarAlgEquiv (quant V x.1) := by
  have h := (isNormalMap_quant V M).compress (U.symm.toContinuousLinearEquiv : Z →L[ℂ] Fock L)
    U.symm.toLinearIsometry.norm_toContinuousLinearMap_le
  rwa [U.symm.adjoint_eq_symm] at h

/-! ### The orthogonal sum -/

variable (H K) in
/-- The first summand. -/
def inl : H →ₗᵢ[ℝ] WithLp 2 (H × K) where
  toLinearMap := (WithLp.linearEquiv 2 ℝ (H × K)).symm.toLinearMap ∘ₗ LinearMap.inl ℝ H K
  norm_map' f := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2]
    simp

variable (H K) in
/-- The second summand. -/
def inr : K →ₗᵢ[ℝ] WithLp 2 (H × K) where
  toLinearMap := (WithLp.linearEquiv 2 ℝ (H × K)).symm.toLinearMap ∘ₗ LinearMap.inr ℝ H K
  norm_map' f := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2]
    simp

omit [CompleteSpace H] [CompleteSpace K] in
/-- A vector of the orthogonal sum is the sum of its two components. -/
theorem inl_fst_add_inr_snd (p : WithLp 2 (H × K)) : inl H K p.fst + inr H K p.snd = p :=
  WithLp.ofLp_injective 2 (Prod.ext (add_zero _) (zero_add _))

omit [CompleteSpace H] [CompleteSpace K] in
/-- The two summands are orthogonal. -/
theorem inner_inl_inr (f : H) (g : K) : ⟪inl H K f, inr H K g⟫_ℝ = 0 := by
  rw [WithLp.prod_inner_apply]
  show ⟪f, (0 : H)⟫_ℝ + ⟪(0 : K), g⟫_ℝ = 0
  simp

/-- The adjoint of the inclusion of the first summand gives the first component. -/
theorem coproj_inl (p : WithLp 2 (H × K)) : coproj (inl H K) p = p.fst := by
  refine ext_inner_right ℝ fun g => ?_
  rw [ContinuousLinearMap.adjoint_inner_left]
  show ⟪p.fst, g⟫_ℝ + ⟪p.snd, (0 : K)⟫_ℝ = _
  rw [inner_zero_right, add_zero]

/-- The adjoint of the inclusion of the second summand gives the second component. -/
theorem coproj_inr (p : WithLp 2 (H × K)) : coproj (inr H K) p = p.snd := by
  refine ext_inner_right ℝ fun g => ?_
  rw [ContinuousLinearMap.adjoint_inner_left]
  show ⟪p.fst, (0 : H)⟫_ℝ + ⟪p.snd, g⟫_ℝ = _
  rw [inner_zero_right, zero_add]

variable (H K) in
/-- The Fock space of an orthogonal sum is a tensor product. -/
def sumFactor : HilbertTensor (Fock H) (Fock K) ≃ₗᵢ[ℂ] Fock (WithLp 2 (H × K)) :=
  (exists_factorisation (inl H K) (inr H K) inner_inl_inr
    fun p => ⟨p.fst, p.snd, inl_fst_add_inr_snd p⟩).choose

omit [CompleteSpace H] [CompleteSpace K] in
/-- The tensor product of the exponential vectors of `f` and `g` is that of their sum. -/
theorem sumFactor_tensorVector (f : H) (g : K) :
    sumFactor H K (tensorVector (exponential f) (exponential g)) =
      exponential (inl H K f + inr H K g) :=
  (exists_factorisation (inl H K) (inr H K) inner_inl_inr
    fun p => ⟨p.fst, p.snd, inl_fst_add_inr_snd p⟩).choose_spec f g

omit [CompleteSpace H] [CompleteSpace K] in
/-- The exponential vector of a vector of the orthogonal sum is the tensor product of those of its
components. -/
theorem exponential_sum (p : WithLp 2 (H × K)) : exponential p =
    sumFactor H K (tensorVector (exponential p.fst) (exponential p.snd)) := by
  rw [sumFactor_tensorVector, inl_fst_add_inr_snd]

/-- The first summand acts on the first factor. -/
theorem quant_inl (x : Fock H →L[ℂ] Fock H) :
    quant (inl H K) x = (sumFactor H K).conjStarAlgEquiv (leftAmp x) :=
  ext_exponential fun p p' => by
    show _ = ⟪_, sumFactor H K (leftAmp x ((sumFactor H K).symm (exponential p')))⟫_ℂ
    rw [inner_quant, exponential_sum p, exponential_sum p', LinearIsometryEquiv.symm_apply_apply,
      LinearIsometryEquiv.inner_map_map, leftAmp_tensorVector, HilbertTensor.inner_tensorVector,
      inner_exponential, coproj_inl, coproj_inl, WithLp.prod_inner_apply]
    congr 3
    exact add_sub_cancel_left _ _

/-- The second summand acts on the second factor. -/
theorem quant_inr (y : Fock K →L[ℂ] Fock K) :
    quant (inr H K) y = (sumFactor H K).conjStarAlgEquiv (rightAmp y) :=
  ext_exponential fun p p' => by
    show _ = ⟪_, sumFactor H K (rightAmp y ((sumFactor H K).symm (exponential p')))⟫_ℂ
    rw [inner_quant, exponential_sum p, exponential_sum p', LinearIsometryEquiv.symm_apply_apply,
      LinearIsometryEquiv.inner_map_map, rightAmp_tensorVector, HilbertTensor.inner_tensorVector,
      inner_exponential, coproj_inr, coproj_inr, WithLp.prod_inner_apply, mul_comm]
    congr 3
    exact add_sub_cancel_right _ _

/-- Two isometries with orthogonal images, together. -/
def join (V : H →ₗᵢ[ℝ] L) (W : K →ₗᵢ[ℝ] L) (h : ∀ f g, ⟪V f, W g⟫_ℝ = 0) :
    WithLp 2 (H × K) →ₗᵢ[ℝ] L where
  toLinearMap := (V.toLinearMap.coprod W.toLinearMap) ∘ₗ
    (WithLp.linearEquiv 2 ℝ (H × K)).toLinearMap
  norm_map' p := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2]
    show ‖V p.fst + W p.snd‖ ^ 2 = _
    rw [norm_add_sq_real, h, V.norm_map, W.norm_map]
    ring

omit [CompleteSpace H] [CompleteSpace K] [CompleteSpace L] in
/-- The joint isometry is the first isometry on the first summand. -/
theorem join_comp_inl (V : H →ₗᵢ[ℝ] L) (W : K →ₗᵢ[ℝ] L) (h : ∀ f g, ⟪V f, W g⟫_ℝ = 0) :
    (join V W h).comp (inl H K) = V := LinearIsometry.ext fun f => by
  show V f + W 0 = V f
  rw [map_zero, add_zero]

omit [CompleteSpace H] [CompleteSpace K] [CompleteSpace L] in
/-- The joint isometry is the second isometry on the second summand. -/
theorem join_comp_inr (V : H →ₗᵢ[ℝ] L) (W : K →ₗᵢ[ℝ] L) (h : ∀ f g, ⟪V f, W g⟫_ℝ = 0) :
    (join V W h).comp (inr H K) = W := LinearIsometry.ext fun g => by
  show V 0 + W g = W g
  rw [map_zero, zero_add]

/-- Two isometries with orthogonal images, acting together on the tensor product. -/
def joinHom (V : H →ₗᵢ[ℝ] L) (W : K →ₗᵢ[ℝ] L) (h : ∀ f g, ⟪V f, W g⟫_ℝ = 0) :
    (HilbertTensor (Fock H) (Fock K) →L[ℂ] HilbertTensor (Fock H) (Fock K)) →⋆ₐ[ℂ]
      (Fock L →L[ℂ] Fock L) :=
  (quant (join V W h)).comp ((sumFactor H K).conjStarAlgEquiv : _ →⋆ₐ[ℂ] _)

/-- The joint action is that of the joint isometry, on the Fock space of the orthogonal sum. -/
theorem joinHom_apply (V : H →ₗᵢ[ℝ] L) (W : K →ₗᵢ[ℝ] L) (h : ∀ f g, ⟪V f, W g⟫_ℝ = 0)
    (z : HilbertTensor (Fock H) (Fock K) →L[ℂ] HilbertTensor (Fock H) (Fock K)) :
    joinHom V W h z = quant (join V W h) ((sumFactor H K).conjStarAlgEquiv z) := rfl

/-- On operators of the first factor the joint action is that of the first isometry. -/
theorem joinHom_leftAmp (V : H →ₗᵢ[ℝ] L) (W : K →ₗᵢ[ℝ] L) (h : ∀ f g, ⟪V f, W g⟫_ℝ = 0)
    (x : Fock H →L[ℂ] Fock H) : joinHom V W h (leftAmp x) = quant V x := by
  rw [joinHom_apply, ← quant_inl, ← quant_comp, join_comp_inl]

/-- On operators of the second factor the joint action is that of the second isometry. -/
theorem joinHom_rightAmp (V : H →ₗᵢ[ℝ] L) (W : K →ₗᵢ[ℝ] L) (h : ∀ f g, ⟪V f, W g⟫_ℝ = 0)
    (y : Fock K →L[ℂ] Fock K) : joinHom V W h (rightAmp y) = quant W y := by
  rw [joinHom_apply, ← quant_inr, ← quant_comp, join_comp_inr]

/-- The joint action is normal. -/
theorem isNormalMap_joinHom (V : H →ₗᵢ[ℝ] L) (W : K →ₗᵢ[ℝ] L) (h : ∀ f g, ⟪V f, W g⟫_ℝ = 0)
    (M : VonNeumannAlgebra (HilbertTensor (Fock H) (Fock K))) :
    IsNormalMap fun z : M.toStarSubalgebra => joinHom V W h z.1 :=
  isNormalMap_quant_comp (join V W h) (sumFactor H K) M

/-- Conjugation by the inverse of a unitary undoes conjugation by it. -/
theorem conj_symm_trans {X Y Z : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    [CompleteSpace X] [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
    [NormedAddCommGroup Z] [InnerProductSpace ℂ Z] [CompleteSpace Z] (e : X ≃ₗᵢ[ℂ] Y)
    (f : X ≃ₗᵢ[ℂ] Z) (z : X →L[ℂ] X) :
    (e.symm.trans f).conjStarAlgEquiv (e.conjStarAlgEquiv z) = f.conjStarAlgEquiv z :=
  ContinuousLinearMap.ext fun v => by simp

/-- The isometry that sends two halves to the two summands, each along `V`. -/
def halves {M : Type} [NormedAddCommGroup M] [InnerProductSpace ℝ M] (V : M →ₗᵢ[ℝ] H)
    (σ τ : M →ₗᵢ[ℝ] L) (h : ∀ f g, ⟪σ f, τ g⟫_ℝ = 0) (hs : ∀ l, ∃ f g, σ f + τ g = l) :
    L →ₗᵢ[ℝ] WithLp 2 (H × H) :=
  (join ((inl H H).comp V) ((inr H H).comp V) fun _ _ => inner_inl_inr _ _).comp
    (LinearIsometryEquiv.ofSurjective (join σ τ h) fun l => by
      obtain ⟨f, g, rfl⟩ := hs l
      exact ⟨WithLp.toLp 2 (f, g), rfl⟩).symm.toLinearIsometry

omit [CompleteSpace H] [CompleteSpace L] in
/-- The values of the isometry of two halves: `V` is applied to each half. -/
theorem halves_add {M : Type} [NormedAddCommGroup M] [InnerProductSpace ℝ M] (V : M →ₗᵢ[ℝ] H)
    (σ τ : M →ₗᵢ[ℝ] L) (h : ∀ f g, ⟪σ f, τ g⟫_ℝ = 0) (hs : ∀ l, ∃ f g, σ f + τ g = l) (f g : M) :
    halves V σ τ h hs (σ f + τ g) = inl H H (V f) + inr H H (V g) :=
  congrArg (join ((inl H H).comp V) ((inr H H).comp V) fun _ _ => inner_inl_inr _ _)
    ((LinearIsometryEquiv.symm_apply_eq _).2 rfl : _ = WithLp.toLp 2 (f, g))

/-- **The two halves of an orthogonal sum act on the two factors of a square**, each along an
isometry. -/
theorem exists_doubleHom {M : Type} [NormedAddCommGroup M] [InnerProductSpace ℝ M]
    [CompleteSpace M] (V : M →ₗᵢ[ℝ] H) (σ τ : M →ₗᵢ[ℝ] L) (h : ∀ f g, ⟪σ f, τ g⟫_ℝ = 0)
    (hs : ∀ l, ∃ f g, σ f + τ g = l) :
    ∃ Φ : (Fock L →L[ℂ] Fock L) →⋆ₐ[ℂ]
        (GroupL2 (Index H × Index H) →L[ℂ] GroupL2 (Index H × Index H)),
      (∀ N : VonNeumannAlgebra (Fock L), IsNormalMap fun z : N.toStarSubalgebra => Φ z.1) ∧
        (∀ x, Φ (quant σ x) = EllTwo.amp (Equiv.refl _) (quant V x)) ∧
          ∀ y, Φ (quant τ y) = EllTwo.amp (Equiv.prodComm _ _) (quant V y) := by
  have hσ : (halves V σ τ h hs).comp σ = (inl H H).comp V := LinearIsometry.ext fun f => by
    simpa using halves_add V σ τ h hs f 0
  have hτ : (halves V σ τ h hs).comp τ = (inr H H).comp V := LinearIsometry.ext fun g => by
    simpa using halves_add V σ τ h hs 0 g
  let W : Fock (WithLp 2 (H × H)) ≃ₗᵢ[ℂ] GroupL2 (Index H × Index H) :=
    (sumFactor H H).symm.trans (EllTwo.splitting (Equiv.refl _))
  have hW : ∀ z, W.conjStarAlgEquiv ((sumFactor H H).conjStarAlgEquiv z) =
      (EllTwo.splitting (Equiv.refl _)).conjStarAlgEquiv z := conj_symm_trans _ _
  refine ⟨(W.conjStarAlgEquiv : _ →⋆ₐ[ℂ] _).comp (quant (halves V σ τ h hs)), fun N => ?_,
    fun x => ?_, fun y => ?_⟩
  · exact isNormalMap_conj_quant (halves V σ τ h hs) W N
  · rw [StarAlgHom.comp_apply, ← quant_comp, hσ, quant_comp, quant_inl]
    exact hW _
  · rw [StarAlgHom.comp_apply, ← quant_comp, hτ, quant_comp, quant_inr]
    exact (hW _).trans (ConformalNet.PairNet.unsplit_rightAmp _)

end FurtherNotions.FockNet
