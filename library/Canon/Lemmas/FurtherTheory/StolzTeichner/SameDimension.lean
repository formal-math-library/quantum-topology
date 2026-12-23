import Canon.Lemmas.FurtherTheory.StolzTeichner.Embedding

/-!
# Embeddings of supermanifolds of the same dimension

An embedding of supermanifolds of the same dimension has, in coordinates, a section on the
functions. So a function that it maps to zero vanishes to every order at each point of the image,
and hence is zero.

## Main results

* `FurtherTheory.CSManifold.Hom.IsEmbedding.isIsoOnto`: an embedding of supermanifolds of the same
  dimension whose image is open is an isomorphism onto its image.
-/

open TopologicalSpace Set Submodule

noncomputable section

universe u

namespace FurtherTheory

section

variable {K A B ι : Type*} [Field K] [Ring A] [Algebra K A] [Ring B] [Algebra K B] [Fintype ι]
  [DecidableEq ι]

/-- Let `Φ` be a homomorphism with a section `Ψ` that respects the values `α` and `β` at two points.
If, up to products of two functions with the value zero, each function is a combination of the
functions `ξ i`, and there are as many independent functions `η i` on the other side, then the
functions that `Φ` maps to zero vanish to every order. -/
theorem mem_ker_pow_of_section {α : A →ₐ[K] K} {β : B →ₐ[K] K} {Φ : A →ₐ[K] B} {Ψ : B →ₐ[K] A}
    (h : ∀ b, Φ (Ψ b) = b) (hβ : ∀ a, β (Φ a) = α a) {ξ : ι → A}
    (hξ : ∀ a, ∃ c : ι → K, a - algebraMap K A (α a) - ∑ i, c i • ξ i ∈
      LinearMap.ker α.toLinearMap ^ 2) {η : ι → B} (hη : ∀ i, β (η i) = 0)
    {e : B →ₗ[K] ι → K} (he : ∀ x y, β x = 0 → β y = 0 → e (x * y) = 0)
    (heη : ∀ i, e (η i) = Pi.single i 1) (n : ℕ) :
    LinearMap.ker Φ.toLinearMap ≤ LinearMap.ker α.toLinearMap ^ (n + 1) := by
  set I := LinearMap.ker α.toLinearMap
  have he2 {a} (ha : a ∈ I ^ 2) : e (Φ a) = 0 := by
    rw [pow_two] at ha
    induction ha using Submodule.mul_induction_on' with
    | mem_mul_mem x hx y hy =>
      rw [map_mul]
      exact he _ _ ((hβ x).trans hx) ((hβ y).trans hy)
    | add x _ y _ hx hy => rw [map_add, map_add, hx, hy, add_zero]
  let T : (ι → K) →ₗ[K] ι → K := e ∘ₗ Φ.toLinearMap ∘ₗ Fintype.linearCombination K ξ
  have hT {a c} (ha : α a = 0) (hc : a - algebraMap K A (α a) - ∑ i, c i • ξ i ∈ I ^ 2) :
      T c = e (Φ a) := by
    rw [ha, map_zero, sub_zero] at hc
    have := he2 hc
    rw [map_sub, map_sub, sub_eq_zero] at this
    exact this.symm
  have hinj : Function.Injective T := LinearMap.injective_iff_surjective.2 fun c => by
    obtain ⟨c', hc'⟩ := hξ (Ψ (∑ i, c i • η i))
    refine ⟨c', (hT ?_ hc').trans ((congrArg e (h _)).trans ?_)⟩
    · simp [← hβ, h, hη]
    · simp [heη, ← Pi.single_smul, Finset.univ_sum_single]
  have h0 {a} (ha : Φ a = 0) : α a = 0 := (hβ a).symm.trans ((congrArg β ha).trans (map_zero β))
  have h2 {a} (ha : Φ a = 0) : a ∈ I ^ 2 := by
    obtain ⟨c, hc⟩ := hξ a
    obtain rfl : c = 0 := hinj ((hT (h0 ha) hc).trans ((congrArg e ha).trans
      ((map_zero e).trans (map_zero T).symm)))
    simpa [h0 ha] using hc
  have hE {n : ℕ} {a : A} (ha : a ∈ I ^ n) : Ψ (Φ a) ∈ I ^ n := by
    have := mem_map_of_mem (f := (Ψ.comp Φ).toLinearMap) ha
    rw [Submodule.map_pow] at this
    refine (pow_le_pow_left' ?_ n : _ ≤ I ^ n) this
    rintro _ ⟨a, ha, rfl⟩
    exact (hβ _).symm.trans ((congrArg β (h _)).trans ((hβ a).trans ha))
  have hsub (a) : Φ (a - Ψ (Φ a)) = 0 := by rw [map_sub, h, sub_self]
  induction n with
  | zero => exact fun a ha => (pow_one I).ge (h0 ha)
  | succ n ih =>
    intro a ha
    suffices key : ∀ a ∈ I ^ n * I, a - Ψ (Φ a) ∈ I ^ (n + 2) by
      have := key a (pow_succ I n ▸ ih ha)
      rwa [show Φ a = 0 from ha, map_zero, sub_zero] at this
    refine fun a ha => Submodule.mul_induction_on ha (fun x hx y hy => ?_) fun x y hx hy => ?_
    · have e : x * y - Ψ (Φ (x * y)) = (x - Ψ (Φ x)) * y + Ψ (Φ x) * (y - Ψ (Φ y)) := by
        simp only [map_mul, sub_mul, mul_sub, sub_add_sub_cancel]
      exact e ▸ add_mem (pow_succ I (n + 1) ▸ mul_mem_mul (ih (hsub x)) hy)
        (pow_add I n 2 ▸ mul_mem_mul (hE hx) (h2 (hsub y)))
    · rw [map_add, map_add, add_sub_add_comm]
      exact add_mem hx hy

end

variable {p q : ℕ} {V : Opens (EuclideanSpace ℝ (Fin p))}

theorem ExteriorAlgebra.ιInv_mul {K W : Type*} [Field K] [AddCommGroup W] [Module K W]
    {x y : ExteriorAlgebra K W} (hx : ExteriorAlgebra.algebraMapInv x = 0)
    (hy : ExteriorAlgebra.algebraMapInv y = 0) : ExteriorAlgebra.ιInv (x * y) = 0 := by
  let : Module Kᵐᵒᵖ W := Module.compHom _ ((RingHom.id K).fromOpposite mul_comm)
  have : IsCentralScalar K W := ⟨fun _ _ => rfl⟩
  let f : ExteriorAlgebra K W →ₐ[K] TrivSqZeroExt K W := ExteriorAlgebra.toTrivSqZeroExt
  have hf (z) : (f z).fst = ExteriorAlgebra.algebraMapInv z := DFunLike.congr_fun
    (f := (TrivSqZeroExt.fstHom K K W).comp f) (g := ExteriorAlgebra.algebraMapInv)
    (ExteriorAlgebra.hom_ext (LinearMap.ext fun v => by simp [f, ExteriorAlgebra.algebraMapInv])) z
  change (f (x * y)).snd = 0
  rw [map_mul, TrivSqZeroExt.snd_mul, hf, hf, hx, hy, zero_smul, MulOpposite.op_zero, zero_smul,
    add_zero]

/-- The value of a function on a superdomain at a point. -/
def bodyAt (v : V) : grassmannFunctions p q V →ₐ[ℂ] ℂ :=
  ExteriorAlgebra.algebraMapInv.comp ((Pi.evalAlgHom ℂ _ v).comp (Subalgebra.val _))

/-- The coordinates of a superdomain that vanish at a point. -/
def coordinateAt (v : V) : Fin p ⊕ Fin q → grassmannFunctions p q V :=
  Sum.elim (fun i => ofSmooth q (coordinate i - algebraMap ℂ _ ((v.1 i : ℝ) : ℂ)))
    fun j => ofGrassmann V (ExteriorAlgebra.ι ℂ (Pi.single j 1))

theorem bodyAt_coordinateAt (v : V) (i : Fin p ⊕ Fin q) : bodyAt v (coordinateAt v i) = 0 := by
  rcases i with i | j
  · change ExteriorAlgebra.algebraMapInv (algebraMap ℂ _ (((v.1 i : ℝ) : ℂ) - (v.1 i : ℝ))) = 0
    rw [sub_self, map_zero, map_zero]
  · change ExteriorAlgebra.algebraMapInv (ExteriorAlgebra.ι ℂ (Pi.single j 1)) = 0
    simp [ExteriorAlgebra.algebraMapInv]

/-- Up to products of two functions that vanish at a point, each function is a combination of the
coordinates. -/
theorem exists_sub_sum_mem (v : V) (a : grassmannFunctions p q V) : ∃ c : Fin p ⊕ Fin q → ℂ,
    a - algebraMap ℂ _ (bodyAt v a) - ∑ i, c i • coordinateAt v i ∈
      LinearMap.ker (bodyAt (q := q) v).toLinearMap ^ 2 := by
  set I := LinearMap.ker (bodyAt (q := q) v).toLinearMap
  have hI (a) : a - algebraMap ℂ _ (bodyAt v a) ∈ I :=
    LinearMap.mem_ker.2 (by simp)
  let T : Subalgebra ℂ (grassmannFunctions p q V) :=
    { carrier := {a | ∃ c : Fin p ⊕ Fin q → ℂ,
        a - algebraMap ℂ _ (bodyAt v a) - ∑ i, c i • coordinateAt v i ∈ I ^ 2}
      mul_mem' := by
        rintro a b ⟨c, hc⟩ ⟨d, hd⟩
        have h2 : (a - algebraMap ℂ _ (bodyAt v a)) * (b - algebraMap ℂ _ (bodyAt v b)) ∈ I ^ 2 :=
          pow_two I ▸ Submodule.mul_mem_mul (hI a) (hI b)
        refine ⟨bodyAt v a • d + bodyAt v b • c, ?_⟩
        convert add_mem (add_mem (smul_mem _ (bodyAt v a) hd) (smul_mem _ (bodyAt v b) hc)) h2
          using 1
        simp only [Pi.add_apply, Pi.smul_apply, add_smul, smul_eq_mul, mul_smul,
          Finset.sum_add_distrib, ← Finset.smul_sum, Algebra.algebraMap_eq_smul_one, smul_sub,
          sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, map_mul]
        rw [smul_comm (bodyAt v b) (bodyAt v a)]
        abel
      add_mem' := by
        rintro a b ⟨c, hc⟩ ⟨d, hd⟩
        refine ⟨c + d, ?_⟩
        convert add_mem hc hd using 1
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, map_add]
        abel
      algebraMap_mem' := fun z => ⟨0, by simp [AlgHom.commutes]⟩ }
  have hT (i) (b : grassmannFunctions p q V) : coordinateAt v i * b ∈ T := by
    refine ⟨bodyAt v b • Pi.single i 1, ?_⟩
    have h := Submodule.mul_mem_mul (show coordinateAt v i ∈ I from bodyAt_coordinateAt v i) (hI b)
    convert (pow_two I).ge h using 1
    rw [map_mul, bodyAt_coordinateAt, zero_mul, map_zero, sub_zero, Finset.sum_eq_single i]
    · simp [mul_sub, Algebra.algebraMap_eq_smul_one]
    · intro j _ hj
      simp [hj]
    · simp
  have hs (f : smoothFunctions V) : ofSmooth q f ∈ T := by
    obtain ⟨g, hg⟩ := exists_eq_add_sum f v
    rw [hg, map_add, AlgHom.commutes, map_sum]
    exact T.add_mem (T.algebraMap_mem _) (T.sum_mem fun i _ =>
      (map_mul (ofSmooth q) _ (g i)).symm ▸ hT (.inl i) _)
  have hg (w : ExteriorAlgebra ℂ (Fin q → ℂ)) : ofGrassmann V w ∈ T := by
    induction w using ExteriorAlgebra.induction with
    | algebraMap r => exact (AlgHom.commutes (ofGrassmann V) r).symm ▸ T.algebraMap_mem r
    | ι x =>
      rw [← (Pi.basisFun ℂ (Fin q)).sum_repr x, map_sum, map_sum]
      refine T.sum_mem fun j _ => ?_
      rw [map_smul, map_smul, Pi.basisFun_apply]
      exact T.smul_mem (mul_one (coordinateAt v (.inr j)) ▸ hT (.inr j) 1 :
        coordinateAt v (.inr j) ∈ T) _
    | mul a b ha hb => exact (map_mul (ofGrassmann V) a b).symm ▸ T.mul_mem ha hb
    | add a b ha hb => exact (map_add (ofGrassmann V) a b).symm ▸ T.add_mem ha hb
  obtain ⟨x, rfl⟩ := (tensorEquiv q V).surjective a
  induction x with
  | zero => exact (map_zero (tensorEquiv q V)).symm ▸ T.zero_mem
  | tmul f w => exact tensorEquiv_tmul (q := q) f w ▸ T.mul_mem (hs f) (hg w)
  | add x y hx hy => exact (map_add (tensorEquiv q V) x y).symm ▸ T.add_mem hx hy

/-- The derivatives of a function on a superdomain at a point. -/
def derivativeAt (v : V) : grassmannFunctions p q V →ₗ[ℂ] Fin p ⊕ Fin q → ℂ :=
  LinearMap.pi (Sum.elim
    (fun i => LinearMap.proj v ∘ₗ (smoothFunctions V).val.toLinearMap ∘ₗ partialDeriv i ∘ₗ
      applyForm ExteriorAlgebra.algebraMapInv.toLinearMap)
    fun j => LinearMap.proj j ∘ₗ ExteriorAlgebra.ιInv ∘ₗ LinearMap.proj v ∘ₗ
      (grassmannFunctions p q V).val.toLinearMap)

theorem derivativeAt_mul (v : V) {x y : grassmannFunctions p q V} (hx : bodyAt v x = 0)
    (hy : bodyAt v y = 0) : derivativeAt v (x * y) = 0 := by
  ext i
  rcases i with i | j
  · have e : applyForm ExteriorAlgebra.algebraMapInv.toLinearMap (x * y) =
        applyForm ExteriorAlgebra.algebraMapInv.toLinearMap x *
          applyForm ExteriorAlgebra.algebraMapInv.toLinearMap y :=
      Subtype.ext (funext fun _ => map_mul ExteriorAlgebra.algebraMapInv _ _)
    change (partialDeriv i (applyForm ExteriorAlgebra.algebraMapInv.toLinearMap (x * y))).1 v = 0
    rw [e, partialDeriv_mul]
    change _ * bodyAt v y + bodyAt v x * _ = 0
    rw [hx, hy, mul_zero, zero_mul, add_zero]
  · exact congrFun (ExteriorAlgebra.ιInv_mul hx hy) j

theorem derivativeAt_coordinateAt (v : V) (i : Fin p ⊕ Fin q) :
    derivativeAt v (coordinateAt v i) = Pi.single i 1 := by
  ext k
  rcases i with i | j
  · rcases k with k | k
    · have e (f : smoothFunctions V) :
          applyForm ExteriorAlgebra.algebraMapInv.toLinearMap (ofSmooth q f) = f :=
        Subtype.ext (funext fun _ => AlgHom.commutes ExteriorAlgebra.algebraMapInv _)
      change (partialDeriv k (applyForm _ (ofSmooth q _))).1 v = _
      rw [e, map_sub, Algebra.algebraMap_eq_smul_one, map_smul, partialDeriv_one,
        partialDeriv_coordinate, smul_zero, sub_zero]
      rcases eq_or_ne k i with rfl | h
      · simp
      · simp [h]
    · change ExteriorAlgebra.ιInv (M := Fin q → ℂ)
        (algebraMap ℂ _ (((v.1 i : ℝ) : ℂ) - ((v.1 i : ℝ) : ℂ))) k = _
      simp
  · rcases k with k | k
    · have e : applyForm ExteriorAlgebra.algebraMapInv.toLinearMap
          (coordinateAt (q := q) v (.inr j)) = 0 :=
        Subtype.ext (funext fun _ => bodyAt_coordinateAt v (.inr j))
      change (partialDeriv k (applyForm _ _)).1 v = _
      rw [e, map_zero]
      simp
    · change ExteriorAlgebra.ιInv (ExteriorAlgebra.ι ℂ (Pi.single j 1)) k = _
      rw [ExteriorAlgebra.ι_leftInverse]
      rcases eq_or_ne k j with rfl | h
      · simp
      · simp [h]

/-- A function with an even or odd image can be replaced by one that is itself even or odd. -/
theorem ComplexSuperalgebra.exists_parity_eq {A : ComplexSuperalgebra.{u}} {B : Type*}
    [AddCommGroup B] [Module ℂ B] {Φ : A →ₗ[ℂ] B} {ε : ℂ} (hε : ε * ε = 1) {a : A} {b : B}
    (ha : Φ a = b) (h : Φ (A.parity a) = ε • b) : ∃ a, A.parity a = ε • a ∧ Φ a = b := by
  refine ⟨(2⁻¹ : ℂ) • (a + ε • A.parity a), ?_, ?_⟩
  · rw [smul_comm ε, A.parity_smul, map_add, A.parity_smul, A.parity_parity, smul_add ε, smul_smul,
      hε, one_smul, add_comm]
  · rw [map_smul, map_add, map_smul, h, ha, smul_smul, hε, one_smul, ← two_smul ℂ, smul_smul,
      inv_mul_cancel₀ two_ne_zero, one_smul]

/-- A homomorphism of functions on superdomains of the same dimension is injective if its image
contains the coordinates. -/
theorem injective_of_coords {V W : Opens (EuclideanSpace ℝ (Fin p))} {A : ComplexSuperalgebra.{u}}
    {τ : A ≃ₐ[ℂ] grassmannFunctions p q W} {Φ : A →ₐ[ℂ] grassmannFunctions p q V}
    (hτ : ∀ a w, (τ (A.parity a)).1 w = CliffordAlgebra.involute ((τ a).1 w))
    (hΦ : ∀ a v, (Φ (A.parity a)).1 v = CliffordAlgebra.involute ((Φ a).1 v))
    (h : ∀ w : W, ∃ v : V, ∀ a, bodyAt v (Φ a) = bodyAt w (τ a))
    (hX : ∀ i, ∃ a, Φ a = ofSmooth q (coordinate i))
    (hΘ : ∀ j, ∃ a, Φ a = ofGrassmann V (ExteriorAlgebra.ι ℂ (Pi.single j 1))) :
    Function.Injective Φ := by
  choose b hb using h
  have key {ε : ℂ} (hε : ε * ε = 1) {f : grassmannFunctions p q V}
      (hf : ∀ v, CliffordAlgebra.involute (f.1 v) = ε • f.1 v) (h : ∃ a, Φ a = f) :
      ∃ a, (∀ w, CliffordAlgebra.involute ((τ a).1 w) = ε • (τ a).1 w) ∧ Φ a = f := by
    obtain ⟨a, ha⟩ := h
    obtain ⟨a, he, ha⟩ := ComplexSuperalgebra.exists_parity_eq (Φ := Φ.toLinearMap) hε ha
      (Subtype.ext (funext fun v => (hΦ a v).trans (ha ▸ hf v)))
    exact ⟨a, fun w => (hτ a w).symm.trans (congrArg (fun f => f.1 w)
      ((congrArg τ he).trans (map_smul τ ε a))), ha⟩
  choose X hX hX' using fun i => key (one_mul 1) (fun _ =>
    (AlgHom.commutes CliffordAlgebra.involute _).trans (one_smul ℂ _).symm) (hX i)
  choose Θ hΘ hΘ' using fun j => key (neg_mul_neg 1 1 |>.trans (one_mul 1)) (fun _ =>
    (CliffordAlgebra.involute_ι _).trans (neg_one_smul ℂ _).symm) (hΘ j)
  obtain ⟨Ψ, hΨ, hΨ', -⟩ := exists_algHom_coords (V := V) (X := fun i => τ (X i))
    (Θ := fun j => τ (Θ j)) (fun i w => (hX i w).trans (one_smul ℂ _))
    (fun j w => (hΘ j w).trans (neg_one_smul ℂ _)) b
    fun i w => (hb w _).symm.trans ((congrArg (bodyAt (b w)) (hX' i)).trans
      (AlgHom.commutes _ _))
  let Φ' : grassmannFunctions p q W →ₐ[ℂ] grassmannFunctions p q V := Φ.comp τ.symm.toAlgHom
  have hΦ' (a) : Φ' (τ a) = Φ a := congrArg Φ (τ.symm_apply_apply a)
  let ev {U : Opens (EuclideanSpace ℝ (Fin p))} (u : U) :
      grassmannFunctions p q U →ₐ[ℂ] ExteriorAlgebra ℂ (Fin q → ℂ) :=
    (Pi.evalAlgHom ℂ _ u).comp (Subalgebra.val _)
  have e (i) : Φ' (Ψ (ofSmooth q (coordinate i))) = ofSmooth q (coordinate i) :=
    (congrArg Φ' (hΨ i)).trans ((hΦ' _).trans (hX' i))
  have hs (a) : Φ' (Ψ a) = a := Subtype.ext (funext fun v => DFunLike.congr_fun
    (algHom_ext_coords (Ψ := (ev v).comp (Φ'.comp Ψ)) (Ψ' := ev v) v
      (fun i => (congrArg (bodyAt v) (e i)).trans (AlgHom.commutes _ _))
      (fun i => congrArg (ev v) (e i))
      fun j => congrArg (ev v) ((congrArg Φ' (hΨ' j)).trans ((hΦ' _).trans (hΘ' j)))) a)
  refine (injective_iff_map_eq_zero Φ).2 fun a ha => τ.injective ((Subtype.ext (funext fun w =>
    ?_)).trans (map_zero τ).symm)
  have h := mem_ker_pow_of_section (α := bodyAt w) (β := bodyAt (b w)) hs (fun f => by
      obtain ⟨a, rfl⟩ := τ.surjective f
      exact hΦ' a ▸ hb w a)
    (exists_sub_sum_mem w) (bodyAt_coordinateAt (b w)) (e := derivativeAt (b w))
    (fun _ _ => derivativeAt_mul (b w)) (derivativeAt_coordinateAt (b w))
    (Module.finrank ℂ (Fin q → ℂ)) ((hΦ' a).trans ha)
  have h' := Submodule.mem_map_of_mem (f := (ev w).toLinearMap) h
  rw [Submodule.map_pow] at h'
  have hle : map (ev w).toLinearMap (LinearMap.ker (bodyAt w).toLinearMap) ≤
      LinearMap.ker ExteriorAlgebra.algebraMapInv.toLinearMap := by
    rintro _ ⟨a, ha, rfl⟩
    exact ha
  have h' := pow_le_pow_left' hle _ h'
  rwa [ExteriorAlgebra.ker_algebraMapInv_pow_eq_bot, Submodule.mem_bot] at h'

open CSManifold

namespace SuperTrivialization

variable {M : CSManifold.{u}} (t : M.Trivialization p q) {U : Opens M.space}

theorem onCoords_parity (a : M.functions U) (y : t.coords U) :
    (t.onCoords U ((M.functions U).parity a)).1 y =
      CliffordAlgebra.involute ((t.onCoords U a).1 y) := by
  obtain ⟨x, hx, hxU, h⟩ := t.exists_eval y
  rw [h, h, t.eval_parity]

theorem bijective_onCoords (hU : U ≤ t.domain) : Function.Bijective (t.onCoords U) :=
  have h : U = Supermanifold.chartPreimage t.chart (t.coords U) := le_antisymm
    (fun _ hx => t.mem_preimage_coords (hU hx) hx) (t.preimage_coords_le U)
  ((M.restrictEquiv h.symm).trans (t.triv _ (t.coords_le U))).bijective

theorem hasValue_iff_bodyAt (hp : M.evenDim = p) (hq : M.oddDim = q) {x : M.space}
    (hx : x ∈ t.domain) (hxU : x ∈ U) {a : M.functions U} {c : ℂ} :
    M.HasValue a x c ↔ bodyAt (t.point hx hxU) (t.onCoords U a) = c := by
  subst hp hq
  exact CSManifold.hasValue_iff t hx hxU

end SuperTrivialization

namespace CSManifold

variable {M N : CSManifold.{u}} {g : Hom N M}

/-- The first factor of an embedding is an embedding. -/
theorem Hom.IsEmbedding.of_comp {L : CSManifold.{u}} {k : Hom L N} (h : (g.comp k).IsEmbedding) :
    k.IsEmbedding := by
  refine ⟨.of_comp k.toContinuousMap.continuous g.toContinuousMap.continuous h.isEmbedding,
    fun V b x hx => ?_⟩
  obtain ⟨W, hW, a, hxW, ha⟩ := h.exists_pullback_eq b x hx
  exact ⟨Opens.comap g.toContinuousMap W, hW, g.pullback W a, hxW, ha⟩

/-- Finitely many functions are, near each point, the pullbacks of functions on one open set. -/
theorem Hom.IsEmbedding.exists_pullback_eq_of_finite (hg : g.IsEmbedding) {ι : Type*} [Finite ι]
    {V : Opens N.space} (b : ι → N.functions V) {x : N.space} (hx : x ∈ V) :
    ∃ (W : Opens M.space) (h : Opens.comap g.toContinuousMap W ≤ V), g x ∈ W ∧
      ∀ i, ∃ a, g.pullback W a = N.restrict h (b i) := by
  obtain ⟨W₀, h₀, -, hx₀, -⟩ := hg.exists_pullback_eq (1 : N.functions V) x hx
  choose W h a hxW ha using fun i => hg.exists_pullback_eq (b i) x hx
  let W' : Opens M.space := ⟨⋂ i, W i, isOpen_iInter_of_finite fun i => (W i).2⟩
  have hW' (i) : W₀ ⊓ W' ≤ W i := fun y hy => mem_iInter.1 hy.2 i
  refine ⟨W₀ ⊓ W', fun y hy => h₀ hy.1, ⟨hx₀, mem_iInter.2 hxW⟩, fun i =>
    ⟨M.restrict (hW' i) (a i), ?_⟩⟩
  exact (g.pullback_restrict _ _).trans ((congrArg (N.restrict _) (ha i)).trans
    (N.restrict_restrict _ _ _))

/-- An embedding of supermanifolds of the same dimension is injective on the functions on its
image. -/
theorem Hom.IsEmbedding.injective_pullback (hg : g.IsEmbedding) (hp : N.evenDim = M.evenDim)
    (hq : N.oddDim = M.oddDim) {U : Opens M.space} (hU : (U : Set M.space) ⊆ range g) :
    Function.Injective (g.pullback U) := by
  refine (injective_iff_map_eq_zero (g.pullback U).toAlgHom).2 fun a ha =>
    eq_of_locally_eq fun y hy => ?_
  obtain ⟨x, rfl⟩ := hU hy
  obtain ⟨s, hs⟩ : ∃ s : N.Trivialization M.evenDim M.oddDim, x ∈ s.domain :=
    hp ▸ hq ▸ N.locallyTrivial x
  obtain ⟨t, ht⟩ := M.locallyTrivial (g x)
  choose z hz using fun i => (s.bijective_onCoords le_rfl).2 (ofSmooth _ (coordinate i))
  choose ζ hζ using fun j => (s.bijective_onCoords le_rfl).2
    (ofGrassmann _ (ExteriorAlgebra.ι ℂ (Pi.single j 1)))
  obtain ⟨W, hW, hxW, hc⟩ := hg.exists_pullback_eq_of_finite (Sum.elim z ζ) hs
  let W' : Opens M.space := W ⊓ (U ⊓ t.domain)
  refine ⟨W', inf_le_right.trans inf_le_left, ⟨hxW, hy, ht⟩, ?_⟩
  have hV : Opens.comap g.toContinuousMap W' ≤ s.domain := fun _ hz => hW hz.1
  have hr {b} {f : grassmannFunctions M.evenDim M.oddDim (s.coords s.domain)}
      (hb : s.onCoords s.domain b = f) (h : ∃ a, g.pullback W a = N.restrict hW b) :
      ∃ a, s.onCoords (Opens.comap g.toContinuousMap W') (g.pullback W' a) =
        domainRestrict (s.coords_mono hV) f := by
    obtain ⟨a, ha⟩ := h
    refine ⟨M.restrict inf_le_left a, ?_⟩
    rw [g.pullback_restrict, ha, N.restrict_restrict, s.onCoords_restrict, hb]
  refine injective_of_coords (τ := AlgEquiv.ofBijective (t.onCoords W')
      (t.bijective_onCoords (inf_le_right.trans inf_le_right)))
    (Φ := (s.onCoords (Opens.comap g.toContinuousMap W')).comp (g.pullback W').toAlgHom)
    t.onCoords_parity (fun a v => ?_) (fun w => ?_) (fun i => hr (hz i) (hc (.inl i)))
    (fun j => hr (hζ j) (hc (.inr j))) ?_
  · exact (congrArg (fun b => (s.onCoords _ b).1 v) ((g.pullback W').map_parity a)).trans
      (s.onCoords_parity _ v)
  · obtain ⟨_, hy, hyW, e⟩ := t.exists_eval w
    obtain ⟨y, rfl⟩ := hU hyW.2.1
    refine ⟨s.point (hV hyW) hyW, fun a => ?_⟩
    exact (s.hasValue_iff_bodyAt hp hq (hV hyW) hyW).1 (HasValue.pullback g
      ((hasValue_iff t hy hyW).2 (congrArg ExteriorAlgebra.algebraMapInv (e a).symm)))
  · exact congrArg (s.onCoords _) ((g.pullback_restrict _ a).trans
      ((congrArg (N.restrict _) ha).trans ((map_zero _).trans (by simp))))

/-- **An embedding of supermanifolds of the same dimension** whose image is open is an isomorphism
onto its image. -/
theorem Hom.IsEmbedding.isIsoOnto (hg : g.IsEmbedding) (hp : N.evenDim = M.evenDim)
    (hq : N.oddDim = M.oddDim) {U : Opens M.space} (hU : range g = U) : g.IsIsoOnto U := by
  refine ⟨fun x => hU.le (mem_range_self x), fun T f hf => hg.existsUnique_comp_eq
    (fun t => hU.ge (hf t)) fun W a ha => eq_of_locally_eq fun t ht =>
      ⟨Opens.comap f.toContinuousMap (W ⊓ U), fun _ hz => hz.1, ⟨ht, hf t⟩, ?_⟩⟩
  have h0 : M.restrict (inf_le_left : W ⊓ U ≤ W) a = 0 := hg.injective_pullback hp hq
    (inter_subset_right.trans hU.ge) ((g.pullback_restrict _ a).trans
      ((congrArg (N.restrict _) ha).trans ((map_zero _).trans (map_zero _).symm)))
  exact (f.pullback_restrict _ a).symm.trans ((congrArg (f.pullback _) h0).trans
    ((map_zero _).trans (map_zero _).symm))

end CSManifold

end FurtherTheory
