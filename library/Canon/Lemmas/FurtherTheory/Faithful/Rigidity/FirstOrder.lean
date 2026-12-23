/-
First order operators on the sections of a holomorphic line bundle.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Rigidity.Line

/-!
# First order operators on the sections of a holomorphic line bundle

An operator on the sections of a holomorphic line bundle that keeps local sections holomorphic and
kills the product of a holomorphic section with two holomorphic functions that vanish at a point
differentiates the coefficients of holomorphic sections along a holomorphic vector field.  When the
field is zero the operator is the multiplication by a holomorphic function.

## Main definition

* `FurtherTheory.Faithful.HolomorphicLine.IsFirstOrder`: the operators.

## Main results

* `FurtherTheory.Faithful.HolomorphicLine.IsFirstOrder.exists_isFieldOf`: the vector field.
-/

open Filter Function Module Set
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherTheory.Faithful.HolomorphicLine

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {J : M → E → E} {P : Type*}

/-- The operator `D` on the sections is linear, keeps local sections holomorphic and has order at
most one on them: it kills the product with two holomorphic functions at their common zeros. -/
structure IsFirstOrder (L : HolomorphicLine I J P) (D : (P → ℂ) → P → ℂ) : Prop where
  map_add : ∀ s ∈ L.sections, ∀ s' ∈ L.sections, D (s + s') = D s + D s'
  map_smul : ∀ a : ℂ, ∀ s ∈ L.sections, D (a • s) = a • D s
  mem : ∀ s ∈ L.sections, D s ∈ L.sections
  holomorphic : ∀ s ∈ L.sections, ∀ m, L.IsHolomorphicNear s m → L.IsHolomorphicNear (D s) m
  order : ∀ s ∈ L.sections, ∀ m, L.IsHolomorphicNear s m → ∀ f ∈ vanishingFunctions I J m,
    ∀ f' ∈ vanishingFunctions I J m, ∀ p, L.proj p = m →
      D (fun q => f (L.proj q) * (f' (L.proj q) * s q)) p = 0

/-- On holomorphic sections the operator `D` differentiates the coefficients along the vector field
`X`. -/
def IsFieldOf (L : HolomorphicLine I J P) (D : (P → ℂ) → P → ℂ) (X : M → E) : Prop :=
  ∀ m, ∀ f ∈ vanishingFunctions I J m, ∀ s ∈ L.sections, L.IsHolomorphicNear s m →
    ∀ p, L.proj p = m → D (fun q => f (L.proj q) * s q) p = dComplex I f m (X m) * s p

namespace IsFirstOrder

variable {L : HolomorphicLine I J P} {D : (P → ℂ) → P → ℂ} (hD : L.IsFirstOrder D) {m : M}
  {e s s' : P → ℂ} {f : M → ℂ}

include hD

theorem map_sub (hs : s ∈ L.sections) (hs' : s' ∈ L.sections) : D (s - s') = D s - D s' := by
  rw [sub_eq_add_neg, ← neg_one_smul ℂ s', hD.map_add _ hs _ (L.sections.smul_mem _ hs'),
    hD.map_smul _ _ hs', neg_one_smul, sub_eq_add_neg]

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M]

/-- The operator is local. -/
theorem apply_eq_zero (hs : s ∈ L.sections) (h : s =ᶠ[(𝓝 m).comap L.proj] 0) {p : P}
    (hp : L.proj p = m) : D s p = 0 := by
  obtain ⟨ρ, -, hρ⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := I) m).mem_iff.1
    (eventually_comap.1 h)
  set f : M → ℂ := fun x => 1 - (ρ x : ℂ)
  have hf : f ∈ vanishingFunctions I J m := by
    have h0 : f =ᶠ[𝓝 m] fun _ => 0 := by
      filter_upwards [ρ.eventuallyEq_one] with x hx
      simp [f, hx]
    refine ⟨contMDiff_const.sub (Complex.ofRealCLM.contMDiff.comp ρ.contMDiff), ?_,
      h0.self_of_nhds⟩
    filter_upwards [h0.eventuallyEq_nhds] with x hx
    exact (IsHolomorphicFunctionAt.const 0).congr_of_eventuallyEq hx
  have h1 : s = fun q => f (L.proj q) * (f (L.proj q) * s q) := funext fun q => by
    by_cases hq : L.proj q ∈ support ρ
    · have h2 : s q = 0 := hρ (subset_tsupport _ hq) q rfl
      rw [h2, mul_zero, mul_zero]
    · simp [f, notMem_support.1 hq]
  rw [h1]
  exact hD.order s hs m (isHolomorphicNear_of_eventuallyEq_zero hs h) f hf f hf p hp

/-- The operator depends on the section near the point only. -/
theorem apply_congr (hs : s ∈ L.sections) (hs' : s' ∈ L.sections)
    (h : s =ᶠ[(𝓝 m).comap L.proj] s') {p : P} (hp : L.proj p = m) : D s p = D s' p := by
  have h1 := hD.apply_eq_zero (L.sections.sub_mem hs hs') (m := m)
    (h.mono fun q hq => by rw [Pi.sub_apply, hq, sub_self, Pi.zero_apply]) hp
  rwa [hD.map_sub hs hs', Pi.sub_apply, sub_eq_zero] at h1

/-- Functions that vanish at a point are differentiated along a tangent vector. -/
theorem exists_tangentVector [I.Boundaryless] (hJ : HasHolomorphicFunctionsAt I J m) :
    ∃ X : E, ∀ f ∈ vanishingFunctions I J m, ∀ s ∈ L.sections, L.IsHolomorphicNear s m →
      ∀ p, L.proj p = m → D (fun q => f (L.proj q) * s q) p = dComplex I f m X * s p := by
  obtain ⟨e, he⟩ := L.exists_frame m
  obtain ⟨p₀, hp₀⟩ := L.surjective_proj m
  have he0 : ∀ p, L.proj p = m → e p ≠ 0 := (eventually_comap.1 he.2.1).self_of_nhds
  have hen := isHolomorphicNear_frame he
  let ℓ : vanishingFunctions I J m →ₗ[ℂ] ℂ :=
    { toFun := fun f => D (fun q => f.1 (L.proj q) * e q) p₀ / e p₀
      map_add' := fun f f' => by
        rw [← add_div, ← Pi.add_apply, ← hD.map_add _ (L.mul_mem f.2.1 he.1) _
          (L.mul_mem f'.2.1 he.1)]
        congr 3
        exact funext fun q => add_mul _ _ _
      map_smul' := fun c f => by
        rw [RingHom.id_apply, smul_eq_mul, ← mul_div_assoc, ← smul_eq_mul, ← Pi.smul_apply,
          ← hD.map_smul _ _ (L.mul_mem f.2.1 he.1)]
        congr 3
        exact funext fun q => mul_assoc _ _ _ }
  obtain ⟨X, hX⟩ := exists_forall_eq_dComplex_apply hJ ℓ (fun f hf => by
    refine div_eq_zero_iff.2 (.inl (hD.apply_eq_zero (L.mul_mem f.2.1 he.1) ?_ hp₀))
    filter_upwards [hf.comp_tendsto tendsto_comap] with q hq
    simp only [comp_apply, Pi.zero_apply] at hq
    rw [hq, zero_mul, Pi.zero_apply]) (fun f f' => by
    refine div_eq_zero_iff.2 (.inl ?_)
    have h1 := hD.order e he.1 m hen f.1 f.2 f'.1 f'.2 p₀ hp₀
    simp only [← mul_assoc] at h1
    exact h1)
  -- the values at the frame
  have hval : ∀ f ∈ vanishingFunctions I J m, ∀ p, L.proj p = m →
      D (fun q => f (L.proj q) * e q) p = dComplex I f m X * e p := fun f hf p hp => by
    obtain ⟨ψ, -, hψ, -⟩ := he.2.2 _ (hD.mem _ (L.mul_mem hf.1 he.1))
    have h1 := (eventually_comap.1 hψ).self_of_nhds
    have h2 : D (fun q => f (L.proj q) * e q) p₀ / e p₀ = dComplex I f m X := hX ⟨f, hf⟩
    rw [← h2, h1 p hp, h1 p₀ hp₀, hp, hp₀, mul_div_cancel_right₀ _ (he0 p₀ hp₀)]
  refine ⟨X, fun f hf s hs hsm p hp => ?_⟩
  obtain ⟨φ, hφ, hφs, hφm⟩ := he.2.2 s hs
  have hφh : ∀ᶠ x in 𝓝 m, IsHolomorphicFunctionAt I J φ x :=
    (hsm.and hφm).mono fun x hx => hx.2.1 hx.1
  have hg : (fun x => φ x - φ m) ∈ vanishingFunctions I J m :=
    ⟨hφ.sub contMDiff_const, hφh.mono fun x hx => hx.sub (.const _), sub_self _⟩
  have h1 : (fun q => f (L.proj q) * s q) =ᶠ[(𝓝 m).comap L.proj]
      (fun q => f (L.proj q) * ((φ (L.proj q) - φ m) * e q)) +
        φ m • fun q => f (L.proj q) * e q := by
    filter_upwards [hφs] with q hq
    rw [hq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have h2 := L.mul_mem hf.1 (L.mul_mem hg.1 he.1)
  have h3 := L.sections.smul_mem (φ m) (L.mul_mem hf.1 he.1)
  rw [hD.apply_congr (L.mul_mem hf.1 hs) (L.sections.add_mem h2 h3) h1 hp, hD.map_add _ h2 _ h3,
    hD.map_smul _ _ (L.mul_mem hf.1 he.1), Pi.add_apply, Pi.smul_apply, hval f hf p hp,
    hD.order e he.1 m hen f hf _ hg p hp, (eventually_comap.1 hφs).self_of_nhds p hp, hp,
    smul_eq_mul]
  ring

/-- The operator has a vector field. -/
theorem exists_isFieldOf [I.Boundaryless] (hJ : ∀ m, HasHolomorphicFunctionsAt I J m) :
    ∃ X, L.IsFieldOf D X :=
  ⟨fun m => (hD.exists_tangentVector (hJ m)).choose, fun m =>
    (hD.exists_tangentVector (hJ m)).choose_spec⟩

/-- The vector field is holomorphic. -/
theorem isHolomorphicField {X : M → E} (hX : L.IsFieldOf D X) : IsHolomorphicField I J X := by
  intro f m hf
  obtain ⟨f', hf', hff'⟩ := Disproofs.exists_contMDiff_eventuallyEq_of_eventually
    (hf.mono fun x hx => hx.1)
  have hfh : ∀ᶠ x in 𝓝 m, IsHolomorphicFunctionAt I J f' x :=
    (hf.and hff'.eventuallyEq_nhds).mono fun x hx => hx.1.congr_of_eventuallyEq hx.2
  obtain ⟨e, he⟩ := L.exists_frame m
  obtain ⟨ψ₀, -, hψ₀, hψ₀h⟩ := he.2.2 _ (hD.mem _ he.1)
  obtain ⟨ψ₁, -, hψ₁, hψ₁h⟩ := he.2.2 _ (hD.mem _ (L.mul_mem hf' he.1))
  have hen := isHolomorphicNear_frame he
  have h1 : (fun y => dComplex I f y (X y)) =ᶠ[𝓝 m] fun x => ψ₁ x - f' x * ψ₀ x := by
    filter_upwards [hff'.eventuallyEq_nhds, hfh.eventually_nhds, hen.eventually_nhds,
      eventually_comap.1 (he.2.1.and (hψ₀.and hψ₁))] with x h2 h3 h4 h5
    obtain ⟨p, rfl⟩ := L.surjective_proj x
    obtain ⟨h6, h7, h8⟩ := h5 p rfl
    have hg : (fun y => f' y - f' (L.proj p)) ∈ vanishingFunctions I J (L.proj p) :=
      ⟨hf'.sub contMDiff_const, h3.mono fun y hy => hy.sub (.const _), sub_self _⟩
    have h9 := hX _ _ hg e he.1 h4 p rfl
    have h10 : (fun q => (f' (L.proj q) - f' (L.proj p)) * e q) =
        (fun q => f' (L.proj q) * e q) - f' (L.proj p) • e := funext fun q => sub_mul _ _ _
    have h11 : dComplex I (fun y => f' y - f' (L.proj p)) (L.proj p) =
        dComplex I f (L.proj p) := by
      simp only [sub_eq_add_neg]
      rw [dComplex_add (hf' _) contMDiffAt_const, dComplex_const, add_zero, dComplex_congr h2]
    rw [h10, hD.map_sub (L.mul_mem hf' he.1) (L.sections.smul_mem _ he.1), hD.map_smul _ _ he.1,
      Pi.sub_apply, Pi.smul_apply, h7, h8, h11] at h9
    refine mul_right_cancel₀ h6 (h9.symm.trans ?_)
    rw [smul_eq_mul]
    ring
  filter_upwards [h1.eventuallyEq_nhds, hfh, hψ₀h, hψ₁h, hD.holomorphic e he.1 m hen,
    hD.holomorphic _ (L.mul_mem hf' he.1) m (hen.mul he.1 hf' hfh)] with x h2 h3 h4 h5 h6 h7
  exact ((h5.1 h7).sub (h3.mul (h4.1 h6))).congr_of_eventuallyEq h2

/-- An operator with vector field zero is on holomorphic sections the multiplication by a
holomorphic function. -/
theorem exists_isHolomorphicFunctionAt_mul (h0 : L.IsFieldOf D 0) :
    ∃ a : M → ℂ, (∀ m, IsHolomorphicFunctionAt I J a m) ∧
      ∀ m, ∀ s ∈ L.sections, L.IsHolomorphicNear s m → ∀ p, L.proj p = m → D s p = a m * s p := by
  have hpt : ∀ m, ∃ a : ℂ, ∀ s ∈ L.sections, L.IsHolomorphicNear s m → ∀ p, L.proj p = m →
      D s p = a * s p := fun m => by
    obtain ⟨e, he⟩ := L.exists_frame m
    obtain ⟨ψ, -, hψ, -⟩ := he.2.2 _ (hD.mem _ he.1)
    refine ⟨ψ m, fun s hs hsm p hp => ?_⟩
    obtain ⟨φ, hφ, hφs, hφm⟩ := he.2.2 s hs
    have hg : (fun x => φ x - φ m) ∈ vanishingFunctions I J m :=
      ⟨hφ.sub contMDiff_const, (hsm.and hφm).mono fun x hx => (hx.2.1 hx.1).sub (.const _),
        sub_self _⟩
    have h1 : s =ᶠ[(𝓝 m).comap L.proj]
        (fun q => (φ (L.proj q) - φ m) * e q) + φ m • e := by
      filter_upwards [hφs] with q hq
      rw [hq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have h2 := L.mul_mem hg.1 he.1
    have h3 := L.sections.smul_mem (φ m) he.1
    rw [hD.apply_congr hs (L.sections.add_mem h2 h3) h1 hp, hD.map_add _ h2 _ h3,
      hD.map_smul _ _ he.1, Pi.add_apply, Pi.smul_apply, h0 m _ hg e he.1
        (isHolomorphicNear_frame he) p hp, (eventually_comap.1 hφs).self_of_nhds p hp,
      (eventually_comap.1 hψ).self_of_nhds p hp, hp, Pi.zero_apply, map_zero, smul_eq_mul]
    ring
  choose a ha using hpt
  refine ⟨a, fun m => ?_, ha⟩
  obtain ⟨e, he⟩ := L.exists_frame m
  obtain ⟨ψ, -, hψ, hψh⟩ := he.2.2 _ (hD.mem _ he.1)
  have hen := isHolomorphicNear_frame he
  have h1 : a =ᶠ[𝓝 m] ψ := by
    filter_upwards [hen.eventually_nhds, eventually_comap.1 (he.2.1.and hψ)] with x h2 h3
    obtain ⟨p, rfl⟩ := L.surjective_proj x
    exact mul_right_cancel₀ (h3 p rfl).1 ((ha _ e he.1 h2 p rfl).symm.trans (h3 p rfl).2)
  exact ((hψh.self_of_nhds.1 (hD.holomorphic e he.1 m hen).self_of_nhds)).congr_of_eventuallyEq h1

/-- **Rigidity.** Over a compact connected manifold an operator with vector field zero is a scalar
on holomorphic sections. -/
theorem exists_scalar [I.Boundaryless] [CompactSpace M] [PreconnectedSpace M]
    (hJ : ∀ m, HasHolomorphicFunctionsAt I J m) (h0 : L.IsFieldOf D 0) :
    ∃ a : ℂ, ∀ m, ∀ s ∈ L.sections, L.IsHolomorphicNear s m → ∀ p, L.proj p = m →
      D s p = a * s p := by
  obtain ⟨a, ha, h⟩ := hD.exists_isHolomorphicFunctionAt_mul h0
  obtain ⟨c, hc⟩ := exists_forall_eq_of_isHolomorphicFunctionAt hJ ha
  exact ⟨c, fun m s hs hsm p hp => hc m ▸ h m s hs hsm p hp⟩

end IsFirstOrder

/-- The vector field of an operator is invariant under the holomorphic maps with a lift to the line
bundle that commutes with the operator. -/
theorem IsFieldOf.dSelf_eq [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M]
    {L : HolomorphicLine I J P} {D : (P → ℂ) → P → ℂ} {X : M → E} (hX : L.IsFieldOf D X)
    (hJ : ∀ m, HasHolomorphicFunctionsAt I J m) {T : M → M} (hT : IsHolomorphicSelfMap I J T)
    {Ψ : P → P} (hΨ : ∀ p, L.proj (Ψ p) = T (L.proj p))
    (hS : ∀ s ∈ L.sections, s ∘ Ψ ∈ L.sections)
    (hhol : ∀ s ∈ L.sections, ∀ m, L.IsHolomorphicNear s (T m) → L.IsHolomorphicNear (s ∘ Ψ) m)
    (hDΨ : ∀ s ∈ L.sections, D (s ∘ Ψ) = D s ∘ Ψ) (m : M) : dSelf I T m (X m) = X (T m) := by
  by_contra hne
  obtain ⟨f, hf, hfv⟩ := hJ (T m) _ (sub_ne_zero.2 hne)
  obtain ⟨f', hf', hff'⟩ := exists_mem_vanishingFunctions (f := fun x => f x - f (T m))
    (hf.mono fun x hx => hx.sub (.const _)) (sub_self _)
  have hd : dComplex I f' (T m) = dComplex I f (T m) := by
    rw [dComplex_congr hff']
    simp only [sub_eq_add_neg]
    rw [dComplex_add hf.self_of_nhds.1 contMDiffAt_const, dComplex_const, add_zero]
  have hfT : f' ∘ T ∈ vanishingFunctions I J m :=
    ⟨hf'.1.comp hT.1, (hT.1.continuous.continuousAt.eventually hf'.2.1).mono fun x hx =>
      hx.comp_self hT, hf'.2.2⟩
  obtain ⟨e, he⟩ := L.exists_frame (T m)
  have hen := isHolomorphicNear_frame he
  obtain ⟨p, rfl⟩ := L.surjective_proj m
  have h1 := hX _ _ hfT _ (hS e he.1) (hhol e he.1 _ hen) p rfl
  have h2 := hX _ _ hf' e he.1 hen (Ψ p) (hΨ p)
  have h3 : (fun q => (f' ∘ T) (L.proj q) * (e ∘ Ψ) q) =
      (fun q => f' (L.proj q) * e q) ∘ Ψ := funext fun q => by
    simp only [comp_apply, hΨ]
  rw [h3, hDΨ _ (L.mul_mem hf'.1 he.1), comp_apply, h2, comp_apply,
    dComplex_comp_self (hf'.1 _) hT.1, hd] at h1
  refine hfv ?_
  rw [map_sub, sub_eq_zero]
  exact (mul_right_cancel₀ ((eventually_comap.1 he.2.1).self_of_nhds (Ψ p) (hΨ p)) h1).symm

end FurtherTheory.Faithful.HolomorphicLine

end
