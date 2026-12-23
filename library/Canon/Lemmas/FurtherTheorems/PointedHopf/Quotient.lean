import Canon.Lemmas.FurtherTheorems.PointedHopf.FiniteCohomology
import Canon.Lemmas.FurtherTheorems.PointedHopf.RootValue
import Canon.Lemmas.FurtherTheorems.PointedHopf.ValueIdeal
import Canon.FurtherTheorems.PointedHopf

/-!
# Generators and relations of `u(D, λ, μ)`

The Hopf algebra `u(D, λ, μ)` is the universal realisation of the linking of `U(D, λ)` in which the
powers of the root vectors take their values in the group algebra.  So it has finite cohomology.

## Main statements

* `FurtherTheorems.PointedHopf.PointedHopfAlgebra.exists_isPresentation`.
* `FurtherTheorems.PointedHopf.PointedHopfAlgebra.hasFiniteCohomology`.
-/

noncomputable section

universe u

open FreeAlgebra GarsideBaxter.FiniteGeneration GarsideBaxter.FiniteGeneration.Pointed

namespace FurtherTheorems.PointedHopf.PointedHopfAlgebra

section General

variable {θ : ℕ} {Γ k : Type*} [CommGroup Γ] [Field k] [IsAlgClosed k] [CharZero k]
  {D : FiniteCartanDatum θ Γ k} [D.HasOddOrders]
  (h3 : ∀ i j m, D.cartan i j = -2 → m ≠ i → m ≠ j → D.component m = D.component i →
    orderOf (D.χ i (D.g i)) ≠ 3)
  (lam : D.LinkingParameters) {w : List (Fin θ)} {hw : D.IsLongestWord w} (μ : D.RootParameters hw)

/-- The map of `U(D, λ)` onto `u(D, λ, μ)`. -/
def mk : LinkedHopfAlgebra lam →ₐc[k] PointedHopfAlgebra h3 lam μ :=
  Bialgebra.Quotient.mkBialgHom (rootIdeal h3 lam μ)

/-- The group in `u(D, λ, μ)`. -/
def group : Γ →* PointedHopfAlgebra h3 lam μ :=
  (mk h3 lam μ : LinkedHopfAlgebra lam →* PointedHopfAlgebra h3 lam μ).comp
    (LinkedHopfAlgebra.group lam)

/-- The generators `x_i` of `u(D, λ, μ)`. -/
def x (i : Fin θ) : PointedHopfAlgebra h3 lam μ :=
  mk h3 lam μ (LinkedHopfAlgebra.x lam i)

/-- The values of polynomials in the generators. -/
theorem lift_x (v : FreeAlgebra k (Fin θ)) :
    lift k (x h3 lam μ) v = mk h3 lam μ (lift k (LinkedHopfAlgebra.x lam) v) := by
  have e : lift k (x h3 lam μ) = (mk h3 lam μ : LinkedHopfAlgebra lam →ₐ[k] _).comp
      (lift k (LinkedHopfAlgebra.x lam)) := FreeAlgebra.hom_ext (funext fun i => by simp [x])
  exact DFunLike.congr_fun e v

/-- The powers of the root vectors take their values in the group algebra. -/
theorem mk_rootPower (r : Fin w.length) : mk h3 lam μ (rootPower h3 lam hw r) =
    (rootValue h3 lam μ r).coeff.sum fun a c => c • group h3 lam μ a := by
  have h : mk h3 lam μ (rootPower h3 lam hw r - MonoidAlgebra.lift k _ Γ
      (LinkedHopfAlgebra.group lam) (rootValue h3 lam μ r)) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.2 (TwoSidedIdeal.subset_span ⟨r, rfl⟩)
  rw [map_sub, sub_eq_zero, MonoidAlgebra.lift_apply, map_finsuppSum] at h
  simpa [group] using h

/-- The elements of the group are group-like. -/
theorem isGroupLikeElem_group (a : Γ) : IsGroupLikeElem k (group h3 lam μ a) :=
  IsGroupLikeElem.map (mk h3 lam μ)
    ⟨LinkedHopfAlgebra.counitHom_group lam a, LinkedHopfAlgebra.comulHom_group lam a⟩

/-- The relations of `U(D, λ)` hold in `u(D, λ, μ)`. -/
theorem isRealisation : (linkingOf (D.isCartanType h3) hw lam).IsRealisation
    (componentsOf (D.isCartanType h3) hw).bound (group h3 lam μ) (x h3 lam μ) := by
  have h := LinkedHopfAlgebra.isRealisation (D.isCartanType h3) hw lam
  exact
    { K_mul := fun a i => by
        simpa [group, x] using congrArg (mk h3 lam μ) (h.K_mul a i)
      rel := fun v hv => by rw [lift_x, h.rel v hv, map_zero]
      link := fun i j hij hj => by
        simpa [group, x] using congrArg (mk h3 lam μ) (h.link i j hij hj)
      eq_zero := fun i hi => by rw [x, h.eq_zero i hi, map_zero] }

end General

variable {θ : ℕ} {Γ k : Type u} [CommGroup Γ] [Field k] [IsAlgClosed k] [CharZero k]
  {D : FiniteCartanDatum θ Γ k} [D.HasOddOrders]
  (h3 : ∀ i j m, D.cartan i j = -2 → m ≠ i → m ≠ j → D.component m = D.component i →
    orderOf (D.χ i (D.g i)) ≠ 3)
  (lam : D.LinkingParameters) {w : List (Fin θ)} {hw : D.IsLongestWord w} (μ : D.RootParameters hw)

/-- **Generators and relations of `u(D, λ, μ)`.** -/
theorem exists_isPresentation : ∃ u : (componentsOf (D.isCartanType h3) hw).Position → Γ →₀ k,
    (∀ s, ∀ a ∈ (u s).support, a ∈ centralPart D.toDatum) ∧
    (∀ s, ((u s).sum fun _ c => c) = 0) ∧
    IsPresentation (linkingOf (D.isCartanType h3) hw lam)
      (componentsOf (D.isCartanType h3) hw).bound
      (componentsOf (D.isCartanType h3) hw).rootPower u (group h3 lam μ) (x h3 lam μ) := by
  choose c hc using exists_rootPower_eq h3 lam hw
  let σ := positionEquiv h3 hw
  have hu : IsRootValue h3 lam hw μ.scalar (rootValue h3 lam μ) :=
    (existsUnique_isRootValue h3 lam hw fun r h => (μ.of_ne_zero r h).2).choose_spec.1
  refine ⟨fun s => (((c (σ.symm s))⁻¹ : kˣ) : k) • (rootValue h3 lam μ (σ.symm s)).coeff,
    fun s a ha => hu.mem_centralAlgebra (fun r h => (μ.of_ne_zero r h).2) _ a
      (Finsupp.support_smul ha), fun s => ?_, isRealisation h3 lam μ, fun s => ?_, fun y => ?_,
    fun E _ _ K' x' h' hZ => ?_⟩
  · have h := hu.lift_one_eq_zero (σ.symm s)
    rw [MonoidAlgebra.lift_apply] at h
    rw [Finsupp.sum_smul_index fun _ => rfl, ← Finsupp.mul_sum]
    simpa using h
  · have h := congrArg (mk h3 lam μ) (hc (σ.symm s))
    rw [mk_rootPower, show positionEquiv h3 hw (σ.symm s) = s from σ.apply_symm_apply s, map_smul,
      ← lift_x] at h
    rw [Finsupp.sum_smul_index fun a => zero_smul k (group h3 lam μ a)]
    simp only [mul_smul]
    rw [← Finsupp.smul_sum, h, smul_smul, Units.inv_mul, one_smul]
  · obtain ⟨z, rfl⟩ : ∃ z, mk h3 lam μ z = y := Ideal.Quotient.mk_surjective y
    induction z using LinkedHopfAlgebra.induction_on with
    | scalar r => exact ⟨algebraMap k _ r, by simp only [AlgHomClass.commutes]⟩
    | x i => exact ⟨_, (isRealisation h3 lam μ).toHom_gen i⟩
    | group g => exact ⟨_, (isRealisation h3 lam μ).toHom_group g⟩
    | add a b ha hb =>
      obtain ⟨a', ha⟩ := ha
      obtain ⟨b', hb⟩ := hb
      exact ⟨a' + b', by rw [map_add, map_add, ha, hb]⟩
    | mul a b ha hb =>
      obtain ⟨a', ha⟩ := ha
      obtain ⟨b', hb⟩ := hb
      exact ⟨a' * b', by rw [map_mul, map_mul, ha, hb]⟩
  · obtain ⟨action, serre, link⟩ := (isRealisation_linkingOf_iff (D.isCartanType h3) hw lam).1 h'
    let f := LinkedHopfAlgebra.lift x' K' (fun g i => conj_eq_smul _ (action g i)) serre link
    have hf : TwoSidedIdeal.span (Set.range fun r => rootPower h3 lam hw r -
        MonoidAlgebra.lift k _ Γ (LinkedHopfAlgebra.group lam) (rootValue h3 lam μ r)) ≤
          TwoSidedIdeal.ker f := by
      refine TwoSidedIdeal.span_le.2 ?_
      rintro _ ⟨r, rfl⟩
      have hx : f.comp (lift k (LinkedHopfAlgebra.x lam)) = lift k x' :=
        FreeAlgebra.hom_ext (funext fun i => by simp [f])
      have h := hZ (σ r)
      rw [σ.symm_apply_apply, Finsupp.sum_smul_index fun a => zero_smul k (K' a), ← hx] at h
      simp only [mul_smul] at h
      rw [← Finsupp.smul_sum] at h
      refine (TwoSidedIdeal.mem_ker f).2 ?_
      rw [map_sub, hc r, map_smul, MonoidAlgebra.lift_apply, map_finsuppSum]
      refine sub_eq_zero.2 ((congrArg _ h).trans ?_)
      rw [smul_smul, Units.mul_inv, one_smul]
      simp [f]
    refine ⟨Ideal.Quotient.liftₐ (rootIdeal h3 lam μ) f fun a ha =>
      (TwoSidedIdeal.mem_ker f).1 (hf (TwoSidedIdeal.mem_asIdeal.1 ha)), fun a => ?_, fun i => ?_⟩
    · exact LinkedHopfAlgebra.lift_group ..
    · exact LinkedHopfAlgebra.lift_x ..

variable [Finite Γ]

/-- The algebra `u(D, λ, μ)` is finite-dimensional. -/
theorem moduleFinite : Module.Finite k (PointedHopfAlgebra h3 lam μ) := by
  obtain ⟨u, -, -, h⟩ := exists_isPresentation h3 lam μ
  exact (componentsOf (D.isCartanType h3) hw).finiteDimensional h

/-- **The Hopf algebra `u(D, λ, μ)` has finite cohomology.** -/
theorem hasFiniteCohomology : HasFiniteCohomology k (PointedHopfAlgebra h3 lam μ) := by
  obtain ⟨u, hu, hu0, h⟩ := exists_isPresentation h3 lam μ
  exact (componentsOf (D.isCartanType h3) hw).hasFiniteCohomology h (isGroupLikeElem_group h3 lam μ)
    hu hu0

end FurtherTheorems.PointedHopf.PointedHopfAlgebra

end
