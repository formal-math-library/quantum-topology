/-
The map of a cobordism on the Floer complexes of links with an arc, from signs.
-/
import Canon.Lemmas.InstantonFloer.CobordismIndex
import Canon.Lemmas.InstantonFloer.ComplexOrientation
import Canon.Lemmas.InstantonFloer.GaugeClass
import Canon.Lemmas.InstantonFloer.JoinedBorders
import Canon.Lemmas.FurtherProofs.SingularSigns.Complex

/-!
# The map of a cobordism from signs

The map of a cobordism on the Floer complexes of two links with an arc counts solutions between
framed critical points.  Suppose that the framings of the critical points have signs, and that the
solutions have signs that compare the framings of their two ends.  Then the map is given by the
numbers of solutions, counted with signs, in the bases of the classes of critical points.

## Main results

* `SingularInstanton.HasPointSigns.countHom_apply`: signed counts of points.
* `SingularInstanton.HasSolutionSigns.cobordismChainMap_apply`: the map of a cobordism.
-/

open scoped Quaternion

noncomputable section

namespace SingularInstanton

section Count

variable {V₁ V₀ : Set ℍ[ℝ]} {G₁ G₀ : Gram} {A₁ A₀ : Form} {f₁ f₀ : Form → ℝ}
  {v₁ v₀ : Fin 3 → ℍ[ℝ] → ℝ} {θ₁ θ₀ : Form} {C₁ C₀ X : Type}

section

variable (N : Generator V₁ G₁ A₁ f₁ v₁ θ₁ → Generator V₀ G₀ A₀ f₀ v₀ θ₀ → X → ℤ → Prop)
  (cls₁ : Form → C₁) (cls₀ : Form → C₀)

/-- The points that `N` counts between critical points of the classes `s` and `t`. -/
private def countedPoints (s : C₁) (t : C₀) : Set X :=
  {x | ∃ p q σ, N p q x σ ∧ cls₁ p.1.1 = s ∧ cls₀ q.1.1 = t}

/-- The points that `N` counts have the signs `ε`, and `n s t` is the sum of the signs of those
between `s` and `t`. -/
private structure HasCounts (σ₀₁ : Border PairPath PairPath → ℤ)
    (σ₁ : Form → Border PairPath PairPath → ℤ) (σ₀₀ : Border PairPath PairPath → ℤ)
    (σ₀ : Form → Border PairPath PairPath → ℤ) (ε : X → ℤ) (n : C₁ → C₀ → ℤ) : Prop where
  finite (s : C₁) (t : C₀) : (countedPoints N cls₁ cls₀ s t).Finite
  isUnit {p q x σ} : N p q x σ → IsUnit (ε x)
  eq {p q x σ} : N p q x σ → σ = p.sign σ₀₁ σ₁ * q.sign σ₀₀ σ₀ * ε x
  eq_sum (s : C₁) (t : C₀) : n s t = ∑ᶠ x ∈ countedPoints N cls₁ cls₀ s t, ε x

end

variable {N : Generator V₁ G₁ A₁ f₁ v₁ θ₁ → Generator V₀ G₀ A₀ f₀ v₀ θ₀ → X → ℤ → Prop}
  {cls₁ : Form → C₁} {cls₀ : Form → C₀}
  {σ₀₁ σ₀₀ : Border PairPath PairPath → ℤ} {σ₁ σ₀ : Form → Border PairPath PairPath → ℤ} {ε : X → ℤ}
  {n : C₁ → C₀ → ℤ}

/-- A signed count of points is given by their numbers. -/
private theorem HasCounts.countHom_apply [Finite C₀] (hN : HasCounts N cls₁ cls₀ σ₀₁ σ₁ σ₀₀ σ₀ ε n)
    (h₁ : IsOriented V₁ G₁ A₁ f₁ v₁ θ₁ cls₁ σ₀₁ σ₁) (h₀ : IsOriented V₀ G₀ A₀ f₀ v₀ θ₀ cls₀ σ₀₀ σ₀)
    {e₁ : Chain V₁ G₁ A₁ f₁ v₁ θ₁ ≃+ (C₁ →₀ ℤ)}
    (he₁ : ∀ p : Generator V₁ G₁ A₁ f₁ v₁ θ₁, e₁ (QuotientAddGroup.mk (Finsupp.single p 1)) =
      Finsupp.single (cls₁ p.1.1) (p.sign σ₀₁ σ₁))
    {e₀ : Chain V₀ G₀ A₀ f₀ v₀ θ₀ ≃+ (C₀ →₀ ℤ)}
    (he₀ : ∀ p : Generator V₀ G₀ A₀ f₀ v₀ θ₀, e₀ (QuotientAddGroup.mk (Finsupp.single p 1)) =
      Finsupp.single (cls₀ p.1.1) (p.sign σ₀₀ σ₀)) (x : Chain V₁ G₁ A₁ f₁ v₁ θ₁) :
    e₀ (countHom N x) = Finsupp.liftAddHom
      (fun s => zmultiplesHom (C₀ →₀ ℤ) (Finsupp.equivFunOnFinite.symm (n s))) (e₁ x) := by
  classical
  have : Fintype C₀ := Fintype.ofFinite C₀
  have key (p : Generator V₁ G₁ A₁ f₁ v₁ θ₁) :
      e₀ (signedSum N (QuotientAddGroup.mk (Finsupp.single p 1) : Chain V₁ G₁ A₁ f₁ v₁ θ₁)) =
        p.sign σ₀₁ σ₁ • Finsupp.equivFunOnFinite.symm (n (cls₁ p.1.1)) := by
    let S : Finset (Σ _ : C₀, X) :=
      Finset.univ.sigma fun t => (hN.finite (cls₁ p.1.1) t).toFinset
    have hS {t : C₀} {O : X} : (⟨t, O⟩ : Σ _ : C₀, X) ∈ S ↔
        O ∈ countedPoints N cls₁ cls₀ (cls₁ p.1.1) t := by
      simp [S]
    let ζ : (Σ _ : C₀, X) → Chain V₀ G₀ A₀ f₀ v₀ θ₀ := fun y =>
      e₀.symm (Finsupp.single y.1 (p.sign σ₀₁ σ₁ * ε y.2))
    have hcount (z : Chain V₀ G₀ A₀ f₀ v₀ θ₀) :
        signedCount N (QuotientAddGroup.mk (Finsupp.single p 1) : Chain V₁ G₁ A₁ f₁ v₁ θ₁) z =
          (S.filter fun y => ζ y = z).card := by
      rw [← Set.ncard_coe_finset, ← Set.InjOn.ncard_image (f := Sigma.snd)]
      · refine congrArg Set.ncard (Set.ext fun O => ⟨?_, ?_⟩)
        · rintro ⟨δ, p', q, τ, hO, hp, rfl⟩
          have hp' := congrArg e₁ hp
          rw [he₁, map_zsmul, he₁, Finsupp.smul_single, smul_eq_mul,
            Finsupp.single_eq_single_iff] at hp'
          obtain ⟨hcls, hsign⟩ := hp'.resolve_right fun h => (h₁.isUnit_sign p).ne_zero h.1
          refine ⟨⟨cls₀ q.1.1, O⟩, ?_, rfl⟩
          rw [Finset.mem_coe, Finset.mem_filter, hS]
          refine ⟨⟨p', q, τ, hO, hcls.symm, rfl⟩, e₀.injective ?_⟩
          have hq2 := Int.isUnit_mul_self (h₀.isUnit_sign q)
          rw [AddEquiv.apply_symm_apply, map_zsmul, he₀, Finsupp.smul_single, smul_eq_mul,
            hN.eq hO, hsign]
          congr 1
          linear_combination -(δ : ℤ) * p'.sign σ₀₁ σ₁ * ε O * hq2
        · rintro ⟨⟨t, O⟩, hy, rfl⟩
          rw [Finset.mem_coe, Finset.mem_filter, hS] at hy
          obtain ⟨⟨p', q, τ, hO, hp, rfl⟩, rfl⟩ := hy
          obtain ⟨δ, hδ⟩ := (h₁.isUnit_sign p).mul (h₁.isUnit_sign p')
          refine ⟨δ, p', q, τ, hO, by rw [hδ, h₁.mk_single_eq hp.symm], e₀.injective ?_⟩
          have hp2 := Int.isUnit_mul_self (h₁.isUnit_sign p')
          have hq2 := Int.isUnit_mul_self (h₀.isUnit_sign q)
          rw [AddEquiv.apply_symm_apply, map_zsmul, he₀, Finsupp.smul_single, smul_eq_mul,
            hN.eq hO, hδ]
          congr 1
          linear_combination -p.sign σ₀₁ σ₁ * ε O * hp2 -
            p.sign σ₀₁ σ₁ * p'.sign σ₀₁ σ₁ * p'.sign σ₀₁ σ₁ * ε O * hq2
      · rintro ⟨t, O⟩ hy ⟨t', O'⟩ hy' hO
        obtain rfl : O = O' := hO
        rw [Finset.mem_coe, Finset.mem_filter, hS] at hy hy'
        obtain ⟨p', q, τ, hO, -, -⟩ := hy.1
        have h := e₀.symm.injective (hy.2.trans hy'.2.symm)
        rw [Finsupp.single_eq_single_iff] at h
        obtain rfl : t = t' :=
          (h.resolve_right fun h => ((h₁.isUnit_sign p).mul (hN.isUnit hO)).ne_zero h.1).1
        rfl
    have hsum : (signedSum N (QuotientAddGroup.mk (Finsupp.single p 1) :
        Chain V₁ G₁ A₁ f₁ v₁ θ₁) : Chain V₀ G₀ A₀ f₀ v₀ θ₀) = ∑ y ∈ S, ζ y := by
      rw [signedSum, finsum_eq_sum_of_support_subset (s := S.image ζ)]
      · refine (Finset.sum_congr rfl fun z _ => ?_).trans (Finset.sum_comp id ζ).symm
        rw [hcount, id]
      · intro z hz
        by_contra hz'
        rw [Function.mem_support, hcount, Finset.card_eq_zero.2, zero_nsmul] at hz
        · exact hz rfl
        · exact Finset.filter_eq_empty_iff.2 fun y hy h => hz' (Finset.mem_image.2 ⟨y, hy, h⟩)
    refine Finsupp.ext fun t => ?_
    rw [hsum, map_sum, Finsupp.finsetSum_apply, Finsupp.smul_apply,
      Finsupp.equivFunOnFinite_symm_apply_apply, hN.eq_sum,
      finsum_mem_eq_finite_toFinset_sum _ (hN.finite _ _), Finset.smul_sum, Finset.sum_sigma,
      Finset.sum_eq_single t]
    · exact Finset.sum_congr rfl fun O _ => by simp [ζ]
    · intro t' _ ht
      exact Finset.sum_eq_zero fun O _ => by simp [ζ, ht]
    · simp
  have h : e₀.toAddMonoidHom.comp (countHom N) = (Finsupp.liftAddHom
      (fun s => zmultiplesHom (C₀ →₀ ℤ) (Finsupp.equivFunOnFinite.symm (n s)))).comp
        e₁.toAddMonoidHom :=
    QuotientAddGroup.addMonoidHom_ext _ <| Finsupp.addHom_ext' fun p => AddMonoidHom.ext_int <| by
      simp [countHom_single, key, he₁]
  exact DFunLike.congr_fun h x

variable (V₁ V₀ G₁ G₀ A₁ A₀ f₁ f₀ v₁ v₀) in
/-- The points `x`, for which `P β β' x` says that `x` lies between the critical points `β` and `β'`
and `N β o β' o' x τ` that it carries the framing `o` of `β` to `τ` times the framing `o'` of `β'`,
have the signs `ε`, and `n s t` is the sum of the signs of the points between the classes `s` and
`t`. -/
structure HasPointSigns (P : Form → Form → X → Prop)
    (N : Form → Border PairPath PairPath → Form → Border PairPath PairPath → X → ℤ → Prop)
    (cls₁ : Form → C₁) (cls₀ : Form → C₀) (σ₁ σ₀ : Form → Border PairPath PairPath → ℤ) (ε : X → ℤ)
    (n : C₁ → C₀ → ℤ) : Prop where
  mem {β β' x} : P β β' x → β ∈ criticalSet V₁ G₁ A₁ f₁ ∧ β' ∈ criticalSet V₀ G₀ A₀ f₀
  finite (s : C₁) (t : C₀) : {x | ∃ β β', P β β' x ∧ cls₁ β = s ∧ cls₀ β' = t}.Finite
  isUnit {β β' x} : P β β' x → IsUnit (ε x)
  of {β o β' o' x τ} : β ∈ criticalSet V₁ G₁ A₁ f₁ → β' ∈ criticalSet V₀ G₀ A₀ f₀ →
    N β o β' o' x τ → P β β' x
  iff {β o β' o' x τ} : P β β' x → (cylinderData V₁ G₁).IsFraming (endOperator V₁ G₁ f₁ v₁ β) o →
    (cylinderData V₀ G₀).IsFraming (endOperator V₀ G₀ f₀ v₀ β') o' →
      (N β o β' o' x τ ↔ τ = σ₁ β o * σ₀ β' o' * ε x)
  eq_sum (s : C₁) (t : C₀) : n s t = ∑ᶠ x ∈ {x | ∃ β β', P β β' x ∧ cls₁ β = s ∧ cls₀ β' = t}, ε x

/-- **A signed count of points** is given by their numbers, up to the signs of the framings of the
base points. -/
theorem HasPointSigns.countHom_apply [Finite C₀] {P : Form → Form → X → Prop}
    {N : Form → Border PairPath PairPath → Form → Border PairPath PairPath → X → ℤ → Prop}
    (hN : HasPointSigns V₁ V₀ G₁ G₀ A₁ A₀ f₁ f₀ v₁ v₀ P N cls₁ cls₀ σ₁ σ₀ ε n)
    (h₁ : IsOriented V₁ G₁ A₁ f₁ v₁ θ₁ cls₁ σ₀₁ σ₁) (h₀ : IsOriented V₀ G₀ A₀ f₀ v₀ θ₀ cls₀ σ₀₀ σ₀)
    {e₁ : Chain V₁ G₁ A₁ f₁ v₁ θ₁ ≃+ (C₁ →₀ ℤ)}
    (he₁ : ∀ p : Generator V₁ G₁ A₁ f₁ v₁ θ₁, e₁ (QuotientAddGroup.mk (Finsupp.single p 1)) =
      Finsupp.single (cls₁ p.1.1) (p.sign σ₀₁ σ₁))
    {e₀ : Chain V₀ G₀ A₀ f₀ v₀ θ₀ ≃+ (C₀ →₀ ℤ)}
    (he₀ : ∀ p : Generator V₀ G₀ A₀ f₀ v₀ θ₀, e₀ (QuotientAddGroup.mk (Finsupp.single p 1)) =
      Finsupp.single (cls₀ p.1.1) (p.sign σ₀₀ σ₀)) {τ₁ τ₀ : Border PairPath PairPath}
    (hτ₁ : (cylinderData V₁ G₁).IsFraming (endOperator V₁ G₁ f₁ v₁ θ₁) τ₁)
    (hτ₀ : (cylinderData V₀ G₀).IsFraming (endOperator V₀ G₀ f₀ v₀ θ₀) τ₀)
    (y : Chain V₁ G₁ A₁ f₁ v₁ θ₁) :
    e₀ (countHom (fun p q x τ => p.1.2.1 = τ₁ ∧ q.1.2.1 = τ₀ ∧
        N p.1.1 p.1.2.2 q.1.1 q.1.2.2 x τ) y) = (σ₀₁ τ₁ * σ₀₀ τ₀) • Finsupp.liftAddHom
      (fun s => zmultiplesHom (C₀ →₀ ℤ) (Finsupp.equivFunOnFinite.symm (n s))) (e₁ y) := by
  have hset (s : C₁) (t : C₀) : countedPoints (fun (p : Generator V₁ G₁ A₁ f₁ v₁ θ₁)
      (q : Generator V₀ G₀ A₀ f₀ v₀ θ₀) x τ => p.1.2.1 = τ₁ ∧ q.1.2.1 = τ₀ ∧
        N p.1.1 p.1.2.2 q.1.1 q.1.2.2 x τ) cls₁ cls₀ s t =
      {x | ∃ β β', P β β' x ∧ cls₁ β = s ∧ cls₀ β' = t} := by
    refine Set.ext fun x => ⟨?_, ?_⟩
    · rintro ⟨p, q, τ, ⟨-, -, h⟩, hs, ht⟩
      exact ⟨_, _, hN.of p.mem_criticalSet q.mem_criticalSet h, hs, ht⟩
    · rintro ⟨β, β', h, hs, ht⟩
      obtain ⟨hβ, hβ'⟩ := hN.mem h
      obtain ⟨o, ho⟩ := h₁.exists_isFraming hβ
      obtain ⟨o', ho'⟩ := h₀.exists_isFraming hβ'
      exact ⟨⟨(β, τ₁, o), hβ.1, hβ.2, hτ₁, ho⟩, ⟨(β', τ₀, o'), hβ'.1, hβ'.2, hτ₀, ho'⟩, _,
        ⟨rfl, rfl, (hN.iff h ho ho').2 rfl⟩, hs, ht⟩
  have hu := (h₁.isUnit_base hτ₁).mul (h₀.isUnit_base hτ₀)
  have h : HasCounts (fun (p : Generator V₁ G₁ A₁ f₁ v₁ θ₁) (q : Generator V₀ G₀ A₀ f₀ v₀ θ₀) x τ =>
      p.1.2.1 = τ₁ ∧ q.1.2.1 = τ₀ ∧ N p.1.1 p.1.2.2 q.1.1 q.1.2.2 x τ) cls₁ cls₀ σ₀₁ σ₁ σ₀₀ σ₀
      (fun x => σ₀₁ τ₁ * σ₀₀ τ₀ * ε x) (fun s t => σ₀₁ τ₁ * σ₀₀ τ₀ * n s t) := by
    refine ⟨fun s t => hset s t ▸ hN.finite s t, fun {p q _ _} h => hu.mul
      (hN.isUnit (hN.of p.mem_criticalSet q.mem_criticalSet h.2.2)),
      fun {p q x τ} h => ?_, fun s t => ?_⟩
    · obtain ⟨rfl, rfl, h⟩ := h
      have h1 := Int.isUnit_mul_self (h₁.isUnit_base hτ₁)
      have h2 := Int.isUnit_mul_self (h₀.isUnit_base hτ₀)
      rw [(hN.iff (hN.of p.mem_criticalSet q.mem_criticalSet h) p.2.2.2.2 q.2.2.2.2).1 h,
        Generator.sign, Generator.sign]
      linear_combination (-σ₁ p.1.1 p.1.2.2 * σ₀ q.1.1 q.1.2.2 * ε x) * h1 -
        σ₁ p.1.1 p.1.2.2 * σ₀ q.1.1 q.1.2.2 * ε x * σ₀₁ p.1.2.1 * σ₀₁ p.1.2.1 * h2
    · rw [hset, hN.eq_sum, mul_finsum_mem]
  refine (h.countHom_apply h₁ h₀ he₁ he₀ y).trans ?_
  refine DFunLike.congr_fun (g := (σ₀₁ τ₁ * σ₀₀ τ₀) • Finsupp.liftAddHom (fun s =>
    zmultiplesHom (C₀ →₀ ℤ) (Finsupp.equivFunOnFinite.symm (n s)))) ?_ (e₁ y)
  exact Finsupp.addHom_ext' fun s => AddMonoidHom.ext_int (Finsupp.ext fun t => by simp)

end Count

section Cobordism

variable {n₁ n₀ : ℕ} {Γ₁ : ArcLink (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₁}
  {Γ₀ : ArcLink (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₀} {M₁ M₀ : Form}
  {a₁ : AuxData Γ₁ M₁} {a₀ : AuxData Γ₀ M₀} {J₁ : TangentField Γ₁.link}
  {J₀ : TangentField Γ₀.link} {S : Set (ℝ × ℍ[ℝ])} {C₁ C₀ : Type}

/-- The orbit `O` is one of isolated solutions from `β₁` to `β₀`. -/
def IsSolutionOrbit (c : CobordismData S a₁ a₀) (β₁ β₀ : Form) (O : Set PairPath) : Prop :=
  ∃ A, β₁ ∈ criticalSet Γ₁.complement a₁.metric M₁ a₁.perturbation ∧
    β₀ ∈ criticalSet Γ₀.complement a₀.metric M₀ a₀.perturbation ∧
      IsOrbifoldForm S c.complement c.metric c.model (A - c.model) ∧
        IsIsolatedInstanton c.complement c.metric c.perturbation c.model M₁ M₀ β₁ β₀ A ∧
          O = cobordismGaugeOrbit c.complement A

/-- The isolated solutions over the cobordism have signs: `ε` is the sign of an orbit, and `n s t`
is the sum of the signs of the orbits from `s` to `t`. -/
structure HasSolutionSigns (c : CobordismData S a₁ a₀)
    (j : AlmostComplexStructure S J₁ J₀) (cls₁ : Form → C₁) (cls₀ : Form → C₀)
    (σ₁ σ₀ : Form → Border PairPath PairPath → ℤ) (ε : Set PairPath → ℤ) (n : C₁ → C₀ → ℤ) :
    Prop where
  finite (s : C₁) (t : C₀) :
    {O | ∃ β₁ β₀, IsSolutionOrbit c β₁ β₀ O ∧ cls₁ β₁ = s ∧ cls₀ β₀ = t}.Finite
  isUnit {β₁ β₀ O} : IsSolutionOrbit c β₁ β₀ O → IsUnit (ε O)
  hasTransportSign_iff {β₁ β₀ A b₁ b₀ τ} :
    β₁ ∈ criticalSet Γ₁.complement a₁.metric M₁ a₁.perturbation →
    β₀ ∈ criticalSet Γ₀.complement a₀.metric M₀ a₀.perturbation →
    IsOrbifoldForm S c.complement c.metric c.model (A - c.model) →
    IsIsolatedInstanton c.complement c.metric c.perturbation c.model M₁ M₀ β₁ β₀ A →
    (cylinderData Γ₁.complement a₁.metric).IsFraming (endOperator Γ₁.complement a₁.metric
      a₁.perturbation (unitField a₁.metric J₁.toFun) β₁) b₁ →
    (cylinderData Γ₀.complement a₀.metric).IsFraming (endOperator Γ₀.complement a₀.metric
      a₀.perturbation (unitField a₀.metric J₀.toFun) β₀) b₀ →
    (HasTransportSign c.complement c.metric c.perturbation (j.orthogonal c.metric)
      (fun T => b₁.transport (shift (-T)) (shift T)) b₀ A τ ↔
        τ = σ₁ β₁ b₁ * σ₀ β₀ b₀ * ε (cobordismGaugeOrbit c.complement A))
  eq_sum (s : C₁) (t : C₀) : n s t =
    ∑ᶠ O ∈ {O | ∃ β₁ β₀, IsSolutionOrbit c β₁ β₀ O ∧ cls₁ β₁ = s ∧ cls₀ β₀ = t}, ε O

variable {c : CobordismData S a₁ a₀} {j : AlmostComplexStructure S J₁ J₀}
  {cls₁ : Form → C₁} {cls₀ : Form → C₀} {σ₀₁ σ₀₀ ρ : Border PairPath PairPath → ℤ}
  {σ₁ σ₀ : Form → Border PairPath PairPath → ℤ} {ε : Set PairPath → ℤ} {n : C₁ → C₀ → ℤ}

/-- The isolated solutions over the cobordism have signs for all singular bundle data that agree
with those of `c` away from `T`: `ε` is the sign of an orbit, and `n s t` is the sum of the signs of
the orbits from `s` to `t`. -/
structure HasTotalSigns (c : CobordismData S a₁ a₀) (T : Set (ℝ × ℍ[ℝ]))
    (j : AlmostComplexStructure S J₁ J₀) (cls₁ : Form → C₁) (cls₀ : Form → C₀)
    (σ₁ σ₀ : Form → Border PairPath PairPath → ℤ) (ε : Set PairPath → ℤ) (n : C₁ → C₀ → ℤ) :
    Prop where
  hasSolutionSigns {c'} : c' ∈ c.bundles T → ∃ m, HasSolutionSigns c' j cls₁ cls₀ σ₁ σ₀ ε m
  finite (s : C₁) (t : C₀) : {O | ∃ β₁ β₀, (∃ c' ∈ c.bundles T, IsSolutionOrbit c' β₁ β₀ O) ∧
    cls₁ β₁ = s ∧ cls₀ β₀ = t}.Finite
  eq_sum (s : C₁) (t : C₀) : n s t = ∑ᶠ O ∈ {O | ∃ β₁ β₀,
    (∃ c' ∈ c.bundles T, IsSolutionOrbit c' β₁ β₀ O) ∧ cls₁ β₁ = s ∧ cls₀ β₀ = t}, ε O

/-- Without closed components there are no other singular bundle data. -/
theorem HasSolutionSigns.hasTotalSigns (h : HasSolutionSigns c j cls₁ cls₀ σ₁ σ₀ ε n) :
    HasTotalSigns c ∅ j cls₁ cls₀ σ₁ σ₀ ε n := by
  refine ⟨fun {c'} hc' => ⟨n, ?_⟩, ?_, ?_⟩
  · rw [c.bundles_empty] at hc'
    exact Set.mem_singleton_iff.1 hc' ▸ h
  · simpa [c.bundles_empty] using h.finite
  · simpa [c.bundles_empty] using h.eq_sum

/-- **The map of a cobordism** is given by the numbers of solutions for all singular bundle data, up
to one sign. -/
theorem HasTotalSigns.cobordismChainMap_apply [Finite C₀] {T : Set (ℝ × ℍ[ℝ])}
    (hn : HasTotalSigns c T j cls₁ cls₀ σ₁ σ₀ ε n)
    (hρ : ∀ c' ∈ c.bundles T, ∃ ρ, HasBaseSigns c' j σ₀₁ σ₀₀ ρ)
    (h₁ : IsOriented Γ₁.complement a₁.metric M₁ a₁.perturbation (unitField a₁.metric J₁.toFun)
      a₁.basepoint cls₁ σ₀₁ σ₁)
    (h₀ : IsOriented Γ₀.complement a₀.metric M₀ a₀.perturbation (unitField a₀.metric J₀.toFun)
      a₀.basepoint cls₀ σ₀₀ σ₀)
    {e₁ : FloerChain a₁ J₁ ≃+ (C₁ →₀ ℤ)} (he₁ : ∀ p : Generator _ _ _ _ _ _,
      e₁ (QuotientAddGroup.mk (Finsupp.single p 1)) = Finsupp.single (cls₁ p.1.1) (p.sign σ₀₁ σ₁))
    {e₀ : FloerChain a₀ J₀ ≃+ (C₀ →₀ ℤ)} (he₀ : ∀ p : Generator _ _ _ _ _ _,
      e₀ (QuotientAddGroup.mk (Finsupp.single p 1)) = Finsupp.single (cls₀ p.1.1) (p.sign σ₀₀ σ₀))
    (ht₁ : IsTame Γ₁.complement a₁.metric M₁ a₁.perturbation)
    (ht₀ : IsTame Γ₀.complement a₀.metric M₀ a₀.perturbation)
    (hT : IsClosedPart S T) (hreg : ∀ c' ∈ c.bundles T, c'.IsTransverse)
    (τ₁ : baseFramings a₁ J₁) (τ₀ : baseFramings a₀ J₀) (x : FloerChain a₁ J₁) :
    e₀ (cobordismChainMap c j hT hreg τ₁ τ₀ x) = (σ₀₁ τ₁ * σ₀₀ τ₀) • Finsupp.liftAddHom
      (fun s => zmultiplesHom (C₀ →₀ ℤ) (Finsupp.equivFunOnFinite.symm (n s))) (e₁ x) := by
  have hτ₁ := τ₁.2
  have hτ₀ := τ₀.2
  obtain ⟨-, ⟨⟨b₁, -, rfl⟩, -⟩, hb₁, -⟩ := hτ₁
  obtain ⟨-, ⟨⟨b₀, -, rfl⟩, -⟩, hb₀, -⟩ := hτ₀
  have k₁ : (cylinderData Γ₁.complement a₁.metric).HasFramingSigns (endOperator Γ₁.complement
    a₁.metric a₁.perturbation (unitField a₁.metric J₁.toFun) a₁.basepoint) σ₀₁ :=
      ⟨h₁.isUnit_base, h₁.hasRelSign_base⟩
  have k₀ : (cylinderData Γ₀.complement a₀.metric).HasFramingSigns (endOperator Γ₀.complement
    a₀.metric a₀.perturbation (unitField a₀.metric J₀.toFun) a₀.basepoint) σ₀₀ :=
      ⟨h₀.isUnit_base, h₀.hasRelSign_base⟩
  have h : HasPointSigns Γ₁.complement Γ₀.complement a₁.metric a₀.metric M₁ M₀ a₁.perturbation
      a₀.perturbation (unitField a₁.metric J₁.toFun) (unitField a₀.metric J₀.toFun)
      (fun β β' O => ∃ c' ∈ c.bundles T, IsSolutionOrbit c' β β' O)
      (fun β b β' b' O σ => O ∈ c.fullModuliSpace T β β' 0 ∧
        ∃ c' ∈ c.bundles T, ∃ A o₁ o₀, O = cobordismGaugeOrbit c'.complement A ∧
          (τ₁.1, b) ∈ o₁.1 ×ˢ o₁.2 ∧ (τ₀.1, b') ∈ o₀.1 ×ˢ o₀.2 ∧
          IsCobordismSign c' j (c'.complexOrientation j c'.baseConnection τ₁ τ₀) β β' o₁ o₀ A σ)
      cls₁ cls₀ σ₁ σ₀ ε n := by
    refine ⟨fun h => ?_, hn.finite, fun h => ?_, fun _ _ h => ?_,
      fun {β b β' b' O τ} h hb hb' => ?_, hn.eq_sum⟩
    · obtain ⟨c', -, A, h1, h2, -⟩ := h
      exact ⟨h1, h2⟩
    · obtain ⟨c', hc', h⟩ := h
      obtain ⟨m, hm⟩ := hn.hasSolutionSigns hc'
      exact hm.isUnit h
    · obtain ⟨-, c', hc', A, o₁, o₀, rfl, -, -, ⟨h1, h2⟩, ⟨h3, h4⟩, -⟩ := h
      exact ⟨c', hc', A, h1, h2, h3.1, h4, rfl⟩
    · constructor
      · rintro ⟨-, c', hc', A, o₁, o₀, rfl, ⟨ho₁, hbo⟩, ⟨ho₀, hbo'⟩, h2⟩
        obtain ⟨m, hm⟩ := hn.hasSolutionSigns hc'
        obtain ⟨ρ, hρ⟩ := hρ c' hc'
        obtain ⟨⟨h3, h4⟩, ⟨h5, h6⟩, h7⟩ :=
          (hρ.isCobordismSign_iff k₁ k₀ h2.2.2.2.1 h2.2.2.2.2.1 ho₁ ho₀).1 h2
        obtain ⟨e, he⟩ : ∃ e : Border PairPath PairPath, e.m = 0 ∧ e.n = 0 :=
          ⟨⟨0, 0, Fin.elim0, fun _ => Fin.elim0, 0⟩, rfl, rfl⟩
        have h9 := h7 e he b hbo b' hbo'
        simp only [Border.append_of_level_zero_left he, Border.productSign_of_level_zero he,
          one_mul] at h9
        exact (hm.hasTransportSign_iff h3 h4 h5.1 h6 hb hb').1 h9
      · rintro rfl
        obtain ⟨c', hc', A, h3, h4, h5, h6, rfl⟩ := h
        obtain ⟨m, hm⟩ := hn.hasSolutionSigns hc'
        obtain ⟨ρ, hρ⟩ := hρ c' hc'
        have q₁ : (cylinderData Γ₁.complement a₁.metric).HasFramingSigns (endOperator Γ₁.complement
          a₁.metric a₁.perturbation (unitField a₁.metric J₁.toFun) β) (σ₁ β) :=
            ⟨h₁.isUnit h3, h₁.hasRelSign h3⟩
        have q₀ : (cylinderData Γ₀.complement a₀.metric).HasFramingSigns (endOperator Γ₀.complement
          a₀.metric a₀.perturbation (unitField a₀.metric J₀.toFun) β') (σ₀ β') :=
            ⟨h₀.isUnit h4, h₀.hasRelSign h4⟩
        obtain ⟨o₁, ho₁, hbo⟩ := q₁.exists_mem_orientations hb
        obtain ⟨o₀, ho₀, hbo'⟩ := q₀.exists_mem_orientations hb'
        obtain ⟨t₁, ht₁, hbt⟩ := k₁.exists_mem_orientations hb₁
        obtain ⟨t₀, ht₀, hbt'⟩ := k₀.exists_mem_orientations hb₀
        refine ⟨Set.mem_biUnion hc' ⟨β, AuxData.mem_gaugeClass_self h3, β',
          AuxData.mem_gaugeClass_self h4, A, rfl, ⟨h5, h6.1⟩, .of_bijOn h6.2⟩, c', hc', A,
          (t₁, o₁), (t₀, o₀), rfl, ⟨hbt, hbo⟩, ⟨hbt', hbo'⟩, (hρ.isCobordismSign_iff
            (o₁ := (t₁, o₁)) (o₀ := (t₀, o₀)) k₁ k₀ ⟨⟨ht₁, .inr fun _ _ _ => rfl⟩, ho₁, .inl h3⟩
              ⟨⟨ht₀, .inr fun _ _ _ => rfl⟩, ho₀, .inl h4⟩ hbt hbt').2
                ⟨⟨h3, h4⟩, ⟨⟨h5, h6.1⟩, h6⟩, fun e he u hu u' hu' => ?_⟩⟩
        obtain ⟨h7, h8⟩ := q₁.eq_of_mem ho₁ hu hbo
        obtain ⟨h9, h10⟩ := q₀.eq_of_mem ho₀ hu' hbo'
        simp only [Border.append_of_level_zero_left he]
        rw [hm.hasTransportSign_iff h3 h4 h5 h6 h7 h9, h8, h10, Border.productSign_of_level_zero he,
          one_mul]
  have h1 (b₁ : AuxData Γ₁ M₁) (b₀ : AuxData Γ₀ M₀) (h1 : b₁ = a₁) (h0 : b₀ = a₀) (e₁' :
      Chain Γ₁.complement b₁.metric M₁ b₁.perturbation (unitField b₁.metric J₁.toFun)
        b₁.basepoint ≃+ (C₁ →₀ ℤ)) (h₂ : ∀ p : Generator _ _ _ _ _ _,
        e₁' (QuotientAddGroup.mk (Finsupp.single p 1)) =
          Finsupp.single (cls₁ p.1.1) (p.sign σ₀₁ σ₁)) (e₀' :
      Chain Γ₀.complement b₀.metric M₀ b₀.perturbation (unitField b₀.metric J₀.toFun)
        b₀.basepoint ≃+ (C₀ →₀ ℤ)) (h₃ : ∀ p : Generator _ _ _ _ _ _,
        e₀' (QuotientAddGroup.mk (Finsupp.single p 1)) =
          Finsupp.single (cls₀ p.1.1) (p.sign σ₀₀ σ₀)) (y) :
      e₀' (countHom (fun p q O σ => p.1.2.1 = ↑τ₁ ∧ q.1.2.1 = ↑τ₀ ∧
        O ∈ c.fullModuliSpace T p.1.1 q.1.1 0 ∧ ∃ c' ∈ c.bundles T, ∃ A o₁ o₀,
          O = cobordismGaugeOrbit c'.complement A ∧ p.1.2 ∈ o₁.1 ×ˢ o₁.2 ∧
            q.1.2 ∈ o₀.1 ×ˢ o₀.2 ∧
            IsCobordismSign c' j (c'.complexOrientation j c'.baseConnection τ₁ τ₀)
              p.1.1 q.1.1 o₁ o₀ A σ) y) =
        (σ₀₁ τ₁ * σ₀₀ τ₀) • Finsupp.liftAddHom (fun s => zmultiplesHom (C₀ →₀ ℤ)
          (Finsupp.equivFunOnFinite.symm (n s))) (e₁' y) := by
    subst h1 h0
    refine Eq.trans (congrArg (fun N => e₀' (countHom N y)) ?_)
      (h.countHom_apply h₁ h₀ h₂ h₃ hb₁ hb₀ y)
    funext p q O σ
    refine propext (and_congr_right fun hp => and_congr_right fun hq => ?_)
    rw [← hp, ← hq]
  exact h1 a₁.tame a₀.tame (a₁.tame_eq ht₁) (a₀.tame_eq ht₀) e₁ he₁ e₀ he₀ x

/-- **The map of a cobordism** is given by the numbers of solutions, up to one sign. -/
theorem HasSolutionSigns.cobordismChainMap_apply [Finite C₀]
    (hn : HasSolutionSigns c j cls₁ cls₀ σ₁ σ₀ ε n) (hρ : HasBaseSigns c j σ₀₁ σ₀₀ ρ)
    (h₁ : IsOriented Γ₁.complement a₁.metric M₁ a₁.perturbation (unitField a₁.metric J₁.toFun)
      a₁.basepoint cls₁ σ₀₁ σ₁)
    (h₀ : IsOriented Γ₀.complement a₀.metric M₀ a₀.perturbation (unitField a₀.metric J₀.toFun)
      a₀.basepoint cls₀ σ₀₀ σ₀)
    {e₁ : FloerChain a₁ J₁ ≃+ (C₁ →₀ ℤ)} (he₁ : ∀ p : Generator _ _ _ _ _ _,
      e₁ (QuotientAddGroup.mk (Finsupp.single p 1)) = Finsupp.single (cls₁ p.1.1) (p.sign σ₀₁ σ₁))
    {e₀ : FloerChain a₀ J₀ ≃+ (C₀ →₀ ℤ)} (he₀ : ∀ p : Generator _ _ _ _ _ _,
      e₀ (QuotientAddGroup.mk (Finsupp.single p 1)) = Finsupp.single (cls₀ p.1.1) (p.sign σ₀₀ σ₀))
    (ht₁ : IsTame Γ₁.complement a₁.metric M₁ a₁.perturbation)
    (ht₀ : IsTame Γ₀.complement a₀.metric M₀ a₀.perturbation)
    (hT : IsClosedPart S ∅) (hreg : ∀ c' ∈ c.bundles ∅, c'.IsTransverse)
    (τ₁ : baseFramings a₁ J₁) (τ₀ : baseFramings a₀ J₀) (x : FloerChain a₁ J₁) :
    e₀ (cobordismChainMap c j hT hreg τ₁ τ₀ x) = (σ₀₁ τ₁ * σ₀₀ τ₀) • Finsupp.liftAddHom
      (fun s => zmultiplesHom (C₀ →₀ ℤ) (Finsupp.equivFunOnFinite.symm (n s))) (e₁ x) :=
  hn.hasTotalSigns.cobordismChainMap_apply
    (fun _ hc' => ⟨ρ, Set.mem_singleton_iff.1 (c.bundles_empty.subset hc') ▸ hρ⟩) h₁ h₀ he₁ he₀ ht₁
    ht₀ hT hreg τ₁ τ₀ x

end Cobordism

end SingularInstanton
