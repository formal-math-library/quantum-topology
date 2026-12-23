/-
The centre of the equations of a stage of weak resolution.
-/
import Canon.Lemmas.FurtherNotions.WeightFiltration.Resolution.Exists
import Canon.Lemmas.FurtherNotions.WeightFiltration.Resolution.GlobalCentre
import Canon.Lemmas.FurtherNotions.WeightFiltration.Resolution.Stage
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# The centre of a stage

The equations of a stage, with the weight one, have a centre where they are most singular.

## Main results

* `FurtherNotions.WeightFiltration.IsChart.exists_isCentreNear`: at a point with local coordinates a
  weighted set of functions has a centre.
* `FurtherNotions.WeightFiltration.Stage.exists_isGlobalCentre`: the centre of the equations of a stage.
-/

universe u

namespace FurtherNotions.WeightFiltration

attribute [local instance] RingHom.ker_isPrime

/-- The weights of a chain decrease. -/
theorem IsChain.pairwise {A : Type*} [CommRing A] [Algebra ℚ A] {P : List A} {E : Set (ℚ × A)}
    {l : List (A × ℚ)} (h : IsChain P E l) : l.Pairwise fun p q => q.2 ≤ p.2 := by
  induction h with
  | nil => exact .nil
  | cons _ _ _ hl _ ih => exact .cons hl ih

/-- The weights of a chain are positive. -/
theorem IsChain.pos {A : Type*} [CommRing A] [Algebra ℚ A] {P : List A} {E : Set (ℚ × A)}
    {l : List (A × ℚ)} (h : IsChain P E l) : ∀ p ∈ l, 0 < p.2 := by
  induction h with
  | nil => simp
  | cons hw _ _ _ _ ih => simpa [hw] using ih

/-- Local coordinates at a point of a variety over the complex numbers are coordinates at its
maximal ideal. -/
theorem IsChart.exists_isCoordinateSystem {A κ : Type*} [CommRing A] [Algebra ℂ A] [Algebra ℚ A]
    [Fintype κ] {φ : A →ₐ[ℂ] ℂ} {x : κ → A} (h : IsChart φ x) :
    ∃ D u, IsCoordinateSystem (RingHom.ker φ) x Finset.univ D u [] := by
  obtain ⟨hx, ⟨u, D, hu, hD, hD'⟩, hspan⟩ := h
  refine ⟨fun i => (D i).restrictScalars ℚ, u, hu, fun i _ => hx i, by simp, by simp,
    fun i _ => hD i, fun i _ j _ hij => hD' i j hij, fun a ha => ?_⟩
  obtain ⟨v, hv, hva⟩ := hspan a ha
  exact ⟨v, hv, by simpa using hva⟩

/-- At a point with local coordinates at which a weighted set of functions vanishes, it has a
centre. -/
theorem IsChart.exists_isCentreNear {A : Type u} {κ : Type*} [CommRing A] [Algebra ℂ A]
    [Algebra ℚ A] [IsNoetherianRing A] [Finite κ] {φ : A →ₐ[ℂ] ℂ} {x : κ → A} (h : IsChart φ x)
    {E : Set (ℚ × A)} (hE : (Prod.fst '' E).Finite) (hφ : ∀ p ∈ E, 0 < p.1 ∧ φ p.2 = 0) :
    ∃ f l, IsCentreNear E φ f l := by
  have := Fintype.ofFinite κ
  obtain ⟨D, u, hD⟩ := h.exists_isCoordinateSystem
  obtain ⟨f, hf, l, -, hl, hlφ, hlR⟩ := exists_isCentre hD hE hφ
  exact ⟨f, l, hf, hl, fun p hp => (hlφ p hp).2, fun p hp => (hlφ p hp).1, fun r hr =>
    hlR _ ((IsLocalization.AtPrime.isUnit_to_map_iff _ (RingHom.ker r) f).2 hr)⟩

namespace Stage

variable {κ : Type} {d : ℕ} (X : Stage κ d)

/-- The equations of a stage with the weight one. -/
def weightedEqs : Set (ℚ × X.ring) :=
  {p | p.1 = 1 ∧ p.2 ∈ X.eqs}

instance : Algebra.FiniteType ℂ X.ring := by
  classical
  exact ⟨⟨Finset.univ.image X.coord, by simpa using X.adjoin_coord⟩⟩

/-- Two homomorphisms from the ring of functions agree if they agree on the coordinates. -/
theorem algHom_ext {B : Type*} [CommRing B] [Algebra ℂ B] {φ ψ : X.ring →ₐ[ℂ] B}
    (h : ∀ i, φ (X.coord i) = ψ (X.coord i)) : φ = ψ :=
  AlgHom.ext_of_adjoin_eq_top X.adjoin_coord (by rintro _ ⟨i, rfl⟩; exact h i)

/-- The inverse of an element of the torus acts as the inverse. -/
theorem act_comp_act_inv (t : Fin X.rank → ℂˣ) :
    (X.act t).comp (X.act t⁻¹) = AlgHom.id ℂ X.ring :=
  X.algHom_ext fun i => by
    rw [AlgHom.comp_apply, X.act_coord, map_smul, X.act_coord, smul_smul, ← Units.val_mul,
      ← Finset.prod_mul_distrib]
    simp

/-- An element of the torus acts by an automorphism of the ring of functions. -/
noncomputable def actEquiv (t : Fin X.rank → ℂˣ) : X.ring ≃ₐ[ℂ] X.ring :=
  AlgEquiv.ofAlgHom (X.act t) (X.act t⁻¹) (X.act_comp_act_inv t)
    (by simpa using X.act_comp_act_inv t⁻¹)

/-- The torus acts on the points. -/
theorem comp_act_mem_points {φ : X.ring →ₐ[ℂ] ℂ} (hφ : φ ∈ X.points) (t : Fin X.rank → ℂˣ) :
    φ.comp (X.act t) ∈ X.points := fun j => by
  obtain ⟨i, hi, hφi⟩ := hφ j
  refine ⟨i, hi, ?_⟩
  simp only [AlgHom.comp_apply, X.act_coord, map_smul, smul_eq_mul]
  exact mul_ne_zero (Units.ne_zero _) hφi

/-- The points of a stage form an open set. -/
theorem exists_forall_mem_points {φ : X.ring →ₐ[ℂ] ℂ} (hφ : φ ∈ X.points) :
    ∃ g, φ g ≠ 0 ∧ ∀ ψ : X.ring →ₐ[ℂ] ℂ, ψ g ≠ 0 → ψ ∈ X.points := by
  choose i hi hφi using hφ
  refine ⟨∏ j, X.coord (i j), by simpa [Finset.prod_ne_zero_iff] using hφi, fun ψ hψ j =>
    ⟨i j, hi j, ?_⟩⟩
  rw [map_prod, Finset.prod_ne_zero_iff] at hψ
  exact hψ j (Finset.mem_univ j)

variable {X}

/-- The weights of the equations are positive. -/
theorem pos_of_mem_weightedEqs {p : ℚ × X.ring} (hp : p ∈ X.weightedEqs) : 0 < p.1 := by
  rw [hp.1]
  exact one_pos

/-- At each of their zeros the equations have a centre. -/
theorem exists_isCentreNear {φ : X.ring →ₐ[ℂ] ℂ} (hφ : φ ∈ X.points)
    (h : ∀ p ∈ X.weightedEqs, φ p.2 = 0) : ∃ f l, IsCentreNear X.weightedEqs φ f l := by
  have : IsNoetherianRing X.ring := Algebra.FiniteType.isNoetherianRing ℂ X.ring
  obtain ⟨n, -, x, hx⟩ := X.exists_isChart φ hφ
  refine hx.exists_isCentreNear ((Set.finite_singleton 1).subset ?_)
    fun p hp => ⟨pos_of_mem_weightedEqs hp, h p hp⟩
  rintro _ ⟨p, hp, rfl⟩
  exact hp.1

/-- **The centre of the equations of a stage**: where they are most singular, the equations have a
centre, and it is stable under the torus. -/
theorem exists_isGlobalCentre (hX : X.zeros.Nonempty) :
    ∃ v I, IsGlobalCentre X.points X.weightedEqs v I ∧ ∀ t c, ∀ a ∈ I c, X.act t a ∈ I c := by
  obtain ⟨v, I, hI, hσ⟩ := WeightFiltration.exists_isGlobalCentre (X := X.points)
    (E := X.weightedEqs) (fun φ hφ => X.exists_forall_mem_points hφ)
    (fun p => pos_of_mem_weightedEqs) (hX.imp fun φ hφ => ⟨hφ.1, fun p hp => hφ.2 _ hp.2⟩)
    fun φ => exists_isCentreNear
  refine ⟨v, I, hI, fun t c a ha => hσ (X.actEquiv t) (fun φ hφ => ⟨X.comp_act_mem_points hφ t,
    X.comp_act_mem_points hφ t⁻¹⟩) (fun p hp => ⟨Ideal.subset_span ⟨hp.1, X.act_mem_eqs t _ hp.2⟩,
    Ideal.subset_span ⟨hp.1, X.act_mem_eqs t⁻¹ _ hp.2⟩⟩) c a ha⟩

/-- The points of the centre are zeros of the equations. -/
theorem mem_zeros_of_isGlobalCentre {v : List ℚ} {I : ℚ → Ideal X.ring}
    (hI : IsGlobalCentre X.points X.weightedEqs v I) {φ : X.ring →ₐ[ℂ] ℂ} (hφ : φ ∈ X.points)
    (h : ∀ a ∈ I 1, φ a = 0) : φ ∈ X.zeros :=
  ⟨hφ, fun g hg => h g (hI.mem (1, g) ⟨rfl, hg⟩)⟩

/-- The weights of the centre of the equations are the weights of a centre at one of its points. -/
theorem mem_weights_of_isGlobalCentre {v : List ℚ} {I : ℚ → Ideal X.ring}
    (hI : IsGlobalCentre X.points X.weightedEqs v I) : v ∈ X.weights := by
  obtain ⟨φ, hφ, hφI⟩ := hI.nonempty
  obtain ⟨f, l, h, -, rfl, -⟩ := hI.exists_isCentreNear φ hφ hφI
  have hc := h.isCentre φ h.apply_ne_zero
  have hle : X.eqs.map (algebraMap X.ring (Localization.AtPrime (RingHom.ker φ))) ≤
      weightIdeal (l.map (Prod.map (algebraMap X.ring _) id)) 1 ⊔ Ideal.span {z | z ∈ []} :=
    Ideal.map_le_iff_le_comap.2 fun g hg =>
      hc.mem_weightIdeal (p := (1, algebraMap X.ring _ g)) ⟨(1, g), ⟨rfl, hg⟩, rfl⟩
  refine ⟨φ, mem_zeros_of_isGlobalCentre hI hφ hφI, l.map (Prod.map (algebraMap X.ring _) id),
    hc.mono ?_ ?_, fun p hp => ?_, by rw [List.map_map]; rfl⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact ⟨hp.1, Ideal.mem_map_of_mem _ hp.2⟩
  · rintro ⟨c, g⟩ ⟨hc, hg⟩
    obtain rfl : c = 1 := hc
    exact ⟨one_pos, hle hg⟩
  · obtain ⟨p, hp', rfl⟩ := List.mem_map.1 hp
    exact (IsLocalization.AtPrime.to_map_mem_maximal_iff _ (RingHom.ker φ) _).2
      (h.apply_eq_zero p hp')

/-- The weights of the centre of the equations are the least ones. -/
theorem le_of_mem_weights {v : List ℚ} {I : ℚ → Ideal X.ring}
    (hI : IsGlobalCentre X.points X.weightedEqs v I) {v' : List ℚ} (hv' : v' ∈ X.weights) :
    v ≤ v' := by
  obtain ⟨φ, hφ, l', hl', hlφ, rfl⟩ := hv'
  obtain ⟨f, l, h, hv⟩ : ∃ f l, IsCentreNear X.weightedEqs φ f l ∧ v ≤ l.map Prod.snd := by
    by_cases h1 : ∀ a ∈ I 1, φ a = 0
    · obtain ⟨f, l, h, -, rfl, -⟩ := hI.exists_isCentreNear φ hφ.1 h1
      exact ⟨f, l, h, le_rfl⟩
    · push Not at h1
      obtain ⟨f, l, h⟩ := exists_isCentreNear hφ.1 fun p hp => hφ.2 _ hp.2
      exact ⟨f, l, h, (hI.lt φ hφ.1 f l h h1).le⟩
  refine hv.trans ?_
  have key := (h.isCentre φ h.apply_ne_zero).isChain.lt_or_eq (by simp) hl'.isChain.pairwise
    (fun p hp => ⟨hlφ p hp, hl'.isChain.pos p hp⟩) fun p hp => hl'.mem_weightIdeal ?_
  · rw [List.map_map] at key
    exact key.elim le_of_lt fun h => h.1.le
  · obtain ⟨p, hp, rfl⟩ := hp
    exact ⟨hp.1, Ideal.mem_map_of_mem _ hp.2⟩

end Stage

end FurtherNotions.WeightFiltration
