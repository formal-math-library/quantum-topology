/-
Closed surfaces of any genus as cyclic coverings of a closed surface of genus two.
-/
import Canon.Bridge.Proofs.Surface.DiffeomorphIsotopy
import Canon.Lemmas.Covering.FiniteCoveringManifold
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.Proofs.CoveringType
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.RootCovering
import Canon.Lemmas.FurtherProofs.PropertyP.Surfaces.Proofs.Crossing
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Surfaces of roots

The roots of the map across a band of a closed surface form a cyclic covering, which is connected
if the core of the band does not separate the surface.  Every closed surface of positive genus
with a map to the circle which winds once along a loop is such a covering of a surface of genus two.

## Main results

* `FurtherProofs.PropertyP.connectedSpace_rootSpace`
* `FurtherProofs.PropertyP.exists_diffeomorph_rootSpace`
-/

open Set Function Topology Bruschlinsky
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.PropertyP

open Canon (IsAnnularBand)
open Canon.IsAnnularBand (dualMap)
open Canon.Band (phase step contDiff_step)

variable {S R : Type} [TopologicalSpace S] [T2Space S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  {e : ℝ × ℝ → S}

/-- The map across a band. -/
def bandFun (he : IsAnnularBand (𝓡 2) e) : C(S, ℂ) :=
  ⟨fun s => dualMap e s, he.contMDiff_dualMap.continuous⟩

/-- **The roots of the map across a band form a connected covering** if the core does not separate
the surface. -/
theorem connectedSpace_rootSpace (he : IsAnnularBand (𝓡 2) e)
    (hcon : IsConnected {s | dualMap e s = 1}) {k : ℕ} [NeZero k] :
    ConnectedSpace (RootSpace k (bandFun he)) := by
  have hk : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne k)
  let w : ℝ → ℂ := fun s => Complex.exp (step s * (2 * Real.pi * Complex.I / k))
  have hw : ∀ s, w s ^ k = phase s := fun s => by
    simp only [w, phase, ← Complex.exp_nat_mul, Circle.coe_exp]
    congr 1
    push_cast
    field_simp
  have hw1 : w 1 = Complex.exp (2 * Real.pi * Complex.I / k) := by
    simp only [w]
    rw [step, Real.smoothTransition.one_of_one_le (by norm_num), Complex.ofReal_one, one_mul]
  have hw0 : w (-1) = 1 := by
    simp only [w]
    rw [step, Real.smoothTransition.zero_of_nonpos (by norm_num), Complex.ofReal_zero, zero_mul,
      Complex.exp_zero]
  have hone : ∀ t s, 1 / 2 ≤ |s| → dualMap e (e (t, s)) = 1 := fun t s hs => by
    rw [he.dualMap_apply, phase_eq_one_iff]
    exact hs
  have harc : ∀ {ζ : ℂ}, ζ ^ k = 1 → ∀ t, ∃ a : ℝ → RootSpace k (bandFun he), Continuous a ∧
      ∀ s, (a s).proj = e (t, s) ∧ (a s).root = ζ * w s := fun {ζ} hζ t => by
    have h1 : ∀ s, bandFun he (e (t, s)) = (ζ * w s) ^ k := fun s => by
      rw [mul_pow, hζ, one_mul, hw, ← he.dualMap_apply (t, s)]
      rfl
    have h0 : ζ ≠ 0 := by
      rintro rfl
      simp [NeZero.ne] at hζ
    refine ⟨fun s => .mk _ _ (mul_ne_zero h0 (Complex.exp_ne_zero _)) (h1 s),
      RootSpace.continuous_iff.2 ⟨he.contMDiff.continuous.comp (by fun_prop), ?_⟩,
      fun s => ⟨rfl, rfl⟩⟩
    have := contDiff_step.continuous
    show Continuous fun s => ζ * w s
    fun_prop
  have hflat : ∀ p q : RootSpace k (bandFun he), dualMap e p.proj = 1 → dualMap e q.proj = 1 →
      p.root = q.root → q ∈ connectedComponent p := fun p q hp hq hpq => by
    have := isConnected_iff_connectedSpace.1 hcon
    have h1 : ∀ s : {s | dualMap e s = 1}, bandFun he s = p.root ^ k := fun s => by
      rw [p.root_pow]
      exact congrArg ((↑) : Circle → ℂ) (s.2.trans hp.symm)
    have h2 : Continuous fun s : {s | dualMap e s = 1} =>
        RootSpace.mk (F := bandFun he) s.1 p.root p.root_ne_zero (h1 s) :=
      RootSpace.continuous_iff.2 ⟨continuous_subtype_val, continuous_const⟩
    exact (isPreconnected_range h2).subset_connectedComponent
      ⟨⟨p.proj, hp⟩, RootSpace.ext (p' := p) rfl rfl⟩
      ⟨⟨q.proj, hq⟩, RootSpace.ext (p' := q) rfl hpq⟩
  let p₀ : RootSpace k (bandFun he) := .mk (e (0, -1)) 1 one_ne_zero (by
    rw [one_pow]
    exact congrArg ((↑) : Circle → ℂ) (hone 0 (-1) (by norm_num)))
  have hstep : ∀ (m : ℕ) (p : RootSpace k (bandFun he)), dualMap e p.proj = 1 →
      p.root = w 1 ^ m → p ∈ connectedComponent p₀ := by
    intro m
    induction m with
    | zero =>
      exact fun p hp hpm =>
        hflat p₀ p (hone 0 (-1) (by norm_num)) hp (hpm.trans (pow_zero _)).symm
    | succ m ih =>
      intro p hp hpm
      have h1 : (w 1 ^ m) ^ k = 1 := by
        rw [← pow_mul, mul_comm, pow_mul, hw, phase_eq_one_iff.2 (by norm_num), Circle.coe_one,
          one_pow]
      obtain ⟨a, ha, h2⟩ := harc h1 0
      have h3 := ih (a (-1)) (by rw [(h2 _).1]; exact hone 0 (-1) (by norm_num))
        (by rw [(h2 _).2, hw0, mul_one])
      rw [connectedComponent_eq h3]
      have h4 := (isPreconnected_range ha).subset_connectedComponent ⟨-1, rfl⟩ ⟨1, rfl⟩
      rw [connectedComponent_eq h4]
      exact hflat _ p (by rw [(h2 _).1]; exact hone 0 1 (by norm_num)) hp
        (by rw [(h2 _).2, hpm, pow_succ])
  have hall : ∀ p : RootSpace k (bandFun he), dualMap e p.proj = 1 → p ∈ connectedComponent p₀ :=
    fun p hp => by
      have h1 : p.root ^ k = 1 := by
        rw [p.root_pow]
        exact congrArg ((↑) : Circle → ℂ) hp
      obtain ⟨m, -, hm⟩ := (Complex.isPrimitiveRoot_exp k (NeZero.ne k)).eq_pow_of_pow_eq_one h1
      exact hstep m p hp (by rw [hw1, hm])
  refine connectedSpace_iff_univ.2 ⟨⟨p₀, trivial⟩, ?_⟩
  convert isPreconnected_connectedComponent (x := p₀) using 1
  refine (eq_univ_of_forall fun p => ?_).symm
  by_cases hp : p.proj ∈ range e
  · obtain ⟨⟨t, s⟩, hts⟩ := hp
    have h1 : (p.root / w s) ^ k = 1 := by
      rw [div_pow, hw, p.root_pow, ← hts, ← he.dualMap_apply (t, s)]
      exact div_self (Circle.coe_ne_zero _)
    obtain ⟨a, ha, h2⟩ := harc h1 t
    have h3 := hall (a (-1)) (by rw [(h2 _).1]; exact hone t (-1) (by norm_num))
    rw [connectedComponent_eq h3]
    refine (isPreconnected_range ha).subset_connectedComponent ⟨-1, rfl⟩ ⟨s, RootSpace.ext ?_ ?_⟩
    · rw [(h2 _).1, hts]
    · rw [(h2 _).2, div_mul_cancel₀ _ (Complex.exp_ne_zero _)]
  · exact hall p (extend_apply' _ _ _ hp)

variable [IsManifold (𝓡 2) ∞ S] [CompactSpace S] [TopologicalSpace R] [T2Space R]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) R] [IsManifold (𝓡 2) ∞ R]

/-- **Closed surfaces as cyclic coverings** of a closed surface of genus two: a map to the circle
which winds once along a loop is the pull-back of a map which winds once along the core of the
band. -/
theorem exists_diffeomorph_rootSpace (hS : Surface.IsOfType S 2 0 0) (he : IsAnnularBand (𝓡 2) e)
    (hcon : IsConnected {s | dualMap e s = 1}) {b : C(S, Circle)}
    (hb : HasDegree (fun s => (b s : ℂ)) (fun t => e (t, 0)) 1) {k : ℕ} [NeZero k]
    (o : Manifold.Orientation (𝓡 2) R) (hR : Surface.IsOfType R (k + 1) 0 0) {x : R}
    {c : C(R, Circle)} (hc : Surjective (loopDegree x c)) :
    ∃ (Θ : RootSpace k (bandFun he) ≃ₘ⟮𝓡 2, 𝓡 2⟯ R) (u : C(RootSpace k (bandFun he), ℝ)),
      ∀ p, c (Θ p) = b p.proj * Circle.exp (u p) := by
  have hcov := RootSpace.isQuotientCoveringMap_proj (k := k) (F := bandFun he) fun s =>
    Circle.coe_ne_zero _
  have := connectedSpace_rootSpace he hcon (k := k)
  have := hcov.compactSpace_of_finite
  obtain ⟨j, hj, hQ⟩ := exists_isOfType_of_isQuotientCoveringMap hS hcov
  obtain rfl : j = k + 1 := by
    rw [Complex.card_rootsOfUnity] at hj
    omega
  obtain ⟨h₁⟩ := hQ.nonempty_homeomorph_standard
  obtain ⟨h₂⟩ := hR.nonempty_homeomorph_standard
  obtain ⟨Θ, -⟩ := Canon.exists_diffeomorph_areIsotopic (h₁.trans h₂.symm)
  have := hR.pathConnectedSpace
  have : CompactSpace R := Θ.toHomeomorph.compactSpace
  let γ : C(R, Circle) := ⟨fun y => b (Θ.symm y).proj,
    b.continuous.comp (RootSpace.continuous_proj.comp Θ.symm.continuous)⟩
  have hγp : ∀ p, γ (Θ p) = b p.proj := fun p =>
    congrArg (fun p => b (RootSpace.proj p)) (Θ.symm_apply_apply p)
  have hγ : Surjective (loopDegree x γ) := by
    let ζ : ℂ := (-1) ^ (k⁻¹ : ℂ)
    have hζ : ζ ^ k = -1 := Complex.cpow_nat_inv_pow _ (NeZero.ne k)
    have h0 : ζ ≠ 0 := fun h => by simp [h, NeZero.ne] at hζ
    let a : ℝ → RootSpace k (bandFun he) := fun t => .mk (e (t, 0)) ζ h0 (by
      rw [hζ]
      exact (congrArg ((↑) : Circle → ℂ) (he.dualMap_eq_exp_pi_iff.2 ⟨t, rfl⟩)).trans (by simp))
    have ha : Continuous a := RootSpace.continuous_iff.2
      ⟨he.contMDiff.continuous.comp (by fun_prop), continuous_const⟩
    obtain ⟨l, hl⟩ := exists_loopDegree_eq x (c := fun t => Θ (a t)) (Θ.continuous.comp ha)
      fun t => congrArg Θ (RootSpace.ext (he.periodic t 0) rfl)
    obtain ⟨θ, hθ, hθ1, hbθ⟩ := hb
    have hl1 := hl γ 1 ⟨θ, hθ, hθ1, fun t => (congrArg ((↑) : Circle → ℂ) (hγp _)).trans (hbθ t)⟩
    exact fun y => ⟨l ^ y.toAdd, by
      rw [map_zpow, hl1, ← ofAdd_zsmul, smul_eq_mul, mul_one, ofAdd_toAdd]⟩
  obtain ⟨Φ, hΦ⟩ := exists_diffeomorph_cls_eq o hR hc hγ
  obtain ⟨u, hu⟩ := cls_eq_cls_iff.1 hΦ
  refine ⟨Θ.trans Φ, u.comp (Θ.toHomeomorph : C(_, _)), fun p => ?_⟩
  have h : c (Φ (Θ p)) / γ (Θ p) = Circle.exp (u (Θ p)) := hu (Θ p)
  rwa [div_eq_iff_eq_mul', hγp] at h

end FurtherProofs.PropertyP
