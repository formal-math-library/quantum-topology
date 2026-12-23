/-
Heights along the orbits of the periodic pieces of a surface homeomorphism.
-/
import Canon.Bridge.Proofs.Surface.FlatCover.Universal
import Canon.Lemmas.Covering.PieceCover
import Canon.Lemmas.FurtherTheorems.FibredClass.HeightDeck
import Canon.Lemmas.FurtherTheorems.FibredClass.Proofs.PeriodicGrowth
import Canon.Surface.NielsenThurstonTypes.Proofs.Baer.Complement

/-!
# Periodic pieces

Let a homeomorphism of the fibre of a 3-manifold have finite order on a piece whose group is not
commutative.  Its lift to the universal cover of the 3-manifold raises the heights of every real
class over the fibred face at a positive rate, along the orbits over the piece.

## Main results

* `Surface.IsOfType.exists_not_commute_of_puncture`: the groups of the pieces are not commutative.
* `FurtherTheorems.FibredClass.exists_forall_add_le_iterate`: the growth of heights over a piece with
  two deck transformations that do not commute.
* `FurtherTheorems.FibredClass.exists_forall_add_le_iterate_of_isOfType`: the same for a piece of
  negative Euler characteristic.
-/

open Manifold3 Set
open scoped Manifold ContDiff

namespace Surface

/-- The group of a punctured surface of negative Euler characteristic is not commutative. -/
theorem IsOfType.exists_not_commute_of_puncture {S : Type} [TopologicalSpace S] {g n : ℕ}
    (hS : IsOfType S g 0 n) (h : 2 < 2 * g + n) (x : S) :
    ∃ a b : FundamentalGroup S x, ¬Commute a b := by
  rcases n with _ | k
  · exact hS.exists_not_commute_fundamentalGroup (by omega) x
  · obtain ⟨e⟩ := hS.nonempty_mulEquiv_freeGroup_of_puncture (by omega) x
    refine ⟨e.symm (.of ⟨0, by omega⟩), e.symm (.of ⟨1, by omega⟩), fun hc => ?_⟩
    have h1 := (hc.map e).map (FreeGroup.lift fun i : Fin (2 * g + k) =>
      if (i : ℕ) = 0 then Equiv.swap (0 : Fin 3) 1 else Equiv.swap 1 2)
    simp only [MulEquiv.apply_symm_apply, FreeGroup.lift_apply_of, if_true, one_ne_zero,
      if_false] at h1
    exact absurd h1.eq (by decide)

end Surface

namespace FurtherTheorems.FibredClass

/-- An invariant continuous function on a covering of a compact space is bounded. -/
theorem exists_forall_abs_le_of_smul {Γ E S : Type*} [Group Γ] [MulAction Γ E] [TopologicalSpace E]
    [TopologicalSpace S] [CompactSpace S] {q : E → S} (hq : IsQuotientCoveringMap q Γ) {d : E → ℝ}
    (hd : Continuous d) (hdΓ : ∀ (g : Γ) e, d (g • e) = d e) : ∃ C, ∀ e, |d e| ≤ C := by
  have h1 : ∀ e e', q e = q e' → d e = d e' := fun e e' he => by
    obtain ⟨g, rfl⟩ := hq.apply_eq_iff_mem_orbit.1 he
    exact hdΓ g e'
  let q' : C(E, S) := ⟨q, hq.continuous⟩
  let d' : C(E, ℝ) := ⟨d, hd⟩
  have hq' : Topology.IsQuotientMap q' := hq.toIsQuotientMap
  obtain ⟨C, hC⟩ :=
    isCompact_univ.exists_bound_of_continuousOn (hq'.lift d' h1).continuous.continuousOn
  exact ⟨C, fun e => (congrArg norm (DFunLike.congr_fun (hq'.lift_comp d' h1) e)).symm.trans_le
    (hC (q e) (mem_univ _))⟩

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace 3) N]
  [IsManifold (𝓡∂ 3) ∞ N] [T2Space N] [CompactSpace N] [ConnectedSpace N] {x₀ : N}
  {p : Seminorm ℝ (RealFirstCohomology N x₀)} {F : Set (RealFirstCohomology N x₀)}
  {φ : FundamentalGroup N x₀ →* Multiplicative ℤ} {v : RealFirstCohomology N x₀}
  {Γ Y : Type*} [TopologicalSpace Y] [SimplyConnectedSpace Y] [LocallyPathConnectedSpace Y]
  [Group Γ] [MulAction Γ Y] {π : C(Y, N)} {L h : Y → ℝ}

/-- **Heights grow along the orbits of a periodic piece.**  The covering `q` of the fibre `S` lies in
the universal cover `Y` of the manifold, where the lift `L` of the fibration is an integer, and `P`
lifts a homeomorphism of `S`, whose `m`-th power is the identity on the piece `A`.  If two deck
transformations that do not commute keep a component of the preimage of `A`, then the heights of
every real class over the fibred face grow at a positive rate along the orbits over `A`. -/
theorem exists_forall_add_le_iterate (hF : IsFibredFace p F)
    (hφ : realClass φ ∈ Seminorm.openConeOver F) (hv : v ∈ Seminorm.openConeOver F)
    (hπ : IsQuotientCoveringMap π Γ) (hL : IsHeight π (realClass φ) L) (hh : IsHeight π v h)
    {E S : Type*} [TopologicalSpace E] [TopologicalSpace S] [CompactSpace S] [MulAction Γ E]
    {q : E → S} (hq : IsQuotientCoveringMap q Γ) {i : E → Y} (hi : Continuous i)
    (hiΓ : ∀ (g : Γ) e, i (g • e) = g • i e) (hLi : ∀ e, L (i e) ∈ range ((↑) : ℤ → ℝ))
    {P : E → E} (hPc : Continuous P) (hP : ∀ (g : Γ) e, P (g • e) = g • P e)
    (hLP : ∀ e, L (i (P e)) = L (i e) + 1) {A : Set S} (hA : IsPathConnected A) {m : ℕ}
    (hm : 0 < m) (hAm : ∀ e, q e ∈ A → q (P^[m] e) = q e) {e₀ : E} (he₀ : q e₀ ∈ A) {k k' : Γ}
    (hkk' : ¬Commute k k') (hk : k • e₀ ∈ connectedComponentIn (q ⁻¹' A) e₀)
    (hk' : k' • e₀ ∈ connectedComponentIn (q ⁻¹' A) e₀) :
    ∃ c > 0, ∃ C, ∀ (n : ℕ) e, q e ∈ A → h (i e) + c * n ≤ h (i (P^[n] e)) + C := by
  have : PathConnectedSpace N := ChartedSpace.pathConnectedSpace_of_modelWithCorners (𝓡∂ 3) N
  have := hq.toContinuousConstSMul
  have := hq.isCancelSMul
  set Q := connectedComponentIn (q ⁻¹' A) e₀
  have hQ : IsPreconnected Q := isPreconnected_connectedComponentIn
  have he₀Q : e₀ ∈ Q := mem_connectedComponentIn he₀
  have hQA : Q ⊆ q ⁻¹' A := connectedComponentIn_subset _ _
  have hPm : ∀ (n : ℕ) (g : Γ) e, P^[n] (g • e) = g • P^[n] e := fun n g =>
    Function.Commute.iterate_left (hP g) n
  have hLm : ∀ (n : ℕ) e, L (i (P^[n] e)) = L (i e) + n := fun n => by
    induction n with
    | zero => simp
    | succ n ih => intro e; rw [Function.iterate_succ_apply, ih, hLP]; push_cast; ring
  -- the power of `P` is a deck transformation on the component
  obtain ⟨g, hg⟩ := hq.apply_eq_iff_mem_orbit.1 (hAm e₀ he₀)
  have hgQ : ∀ e ∈ Q, P^[m] e = g • e := hq.isCoveringMap.eqOn_of_comp_eqOn hQ
    (hPc.iterate m).continuousOn (continuous_const_smul g).continuousOn
    (fun e he => (hAm e (hQA he)).trans (hq.map_smul g).symm) he₀Q hg.symm
  have hcomm : ∀ a : Γ, a • e₀ ∈ Q → Commute g a := fun a ha =>
    IsCancelSMul.right_cancel _ _ e₀ (by
      rw [mul_smul, mul_smul, ← hgQ _ he₀Q, ← hPm, hgQ _ ha])
  have hLQ : ∀ e ∈ Q, L (i e) = L (i e₀) := fun e he => by
    obtain ⟨r, -, hr⟩ := hQ.eqOn_const_of_mapsTo
      (image_univ ▸ IsDiscrete.univ.image Int.isClosedEmbedding_coe_real.isInducing)
      (hL.continuous.comp hi).continuousOn (fun e _ => hLi e) ⟨0, 0, by simp⟩
    exact (hr he).trans (hr he₀Q).symm
  obtain ⟨c, hc, hcg⟩ := exists_forall_smul_eq_add hF hφ hv hπ hL hh (hcomm k hk) (hcomm k' hk')
    hkk' (y₀ := i e₀) (by rw [← hiΓ, hLQ _ hk]) (by rw [← hiΓ, hLQ _ hk'])
    (by rw [← hiΓ, ← hgQ _ he₀Q, hLm]; simpa using hm)
  have hPj : ∀ (j : ℕ), ∀ e ∈ Q, h (i (P^[m * j] e)) = h (i e) + j * c := fun j => by
    induction j with
    | zero => simp
    | succ j ih =>
      intro e he
      rw [mul_add, mul_one, Function.iterate_add_apply, hgQ e he, hPm, hiΓ, hcg, ih e he]
      push_cast
      ring
  -- the maps between the powers change the height by a bounded amount
  obtain ⟨u, hu⟩ := exists_forall_isHeight_smul hπ v
  replace hu := hu h hh
  obtain ⟨C, hC⟩ := exists_forall_abs_le_of_smul hq (d := fun e => h (i (P e)) - h (i e))
    ((hh.continuous.comp (hi.comp hPc)).sub (hh.continuous.comp hi)) fun g e => by
      rw [hP, hiΓ, hiΓ, hu, hu, add_sub_add_right_eq_sub]
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC e₀)
  have hiter : ∀ (r : ℕ) e, h (i e) - r * C ≤ h (i (P^[r] e)) := fun r => by
    induction r with
    | zero => simp
    | succ r ih =>
      intro e
      have h1 := (abs_le.1 (hC (P^[r] e))).1
      rw [Function.iterate_succ_apply']
      push_cast
      linarith [ih e]
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  refine ⟨c / m, div_pos hc hm0, c + m * C, fun n e he => ?_⟩
  -- a translate of `e` lies in `Q`
  obtain ⟨a, z, hz, rfl⟩ : ∃ (a : Γ) (z : E), z ∈ Q ∧ a • z = e := by
    obtain ⟨γ, hγ⟩ := hA.joinedIn (q e₀) he₀ (q e) he
    have hlift : ∀ t, q (hq.isCoveringMap.liftPath γ e₀ γ.source t) = γ t :=
      congrFun (hq.isCoveringMap.liftPath_lifts _ _ _)
    obtain ⟨a, ha⟩ := hq.apply_eq_iff_mem_orbit.1 ((hlift 1).trans γ.target).symm
    exact ⟨a, _, (isPreconnected_range (map_continuous _)).subset_connectedComponentIn
      ⟨0, hq.isCoveringMap.liftPath_zero γ e₀ γ.source⟩
      (range_subset_iff.2 fun t => (congrArg (· ∈ A) (hlift t)).mpr (hγ t)) (mem_range_self 1), ha⟩
  have h2 : h (i z) + (n / m : ℕ) * c - m * C ≤ h (i (P^[n] z)) := by
    have h4 := hiter (n % m) (P^[m * (n / m)] z)
    rw [← Function.iterate_add_apply, Nat.mod_add_div, hPj _ z hz] at h4
    have h5 : ((n % m : ℕ) : ℝ) ≤ m := by exact_mod_cast (Nat.mod_lt n hm).le
    nlinarith
  have h3 : (n : ℝ) / m < (n / m : ℕ) + 1 := by
    rw [div_lt_iff₀ hm0, mul_comm]
    exact_mod_cast Nat.lt_mul_div_succ n hm
  have h6 : c / m * n = n / m * c := by ring
  rw [hPm, hiΓ, hiΓ, hu, hu]
  nlinarith

/-- **Heights grow along the orbits of a periodic piece** of negative Euler characteristic. -/
theorem exists_forall_add_le_iterate_of_isOfType (hF : IsFibredFace p F)
    (hφ : realClass φ ∈ Seminorm.openConeOver F) (hv : v ∈ Seminorm.openConeOver F)
    (hπ : IsQuotientCoveringMap π Γ) (hL : IsHeight π (realClass φ) L) (hh : IsHeight π v h)
    {E S : Type} [TopologicalSpace E] [TopologicalSpace S] [CompactSpace S] [MulAction Γ E]
    {q : E → S} (hq : IsQuotientCoveringMap q Γ) {i : E → Y} (hi : Continuous i)
    (hiΓ : ∀ (g : Γ) e, i (g • e) = g • i e) (hLi : ∀ e, L (i e) ∈ range ((↑) : ℤ → ℝ))
    {P : E → E} (hPc : Continuous P) (hP : ∀ (g : Γ) e, P (g • e) = g • P e)
    (hLP : ∀ e, L (i (P e)) = L (i e) + 1) {A : Set S} {a b : ℕ} (hA : Surface.IsOfType A a 0 b)
    (hab : 2 < 2 * a + b) {m : ℕ} (hm : 0 < m) (hAm : ∀ e, q e ∈ A → q (P^[m] e) = q e) {e₀ : E}
    (he₀ : q e₀ ∈ A) (hsc : SimplyConnectedSpace (connectedComponentIn (q ⁻¹' A) e₀)) :
    ∃ c > 0, ∃ C, ∀ (n : ℕ) e, q e ∈ A → h (i e) + c * n ≤ h (i (P^[n] e)) + C := by
  obtain ⟨α, β, hαβ⟩ := hA.exists_not_commute_of_puncture hab ⟨q e₀, he₀⟩
  induction α using Path.Homotopic.Quotient.ind with | mk α =>
  induction β using Path.Homotopic.Quotient.ind with | mk β =>
  obtain ⟨k, k', hk, hkk'⟩ := hq.exists_not_commute_of_loops hsc (x := ⟨q e₀, he₀⟩) rfl
    (q := α) (q' := β) fun h1 => hαβ (Path.Homotopic.Quotient.eq.2 h1).symm
  have h0 := mem_connectedComponentIn (F := q ⁻¹' A) he₀
  exact exists_forall_add_le_iterate hF hφ hv hπ hL hh hq hi hiΓ hLi hPc hP hLP
    (isPathConnected_iff_pathConnectedSpace.2 hA.pathConnectedSpace) hm hAm he₀ hkk' (hk _ h0).1
    (hk _ h0).2

end FurtherTheorems.FibredClass
