/-
Loops of a Heegaard surface of a simply connected space against the attaching circles.
-/
import Canon.Lemmas.FloerAnalysis.Diag.HandlebodyCircleMaps
import Canon.Lemmas.FundamentalGroup.CircleFreeLoop
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.Diag.Proofs.CircleClasses
import Canon.Lemmas.FurtherProofs.RationalSurgery.Manifold3.HeegaardVanKampen
import Canon.Lemmas.Surface.FirstCohomologyRank
import Canon.Lemmas.Surface.StandardSmooth
import Canon.Lemmas.Topology.BruschlinskyPairing
import Mathlib.Algebra.AffineMonoid.Basic
import Mathlib.Data.Int.Star
import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients
import Mathlib.RingTheory.TotallySplit

/-!
# The attaching circles span the winding functionals

On the boundary surface `S` of a handlebody of genus `g` with `g` circles that bound discs in it
and have dual classes, every functional on the classes of maps to the circle is, up to the
evaluations on the circles, one that is computed in the handlebody.  In a Heegaard splitting of a
simply connected space the theorem of Seifert and van Kampen then makes the winding functional of
every loop of the Heegaard surface an integral combination of those of the attaching circles of
the two sides.

## Main results

* `FloerAnalysis.CLS.exists_dual_classes`: dual classes of disjoint circles that do not separate.
* `FloerAnalysis.CLS.exists_linearMap_eq_add`: one side.
* `FloerAnalysis.CLS.exists_degree_eq_sum`: the span.
-/

open Set Function Topology Metric Module Bruschlinsky
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.CLS

open _root_.FloerAnalysis
open FurtherProofs.RationalSurgery

/-- Disjoint smooth circles of an oriented surface with connected complement, moved by a
homeomorphism and parametrised anew, have dual classes of maps to the circle. -/
theorem exists_dual_classes {X : Type} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [IsManifold (𝓡 2) ∞ X]
    (o : Canon.ManifoldOrientation (𝓡 2) X) {S : Type*} [TopologicalSpace S] (j : X ≃ₜ S) {n : ℕ}
    {f : Fin n → Circle → X} (hf : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ (f i))
    (hd : Pairwise fun i i' => Disjoint (range (f i)) (range (f i')))
    (hconn : IsPreconnected (⋃ i, range (f i))ᶜ) {a : Fin n → C(Circle, S)}
    (ha : ∀ i, range (a i) = j '' range (f i)) (hai : ∀ i, Injective (a i)) :
    ∃ v : Fin n → H1 S, ∀ i i', degree (a i) (v i') = if i = i' then 1 else 0 := by
  choose u hu hone using fun i => Diag.exists_circleMap_degree_eq_one o hf hd hconn i
  have hk : ∀ i z, ∃ w, j (f i w) = a i z := fun i z => by
    obtain ⟨_, ⟨w, rfl⟩, hw⟩ := (ha i).subset (mem_range_self z)
    exact ⟨w, hw⟩
  choose k hk using hk
  have hkc : ∀ i, Continuous (k i) := fun i => by
    rw [(hf i).isEmbedding.continuous_iff,
      show f i ∘ k i = j.symm ∘ a i from funext fun z => (j.symm_apply_eq.2 (hk i z).symm).symm]
    exact j.symm.continuous.comp (a i).continuous
  have hki : ∀ i, Injective (k i) := fun i z z' h => hai i (by rw [← hk, ← hk, h])
  let K : Fin n → C(Circle, Circle) := fun i => ⟨k i, hkc i⟩
  let w : Fin n → H1 S := fun i => cls ((u i).comp (j.symm : C(S, X)))
  refine ⟨fun i => Circle.degree (K i) • w i, fun i i' => ?_⟩
  have hw : degree (a i) (w i') = Circle.degree
      (((u i').comp ⟨f i, (hf i).isEmbedding.continuous⟩).comp (K i)) := by
    refine (degree_cls _ _).trans (congrArg _ (ContinuousMap.ext fun z => ?_))
    show u i' (j.symm (a i z)) = u i' (f i (k i z))
    rw [← hk, j.symm_apply_apply]
  rw [map_zsmul, hw, Circle.degree_comp, smul_eq_mul]
  split_ifs with h
  · subst h
    rw [hone, one_mul]
    rcases Circle.degree_eq_one_or_neg_one_of_injective (K i) (hki i) with h | h <;> simp [h]
  · rw [show ((u i').comp ⟨f i, (hf i).isEmbedding.continuous⟩ : C(Circle, Circle)) = 1 from
      ContinuousMap.ext fun z => hu i' i h z, isNull_iff_degree_eq_zero.1 isNull_one]
    simp

/-- In a group of rank `2g` with two maps onto `ℤ^g`, one split, the other split through `R` and
killing the image of `R`, every functional is the sum of one that factors through `R` and one
that factors through the split map. -/
private theorem exists_linearMap_of_finrank {M N : Type*} [AddCommGroup M] [AddCommGroup N] {g : ℕ}
    [Module.Finite ℤ M] (hrk : finrank ℤ M = 2 * g) (R : N →ₗ[ℤ] M)
    (D P : M →ₗ[ℤ] Fin g → ℤ) (V : (Fin g → ℤ) →ₗ[ℤ] M) (E : (Fin g → ℤ) →ₗ[ℤ] N)
    (hV : ∀ a, D (V a) = a) (hE : ∀ b, P (R (E b)) = b) (hR : ∀ y, D (R y) = 0) :
    ∃ L : M →ₗ[ℤ] N, ∀ (φ : M →ₗ[ℤ] ℤ) (x : M), φ x = φ (R (L x)) + φ (V (D x)) := by
  refine ⟨E ∘ₗ P ∘ₗ (LinearMap.id - V ∘ₗ D), fun φ x => ?_⟩
  let y := x - V (D x) - R (E (P (x - V (D x))))
  have hsurj : Surjective (D.prod P) := fun p => by
    refine ⟨V p.1 + R (E (p.2 - P (V p.1))), Prod.ext ?_ ?_⟩
    · simp [hV, hR]
    · simp [hE]
  have hker : finrank ℤ (LinearMap.ker (D.prod P)) = 0 := by
    have h := Submodule.finrank_quotient_add_finrank (LinearMap.ker (D.prod P))
    rw [((D.prod P).quotKerEquivOfSurjective hsurj).finrank_eq, hrk, finrank_prod,
      finrank_fin_fun] at h
    omega
  have hy : y ∈ LinearMap.ker (D.prod P) := by
    rw [LinearMap.mem_ker, LinearMap.prod_apply, Prod.mk_eq_zero]
    constructor <;> simp [y, hV, hR, hE]
  obtain ⟨c, hc, hcy⟩ := finrank_eq_zero_iff.1 hker ⟨y, hy⟩
  have h0 : φ y = 0 := by
    have h : c • y = 0 := congrArg Subtype.val hcy
    exact (smul_eq_zero.1 ((map_zsmul φ c y).symm.trans (by rw [h, map_zero]))).resolve_left hc
  simp only [y, map_sub] at h0
  simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply, map_sub] at h0 ⊢
  linarith

variable {M : Type*} [TopologicalSpace M] {g : ℕ}

/-- **One side.**  On the boundary surface of a handlebody, with circles bounding discs in it and
having dual classes, every functional is computed in the handlebody up to the evaluations on the
circles, through one linear map. -/
theorem exists_linearMap_eq_add {H S : Set M} (hSH : S ⊆ H) (e : H ≃ₜ Manifold3.handlebody g)
    (he : ∀ x : H, (x : M) ∈ S ↔ (e x : ℂ × ℝ) ∈ frontier (Manifold3.handlebody g))
    (hS : Surface.IsOfType ↥S g 0 0) {a : Fin g → C(Circle, ↥S)}
    (hdisc : ∀ i, ∃ F : closedBall (0 : ℂ) 1 → M, Continuous F ∧ range F ⊆ H ∧
      ∀ (z : closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u → F z = a i u)
    {v : Fin g → H1 ↥S} (hv : ∀ i i', degree (a i) (v i') = if i = i' then 1 else 0) :
    ∃ L : H1 ↥S →ₗ[ℤ] H1 ↥H, ∀ (φ : H1 ↥S →ₗ[ℤ] ℤ) (x : H1 ↥S),
      φ x = φ (pullback ⟨inclusion hSH, continuous_inclusion hSH⟩ (L x)) +
        ∑ i, degree (a i) x * φ (v i) := by
  obtain ⟨hfin, -, hrk⟩ := hS.finrank_H1
  obtain ⟨u, γ, hγ⟩ := Diag.exists_restricted_circleMaps hSH e he
  let incl : C(↥S, ↥H) := ⟨inclusion hSH, continuous_inclusion hSH⟩
  let D : H1 ↥S →ₗ[ℤ] Fin g → ℤ := LinearMap.pi fun i => degree (a i)
  let P : H1 ↥S →ₗ[ℤ] Fin g → ℤ := LinearMap.pi fun i => degree (γ i)
  have hR : ∀ y : H1 ↥H, D (pullback incl y) = 0 := by
    intro y
    funext i
    obtain ⟨Fd, hFc, hFs, hFb⟩ := hdisc i
    let disc : C(closedBall (0 : ℂ) 1, ↥H) :=
      ⟨fun z => ⟨Fd z, hFs (mem_range_self z)⟩, hFc.subtype_mk _⟩
    let bd : C(Circle, closedBall (0 : ℂ) 1) :=
      ⟨fun u => ⟨u, mem_closedBall_zero_iff.2 (Circle.norm_coe u).le⟩,
        continuous_subtype_val.subtype_mk _⟩
    have hcomp : incl.comp (a i) = disc.comp bd :=
      ContinuousMap.ext fun u => Subtype.ext (hFb (bd u) u rfl).symm
    have : ContractibleSpace (closedBall (0 : ℂ) 1) :=
      (convex_closedBall _ _).contractibleSpace ⟨0, by simp⟩
    show degree (a i) (pullback incl y) = 0
    rw [degree_pullback, hcomp, ← degree_pullback, eq_zero_of_contractibleSpace (pullback disc y),
      map_zero]
  obtain ⟨L, hL⟩ := exists_linearMap_of_finrank (hrk rfl) (pullback incl) D P
    (Fintype.linearCombination ℤ v) (Fintype.linearCombination ℤ fun i => cls (u i))
    (fun c => funext fun i => by
      simp [D, Fintype.linearCombination_apply, map_sum, hv])
    (fun c => funext fun i => by
      simp [P, incl, Fintype.linearCombination_apply, map_sum, -ContinuousMap.comp_assoc, hγ])
    hR
  refine ⟨L, fun φ x => (hL φ x).trans ?_⟩
  simp [D, incl, Fintype.linearCombination_apply, map_sum]

/-- The winding functional of a loop class on the classes of `S` carried to `N` by `L`. -/
private def loopFunctional {S N : Type*} [TopologicalSpace S] [TopologicalSpace N] (p : N)
    (L : H1 S →ₗ[ℤ] H1 N) : FundamentalGroup N p →* Multiplicative (H1 S →ₗ[ℤ] ℤ) :=
  MonoidHom.mk' (fun γ => Multiplicative.ofAdd (((loopPairing p).flip
    (Additive.ofMul (Abelianization.of γ))).comp L.toAddMonoidHom).toIntLinearMap) fun γ γ' => by
    refine Multiplicative.toAdd.injective (LinearMap.ext fun x => ?_)
    show loopPairing p (L x) (Additive.ofMul (Abelianization.of (γ * γ'))) = _
    rw [map_mul, ofMul_mul, map_add]
    rfl

/-- The winding of a class along a pushed loop is that of the pulled back class along the loop. -/
private theorem loopPairing_map {S N : Type*} [TopologicalSpace S] [TopologicalSpace N]
    (i : C(S, N)) (x₀ : S) (γ : FundamentalGroup S x₀) (y : H1 N) :
    loopPairing (i x₀) y (Additive.ofMul (Abelianization.of (FundamentalGroup.map i x₀ γ))) =
      loopPairing x₀ (pullback i y) (Additive.ofMul (Abelianization.of γ)) := by
  obtain ⟨u, rfl⟩ := cls_surjective y
  rw [pullback_cls, loopPairing_cls, loopPairing_cls]
  exact congrArg (fun q => Multiplicative.toAdd (Circle.fundamentalGroupEquiv (u (i x₀)) q))
    (FundamentalGroup.map_comp_apply u i x₀ γ).symm

/-- **The attaching circles span.**  In a Heegaard splitting of genus `g` of a simply connected
space, with families of circles on the surface that contain on each side `g` circles bounding
discs there and having dual classes, the winding functional of every loop of the surface is an
integral combination of the evaluations on the circles. -/
theorem exists_degree_eq_sum [T2Space M] [SimplyConnectedSpace M] {H₁ H₂ : Set M}
    (h : Manifold3.IsHeegaardSplitting g H₁ H₂) {ι κ : Type*} [Fintype ι] [Fintype κ]
    {a : ι → C(Circle, ↥(H₁ ∩ H₂))} {b : κ → C(Circle, ↥(H₁ ∩ H₂))}
    (s : Fin g → ι) (t : Fin g → κ)
    (hA : ∀ i, ∃ F : closedBall (0 : ℂ) 1 → M, Continuous F ∧ range F ⊆ H₁ ∧
      ∀ (z : closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u → F z = a (s i) u)
    (hB : ∀ i, ∃ F : closedBall (0 : ℂ) 1 → M, Continuous F ∧ range F ⊆ H₂ ∧
      ∀ (z : closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u → F z = b (t i) u)
    {va vb : Fin g → H1 ↥(H₁ ∩ H₂)}
    (hva : ∀ i i', degree (a (s i)) (va i') = if i = i' then 1 else 0)
    (hvb : ∀ i i', degree (b (t i)) (vb i') = if i = i' then 1 else 0)
    (c : C(Circle, ↥(H₁ ∩ H₂))) :
    ∃ (n : ι → ℤ) (m : κ → ℤ), ∀ x : H1 ↥(H₁ ∩ H₂),
      degree c x = ∑ i, n i * degree (a i) x + ∑ i, m i * degree (b i) x := by
  classical
  obtain ⟨eS⟩ := h.nonempty_homeomorph_inter_standard
  have hS : Surface.IsOfType ↥(H₁ ∩ H₂) g 0 0 := Surface.isOfType_of_homeomorph_standard eS
  obtain ⟨e₁, he₁⟩ := h.exists_homeomorph_fst
  obtain ⟨e₂, he₂⟩ := h.exists_homeomorph_snd
  obtain ⟨L₁, hL₁⟩ := exists_linearMap_eq_add (inter_subset_left : H₁ ∩ H₂ ⊆ H₁) e₁
    (fun x => (and_iff_right x.2).trans (he₁ x)) hS hA hva
  obtain ⟨L₂, hL₂⟩ := exists_linearMap_eq_add (inter_subset_right : H₁ ∩ H₂ ⊆ H₂) e₂
    (fun x => (and_iff_left x.2).trans (he₂ x)) hS hB hvb
  let i₁ : C(↥(H₁ ∩ H₂), ↥H₁) :=
    ⟨inclusion inter_subset_left, continuous_inclusion inter_subset_left⟩
  let i₂ : C(↥(H₁ ∩ H₂), ↥H₂) :=
    ⟨inclusion inter_subset_right, continuous_inclusion inter_subset_right⟩
  let x₀ := c 1
  let K : Submodule ℤ (H1 ↥(H₁ ∩ H₂) →ₗ[ℤ] ℤ) :=
    Submodule.span ℤ (range fun i : ι ⊕ κ => degree (Sum.elim a b i))
  let q : Multiplicative (H1 ↥(H₁ ∩ H₂) →ₗ[ℤ] ℤ) →*
      Multiplicative ((H1 ↥(H₁ ∩ H₂) →ₗ[ℤ] ℤ) ⧸ K) :=
    AddMonoidHom.toMultiplicative K.mkQ.toAddMonoidHom
  let φ : FundamentalGroup ↥(H₁ ∩ H₂) x₀ → (H1 ↥(H₁ ∩ H₂) →ₗ[ℤ] ℤ) := fun γ =>
    ((loopPairing x₀).flip (Additive.ofMul (Abelianization.of γ))).toIntLinearMap
  -- on the surface both sides give the functional of the loop modulo the evaluations
  have hside₁ : ∀ γ, q (loopFunctional (i₁ x₀) L₁ (FundamentalGroup.map i₁ x₀ γ)) =
      Multiplicative.ofAdd (K.mkQ (φ γ)) := fun γ => by
    refine congrArg Multiplicative.ofAdd ((Submodule.Quotient.eq K).2 ?_)
    have e : φ γ = (Multiplicative.toAdd
        (loopFunctional (i₁ x₀) L₁ (FundamentalGroup.map i₁ x₀ γ))) +
        ∑ i, φ γ (va i) • degree (a (s i)) := LinearMap.ext fun x => by
      rw [hL₁ (φ γ) x, LinearMap.add_apply, LinearMap.sum_apply]
      refine congrArg₂ _ (loopPairing_map i₁ x₀ γ (L₁ x)).symm (Finset.sum_congr rfl fun i _ => ?_)
      rw [LinearMap.smul_apply, smul_eq_mul, mul_comm]
    rw [← neg_mem_iff, neg_sub, e, add_sub_cancel_left]
    exact sum_mem fun i _ => K.smul_mem _ (Submodule.subset_span ⟨Sum.inl (s i), rfl⟩)
  have hside₂ : ∀ γ, q (loopFunctional (i₂ x₀) L₂ (FundamentalGroup.map i₂ x₀ γ)) =
      Multiplicative.ofAdd (K.mkQ (φ γ)) := fun γ => by
    refine congrArg Multiplicative.ofAdd ((Submodule.Quotient.eq K).2 ?_)
    have e : φ γ = (Multiplicative.toAdd
        (loopFunctional (i₂ x₀) L₂ (FundamentalGroup.map i₂ x₀ γ))) +
        ∑ i, φ γ (vb i) • degree (b (t i)) := LinearMap.ext fun x => by
      rw [hL₂ (φ γ) x, LinearMap.add_apply, LinearMap.sum_apply]
      refine congrArg₂ _ (loopPairing_map i₂ x₀ γ (L₂ x)).symm (Finset.sum_congr rfl fun i _ => ?_)
      rw [LinearMap.smul_apply, smul_eq_mul, mul_comm]
    rw [← neg_mem_iff, neg_sub, e, add_sub_cancel_left]
    exact sum_mem fun i _ => K.smul_mem _ (Submodule.subset_span ⟨Sum.inr (t i), rfl⟩)
  obtain ⟨h₁, -⟩ := h.eq_one_of_simplyConnected (x₀ := (x₀ : M)) x₀.2
    (q.comp (loopFunctional (i₁ x₀) L₁)) (q.comp (loopFunctional (i₂ x₀) L₂))
    (MonoidHom.ext fun γ => (hside₁ γ).trans (hside₂ γ).symm)
  have hmem : φ (FundamentalGroup.circleClass c) ∈ K := by
    refine (Submodule.Quotient.mk_eq_zero K).1 (Multiplicative.ofAdd.injective ?_)
    exact (hside₁ _).symm.trans (DFunLike.congr_fun h₁ _)
  obtain ⟨n, hn⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1 hmem
  refine ⟨fun i => n (Sum.inl i), fun i => n (Sum.inr i), fun x => ?_⟩
  have hc : φ (FundamentalGroup.circleClass c) x = degree c x := by
    obtain ⟨u, rfl⟩ := cls_surjective x
    show loopPairing x₀ (cls u)
      (Additive.ofMul (Abelianization.of (FundamentalGroup.circleClass c))) = _
    rw [loopPairing_cls, degree_cls]
    exact congrArg Multiplicative.toAdd (Circle.fundamentalGroupEquiv_circleClass (u.comp c))
  rw [← hc, ← hn, LinearMap.sum_apply, Fintype.sum_sum_type]
  simp [LinearMap.smul_apply]

end FurtherProofs.RationalSurgery.FloerAnalysis.CLS
