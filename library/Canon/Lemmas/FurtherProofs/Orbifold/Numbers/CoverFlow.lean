/-
The spectral flow to a gauge transform over an orbifold and over the manifold above it.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.SliceFieldSum
import Canon.Lemmas.FurtherProofs.InstantonKnot.Hessian.Extension
import Canon.Lemmas.FurtherProofs.InstantonKnot.Hessian.PairIsometry
import Canon.Lemmas.FurtherProofs.InstantonKnot.Hessian.PairSymbol
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.StaticAction
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.SliceTransform
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.FourfoldFlow
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.SliceFlow
import Canon.Lemmas.FurtherProofs.Orbifold.Numbers.Involutions
import Canon.Lemmas.FurtherProofs.Orbifold.Numbers.OddEvenPair
import Canon.Lemmas.FurtherProofs.Orbifold.Numbers.Quarters

/-!
# The spectral flow over the manifold

Let an orbifold of dimension three be the quotient of a closed manifold by involutions.  The
spectral flow of the extended Hessians from a connection to a gauge transform of it is multiplied by
the number of sheets when one passes to the manifold.

The sections over the manifold are sums of sections which the involutions keep up to signs.  A
function and a one-form with the same signs carry the invariant sections to the others, and the
Hessians along up to terms of order zero.  These terms do not change the flow to a gauge transform.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.pull_hessian`: the Hessian over the manifold.
* `FurtherProofs.Orbifold.IsSliceFlow.exists_onCover`: the flow over the manifold.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold Module Function
open FurtherProofs.InstantonKnot.MetricBundle (trivial)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X]

section Signs

variable [CompactSpace (Cover I X)] {n : ℕ} {T : MetricFrame I X n} {V : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {F : MetricBundle T V}

/-- The map `P` of the smooth sections over the manifold multiplies the signs with which sections
behave under the move `m` by `c`. -/
private def ChangesSign {G : InstantonKnot.MetricBundle T.cover V}
    (P : InstantonKnot.SmoothSection G ≃ₗᵢ[ℝ] InstantonKnot.SmoothSection G) (m : Move I X)
    (c : ℝ) : Prop :=
  ∀ q (d : ℝ), ∀ y ∈ regular, P q (move m y) = (c * d) • P q y ↔ q (move m y) = d • q y

/-- Even sections are orthogonal to the images of even ones. -/
private theorem ChangesSign.inner_eq_zero
    {P : InstantonKnot.SmoothSection F.cover ≃ₗᵢ[ℝ] InstantonKnot.SmoothSection F.cover}
    {m : Move I X} (h : ChangesSign P m (-1)) (hm : IsInvolution m)
    {u v : InstantonKnot.SmoothSection F.cover} (hu : ∀ y ∈ regular, u (move m y) = u y)
    (hv : ∀ y ∈ regular, v (move m y) = v y) : ⟪u, P v⟫ = 0 :=
  SmoothSection.inner_eq_zero_of_move hm.source_eq hm.move_move hu fun y hy => by
    simpa using (h v 1 y hy).2 (by simp [hv y hy])

end Signs

section Flow

variable [CompactSpace X] [T2Space X] [IsInvolutive I X] [MeasurableSpace X] [BorelSpace X]
  {T : MetricFrame I X 3} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {F : MetricBundle T V} {β : Fin 3 → V →L[ℝ] V}
  {G : InstantonKnot.MetricBundle T.cover V} {D D' : End ℝ (SmoothSection F)}
  {C C' : End ℝ (InstantonKnot.SmoothSection G)} {k : ℤ}
  {p : SmoothSection F →ₗ[ℝ] InstantonKnot.SmoothSection G}
  {J : SmoothSection F ≃ₗᵢ[ℝ] SmoothSection F}
  {J' : InstantonKnot.SmoothSection G ≃ₗᵢ[ℝ] InstantonKnot.SmoothSection G}

/-- **The flow over the manifold** is a multiple of the flow over the orbifold, if isometries `J'`
and `J` carry the first operators to the second ones, and if a function and a one-form whose squares
add up to one give an isometry which commutes with `J'` and, up to bounded terms, with the operators
over the manifold. -/
private theorem exists_isSliceFlow (hG : F.cover = G) (hpv : ∀ v y, p v y = v (proj y))
    (h : IsSliceFlow β D D' k) (hβ : IsParallelSymbol F F β)
    (hβ' : InstantonKnot.IsParallelSymbol G G β) (hd : PropertyP.IsDiracSymbol β)
    (hs : ∀ i p q, ⟪β i p, q⟫ = -⟪p, β i q⟫) (hD : D.IsSymmetric) (hD' : D'.IsSymmetric)
    (hC : C.IsSymmetric) (hC' : C'.IsSymmetric) (hL : ∃ L, InstantonKnot.IsExtension β L C)
    (hL' : ∃ L, InstantonKnot.IsExtension β L C') (hp : ∀ v, C (p v) = p (D v))
    (hp' : ∀ v, C' (p v) = p (D' v)) (hJ : ∀ v, J' (p v) = p (J v))
    (hJD : ∀ v, D' (J v) = J (D v)) (hJC : ∀ v, C' (J' v) = J' (C v))
    (hP : ∀ {f : Cover I X → ℝ} {v : Cover I X → PiLp 2 fun _ : Fin 3 => ℝ},
      ContMDiff I 𝓘(ℝ) ∞ f → (trivial T.cover ℝ).forms.IsSmooth v →
      (∀ y, f y ^ 2 + ‖v y‖ ^ 2 = 1) →
      ∃ P : InstantonKnot.SmoothSection G ≃ₗᵢ[ℝ] InstantonKnot.SmoothSection G,
        (∃ c : ℝ, ∀ q, ‖C (P q) - P (C q)‖ ≤ c * ‖q‖) ∧
        (∃ c : ℝ, ∀ q, ‖C' (P q) - P (C' q)‖ ≤ c * ‖q‖) ∧ (∀ q, J' (P q) = P (J' q)) ∧
        (∀ m : Move I X, (∀ y ∈ regular, f (move m y) = -f y ∧ v (move m y) = -v y) →
          ChangesSign P m (-1)) ∧
        ∀ m : Move I X, (∀ y ∈ regular, f (move m y) = f y ∧ v (move m y) = v y) →
          ChangesSign P m 1) :
    ∃ s : Finset (Move I X), s.Nonempty ∧ IsUniformized (univ : Set (Cover I X)) s ∧
      InstantonKnot.IsSliceFlow β C C' (s.card * k) := by
  subst hG
  obtain rfl : p = SmoothSection.pull F := LinearMap.ext fun v => DFunLike.ext _ _ (hpv v)
  obtain ⟨K, K', hK, hK', rfl⟩ := h
  obtain ⟨L, hL⟩ := hL
  obtain ⟨L', hL'⟩ := hL'
  have hT := hβ.compactResolvent hd hs (B := 0) fun f g => by simp
  have hT' := hβ'.compactResolvent hd hs (B := 0) fun f g => by simp
  have hc := hasCore_jet hT
  have hc' := InstantonKnot.hasCore_jet hT'
  have hKs := hK.mem_symmOps hT hD
  have hKs' := hK'.mem_symmOps hT hD'
  have hLs := hL.mem_symmOps hT' hC
  have hLs' := hL'.mem_symmOps hT' hC'
  obtain ⟨s, e, hs, hes, he, h⟩ := IsInvolutive.exists_involutions I X
  refine ⟨s, ⟨e, hes⟩, hs, L, L', hL, hL', ?_⟩
  have hn (v : SmoothSection F) := SmoothSection.norm_pull hs v
  have hpm {m : Move I X} (hm : IsInvolution m) (v : SmoothSection F) (y : Cover I X) :
      SmoothSection.pull F v (move m y) = SmoothSection.pull F v y :=
    congrArg v (proj_move m (hm.source_eq ▸ mem_univ y))
  rcases h with ⟨h1, h2⟩ | ⟨h1, m, h2, hm⟩ | ⟨h1, σ, τ, ρ, h2, ⟨hσ, hτ, hρ⟩, hστ, hτσ, h0⟩
  · simp only [h1, Nat.cast_one, one_mul] at hn ⊢
    obtain ⟨f, hf⟩ : ∃ f : SmoothSection F ≃ₗᵢ[ℝ] InstantonKnot.SmoothSection F.cover,
        ∀ v, f v = SmoothSection.pull F v := by
      refine ⟨.ofSurjective ⟨SmoothSection.pull F, fun v => ?_⟩ fun v =>
        SmoothSection.exists_pull_eq hs fun m hm y _ => by rw [h2 m hm, he], fun _ => rfl⟩
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), hn]
    exact boundedFlow_eq_of_norm_sub_le hT hT' hc hc' SmoothSection.jetValue_jet
      InstantonKnot.SmoothSection.jetValue_jet hKs hKs' hLs hLs' hK.perturbed_jet hK'.perturbed_jet
        hL.perturbed_jet hL'.perturbed_jet f ⟨0, fun v => by simp [hf, hp]⟩
          ⟨0, fun v => by simp [hf, hp']⟩ (fun v => by rw [hf, hf, hJ]) hJD hJC
  · obtain ⟨f, v, hf, hv, hfv, h3⟩ :=
      T.exists_odd_pair hm.source_eq hm.move_move fun y => hm.move_ne
    obtain ⟨P, hPC, hPC', hJP, hPm, -⟩ := hP hf hv hfv
    replace hPm := hPm m h3
    rw [h1]
    exact boundedFlow_eq_two_mul hT hT' hc hc' SmoothSection.jetValue_jet
      InstantonKnot.SmoothSection.jetValue_jet hKs hKs' hLs hLs' hK.perturbed_jet hK'.perturbed_jet
        hL.perturbed_jet hL'.perturbed_jet (fun v => by rw [hn, h1, Nat.cast_ofNat]) hp hp'
          (fun a b => hPm.inner_eq_zero hm (fun y _ => hpm hm a y) fun y _ => hpm hm b y)
          (SmoothSection.exists_eq_add hs he h2 hm.source_eq hm.move_move fun v hv y hy => by
            simpa using (hPm v 1 y hy).1 (by simp [hv y hy])) hPC hPC' hJ hJP hJD hJC
  · obtain ⟨f, v, hf, hv, hfv, h3⟩ := T.exists_odd_even_pair hσ.source_eq hτ.source_eq hρ.source_eq
      hσ.move_move hτ.move_move hστ hτσ (fun y => hσ.move_ne) (fun y => hρ.move_ne) h0
    obtain ⟨f', v', hf', hv', hfv', h3'⟩ := T.exists_odd_even_pair hτ.source_eq hσ.source_eq
      hρ.source_eq hτ.move_move hσ.move_move hτσ hστ (fun y => hτ.move_ne) (fun y => hρ.move_ne)
        fun y h h' => h0 y h' h
    obtain ⟨P, hPC, hPC', hJP, hPσ, hPτ⟩ := hP hf hv hfv
    obtain ⟨Q, hQC, hQC', hJQ, hQτ, hQσ⟩ := hP hf' hv' hfv'
    replace hPσ := hPσ σ fun y hy => (h3 y hy).1
    replace hPτ := hPτ τ fun y hy => (h3 y hy).2
    replace hQτ := hQτ τ fun y hy => (h3' y hy).1
    replace hQσ := hQσ σ fun y hy => (h3' y hy).2
    have hPe (a b : SmoothSection F) (y : Cover I X) (hy : y ∈ regular) :
        (SmoothSection.pull F a + P (SmoothSection.pull F b)) (move τ y) =
          (SmoothSection.pull F a + P (SmoothSection.pull F b)) y := by
      have h := (hPτ (SmoothSection.pull F b) 1 y hy).2 (by rw [hpm hτ, one_smul])
      rw [mul_one, one_smul] at h
      exact congrArg₂ (· + ·) (hpm hτ a y) h
    rw [h1]
    exact boundedFlow_eq_four_mul hT hT' hc hc' SmoothSection.jetValue_jet
      InstantonKnot.SmoothSection.jetValue_jet hKs hKs' hLs hLs' hK.perturbed_jet hK'.perturbed_jet
        hL.perturbed_jet hL'.perturbed_jet (fun v => by rw [hn, h1, Nat.cast_ofNat]) hp hp'
          (fun a b => hPσ.inner_eq_zero hσ (fun y _ => hpm hσ a y) fun y _ => hpm hσ b y)
          (fun a b c d => hQτ.inner_eq_zero hτ (hPe a b) (hPe c d))
          (SmoothSection.exists_eq_add_add hs he h2 hσ.source_eq hτ.source_eq hσ.move_move
            hτ.move_move hστ hτσ
              (fun v c y hy h => (hPσ v (-c) y hy).1 (by rw [neg_one_mul, neg_neg, h]))
              (fun v c y hy h => (hPτ v c y hy).1 (by rw [one_mul, h]))
              (fun v c y hy h => (hQσ v c y hy).1 (by rw [one_mul, h]))
              fun v c y hy h => (hQτ v (-c) y hy).1 (by rw [neg_one_mul, neg_neg, h]))
            hPC hPC' hQC hQC' hJ hJP hJQ hJD hJC

end Flow

/-- A map below an isometry is an isometry if it preserves the norm and is onto. -/
private theorem exists_isometry {S S' : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
    [NormedAddCommGroup S'] [InnerProductSpace ℝ S'] {p : S →ₗ[ℝ] S'} (hp : Injective p)
    (J' : S' ≃ₗᵢ[ℝ] S') {f g : S → S} (hf : ∀ v, p (f v) = J' (p v)) (hn : ∀ v, ‖f v‖ = ‖v‖)
    (hg : ∀ v, f (g v) = v) : ∃ J : S ≃ₗᵢ[ℝ] S, ∀ v, J v = f v := by
  refine ⟨.ofSurjective ⟨⟨⟨f, fun a b => hp ?_⟩, fun c a => hp ?_⟩, hn⟩ fun v => ⟨g v, hg v⟩,
    fun _ => rfl⟩
  · simp only [map_add, hf]
  · simp only [map_smul, hf, RingHom.id_apply]

variable {T : MetricFrame I X 3} {F : QuaternionBundle T}
  {A : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {u : X → ℍ[ℝ]} {k : ℤ}

/-- The isometry of a function and a one-form changes the signs as they do. -/
private theorem changesSign [CompactSpace (Cover I X)] {f : Cover I X → ℝ}
    {v : Cover I X → PiLp 2 fun _ : Fin 3 => ℝ} (hfv : ∀ y, f y ^ 2 + ‖v y‖ ^ 2 = 1)
    {P : InstantonKnot.SmoothSection F.onCover.imaginaryPairs ≃ₗᵢ[ℝ]
      InstantonKnot.SmoothSection F.onCover.imaginaryPairs}
    (hP : ∀ q y, P q y = f y • q y + InstantonKnot.pairProduct (v y) (q y)) (m : Move I X) :
    ((∀ y ∈ regular, f (move m y) = -f y ∧ v (move m y) = -v y) → ChangesSign P m (-1)) ∧
      ((∀ y ∈ regular, f (move m y) = f y ∧ v (move m y) = v y) → ChangesSign P m 1) := by
  have key (y : Cover I X) (a b) (d : ℝ) : f y • a + InstantonKnot.pairProduct (v y) a =
      d • (f y • b + InstantonKnot.pairProduct (v y) b) ↔ a = d • b := by
    rw [← sub_eq_zero, ← norm_eq_zero, ← sub_eq_zero (a := a), ← norm_eq_zero (a := a - d • b),
      ← InstantonKnot.norm_smul_add_pairProduct (v y) (hfv y) (a - d • b), map_sub, map_smul]
    refine Eq.congr_left (congrArg _ ?_)
    module
  refine ⟨fun hm q d y hy => ?_, fun hm q d y hy => ?_⟩
  · obtain ⟨h1, h2⟩ := hm y hy
    rw [hP, hP, h1, h2, InstantonKnot.pairProduct_neg, neg_smul, ← neg_add, neg_one_mul, neg_smul,
      neg_inj, key]
  · obtain ⟨h1, h2⟩ := hm y hy
    rw [hP, hP, h1, h2, one_mul, key]

variable [CompactSpace X]

namespace QuaternionBundle

/-- The extended Hessian over the manifold. -/
theorem pull_hessian [CompactSpace (Cover I X)] (hA : F.forms.IsSmooth A)
    (v : SmoothSection F.imaginaryPairs) :
    SmoothSection.pull F.imaginaryPairs (F.hessian hA v) =
      F.onCover.hessian hA (SmoothSection.pull F.imaginaryPairs v) := by
  refine DFunLike.ext _ _ fun y => Subtype.ext ((coe_hessian hA v (proj y)).trans (Eq.trans ?_
    (InstantonKnot.QuaternionBundle.coe_hessian (F := F.onCover) hA
      (SmoothSection.pull F.imaginaryPairs v) y).symm))
  have hv : (F.prod F.forms).IsSmooth fun x => (v x).1 :=
    (MetricBundle.isSmooth_restrict _).1 v.isSmooth
  refine congrArg (· + _) (Finset.sum_congr rfl fun i _ => congrArg _ ?_)
  exact congrFun (hv.deriv_comp_proj i) y

variable [T2Space X] [MeasurableSpace X] [BorelSpace X]

/-- Gauge transformations as isometries of the smooth pairs. -/
private theorem exists_conjPair [CompactSpace (Cover I X)] (hu : u ∈ F.gaugeGroup) :
    ∃ (J : SmoothSection F.imaginaryPairs ≃ₗᵢ[ℝ] SmoothSection F.imaginaryPairs)
      (J' : InstantonKnot.SmoothSection F.onCover.imaginaryPairs ≃ₗᵢ[ℝ]
        InstantonKnot.SmoothSection F.onCover.imaginaryPairs), (∀ q, J q = conjPair hu q) ∧
      ∀ q, J' q = InstantonKnot.QuaternionBundle.conjPair (comp_proj_mem_gaugeGroup hu) q := by
  obtain ⟨w, hw, rfl⟩ : ∃ w, w ∈ F.gaugeGroup ∧ (fun x => (w x)⁻¹) = u :=
    ⟨_, inv_mem_gaugeGroup hu, funext fun x => inv_inv (u x)⟩
  have h0 (q : ℍ[ℝ]) (x : X) : ((w x)⁻¹)⁻¹ * ((w x)⁻¹ * q * w x) * (w x)⁻¹ = q := by
    rw [inv_inv, mul_assoc, mul_assoc, mul_assoc, mul_inv_cancel₀ (ne_zero_of_mem_gaugeGroup hw x),
      mul_one, mul_inv_cancel_left₀ (ne_zero_of_mem_gaugeGroup hw x)]
  have hp : Injective (SmoothSection.pull F.imaginaryPairs) := fun a b h =>
    DFunLike.ext _ _ fun x => by
      have h1 : a (proj (lift x : Cover I X)) = b (proj (lift x : Cover I X)) :=
        DFunLike.congr_fun h (lift x)
      rwa [proj_lift] at h1
  let J' := F.onCover.conjugatePairs ⟨w ∘ proj, comp_proj_mem_gaugeGroup hw⟩
  obtain ⟨J, hJ⟩ := exists_isometry hp J' (f := conjPair hu) (g := conjPair hw) (fun _ => rfl)
    (norm_conjPair hu) fun q => DFunLike.ext _ _ fun x => Subtype.ext
      (WithLp.ofLp_injective 2 (Prod.ext (h0 _ x) (PiLp.ext fun i => h0 _ x)))
  exact ⟨J, J', hJ, fun _ => rfl⟩

end QuaternionBundle

/-- **The flow over the manifold** to a gauge transform is the flow over the orbifold, multiplied by
the number of sheets. -/
theorem IsSliceFlow.exists_onCover [T2Space X] [IsInvolutive I X] [MeasurableSpace X] [BorelSpace X]
    (hA : F.IsConnection A) (hu : u ∈ F.gaugeGroup)
    (h : IsSliceFlow (F := F.imaginaryPairs) InstantonKnot.pairSymbol (F.hessian hA.1)
      (F.hessian (hA.gaugeTransform hu).1) k) :
    ∃ s : Finset (Move I X), s.Nonempty ∧ IsUniformized (univ : Set (Cover I X)) s ∧
      InstantonKnot.IsSliceFlow (F := F.onCover.imaginaryPairs) InstantonKnot.pairSymbol
        (F.onCover.hessian hA.1) (F.onCover.hessian (hA.gaugeTransform hu).1) (s.card * k) := by
  obtain ⟨J, J', hJ, hJ'⟩ := QuaternionBundle.exists_conjPair hu
  have hA' := QuaternionBundle.isConnection_comp_proj_iff.2 hA
  have hB' := QuaternionBundle.isConnection_comp_proj_iff.2 (hA.gaugeTransform hu)
  have hL {B : Cover I X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hB : F.onCover.IsConnection B) :
      ∃ L, InstantonKnot.IsExtension InstantonKnot.pairSymbol L (F.onCover.hessian hB.1) := by
    have h1 : (0 : InstantonKnot.SliceTerm F.onCover).hessian hB = F.onCover.hessian hB.1 :=
      add_eq_left.2 (LinearMap.ext fun v => DFunLike.ext _ _ fun y => rfl)
    exact h1 ▸ (0 : InstantonKnot.SliceTerm F.onCover).exists_isExtension_hessian hB
  have hJC (q) : F.onCover.hessian hB'.1 (J' q) = J' (F.onCover.hessian hA'.1 q) := by
    have h1 {B C : Cover I X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hB : F.onCover.forms.IsSmooth B)
        (hC : F.onCover.forms.IsSmooth C) (e : B = C) :
        F.onCover.hessian hB = F.onCover.hessian hC := by
      subst e
      rfl
    rw [h1 hB'.1 (hA'.gaugeTransform (QuaternionBundle.comp_proj_mem_gaugeGroup hu)).1
      (QuaternionBundle.gaugeTransform_comp_proj hu.1 A), hJ', hJ']
    exact InstantonKnot.QuaternionBundle.hessian_gaugeTransform hA' _ q
  refine exists_isSliceFlow (F := F.imaginaryPairs) (G := F.onCover.imaginaryPairs)
    (p := SmoothSection.pull F.imaginaryPairs) rfl (fun _ _ => rfl) h
    F.isParallelSymbol_imaginaryPairs F.onCover.isParallelSymbol_imaginaryPairs
    InstantonKnot.isDiracSymbol_pairSymbol InstantonKnot.inner_pairSymbol
    (QuaternionBundle.isSymmetric_hessian _) (QuaternionBundle.isSymmetric_hessian _)
    (InstantonKnot.QuaternionBundle.isSymmetric_hessian _)
    (InstantonKnot.QuaternionBundle.isSymmetric_hessian _) (hL hA') (hL hB')
    (fun v => (QuaternionBundle.pull_hessian _ v).symm)
    (fun v => (QuaternionBundle.pull_hessian _ v).symm) (J := J) (J' := J') (fun v => ?_)
    (fun v => ?_) hJC fun hf hv hfv => ?_
  · exact (hJ' _).trans (congrArg (SmoothSection.pull F.imaginaryPairs) (hJ v)).symm
  · rw [hJ, hJ]
    exact QuaternionBundle.hessian_gaugeTransform hA hu v
  · obtain ⟨P, hP, hPu, hPA⟩ := F.onCover.exists_pairIsometry hf hv hfv
    exact ⟨P, hPA _, hPA _, fun q => by rw [hJ', hJ', hPu], fun m => (changesSign hfv hP m).1,
      fun m => (changesSign hfv hP m).2⟩

end FurtherProofs.Orbifold
