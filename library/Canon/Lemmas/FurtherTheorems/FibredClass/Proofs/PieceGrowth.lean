/-
Heights along the orbits of the pseudo-Anosov pieces of a surface homeomorphism.
-/
import Canon.Lemmas.FurtherTheorems.FibredClass.BlowUpStar
import Canon.Lemmas.FurtherTheorems.FibredClass.PieceEnds
import Canon.Lemmas.FurtherTheorems.FibredClass.Proofs.PeriodicPiece
import Canon.Lemmas.FurtherTheorems.FibredClass.Proofs.PieceFlat
import Canon.Lemmas.FurtherTheorems.FibredClass.Proofs.PushUp

/-!
# Pseudo-Anosov pieces of the fibre

Let a homeomorphism of the fibre of a 3-manifold return to a piece of the fibre as a stretched map.
Its lift to the universal cover of the 3-manifold lowers the heights of a class `β` by a bounded
amount only along the orbits over the piece, when `φ ^ m` and `φ ^ m β⁻¹` are positive along one
field and the norms of `φ ^ m β⁻¹` and `β` add up: the push-up maps of the fibre do not lower these
heights, and they follow the orbits.

## Main results

* `FurtherTheorems.FibredClass.exists_forall_le_iterate_of_pushUp`: the heights at the returns, given
  the push-up maps.
* `FurtherTheorems.FibredClass.exists_forall_iterate_le_of_isBlowUp`: the heights at all times, over
  all images of the piece.
-/

open Complex Filter Topology Set Surface Surface.FlatCover FurtherTheorems.PseudoAnosov
open scoped Pointwise

namespace FurtherTheorems.FibredClass

/-- The components of a set which meet a clopen set are components of the part in it. -/
theorem image_connectedComponentIn_subtype {E : Type*} [TopologicalSpace E] {Y U : Set E}
    (hY : IsClopen Y) {e : E} (he : e ∈ Y) (heU : e ∈ U) :
    Subtype.val '' connectedComponentIn (Subtype.val ⁻¹' U : Set Y) ⟨e, he⟩ =
      connectedComponentIn U e := by
  have hmem : e ∈ connectedComponentIn U e := mem_connectedComponentIn heU
  have hsub : connectedComponentIn U e ⊆ Y :=
    isPreconnected_connectedComponentIn.subset_isClopen hY ⟨e, hmem, he⟩
  refine Subset.antisymm ?_ fun x hx => ?_
  · refine (isPreconnected_connectedComponentIn.image _
      continuous_subtype_val.continuousOn).subset_connectedComponentIn
      ⟨⟨e, he⟩, mem_connectedComponentIn heU, rfl⟩ ?_
    rintro _ ⟨y, hy, rfl⟩
    exact connectedComponentIn_subset (Subtype.val ⁻¹' U : Set Y) _ hy
  · have h1 : IsPreconnected (Subtype.val ⁻¹' connectedComponentIn U e : Set Y) := by
      rw [← IsInducing.subtypeVal.isPreconnected_image, Subtype.image_preimage_coe,
        inter_eq_right.2 hsub]
      exact isPreconnected_connectedComponentIn
    exact ⟨⟨x, hsub hx⟩, h1.subset_connectedComponentIn (x := ⟨e, he⟩) hmem
      (preimage_mono (connectedComponentIn_subset U e)) hx, rfl⟩

/-- A connected clopen set of a covering covers the connected base. -/
theorem isQuotientCoveringMap_of_isClopen {E S Γ : Type*} [TopologicalSpace E] [TopologicalSpace S]
    [Group Γ] [MulAction Γ E] [LocallyConnectedSpace E] [PreconnectedSpace S] {q : E → S}
    (hq : IsQuotientCoveringMap q Γ) {Y : Set E} (hY : IsClopen Y) (hYc : IsConnected Y) :
    IsQuotientCoveringMap (fun y : Y => q y) (MulAction.stabilizer Γ Y) := by
  obtain ⟨e, he⟩ := hYc.nonempty
  have he' : e ∈ q ⁻¹' range id := ⟨q e, rfl⟩
  obtain rfl : Y = connectedComponentIn (q ⁻¹' range id) e := Subset.antisymm
    (hYc.isPreconnected.subset_connectedComponentIn he fun x _ => ⟨q x, rfl⟩)
    (isPreconnected_connectedComponentIn.subset_isClopen hY ⟨e, mem_connectedComponentIn he', he⟩)
  exact isQuotientCoveringMap_component hq .id he' fun _ => rfl

variable {E S S' Sbar Γ : Type} [TopologicalSpace E] [TopologicalSpace S] [TopologicalSpace S']
  [TopologicalSpace Sbar] [Group Γ] [MulAction Γ E] {ι : S' → Sbar} {q : E → S} {j : S' → S}

/-- **Heights at the returns to a pseudo-Anosov piece.**  Let `P` lift a homeomorphism of the
connected surface `S` to a covering `E`, and let its `r`-th power act on the open piece `j` as a map
`φ` which stretches a pair of foliations.  If on one component `Y` of the covering push-up maps
follow each lift of a power of the homeomorphism without lowering an equivariant height, then the
height decreases by a bounded amount only along the returns to the piece. -/
theorem exists_forall_le_iterate_of_pushUp [T2Space S] [ConnectedSpace S] [T2Space E]
    [NormalSpace E] [LocallyPathConnectedSpace E] [LocallyCompactSpace E]
    (hq : IsQuotientCoveringMap q Γ) {h : E → ℝ} (hh : Continuous h) {u : Γ → ℝ}
    (hu : ∀ γ e, h (γ • e) = h e + u γ) {P : E ≃ₜ E} (hP : ∀ (γ : Γ) e, P (γ • e) = γ • P e)
    {Y : Set E} (hY : IsClopen Y) [SimplyConnectedSpace Y]
    (hpush : ∀ (g : Γ) (r : ℕ) (Ψ : Y → Y), (∀ y, (Ψ y : E) = g • P^[r] y) →
      ∃ (Z : ℕ → C(Y, Y)) (K : Set Y) (C : ℝ), IsCompact K ∧
        (∀ y, ∃ γ : MulAction.stabilizer Γ Y, γ • y ∈ K ∧ γ • Z 0 y ∈ K) ∧
        (∀ n y, ∃ γ : MulAction.stabilizer Γ Y, γ • Ψ (Z n y) ∈ K ∧ γ • Z (n + 1) y ∈ K) ∧
        ∀ n (y : Y), h y ≤ h (Z n y) + (C - n * u g))
    {g n : ℕ} (hS : IsPuncturedSurface ι g n) (hgn : 2 < 2 * g + n)
    {F : TransverseMeasuredFoliations ι} {φ : S' ≃ₜ S'} {c : ℝ} (hc : 1 < c)
    (hφ : F.IsStretchedBy φ c) (hj : IsOpenEmbedding j)
    (hloc : ∀ s, ∀ N ∈ 𝓝 s, ∃ N' ∈ 𝓝 s, N' ⊆ N ∧ IsPreconnected (N' ∩ range j))
    (hpolar : ∀ M : FlatModel S', M.charts = F.charts → ∀ q, M.point q = none → ∃ f : ℝ × ℝ → S,
      ContinuousOn f (Ico 0 M.radius ×ˢ univ) ∧
        ∀ s ∈ Ioo 0 M.radius, ∀ θ, f (s, θ) = j (M.star q s θ))
    {r : ℕ} (hr : ∀ e x, q e = j x → q (P^[r] e) = j (φ x)) {e₀ : E} (he₀ : e₀ ∈ Y)
    (hj₀ : q e₀ ∈ range j) (hsc : SimplyConnectedSpace (connectedComponentIn (q ⁻¹' range j) e₀)) :
    ∃ C, ∀ (k : ℕ) e, q e ∈ range j → h e ≤ h (P^[2 * r * k] e) + C := by
  have := hq.toContinuousConstSMul
  have := hS.isOfType.pathConnectedSpace
  have := hY.isClosed.isClosedEmbedding_subtypeVal.normalSpace
  have : LocallyCompactSpace Y := hY.isOpen.locallyCompactSpace
  have : LocallyPathConnectedSpace Y := hY.isOpen.locallyPathConnectedSpace
  have hYc : IsConnected Y := isConnected_iff_connectedSpace.2 inferInstance
  -- the component covers the surface
  let p : Y → S := fun y => q y
  have hp : IsQuotientCoveringMap p (MulAction.stabilizer Γ Y) :=
    isQuotientCoveringMap_of_isClopen hq hY hYc
  let W : Set Y := connectedComponentIn (p ⁻¹' range j) ⟨e₀, he₀⟩
  have hW : Subtype.val '' W = connectedComponentIn (q ⁻¹' range j) e₀ :=
    image_connectedComponentIn_subtype (U := q ⁻¹' range j) hY he₀ hj₀
  have hWsc : SimplyConnectedSpace W := by
    rw [← hW] at hsc
    exact (IsEmbedding.subtypeVal.homeomorphImage W).toHomotopyEquiv.simplyConnectedSpace
  obtain ⟨D, b, hb, hD, hst⟩ := exists_isPiece_of_isStretchedBy hp hS hgn hc hφ hj hloc hpolar
    (y₀ := ⟨e₀, he₀⟩) hj₀ (W := W) rfl
  -- a lift of the first return which keeps the component
  have hWj := connectedComponentIn_subset (p ⁻¹' range j) (⟨e₀, he₀⟩ : Y)
  choose π hπ using fun w : W => hWj w.2
  have hpπ := isQuotientCoveringMap_component hp hj hj₀ hπ
  have hWo : IsOpen W := (hj.isOpen_range.preimage hp.continuous).connectedComponentIn
  have : LocallyPathConnectedSpace W := hWo.locallyPathConnectedSpace
  obtain ⟨Φ, θ, hΦ, hθ⟩ := hpπ.exists_lift_homeomorph (φ.trans φ)
  obtain ⟨hst₁, hst₂⟩ := hst Φ θ (fun w x hx => by
    obtain rfl : x = π w := hj.injective (hx.trans (hπ w).symm)
    rw [← hπ, hΦ]; rfl) hθ
  have hWc : IsPreconnected (univ : Set W) := isPreconnected_univ
  have hP2 : ∀ w : W, q (P^[2 * r] w) = j (φ (φ (π w))) := fun w => by
    rw [two_mul, Function.iterate_add_apply]
    exact hr _ _ (hr _ _ (hπ w).symm)
  have hPc : ∀ k : ℕ, Continuous P^[k] := P.continuous.iterate
  have hPΦ : EqOn (q ∘ fun w : W => P^[2 * r] w) (q ∘ fun w : W => (Φ w : E)) univ := fun w _ =>
    (hP2 w).trans ((congrArg j (hΦ w).symm).trans (hπ _))
  obtain ⟨γ, hγ⟩ := hq.exists_smul_eqOn hWc ((hPc _).comp (by fun_prop)).continuousOn
    (Continuous.continuousOn (by fun_prop)) hPΦ
    (mem_univ ⟨⟨e₀, he₀⟩, mem_connectedComponentIn hj₀⟩)
  replace hγ : ∀ w : W, (Φ w : E) = γ • P^[2 * r] w := fun w => hγ (mem_univ w)
  -- it keeps the component of the covering
  have hPγ : ∀ (k : ℕ) (δ : Γ) e, P^[k] (δ • e) = δ • P^[k] e := fun k δ =>
    Function.Commute.iterate_left (hP δ) k
  let T : E ≃ₜ E := (P ^ (2 * r)).trans (Homeomorph.smul γ)
  have hT : ∀ e, T e = γ • P^[2 * r] e := fun e => congrArg (γ • ·)
    (congrFun (hom_coe_pow (fun f : E ≃ₜ E => (f : E → E)) rfl (fun _ _ => rfl) P (2 * r)) e)
  let w₀ : W := ⟨⟨e₀, he₀⟩, mem_connectedComponentIn hj₀⟩
  have hTe₀ : T e₀ ∈ Y := by
    rw [hT, ← hγ w₀]
    exact (Φ w₀).1.2
  have hTY : ∀ e, e ∈ Y ↔ T e ∈ Y := fun e =>
    ⟨fun he => hYc.isPreconnected.subset_isClopen (hY.preimage T.continuous) ⟨e₀, he₀, hTe₀⟩ he,
      fun he => by
        have := hYc.isPreconnected.subset_isClopen (hY.preimage T.symm.continuous)
          ⟨T e₀, hTe₀, by rwa [mem_preimage, T.symm_apply_apply]⟩ he
        rwa [mem_preimage, T.symm_apply_apply] at this⟩
  let Ψ : Y ≃ₜ Y := T.subtype hTY
  obtain ⟨Z, K, C, hK, hZ₀, hZ, hle⟩ := hpush γ (2 * r) Ψ fun y => hT y
  have := hp.toContinuousConstSMul
  have := hpπ.toContinuousConstSMul
  have := hp.isCoveringMap
  obtain ⟨C', hC'⟩ := hb.exists_forall_le hD hst₁ hst₂ (one_lt_pow₀ hc two_ne_zero) (Ψ := Ψ)
    (fun w => Subtype.ext ((hT w).trans (hγ w).symm)) (Z := fun n w => Z n w)
    (fun n => (Z n).continuous.comp continuous_subtype_val) hK (fun w => hZ₀ w)
    (fun n w => hZ n w) (hh.comp continuous_subtype_val) (u := fun δ => u δ)
    (fun δ y => hu δ y) (a := fun n => C - n * u γ) fun n w => hle n w
  -- back to the orbits of `P`
  have hpow : ∀ (k : ℕ) (w : W), ((Φ ^ k) w : E) = γ ^ k • P^[2 * r * k] w := fun k w => by
    induction k with
    | zero => simp
    | succ k ih =>
      have h1 : (Φ ^ (k + 1)) w = Φ ((Φ ^ k) w) := by rw [pow_succ']; rfl
      rw [h1, hγ, ih, hPγ, ← Function.iterate_add_apply, smul_smul, ← pow_succ', mul_add_one,
        add_comm (2 * r)]
  have hupow : ∀ (k : ℕ) e, h (γ ^ k • e) = h e + k * u γ := fun k e => by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', mul_smul, hu, ih]; push_cast; ring
  have key : ∀ (k : ℕ), ∀ w ∈ connectedComponentIn (q ⁻¹' range j) e₀,
      h w ≤ h (P^[2 * r * k] w) + (C + C') := fun k w hw => by
    rw [← hW] at hw
    obtain ⟨y, hy, rfl⟩ := hw
    have h1 : h y ≤ h ((Φ ^ k) ⟨y, hy⟩ : E) + (C - k * u γ) + C' := hC' k ⟨y, hy⟩
    rw [hpow, hupow] at h1
    linarith
  -- each point over the piece has a translate in the component
  choose π' hπ' using fun w : connectedComponentIn (q ⁻¹' range j) e₀ =>
    connectedComponentIn_subset (q ⁻¹' range j) e₀ w.2
  refine ⟨C + C', fun k e ⟨x, hx⟩ => ?_⟩
  obtain ⟨w, rfl⟩ := (isQuotientCoveringMap_component hq hj hj₀ hπ').surjective x
  obtain ⟨δ, rfl⟩ := hq.apply_eq_iff_mem_orbit.1 (hx.symm.trans (hπ' w))
  have := key k w w.2
  simp only [hPγ, hu]
  linarith

/-- A height which decreases by a bounded amount along the returns of an equivariant map to an open
set does so at all times, from all images of points over the closure of the set. -/
theorem exists_forall_iterate_le_iterate_add [CompactSpace S] (hq : IsQuotientCoveringMap q Γ)
    {h : E → ℝ} (hh : Continuous h) {u : Γ → ℝ} (hu : ∀ γ e, h (γ • e) = h e + u γ) {P : E → E}
    (hPc : Continuous P) (hP : ∀ (γ : Γ) e, P (γ • e) = γ • P e) {O : Set S} {m : ℕ} (hm : 0 < m)
    (hO : ∀ e, q e ∈ O → q (P^[m] e) ∈ O) {C : ℝ}
    (hC : ∀ (k : ℕ) e, q e ∈ O → h e ≤ h (P^[m * k] e) + C) :
    ∃ C', ∀ (i k : ℕ) e, q e ∈ closure O → h (P^[i] e) ≤ h (P^[i + k] e) + C' := by
  obtain ⟨B, hB⟩ := exists_forall_abs_le_of_smul hq (d := fun e => h (P e) - h e)
    ((hh.comp hPc).sub hh) fun g e => by rw [hP, hu, hu, add_sub_add_right_eq_sub]
  have hiter : ∀ (s : ℕ) e, |h (P^[s] e) - h e| ≤ s * |B| := fun s e => by
    induction s with
    | zero => simp
    | succ s ih =>
      rw [Function.iterate_succ_apply']
      push_cast
      linarith [abs_sub_le (h (P (P^[s] e))) (h (P^[s] e)) (h e), hB (P^[s] e), le_abs_self B]
  have hmod : ∀ (s : ℕ) e, |h (P^[s % m] e) - h e| ≤ m * |B| := fun s e =>
    (hiter _ e).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.mod_lt s hm).le)
      (abs_nonneg B))
  have hOk : ∀ (k : ℕ) e, q e ∈ O → q (P^[m * k] e) ∈ O := fun k e he => by
    induction k with
    | zero => exact he
    | succ k ih =>
      rw [mul_add_one, add_comm, Function.iterate_add_apply]
      exact hO _ ih
  -- points over `O`, at all times
  have h1 : ∀ (k : ℕ) e, q e ∈ O → h e ≤ h (P^[k] e) + (C + m * |B|) := fun k e he => by
    have h2 := hmod k (P^[m * (k / m)] e)
    rw [← Function.iterate_add_apply, Nat.mod_add_div] at h2
    linarith [hC (k / m) e he, (abs_le.1 h2).1]
  refine ⟨C + 2 * (m * |B|), fun i k e he => ?_⟩
  have hcl : IsClosed {e | h (P^[i] e) ≤ h (P^[i + k] e) + (C + 2 * (m * |B|))} :=
    isClosed_le (hh.comp (hPc.iterate i)) ((hh.comp (hPc.iterate _)).add continuous_const)
  rw [← mem_preimage, hq.isCoveringMap.isOpenMap.preimage_closure_eq_closure_preimage
    hq.continuous] at he
  refine hcl.closure_subset_iff.2 (fun e he => ?_) he
  have h2 := hmod i (P^[m * (i / m)] e)
  have h3 := h1 (i % m + k) _ (hOk (i / m) e he)
  rw [← Function.iterate_add_apply, Nat.mod_add_div] at h2
  rw [← Function.iterate_add_apply, add_right_comm, Nat.mod_add_div] at h3
  show h (P^[i] e) ≤ _
  linarith [(abs_le.1 h2).2]

section Manifold

open Manifold3
open scoped Manifold ContDiff Real NNReal

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace 3) N]
  [IsManifold (𝓡∂ 3) ∞ N] {x₀ : N} [T2Space N] [CompactSpace N] [ConnectedSpace N]

/-- **Heights along the orbits of a pseudo-Anosov piece.**  Let `φ ^ m` and `φ ^ m β⁻¹` be positive
along one field, the norms of `φ ^ m β⁻¹` and `β` adding up.  Let `P` lift a homeomorphism of the
fibre `S` to its covering `E` in the universal cover, and let its `r`-th power act on the compact
piece `Q` of `S` as a stretched map `ψ`, extended to the circles of directions.  Then along the
orbits of `P` over all images of `Q` the heights of `β` decrease by a bounded amount only. -/
theorem exists_forall_iterate_le_of_isBlowUp (o : Manifold.Orientation (𝓡∂ 3) N)
    {φ β : FundamentalGroup N x₀ →* Multiplicative ℤ} {m : ℕ} (hm : 0 < m)
    {k : C(N, Circle)} {v : (x : N) → TangentSpace (𝓡∂ 3) x}
    (hk : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℂ) ∞ fun y => (k y : ℂ))
    (hv : ContMDiff (𝓡∂ 3) (𝓡∂ 3).tangent ∞ (fun x => (⟨x, v x⟩ : TangentBundle (𝓡∂ 3) N)))
    (htan : ∀ x, (𝓡∂ 3).IsBoundaryPoint x → @id (EuclideanSpace ℝ (Fin 3)) (v x) 0 = 0)
    (hkpos : ∀ x, 0 < Circle.angularSpeed (𝓡∂ 3) k x (v x))
    (hkφ : ∀ γ, Circle.windingNumber (k x₀) (FundamentalGroup.map k x₀ γ) = φ γ)
    (hφβ : IsPositiveAlong v (realClass (φ ^ m * β⁻¹)))
    (hne : thurstonNormOfHom (φ ^ m * β⁻¹) ≠ 0)
    (hadd : thurstonNormOfHom (φ ^ m) = thurstonNormOfHom (φ ^ m * β⁻¹) + thurstonNormOfHom β)
    {X : Type} [TopologicalSpace X] [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
    {p : C(X, N)} [MulAction Γ X] (hp : IsQuotientCoveringMap p Γ)
    {L : C(X, ℝ)} (hL : ∀ x, Circle.exp (2 * π * L x) = k (p x))
    {b : X → ℝ} (hb : IsHeight p (realClass β) b) [T2Space S] [CompactSpace S] [ConnectedSpace S]
    [LocallyPathConnectedSpace S] {i : E → X} (hi : IsClosedEmbedding i)
    (hiL : range i = L ⁻¹' range ((↑) : ℤ → ℝ)) (hiΓ : ∀ (γ : Γ) e, i (γ • e) = γ • i e)
    (hq : IsQuotientCoveringMap q Γ) {P : E ≃ₜ E} (hP : ∀ (γ : Γ) e, P (γ • e) = γ • P e)
    (hLP : ∀ e, L (i (P e)) = L (i e) + 1) {g n : ℕ} (hS : IsPuncturedSurface ι g n)
    (hgn : 2 < 2 * g + n) {F : TransverseMeasuredFoliations ι} {M : FlatStars F} {ψ : S' ≃ₜ S'}
    {d : ℝ} (hd : 1 < d) (hψ : F.IsStretchedBy ψ d) {Q : Type*} [TopologicalSpace Q]
    [CompactSpace Q] {κ : S' → Q} {c : ↥(range ι)ᶜ × Circle × ℝ≥0 → Q} (hQ : IsBlowUp M κ c)
    {e : Q → S} (he : Continuous e) (hei : Function.Injective e) (ho : IsOpen (range (e ∘ κ)))
    {r : ℕ} (hr₀ : 0 < r)
    (hr : ∀ y s, q y = e (κ s) → q (P^[r] y) = e (κ (ψ s))) {y₀ : E} (hy₀ : q y₀ ∈ range (e ∘ κ))
    (hsc : SimplyConnectedSpace (connectedComponentIn (q ⁻¹' range (e ∘ κ)) y₀)) :
    ∃ C, ∀ (l k : ℕ) y, q y ∈ range e → b (i (P^[l] y)) ≤ b (i (P^[l + k] y)) + C := by
  have : PathConnectedSpace N := ChartedSpace.pathConnectedSpace_of_modelWithCorners (𝓡∂ 3) N
  have : SecondCountableTopology (EuclideanHalfSpace 3) :=
    (𝓡∂ 3).isClosedEmbedding.isEmbedding.secondCountableTopology
  have : SecondCountableTopology N :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) N
  have : T2Space X := Covering.t2Space hp.isCoveringMap
  have : SecondCountableTopology X := Covering.secondCountableTopology hp.isCoveringMap
  have : LocallyCompactSpace X := Covering.locallyCompactSpace hp.isCoveringMap
  have : TopologicalSpace.MetrizableSpace X :=
    TopologicalSpace.metrizableSpace_of_t3_secondCountable X
  have : T2Space E := hi.isEmbedding.t2Space
  have : NormalSpace E := hi.normalSpace
  have : LocallyCompactSpace E := hi.locallyCompactSpace
  have : LocallyPathConnectedSpace E := hq.isCoveringMap.locallyPathConnectedSpace
  obtain ⟨a, ha⟩ := exists_int_forall_smul hp hL
  obtain ⟨u, hu⟩ := exists_forall_isHeight_smul hp (realClass β)
  replace hu := hu b hb
  -- the levels
  choose l hl using fun e => hiL.subset (mem_range_self e)
  have hlc : Continuous l := Int.isClosedEmbedding_coe_real.isEmbedding.continuous_iff.2
    ((L.continuous.comp hi.continuous).congr fun e => (hl e).symm)
  let Y : Set E := {e | L (i e) = l y₀}
  have hY : IsClopen Y := by
    have : Y = l ⁻¹' {l y₀} := by
      ext e
      simp only [Y, ← hl, Int.cast_inj, mem_ofPred_eq, mem_preimage, mem_singleton_iff]
    exact this ▸ (isClopen_discrete _).preimage hlc
  have hYsc : SimplyConnectedSpace Y := by
    have h1 : i '' Y = L ⁻¹' {(l y₀ : ℝ)} := by
      refine Subset.antisymm (image_subset_iff.2 fun e he => he) fun x hx => ?_
      obtain ⟨e, rfl⟩ := hiL.superset ⟨l y₀, hx.symm⟩
      exact ⟨e, hx, rfl⟩
    have h2 := (Circle.isSimplyConnected_liftedLevel hk hv htan hkpos hp.isCoveringMap L hL
      (l y₀)).simplyConnectedSpace
    rw [← h1] at h2
    exact (hi.isEmbedding.homeomorphImage Y).toHomotopyEquiv.simplyConnectedSpace
  have hpush : ∀ (g : Γ) (r : ℕ) (Ψ : Y → Y), (∀ y, (Ψ y : E) = g • P^[r] y) →
      ∃ (Z : ℕ → C(Y, Y)) (K : Set Y) (C : ℝ), IsCompact K ∧
        (∀ y, ∃ γ : MulAction.stabilizer Γ Y, γ • y ∈ K ∧ γ • Z 0 y ∈ K) ∧
        (∀ n y, ∃ γ : MulAction.stabilizer Γ Y, γ • Ψ (Z n y) ∈ K ∧ γ • Z (n + 1) y ∈ K) ∧
        ∀ n (y : Y), b (i y) ≤ b (i (Z n y)) + (C - n * u g) := fun g r Ψ hΨ => by
    have hLr : ∀ (s : ℕ) e, L (i (P^[s] e)) = L (i e) + s := fun s e => by
      induction s with
      | zero => simp
      | succ s ih => rw [Function.iterate_succ_apply', hLP, ih]; push_cast; ring
    have hg : ∀ x, L (g • x) = L x - r := fun x => by
      have h1 : L (i (Ψ ⟨y₀, (hl y₀).symm⟩)) = l y₀ := (Ψ ⟨y₀, (hl y₀).symm⟩).2
      rw [hΨ, hiΓ, ha, hLr, ← hl] at h1
      rw [ha]
      linarith
    have hstab : ∀ γ : Γ, (∀ x, L (γ • x) = L x) →
        γ ∈ range (Subtype.val : MulAction.stabilizer Γ Y → Γ) := fun γ hγ => by
      rw [Subtype.range_coe]
      refine MulAction.mem_stabilizer_iff.2 (Set.ext fun e => ?_)
      rw [mem_smul_set_iff_inv_smul_mem]
      show L (i (γ⁻¹ • e)) = _ ↔ L (i e) = _
      rw [← hγ, ← hiΓ, smul_inv_smul]
    obtain ⟨Z, K, C, hK, h0, h1, h2⟩ := exists_pushUp_fibre o hm hk hv htan hkpos hkφ hφβ hne hadd
      hp hL hb hi hiL hiΓ P.continuous hP hY.isClosed.isClosedEmbedding_subtypeVal (z := l y₀)
      Subtype.range_coe (G := MulAction.stabilizer Γ Y) (j := Subtype.val) (fun _ _ => rfl) hstab
      hg hΨ
    exact ⟨Z, K, C, hK, h0, h1, fun n y => by simpa [hu] using h2 n y (i y)⟩
  -- the piece
  have := hS.1.compactSpace
  have := hS.1.t2Space
  have : Finite ↥(range ι)ᶜ := hS.2.2.1.to_subtype
  have hj := hQ.toIsCircleCompletion.isOpenEmbedding_comp he hei ho
  obtain ⟨C, hC⟩ := exists_forall_le_iterate_of_pushUp hq (hb.continuous.comp hi.continuous)
    (u := u) (fun γ e => by rw [Function.comp_apply, hiΓ, hu, Function.comp_apply]) hP hY hpush hS
    hgn hd hψ hj
    (fun s N hN => hQ.toIsCircleCompletion.exists_mem_nhds_isPreconnected he hei ho s hN)
    (fun M' hM' q' hq' => by
      obtain ⟨y, hy, hlim⟩ := M'.exists_puncture_tendsto hS.2.1 hS.2.2.1 hq'
      obtain ⟨f, hf, hfs, -⟩ := hQ.exists_continuousOn_star (y := ⟨y, hy⟩) hM' hlim
      exact ⟨e ∘ f, he.comp_continuousOn hf, fun s hs θ => congrArg e (hfs s hs θ)⟩)
    (r := r) hr (hl y₀).symm hy₀ hsc
  obtain ⟨C', hC'⟩ := exists_forall_iterate_le_iterate_add hq (hb.continuous.comp hi.continuous)
    (u := u) (fun γ e => by rw [Function.comp_apply, hiΓ, hu, Function.comp_apply]) P.continuous hP
    (O := range (e ∘ κ)) (m := 2 * r) (by omega) (fun y ⟨s, hs⟩ => by
      rw [two_mul, Function.iterate_add_apply]
      exact ⟨_, (hr _ _ (hr _ _ hs.symm)).symm⟩) hC
  refine ⟨C', fun l k y hy => hC' l k y ?_⟩
  have : range e ⊆ closure (range (e ∘ κ)) := by
    rw [range_comp, ← image_univ, ← hQ.denseRange.closure_range]
    exact image_closure_subset_closure_image he
  exact this hy

end Manifold

end FurtherTheorems.FibredClass
