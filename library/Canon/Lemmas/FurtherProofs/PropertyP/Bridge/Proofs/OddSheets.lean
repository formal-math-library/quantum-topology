/-
Visible surfaces with an odd product of their labels.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.Proofs.AnyFrame
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.Proofs.JoinedSheets
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.Proofs.ParallelHoles
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.Proofs.ProductTorus
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.SheetGrowth
import Canon.Lemmas.FurtherProofs.PropertyP.End.LayerFrame
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.Collar

/-!
# Visible surfaces with an odd product of their labels

In the product of a surface `S` and a circle a fibre of `u * z ^ k` consists of `k` sheets of the
surface, which are joined along a curve.  So all surfaces whose complexity is `k` times that of `S`
are visible if their labels have an odd product and the numbers grow in a space with holes along
such sheets.

## Main results

* `FurtherProofs.PropertyP.IsCircleProduct.isDiscVisible_of_hasGrowth`
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N] {S : Type} [TopologicalSpace S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S] [T2Space S] [CompactSpace S]
  [ConnectedSpace S] {J : S × ℝ → N} {n : Counting} {α : ℝ}

/-- **Surfaces with an odd product of their labels** are visible: if in the product of `S` and a
circle there are holes along the sheets of `u * z ^ k`, three times, and of `z`, and the numbers
grow with the sheets of `z` before them, then so are all surfaces whose complexity is `k` times that
of `S`. -/
theorem IsCircleProduct.isDiscVisible_of_hasGrowth (hn : IsInvariant n) (hn' : ResolvesCrossings n)
    (hn'' : HidesFolds n) (ht : VanishesOnTori n) (hb : HasBandHoles n)
    (o : Manifold.Orientation (𝓡 2) S) (hJ : IsCircleProduct J) {p : N → S} {z : N → ℂ}
    (hp : ∀ q, p (J q) = q.1) (hz : ∀ q, z (J q) = Complex.exp (q.2 * Complex.I)) {l r u : S → ℂ}
    (hl : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ l) (hl1 : ∀ s, ‖l s‖ = 1)
    (hr : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ r) (hr1 : ∀ s, ‖r s‖ = 1) (hu : IsCrossing u r) {i j k : ℕ}
    {m m' : ℤ} (hlr : circlePairing o l r = m) (hm : Even m) (hul : circlePairing o u l = m')
    (hm' : Odd (i + j * m')) (hk : 1 ≤ k) {L : List (ℝ × (N → ℂ))} {w : List (N → ℂ)}
    (H : IsStack (fun x => l (p x) * z x ^ i) (fun x => r (p x) * z x ^ j) L)
    (hL : L.map Prod.snd = u ∘ p * z :: (List.replicate (2 * (k - 1)) z ++
      u ∘ p * z :: u ∘ p * z :: (List.replicate k z ++ w)))
    (hL' : L.Pairwise fun h h' => h.1 < h'.1) {f : Fin 3 → (y : N) → TangentSpace (𝓡 3) y}
    (hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ) {v : N → ℍ[ℝ]}
    (hv : IsNormalField f (fun x => u (p x) * z x ^ k) v) {X : TwistedSpace} (hX : X.IsConnected)
    {e : (H.cylinder hf).piece → X.toPiece} (he : (H.cylinder hf).IsIn v X e)
    {P : List (Place X.toPiece)} (hP : IsSeparated P) (hPe : ∀ p ∈ P, Disjoint p.zeros (range e))
    {F : List {E : N → ℂ // IsCircleMap E}}
    (h : HasGrowth (α * -AlgebraicTopology.eulerCharacteristic S / 2) fun q =>
      H.number hf n he P (F ++ List.replicate q ⟨z, hJ.isCircleMap hz⟩)) {K : SurfaceNeck}
    (hK : K.complexity = k * -AlgebraicTopology.eulerCharacteristic S)
    (hK' : ∃ (o : Manifold.Orientation (𝓡 2) K) (m : ℤ), Odd m ∧
      circlePairing o K.left K.right = m) : K.IsDiscVisible ![-1 / 4, 0, 1 / 4] n α := by
  have : NeZero k := ⟨by omega⟩
  have hz' := hJ.isCircleMap hz
  have hu' : IsCircleMap (u ∘ p) :=
    ⟨hu.contMDiff.comp (hJ.contMDiff_proj hp), fun _ => hu.norm_eq_one _⟩
  have hG := hJ.isCircleMap_mul hp hz hu.contMDiff hu.norm_eq_one (k := k)
  -- the numbers of insertions of the fibre
  obtain ⟨c, hc⟩ := hJ.exists_isSliceTorus hp hz o hl hl1 hr hr1 hu hul hm'
  have h1 (q : ℕ) : (k : ℂ) ^ q * H.number hf n he P (F ++ List.replicate q ⟨z, hz'⟩) =
      H.number hf n he P (F ++ List.replicate q ⟨_, hG⟩) := by
    exact_mod_cast (H.number_replicate_pow_mul hn hf he hX hP hPe (φ := fun _ => 0) contMDiff_const
      (u := ⟨_, hu'⟩) (z := ⟨z, hz'⟩) (G := ⟨_, hG⟩) (m := k) (fun y => by simp [mul_comm])
      (ht.number_cons_eq_zero hn hc hu' H hf he hX hP hPe) q F).symm
  have h2 := h.pow_mul hk
  simp only [h1] at h2
  -- three holes along the fibre
  have h3 := hJ.replacesHoles_three (a := fun x => l (p x) * z x ^ i)
    (b := fun x => r (p x) * z x ^ j) (u := u ∘ p) hn hn' hn'' o (fun s t => hz (s, t))
    (fun s t => congrArg u (hp _)) (by simpa [hp, hz] using hu) hk w
  obtain ⟨L', H', hL₁, hL₂⟩ := H.exists_isStack hL (l' := u ∘ p * z ^ k :: u ∘ p * z ^ k ::
    u ∘ p * z ^ k :: z :: w) fun E hE hE' => by
      simp only [List.mem_cons, List.mem_append] at hE hE'
      rcases hE with rfl | rfl | rfl | rfl | h4
      exacts [hG, hG, hG, hz', absurd h4 (by tauto)]
  obtain ⟨X', e', he', P', c', hX', hP', hPe', hc', h4⟩ :=
    h3 H H' hL hL₁ hL' hL₂ hf hv.contMDiff hv.mul_self he hX hP hPe
  obtain ⟨⟨t₀, E₀⟩, L', rfl, e₀, hL₁⟩ := List.map_eq_cons_iff.1 hL₁
  obtain ⟨⟨t₁, E₁⟩, L', rfl, e₁, hL₁⟩ := List.map_eq_cons_iff.1 hL₁
  obtain ⟨⟨t₂, E₂⟩, L', rfl, e₂, -⟩ := List.map_eq_cons_iff.1 hL₁
  -- the fibre as a neck
  obtain ⟨oN, -, -⟩ := exists_orientedFrame hf
  obtain ⟨c₁, hc₁, huc⟩ := hu.exists_degree_one
  obtain ⟨R, _, _, _, _, _, _, J', ρ, hJ', hρ⟩ := exists_isCollar hG.contMDiff hG.norm_eq_one
    (fun x _ => hJ.mfderiv_ne_zero hp hz hu.contMDiff hu.norm_eq_one hk x)
    (hJ.isConnected hp hz hu.contMDiff hu.norm_eq_one hc₁ huc)
  obtain ⟨oR⟩ := hJ'.nonempty_orientation hρ.le hG.contMDiff oN
  have hχ := hJ'.complexity_eq.symm.trans
    (hJ.complexity_eq hp hz hu.contMDiff hu.norm_eq_one o hc₁ huc)
  have hJ0 : ContMDiff (𝓡 2) (𝓡 3) ∞ fun s => J' (s, 0) :=
    hJ'.contMDiff.comp (contMDiff_id.prodMk contMDiff_const)
  obtain ⟨m₁, hm₁, hab⟩ : ∃ m : ℤ, Odd m ∧ circlePairing oR
      (fun s => l (p (J' (s, 0))) * z (J' (s, 0)) ^ i)
      (fun s => r (p (J' (s, 0))) * z (J' (s, 0)) ^ j) = m := by
    obtain ⟨ε, hε⟩ := hJ.exists_circlePairing_eq hp hz hu.contMDiff hu.norm_eq_one hJ' o oR
    obtain ⟨m₂, hm₂, hur⟩ := hu.exists_odd hr hr1 o
    refine ⟨ε * (k * m + j * m' - i * m₂), ?_, (hε hl hl1 hr hr1 i j).trans ?_⟩
    · have h5 : Odd (ε : ℤ) := by rcases Int.units_eq_one_or ε with rfl | rfl <;> decide
      simp only [Int.odd_mul, Int.odd_sub, Int.odd_add, h5, hm₂, ← Int.not_odd_iff_even] at hm hm' ⊢
      tauto
    · rw [hlr, circlePairing_swap o hu.contMDiff hu.norm_eq_one hl hl1, hul,
        circlePairing_swap o hu.contMDiff hu.norm_eq_one hr hr1, hur]
      push_cast
      ring
  refine SurfaceNeck.IsDiscVisible.of_odd hn hb (by decide) ?_ ?_
    (hJ'.isDiscVisible hn H' hL₂ hG ?_ hf hv ⟨oR, _, m₁, H.left.contMDiff.comp hJ0,
      fun _ => H.left.norm_eq_one _, hm₁, hab⟩ hX' he' hP' hPe' (w := F) (F := ⟨_, hG⟩) (τ := 0)
        (fun y => by simp) ?_) ⟨oR, m₁, hm₁, hab⟩ hK' (hK.trans hχ.symm)
  · intro i j hij
    fin_cases i <;> fin_cases j <;> first | rfl | norm_num at hij
  · intro i
    fin_cases i <;> norm_num [abs_lt]
  · have h5 (A : N → ℂ) (hA : A = u ∘ p * z ^ k) :
        ∃ τ : ℝ, |τ| < ρ ∧ ∀ y, A y = u (p y) * z y ^ k * Complex.exp (τ * Complex.I) :=
      ⟨0, by simpa using hJ'.pos, fun y => by simp [hA]⟩
    simpa only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true] using
      ⟨h5 _ e₀, h5 _ e₁, h5 _ e₂⟩
  · have h5 (q : ℕ) : (H'.number hf n he' P' (F ++ List.replicate q ⟨_, hG⟩) : ℂ) =
        c' * H.number hf n he P (F ++ List.replicate q ⟨_, hG⟩) := by exact_mod_cast h4 _
    have h6 : α * ((-AlgebraicTopology.eulerCharacteristic R : ℤ) : ℝ) / 2 =
        k * (α * -AlgebraicTopology.eulerCharacteristic S / 2) := by
      rw [hχ]
      push_cast
      ring
    simp only [h5]
    exact (congrArg (HasGrowth · _) h6).mpr (h2.const_mul (c := (c' : ℂ)) (by exact_mod_cast hc'))

end FurtherProofs.PropertyP
