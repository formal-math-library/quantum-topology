import Canon.Lemmas.GeometricCanonicalBasis.Sink.FlagSquare

/-!
# The representations of maximal rank at a sink

Let `i` be a sink of a quiver and let `0 → W → V → T → 0` be an exact sequence of representations
such that `T` is concentrated at `i`. Then `V` and `W` have the same image at `i`. So the image of
`V` lies in a subspace of larger codimension than `W` if and only if the image of `W` is not
everything.

## Main results

* `mem_range_flagMap_iff`: the condition in terms of stable flags.
-/

universe u

open CategoryTheory Opposite AlgebraicGeometry Module Limits

namespace ComparisonTheorems.GeometricCanonicalBasis

variable {I Ω : Type u} [Finite I] {out inn : Ω → I} {k : Type u} [Field k] {t w : I → ℕ} {i : I}
  {ν μ : Fin 2 → I → ℕ}

/-- The dimension of the step of a flag with two steps. -/
theorem finrank_fieldSteps_one {K : Type u} [Field K] {n : ℕ} {μ : Fin 2 → ℕ}
    (V : BundleFlag n μ (Spec (.of K))) : finrank K (V.fieldSteps 1) = μ 1 ∧ n = μ 0 + μ 1 := by
  have h := V.isFlagOfType_fieldSteps
  have h₁ : finrank K (V.fieldSteps 1) = μ 1 := by
    refine (h.finrank_castSucc 1).trans ?_
    rw [show (1 : Fin 2).succ = Fin.last 2 from rfl, h.last, finrank_bot, zero_add]
  have h₂ := h.finrank_castSucc 0
  rw [show (0 : Fin 2).castSucc = 0 from rfl, h.zero, finrank_top, finrank_fin_fun] at h₂
  exact ⟨h₁, h₂.trans ((congrArg (· + μ 0) h₁).trans (add_comm _ _))⟩

/-- Let `0 → W → V → T → 0` be an exact sequence of representations over a field such that `T` is
concentrated at a sink `i`. If `V` has a stable subspace of smaller dimension than `W` at `i`, then
the image of `W` lies in a hyperplane at `i`. -/
theorem mem_range_flagMap_sub {K : Type u} [Field K] (hi : ∀ h, out h ≠ i) (ht : ∀ j ≠ i, t j = 0)
    (hν₀ : ν 0 i = t i + 1) (hν₁ : ν 1 i = w i - 1) (hν : ∀ j ≠ i, ν 1 j = w j)
    (hμ₀ : μ 0 i = 1) (hμ₁ : μ 1 i = w i - 1) (hμ : ∀ j ≠ i, μ 0 j = 0 ∧ μ 1 j = w j)
    (q : RepSequence out inn k t w (Spec (.of K)))
    {V : ∀ j, BundleFlag ((t + w) j) (fun r => ν r j) (Spec (.of K))} (hV : IsStableFlag q.mid V)
    (s : Spec (.of K)) : q.sub s ∈ Set.range (flagMap out inn k w μ) := by
  classical
  let A (j : I) : Matrix (Fin ((t + w) j)) (Fin (w j)) K :=
    (q.inc j).map (Scheme.ΓSpecIso (.of K)).hom
  have hA (j : I) : Function.Injective (A j).mulVec := by
    rw [← injective_mulVec_map_iff (A j)
      ((Scheme.ΓSpecIso (.of K)).inv ≫ (Spec (.of K)).evaluation ⊤ s trivial).hom]
    convert q.injective j s using 2
    ext a b
    simp [A]
  have hAx (h : Ω) : fieldMatrix q.mid h * A (out h) = A (inn h) * fieldMatrix q.sub h := by
    have := congrArg (fun M : Matrix _ _ _ => M.map (Scheme.ΓSpecIso (.of K)).hom) (q.mid_mul_inc h)
    simp only [Matrix.map_mul] at this
    exact this
  have h₁ := finrank_fieldSteps_one (V i)
  have hw : w i - 1 + 1 = w i := by
    have := h₁.2
    simp only [Pi.add_apply] at this
    omega
  let G (j : I) := ((V j).fieldSteps 1).comap (A j).mulVecLin
  have hG : G i < ⊤ := by
    refine lt_top_iff_ne_top.2 fun hG => ?_
    have := LinearMap.finrank_le_finrank_of_injective
      (f := (A i).mulVecLin.codRestrict ((V i).fieldSteps 1) fun v => hG.ge trivial)
      fun v v' h => hA i (congrArg Subtype.val h)
    rw [finrank_fin_fun, h₁.1] at this
    omega
  obtain ⟨H, hGH, hH⟩ := exists_hyperplane hG
  let F : ∀ j, Submodule K (Fin (w j) → K) := Function.update (fun _ => ⊤) i H
  have hF : F i = H := Function.update_self ..
  have hF' (j : I) (h : j ≠ i) : F j = ⊤ := Function.update_of_ne h ..
  refine mem_range_flagMap F (fun j => ?_) (fun j => ?_) (fun h v _ => ?_) _
  · rcases eq_or_ne j i with rfl | h
    · omega
    · simp [hμ j h]
  · rcases eq_or_ne j i with rfl | h
    · rw [hF, hμ₁]
      rw [finrank_top, finrank_fin_fun] at hH
      omega
    · rw [hF' j h, finrank_top, (hμ j h).2, finrank_fin_fun]
  · suffices h' : G (inn h) ≤ F (inn h) by
      refine h' (?_ : (A (inn h)).mulVec ((fieldMatrix q.sub h).mulVec v) ∈
        (V (inn h)).fieldSteps 1)
      rw [Matrix.mulVec_mulVec, ← hAx, ← Matrix.mulVec_mulVec]
      refine isStableFlag_iff_fieldSteps.1 hV 1 h _ ?_
      have h₂ : (V (out h)).fieldSteps 1 = ⊤ := by
        refine Submodule.eq_top_of_finrank_eq ?_
        rw [(finrank_fieldSteps_one _).1, finrank_fin_fun, hν _ (hi h), Pi.add_apply,
          ht _ (hi h), zero_add]
      exact h₂ ▸ trivial
    rcases eq_or_ne (inn h) i with h' | h'
    · rw [h', hF]
      exact hGH
    · rw [hF' _ h']
      exact le_top

/-- A representation with a stable flag has a stable flag with two steps. -/
theorem range_flagMap_append_subset {m m' : ℕ} {ν : Fin m → I → ℕ} {ν' : Fin m' → I → ℕ}
    {d : I → ℕ} (h : ∑ r, ν r + ∑ r, ν' r = d) {κ : Fin 2 → I → ℕ} (h₀ : κ 0 = ∑ r, ν r)
    (h₁ : κ 1 = ∑ r, ν' r) : Set.range (flagMap out inn k d (Fin.append ν ν')) ⊆
      Set.range (flagMap out inn k d κ) := by
  subst h
  obtain rfl : κ = ![∑ r, ν r, ∑ r, ν' r] := by
    funext r
    fin_cases r
    exacts [h₀, h₁]
  obtain ⟨ρ, hρ, -⟩ := exists_coarsening (out := out) (inn := inn) (k := k) (ν := ν) (ν' := ν') rfl
    rfl
  rintro _ ⟨p, rfl⟩
  exact ⟨ρ p, congrArg (fun f => f p) hρ⟩

/-- Let `0 → W → V → T → 0` be an exact sequence of representations such that `T` is concentrated at
a sink `i`. There is a stable subspace of `V` whose dimension at `i` is one less than that of `W`,
and the same elsewhere, if and only if there is one of `W`. -/
theorem mem_range_flagMap_iff (hi : ∀ h, out h ≠ i) (ht : ∀ j ≠ i, t j = 0)
    (hν₀ : ν 0 i = t i + 1) (hν₁ : ν 1 i = w i - 1) (hν : ∀ j ≠ i, ν 0 j = 0 ∧ ν 1 j = w j)
    (hμ₀ : μ 0 i = 1) (hμ₁ : μ 1 i = w i - 1) (hμ : ∀ j ≠ i, μ 0 j = 0 ∧ μ 1 j = w j)
    (p : sequenceScheme out inn k t w) :
    flagMap out inn k (t + w) ![t, w] (imageMap out inn k t w p) ∈
      Set.range (flagMap out inn k (t + w) ν) ↔
        subMap out inn k t w p ∈ Set.range (flagMap out inn k w μ) := by
  constructor
  · rintro ⟨y, hy⟩
    let a := flagMap out inn k (t + w) ν
    let b := imageMap out inn k t w ≫ flagMap out inn k (t + w) ![t, w]
    obtain ⟨z, -, rfl⟩ := Scheme.Pullback.exists_preimage_pullback (f := a) (g := b) y p hy
    let g : Spec (.of ((pullback a b).residueField z)) ⟶ pullback a b :=
      (pullback a b).fromSpecResidueField z
    let s : Spec (.of ((pullback a b).residueField z)) := (default : PrimeSpectrum _)
    have hs : g s = z := (pullback a b).fromSpecResidueField_apply z s
    have h := isStableFlag_flagPoint (g ≫ pullback.fst a b)
    have := mem_range_flagMap_sub hi ht hν₀ hν₁ (fun j hj => (hν j hj).2) hμ₀ hμ₁ hμ
      ((universalSequence out inn k t w).pullback (g ≫ pullback.snd a b)) (V := flagPoint
        (g ≫ pullback.fst a b)) (by
          convert h using 1
          simp only [RepSequence.pullback_mid, ← imageMap_comp_flagMap, Category.assoc]
          exact congrArg _ pullback.condition.symm) s
    rw [← hs]
    exact this
  · rintro ⟨y, hy⟩
    have h (j : I) := (nonempty_flagScheme_iff out inn k w μ).1 ⟨y⟩ j
    have hμ' : ∑ r, μ r = w := funext fun j => by rw [← h j, Finset.sum_apply]
    obtain ⟨ρ, hρ, hρ'⟩ := exists_coarsening (out := out) (inn := inn) (k := k) (ν := ![t])
      (t := t) (by simp) hμ'
    obtain ⟨Q, e, e', q, h₁, h₂⟩ := exists_isPullback_subMap (t := t) (ν := ![t]) rfl hρ hρ'
      (𝟙 _)
    obtain ⟨z, hz⟩ : ∃ z, q z = p := by
      obtain ⟨z, -, hz⟩ := Scheme.Pullback.exists_preimage_pullback (f := flagMap out inn k w μ)
        (g := 𝟙 _ ≫ subMap out inn k t w) y p (by rw [hy]; simp)
      exact ⟨h₂.isoPullback.inv z, by rw [← hz, ← h₂.isoPullback_inv_snd]; rfl⟩
    have h₃ : flagMap out inn k (t + w) ![t, w] (imageMap out inn k t w p) =
        flagMap out inn k (t + w) (Fin.append ![t] μ) (e z) := by
      rw [← hz, ← hρ]
      exact congrArg (fun f => flagMap out inn k (t + w) ![t, w] (f z))
        ((Category.id_comp (imageMap out inn k t w) ▸ h₁.w).symm)
    have h₄ : (Fin.append ![t] μ : Fin 3 → I → ℕ) = Fin.append ![t, μ 0] ![μ 1] := by
      funext r
      fin_cases r <;> rfl
    rw [h₃]
    have h₅ := range_flagMap_append_subset (out := out) (inn := inn) (k := k) (ν := ![t, μ 0])
      (ν' := ![μ 1]) (d := t + w) (κ := ν) ?_ ?_ ?_
    · exact h₅ (h₄ ▸ ⟨e z, rfl⟩)
    · rw [← hμ', Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_one]
      exact add_assoc _ _ _
    · funext j
      obtain rfl | hj := eq_or_ne j i
      · simp [hν₀, hμ₀]
      · simp [hν j hj, hμ j hj, ht j hj]
    · funext j
      obtain rfl | hj := eq_or_ne j i
      · simp [hν₁, hμ₁]
      · simp [hν j hj, hμ j hj]

end ComparisonTheorems.GeometricCanonicalBasis
