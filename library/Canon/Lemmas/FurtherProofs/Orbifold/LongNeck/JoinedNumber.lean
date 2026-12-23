/-
The numbers of solutions of joined families over orbifolds.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.SignLaw
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.UniversalSign

/-!
# The numbers of solutions of joined families

Families of metrics and perturbations are given on both halves of a four-orbifold with a long neck.
If the neck is long, the numbers of solutions of the joined families are sums of products of the
numbers on the halves.  The signs of the products depend on the limits and on the orders of the
ends.

## Main result

* `FurtherProofs.Orbifold.LongNeck.JoinsEnds.exists_number_eq`
-/

open Filter Module
open FurtherProofs.InstantonKnot (Slab gluedSign productSign_mul_self)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold.LongNeck

open QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M]
  [BorelSpace M] [T2Space M] {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [FiniteDimensional ℝ E₁] [MeasurableSpace E₁] [BorelSpace E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} [I₁.Boundaryless] {L : Type*} [TopologicalSpace L]
  [OrbifoldSpace I₁ L] [MeasurableSpace L] [BorelSpace L] [T2Space L] {E₂ : Type*}
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂] [MeasurableSpace E₂]
  [BorelSpace E₂] {H₂ : Type*} [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂}
  [I₂.Boundaryless] {R : Type*} [TopologicalSpace R] [OrbifoldSpace I₂ R] [MeasurableSpace R]
  [BorelSpace R] [T2Space R] {T : MetricFrame I M 4} {T' : MetricFrame I₁ L 4}
  {T'' : MetricFrame I₂ R 4} {s : L → ℝ} {s' : R → ℝ} {r : ℝ} {F : QuaternionBundle T}
  {F' : QuaternionBundle T'} {F'' : QuaternionBundle T''} {E' : Type} [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {H' : Type*}
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {η κ κ' : Type} [Unique η]
  [Finite κ] [Finite κ'] [DecidableEq η] [DecidableEq κ] [DecidableEq κ']
  {K : η → SliceDatum J} {N : κ → SliceDatum J} {N' : κ' → SliceDatum J} {ε : κ → ℝ} {ε' : κ' → ℝ}
  {X : LongNeck T' s T'' s' T r} {W' : F'.Ends (Sum.elim K N) (Sum.elim (fun _ => 1) ε)}
  {W'' : F''.Ends (Sum.elim K N') (Sum.elim (fun _ => -1) ε')}
  {W : F.Ends (Sum.elim N N') (Sum.elim ε ε')} {Q : Perturbation F} {Q' : Perturbation F'}
  {Q'' : Perturbation F''} {r₀ : κ ⊕ κ' → ℕ} {r₁ : η ⊕ κ → ℕ} {r₂ : η ⊕ κ' → ℕ}
  {dK : ∀ k, (K k).CriticalClass → ZMod 2} {dN : ∀ k, (N k).CriticalClass → ZMod 2}
  {dN' : ∀ k, (N' k).CriticalClass → ZMod 2} {oK : ∀ k, (K k).Signs} {oN : ∀ k, (N k).Signs}
  {oN' : ∀ k, (N' k).Signs} {Λ' Λ'' : Type} [NormedAddCommGroup Λ'] [NormedSpace ℝ Λ']
  [FiniteDimensional ℝ Λ'] [NormedAddCommGroup Λ''] [NormedSpace ℝ Λ''] [FiniteDimensional ℝ Λ'']
  {P' : Family F' Λ'} {P'' : Family F'' Λ''}

/-- **The numbers of solutions of joined families** are sums of products, up to the signs which the
union law gives for the orders of the ends. -/
theorem JoinsEnds.exists_number_eq (hX : X.JoinsEnds F W' W'') (hW : X.HasOuterEnds W' W'' W)
    (S : Slab r) {ι : Type} {l : Filter ι} {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i) (hl : Tendsto a l atTop)
    {ρ₀ ρ₁ : ℝ} (hρ₀ : 0 < ρ₀) (hQ : ∀ x ∈ Q.support, ρ₀ ≤ W.time x) (hQl : Q.IsLocalOver W.time)
    (hQ₁ : ∀ k, (W.toEnd k).IsSliceTermAfter Q.toFun ρ₁) (hK : ∀ k, (K k).IsMorse)
    (hN : ∀ k, (N k).IsMorse) (hN' : ∀ k, (N' k).IsMorse)
    (hdK : ∀ k, (K k).cylinder.HasParity ((K k).family Unit) fun x =>
      dK k (x (.inl 0)) + dK k (x (.inr 0)))
    (hdN : ∀ k, (N k).cylinder.HasParity ((N k).family Unit) fun x =>
      dN k (x (.inl 0)) + dN k (x (.inr 0)))
    (hdN' : ∀ k, (N' k).cylinder.HasParity ((N' k).family Unit) fun x =>
      dN' k (x (.inl 0)) + dN' k (x (.inr 0)))
    {ν ν' : ℕ} (hL : HasIndexStep ν I₁ L) (hR : HasIndexStep ν' I₂ R)
    (hLW : ∀ U : Set L, IsClopenOnStrata I₁ U → U.Nonempty → ∃ y ∈ U, 0 < W'.time y)
    (hRW : ∀ U : Set R, IsClopenOnStrata I₂ U → U.Nonempty → ∃ y ∈ U, 0 < W''.time y)
    (hJ : ∀ a b, W'.CanBeJoined W'' a b)
    (σ : W.SignSystem Q r₀ (Sum.rec dN dN') (Sum.rec oN oN'))
    (σ' : W'.SignSystem Q' r₁ (Sum.rec dK dN) (Sum.rec oK oN))
    (σ'' : W''.SignSystem Q'' r₂ (Sum.rec dK dN') (Sum.rec oK oN')) (hP' : P'.IsOver W' Q')
    (hP'' : P''.IsOver W'' Q'') (h1' : ∀ m x, 0 < W'.time x → (P'.metric m).toFun x = 1)
    (h1'' : ∀ m x, 0 < W''.time x → (P''.metric m).toFun x = 1) {U' : Set Λ'} {U'' : Set Λ''}
    (hU' : P'.IsRegularOver W' (fun _ _ => ()) U' 0)
    (hU'' : P''.IsRegularOver W'' (fun _ _ => ()) U'' 0)
    {a' : (∀ k, (Sum.elim K N k).CriticalClass) → ZMod 2} (ha' : W'.HasParity P' a')
    {a'' : (∀ k, (Sum.elim K N' k).CriticalClass) → ZMod 2} (ha'' : W''.HasParity P'' a'')
    {q : (∀ k, (K k).CriticalClass) → (∀ k, (N k).CriticalClass) →
      (∀ k, (N' k).CriticalClass) → ZMod 2}
    (hq : IsUnionDegree ε ε' r₁ r₂ r₀ dK dN dN' a' a'' q) :
    ∃ χ : ι → ℤˣ, ∀ᶠ i in l, ∀ (P : Family F (Λ' × Λ'')) (hP : P.IsOver W Q),
      (∀ l' l'', (hX.lengthened S (ha i)).IsJoinedAt (hX.longerFrames hW S (ha i) P) (l', l'')
        P' l' P'' l'') →
      ∀ (x : ∀ k, (N k).CriticalClass) (y : ∀ k, (N' k).CriticalClass),
        σ.number hP (U' ×ˢ U'') (Sum.rec x y) = χ i * ∑ᶠ u : ∀ k, (K k).CriticalClass,
          (-1) ^ (q u x y).val *
            (σ'.number hP' U' (Sum.rec u x) * σ''.number hP'' U'' (Sum.rec u y)) := by
  have := OrbifoldSpace.sigmaCompactSpace_quotient I M
  have := OrbifoldSpace.sigmaCompactSpace_quotient I₁ L
  have := OrbifoldSpace.sigmaCompactSpace_quotient I₂ R
  have := Fintype.ofFinite κ
  have := Fintype.ofFinite κ'
  have (k : η) : ConnectedSpace (K k).Slice := (hK k).connectedSpace
  have (k : κ) : Finite (N k).CriticalClass := (hN k).finite
  have (k : κ') : Finite (N' k).CriticalClass := (hN' k).finite
  have hKN : ∀ k, (Sum.elim K N k).IsMorse := Sum.rec hK hN
  have hKN' : ∀ k, (Sum.elim K N' k).IsMorse := Sum.rec hK hN'
  have h0 : finrank ℝ Unit < ν :=
    finrank_zero_of_subsingleton.trans_lt (Nat.pos_of_dvd_of_pos hL.dvd (by norm_num))
  have h0' : finrank ℝ Unit < ν' :=
    finrank_zero_of_subsingleton.trans_lt (Nat.pos_of_dvd_of_pos hR.dvd (by norm_num))
  rcases l.eq_or_neBot with rfl | hl0
  · exact ⟨1, eventually_bot⟩
  obtain ⟨b, c, hc, s₁, s₁', P₀, r', Y, h, hP₀, hj, -⟩ := hX.exists_isStretching hW S ha hl hρ₀ hQ
    hQl hQ₁ hU'.isCylindrical hU''.isCylindrical h1' h1''
  have hb := hl.eventually_ge_atTop b
  have hl1 : (comap (Subtype.val : {i // b ≤ a i} → ι) l).NeBot :=
    hl0.comap_of_range_mem (hb.mono fun i hi => ⟨⟨i, hi⟩, rfl⟩)
  have hs (i : {i // b ≤ a i}) := (h.isGluedProblem i).forall_metric
    h.isCylindrical_left.isStraight h.isCylindrical_right.isStraight
  have hcyl (i : {i // b ≤ a i}) := hX.isCylindrical_longerFrames hW S (ha i) hc
    (hP₀ i).toIsCylindrical (hs i) (h.isAdapted i)
  have hW' := W'.isShift_late hc
  have hW'' := W''.isShift_late hc
  obtain ⟨χ, hχ, h2⟩ := h.exists_isGlued hcyl (fun k => (hK k).isRegular)
    (fun k => (hN k).isRegular) (fun k => (hN' k).isRegular) h.isCylindrical_left.isStraight
    h.isCylindrical_right.isStraight hs hdK hdN hdN' ((σ'.isCoherent hP').late hc)
    ((σ''.isCoherent hP'').late hc) (fun i => (σ.isCoherent_stretch (hP₀ i) _ _ _).late hc)
    (fun x z hz => ha' ((hW'.withLimits_eq x).subset hz))
    (fun x z hz => ha'' ((hW''.withLimits_eq x).subset hz)) hq
  have hU₁ := hU'.of_withLimits h.isCylindrical_left fun x => ⟨x, hW'.withLimits_eq x⟩
  have hU₂ := hU''.of_withLimits h.isCylindrical_right fun x => ⟨x, hW''.withLimits_eq x⟩
  have hLW' := hW'.exists_time_pos hLW
  have hRW' := hW''.exists_time_pos hRW
  have hJ' (a b) := (hJ a b).of_isShift hW' hW''
  have h3 := eventually_all.2 fun x : ∀ k, (N k).CriticalClass => eventually_all.2
    fun y : ∀ k, (N' k).CriticalClass => h.eventually_number_eq hK hN hN'
      (fun U hU => hLW' U (isClopenOnStrata hU)) (fun U hU => hRW' U (isClopenOnStrata hU)) hJ' hU₁
      hU₂ (h.hasPairLimits hK hN hN' hL hR hLW' hRW' h0 h0' hU₁ hU₂ hJ' (x := x) (y := y))
      (fun i => ((σ.isCoherent_stretch (hP₀ i) _ _ _).late hc).isInvariant)
      (fun x => hU₁.isCounted le_rfl hKN hL hLW' h0 (((σ'.isCoherent hP').late hc).isInvariant x))
      (fun x => hU₂.isCounted le_rfl hKN' hR hRW' h0'
        (((σ''.isCoherent hP'').late hc).isInvariant x))
      (χ := fun i u => χ i * (-1) ^ (q u x y).val) fun l₁ l₂ B B' hB hx hy => by
        obtain rfl : (fun k => ⟦B (.inr k)⟧) = x := funext hx
        obtain rfl : (fun k => ⟦B' (.inr k)⟧) = y := funext hy
        exact h2 l₁ l₂ B B' hB
  have h4 : IsUnit (gluedSign Λ' Λ'' Unit Unit) :=
    (IsUnit.mul (.of_mul_eq_one _ productSign_mul_self) (.of_mul_eq_one _ productSign_mul_self)).mul
      (isUnit_one.neg.pow _)
  refine ⟨fun i => h4.unit * if hi : b ≤ a i then ⟨χ ⟨i, hi⟩, _, hχ _, hχ _⟩ else 1, ?_⟩
  filter_upwards [eventually_comap.1 h3, hb] with i h5 hi P hP hPj x y
  have h7 := (h5 ⟨i, hi⟩ rfl x y).2.2
  have h8 (m) : P.CoincidesAt m (P₀ ⟨i, hi⟩) m := Family.CoincidesAt.of_stretch
    ((hPj m.1 m.2).coincidesAt (hX.joinsEnds_lengthened S (ha i)).isIdentification_left
      (hX.joinsEnds_lengthened S (ha i)).isIdentification_right (hj ⟨i, hi⟩ m.1 m.2))
  rw [number_late_stretch, Ends.card_neckSigns] at h7
  refine (σ.number_eq_of_coincidesAt hP (hP₀ ⟨i, hi⟩) (fun m => (h8 m).symm) _ _).trans
    (h7.trans ?_)
  rw [dif_pos hi, Nat.cast_one, mul_one, Units.val_mul, IsUnit.unit_spec, mul_assoc,
    ← smul_eq_mul (Units.val _), smul_finsum]
  refine congrArg _ (finsum_congr fun u => (mul_assoc _ _ _).trans
    (congrArg (fun n => χ _ * (_ * n)) ?_))
  exact congrArg₂ (· * ·) hW'.number_signs hW''.number_signs

end FurtherProofs.Orbifold.LongNeck
