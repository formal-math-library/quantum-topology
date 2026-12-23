/-
The number of solutions modulo automorphisms on long necks.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.NumberSum
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.OrbitGlue
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.OrbitPairs
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.OrbitParts
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.RestrictedAutomorphisms
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.CarriedOrbits
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.SymmetricSolutions

/-!
# Solutions modulo automorphisms on long necks

On a four-orbifold with one long neck the solutions modulo automorphisms of the bundle are the pairs
of solutions on the halves with the same limit on the neck, modulo automorphisms of the halves.

## Main result

* `FurtherProofs.Orbifold.LongNeck.IsStretching.eventually_orbitNumber_eq`
-/

open scoped Manifold ContDiff Quaternion Topology NNReal
open Set Manifold Filter MeasureTheory Module
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold.LongNeck

open QuaternionBundle

private theorem sum_one_eq_ncard {α : Type*} (S : Set α) [Fintype S] :
    ∑ _ : S, (1 : ℤ) = S.ncard := by
  rw [Finset.sum_const, Finset.card_univ, nsmul_one, ← Nat.card_coe_set_eq,
    Nat.card_eq_fintype_card]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [MeasurableSpace E₁] [BorelSpace E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} [I₁.Boundaryless] {L : Type*} [TopologicalSpace L]
  [OrbifoldSpace I₁ L] [MeasurableSpace L] [BorelSpace L] [T2Space L]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  [MeasurableSpace E₂] [BorelSpace E₂] {H₂ : Type*} [TopologicalSpace H₂]
  {I₂ : ModelWithCorners ℝ E₂ H₂} [I₂.Boundaryless] {R : Type*} [TopologicalSpace R]
  [OrbifoldSpace I₂ R] [MeasurableSpace R] [BorelSpace R] [T2Space R]
  {T' : MetricFrame I₁ L 4} {T'' : MetricFrame I₂ R 4} {F' : QuaternionBundle T'}
  {F'' : QuaternionBundle T''} {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {κ κ' : Type*} {K : SliceDatum J}
  {N : κ → SliceDatum J} {N' : κ' → SliceDatum J} {ε : κ → ℝ} {ε' : κ' → ℝ}
  {s : L → ℝ} {s' : R → ℝ} {ι : Type*} {l : Filter ι} {M : ι → Type*}
  [∀ i, TopologicalSpace (M i)] [∀ i, OrbifoldSpace I (M i)] [∀ i, MeasurableSpace (M i)]
  [∀ i, BorelSpace (M i)] [∀ i, SigmaCompactSpace (M i)] [∀ i, T2Space (M i)]
  {T : ∀ i, MetricFrame I (M i) 4} {F : ∀ i, QuaternionBundle (T i)} {r : ι → ℝ}
  {X : ∀ i, LongNeck T' s T'' s' (T i) (r i)} [Finite κ] [Finite κ'] [SigmaCompactSpace L]
  [SigmaCompactSpace R]
  {W' : F'.Ends (Sum.elim (fun _ : Fin 1 => K) N) (Sum.elim (fun _ => 1) ε)}
  {W'' : F''.Ends (Sum.elim (fun _ : Fin 1 => K) N') (Sum.elim (fun _ => -1) ε')}
  {W : ∀ i, (F i).Ends (Sum.elim N N') (Sum.elim ε ε')} {Q' : Family F' Unit}
  {Q'' : Family F'' Unit} {Q : ∀ i, Family (F i) (Unit × Unit)}
  {GK Z : Subgroup (K.Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])}
  {G : ∀ k, Subgroup ((N k).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])}
  {G' : ∀ k, Subgroup ((N' k).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])}

section Pairs

variable
  (h : IsStretching l X W' W'' W Q' Q'' Q (fun _ _ => ()) (fun _ _ => ()) fun _ _ _ => ((), ()))
  {x x₁ : ∀ k, (N k).CriticalClass} {y y₁ : ∀ k, (N' k).CriticalClass}
  {u u₁ : Fin 1 → K.CriticalClass} {p q : (Unit × (L → FormSpace)) × (Unit × (R → FormSpace))}
  (hp : IsRegularPair W' W'' (Q'.problem fun _ _ => ()) (Q''.problem fun _ _ => ()) univ univ x y u
    p)
  (hq : IsRegularPair W' W'' (Q'.problem fun _ _ => ()) (Q''.problem fun _ _ => ()) univ univ x₁ y₁
    u₁ q)
include h hp hq

omit [∀ i, SigmaCompactSpace (M i)] [Finite κ] [Finite κ'] [SigmaCompactSpace L]
  [SigmaCompactSpace R] in
/-- **Pairs which give equivalent solutions** are equivalent. -/
private theorem areSymmetric_of_isGluedFrom
    (hGK : K.bundle.innerAutomorphisms ≤ GK)
    (hinn' : F'.innerAutomorphisms ≤ W'.symmetries (Sum.rec (fun _ => GK) G))
    (hinn'' : F''.innerAutomorphisms ≤ W''.symmetries (Sum.rec (fun _ => GK) G'))
    {z w : ∀ i, (Unit × Unit) × (M i → FormSpace)}
    (hz : IsGluedFrom X (fun i => (Q i).problem fun _ _ => ((), ())) l p z)
    (hw : IsGluedFrom X (fun i => (Q i).problem fun _ _ => ((), ())) l q w)
    (hUK : ∀ i, ∀ U ∈ (W i).symmetries (Sum.rec G G'), ∀ t ∈ Ioo 0 (2 * r i),
      (fun y => U ((X i).left ((W'.endAt (.inl 0)).map (t, y)))) ∈ GK)
    {S : Set (L → FormSpace)} (hS : S.Finite) (hSp : ∀ C, F'.AreSymmetric
      (W'.symmetries (Sum.rec (fun _ => GK) G)) p.1.2 C → ∃ D ∈ S, F'.IsGaugeEquivalent D C)
    {S' : Set (R → FormSpace)} (hS' : S'.Finite) (hSp' : ∀ C, F''.AreSymmetric
      (W''.symmetries (Sum.rec (fun _ => GK) G')) p.2.2 C → ∃ D ∈ S', F''.IsGaugeEquivalent D C)
    (hzw : ∃ᶠ i in l, (F i).AreSymmetric ((W i).symmetries (Sum.rec G G')) (z i).2 (w i).2) :
    F'.AreSymmetric (W'.symmetries (Sum.rec (fun _ => GK) G)) p.1.2 q.1.2 ∧
      F''.AreSymmetric (W''.symmetries (Sum.rec (fun _ => GK) G')) p.2.2 q.2.2 := by
  have h1 (i : ι) (U) (hU : U ∈ (W i).symmetries (Sum.rec G G')) {c : M i → FormSpace}
      (hc : (F i).IsTurn (F i) U c) :=
    (h.joinsEnds i).exists_halves (GK := fun _ => GK) (h.hasOuterEnds i) hU hc (fun _ => hGK)
      fun k => ⟨r i, ⟨(X i).pos, by linarith [(X i).pos]⟩, by
        obtain rfl := Subsingleton.elim 0 k
        exact hUK i U hU _ ⟨(X i).pos, by linarith [(X i).pos]⟩⟩
  have hzc : ∀ᶠ i in l, (F i).IsConnection (z i).2 :=
    hz.exists_isTranslate.choose_spec.2.mono fun i hi => hi.2.isField.1
  obtain ⟨i₀, -⟩ := hzw.exists
  have hL i := (h.joinsEnds i).isIdentification_left
  have hR i := (h.joinsEnds i).isIdentification_right
  constructor
  · refine areSymmetric_of_frequently (A := fun i => (z i).2) (A₁ := fun i => (w i).2) hinn'
      h.tendsto hL hR hp.mem_left.1.isField hq.mem_left.1.isField hp.mem_right.1.isField.1
        hq.mem_right.1.isField.1 hS hSp (fun δ hδ => hzc.and (hz.eventually_isClose δ hδ))
          hw.eventually_isClose (X i₀).isNeckTime_left.contMDiff.continuous (hzw.mono ?_)
    rintro i ⟨U, hU, b, hb, h2⟩
    obtain ⟨⟨V, hV, c, hc, h3⟩, -⟩ := h1 i U hU hb
    exact ⟨U, b, hb, h2, V, hV, c, hc, fun x hx => h3 x (by linarith [(X i).pos])⟩
  · refine areSymmetric_of_frequently (X := fun i => (X i).swap) (A := fun i => (z i).2)
      (A₁ := fun i => (w i).2) hinn'' h.tendsto hR hL hp.mem_right.1.isField hq.mem_right.1.isField
        hp.mem_left.1.isField.1 hq.mem_left.1.isField.1 hS' hSp' (fun δ hδ => hzc.and ?_)
          (fun δ hδ => ?_) (X i₀).isNeckTime_right.contMDiff.continuous (hzw.mono ?_)
    · simpa only [swap_glue] using hz.eventually_isClose δ hδ
    · simpa only [swap_glue] using hw.eventually_isClose δ hδ
    rintro i ⟨U, hU, b, hb, h2⟩
    obtain ⟨-, V, hV, c, hc, h3⟩ := h1 i U hU hb
    exact ⟨U, b, hb, h2, V, hV, c, hc, fun x hx => h3 x (by linarith [(X i).pos])⟩

/-- **Solutions near equivalent pairs** are equivalent. -/
private theorem eventually_areSymmetric (hGK : K.IsUniformGroup GK) (hZ : K.IsStabilizer GK Z)
    (hQZ : Q''.LiftsStabilizers W'' (Sum.rec (fun _ => GK) G') (.inl 0) Z)
    (hG : ∀ k, (N k).IsUniformGroup (G k)) (hG' : ∀ k, (N' k).IsUniformGroup (G' k))
    (hinn : ∀ i, (F i).innerAutomorphisms ≤ (W i).symmetries (Sum.rec G G')) (hK : K.IsMorse)
    (hN : ∀ k, (N k).IsMorse) (hN' : ∀ k, (N' k).IsMorse)
    (hL : ∀ U : Set L, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W'.time y)
    (hR : ∀ U : Set R, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W''.time y)
    (hU : ∀ i, ((Q i).metric ((), ()), (Q i).term ((), ())) ∈
      (F i).commutingData ((W i).symmetries (Sum.rec G G')))
    (hpq : F'.AreSymmetric (W'.symmetries (Sum.rec (fun _ => GK) G)) p.1.2 q.1.2)
    (hpq' : F''.AreSymmetric (W''.symmetries (Sum.rec (fun _ => GK) G')) p.2.2 q.2.2)
    {l' : Filter ι} (hl' : l' ≤ l) {w : ∀ i, (Unit × Unit) × (M i → FormSpace)}
    (hw : ∀ᶠ i in l', ((Q i).problem fun _ _ => ((), ())).IsSolution (w i))
    (hwp : ∀ δ : ℝ≥0, 0 < δ → ∀ᶠ i in l', ∃ g ∈ (F i).gaugeGroup,
      (T i).IsClose univ ((F i).gaugeTransform g (w i).2) ((X i).glue p.1.2 p.2.2) δ)
    {z : ∀ i, (Unit × Unit) × (M i → FormSpace)} (hzf : ∀ᶠ i in l, (F i).theory.IsField (z i).2)
    {ρ : ℝ≥0} (hρ : 0 < ρ) (hz : ∀ᶠ i in l, ∀ y, ((Q i).problem fun _ _ => ((), ())).IsSolution y →
      ‖y.1 - (q.1.1, q.2.1)‖ ≤ ρ → (∃ u ∈ (F i).gaugeGroup,
        (T i).IsClose univ ((F i).gaugeTransform u y.2) ((X i).glue q.1.2 q.2.2) ρ) →
          y.1 = (z i).1 ∧ (F i).IsGaugeEquivalent y.2 (z i).2) :
    ∀ᶠ i in l', (F i).AreSymmetric ((W i).symmetries (Sum.rec G G')) (w i).2 (z i).2 := by
  obtain ⟨-, B, B', hBB, hB, -⟩ :=
    exists_limits_of_isRegularPair h (fun _ => hK) hN hN' hL hR hp
  obtain ⟨-, B₁, B₁', hBB₁, hB₁, -⟩ :=
    exists_limits_of_isRegularPair h (fun _ => hK) hN hN' hL hR hq
  have := hK.connectedSpace
  have (k : κ) := (hN k).connectedSpace
  have (k : κ') := (hN' k).connectedSpace
  have hgap (k) : ∃ C, (Sum.elim (fun _ : Fin 1 => K) N k).bundle.HasGap (B k).1 C := by
    rcases k with k | k
    · exact hK.isRegular.exists_hasGap (B (.inl k)).2
    · exact (hN k).isRegular.exists_hasGap (B (.inr k)).2
  have hgap' (k) : ∃ C, (Sum.elim (fun _ : Fin 1 => K) N' k).bundle.HasGap (B' k).1 C := by
    rcases k with k | k
    · exact hK.isRegular.exists_hasGap (B' (.inl k)).2
    · exact (hN' k).isRegular.exists_hasGap (B' (.inr k)).2
  obtain ⟨C₁, hC₁⟩ := hK.isRegular.exists_hasGap (B₁ (.inl 0)).2
  have hρ' : 0 < ρ / 2 := half_pos hρ
  filter_upwards [hw, hwp _ hρ', hz.filter_mono hl', hzf.filter_mono hl',
    (eventually_exists_isClose_of_areSymmetric h.tendsto h.joinsEnds h.hasOuterEnds hGK hZ hG hG'
      hp.mem_left.1.isField.1 hp.mem_right.1.isField.1 hB.1 hB.2 (congrArg Subtype.val (hBB 0))
        hB₁.1 hB₁.2 (congrArg Subtype.val (hBB₁ 0)) (fun k => ⟨(B k).2, hgap k⟩) hgap' hC₁ hpq hpq'
          (hQZ ⟨hp.mem_right.1, hp.mem_right.2.1⟩ hp.isRegular_right) hρ').filter_mono hl']
    with i h1 ⟨g, hg, h2⟩ h3 hzi ⟨U, hU', c, hc, h4⟩
  have h5 : (F i).AreSymmetric ((W i).symmetries (Sum.rec G G')) (w i).2 (hc.carry (w i).2) :=
    ⟨U, hU', c, hc, rfl⟩
  have h6 := (h5.isSolution (c := fun _ => ((), ())) (fun _ => hU i) h1).1
  have hglue : (F i).IsConnection ((X i).glue p.1.2 p.2.2) := (X i).isConnection_glue
    (h.joinsEnds i).isIdentification_left (h.joinsEnds i).isIdentification_right
    hp.mem_left.1.isField.1 hp.mem_right.1.isField.1
  have hglue' : (F i).IsConnection ((X i).glue q.1.2 q.2.2) := (X i).isConnection_glue
    (h.joinsEnds i).isIdentification_left (h.joinsEnds i).isIdentification_right
    hq.mem_left.1.isField.1 hq.mem_right.1.isField.1
  obtain ⟨g₁, hg₁, h7⟩ : (F i).IsGaugeEquivalent (hc.carry (w i).2)
      (hc.carry ((F i).gaugeTransform g (w i).2)) := hc.isGaugeEquivalent_carry.2 ⟨g, hg, rfl⟩
  have h8 := exists_isClose_trans h6.isField.1 (hc.isConnection_carry.2 hglue) hglue'
    ⟨g₁, hg₁, by
      rw [h7]
      exact h2.of_norm_eq fun x => hc.norm_carry_sub _ _ x⟩ h4
  rw [← ENNReal.coe_add, add_halves] at h8
  have h9 := (h3 _ h6 (by simp) h8).2
  exact h5.trans (areSymmetric_of_isGaugeEquivalent (hinn i) h6.isField hzi h9)

end Pairs

/-- **The number of solutions modulo automorphisms on a long neck** is the number of pairs of
solutions on the halves, modulo automorphisms, which have the same limit on the neck. -/
theorem IsStretching.eventually_orbitNumber_eq
    (h : IsStretching l X W' W'' W Q' Q'' Q (fun _ _ => ()) (fun _ _ => ()) fun _ _ _ => ((), ()))
    (hK : K.IsMorse) (hN : ∀ k, (N k).IsMorse) (hN' : ∀ k, (N' k).IsMorse)
    (hL : ∀ U : Set L, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W'.time y)
    (hR : ∀ U : Set R, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W''.time y)
    (hGK : K.IsUniformGroup GK) (hZ : K.IsStabilizer GK Z)
    (hQZ : Q''.LiftsStabilizers W'' (Sum.rec (fun _ => GK) G') (.inl 0) Z)
    (hG : ∀ k, (N k).IsUniformGroup (G k)) (hG' : ∀ k, (N' k).IsUniformGroup (G' k))
    (hQ' : Q'.IsRegularOver W' (fun _ _ => ()) univ 0)
    (hQ'' : Q''.IsRegularOver W'' (fun _ _ => ()) univ 0)
    (hU' : (Q'.metric (), Q'.term ()) ∈
      F'.commutingData (W'.symmetries (Sum.rec (fun _ => GK) G)))
    (hU'' : (Q''.metric (), Q''.term ()) ∈
      F''.commutingData (W''.symmetries (Sum.rec (fun _ => GK) G')))
    (hU : ∀ i, ((Q i).metric ((), ()), (Q i).term ((), ())) ∈
      (F i).commutingData ((W i).symmetries (Sum.rec G G')))
    (hUK : ∀ i, ∀ U ∈ (W i).symmetries (Sum.rec G G'), ∀ t ∈ Ioo 0 (2 * r i),
      (fun y => U ((X i).left ((W'.endAt (.inl 0)).map (t, y)))) ∈ GK)
    (hlim : ∀ x y, HasPairLimits l X W' W'' W (Q'.problem fun _ _ => ())
      (Q''.problem fun _ _ => ()) (fun i => (Q i).problem fun _ _ => ((), ())) univ x y)
    (hf' : ∀ x, (Q'.problem fun _ _ => ()).IsCounted {z | z.2 ∈ W'.withLimits x} 1)
    (hf'' : ∀ x, (Q''.problem fun _ _ => ()).IsCounted {z | z.2 ∈ W''.withLimits x} 1) :
    ∀ᶠ i in l, ∀ (a : ∀ k, (N k).Orbit (G k)) (b : ∀ k, (N' k).Orbit (G' k)),
      (F i).orbitNumber ((W i).symmetries (Sum.rec G G')) ((Q i).problem fun _ _ => ((), ()))
          {z | z.2 ∈ (W i).withOrbits (Sum.rec G G') (Sum.rec a b)} 1 =
        ((orbitPairs W' W'' Q' Q'' GK G G' a b).ncard : ℤ) := by
  have := hK.finite
  have (k : κ) := (hN k).finite
  have (k : κ') := (hN' k).finite
  have : ∀ k, Finite (Sum.elim (fun _ : Fin 1 => K) N k).CriticalClass :=
    Sum.rec (fun _ => hK.finite) fun k => (hN k).finite
  have : ∀ k, Finite (Sum.elim (fun _ : Fin 1 => K) N' k).CriticalClass :=
    Sum.rec (fun _ => hK.finite) fun k => (hN' k).finite
  have (k : κ) : Finite ((N k).Orbit (G k)) := Quot.finite _
  have (k : κ') : Finite ((N' k).Orbit (G' k)) := Quot.finite _
  have hinn' : F'.innerAutomorphisms ≤ W'.symmetries (Sum.rec (fun _ => GK) G) :=
    innerAutomorphisms_le_symmetries (Sum.rec (fun _ => hGK.innerAutomorphisms_le) fun k =>
      (hG k).innerAutomorphisms_le)
  have hinn'' : F''.innerAutomorphisms ≤ W''.symmetries (Sum.rec (fun _ => GK) G') :=
    innerAutomorphisms_le_symmetries (Sum.rec (fun _ => hGK.innerAutomorphisms_le) fun k =>
      (hG' k).innerAutomorphisms_le)
  have hinn (i : ι) : (F i).innerAutomorphisms ≤ (W i).symmetries (Sum.rec G G') :=
    innerAutomorphisms_le_symmetries (Sum.rec (fun k => (hG k).innerAutomorphisms_le) fun k =>
      (hG' k).innerAutomorphisms_le)
  obtain ⟨S, hS, hSF, hSf⟩ := Ends.exists_finite_of_isCounted (W := W') (P := Q')
    (c := fun _ => ()) (G := Sum.rec (fun _ => GK) G) (Sum.rec (fun _ => hGK) hG)
    (fun _ => hU') hf'
  obtain ⟨S', hS', hSF', hSf'⟩ := Ends.exists_finite_of_isCounted (W := W'') (P := Q'')
    (c := fun _ => ()) (G := Sum.rec (fun _ => GK) G') (Sum.rec (fun _ => hGK) hG')
    (fun _ => hU'') hf''
  refine eventually_all.2 fun a => eventually_all.2 fun b => ?_
  have hfin : (orbitPairs W' W'' Q' Q'' GK G G' a b).Finite := by
    refine ((hS.image (Quot.mk _)).prod (hS'.image (Quot.mk _))).subset ?_
    rintro _ ⟨x, y, u, A, B, -, -, hp, rfl⟩
    obtain ⟨⟨D, hD, hDA⟩, -⟩ := hSf _ () A hp.mem_left.2.1 hp.mem_left.1 hp.isRegular_left
    obtain ⟨⟨D', hD', hDB⟩, -⟩ := hSf' _ () B hp.mem_right.2.1 hp.mem_right.1 hp.isRegular_right
    exact ⟨⟨D, hD, Quot.sound (areSymmetric_of_isGaugeEquivalent hinn' (hSF D hD)
      hp.mem_left.1.isField hDA)⟩, D', hD', Quot.sound (areSymmetric_of_isGaugeEquivalent hinn''
        (hSF' D' hD') hp.mem_right.1.isField hDB)⟩
  have := hfin.fintype
  choose x y u A B hx hy hp hpAB using fun j : orbitPairs W' W'' Q' Q'' GK G G' a b => j.2
  choose z hz hzs ρ hρ hzu using fun j => exists_solutions h (fun _ => hK) hN hN' hL hR (hp j)
    isOpen_univ isOpen_univ
  have hsym {i : ι} {w w' : (Unit × Unit) × (M i → FormSpace)}
      (hw : ((Q i).problem fun _ _ => ((), ())).IsSolution w)
      (hw' : ((Q i).problem fun _ _ => ((), ())).IsSolution w') :=
    isGaugeEquivalent_coarsen_iff (hinn i) hw.isField hw'.isField
  have hcount := Problem.eventually_count_eq_sum (l := l) (P := fun i =>
    ((Q i).problem fun _ _ => ((), ())).coarsen ((F i).AreSymmetric ((W i).symmetries
      (Sum.rec G G')))) (K := fun i => {z | z.2 ∈ (W i).withOrbits (Sum.rec G G') (Sum.rec a b)})
    (σ := fun _ => 1) (z := z) (.of_forall fun i => ?_)
    (fun j => (hzs j).mono fun i hi => ?_) (fun j k hjk => Subtype.ext ?_) ?_
  · filter_upwards [hcount] with i hi
    exact hi.trans (sum_one_eq_ncard _)
  · rintro ⟨⟨⟨⟩, ⟨⟩⟩, A₁⟩ hw ⟨⟨⟨⟩, ⟨⟩⟩, A₂⟩ hw' - hww hr
    have h1 : ((Q i).problem fun _ _ => ((), ())).IsSolution (((), ()), A₁) :=
      ⟨hw.1.1, hw.1.2, hw.1.3⟩
    have h2 : (F i).AreSymmetric ((W i).symmetries (Sum.rec G G')) A₁ A₂ :=
      (isGaugeEquivalent_coarsen_iff (hinn i) hw.1.1 hw'.1.1).1 hww
    exact ⟨(h2.isSolution (c := fun _ => ((), ())) (fun _ => hU i) h1).2.2 hr, rfl⟩
  · exact ⟨⟨⟨hi.1.1.1, hi.1.1.2, hi.1.1.3⟩, Sum.rec (x j) (y j), Sum.rec (hx j) (hy j),
      hi.1.2.1⟩, hi.2⟩
  · obtain ⟨h1, h2⟩ := areSymmetric_of_isGluedFrom h (hp j) (hp k) hGK.innerAutomorphisms_le hinn'
      hinn'' (hz j) (hz k) hUK hS
      (hSf _ () (A j) (hp j).mem_left.2.1 (hp j).mem_left.1 (hp j).isRegular_left).2 hS'
      (hSf' _ () (B j) (hp j).mem_right.2.1 (hp j).mem_right.1 (hp j).isRegular_right).2
      ((hjk.and_eventually ((hzs j).and (hzs k))).mono fun i hi =>
        (isGaugeEquivalent_coarsen_iff (hinn i) hi.2.1.1.1.isField hi.2.2.1.1.isField).1 hi.1.2)
    exact (hpAB j).trans ((Prod.ext (Quot.sound h1) (Quot.sound h2)).trans (hpAB k).symm)
  · refine (eventually_forall_of_ultrafilter (Y := fun i => (Unit × Unit) × (M i → FormSpace))
      (p := fun i w => ((Q i).problem fun _ _ => ((), ())).IsSolution w ∧
        w.2 ∈ (W i).withOrbits (Sum.rec G G') (Sum.rec a b) ∧
          ((Q i).problem fun _ _ => ((), ())).IsRegular w)
      (q := fun i w => ∃ j, (F i).AreSymmetric ((W i).symmetries (Sum.rec G G')) (z j i).2 w.2)
      fun l' w hl' hw => ?_).mono fun i hi w hw hr => ?_
    · have : ∀ k, Finite (Sum.elim N N' k).CriticalClass :=
        Sum.rec (fun k => (hN k).finite) fun k => (hN' k).finite
      obtain ⟨v, hv⟩ := Ultrafilter.eventually_exists_iff.1
        (hw.mono fun i hi => (hi.2.1 : ∃ v, _))
      obtain ⟨i₀, hvo, -⟩ := hv.exists
      have hv' : (Sum.rec (fun k => v (.inl k)) fun k => v (.inr k) :
          ∀ k, (Sum.elim N N' k).CriticalClass) = v := funext (Sum.rec (fun _ => rfl) fun _ => rfl)
      obtain ⟨u', p, hp', -, hc⟩ := exists_isRegularPair hQ' hQ'' (x := fun k => v (.inl k))
        (y := fun k => v (.inr k)) (by simpa using hlim _ _) hl' (w := w)
        ((hw.and hv).mono fun i hi => ⟨⟨hi.1.1, hv' ▸ hi.2.2, by simp⟩, 0, le_rfl,
          hi.1.2.2.hasDimension⟩)
      let j : orbitPairs W' W'' Q' Q'' GK G G' a b := ⟨(Quot.mk _ p.1.2, Quot.mk _ p.2.2),
        fun k => v (.inl k), fun k => v (.inr k), u', p.1.2, p.2.2, fun k => hvo (.inl k),
          fun k => hvo (.inr k), hp', rfl⟩
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (hpAB j)
      refine ((eventually_areSymmetric h hp' (hp j) hGK hZ hQZ hG hG' hinn hK hN hN' hL hR hU
        ((equivalence_areSymmetric.quot_mk_eq_iff _ _).1 h1)
          ((equivalence_areSymmetric.quot_mk_eq_iff _ _).1 h2) hl' (hw.mono fun i hi => hi.1) hc
            ((hzs j).mono fun i hi => hi.1.1.isField) (hρ j) (hzu j)).mono fun i hi =>
              ⟨j, hi.symm⟩).frequently
    · obtain ⟨j, hj⟩ := hi w ⟨⟨hw.1.1, hw.1.2, hw.1.3⟩, hw.2, hr⟩
      exact ⟨j, Subsingleton.elim _ _, .rel _ _ (.inr hj)⟩

end FurtherProofs.Orbifold.LongNeck
