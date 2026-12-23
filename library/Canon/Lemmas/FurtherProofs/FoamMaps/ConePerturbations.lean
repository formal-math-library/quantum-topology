/-
Good perturbations on cobordisms which are cones near some points.
-/
import Canon.Lemmas.FurtherProofs.FoamMaps.FoamCobordism
import Canon.Lemmas.FurtherProofs.Orbifold.Official.RegularSlice
import Canon.Lemmas.FurtherProofs.Orbifold.Official.SameEnds
import Canon.Lemmas.FurtherProofs.Orbifold.Official.SignChart
import Canon.Lemmas.FurtherProofs.Orbifold.Official.TwinDatum
import Canon.Lemmas.FurtherProofs.Orbifold.OpenPart
import Canon.Lemmas.FurtherProofs.Orbifold.Puncture.Existence
import Canon.Lemmas.FurtherProofs.Orbifold.Puncture.RegularWindows
import Canon.Lemmas.FurtherProofs.Orbifold.Slight.Bifold
import Canon.Lemmas.FurtherProofs.Webs.GoodCobordism
import Canon.Lemmas.FurtherProofs.Webs.MarkedBundles
import Canon.Lemmas.FurtherProofs.Webs.OfficialFamily

/-!
# Good perturbations on cobordisms with cones

Near finitely many points the orbifold of a cobordism may be a cone.  Without these points it has
further ends, on which the moduli spaces are regular.  So perturbations on the old ends make all
moduli spaces of dimension at most one regular, and they may begin as late as one likes.  This needs
that the connections on one of the ends are irreducible.

## Main result

* `InstantonWeb.CylinderCobordism.exists_isGoodUpTo_of_isConeAt`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set FurtherProofs.Orbifold FurtherProofs.Orbifold.Official
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace InstantonWeb.CylinderCobordism

attribute [local instance] borel

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] [ConnectedSpace M] {S U w S' U' w' : Set M}
  {a : FloerData (𝓡 3) S U w} {b : FloerData (𝓡 3) S' U' w'} {S₄ U₄ w₄ : Set (ℝ × M)}
  {X : CylinderCobordism a.metric a.perturbation b.metric b.perturbation S₄ U₄ w₄}
  {ha : ∀ i, Convex ℝ (a.atlas.domain i)} {hb : ∀ i, Convex ℝ (b.atlas.domain i)}
  {hX : ∀ i, Convex ℝ (X.atlas.domain i)}

local instance : BorelSpace M := ⟨rfl⟩

section Window

variable {α : MarkedConnection a.atlas U w} {β : MarkedConnection b.atlas U' w'}
  {c : MarkedConnection X.atlas U₄ w₄}
  {hα : X.left.IsAsymptotic c α (Iic (-1))} {hβ : X.right.IsAsymptotic c β (Ici 2)}
  {T R : SliceTerm (markedSlice a.metric a.isOriented ha α).quaternions}
  {T' R' : SliceTerm (markedSlice b.metric b.isOriented hb β).quaternions} {δ : ℝ}
  {m : (X.bifoldEnds ha hb hα hβ).Model X.isOriented hX (X.sliceTerm ha hb T T') δ}

/-- The points off the ends. -/
private theorem time_nonpos {x : ℝ × M} (hx : x.1 ∈ Icc (-δ) (1 + δ)) : m.ends.time x ≤ 0 := by
  by_contra! h
  obtain ⟨e, p, hp, hpx⟩ := m.ends.isEndSystem.exists_map_eq h
  have hp' := ((m.ends.endAt e).mem_source_map p).1 hp
  have h1 := (m.map_eq e p hp').symm.trans hpx
  rcases e with e | e
  · have h2 : p.1 + -1 * (0 + δ) = x.1 := congrArg Prod.fst h1
    have h3 : 0 < -1 * p.1 := hp'
    linarith [hx.1]
  · have h2 : p.1 + 1 * (1 + δ) = x.1 := congrArg Prod.fst h1
    have h3 : 0 < 1 * p.1 := hp'
    linarith [hx.2]

/-- **The equation of instantons** has a window on the ends. -/
private theorem hasWindow (hδ : 0 ≤ δ)
    (hT : IsTermOf a.metric a.isOriented ha a.perturbation α.spin α.isConnection T)
    (hT' : IsTermOf b.metric b.isOriented hb b.perturbation β.spin β.isConnection T')
    (hR : IsTermOf a.metric a.isOriented ha X.leftEnd.auxiliary α.spin α.isConnection R)
    (hR' : IsTermOf b.metric b.isOriented hb X.rightEnd.auxiliary β.spin β.isConnection R')
    {φ ψ : ℝ → ℝ} (hl : ∀ t, X.leftEnd.cutoff (t + δ) = φ t ∧
      X.leftEnd.bump (t + δ) = ψ t)
    (hr : ∀ t, X.rightEnd.cutoff (t + δ) = φ t ∧ X.rightEnd.bump (t + δ) = ψ t)
    {Q : Family m.bundle Unit} (hQ : Q.metric () = 1)
    (hQt : m.IsTermOf (Q.term ()) (X.endTerm ha hb α β)) :
    m.ends.HasWindow φ ψ (X.sliceTerm ha hb R R') Q := by
  refine ⟨hQ, fun {A x} hA hx => ?_, fun {A e t} y hA ht => ?_⟩
  · obtain ⟨B, hB, rfl⟩ := m.exists_read_sub_eq hA
    exact (hQt B hB).1 x hx
  · obtain ⟨B, hB, rfl⟩ := m.exists_read_sub_eq hA
    refine ((hQt B hB).2 e (t, y) ht).trans (congrArg liftForm ?_)
    have ht' : (Sum.elim (fun _ => 0) fun _ => 1 : _ → ℝ) e <
        (Sum.elim (fun _ => -1) fun _ => 1 : _ → ℝ) e * (X.bifoldEnds ha hb hα hβ).time δ e t := by
      rw [BifoldEnds.sign_mul_time]
      linarith
    have hC := (((X.bifoldEnds ha hb hα hβ).isPiece e).isConnection_slicePart
      ((X.bifoldEnds ha hb hα hβ).isPullBack e) ht' hB).2
    rw [m.slice_read_sub hB e ht]
    rcases e with e | e
    · have h1 : -(X.bifoldEnds ha hb hα hβ).time δ (.inl e) t = -1 * t + δ := by
        show -(t + -1 * (0 + δ)) = _
        ring
      show toForm a.metric ha (X.leftEnd.cutoff (-_) • _ +
        X.leftEnd.bump (-_) • _) y = _
      rw [h1, (hl _).1, (hl _).2, toForm_add, toForm_smul, toForm_smul, ← hT _ hC, ← hR _ hC]
      rfl
    · have h1 : (X.bifoldEnds ha hb hα hβ).time δ (.inr e) t - 1 = 1 * t + δ := by
        show t + 1 * (1 + δ) - 1 = _
        ring
      show toForm b.metric hb (X.rightEnd.cutoff (_ - 1) • _ +
        X.rightEnd.bump (_ - 1) • _) y = _
      rw [h1, (hr _).1, (hr _).2, toForm_add, toForm_smul, toForm_smul, ← hT' _ hC, ← hR' _ hC]
      rfl

end Window

section Regular

open FurtherProofs.Orbifold.OrbifoldSpace FurtherProofs.Orbifold.RegularPart TopologicalSpace
open InstantonFloer.Closed (OrientedFrame)

/-- Sums over lists as sums over finitely supported functions. -/
private theorem sum_single {α : Type*} (π : List (ℝ × α)) (f : α → ℝ) :
    ((π.map fun t => Finsupp.single t.2 t.1).sum).sum (fun d r => r * f d) =
      (π.map fun t => t.1 * f t.2).sum := by
  induction π with
  | nil => exact Finsupp.sum_zero_index
  | cons t π ih =>
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons,
      Finsupp.sum_add_index' (fun _ => zero_mul _) fun _ _ _ => add_mul _ _ _, ih,
      Finsupp.sum_single_index (zero_mul _)]

/-- Sums over finitely supported functions as sums over lists. -/
private theorem sum_toList {α β : Type*} (c : α →₀ ℝ) (g : α → β) (f : β → ℝ) :
    1 / 4 * ((c.support.toList.map fun d => (4 * c d, g d)).map fun t => t.1 * f t.2).sum =
      c.sum fun d r => r * f (g d) := by
  rw [List.map_map, Finset.sum_map_toList, Finset.mul_sum]
  exact Finset.sum_congr rfl fun d _ => by simp [← mul_assoc]

variable {s : Set (MarkedConnection a.atlas U w)} {s' : Set (MarkedConnection b.atlas U' w')}
  {S : ∀ α, SliceTerm (markedSlice a.metric a.isOriented ha α).quaternions}
  {S' : ∀ β, SliceTerm (markedSlice b.metric b.isOriented hb β).quaternions}
  {O : Opens (RegularPart (𝓡 3) (Bifold a.atlas))} {o : Manifold.Orientation (𝓡 3) O}
  {e : OrientedFrame o} {R : Set (Bifold a.atlas)}

variable {ι : Type} [Finite ι] {q : ι → Bifold X.atlas} (hq : q.Injective)
  (hqt : ∀ i, (q i : ℝ × M).1 ∈ Icc 0 1)
  (hM : ∀ y : Over X.atlas, (proj y : Bifold X.atlas) ∉ range q →
    HasOrderAt 𝓘(ℝ, Coord 4) (X := Bifold X.atlas) 4 y)
  (hI : ∀ x : Bifold X.atlas, x ∉ range q → ¬IsClopenOnStrata 𝓘(ℝ, Coord 4) {x})
  {N₀ : SliceDatum (𝓡 3)} (h0 : N₀.term = 0) (hN₀ : N₀.IsRegularModTwo)
  {k : ι → OpenPartialHomeomorph (ℝ × N₀.Slice) (Bifold X.atlas)} {r : ι → ℝ}
  (hk : ∀ {P : BifoldBundle X.atlas} {B : FrameOneForm X.atlas} (hB : P.IsConnection B)
    {T : MetricFrame 𝓘(ℝ, Coord 4) (Bifold X.atlas) 4} {G : QuaternionBundle T}
    {u : Bifold X.atlas → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {C : Bifold X.atlas → Matrix (Fin 4) (Fin 4) ℝ},
    T.IsIsometry (metricFrame X.metric X.isOriented hX) (.refl (Bifold X.atlas)) →
      G.IsBundleMap (quaternionBundle X.metric X.isOriented hX hB) (.refl (Bifold X.atlas)) u C 0 →
        ∀ i, G.IsConeAt N₀ (q i) (k i) (r i))
include hq hqt hM hI h0 hN₀ hk

/-- **Regular perturbations** on all marked bundles over a cobordism which is a cone near the points
`q i`, whose ends belong to `s` and `s'`. -/
private theorem exists_isRegularTo (hs : s.Finite) (hs' : s'.Finite)
    (hN : ∀ α, ((markedSlice a.metric a.isOriented ha α).datum (S α)).IsRegularModTwo)
    (hN' : ∀ β, ((markedSlice b.metric b.isOriented hb β).datum (S' β)).IsRegularModTwo)
    (hRU : ∀ z ∈ {y : O | y.1.1 ∈ R}, ((toRegular a.atlas).symm z.1 : M) ∈ U \ w) (hO : IsFull O)
    (hx : ∃ x, ∀ y : O, y.1.1 ≠ x) (hR : IsOpen R) (hR' : IsPreconnected R) (hR0 : R.Nonempty)
    (hV : ∀ α ∈ s, let F := quaternionBundle a.metric a.isOriented ha α.isConnection
      (∀ f, F.IsConnection f → F.IsIrreducibleOver R f) ∧
        ∃ (V : F.Trivialization e) (χ : (ℝ → O) → ℝ), IsSign {y : O | y.1.1 ∈ R} χ ∧
          ∀ (D : TwinData {y : O | y.1.1 ∈ R}) f, F.IsConnection f →
            (D.datum a.metric a.isOriented ha hRU).eval α.spin
              (α.form + ofForm a.metric ha α.bundle f) = D.eval e χ (V.connection f))
    (t₀ : ℝ) :
    ∃ t₁ ≥ t₀, ∃ (φ ψ : ℝ → ℝ) (π : Perturbation a.atlas U w), ContDiff ℝ ∞ φ ∧ ContDiff ℝ ∞ ψ ∧
      (∀ t ≤ t₁, φ t = 0 ∧ ψ t = 0) ∧ (∀ t, t₁ + 1 / 2 ≤ t → φ t = 1 ∧ ψ t = 0) ∧
        ∀ α ∈ s, ∀ β ∈ s',
        ∀ {c : MarkedConnection X.atlas U₄ w₄} (hα : X.left.IsAsymptotic c α (Iic (-1)))
          (hβ : X.right.IsAsymptotic c β (Ici 2)),
          ∃ m : (X.bifoldEnds ha hb hα hβ).Model X.isOriented hX (X.sliceTerm ha hb (S α) (S' β)) 1,
            ∀ R R' (Q : Family m.bundle Unit),
              (∀ f, (markedSlice a.metric a.isOriented ha α).quaternions.IsConnection f →
                R.function f = 1 / 4 * π.eval α.spin
                  (α.form + ofForm a.metric ha α.bundle f)) →
              (∀ f, (markedSlice b.metric b.isOriented hb β).quaternions.IsConnection f →
                R'.function f = 0) → m.ends.HasWindow φ ψ (X.sliceTerm ha hb R R') Q →
                  ∀ x, (Q.problem fun _ _ => ()).IsRegularTo {z | z.2 ∈ m.ends.withLimits x} 1 := by
  have := hs.to_subtype
  have := hs'.to_subtype
  let Γ (p : s × s') := {c : MarkedConnection X.atlas U₄ w₄ //
    X.left.IsAsymptotic c p.1.1 (Iic (-1)) ∧ X.right.IsAsymptotic c p.2.1 (Ici 2)}
  rcases isEmpty_or_nonempty (Σ p, Γ p) with h | ⟨⟨p₀, γ₀⟩⟩
  · refine ⟨t₀, le_rfl, fun t => Real.smoothTransition (2 * (t - t₀)), 0, [],
      Real.smoothTransition.contDiff.comp (by fun_prop), contDiff_const, fun t ht =>
        ⟨Real.smoothTransition.zero_of_nonpos (by linarith), rfl⟩, fun t ht =>
          ⟨Real.smoothTransition.one_of_one_le (by linarith), rfl⟩, fun α hα β hβ c h₁ h₂ =>
            h.elim ⟨(⟨α, hα⟩, ⟨β, hβ⟩), ⟨c, h₁, h₂⟩⟩⟩
  choose m hm using fun (p : s × s') (γ : Γ p) => BifoldEnds.exists_isStandard
    (D := X.bifoldEnds ha hb γ.2.1 γ.2.2) (ho := X.isOriented) (hA := hX)
    (S := X.sliceTerm ha hb (S p.1.1) (S' p.2.1)) γ.1.isConnection one_pos
  have hm' (p) (γ γ' : Γ p) := (hm p γ').isRelative one_pos (hm p γ)
  let O' : Opens (Bifold X.atlas) := ⟨(range q)ᶜ, (finite_range q).isClosed.isOpen_compl⟩
  have hO' (x) : x ∈ O' ↔ ∀ i, x ≠ q i := by
    simp [O', eq_comm]
  obtain ⟨j, hj, hjs, hjt⟩ := (m p₀ γ₀).frame.exists_inclusion hO'
  let K : Set (Bifold X.atlas) := {x | (x : ℝ × M).1 ∈ Icc (-1) 2}
  have hK (i) : K ∈ 𝓝 (q i) := (continuous_fst (X := ℝ) (Y := M)).continuousAt.preimage_mem_nhds
    (Icc_mem_nhds (by linarith [(hqt i).1]) (by linarith [(hqt i).2]))
  have hcone (p) (γ : Γ p) (i) : (m p γ).bundle.IsConeAt N₀ (q i) (k i) (r i) :=
    hk (m p γ).isConnection (m p γ).isIsometry (m p γ).isBundleMap i
  obtain ⟨d⟩ := exists_cutCones (hcone p₀ γ₀) hq hO' hK hj hjt
  choose T₁ F₁ W₁ hT₁ hP hW₁ _ using fun (p) (γ : Γ p) => d.exists_puncture (hcone p γ) hq hO'
    (fun i => mem_of_mem_nhds (hK i)) hj hjs hjt (m p γ).ends fun x (hx : x.1 ∈ Icc (-1) 2) =>
      time_nonpos (by norm_num; exact hx)
  let N₁ (p : s × s') (e : Fin 1 ⊕ Fin 1) : SliceDatum (𝓡 3) :=
    (X.slices ha hb p.1.1 p.2.1 e).datum (X.sliceTerm ha hb (S p.1.1) (S' p.2.1) e)
  have hN₁ (p : s × s') (e) : (N₁ p e).IsRegularModTwo :=
    e.rec (fun _ => hN p.1.1) fun _ => hN' p.2.1
  choose hirr V χ hχ hD using fun α : s => hV α α.2
  obtain ⟨x₀, hx₀⟩ := hx
  have : ConnectedSpace (Bifold a.atlas) := inferInstanceAs (ConnectedSpace M)
  obtain ⟨π₀, hπ₀⟩ := TwinBundle.exists_forall_toFun_ne_zero hO hx₀ hR hR' hR0
    (Y := fun α : s => ⟨_, V α, χ α, hχ α⟩) fun α f hf => hirr α f hf.1
  have hT (p) (γ γ' : Γ p) : (T₁ p γ).IsIdentification (T₁ p γ') (.refl O') :=
    (hT₁ p γ).isIdentification (hT₁ p γ') (hm' p γ γ').isIdentification_frame (m p γ).bundle
      (m p γ').bundle hj hjs
  have hW (p) (γ γ' : Γ p) (k z) (hz : 0 < (Sum.elim (Sum.elim (fun _ => -1) fun _ => 1)
      (fun _ => 1) k : ℝ) * z.1) : ((W₁ p γ).endAt k).map z = ((W₁ p γ').endAt k).map z := by
    rcases k with k | i
    · have h1 (γ : Γ p) := ((hj _).symm.trans ((hP p γ).some.apply_inl k z hz)).trans
        ((m p γ).map_eq k z hz)
      exact Subtype.ext ((h1 γ).trans (h1 γ').symm)
    · exact (hW₁ p γ i z).trans (hW₁ p γ' i z).symm
  have hF (p) (γ γ' : Γ p) (x : Bifold X.atlas) : ∃ (O : Set (Bifold X.atlas)) (hO : IsOpen O)
      (u : Bifold X.atlas → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) (b : Bifold X.atlas → PiLp 2 fun _ : Fin 4 => ℍ[ℝ]),
        x ∈ O ∧ (m p γ).bundle.IsBundleMap (m p γ').bundle (.ofSet O hO) u (fun _ => 1) b :=
    (hm' p γ γ').exists_isBundleMap x
  have hν : HasIndexStep 2 𝓘(ℝ, Coord 4) O' :=
    ⟨by norm_num, fun y => (hM y.1 fun h => y.2 h).openPart⟩
  have hI' (x : O') : ¬IsClopenOnStrata 𝓘(ℝ, Coord 4) {x} := fun h => hI x.1 x.2 h.of_openPart
  have : ConnectedSpace (Bifold X.atlas) := inferInstanceAs (ConnectedSpace (ℝ × M))
  have : ConnectedSpace O' := connectedSpace_of_countable (I := 𝓘(ℝ, Coord 4)) (by simp)
    ((compl_compl (range q)).symm ▸ (finite_range q).countable)
  have : LocallyCompactSpace (Bifold X.atlas) := inferInstanceAs (LocallyCompactSpace (ℝ × M))
  have : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) M
  have : SecondCountableTopology (Bifold X.atlas) :=
    inferInstanceAs (SecondCountableTopology (ℝ × M))
  have : LocallyCompactSpace O' := O'.2.locallyCompactSpace
  have hc₀ (p : s × s') (S : SliceTerm (N₁ p (.inl 0)).bundle) (hS : ∀ f,
      (N₁ p (.inl 0)).bundle.IsConnection f → S.function f =
        (π₀.map fun t => Finsupp.single t.2 t.1).sum.sum fun d r =>
          r * d.eval e (χ p.1) ((V p.1).connection f)) (f)
      (hf : (0 : SliceTerm (N₁ p (.inl 0)).bundle).IsCritical f) : S.toFun f ≠ 0 := by
    obtain ⟨Q, hQ⟩ := TwinBundle.exists_isTerm ⟨_, V p.1, χ p.1, hχ p.1⟩ π₀
    have h1 := SliceTerm.toFun_eq_add_sum (P := S) (S := Q) (c := 0) (R := fun _ : Fin 0 => Q)
      (fun b hb => by simp [hS b hb, hQ.function_eq hb, TwinBundle.eval, sum_single]) hf.1
    rw [Fin.sum_univ_zero, add_zero] at h1
    exact h1 ▸ hπ₀ p.1 Q hQ f hf
  obtain ⟨t₁, ht₁, φ, ψ, c, hφ, hψ, h1, h2, h3⟩ := exists_isRegularTo_of_puncture (η := s × s')
    (κ := Fin 1 ⊕ Fin 1) (Γ := Γ) (N := N₁) (N₀ := fun _ => N₀) (F := fun p γ => (m p γ).bundle)
    (W := fun p γ => (m p γ).ends) (F' := F₁) (W' := W₁) (k₀ := .inl 0) (U := fun _ => O)
    (e := fun _ => e) (R := fun _ => R) (χ := fun p => χ p.1) (𝒟 := TwinData {y : O | y.1.1 ∈ R})
    (D := fun _ => id) (fun p γ => (hP p γ).some) hT hW hF (fun p k => (hN₁ p k).slice.isMorse)
    (fun p k => (hN₁ p k).isSmoothTerm) (fun p k s t => (hN₁ p k).isRegularTo _)
    (fun i A y => by rw [h0]; rfl) (fun _ => hN₀.slice.isMorse) (fun _ => hN₀.isSmoothTerm)
    (fun i s t => hN₀.isRegularTo _)
    ((isSharp X.atlas).openPart O') hν hI' (fun x => (hasSignChart X.atlas x.1).openPart)
    (fun p => V p.1) (fun p => hχ p.1) (fun _ => hO) (fun _ => ⟨x₀, hx₀⟩) (fun _ => hR)
    (fun _ => hR') (fun _ => hR0) (fun p => hirr p.1) (fun _ => Function.surjective_id) hc₀
    t₀ one_half_pos
  refine ⟨t₁, ht₁, φ, ψ,
    c.support.toList.map fun D => (4 * c D, D.datum a.metric a.isOriented ha hRU), hφ, hψ, h1, h2,
      fun α hα β hβ c' h₁ h₂ => ⟨m (⟨α, hα⟩, ⟨β, hβ⟩) ⟨c', h₁, h₂⟩, fun R R' Q hR hR' hQ x =>
        h3 (⟨α, hα⟩, ⟨β, hβ⟩) (X.sliceTerm ha hb R R') (fun f hf => ?_) ?_ _ Q hQ x⟩⟩
  · exact (hR f hf).trans ((sum_toList c (TwinData.datum a.metric a.isOriented ha · hRU) fun D =>
      D.eval α.spin (α.form + ofForm a.metric ha α.bundle f)).trans (congrArg c.sum (funext fun D =>
        funext fun r => congrArg (r * ·) (hD ⟨α, hα⟩ D f hf))))
  · rintro (k | k) hk f hf
    · exact (hk (congrArg _ (Subsingleton.elim k 0))).elim
    · exact hR' f hf

include hb in
/-- **Good perturbations** on a cobordism which is a cone near the points `q i`. -/
theorem exists_isGoodUpTo_of_isConeAt [Finite a.CriticalClass] [Finite b.CriticalClass]
    (hV : ∀ {s : Set (MarkedConnection a.atlas U w)}, s.Finite →
      ∃ (O : Opens (RegularPart (𝓡 3) (Bifold a.atlas))) (o : Manifold.Orientation (𝓡 3) O)
        (e : OrientedFrame o) (R : Set (Bifold a.atlas))
        (hR : ∀ z ∈ {y : O | y.1.1 ∈ R}, ((toRegular a.atlas).symm z.1 : M) ∈ U \ w),
        IsFull O ∧ (∃ x, ∀ y : O, y.1.1 ≠ x) ∧ IsOpen R ∧ IsPreconnected R ∧ R.Nonempty ∧
          ∀ α ∈ s, let F := quaternionBundle a.metric a.isOriented ha α.isConnection
            (∀ f, F.IsConnection f → F.IsIrreducibleOver R f) ∧
              ∃ (V : F.Trivialization e) (χ : (ℝ → O) → ℝ), IsSign {y : O | y.1.1 ∈ R} χ ∧
                ∀ (D : TwinData {y : O | y.1.1 ∈ R}) f, F.IsConnection f →
                  (D.datum a.metric a.isOriented ha hR).eval α.spin
                    (α.form + ofForm a.metric ha α.bundle f) = D.eval e χ (V.connection f))
    (t : ℝ) :
    ∃ (p : CollarPerturbation a.atlas U w) (q : CollarPerturbation b.atlas U' w'),
      (∀ s ≤ t, p.cutoff s = 0 ∧ p.bump s = 0 ∧ q.cutoff s = 0 ∧ q.bump s = 0) ∧
        (X.perturb p q).IsGoodUpTo 1 := by
  obtain ⟨s, hs, -, hsa⟩ := a.exists_finset_sameBundle
  obtain ⟨s', hs', -, hsb⟩ := b.exists_finset_sameBundle
  choose S hS hN _ using exists_isRegularModTwo a ha (isSlight_compl_regular a.atlas)
  choose S' hS' hN' _ using exists_isRegularModTwo b hb (isSlight_compl_regular b.atlas)
  obtain ⟨O, o, e, R, hRU, hO, hx, hR, hR', hR0, hV⟩ := hV s.finite_toSet
  obtain ⟨t₁, ht₁, φ, ψ, π, hφ, hψ, h1, h2, h3⟩ := exists_isRegularTo hq hqt hM hI h0 hN₀ hk
    s.finite_toSet s'.finite_toSet hN hN' hRU hO hx hR hR' hR0 hV (max t 1)
  have ht : 1 ≤ t₁ := (le_max_right t 1).trans ht₁
  have hφ' : ContDiff ℝ ∞ fun s => φ (s - 1) := hφ.comp (by fun_prop)
  have hψ' : ContDiff ℝ ∞ fun s => ψ (s - 1) := hψ.comp (by fun_prop)
  have h4 (s : ℝ) (h : s ≤ 1 + t₁) : φ (s - 1) = 0 ∧ ψ (s - 1) = 0 := h1 _ (by linarith)
  have h5 (s : ℝ) : (s ≤ t₁ + 1 / 2 + 1 / 2 → φ (s - 1) = 0 ∧ ψ (s - 1) = 0) ∧
      (t₁ + 1 / 2 + 1 ≤ s → φ (s - 1) = 1 ∧ ψ (s - 1) = 0) :=
    ⟨fun h => h4 s (by linarith), fun h => h2 _ (by linarith)⟩
  have h6 : 0 < t₁ + 1 / 2 := by linarith
  obtain ⟨p, hpφ, hpψ, rfl⟩ : ∃ p : CollarPerturbation a.atlas U w,
      p.cutoff = (fun s => φ (s - 1)) ∧ p.bump = (fun s => ψ (s - 1)) ∧ p.auxiliary = π :=
    ⟨.ofFactors _ _ π ⟨hφ', hψ'⟩ one_half_pos h6 h5, CollarPerturbation.cutoff_ofFactors,
      CollarPerturbation.bump_ofFactors, rfl⟩
  obtain ⟨p', hpφ', hpψ', hp'⟩ : ∃ p : CollarPerturbation b.atlas U' w',
      p.cutoff = (fun s => φ (s - 1)) ∧ p.bump = (fun s => ψ (s - 1)) ∧ p.auxiliary = [] :=
    ⟨.ofFactors _ _ [] ⟨hφ', hψ'⟩ one_half_pos h6 h5, CollarPerturbation.cutoff_ofFactors,
      CollarPerturbation.bump_ofFactors, rfl⟩
  have h6 (s : ℝ) (h : s ≤ 1 + t₁) :
      p.cutoff s = 0 ∧ p.bump s = 0 ∧ p'.cutoff s = 0 ∧ p'.bump s = 0 := by
    rw [hpφ, hpψ, hpφ', hpψ']
    exact ⟨(h4 s h).1, (h4 s h).2, h4 s h⟩
  refine ⟨p, p', fun s h => h6 s (by linarith [le_max_left t 1]),
    (X.perturb p p').isGoodUpTo_of_isRegularTo ha hb hX hs hs' hsa hsb hS hS'
      (fun α => (hN α).isRegular) (fun β => (hN' β).isRegular) one_pos
      (fun s h => h6 s (by linarith)) fun α hα β hβ {c} hcα hcβ => ?_⟩
  obtain ⟨m, hm⟩ := h3 α hα β hβ hcα hcβ
  obtain ⟨Q, hQ1, -, -, hQt, -⟩ := (X.perturb p p').exists_family hcα hcβ (hS α) (hS' β)
    zero_le_one (one_pos.trans_le ht) h6 m
  obtain ⟨R, -, hR⟩ :=
    exists_sliceTerm_eval a.metric a.isOriented ha α.isConnection α.spin p.auxiliary
  obtain ⟨R', -, hR'⟩ :=
    exists_sliceTerm_eval b.metric b.isOriented hb β.isConnection β.spin p'.auxiliary
  have h7 (s : ℝ) : p.cutoff (s + 1) = φ s ∧ p.bump (s + 1) = ψ s := by
    simp [hpφ, hpψ]
  have h8 (s : ℝ) : p'.cutoff (s + 1) = φ s ∧ p'.bump (s + 1) = ψ s := by
    simp [hpφ', hpψ']
  refine ⟨m, Q, hQ1, hQt, hm ((1 / 4 : ℝ) • R) ((1 / 4 : ℝ) • R') Q (fun f hf => ?_)
    (fun f hf => ?_) (hasWindow (X := X.perturb p p') zero_le_one (hS α) (hS' β)
      (isTermOf_smul _ _ _ _ _ _ hR) (isTermOf_smul _ _ _ _ _ _ hR') h7 h8 hQ1 hQt)⟩
  · exact congrArg (1 / 4 * ·) (hR f hf)
  · exact (congrArg (1 / 4 * ·) ((hR' f hf).trans (by rw [hp']; rfl))).trans (mul_zero _)

end Regular

end InstantonWeb.CylinderCobordism
