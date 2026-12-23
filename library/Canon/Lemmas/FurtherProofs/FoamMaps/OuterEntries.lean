/-
Pairs of instantons on marked bundles over the parts of a composite with given punctures.
-/
import Canon.Lemmas.FurtherProofs.FoamMaps.JoinedClasses
import Canon.Lemmas.FurtherProofs.FoamMaps.JoinedEntries
import Canon.Lemmas.FurtherProofs.Orbifold.Puncture.AllPairs
import Canon.Lemmas.FurtherProofs.Webs.FilledConnections

/-!
# Pairs of instantons on bundles with given punctures

Finitely many joined marked bundles over a composite of two foams carry all pairs of instantons of
index zero on marked bundles over the parts which have given punctures.  Then these are all pairs of
bundles over the orbifolds of the parts with pairs of solutions.

## Main results

* `FurtherProofs.FoamMaps.Composite.areAllPairs`: all pairs of bundles.
* `FurtherProofs.FoamMaps.Composite.hasEntries_sum_orbitPairs`: the numbers of pairs.
-/

open scoped Manifold ContDiff Quaternion
open Set TopologicalSpace InstantonWeb FurtherProofs.Orbifold FurtherProofs.Orbifold.Official
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.FoamMaps.Composite

/-- The entries of a sum. -/
private theorem hasEntries_sum {X Y C D ι : Type*} {p : X → C} {q : Y → D} {s : Finset ι}
    {L : ι → (C →₀ ZMod 2) →ₗ[ZMod 2] D →₀ ZMod 2} {n : ι → X → Y → ZMod 2}
    (h : ∀ i ∈ s, HasEntries p q (L i) (n i)) :
    HasEntries p q (∑ i ∈ s, L i) fun x y => ∑ i ∈ s, n i x y where
  apply_apply x y := by
    rw [LinearMap.sum_apply, Finsupp.finsetSum_apply]
    exact Finset.sum_congr rfl fun i hi => (h i hi).apply_apply x y
  apply_eq_zero hx := by
    rw [LinearMap.sum_apply]
    exact Finset.sum_eq_zero fun i hi => (h i hi).apply_eq_zero hx
  apply_apply_eq_zero a _ hy := by
    rw [LinearMap.sum_apply, Finsupp.finsetSum_apply]
    exact Finset.sum_eq_zero fun i hi => (h i hi).apply_apply_eq_zero a hy

/-- Orbits are those of critical connections. -/
private theorem exists_eq_orbit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless] {N : SliceDatum I}
    {G : Subgroup (N.Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])} (s : Fin 1 → N.Orbit G) :
    ∃ x : N.CriticalClass, s = fun _ => SliceDatum.orbit G x := by
  obtain ⟨x, hx⟩ := Quot.exists_rep (s 0)
  exact ⟨x, funext fun k => (congrArg s (Subsingleton.elim k 0)).trans hx.symm⟩

open QuaternionBundle.Ends InstantonWeb.CylinderCobordism

attribute [local instance] borel

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] [ConnectedSpace M]
  {S U w S' U' w' S'' U'' w'' : Set M} {a : FloerData (𝓡 3) S U w} {b : FloerData (𝓡 3) S' U' w'}
  {d : FloerData (𝓡 3) S'' U'' w''} {S₁ U₁ w₁ S₂ U₂ w₂ S₃ U₃ w₃ : Set (ℝ × M)}
  {X : CylinderCobordism a.metric a.perturbation b.metric b.perturbation S₁ U₁ w₁}
  {Y : CylinderCobordism b.metric b.perturbation d.metric d.perturbation S₂ U₂ w₂}
  {Z : CylinderCobordism a.metric a.perturbation d.metric d.perturbation S₃ U₃ w₃}
  {h : Composite X Y Z}
  {ha : ∀ i, Convex ℝ (a.atlas.domain i)} {hb : ∀ i, Convex ℝ (b.atlas.domain i)}
  {hd : ∀ i, Convex ℝ (d.atlas.domain i)} {hX : ∀ i, Convex ℝ (X.atlas.domain i)}
  {hY : ∀ i, Convex ℝ (Y.atlas.domain i)}
  {α : MarkedConnection a.atlas U w} {β : MarkedConnection b.atlas U' w'}
  {γ : MarkedConnection d.atlas U'' w''} {c₁ : MarkedConnection X.atlas U₁ w₁}
  {c₂ : MarkedConnection Y.atlas U₂ w₂}
  {hα : X.left.IsAsymptotic c₁ α (Iic (-1))} {hβ : X.right.IsAsymptotic c₁ β (Ici 2)}
  {hβ' : Y.left.IsAsymptotic c₂ β (Iic (-1))} {hγ : Y.right.IsAsymptotic c₂ γ (Ici 2)}

local instance : BorelSpace M := ⟨rfl⟩

variable {T : SliceTerm (markedSlice a.metric a.isOriented ha α).quaternions}
  {T' : SliceTerm (markedSlice b.metric b.isOriented hb β).quaternions}
  {T'' : SliceTerm (markedSlice d.metric d.isOriented hd γ).quaternions} {δ : ℝ}
  {m₁ : (X.bifoldEnds ha hb hα hβ).Model X.isOriented hX (X.sliceTerm ha hb T T') δ}
  {m₂ : (Y.bifoldEnds hb hd hβ' hγ).Model Y.isOriented hY (Y.sliceTerm hb hd T' T'') δ}
  {W₁ : m₁.bundle.Ends
    (Sum.elim (fun _ : Fin 1 => (markedSlice b.metric b.isOriented hb β).datum T')
      fun _ : Fin 1 => (markedSlice a.metric a.isOriented ha α).datum T)
    (Sum.elim (fun _ => 1) fun _ => -1)}
  {W₂ : m₂.bundle.Ends
    (Sum.elim (fun _ : Fin 1 => (markedSlice b.metric b.isOriented hb β).datum T')
      fun _ : Fin 1 => (markedSlice d.metric d.isOriented hd γ).datum T'')
    (Sum.elim (fun _ => -1) fun _ => 1)}
  -- the parts without some points
  {ι₁ ι₂ : Type} {N₀ : ModTwoSlice} {q₁ : ι₁ → Bifold X.atlas} {q₂ : ι₂ → Bifold Y.atlas}
  {O₁ : Opens (Bifold X.atlas)} {O₂ : Opens (Bifold Y.atlas)}
  {D₁ : Set (Bifold X.atlas)} {D₂ : Set (Bifold Y.atlas)}
  {j₁ : OpenPartialHomeomorph O₁ (Bifold X.atlas)} {j₂ : OpenPartialHomeomorph O₂ (Bifold Y.atlas)}
  {T₁' : MetricFrame 𝓘(ℝ, Coord 4) O₁ 4} {F₁' : QuaternionBundle T₁'}
  {T₂' : MetricFrame 𝓘(ℝ, Coord 4) O₂ 4} {F₂' : QuaternionBundle T₂'}
  {V₁ : F₁'.Ends (Sum.elim
    (Sum.elim (fun _ : Fin 1 => (markedSlice b.metric b.isOriented hb β).datum T')
      fun _ : Fin 1 => (markedSlice a.metric a.isOriented ha α).datum T) fun _ : ι₁ => N₀.datum)
    (Sum.elim (Sum.elim (fun _ => 1) fun _ => -1) fun _ => 1)}
  {V₂ : F₂'.Ends (Sum.elim
    (Sum.elim (fun _ : Fin 1 => (markedSlice b.metric b.isOriented hb β).datum T')
      fun _ : Fin 1 => (markedSlice d.metric d.isOriented hd γ).datum T'') fun _ : ι₂ => N₀.datum)
    (Sum.elim (Sum.elim (fun _ => -1) fun _ => 1) fun _ => 1)}
  (haf : Official.IsFree a) (hbf : Official.IsFree b) (hdf : Official.IsFree d)
  (hg₁ : X.IsGoodUpTo 0) (hg₂ : Y.IsGoodUpTo 0)
  {C₁ : Set (Bifold X.atlas)} (hC₁ : X.IsMarkedRegion C₁) {C₂ : Set (Bifold Y.atlas)}
  (hC₂ : Y.IsMarkedRegion C₂) {C : Set (Bifold Z.atlas)} (hC : Z.IsMarkedRegion C)
  (hT : IsTermOf a.metric a.isOriented ha a.perturbation α.spin α.isConnection T)
  (hT' : IsTermOf b.metric b.isOriented hb b.perturbation β.spin β.isConnection T')
  (hT'' : IsTermOf d.metric d.isOriented hd d.perturbation γ.spin γ.isConnection T'')
  (hN : ((markedSlice a.metric a.isOriented ha α).datum T).IsMorse)
  (hN' : ((markedSlice b.metric b.isOriented hb β).datum T').IsMorse)
  (hN'' : ((markedSlice d.metric d.isOriented hd γ).datum T'').IsMorse) (hδ : 0 < δ)
  (h0 : ∀ s ≤ δ, X.leftEnd.cutoff s = 0 ∧ X.leftEnd.bump s = 0 ∧
    X.rightEnd.cutoff s = 0 ∧ X.rightEnd.bump s = 0)
  (h0' : ∀ s ≤ δ, Y.leftEnd.cutoff s = 0 ∧ Y.leftEnd.bump s = 0 ∧
    Y.rightEnd.cutoff s = 0 ∧ Y.rightEnd.bump s = 0)
  (hW₁ : W₁.IsReindexed m₁.ends (Equiv.sumComm _ _)) (hW₂ : W₂.IsReindexed m₂.ends (Equiv.refl _))
  (hm₁ : ∀ x, 0 < m₁.ends.time x → x ∈ C₁) (hWC₁ : ∀ x, 0 < W₁.time x → x ∈ C₁)
  (hm₂ : ∀ x, 0 < m₂.ends.time x → x ∈ C₂) (hWC₂ : ∀ x, 0 < W₂.time x → x ∈ C₂)
  {Q₁ : Family m₁.bundle Unit} (hQ₁1 : Q₁.metric () = 1) (hQ₁ : Q₁.IsCylindrical m₁.ends)
  (hQ₁t : m₁.IsTermOf (Q₁.term ()) (X.endTerm ha hb α β)) (hQ₁C : Q₁.IsWithin C₁)
  {Q₂ : Family m₂.bundle Unit} (hQ₂1 : Q₂.metric () = 1) (hQ₂ : Q₂.IsCylindrical m₂.ends)
  (hQ₂t : m₂.IsTermOf (Q₂.term ()) (Y.endTerm hb hd β γ)) (hQ₂C : Q₂.IsWithin C₂)
  -- a list of joined bundles
  {κ : Type} {y : κ → MarkedConnection Z.atlas U₃ w₃} {y₁ : κ → MarkedConnection X.atlas U₁ w₁}
  {y₂ : κ → MarkedConnection Y.atlas U₂ w₂} (hy : ∀ k, h.IsJoined (y₁ k) β (y₂ k) (y k))
  {hyα : ∀ k, X.left.IsAsymptotic (y₁ k) α (Iic (-1))}
  {hyβ : ∀ k, X.right.IsAsymptotic (y₁ k) β (Ici 2)}
  {hyβ' : ∀ k, Y.left.IsAsymptotic (y₂ k) β (Iic (-1))}
  {hyγ : ∀ k, Y.right.IsAsymptotic (y₂ k) γ (Ici 2)}
  {n₁ : ∀ k, (X.bifoldEnds ha hb (hyα k) (hyβ k)).Model X.isOriented hX (X.sliceTerm ha hb T T') δ}
  {n₂ : ∀ k,
    (Y.bifoldEnds hb hd (hyβ' k) (hyγ k)).Model Y.isOriented hY (Y.sliceTerm hb hd T' T'') δ}
  (hn₁ : ∀ k, IsFilling q₁ D₁ W₁ j₁ V₁ (n₁ k) hm₁ hWC₁)
  (hn₂ : ∀ k, IsFilling q₂ D₂ W₂ j₂ V₂ (n₂ k) hm₂ hWC₂)

include hbf hC in
omit [ConnectedSpace M] in
/-- **Isomorphic pairs of instantons** make up isomorphic marked bundles. -/
private theorem Pair.sameBundle {x x' : MarkedConnection Z.atlas U₃ w₃}
    {x₁ x₁' : MarkedConnection X.atlas U₁ w₁} {x₂ x₂' : MarkedConnection Y.atlas U₂ w₂}
    (hx : h.IsJoined x₁ β x₂ x) (hx' : h.IsJoined x₁' β x₂' x') {p : Pair X Y α β γ x₁ x₂}
    {p' : Pair X Y α β γ x₁' x₂'} (hs : p'.source = p.source) (ht : p'.target = p.target)
    (h₁ : ∃ τ, (x₁.withForm p.left).IsIso (x₁'.withForm p'.left) τ)
    (h₂ : ∃ τ, (x₂.withForm p.right).IsIso (x₂'.withForm p'.right) τ) : x.SameBundle x' := by
  have h3 := p.joinOn_classes hx rfl rfl
  rw [show p.classes rfl rfl = p'.classes hs ht from classes_eq_iff.2 ⟨h₁, h₂⟩] at h3
  obtain ⟨d, hd⟩ := h.exists_joinOn hbf hC.exists_motion (p'.classes hs ht).2.1
    (p'.classes hs ht).2.2
  exact ((hd _).1 h3).trans ((hd _).1 (p'.joinOn_classes hx' hs ht)).symm

section Fillings

variable {hm₁ hWC₁ hm₂ hWC₂} {x₁ : MarkedConnection X.atlas U₁ w₁}
  {x₂ : MarkedConnection Y.atlas U₂ w₂}
  {hα₁ : X.left.IsAsymptotic x₁ α (Iic (-1))} {hβ₁ : X.right.IsAsymptotic x₁ β (Ici 2)}
  {hβ₂ : Y.left.IsAsymptotic x₂ β (Iic (-1))} {hγ₂ : Y.right.IsAsymptotic x₂ γ (Ici 2)}
  {l₁ : (X.bifoldEnds ha hb hα₁ hβ₁).Model X.isOriented hX (X.sliceTerm ha hb T T') δ}
  {l₂ : (Y.bifoldEnds hb hd hβ₂ hγ₂).Model Y.isOriented hY (Y.sliceTerm hb hd T' T'') δ}
  (h₁ : IsFilling q₁ D₁ W₁ j₁ V₁ l₁ hm₁ hWC₁) (h₂ : IsFilling q₂ D₂ W₂ j₂ V₂ l₂ hm₂ hWC₂)

/-- Pairs of solutions on two bundles with given punctures. -/
private abbrev solutionPairs := LongNeck.orbitPairs (h₁.isRelative.ends W₁ hWC₁)
  (h₂.isRelative.ends W₂ hWC₂) (h₁.isRelative.carryFamily hC₁.isClosed hQ₁C)
    (h₂.isRelative.carryFamily hC₂.isClosed hQ₂C) (X.endGroup ha hb α β (.inr 0))
      (fun _ => X.endGroup ha hb α β (.inl 0)) fun _ => Y.endGroup hb hd β γ (.inr 0)

include haf hbf hdf hT hT' hT'' hN hN' hN'' hδ h0 h0' hW₁ hW₂ hQ₁1 hQ₁ hQ₁t hQ₂1 hQ₂ hQ₂t

variable {hQ₁C hQ₂C h₁ h₂} {s t} {A : Bifold X.atlas → FormSpace} {A' : Bifold Y.atlas → FormSpace}
  (hA : (Quot.mk _ A, Quot.mk _ A') ∈ solutionPairs hC₁ hC₂ hQ₁C hQ₂C h₁ h₂ s t)
include hA

/-- Pairs of solutions are pairs of instantons. -/
private theorem exists_areCarried_pair :
    ∃ (s' : T.CriticalClass) (t' : T''.CriticalClass) (p : Pair X Y α β γ x₁ x₂),
      (s = fun _ => SliceDatum.orbit _ s') ∧ (t = fun _ => SliceDatum.orbit _ t') ∧
      p.source = toClass hT s' ∧ p.target = toClass hT'' t' ∧
      (h₁.isRelative.ends W₁ hWC₁).AreCarried (h₁.isRelative.ends W₁ hWC₁)
        (Sum.rec (fun _ => X.endGroup ha hb α β (.inr 0)) fun _ => X.endGroup ha hb α β (.inl 0)) A
          (l₁.read (p.left.1 - l₁.form)) ∧
      (h₂.isRelative.ends W₂ hWC₂).AreCarried (h₂.isRelative.ends W₂ hWC₂)
        (Sum.rec (fun _ => X.endGroup ha hb α β (.inr 0)) fun _ => Y.endGroup hb hd β γ (.inr 0)) A'
          (l₂.read (p.right.1 - l₂.form)) := by
  obtain ⟨s, rfl⟩ := exists_eq_orbit s
  obtain ⟨t, rfl⟩ := exists_eq_orbit t
  obtain ⟨h3, h4, h5, h6⟩ := h₁.carryFamily hW₁ hC₁.isClosed hQ₁C hδ.le hQ₁1 hQ₁ hQ₁t
  obtain ⟨h7, h8, h9, h10⟩ := h₂.carryFamily hW₂ hC₂.isClosed hQ₂C hδ.le hQ₂1 hQ₂ hQ₂t
  obtain ⟨p, hs, ht, hp⟩ := exists_pair haf hbf hdf hT hT' hT'' hN hN' hN'' hδ h0 h0' h3 h4 h5 h7 h8
    h9 h6 h10 hA
  obtain ⟨h11, h12⟩ := Prod.mk.inj hp
  exact ⟨_, _, p, rfl, rfl, hs, ht, areCarried_of_areSymmetric
      (QuaternionBundle.equivalence_areSymmetric.eqvGen_iff.1 (Quot.eqvGen_exact h11)),
    areCarried_of_areSymmetric
      (QuaternionBundle.equivalence_areSymmetric.eqvGen_iff.1 (Quot.eqvGen_exact h12))⟩

include hg₁ hg₂ hy in
/-- Pairs of solutions are carried to such pairs on an isomorphic joined bundle. -/
private theorem exists_areCarried {x : MarkedConnection Z.atlas U₃ w₃}
    (hx : h.IsJoined x₁ β x₂ x) (hk : ∀ {s u t} (z : X.ModuliSpace s u) (z' : Y.ModuliSpace u t),
      h.JoinOn x z z' → ∃ k, (y k).SameBundle x) :
    ∃ (k : κ) (B : Bifold X.atlas → FormSpace) (B' : Bifold Y.atlas → FormSpace),
      (Quot.mk _ B, Quot.mk _ B') ∈ solutionPairs hC₁ hC₂ hQ₁C hQ₂C (hn₁ k) (hn₂ k) s t ∧
      (h₁.isRelative.ends W₁ hWC₁).AreCarried ((hn₁ k).isRelative.ends W₁ hWC₁)
        (Sum.rec (fun _ => X.endGroup ha hb α β (.inr 0)) fun _ => X.endGroup ha hb α β (.inl 0))
          A B ∧
      (h₂.isRelative.ends W₂ hWC₂).AreCarried ((hn₂ k).isRelative.ends W₂ hWC₂)
        (Sum.rec (fun _ => X.endGroup ha hb α β (.inr 0)) fun _ => Y.endGroup hb hd β γ (.inr 0))
          A' B' := by
  obtain ⟨s', t', p, rfl, rfl, hs, ht, h7, h8⟩ := exists_areCarried_pair haf hbf hdf hC₁ hC₂ hT hT'
    hT'' hN hN' hN'' hδ h0 h0' hW₁ hW₂ hQ₁1 hQ₁ hQ₁t hQ₂1 hQ₂ hQ₂t hA
  have h9 := p.joinOn_classes hx hs ht
  obtain ⟨k, hk⟩ := hk _ _ h9
  obtain ⟨p', hs', ht', h10⟩ := Pair.exists_classes_eq ha hb hd (hyα k) (hyβ k) (hyβ' k) (hyγ k)
    (hy k) (h9.of_sameBundle hk)
  obtain ⟨h11, h12⟩ := Pair.classes_eq_iff.1 h10.symm
  obtain ⟨h13, -, h14, h15⟩ := (hn₁ k).carryFamily hW₁ hC₁.isClosed hQ₁C hδ.le hQ₁1 hQ₁ hQ₁t
  obtain ⟨h16, -, h17, h18⟩ := (hn₂ k).carryFamily hW₂ hC₂.isClosed hQ₂C hδ.le hQ₂1 hQ₂ hQ₂t
  exact ⟨k, _, _, mem_orbitPairs haf hdf hg₁ hg₂ hT hT' hT'' hN hN' hN'' hδ h0 h0' h13 h14 h16 h17
    h15 h18 p' hs' ht', h7.trans ((h₁.exists_isIso_iff hW₁ (hn₁ k) hC₁ haf hbf
      fun | .inl 0 => .rfl | .inr 0 => .rfl).1 h11), h8.trans ((h₂.exists_isIso_iff hW₂ (hn₂ k) hC₂
        hbf hdf fun | .inl 0 => .rfl | .inr 0 => .rfl).1 h12)⟩

end Fillings

include haf hbf hdf hg₁ hg₂ hT hT' hT'' hN hN' hN'' hδ h0 h0' hW₁ hW₂ hQ₁1 hQ₁ hQ₁t hQ₂1 hQ₂ hQ₂t hy

include hC in
/-- **All pairs of bundles** over the parts of a composite with pairs of solutions. -/
theorem areAllPairs (hyy : ∀ k l, (y k).SameBundle (y l) → k = l)
    (hall : ∀ {x : MarkedConnection Z.atlas U₃ w₃} {x₁ : MarkedConnection X.atlas U₁ w₁}
      {x₂ : MarkedConnection Y.atlas U₂ w₂} {hα : X.left.IsAsymptotic x₁ α (Iic (-1))}
      {hβ : X.right.IsAsymptotic x₁ β (Ici 2)} {hβ' : Y.left.IsAsymptotic x₂ β (Iic (-1))}
      {hγ : Y.right.IsAsymptotic x₂ γ (Ici 2)}
      {l₁ : (X.bifoldEnds ha hb hα hβ).Model X.isOriented hX (X.sliceTerm ha hb T T') δ}
      {l₂ : (Y.bifoldEnds hb hd hβ' hγ).Model Y.isOriented hY (Y.sliceTerm hb hd T' T'') δ},
      IsFilling q₁ D₁ W₁ j₁ V₁ l₁ hm₁ hWC₁ → IsFilling q₂ D₂ W₂ j₂ V₂ l₂ hm₂ hWC₂ →
        h.IsJoined x₁ β x₂ x → ∀ {s u t} (z : X.ModuliSpace s u) (z' : Y.ModuliSpace u t),
          h.JoinOn x z z' → ∃ k, (y k).SameBundle x) :
    LongNeck.AreAllPairs W₁ W₂ (X.endGroup ha hb α β (.inr 0))
      (fun _ => X.endGroup ha hb α β (.inl 0)) (fun _ => Y.endGroup hb hd β γ (.inr 0)) V₁ V₂ j₁ j₂
        q₁ q₂ D₁ D₂ hC₁.isClosed hWC₁ hQ₁C hC₂.isClosed hWC₂ hQ₂C (fun k => (hn₁ k).isRelative)
          fun k => (hn₂ k).isRelative where
  eq_of_areCarried {k l s t A B A' B'} hA hB h1 h2 := by
    obtain ⟨s', t', p, rfl, rfl, hs, ht, h3, h4⟩ := exists_areCarried_pair (h₁ := hn₁ k)
      (h₂ := hn₂ k) haf hbf hdf hC₁ hC₂ hT hT' hT'' hN hN' hN'' hδ h0 h0' hW₁ hW₂ hQ₁1 hQ₁ hQ₁t hQ₂1
        hQ₂ hQ₂t hA
    obtain ⟨s₁, t₁, p', hs₁, ht₁, hs', ht', h5, h6⟩ := exists_areCarried_pair (h₁ := hn₁ l)
      (h₂ := hn₂ l) haf hbf hdf hC₁ hC₂ hT hT' hT'' hN hN' hN'' hδ h0 h0' hW₁ hW₂ hQ₁1 hQ₁ hQ₁t hQ₂1
        hQ₂ hQ₂t hB
    exact hyy k l (Pair.sameBundle hbf hC (hy k) (hy l)
      (hs'.trans (((haf.orbit_eq_iff hT).1 (congrFun hs₁ 0)).symm.trans hs.symm))
      (ht'.trans (((hdf.orbit_eq_iff hT'').1 (congrFun ht₁ 0)).symm.trans ht.symm))
      (((hn₁ k).exists_isIso_iff hW₁ (hn₁ l) hC₁ haf hbf (fun | .inl 0 => .rfl | .inr 0 => .rfl)).2
        ((h3.symm.trans h1).trans h5))
      (((hn₂ k).exists_isIso_iff hW₂ (hn₂ l) hC₂ hbf hdf (fun | .inl 0 => .rfl | .inr 0 => .rfl)).2
        ((h4.symm.trans h2).trans h6)))
  exists_areCarried {T₂ F₂} h₁ {S₂ G₂} h₂ hp hp' s t A A' hA := by
    obtain ⟨x₁, hα₁, hβ₁, l₁, h3⟩ := X.exists_model_eq ha hb hX hα hβ m₁ hδ.le
      (fun _ => hC₁.mem_of_lt) hC₁.subset hm₁ h₁
    obtain ⟨rfl, h3⟩ := Sigma.mk.inj_iff.1 h3
    obtain ⟨rfl, h3⟩ := Sigma.mk.inj_iff.1 (eq_of_heq h3)
    obtain ⟨x₂, hβ₂, hγ₂, l₂, h4⟩ := Y.exists_model_eq hb hd hY hβ' hγ m₂ hδ.le
      (fun _ => hC₂.mem_of_lt) hC₂.subset hm₂ h₂
    obtain ⟨rfl, h4⟩ := Sigma.mk.inj_iff.1 h4
    obtain ⟨rfl, h4⟩ := Sigma.mk.inj_iff.1 (eq_of_heq h4)
    have h5 : IsFilling q₁ D₁ W₁ j₁ V₁ l₁ hm₁ hWC₁ := ⟨h₁, eq_of_heq h3, hp⟩
    have h6 : IsFilling q₂ D₂ W₂ j₂ V₂ l₂ hm₂ hWC₂ := ⟨h₂, eq_of_heq h4, hp'⟩
    obtain ⟨x, hx⟩ := h.exists_isJoined (c₁ := x₁) (β := β) (c₂ := x₂) ⟨hβ₁.1, hβ₁.2.1, hβ₁.2.2.1⟩
      ⟨hβ₂.1, hβ₂.2.1, hβ₂.2.2.1⟩
    exact exists_areCarried (h₁ := h5) (h₂ := h6) haf hbf hdf hg₁ hg₂ hC₁ hC₂ hT hT' hT'' hN hN'
      hN'' hδ h0 h0' hW₁ hW₂ hQ₁1 hQ₁ hQ₁t hQ₂1 hQ₂ hQ₂t hy hn₁ hn₂ hA hx (hall h5 h6 hx)

/-- **Pairs of instantons** which make up the bundles of the list. -/
theorem hasEntries_sum_orbitPairs [Fintype κ] :
    HasEntries (toClass hT) (toClass hT'') (∑ k, h.chainMapOn (y k)) fun x z => ((∑ k,
      (LongNeck.orbitPairs ((hn₁ k).isRelative.ends W₁ hWC₁) ((hn₂ k).isRelative.ends W₂ hWC₂)
        ((hn₁ k).isRelative.carryFamily hC₁.isClosed hQ₁C)
          ((hn₂ k).isRelative.carryFamily hC₂.isClosed hQ₂C) (X.endGroup ha hb α β (.inr 0))
            (fun _ => X.endGroup ha hb α β (.inl 0)) (fun _ => Y.endGroup hb hd β γ (.inr 0))
              (fun _ => SliceDatum.orbit _ x) fun _ => SliceDatum.orbit _ z).ncard : ℕ) :
                ZMod 2) := by
  simp only [Nat.cast_sum]
  refine hasEntries_sum fun k _ => ?_
  obtain ⟨h3, h4, h5, h6⟩ := (hn₁ k).carryFamily hW₁ hC₁.isClosed hQ₁C hδ.le hQ₁1 hQ₁ hQ₁t
  obtain ⟨h7, h8, h9, h10⟩ := (hn₂ k).carryFamily hW₂ hC₂.isClosed hQ₂C hδ.le hQ₂1 hQ₂ hQ₂t
  exact hasEntries_chainMapOn (hy k) haf hbf hdf hg₁ hg₂ hC₁ hC₂ hT hT' hT'' hN hN' hN'' hδ h0 h0'
    h3 h4 h5 h7 h8 h9 h6 h10

end FurtherProofs.FoamMaps.Composite
