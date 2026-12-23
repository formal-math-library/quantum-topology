/-
Bundles over a composite of foams which consist of bundles with given punctures.
-/
import Canon.Lemmas.FurtherProofs.FoamMaps.JoinOn
import Canon.Lemmas.FurtherProofs.FoamMaps.JoinedModels
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.JoinedMaps
import Canon.Lemmas.FurtherProofs.Orbifold.Official.SameFrames
import Canon.Lemmas.FurtherProofs.Orbifold.Puncture.OuterClasses
import Canon.Lemmas.FurtherProofs.Webs.ConicalPoints
import Canon.Lemmas.FurtherProofs.Webs.Fillings
import Canon.Lemmas.FurtherProofs.Webs.SameBundles

/-!
# Joined bundles with given punctures

Two foams with tetrahedral points make up a third one.  A marked bundle over each of them may be
changed near the tetrahedral points.  Then the bundle over the composite changes only there: without
the points it is the same as before, up to isomorphisms.

## Main result

* `FurtherProofs.FoamMaps.Composite.areIsomorphicOver`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set TopologicalSpace InstantonWeb FurtherProofs.Orbifold FurtherProofs.Orbifold.Official

noncomputable section

namespace FurtherProofs.FoamMaps.Composite

open QuaternionBundle.Ends InstantonWeb.CylinderCobordism

section General

open FurtherProofs.PropertyP (FormSpace)
open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {L : Type*}
  [TopologicalSpace L] [OrbifoldSpace I L] {T T' : MetricFrame I L 4} {F : QuaternionBundle T}
  {F' : QuaternionBundle T'} {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ} {W : F.Ends N ε}
  {W' : F'.Ends N ε} {G : ∀ k, Subgroup ((N k).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])} {O : Opens L}

omit [I.Boundaryless] in
private theorem time_pos (W : F.Ends N ε) (k : κ) {p : ℝ × (N k).Slice} (hp : 0 < ε k * p.1) :
    0 < W.time ((W.endAt k).map p) :=
  (W.time_map k hp).symm ▸ hp

/-- Isomorphisms over `O` which are the identity at the regular points of the ends. -/
private theorem areIsomorphicOver_of_isBundleMap {u : L → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {b : L → FormSpace}
    (hW : ∀ k, ∀ p : ℝ × (N k).Slice, 0 < ε k * p.1 → (W'.endAt k).map p = (W.endAt k).map p)
    (hO : ∀ x, 0 < W'.time x → x ∈ O)
    (h : F'.IsBundleMap F (.ofSet O O.isOpen) u (fun _ => 1) b)
    (hu : ∀ x, 0 < W'.time x → lift x ∈ (regular : Set (Cover I L)) → u x = .refl ℝ ℍ[ℝ]) :
    W'.AreIsomorphicOver W G O := by
  classical
  let U (x : L) : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ] := if 0 < W'.time x then .refl ℝ ℍ[ℝ] else u x
  have hU {x : L} (hx : 0 < W'.time x) : U x = .refl ℝ ℍ[ℝ] := if_pos hx
  obtain ⟨b', hb'⟩ : ∃ b', F'.IsBundleMap F (.ofSet O O.isOpen) U (fun _ => 1) b' := by
    refine QuaternionBundle.exists_isBundleMap_of_forall_regular (fun x p q => ?_) fun x hx => ?_
    · by_cases h0 : 0 < W'.time x
      · rw [hU h0]
        rfl
      · simp only [U, if_neg h0, h.map_mul]
    · by_cases h0 : 0 < W'.time x
      · obtain ⟨k, p, hp, rfl⟩ := W'.isEndSystem.exists_map_eq h0
        have h1 (p) : p ∈ (W'.endAt k).map.source ↔ 0 < ε k * p.1 := (W'.endAt k).mem_source_map p
        refine ⟨_, _, _, _, QuaternionBundle.isBundleMap_of_isIdentification
          ((W'.endAt k).isIdentification.symm.trans (W.endAt k).isIdentification), ⟨?_, ?_⟩, rfl,
            hU h0, fun y hy => ?_⟩
        · exact (W'.endAt k).map.map_source hp
        · refine ((W.endAt k).mem_source_map _).2 ((h1 _).1 ?_)
          exact (W'.endAt k).map.map_target ((W'.endAt k).map.map_source hp)
        · obtain ⟨q, hq, rfl⟩ : ∃ q ∈ (W'.endAt k).map.source, (W'.endAt k).map q = y :=
            ⟨_, (W'.endAt k).map.map_target hy.1, (W'.endAt k).map.right_inv hy.1⟩
          have h2 := time_pos W' k ((h1 q).1 hq)
          refine ⟨hO _ h2, (hW k q ((h1 q).1 hq)).trans ?_, fun _ => hU h2⟩
          exact congrArg (W.endAt k).map ((W'.endAt k).map.left_inv hq).symm
      · refine ⟨_, _, _, _, h, hx, rfl, if_neg h0, fun y hy => ⟨hy, rfl, fun hy' => ?_⟩⟩
        by_cases h1 : 0 < W'.time y
        · rw [hU h1, hu y h1 hy']
        · exact if_neg h1
  refine ⟨U, b', hb', 0, fun k t ht => ⟨fun y => hW k (t, y) ht, ?_⟩⟩
  convert (G k).one_mem using 1
  funext y
  exact hU (time_pos W' k (p := (t, y)) ht)

end General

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
  {hY : ∀ i, Convex ℝ (Y.atlas.domain i)} {hZ : ∀ i, Convex ℝ (Z.atlas.domain i)}
  {α : MarkedConnection a.atlas U w} {β : MarkedConnection b.atlas U' w'}
  {γ : MarkedConnection d.atlas U'' w''} {c₁ : MarkedConnection X.atlas U₁ w₁}
  {c₂ : MarkedConnection Y.atlas U₂ w₂} {c c' : MarkedConnection Z.atlas U₃ w₃}
  {hα₁ : X.left.IsAsymptotic c₁ α (Iic (-1))} {hβ₁ : X.right.IsAsymptotic c₁ β (Ici 2)}
  {hβ₂ : Y.left.IsAsymptotic c₂ β (Iic (-1))} {hγ₂ : Y.right.IsAsymptotic c₂ γ (Ici 2)}
  {hα : Z.left.IsAsymptotic c α (Iic (-1))} {hγ : Z.right.IsAsymptotic c γ (Ici 2)}
  {hα' : Z.left.IsAsymptotic c' α (Iic (-1))} {hγ' : Z.right.IsAsymptotic c' γ (Ici 2)}

local instance : BorelSpace M := ⟨rfl⟩

variable {T : SliceTerm (markedSlice a.metric a.isOriented ha α).quaternions}
  {T' : SliceTerm (markedSlice b.metric b.isOriented hb β).quaternions}
  {T'' : SliceTerm (markedSlice d.metric d.isOriented hd γ).quaternions}
  {m₁ : (X.bifoldEnds ha hb hα₁ hβ₁).Model X.isOriented hX (X.sliceTerm ha hb T T') 1}
  {m₂ : (Y.bifoldEnds hb hd hβ₂ hγ₂).Model Y.isOriented hY (Y.sliceTerm hb hd T' T'') 1}
  {m : (Z.bifoldEnds ha hd hα hγ).Model Z.isOriented hZ (Z.sliceTerm ha hd T T'') 1}
  {m' : (Z.bifoldEnds ha hd hα' hγ').Model Z.isOriented hZ (Z.sliceTerm ha hd T T'') 1}
  {W₁ : m₁.bundle.Ends
    (Sum.elim (fun _ : Fin 1 => (markedSlice b.metric b.isOriented hb β).datum T')
      fun _ : Fin 1 => (markedSlice a.metric a.isOriented ha α).datum T)
    (Sum.elim (fun _ => 1) fun _ => -1)}
  {W₂ : m₂.bundle.Ends
    (Sum.elim (fun _ : Fin 1 => (markedSlice b.metric b.isOriented hb β).datum T')
      fun _ : Fin 1 => (markedSlice d.metric d.isOriented hd γ).datum T'')
    (Sum.elim (fun _ => -1) fun _ => 1)}
  -- the points
  {ι₁ ι₂ : Type} {N₀ : ModTwoSlice} {ν : ℕ} {q₁ : ι₁ → Bifold X.atlas}
  {q₂ : ι₂ → Bifold Y.atlas}
  {e : ι₁ ⊕ ι₂ → OpenPartialHomeomorph (ℝ × N₀.datum.Slice) (Bifold Z.atlas)} {r : ι₁ ⊕ ι₂ → ℝ}
  {e₁ : ι₁ → OpenPartialHomeomorph (ℝ × N₀.datum.Slice) (Bifold X.atlas)} {r₁ : ι₁ → ℝ}
  {e₂ : ι₂ → OpenPartialHomeomorph (ℝ × N₀.datum.Slice) (Bifold Y.atlas)} {r₂ : ι₂ → ℝ}
  {O : Opens (Bifold Z.atlas)} {O₁ : Opens (Bifold X.atlas)} {O₂ : Opens (Bifold Y.atlas)}
  {C : Set (Bifold Z.atlas)} {C₁ K₁ : Set (Bifold X.atlas)} {C₂ K₂ : Set (Bifold Y.atlas)}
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

/-- **Marked bundles over the parts with given punctures** make up a marked bundle which is
isomorphic to that of `m` without the points. -/
theorem areIsomorphicOver (haf : Official.IsFree a) (hdf : Official.IsFree d)
    (hcX : X.IsConical hX N₀ q₁ e₁ r₁ O₁ C₁ ν) (hcY : Y.IsConical hY N₀ q₂ e₂ r₂ O₂ C₂ ν)
    (hcZ : Z.IsConical hZ N₀ (Sum.elim (h.isPart_early.map ∘ q₁) (h.isPart_late.map ∘ q₂)) e r O C
      ν)
    (hm₁ : h.isPart_early.IsRestriction m₁ m) (hm₂ : h.isPart_late.IsRestriction m₂ m)
    (hm₃ : IsPiece.IsProduct (N' := markedSlice b.metric b.isOriented hb β) h.isPiece_middle m)
    (hW₁ : W₁.IsReindexed m₁.ends (Equiv.sumComm _ _))
    (hW₂ : W₂.IsReindexed m₂.ends (Equiv.refl _)) (p₁ : Puncture V₁ W₁ j₁ q₁ K₁)
    (p₂ : Puncture V₂ W₂ j₂ q₂ K₂) (hmC₁ : ∀ x, 0 < m₁.ends.time x → x ∈ C₁)
    (hWC₁ : ∀ x, 0 < W₁.time x → x ∈ C₁) (hmC₂ : ∀ x, 0 < m₂.ends.time x → x ∈ C₂)
    (hWC₂ : ∀ x, 0 < W₂.time x → x ∈ C₂) {y₁ : MarkedConnection X.atlas U₁ w₁}
    {y₂ : MarkedConnection Y.atlas U₂ w₂} {hyα : X.left.IsAsymptotic y₁ α (Iic (-1))}
    {hyβ : X.right.IsAsymptotic y₁ β (Ici 2)} {hyβ' : Y.left.IsAsymptotic y₂ β (Iic (-1))}
    {hyγ : Y.right.IsAsymptotic y₂ γ (Ici 2)}
    {n₁ : (X.bifoldEnds ha hb hyα hyβ).Model X.isOriented hX (X.sliceTerm ha hb T T') 1}
    {n₂ : (Y.bifoldEnds hb hd hyβ' hyγ).Model Y.isOriented hY (Y.sliceTerm hb hd T' T'') 1}
    (hn₁ : IsFilling q₁ K₁ W₁ j₁ V₁ n₁ hmC₁ hWC₁) (hn₂ : IsFilling q₂ K₂ W₂ j₂ V₂ n₂ hmC₂ hWC₂)
    (hy : h.IsJoined y₁ β y₂ c') (hm : m'.frame.IsIdentification m.frame (.refl _)) :
    m'.ends.AreIsomorphicOver m.ends (Z.endGroup ha hd α γ) O := by
  -- the bundles over the parts are isomorphic without the points
  obtain ⟨p₁'⟩ := hn₁.nonempty_puncture
  obtain ⟨p₂'⟩ := hn₂.nonempty_puncture
  obtain ⟨u₁, b₁, hu₁, hu₁'⟩ := exists_isBundleMap_of_puncture hcX.mem_iff
    hn₁.isRelative.isIdentification_frame p₁ p₁'
  obtain ⟨u₂, b₂, hu₂, hu₂'⟩ := exists_isBundleMap_of_puncture hcY.mem_iff
    hn₂.isRelative.isIdentification_frame p₂ p₂'
  -- the joined bundle
  obtain ⟨n, hn1, hn2, hn3⟩ := hy.exists_model (hα := hα') (hγ := hγ') (T := T) (T'' := T'')
    (hZ := hZ) n₁ n₂ one_pos le_rfl
  obtain ⟨n', hn', hnm⟩ :
      ∃ n' : (Z.bifoldEnds ha hd hα' hγ').Model Z.isOriented hZ (Z.sliceTerm ha hd T T'') 1,
        n.AgreesOn n' isOpen_univ ∧ n'.frame.IsIdentification m.frame (.refl _) :=
    BifoldEnds.Model.exists_isIdentification (D := Z.bifoldEnds ha hd hα hγ)
      (hQ := (Z.bifoldEnds ha hd hα' hγ').isPullBack) n m
  have hn'3 :
      IsPiece.IsProduct (N' := markedSlice b.metric b.isOriented hb β) h.isPiece_middle n' :=
    ⟨(hn3.agreesAlong.trans hn'.agreesAlong).of_eqOn (fun q hq => ⟨hq, mem_univ _⟩) fun _ _ => rfl,
      fun hσ hq => (hn'.readSection_eq hσ (mem_univ _)).trans (hn3.readSection_map hσ hq)⟩
  obtain ⟨W₁', hW₁'⟩ := n₁.ends.exists_isReindexed (Equiv.sumComm (Fin 1) (Fin 1)) (N' :=
    Sum.elim (fun _ : Fin 1 => (markedSlice b.metric b.isOriented hb β).datum T')
      fun _ : Fin 1 => (markedSlice a.metric a.isOriented ha α).datum T)
    (ε' := Sum.elim (fun _ => 1) fun _ => -1) (by rintro (k | k) <;> rfl)
      (by rintro (k | k) <;> rfl)
  obtain ⟨W₂', hW₂'⟩ := n₂.ends.exists_isReindexed (Equiv.refl (Fin 1 ⊕ Fin 1)) (N' :=
    Sum.elim (fun _ : Fin 1 => (markedSlice b.metric b.isOriented hb β).datum T')
      fun _ : Fin 1 => (markedSlice d.metric d.isOriented hd γ).datum T'')
    (ε' := Sum.elim (fun _ => -1) fun _ => 1) (by rintro (k | k) <;> rfl)
      (by rintro (k | k) <;> rfl)
  have h1 := Composite.isJoin hm₁ hm₂ hm₃ hW₁ hW₂
  have h2 := Composite.isJoin (hn1.of_agreesOn hn' fun _ => mem_univ _)
    (hn2.of_agreesOn hn' fun _ => mem_univ _) hn'3 hW₁' hW₂'
  -- far out on the parts nothing changes
  have hK₁ {x : Bifold X.atlas} (hx : 0 < W₁.time x) : u₁ x = .refl ℝ ℍ[ℝ] :=
    hu₁' x fun h => (p₁.time_nonpos h).not_gt hx
  have hK₂ {x : Bifold Y.atlas} (hx : 0 < W₂.time x) : u₂ x = .refl ℝ ℍ[ℝ] :=
    hu₂' x fun h => (p₂.time_nonpos h).not_gt hx
  have hO₁ (x : Bifold X.atlas) : x ∈ O₁ ↔ h.isPart_early.map x ∈ O := by
    rw [hcX.mem_iff, hcZ.mem_iff, Sum.forall]
    refine ⟨fun hx => ⟨fun i hi => hx i ?_, fun i hi => ?_⟩, fun hx i hi => hx.1 i (congrArg _ hi)⟩
    · exact h.isPart_early.map.injOn (mem_univ _) (mem_univ _) hi
    · exact disjoint_left.1 h1.disjoint (h.isPart_early.map.map_source (mem_univ x))
        (hi ▸ h.isPart_late.map.map_source (mem_univ _))
  have hO₂ (x : Bifold Y.atlas) : x ∈ O₂ ↔ h.isPart_late.map x ∈ O := by
    rw [hcY.mem_iff, hcZ.mem_iff, Sum.forall]
    refine ⟨fun hx => ⟨fun i hi => ?_, fun i hi => hx i ?_⟩, fun hx i hi => hx.2 i (congrArg _ hi)⟩
    · exact disjoint_right.1 h1.disjoint (h.isPart_late.map.map_source (mem_univ x))
        (hi ▸ h.isPart_early.map.map_source (mem_univ _))
    · exact h.isPart_late.map.injOn (mem_univ _) (mem_univ _) hi
  obtain ⟨u, b, hu, hu1, hu2⟩ := h1.exists_isBundleMap h2 hnm hO₁ hO₂ hu₁ hu₂ (r := 0)
    (fun k t ht y => hK₁ (time_pos W₁ (.inl k) (p := (t, y)) (show 0 < 1 * t by linarith)))
    (fun k t ht y => hK₂ (time_pos W₂ (.inl k) (p := (-t, y)) (show 0 < -1 * -t by linarith)))
  -- the ends of the whole are ends of the parts
  have h3 (x : Bifold Z.atlas) (hx : 0 < n'.ends.time x) :
      (∃ y, 0 < W₁.time y ∧ h.isPart_early.map y = x) ∨
        ∃ y, 0 < W₂.time y ∧ h.isPart_late.map y = x := by
    obtain ⟨k | k, p, hp, rfl⟩ := n'.ends.isEndSystem.exists_map_eq hx
    · have h4 : 0 < -1 * p.1 := ((n'.ends.endAt (.inl k)).mem_source_map p).1 hp
      exact .inl ⟨_, hW₁.time_eq ▸ time_pos m₁.ends (.inl k) h4,
        (Composite.endAt_left one_pos k (by linarith)).symm⟩
    · have h4 : 0 < 1 * p.1 := ((n'.ends.endAt (.inr k)).mem_source_map p).1 hp
      exact .inr ⟨_, hW₂.time_eq ▸ time_pos m₂.ends (.inr k) h4,
        (Composite.endAt_right one_pos k (by linarith)).symm⟩
  have h4 : n'.ends.AreIsomorphicOver m.ends (Z.endGroup ha hd α γ) O := by
    refine areIsomorphicOver_of_isBundleMap (fun k p hp => (n'.map_eq k p hp).trans
      (m.map_eq k p hp).symm) (fun x hx => ?_) hu fun x hx hx' => ?_
    · exact (hcZ.mem_iff x).2 fun i hi => hcZ.notMem i
        (hi ▸ hcZ.isMarkedRegion.mem_of_time_pos zero_le_one n' hx)
    · obtain ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩ := h3 x hx
      · obtain ⟨e, W, he⟩ := hm₁.agreesAlong.isCovered y (mem_univ _)
        exact (hu1 y ((he.mem_regular_iff he.lift_mem_source).1 (he.apply_lift.symm ▸ hx'))).trans
          (hK₁ hy)
      · obtain ⟨e, W, he⟩ := hm₂.agreesAlong.isCovered y (mem_univ _)
        exact (hu2 y ((he.mem_regular_iff he.lift_mem_source).1 (he.apply_lift.symm ▸ hx'))).trans
          (hK₂ hy)
  refine AreIsomorphicOver.trans (AreIsomorphic.areIsomorphicOver ?_ O) h4
  refine (sameBundle_iff_areIsomorphic hcZ.isMarkedRegion haf hdf m' n' ?_).1 (.refl c')
  simpa using hm.trans hnm.symm

end FurtherProofs.FoamMaps.Composite
