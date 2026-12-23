/-
Marked bundles over a composite of cobordisms which are isomorphic without some points.
-/
import Canon.Lemmas.FurtherProofs.FoamMaps.ExistsJoined
import Canon.Lemmas.FurtherProofs.FoamMaps.JoinedEntries
import Canon.Lemmas.FurtherProofs.FoamMaps.JoinedModels
import Canon.Lemmas.FurtherProofs.FoamMaps.StaticJoined
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.JoinedChange
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.PartMaps
import Canon.Lemmas.FurtherProofs.Orbifold.Official.SameFrames
import Canon.Lemmas.FurtherProofs.Orbifold.Puncture.RelatedPunctures
import Canon.Lemmas.FurtherProofs.Webs.FilledBundles
import Canon.Lemmas.FurtherProofs.Webs.SameBundles

/-!
# Marked bundles over a composite and over its parts

A marked bundle over a composite of two cobordisms which is isomorphic to a given one without the
tetrahedral points consists of marked bundles over the parts.  These may be chosen with the same
bundles as the given ones after the points are replaced by ends.

## Main result

* `FurtherProofs.FoamMaps.Composite.exists_isFilling`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set TopologicalSpace InstantonWeb FurtherProofs.Orbifold FurtherProofs.Orbifold.Official
open FurtherProofs.Orbifold.OrbifoldSpace (regular lift)

noncomputable section

namespace FurtherProofs.FoamMaps.Composite

open QuaternionBundle.Ends InstantonWeb.CylinderCobordism

attribute [local instance] borel

section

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
  {ι₁ ι₂ : Type} [Finite ι₁] [Finite ι₂] {N₀ : ModTwoSlice} {ν : ℕ} {q₁ : ι₁ → Bifold X.atlas}
  {q₂ : ι₂ → Bifold Y.atlas}
  {e : ι₁ ⊕ ι₂ → OpenPartialHomeomorph (ℝ × N₀.datum.Slice) (Bifold Z.atlas)} {r : ι₁ ⊕ ι₂ → ℝ}
  {e₁ : ι₁ → OpenPartialHomeomorph (ℝ × N₀.datum.Slice) (Bifold X.atlas)} {r₁ : ι₁ → ℝ}
  {e₂ : ι₂ → OpenPartialHomeomorph (ℝ × N₀.datum.Slice) (Bifold Y.atlas)} {r₂ : ι₂ → ℝ}
  {O : Opens (Bifold Z.atlas)} {O₁ : Opens (Bifold X.atlas)} {O₂ : Opens (Bifold Y.atlas)}
  {C K : Set (Bifold Z.atlas)} {C₁ K₁ : Set (Bifold X.atlas)} {C₂ K₂ : Set (Bifold Y.atlas)}
  {j : OpenPartialHomeomorph O (Bifold Z.atlas)} {j₁ : OpenPartialHomeomorph O₁ (Bifold X.atlas)}
  {j₂ : OpenPartialHomeomorph O₂ (Bifold Y.atlas)} {T₀ : MetricFrame 𝓘(ℝ, Coord 4) O 4}
  {F₀ : QuaternionBundle T₀} {T₁' : MetricFrame 𝓘(ℝ, Coord 4) O₁ 4} {F₁' : QuaternionBundle T₁'}
  {T₂' : MetricFrame 𝓘(ℝ, Coord 4) O₂ 4} {F₂' : QuaternionBundle T₂'}
  {W₀ : F₀.Ends (Sum.elim (fun e => (Z.slices ha hd α γ e).datum (Z.sliceTerm ha hd T T'' e))
    fun _ : ι₁ ⊕ ι₂ => N₀.datum) (Sum.elim (Sum.elim (fun _ => -1) fun _ => 1) fun _ => 1)}
  {V₁ : F₁'.Ends (Sum.elim
    (Sum.elim (fun _ : Fin 1 => (markedSlice b.metric b.isOriented hb β).datum T')
      fun _ : Fin 1 => (markedSlice a.metric a.isOriented ha α).datum T) fun _ : ι₁ => N₀.datum)
    (Sum.elim (Sum.elim (fun _ => 1) fun _ => -1) fun _ => 1)}
  {V₂ : F₂'.Ends (Sum.elim
    (Sum.elim (fun _ : Fin 1 => (markedSlice b.metric b.isOriented hb β).datum T')
      fun _ : Fin 1 => (markedSlice d.metric d.isOriented hd γ).datum T'') fun _ : ι₂ => N₀.datum)
    (Sum.elim (Sum.elim (fun _ => -1) fun _ => 1) fun _ => 1)}
  (haf : Official.IsFree a) (hdf : Official.IsFree d)
  (hcX : X.IsConical hX N₀ q₁ e₁ r₁ O₁ C₁ ν) (hcY : Y.IsConical hY N₀ q₂ e₂ r₂ O₂ C₂ ν)
  (hcZ : Z.IsConical hZ N₀ (Sum.elim (h.isPart_early.map ∘ q₁) (h.isPart_late.map ∘ q₂)) e r O C ν)
  (hm₁ : h.isPart_early.IsRestriction m₁ m)
  (hm₂ : h.isPart_late.IsRestriction m₂ m)
  (hm₃ : IsPiece.IsProduct (N' := markedSlice b.metric b.isOriented hb β) h.isPiece_middle m)
  (hW₁ : W₁.IsReindexed m₁.ends (Equiv.sumComm _ _)) (hW₂ : W₂.IsReindexed m₂.ends (Equiv.refl _))
  (p : Puncture W₀ m.ends j (Sum.elim (h.isPart_early.map ∘ q₁) (h.isPart_late.map ∘ q₂)) K)
  (p₁ : Puncture V₁ W₁ j₁ q₁ K₁) (p₂ : Puncture V₂ W₂ j₂ q₂ K₂)
  (hCK₁ : Disjoint C₁ K₁) (hCK₂ : Disjoint C₂ K₂)
  (hK₁ : Disjoint C₁ (h.isPart_early.map ⁻¹' K)) (hK₂ : Disjoint C₂ (h.isPart_late.map ⁻¹' K))
  (hK : ∀ y, h.isPiece_middle.map (0, y) ∉ K)
  (hmC₁ : ∀ x, 0 < m₁.ends.time x → x ∈ C₁) (hWC₁ : ∀ x, 0 < W₁.time x → x ∈ C₁)
  (hmC₂ : ∀ x, 0 < m₂.ends.time x → x ∈ C₂) (hWC₂ : ∀ x, 0 < W₂.time x → x ∈ C₂)

include haf hdf hcX hcY hcZ hm₁ hm₂ hm₃ hW₁ hW₂ p p₁ p₂ hCK₁ hCK₂ hK₁ hK₂ hK

/-- **A marked bundle over the composite which is isomorphic to that of `m` without the points**
consists of marked bundles over the parts with given punctures. -/
theorem exists_isFilling (hT : m'.frame.IsIdentification m.frame (.refl _))
    (hm' : m'.ends.AreIsomorphicOver m.ends (Z.endGroup ha hd α γ) O) :
    ∃ (y₁ : MarkedConnection X.atlas U₁ w₁) (y₂ : MarkedConnection Y.atlas U₂ w₂)
      (y : MarkedConnection Z.atlas U₃ w₃) (hyα : X.left.IsAsymptotic y₁ α (Iic (-1)))
      (hyβ : X.right.IsAsymptotic y₁ β (Ici 2)) (hyβ' : Y.left.IsAsymptotic y₂ β (Iic (-1)))
      (hyγ : Y.right.IsAsymptotic y₂ γ (Ici 2))
      (n₁ : (X.bifoldEnds ha hb hyα hyβ).Model X.isOriented hX (X.sliceTerm ha hb T T') 1)
      (n₂ : (Y.bifoldEnds hb hd hyβ' hyγ).Model Y.isOriented hY (Y.sliceTerm hb hd T' T'') 1),
      IsFilling q₁ K₁ W₁ j₁ V₁ n₁ hmC₁ hWC₁ ∧ IsFilling q₂ K₂ W₂ j₂ V₂ n₂ hmC₂ hWC₂ ∧
        h.IsJoined y₁ β y₂ y ∧ c'.SameBundle y := by
  have hl := hcZ.isLink
  have hKD {x} (hx : x ∉ K) : x ∈ (interior K)ᶜ := fun h => hx (interior_subset h)
  -- the bundle with the same puncture, and its parts
  obtain ⟨T₃, F, hF, hW, ⟨p'⟩, hi⟩ := hm'.exists_isRelative p (fun _ => hl.term_eq_zero)
    (fun _ => hl.subsingleton) hT (hcZ.isConeAt m'.isConnection m'.isIsometry m'.isBundleMap)
      hcZ.mem_iff
  have hJ := (isJoin hm₁ hm₂ hm₃ hW₁ hW₂).restrOpen p.isClosed.isOpen_compl fun _ y => hK y
  obtain ⟨T₄, F₁, hF₁, T₅, F₂, hF₂, hJ'⟩ := hJ.exists_isRelative isOpen_interior.isClosed_compl
    (fun _ x hx => hKD hx.1) hF (fun x hx => hKD (disjoint_left.1 hK₁ (hWC₁ x hx)))
      fun x hx => hKD (disjoint_left.1 hK₂ (hWC₂ x hx))
  -- the parts are isomorphic to the given ones without the points
  obtain ⟨U, b, hU, hUK⟩ := exists_isBundleMap_of_puncture hcZ.mem_iff
    hF.isIdentification_frame p p'
  have hne (x : Bifold X.atlas) (y : Bifold Y.atlas) : h.isPart_early.map x ≠ h.isPart_late.map y :=
    fun e => ((h.early_lt_middle _).trans (h.middle_lt_late _)).ne (congrArg Prod.fst e)
  obtain ⟨V₁, v₁, hV₁, hVU₁⟩ := hU.exists_isBundleMap_part hF₁.isIdentification_frame
    hm₁.agreesAlong hJ'.agreesAlong_left hJ'.source_left (O₁ := O₁) fun x hx =>
      (hcZ.mem_iff _).2 <| Sum.rec (fun i e => (hcX.mem_iff x).1 hx i
        (h.isPart_early.map.injOn trivial trivial e)) fun i e => hne _ _ e
  obtain ⟨V₂, v₂, hV₂, hVU₂⟩ := hU.exists_isBundleMap_part hF₂.isIdentification_frame
    hm₂.agreesAlong hJ'.agreesAlong_right hJ'.source_right (O₁ := O₂) fun x hx =>
      (hcZ.mem_iff _).2 <| Sum.rec (fun i e => hne _ _ e.symm) fun i e => (hcY.mem_iff x).1 hx i
        (h.isPart_late.map.injOn trivial trivial e)
  -- so they are isomorphic to those of marked connections
  obtain ⟨y₁, hyα, hyβ, n₁, R₁, r₁, hn₁, hR₁, hRV₁⟩ := hcX.exists_isFilling_of_isBundleMap
    zero_le_one hmC₁ hWC₁ p₁ hCK₁ (hF₁.mono fun x hx => hKD (disjoint_left.1 hK₁ hx)) hV₁
  obtain ⟨y₂, hyβ', hyγ, n₂, R₂, r₂, hn₂, hR₂, hRV₂⟩ := hcY.exists_isFilling_of_isBundleMap
    zero_le_one hmC₂ hWC₂ p₂ hCK₂ (hF₂.mono fun x hx => hKD (disjoint_left.1 hK₂ hx)) hV₂
  -- the joined marked connection
  obtain ⟨y, hy⟩ := h.exists_isJoined (c₁ := y₁) (β := β) (c₂ := y₂) ⟨hyβ.1, hyβ.2.1, hyβ.2.2.1⟩
    ⟨hyβ'.1, hyβ'.2.1, hyβ'.2.2.1⟩
  obtain ⟨B, hy, hyα₀, hyγ₀⟩ := hy.exists_isAsymptotic_withForm ⟨hyα.1, hyα.2.1, hyα.2.2.1⟩
    ⟨hyγ.1, hyγ.2.1, hyγ.2.2.1⟩
  obtain ⟨n₀, h1, h2, h3⟩ :=
    hy.exists_model (hα := hyα₀) (hγ := hyγ₀) (hZ := hZ) (T := T) (T'' := T'') n₁ n₂ one_pos le_rfl
  obtain ⟨n, h4, h5⟩ : ∃ n : (Z.bifoldEnds ha hd hyα₀ hyγ₀).Model Z.isOriented hZ
      (Z.sliceTerm ha hd T T'') 1, n₀.AgreesOn n isOpen_univ ∧
        n.frame.IsIdentification m.frame (.refl _) :=
    BifoldEnds.Model.exists_isIdentification (D := Z.bifoldEnds ha hd hα hγ)
      (hQ := (Z.bifoldEnds ha hd hyα₀ hyγ₀).isPullBack) n₀ m
  replace h1 := h1.of_agreesOn h4 fun _ => mem_univ _
  replace h2 := h2.of_agreesOn h4 fun _ => mem_univ _
  replace h3 : h.isPiece_middle.IsProduct n :=
    ⟨(h3.agreesAlong.trans h4.agreesAlong).of_eqOn (fun _ h => ⟨h, trivial⟩) fun _ _ => rfl,
      fun hσ hq => (h4.readSection_eq hσ (mem_univ _)).trans (h3.readSection_map hσ hq)⟩
  have h6 := (isJoin h1 h2 h3 (hn₁.ends_eq ▸ hn₁.isRelative.isReindexed hW₁ hWC₁ hmC₁)
    (hn₂.ends_eq ▸ hn₂.isRelative.isReindexed hW₂ hWC₂ hmC₂)).restrOpen p.isClosed.isOpen_compl
      fun _ y => hK y
  -- the isomorphisms of the parts are the identity on the ends
  have h7 {x : Bifold X.atlas} (hx : x ∈ C₁) (hxr : lift x ∈ (regular : Set (Over X.atlas))) :
      R₁ x = .refl ℝ ℍ[ℝ] := by
    rw [hRV₁ x (disjoint_left.1 hCK₁ hx) hxr,
      hVU₁ x ((hcX.mem_iff x).2 fun i e => hcX.notMem i (e ▸ hx)) hxr,
      hUK _ (disjoint_left.1 hK₁ hx)]
  have h8 {x : Bifold Y.atlas} (hx : x ∈ C₂) (hxr : lift x ∈ (regular : Set (Over Y.atlas))) :
      R₂ x = .refl ℝ ℍ[ℝ] := by
    rw [hRV₂ x (disjoint_left.1 hCK₂ hx) hxr,
      hVU₂ x ((hcY.mem_iff x).2 fun i e => hcY.notMem i (e ▸ hx)) hxr,
      hUK _ (disjoint_left.1 hK₂ hx)]
  have h9 : T₃.IsIdentification n.frame (.refl _) := by
    simpa using hF.isIdentification_frame.trans h5.symm
  have h10 (k : Fin 1) (t : ℝ) (ht : 0 < t) (y) : R₁ ((W₁.endAt (.inl k)).map (t, y)) =
      .refl ℝ ℍ[ℝ] := by
    have ht' : 0 < (1 : ℝ) * t := by rwa [one_mul]
    refine QuaternionBundle.EndAt.eq_refl_of_regular
      (e := (hF₁.ends W₁ fun x hx => hKD (disjoint_left.1 hK₁ (hWC₁ x hx))).endAt (.inl k))
      (e' := (hn₁.isRelative.ends W₁ hWC₁).endAt (.inl k)) hR₁ ht'
        (fun _ => .of_forall fun _ => rfl) (fun y => h7 (hWC₁ _ ?_)) y
    exact (W₁.time_map (.inl k) (p := (t, y)) ht').symm ▸ ht'
  have h11 (k : Fin 1) (t : ℝ) (ht : 0 < t) (y) : R₂ ((W₂.endAt (.inl k)).map (-t, y)) =
      .refl ℝ ℍ[ℝ] := by
    have ht' : 0 < (-1 : ℝ) * -t := by rwa [neg_one_mul, neg_neg]
    refine QuaternionBundle.EndAt.eq_refl_of_regular
      (e := (hF₂.ends W₂ fun x hx => hKD (disjoint_left.1 hK₂ (hWC₂ x hx))).endAt (.inl k))
      (e' := (hn₂.isRelative.ends W₂ hWC₂).endAt (.inl k)) hR₂ ht'
        (fun _ => .of_forall fun _ => rfl) (fun y => h8 (hWC₂ _ ?_)) y
    exact (W₂.time_map (.inl k) (p := (-t, y)) ht').symm ▸ ht'
  obtain ⟨Q, v, hQ, hQ₁, hQ₂⟩ := h6.exists_isBundleMap hJ' h9 (O := ⊤) (O₁ := ⊤) (O₂ := ⊤)
    (fun _ => .rfl) (fun _ => .rfl) (U₁ := R₁) (b₁ := r₁) (U₂ := R₂) (b₂ := r₂)
      (by
        convert hR₁
        exact OpenPartialHomeomorph.ofSet_univ_eq_refl)
      (by
        convert hR₂
        exact OpenPartialHomeomorph.ofSet_univ_eq_refl) h10 h11
  replace hQ : F.IsBundleMap n.bundle (.refl _) Q (fun _ => 1) v := by
    convert hQ
    exact OpenPartialHomeomorph.ofSet_univ_eq_refl.symm
  have h12 (k) (p : ℝ × (Z.slices ha hd α γ k).Slice)
      (hp : 0 < (Sum.elim (fun _ => -1) fun _ => 1 : Fin 1 ⊕ Fin 1 → ℝ) k * p.1) :
      (m.ends.endAt k).map p = (n.ends.endAt k).map p :=
    (m.map_eq k p hp).trans (n.map_eq k p hp).symm
  have h13 : (hF.ends m.ends hW).AreIsomorphic n.ends (Z.endGroup ha hd α γ) := by
    refine ⟨Q, v, hQ, 0, fun k t ht => ⟨fun y => h12 k (t, y) ht, ?_⟩⟩
    have h14 (y) : Q ((m.ends.endAt k).map (t, y)) = .refl ℝ ℍ[ℝ] := by
      refine QuaternionBundle.EndAt.eq_refl_of_regular (e := (hF.ends m.ends hW).endAt k)
        (e' := n.ends.endAt k) hQ ht (fun y => ?_) (fun y hy => ?_) y
      · exact ((continuous_const.mul continuous_fst).tendsto _ |>.eventually
          (lt_mem_nhds ht)).mono (h12 k)
      · obtain k | k := k
        · have h15 := endAt_left (h := h) (m₁ := m₁) (m := m) one_pos k (p := (t, y))
            (by linarith [show 0 < -1 * t from ht])
          have h16 := (hm₁.agreesAlong.isPositive.lift_mem_regular_iff trivial).1
            ((congrArg (lift · ∈ (regular : Set (Over Z.atlas))) h15).mp hy)
          refine (congrArg Q h15).trans ((hQ₁ _ h16).trans (h7 (hmC₁ _ ?_) h16))
          exact (m₁.ends.time_map (.inl k) (p := (t, y)) ht).symm ▸ ht
        · have h15 := endAt_right (h := h) (m₂ := m₂) (m := m) one_pos k (p := (t, y))
            (by linarith [show 0 < 1 * t from ht])
          have h16 := (hm₂.agreesAlong.isPositive.lift_mem_regular_iff trivial).1
            ((congrArg (lift · ∈ (regular : Set (Over Z.atlas))) h15).mp hy)
          refine (congrArg Q h15).trans ((hQ₂ _ h16).trans (h8 (hmC₂ _ ?_) h16))
          exact (m₂.ends.time_map (.inr k) (p := (t, y)) ht).symm ▸ ht
    have h15 : (fun y => Q ((m.ends.endAt k).map (t, y))) = 1 := funext h14
    exact h15 ▸ one_mem _
  have ⟨_, _, h14, _⟩ := hi.trans h13
  exact ⟨y₁, y₂, y.withForm B, hyα, hyβ, hyβ', hyγ, n₁, n₂, hn₁, hn₂, hy,
    (sameBundle_iff_areIsomorphic hcZ.isMarkedRegion haf hdf m' n
      (h14.isIdentification_frame fun _ _ => rfl)).2 (hi.trans h13)⟩

end

end FurtherProofs.FoamMaps.Composite
