/-
Instantons on a composite of foams with tetrahedral points and pairs of instantons on its parts.
-/
import Canon.Lemmas.FurtherProofs.FoamMaps.ExistsFilling
import Canon.Lemmas.FurtherProofs.FoamMaps.JoinedFillings
import Canon.Lemmas.FurtherProofs.FoamMaps.OuterAutomorphisms
import Canon.Lemmas.FurtherProofs.FoamMaps.OuterEntries
import Canon.Lemmas.FurtherProofs.Orbifold.Puncture.FinitePairs
import Canon.Lemmas.FurtherProofs.Orbifold.Puncture.OrbitPairs
import Canon.Lemmas.FurtherProofs.Webs.ConicalChainLaw
import Canon.Lemmas.FurtherProofs.Webs.ExistsFilling
import Canon.Lemmas.FurtherProofs.Webs.OuterEntries

/-!
# Bundles over a composite without the tetrahedral points

A bundle over a composite of two foams without its tetrahedral points is that of many marked
bundles.  The number of instantons on all of them is homotopic to the number of pairs of instantons
on the two foams which make up such a marked bundle.

## Main result

* `FurtherProofs.FoamMaps.Composite.exists_homotopy_of_puncture`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set TopologicalSpace InstantonWeb FurtherProofs.Orbifold FurtherProofs.Orbifold.Official
open FurtherProofs.InstantonKnot (AllAvoid)
open OrbifoldSpace QuaternionBundle.Ends InstantonWeb.CylinderCobordism

noncomputable section

namespace FurtherProofs.FoamMaps.Composite

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] {T T' : MetricFrame I M 4} {F : QuaternionBundle T}
  {F' : QuaternionBundle T'} {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ} {W : F.Ends N ε}
  {G : ∀ k, Subgroup ((N k).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])} {O : Opens M} {ι : Type*}
  {N₀ : ι → SliceDatum J} {q : ι → M} {K C : Set M} {T₀ : MetricFrame I O 4}
  {F₀ : QuaternionBundle T₀} {W₀ : F₀.Ends (Sum.elim N N₀) (Sum.elim ε fun _ => 1)}
  {j : OpenPartialHomeomorph O M}

/-- Bundles with the same puncture and the same ends are isomorphic without the points. -/
private theorem areIsomorphicOver_of_puncture (h : F'.IsRelative F C)
    (hW : ∀ x, 0 < W.time x → x ∈ C) (hO : ∀ x, x ∈ O ↔ ∀ i, x ≠ q i) (p : Puncture W₀ W j q K)
    (p' : Puncture W₀ (h.ends W hW) j q K) : (h.ends W hW).AreIsomorphicOver W G O := by
  obtain ⟨U, b, hU, hUK⟩ := exists_isBundleMap_of_puncture hO h.isIdentification_frame p p'
  refine ⟨U, b, hU, 0, fun k t ht => ⟨fun _ => rfl, ?_⟩⟩
  have h1 : (fun y => U (((h.ends W hW).endAt k).map (t, y))) = 1 := funext fun y => hUK _ fun hy =>
    (p.time_nonpos hy).not_gt (ht.trans_eq (W.time_map k (p := (t, y)) ht).symm)
  exact h1 ▸ one_mem _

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
  {ι₁ ι₂ : Type} [Fintype ι₁] [Fintype ι₂] {N₀ : ModTwoSlice} {q₁ : ι₁ → Bifold X.atlas}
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

section Same

omit [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] [ConnectedSpace M]

variable {κ : Type} [Fintype κ] {x y : κ → MarkedConnection Z.atlas U₃ w₃}
  (hxy : ∀ k, (x k).SameBundle (y k))
include hxy

/-- The instantons on isomorphic marked bundles. -/
private theorem sum_chainMapOn_congr : ∑ k, Z.chainMapOn (x k) = ∑ k, Z.chainMapOn (y k) := by
  have h1 (k) (I : Z.Triple) : Z.IsOn (x k) I ↔ Z.IsOn (y k) I :=
    ⟨(hxy k).symm.trans, (hxy k).trans⟩
  simp only [CylinderCobordism.chainMapOn, h1]

/-- The pairs of instantons which make up isomorphic marked bundles. -/
private theorem sum_joined_congr : ∑ k, h.chainMapOn (x k) = ∑ k, h.chainMapOn (y k) := by
  have h1 (k) {s t u} (q : X.ModuliSpace s t) (q' : Y.ModuliSpace t u) :
      h.JoinOn (x k) q q' ↔ h.JoinOn (y k) q q' :=
    ⟨.of_sameBundle (hxy k).symm, .of_sameBundle (hxy k)⟩
  simp only [Composite.chainMapOn, h1]

end Same

/-- All components of a cobordism have ends. -/
private theorem exists_time_pos
    (m : (X.bifoldEnds ha hb hα₁ hβ₁).Model X.isOriented hX (X.sliceTerm ha hb T T') 1)
    {V : Set (Bifold X.atlas)} (hV : IsClopen V) (hV' : V.Nonempty) :
    ∃ y ∈ V, 0 < m.ends.time y := by
  have : PreconnectedSpace (Bifold X.atlas) := inferInstanceAs (PreconnectedSpace (ℝ × M))
  obtain ⟨x⟩ := ‹ConnectedSpace M›.toNonempty
  rw [hV.eq_univ hV']
  have h1 : 1 + 1 < 1 * (3 : ℝ) := by norm_num
  exact ⟨_, mem_univ _, (m.time_collar_pos_iff zero_le_one (.inr 0) (p := (3, x))
    ((le_add_of_nonneg_right zero_le_one).trans_lt h1)).2 h1⟩

section Region

variable {C : Set (Bifold Z.atlas)} {B : Set M}
  (hCB : ∀ s ∈ Ioo (-1 : ℝ) 1, ∀ y, (h.middle s, y) ∈ (C : Set (ℝ × M)) ↔ y ∈ B)
include hCB

/-- The marked region on the first half of the neck. -/
private theorem neck_left_mem_iff {t : ℝ} (ht : 0 < t) (y : M) :
    h.isPart_early.map ((m₁.ends.endAt (.inr 0)).map (t, y)) ∈ C ↔ y ∈ B := by
  have h1 : (1 + t)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have h2 : 0 < (1 + t)⁻¹ := inv_pos.2 (by linarith)
  exact (iff_of_eq (congrArg (· ∈ C) (neck_left m₁ 0 ht y))).trans
    (hCB _ ⟨by linarith, by linarith⟩ y)

/-- The marked region on the second half of the neck. -/
private theorem neck_right_mem_iff {t : ℝ} (ht : 0 < t) (y : M) :
    h.isPart_late.map ((m₂.ends.endAt (.inl 0)).map (-t, y)) ∈ C ↔ y ∈ B := by
  have h1 : (1 + t)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have h2 : 0 < (1 + t)⁻¹ := inv_pos.2 (by linarith)
  exact (iff_of_eq (congrArg (· ∈ C) (neck_right m₂ 0 ht y))).trans (hCB _ ⟨by linarith, h1⟩ y)

/-- The marked region on the neck of a composite. -/
private theorem preimage_eq (hW₁ : W₁.IsReindexed m₁.ends (Equiv.sumComm _ _))
    (hW₂ : W₂.IsReindexed m₂.ends (Equiv.refl _)) {φ : Bifold b.atlas → Bifold Z.atlas}
    (hφ : φ ∈ neckSlices W₁ W₂ h.isPart_early.map h.isPart_late.map
      (fun _ => h.isPiece_middle.map) 0) : φ ⁻¹' C = B := by
  obtain rfl | ⟨t, ht, rfl | rfl⟩ := hφ
  · exact Set.ext fun y => hCB 0 (by norm_num) y
  · refine Set.ext fun y => Iff.trans (iff_of_eq (congrArg (fun x => h.isPart_early.map x ∈ C) ?_))
      (neck_left_mem_iff (m₁ := m₁) hCB ht y)
    exact congrArg (fun e => e.map (t, y)) (eq_of_heq (hW₁.endAt_heq (.inl 0)))
  · refine Set.ext fun y => Iff.trans (iff_of_eq (congrArg (fun x => h.isPart_late.map x ∈ C) ?_))
      (neck_right_mem_iff (m₂ := m₂) hCB ht y)
    exact congrArg (fun e => e.map (-t, y)) (eq_of_heq (hW₂.endAt_heq (.inl 0)))

/-- The first part is perturbed in the marked region only. -/
private theorem region_subset_left
    (m : (Z.bifoldEnds ha hd hα hγ).Model Z.isOriented hZ (Z.sliceTerm ha hd T T'') 1)
    (hC : Z.IsMarkedRegion C) {r : ℝ} (hr : 0 < r) :
    m₁.ends.region r (Sum.rec (fun _ => univ) fun _ => B) ⊆ h.isPart_early.map ⁻¹' C := by
  rintro _ ⟨_, ⟨e | e, rfl⟩, ⟨t, y⟩, ⟨ht, hy⟩, rfl⟩
  · have h1 : 0 < -1 * t := hr.trans_le ht
    have h2 := endAt_left (h := h) (m := m) (m₁ := m₁) one_pos e (p := (t, y)) (by linarith)
    exact (congrArg (· ∈ C) h2).mp (hC.mem_of_time_pos zero_le_one m
      (h1.trans_eq (m.ends.time_map (.inl e) (p := (t, y)) h1).symm))
  · have ht : r ≤ 1 * t := ht
    obtain rfl := Subsingleton.elim e 0
    exact (neck_left_mem_iff (m₁ := m₁) hCB (by linarith) y).2 hy

/-- The second part is perturbed in the marked region only. -/
private theorem region_subset_right
    (m : (Z.bifoldEnds ha hd hα hγ).Model Z.isOriented hZ (Z.sliceTerm ha hd T T'') 1)
    (hC : Z.IsMarkedRegion C) {r : ℝ} (hr : 0 < r) :
    m₂.ends.region r (Sum.rec (fun _ => B) fun _ => univ) ⊆ h.isPart_late.map ⁻¹' C := by
  rintro _ ⟨_, ⟨e | e, rfl⟩, ⟨t, y⟩, ⟨ht, hy⟩, rfl⟩
  · have ht : r ≤ -1 * t := ht
    obtain rfl := Subsingleton.elim e 0
    obtain ⟨t, rfl⟩ : ∃ u, t = -u := ⟨-t, (neg_neg t).symm⟩
    exact (neck_right_mem_iff (m₂ := m₂) hCB (by linarith) y).2 hy
  · have h1 : 0 < 1 * t := hr.trans_le ht
    have h2 := endAt_right (h := h) (m := m) (m₂ := m₂) one_pos e (p := (t, y)) (by linarith)
    exact (congrArg (· ∈ C) h2).mp (hC.mem_of_time_pos zero_le_one m
      (h1.trans_eq (m.ends.time_map (.inr e) (p := (t, y)) h1).symm))

end Region

variable (haf : Official.IsFree a) (hbf : Official.IsFree b) (hdf : Official.IsFree d)
  (hcX : X.IsConical hX N₀ q₁ e₁ r₁ O₁ C₁ 2) (hcY : Y.IsConical hY N₀ q₂ e₂ r₂ O₂ C₂ 2)
  (hcZ : Z.IsConical hZ N₀ (Sum.elim (h.isPart_early.map ∘ q₁) (h.isPart_late.map ∘ q₂)) e r O C 2)
  (hj : h.IsJoined c₁ β c₂ c)
  (hm₃ : IsPiece.IsProduct (N' := markedSlice b.metric b.isOriented hb β) h.isPiece_middle m)
  (hW₁ : W₁.IsReindexed m₁.ends (Equiv.sumComm _ _)) (hW₂ : W₂.IsReindexed m₂.ends (Equiv.refl _))
  (p : Puncture W₀ m.ends j (Sum.elim (h.isPart_early.map ∘ q₁) (h.isPart_late.map ∘ q₂)) K)
  (p₁ : Puncture V₁ W₁ j₁ q₁ K₁) (p₂ : Puncture V₂ W₂ j₂ q₂ K₂)
  (hjj : ∀ y, j y = y) (hj₁ : ∀ y, j₁ y = y) (hj₂ : ∀ y, j₂ y = y)
  (hCK : Disjoint C K) (hCK₁ : Disjoint C₁ K₁) (hCK₂ : Disjoint C₂ K₂)
  (hK : ∀ y, h.isPiece_middle.map (0, y) ∉ K)
  (hmC₁ : ∀ x, 0 < m₁.ends.time x → x ∈ C₁) (hWC₁ : ∀ x, 0 < W₁.time x → x ∈ C₁)
  (hmC₂ : ∀ x, 0 < m₂.ends.time x → x ∈ C₂) (hWC₂ : ∀ x, 0 < W₂.time x → x ∈ C₂)
  (hN₀ : IsSlight (𝓡 3) (regular : Set (Cover (𝓡 3) N₀.datum.Slice))ᶜ)
  (hg₁ : X.IsGoodUpTo 0) (hg₂ : Y.IsGoodUpTo 0) (hg : Z.IsGoodUpTo 0) {s₀ : ℝ} (hs₀ : 0 < s₀)
  (h₁ : ∀ s ≤ 1 + s₀, X.leftEnd.cutoff s = 0 ∧ X.leftEnd.bump s = 0 ∧
    X.rightEnd.cutoff s = 0 ∧ X.rightEnd.bump s = 0)
  (h₂ : ∀ s ≤ 1 + s₀, Y.leftEnd.cutoff s = 0 ∧ Y.leftEnd.bump s = 0 ∧
    Y.rightEnd.cutoff s = 0 ∧ Y.rightEnd.bump s = 0)
  (h₃ : ∀ s ≤ 1 + s₀, Z.leftEnd.cutoff s = 0 ∧ Z.leftEnd.bump s = 0 ∧
    Z.rightEnd.cutoff s = 0 ∧ Z.rightEnd.bump s = 0)
  {B : Set M} (hB : IsClosed B) (hXB : AllAvoid X.rightEnd.auxiliary Bᶜ)
  (hYB : AllAvoid Y.leftEnd.auxiliary Bᶜ)
  (hCB : ∀ s ∈ Ioo (-1 : ℝ) 1, ∀ y, (h.middle s, y) ∈ (C : Set (ℝ × M)) ↔ y ∈ B)
  (hT : IsTermOf a.metric a.isOriented ha a.perturbation α.spin α.isConnection T)
  (hT' : IsTermOf b.metric b.isOriented hb b.perturbation β.spin β.isConnection T')
  (hT'' : IsTermOf d.metric d.isOriented hd d.perturbation γ.spin γ.isConnection T'')
  (hN : ∀ e, ((Z.slices ha hd α γ e).datum (Z.sliceTerm ha hd T T'' e)).IsRegularModTwo)
  (hN' : ((markedSlice b.metric b.isOriented hb β).datum T').IsRegularModTwo)
  (hTB : DependsOn T'.majorant.toFun B)
  (hmC : ∀ x, 0 < m.ends.time x → x ∈ C)
  -- the composite without the points
  {i₁ : OpenPartialHomeomorph O₁ O} {i₂ : OpenPartialHomeomorph O₂ O}
  {c' : Fin 1 →
    OpenPartialHomeomorph (ℝ × ((markedSlice b.metric b.isOriented hb β).datum T').Slice) O}
  (hi₁ : ∀ y, j (i₁ y) = h.isPart_early.map y) (hi₂ : ∀ y, j (i₂ y) = h.isPart_late.map y)
  (hc' : ∀ k y, j (c' k (0, y)) = h.isPiece_middle.map (0, y))
  (hVa : ∀ i x, 0 < x.1 →
    h.isPart_early.map (j₁ ((V₁.endAt (.inr i)).map x)) = j ((W₀.endAt (.inr (.inl i))).map x))
  (hVa' : ∀ i x, 0 < x.1 →
    h.isPart_late.map (j₂ ((V₂.endAt (.inr i)).map x)) = j ((W₀.endAt (.inr (.inr i))).map x))
  (hJ : ∀ {V₁' : F₁'.Ends (Sum.elim
      (fun _ : Fin 1 => (markedSlice b.metric b.isOriented hb β).datum T')
        (Sum.elim (fun _ : Fin 1 => (markedSlice a.metric a.isOriented ha α).datum T)
          fun _ : ι₁ => N₀.datum))
      (Sum.elim (fun _ => 1) (Sum.elim (fun _ => -1) fun _ => 1))}
    {V₂' : F₂'.Ends (Sum.elim
      (fun _ : Fin 1 => (markedSlice b.metric b.isOriented hb β).datum T')
        (Sum.elim (fun _ : Fin 1 => (markedSlice d.metric d.isOriented hd γ).datum T'')
          fun _ : ι₂ => N₀.datum))
      (Sum.elim (fun _ => -1) (Sum.elim (fun _ => 1) fun _ => 1))},
    V₁'.IsReindexed V₁ (Equiv.sumAssoc _ _ _).symm →
      V₂'.IsReindexed V₂ (Equiv.sumAssoc _ _ _).symm → IsJoin F₀ V₁' V₂' i₁ i₂ c')
include haf hbf hdf hcX hcY hcZ hj hm₃ hW₁ hW₂ p p₁ p₂ hjj hj₁ hj₂ hCK hCK₁ hCK₂ hK hmC₁ hWC₁ hmC₂
  hWC₂ hN₀ hg₁ hg₂ hg hs₀ h₁ h₂ h₃ hB hXB hYB hCB hT hT' hT'' hN hN' hTB hmC hi₁ hi₂ hc' hVa hVa'
  hJ

/-- **All marked bundles with given punctures**: the instantons on them are homotopic to the pairs
of instantons which make them up. -/
private theorem exists_homotopy_of_isFilling
    -- the marked bundles
    {κ κ' : Type} [Fintype κ] [Fintype κ'] {x : κ → MarkedConnection Z.atlas U₃ w₃}
    {hxα : ∀ k, Z.left.IsAsymptotic (x k) α (Iic (-1))}
    {hxγ : ∀ k, Z.right.IsAsymptotic (x k) γ (Ici 2)}
    {n : ∀ k,
      (Z.bifoldEnds ha hd (hxα k) (hxγ k)).Model Z.isOriented hZ (Z.sliceTerm ha hd T T'') 1}
    (hn : ∀ k, IsFilling (Sum.elim (h.isPart_early.map ∘ q₁) (h.isPart_late.map ∘ q₂)) K m.ends j W₀
      (n k) hmC hmC)
    (hx : ∀ k l, (x k).SameBundle (x l) → k = l)
    (hI : ∀ {c} {hα : Z.left.IsAsymptotic c α (Iic (-1))} {hγ : Z.right.IsAsymptotic c γ (Ici 2)}
      {l : (Z.bifoldEnds ha hd hα hγ).Model Z.isOriented hZ (Z.sliceTerm ha hd T T'') 1},
      IsFilling (Sum.elim (h.isPart_early.map ∘ q₁) (h.isPart_late.map ∘ q₂)) K m.ends j W₀ l hmC
        hmC → ∀ {I}, Z.IsInstanton I → Z.HasIndex I 0 → Z.IsOn c I → ∃ k, (x k).SameBundle c)
    {y : κ' → MarkedConnection Z.atlas U₃ w₃} {y₁ : κ' → MarkedConnection X.atlas U₁ w₁}
    {y₂ : κ' → MarkedConnection Y.atlas U₂ w₂} (hy : ∀ k, h.IsJoined (y₁ k) β (y₂ k) (y k))
    {hyα : ∀ k, X.left.IsAsymptotic (y₁ k) α (Iic (-1))}
    {hyβ : ∀ k, X.right.IsAsymptotic (y₁ k) β (Ici 2)}
    {hyβ' : ∀ k, Y.left.IsAsymptotic (y₂ k) β (Iic (-1))}
    {hyγ : ∀ k, Y.right.IsAsymptotic (y₂ k) γ (Ici 2)}
    {n₁ : ∀ k,
      (X.bifoldEnds ha hb (hyα k) (hyβ k)).Model X.isOriented hX (X.sliceTerm ha hb T T') 1}
    {n₂ : ∀ k,
      (Y.bifoldEnds hb hd (hyβ' k) (hyγ k)).Model Y.isOriented hY (Y.sliceTerm hb hd T' T'') 1}
    (hn₁ : ∀ k, IsFilling q₁ K₁ W₁ j₁ V₁ (n₁ k) hmC₁ hWC₁)
    (hn₂ : ∀ k, IsFilling q₂ K₂ W₂ j₂ V₂ (n₂ k) hmC₂ hWC₂)
    (hyy : ∀ k l, (y k).SameBundle (y l) → k = l)
    (hall : ∀ {x : MarkedConnection Z.atlas U₃ w₃} {x₁ : MarkedConnection X.atlas U₁ w₁}
      {x₂ : MarkedConnection Y.atlas U₂ w₂} {hα : X.left.IsAsymptotic x₁ α (Iic (-1))}
      {hβ : X.right.IsAsymptotic x₁ β (Ici 2)} {hβ' : Y.left.IsAsymptotic x₂ β (Iic (-1))}
      {hγ : Y.right.IsAsymptotic x₂ γ (Ici 2)}
      {l₁ : (X.bifoldEnds ha hb hα hβ).Model X.isOriented hX (X.sliceTerm ha hb T T') 1}
      {l₂ : (Y.bifoldEnds hb hd hβ' hγ).Model Y.isOriented hY (Y.sliceTerm hb hd T' T'') 1},
      IsFilling q₁ K₁ W₁ j₁ V₁ l₁ hmC₁ hWC₁ → IsFilling q₂ K₂ W₂ j₂ V₂ l₂ hmC₂ hWC₂ →
        h.IsJoined x₁ β x₂ x → ∀ {s u t} (z : X.ModuliSpace s u) (z' : Y.ModuliSpace u t),
          h.JoinOn x z z' → ∃ k, (y k).SameBundle x) :
    ∃ H, ∑ k, Z.chainMapOn (x k) + ∑ k, h.chainMapOn (y k) =
      H ∘ₗ a.differential + d.differential ∘ₗ H := by
  have : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) M
  have : SigmaCompactSpace (Bifold X.atlas) := inferInstanceAs (SigmaCompactSpace (ℝ × M))
  have : SigmaCompactSpace (Bifold Y.atlas) := inferInstanceAs (SigmaCompactSpace (ℝ × M))
  have : SigmaCompactSpace (Bifold Z.atlas) := inferInstanceAs (SigmaCompactSpace (ℝ × M))
  have hC₁ := hcX.isMarkedRegion
  have hC₂ := hcY.isMarkedRegion
  have hC := hcZ.isMarkedRegion
  have hNX : ∀ e, ((X.slices ha hb α β e).datum (X.sliceTerm ha hb T T' e)).IsRegularModTwo
    | .inl _ => hN (.inl 0)
    | .inr _ => hN'
  have hNY : ∀ e, ((Y.slices hb hd β γ e).datum (Y.sliceTerm hb hd T' T'' e)).IsRegularModTwo
    | .inl _ => hN'
    | .inr _ => hN (.inr 0)
  -- the data
  have hu {A : BifoldAtlas 3 (𝓡 3) M S} (π : Perturbation A U w) : AllAvoid π univᶜ :=
    List.forall_iff_forall_mem.2 fun _ _ _ _ _ _ h => h trivial
  have hu' {A : BifoldAtlas 3 (𝓡 3) M S''} (π : Perturbation A U'' w'') : AllAvoid π univᶜ :=
    List.forall_iff_forall_mem.2 fun _ _ _ _ _ _ h => h trivial
  let Z₁ : ∀ e, Set (X.slices ha hb α β e).Slice := Sum.rec (fun _ => univ) fun _ => B
  let Z₂ : ∀ e, Set (Y.slices hb hd β γ e).Slice := Sum.rec (fun _ => B) fun _ => univ
  obtain ⟨Q₁, hQ₁1, hQ₁t, hQ₁l, hQ₁, hQ₁C⟩ := X.exists_isRegularDatumOver haf hbf hg₁ hα₁ hβ₁ hT hT'
    hNX one_pos hs₀ h₁ m₁ hC₁ (Z := Z₁) (fun | .inl _ => isClosed_univ | .inr _ => hB)
    (fun | .inl _ => dependsOn_univ _ | .inr _ => hTB) (hu _) hXB
  obtain ⟨Q₂, hQ₂1, hQ₂t, hQ₂l, hQ₂, hQ₂C⟩ := Y.exists_isRegularDatumOver hbf hdf hg₂ hβ₂ hγ₂ hT'
    hT'' hNY one_pos hs₀ h₂ m₂ hC₂ (Z := Z₂) (fun | .inl _ => hB | .inr _ => isClosed_univ)
    (fun | .inl _ => hTB | .inr _ => dependsOn_univ _) hYB (hu' _)
  obtain ⟨P, hP1, hPt, hPr, hPl, hP⟩ := Z.exists_isRegularDatum haf hdf hg hα hγ hT hT'' hN one_pos
    hs₀ h₃ m hC
  have h0 {p : ℝ → Prop} (hp : ∀ s ≤ 1 + s₀, p s) (s : ℝ) (hs : s ≤ 1) : p s :=
    hp s (hs.trans (le_add_of_nonneg_right hs₀.le))
  -- the data without the points
  have hl {L : Type} [TopologicalSpace L] [OrbifoldSpace 𝓘(ℝ, Coord 4) L]
      {T : MetricFrame 𝓘(ℝ, Coord 4) L 4} {F : QuaternionBundle T} {η : Type}
      {N : η → SliceDatum (𝓡 3)} {ε : η → ℝ} (W : F.Ends N ε) : IsClosed {x | s₀ ≤ W.time x} :=
    isClosed_le continuous_const W.isEndSystem.contMDiff.continuous
  have hce : Continuous h.isPart_early.map :=
    continuousOn_univ.1 h.isPart_early.map.continuousOn_toFun
  have hcl : Continuous h.isPart_late.map :=
    continuousOn_univ.1 h.isPart_late.map.continuousOn_toFun
  obtain ⟨P', hP', hPA, hPc⟩ := p.exists_isPulled_of_isOpen (fun _ => hcZ.isLink.term_eq_zero)
    (hl m.ends) (disjoint_left.2 fun x hx hxK => (hs₀.trans_le hx).not_ge (p.time_nonpos hxK)) hPr
      isOpen_univ (subset_univ _) fun _ x _ => by rw [hP1]; rfl
  obtain ⟨Q₁', hQ₁', hQ₁A, hQ₁c⟩ := p₁.exists_isPulled_of_isOpen
    (fun _ => hcX.isLink.term_eq_zero) ((hl W₁).inter (hC.isClosed.preimage hce))
      (disjoint_left.2 fun x hx hxK => (hs₀.trans_le hx.1).not_ge (p₁.time_nonpos hxK))
        (hQ₁C _ (subset_inter (hW₁.time_eq ▸ m₁.ends.region_subset hs₀)
          (region_subset_left hCB m hC hs₀))) isOpen_univ (subset_univ _)
            fun _ x _ => by rw [hQ₁1]; rfl
  obtain ⟨Q₂', hQ₂', hQ₂A, hQ₂c⟩ := p₂.exists_isPulled_of_isOpen
    (fun _ => hcY.isLink.term_eq_zero) ((hl W₂).inter (hC.isClosed.preimage hcl))
      (disjoint_left.2 fun x hx hxK => (hs₀.trans_le hx.1).not_ge (p₂.time_nonpos hxK))
        (hQ₂C _ (subset_inter (hW₂.time_eq ▸ m₂.ends.region_subset hs₀)
          (region_subset_right hCB m hC hs₀))) isOpen_univ (subset_univ _)
            fun _ x _ => by rw [hQ₂1]; rfl
  have hQ₁W := hW₁.isCylindrical hQ₁.isCylindrical
  have hQ₂W := hW₂.isCylindrical hQ₂.isCylindrical
  have hQ₁r := hW₁.isRegularBelow hQ₁.isRegularBelow
  have hQ₂r := hW₂.isRegularBelow hQ₂.isRegularBelow
  replace hPc := hPc hP.isCylindrical
  replace hQ₁c := hQ₁c hQ₁W
  replace hQ₂c := hQ₂c hQ₂W
  obtain ⟨V₁', hV₁'⟩ := V₁.exists_isReindexed (Equiv.sumAssoc (Fin 1) (Fin 1) ι₁).symm
    (N' := Sum.elim (fun _ : Fin 1 => (markedSlice b.metric b.isOriented hb β).datum T')
      (Sum.elim (fun _ : Fin 1 => (markedSlice a.metric a.isOriented ha α).datum T)
        fun _ : ι₁ => N₀.datum))
    (ε' := Sum.elim (fun _ => 1) (Sum.elim (fun _ => -1) fun _ => 1))
    (by rintro (k | k | k) <;> rfl) (by rintro (k | k | k) <;> rfl)
  obtain ⟨V₂', hV₂'⟩ := V₂.exists_isReindexed (Equiv.sumAssoc (Fin 1) (Fin 1) ι₂).symm
    (N' := Sum.elim (fun _ : Fin 1 => (markedSlice b.metric b.isOriented hb β).datum T')
      (Sum.elim (fun _ : Fin 1 => (markedSlice d.metric d.isOriented hd γ).datum T'')
        fun _ : ι₂ => N₀.datum))
    (ε' := Sum.elim (fun _ => -1) (Sum.elim (fun _ => 1) fun _ => 1))
    (by rintro (k | k | k) <;> rfl) (by rintro (k | k | k) <;> rfl)
  obtain ⟨t, -⟩ := p.exists_pull_mem_withLimits fun _ => hcZ.isLink.term_eq_zero
  let t' (i) := N₀.datum.orbit N₀.datum.bundle.automorphisms (t i)
  -- the instantons on the composite
  have hPC : P.IsWithin C := hP.isRegularBelow.isWithin
  have hL := hcZ.hasEntries_outerNumber two_pos haf hdf hg hT hT'' hN one_pos (h0 h₃) hmC hP1
    hP.isCylindrical hPt hPC (p := p) hjj hCK hP' hn hx hI t'
  -- the pairs of instantons on the parts
  have hQ₁C' : Q₁.IsWithin C₁ := hQ₁.isRegularBelow.isWithin
  have hQ₂C' : Q₂.IsWithin C₂ := hQ₂.isRegularBelow.isWithin
  have hNa := (hN (.inl 0)).slice.isMorse
  have hNb := hN'.slice.isMorse
  have hNd := (hN (.inr 0)).slice.isMorse
  have hL' := hasEntries_sum_orbitPairs haf hbf hdf hg₁ hg₂ hC₁ hC₂ hT hT' hT'' hNa hNb hNd one_pos
    (h0 h₁) (h0 h₂) hW₁ hW₂ hmC₁ hWC₁ hmC₂ hWC₂ hQ₁1 hQ₁.isCylindrical hQ₁t hQ₁C' hQ₂1
      hQ₂.isCylindrical hQ₂t hQ₂C' hy hn₁ hn₂
  have hA := areAllPairs haf hbf hdf hg₁ hg₂ hC₁ hC₂ hC hT hT' hT'' hNa hNb hNd one_pos (h0 h₁)
    (h0 h₂) hW₁ hW₂ hmC₁ hWC₁ hmC₂ hWC₂ hQ₁1 hQ₁.isCylindrical hQ₁t hQ₁C' hQ₂1 hQ₂.isCylindrical
      hQ₂t hQ₂C' hy hn₁ hn₂ hyy hall
  refine Z.exists_homotopy_of_hasEntries haf hdf hT hT'' hN
    (n := fun s => (W₀.outerNumber (Z.endGroup ha hd α γ) P' s t' : ZMod 2))
    (n' := fun s => ((∑ k, (LongNeck.orbitPairs ((hn₁ k).isRelative.ends W₁ hWC₁)
      ((hn₂ k).isRelative.ends W₂ hWC₂) ((hn₁ k).isRelative.carryFamily hC₁.isClosed hQ₁C')
        ((hn₂ k).isRelative.carryFamily hC₂.isClosed hQ₂C') (X.endGroup ha hb α β (.inr 0))
          (fun _ => X.endGroup ha hb α β (.inl 0)) (fun _ => Y.endGroup hb hd β γ (.inr 0))
            (fun k => s (.inl k)) fun k => s (.inr k)).ncard : ℕ) : ZMod 2)) hL hL' ?_
  by_cases hne : ∀ e,
    Nonempty ((Z.slices ha hd α γ e).datum (Z.sliceTerm ha hd T T'' e)).CriticalClass
  swap
  · obtain ⟨e, he⟩ := not_forall.1 hne
    exact ⟨0, fun s => (he ⟨(s e).out⟩).elim⟩
  have hG := Z.isSymmetryGroup_endGroup haf hdf hT hT''
  have hGX := X.isSymmetryGroup_endGroup haf hbf hT hT'
  have hGY := Y.isSymmetryGroup_endGroup hbf hdf hT' hT''
  have hbX := hcX.isConical_bundle haf hbf hT hT' hNX zero_le_one m₁
  have hbY := hcY.isConical_bundle hbf hdf hT' hT'' hNY zero_le_one m₂
  have hbZ := hcZ.isConical_bundle haf hdf hT hT'' hN zero_le_one m
  have hWa (k : Fin 1) (t : ℝ) (y : Bifold a.atlas) (ht : 0 < -1 * t) :
      (m.ends.endAt (.inl k)).map (t, y) = h.isPart_early.map ((W₁.endAt (.inr k)).map (t, y)) :=
    (endAt_left one_pos k (p := (t, y)) (by linarith)).trans (congrArg (fun e =>
      h.isPart_early.map (e.map (t, y))) (eq_of_heq (hW₁.endAt_heq (.inr k))).symm)
  have hWa' (k : Fin 1) (t : ℝ) (y : Bifold d.atlas) (ht : 0 < 1 * t) :
      (m.ends.endAt (.inr k)).map (t, y) = h.isPart_late.map ((W₂.endAt (.inr k)).map (t, y)) :=
    (endAt_right one_pos k (p := (t, y)) (by linarith)).trans (congrArg (fun e =>
      h.isPart_late.map (e.map (t, y))) (eq_of_heq (hW₂.endAt_heq (.inr k))).symm)
  have hGd (e) : (hN e).slice.datum.IsDetected (Z.endGroup ha hd α γ e) := by
    have := (hN e).slice.isMorse.connectedSpace
    have := (hN e).slice.isMorse.finite
    have : Nonempty (hN e).slice.datum.CriticalClass := hne e
    rcases e with e | e
    · exact SliceDatum.IsSymmetryGroup.isDetected (isSlight_compl_regular a.atlas) (hG (.inl e))
        le_rfl
    · exact SliceDatum.IsSymmetryGroup.isDetected (isSlight_compl_regular d.atlas) (hG (.inr e))
        le_rfl
  have hs₁ : W₁.IsSlicewise (Sum.rec (fun _ => X.endGroup ha hb α β (.inr 0)) fun k =>
      Z.endGroup ha hd α γ (.inl k)) (Q₁.term ()) :=
    hW₁.isSlicewise (Sum.rec (fun k => by rw [Subsingleton.elim k 0]; rfl) fun k => .rfl)
      (X.isSlicewise_of_isTermOf haf hbf zero_le_one hQ₁t)
  have hs₂ : W₂.IsSlicewise (Sum.rec (fun _ => X.endGroup ha hb α β (.inr 0)) fun k =>
      Z.endGroup ha hd α γ (.inr k)) (Q₂.term ()) :=
    hW₂.isSlicewise (Sum.rec (fun k => .rfl) fun k => .rfl)
      (Y.isSlicewise_of_isTermOf hbf hdf zero_le_one hQ₂t)
  obtain ⟨f, hf⟩ := ModTwoSlice.exists_orbitBoundary_eq_outerNumber_add (N := fun e => (hN e).slice)
    (S := hN'.slice) (F := m.bundle) (F₁ := m₁.bundle) (F₂ := m₂.bundle) (W := m.ends) (W₁ := W₁)
    (W₂ := W₂) (V := W₀) (V₁ := V₁) (V₂ := V₂) (V₁' := V₁') (V₂' := V₂') (B := B) (R₀ := s₀)
    (G := Z.endGroup ha hd α γ) (GS := X.endGroup ha hb α β (.inr 0)) (a := h.isPart_early.map)
    (a' := h.isPart_late.map) (c := fun _ => h.isPiece_middle.map) (p := p) (p₁ := p₁) (p₂ := p₂)
    (N₁ := fun e => (hNX e).slice) (N₂ := fun e => (hNY e).slice) hWa hWa' one_lt_two
    (Sum.rec (fun _ => isSlight_compl_regular a.atlas) fun _ => isSlight_compl_regular d.atlas) hN₀
    hbZ hbX hW₁ hbY hW₂ hGd (hGX (.inr 0)) hjj hj₁ hj₂ hCK hCK₁ hCK₂ (hJ hV₁' hV₂') hV₁' hV₂' hi₁
    hi₂ hc' hVa hVa'
    (fun U hU => comp_mem_endGroup hj haf hbf hdf hC hm₃ p hjj hcZ.notMem hCK hK hU (hc' 0))
    (fun φ => preimage_eq hCB hW₁ hW₂) hs₀ hP hP1 hPl
    (Z.isSlicewise_of_isTermOf haf hdf zero_le_one hPt) hQ₁W hQ₁1 (hW₁.isLate hQ₁l) hs₁ hQ₁r hQ₂W
    hQ₂1 (hW₂.isLate hQ₂l) hs₂ hQ₂r hP' hPc hPA hQ₁' hQ₁c hQ₁A hQ₂' hQ₂c hQ₂A t'
  have hGK := (hGX (.inr 0)).innerAutomorphisms_le
  have hGa := (hGX (.inl 0)).innerAutomorphisms_le
  have hGd := (hGY (.inr 0)).innerAutomorphisms_le
  have hfin (s₁ s₂) : (LongNeck.orbitPairs V₁' V₂' Q₁' Q₂' (X.endGroup ha hb α β (.inr 0))
      (outerGroups (fun _ => N₀.datum) fun _ => X.endGroup ha hb α β (.inl 0))
        (outerGroups (fun _ => N₀.datum) fun _ => Y.endGroup hb hd β γ (.inr 0)) s₁ s₂).Finite :=
    LongNeck.finite_orbitPairs hNb (Sum.rec (fun _ => hNa) fun _ => N₀.isMorse)
      (Sum.rec (fun _ => hNd) fun _ => N₀.isMorse) hGK
      (Sum.rec (fun _ => hGa) fun _ => N₀.datum.bundle.innerAutomorphisms_le)
      (Sum.rec (fun _ => hGd) fun _ => N₀.datum.bundle.innerAutomorphisms_le)
      (hV₁'.finite_quotient (hbX.finite_quotient_of_isReindexed hW₁ two_pos hj₁ hCK₁ hQ₁W hQ₁r hQ₁'
        hQ₁c fun S hS => hQ₁A S fun x hx => hS (hWC₁ _ (hs₀.trans_le hx.1))))
      (hV₂'.finite_quotient (hbY.finite_quotient_of_isReindexed hW₂ two_pos hj₂ hCK₂ hQ₂W hQ₂r hQ₂'
        hQ₂c fun S hS => hQ₂A S fun x hx => hS (hWC₂ _ (hs₀.trans_le hx.1)))) s₁ s₂
  have := sigmaCompactSpace_quotient 𝓘(ℝ, Coord 4) O₁
  have := sigmaCompactSpace_quotient 𝓘(ℝ, Coord 4) O₂
  have := N₀.connectedSpace
  refine ⟨f, fun s => ?_⟩
  rw [← hf s]
  exact congrArg _ (congrArg _ (LongNeck.ncard_orbitPairs_eq_sum (W := W₁) (U := W₂) (W' := V₁)
    (U' := V₂) hNb (fun _ => hNa) (fun _ => hNd) (fun _ => N₀.isMorse)
    (fun _ => N₀.isMorse) (fun _ => hcZ.isLink.term_eq_zero) (fun _ => hcZ.isLink.term_eq_zero)
    (fun _ => hcZ.isLink.subsingleton) (fun _ => hcZ.isLink.subsingleton)
    (fun V hV hV' => hW₁.time_eq ▸ exists_time_pos m₁ hV hV')
    (fun V hV hV' => hW₂.time_eq ▸ exists_time_pos m₂ hV hV') hQ₁W hQ₂W hQ₁' hQ₁c hQ₂' hQ₂c hV₁'
    hV₂' hGK (fun _ => hGa) (fun _ => hGd) hC₁.isClosed hWC₁ hQ₁C' hC₂.isClosed hWC₂ hQ₂C' hCK₁ hCK₂
    (fun k => (hn₁ k).nonempty_puncture) (fun k => (hn₂ k).nonempty_puncture) hA
    (fun k => s (.inl k)) (fun k => s (.inr k)) (fun i => t' (.inl i)) (fun i => t' (.inr i))
    (hfin _ _)).symm)

/-- **A class of marked bundles over a composite** which are isomorphic without the tetrahedral
points, over a given neck: the instantons on them are homotopic to the pairs of instantons which
make them up. -/
theorem exists_homotopy_of_puncture (hm₁ : h.isPart_early.IsRestriction m₁ m)
    (hm₂ : h.isPart_late.IsRestriction m₂ m) (hK₁ : Disjoint C₁ (h.isPart_early.map ⁻¹' K))
    (hK₂ : Disjoint C₂ (h.isPart_late.map ⁻¹' K)) {κ : Type} [Fintype κ]
    {x : κ → MarkedConnection Z.atlas U₃ w₃} {hxα : ∀ k, Z.left.IsAsymptotic (x k) α (Iic (-1))}
    {hxγ : ∀ k, Z.right.IsAsymptotic (x k) γ (Ici 2)}
    (m' : ∀ k,
      (Z.bifoldEnds ha hd (hxα k) (hxγ k)).Model Z.isOriented hZ (Z.sliceTerm ha hd T T'') 1)
    (hf : ∀ k, (m' k).frame.IsIdentification m.frame (.refl _))
    (hm' : ∀ k, (m' k).ends.AreIsomorphicOver m.ends (Z.endGroup ha hd α γ) O)
    (hx : ∀ k l, (x k).SameBundle (x l) → k = l)
    (hI : ∀ {c} {hα : Z.left.IsAsymptotic c α (Iic (-1))} {hγ : Z.right.IsAsymptotic c γ (Ici 2)}
      {n : (Z.bifoldEnds ha hd hα hγ).Model Z.isOriented hZ (Z.sliceTerm ha hd T T'') 1},
      n.frame.IsIdentification m.frame (.refl _) → n.ends.AreIsomorphicOver m.ends
        (Z.endGroup ha hd α γ) O → ∀ {I}, Z.IsInstanton I → Z.HasIndex I 0 → Z.IsOn c I →
          ∃ k, (x k).SameBundle c)
    (hJ' : ∀ {c} {hα : Z.left.IsAsymptotic c α (Iic (-1))} {hγ : Z.right.IsAsymptotic c γ (Ici 2)}
      {n : (Z.bifoldEnds ha hd hα hγ).Model Z.isOriented hZ (Z.sliceTerm ha hd T T'') 1},
      n.frame.IsIdentification m.frame (.refl _) → n.ends.AreIsomorphicOver m.ends
        (Z.endGroup ha hd α γ) O → ∀ {s t u} (p : X.ModuliSpace s t) (p' : Y.ModuliSpace t u),
          h.JoinOn c p p' → ∃ k, (x k).SameBundle c) :
    ∃ H, ∑ k, Z.chainMapOn (x k) + ∑ k, h.chainMapOn (x k) =
      H ∘ₗ a.differential + d.differential ∘ₗ H := by
  choose x' hx'α hx'γ n hn hxx' using fun k =>
    hcZ.exists_isFilling haf hdf zero_le_one hmC p hCK (hf k) (hm' k)
  choose y₁ y₂ y hyα hyβ hyβ' hyγ n₁ n₂ hn₁ hn₂ hy hxy using fun k =>
    exists_isFilling haf hdf hcX hcY hcZ hm₁ hm₂ hm₃ hW₁ hW₂ p p₁ p₂ hCK₁ hCK₂ hK₁ hK₂ hK hmC₁ hWC₁
      hmC₂ hWC₂ (hf k) (hm' k)
  rw [sum_chainMapOn_congr hxx', sum_joined_congr hxy]
  refine exists_homotopy_of_isFilling haf hbf hdf hcX hcY hcZ hj hm₃ hW₁ hW₂ p p₁ p₂ hjj hj₁ hj₂ hCK
    hCK₁ hCK₂ hK hmC₁ hWC₁ hmC₂ hWC₂ hN₀ hg₁ hg₂ hg hs₀ h₁ h₂ h₃ hB hXB hYB hCB hT hT' hT'' hN hN'
    hTB hmC hi₁ hi₂ hc' hVa hVa' hJ hn
    (fun k l hkl => hx k l ((hxx' k).trans (hkl.trans (hxx' l).symm))) ?_ hy hn₁ hn₂
    (fun k l hkl => hx k l ((hxy k).trans (hkl.trans (hxy l).symm))) ?_
  · intro c hα hγ l hl I h1 h2 h3
    obtain ⟨k, hk⟩ := hI hl.isRelative.isIdentification_frame (hl.ends_eq ▸
      areIsomorphicOver_of_puncture hl.isRelative hmC hcZ.mem_iff p hl.nonempty_puncture.some) h1 h2
        h3
    exact ⟨k, (hxx' k).symm.trans hk⟩
  · intro x x₁ x₂ h1 h2 h3 h4 l₁ l₂ hl₁ hl₂ hx s u t z z' hz
    obtain ⟨B', hx, hα', hγ'⟩ := hx.exists_isAsymptotic_withForm ⟨h1.1, h1.2.1, h1.2.2.1⟩
      ⟨h4.1, h4.2.1, h4.2.2.1⟩
    obtain ⟨m₀⟩ := (Z.bifoldEnds ha hd hα' hγ').nonempty_model (ho := Z.isOriented) (hA := hZ)
      (S := Z.sliceTerm ha hd T T'') (x.withForm B').isConnection one_pos
    obtain ⟨n₀, -, hn₀⟩ := BifoldEnds.Model.exists_isIdentification
      (D := Z.bifoldEnds ha hd hα hγ) (hQ := (Z.bifoldEnds ha hd hα' hγ').isPullBack) m₀ m
    obtain ⟨k, hk⟩ := hJ' (hα := hα') (hγ := hγ') (n := n₀) hn₀ (areIsomorphicOver haf hdf hcX hcY
      hcZ hm₁ hm₂ hm₃ hW₁ hW₂ p₁ p₂ hmC₁ hWC₁ hmC₂ hWC₂ hl₁ hl₂ hx hn₀) z z'
        (hz.of_sameBundle (.refl x))
    exact ⟨k, (hxy k).symm.trans hk⟩

end FurtherProofs.FoamMaps.Composite
