/-
Surfaces in the product of the line with a 3-manifold as bordisms.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Embedded
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.Strata
import Canon.Lemmas.FurtherProofs.Orbifold.Surface.Slice
import Canon.Lemmas.FurtherProofs.Orbifold.Surface.Total

/-!
# Surfaces as bordisms

A surface in the product of the line with a 3-manifold is cut along necks which run near links.  The
part between the necks is a bordism between the links.  It does not depend on the metric and on the
bundle, and isotopic surfaces give isomorphic bordisms.

## Main definition

* `FurtherProofs.Orbifold.Bordism.IsSurface X G U c c'`: the bordism is the part `U` of a surface.

## Main results

* `FurtherProofs.Orbifold.Ground.exists_isSurface`: parts of surfaces are bordisms.
* `FurtherProofs.Orbifold.Bordism.IsSurface.exists_isIsomorphism`: isotopic surfaces.
* `FurtherProofs.Orbifold.Bordism.IsSurface.exists_isComposite`: surfaces which are cut in two.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Function

noncomputable section

namespace FurtherProofs.Orbifold

open InstantonKnot.Join OrbifoldSpace SliceType

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y] {G : Ground Y}
  {D D' : ConeStructure (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × Y)} {𝒮 : Type*} [SliceType 𝒮] {ι κ : Type}
  {N : ι → 𝒮} {N' : κ → 𝒮}

/-- The bordism `X` is the part `U` of the product of the line with the manifold, with the surface
`D`.  It lies between the necks `c` and `c'`. -/
structure Bordism.IsSurface (X : Bordism N N') (G : Ground Y) (U : Set (ConeManifold D))
    (c : ∀ i, OpenPartialHomeomorph (ℝ × (datum (N i)).Slice) (ConeManifold D))
    (c' : ∀ k, OpenPartialHomeomorph (ℝ × (datum (N' k)).Slice) (ConeManifold D)) : Prop where
  disjoint : Pairwise (onFun Disjoint (Sum.elim (fun i => (c i).target) fun k => (c' k).target))
  exists_isEmbedded : ∃ (T : MetricFrame 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (ConeManifold D) 4)
    (F : QuaternionBundle T) (a : OpenPartialHomeomorph X.Space (ConeManifold D)), G.IsTotal F ∧
      (∀ i, F.IsTiltedNeck (datum (N i)).bundle (c i)) ∧
      (∀ k, F.IsTiltedNeck (datum (N' k)).bundle (c' k)) ∧
      X.IsEmbedded F U (fun i => earlyEnd (c i)) (fun k => lateEnd (c' k)) a

/-- **Parts of surfaces are bordisms.**  The points of the surface are joined with an end in the
surface, and the other points off the surface. -/
theorem Ground.exists_isSurface [Finite ι] [Finite κ] (h𝒮 : indexStep 𝒮 ∣ 4)
    (hD : (univ ×ˢ closure G.region : Set (ℝ × Y)) ⊆ G.link.stillSet D) {U : Set (ConeManifold D)}
    {c : ∀ i, OpenPartialHomeomorph (ℝ × (datum (N i)).Slice) (ConeManifold D)}
    {c' : ∀ k, OpenPartialHomeomorph (ℝ × (datum (N' k)).Slice) (ConeManifold D)}
    (hc : ∀ i, G.IsNeck (datum (N i)) (c i)) (hc' : ∀ k, G.IsNeck (datum (N' k)) (c' k))
    (hd : Pairwise (onFun Disjoint
      (Sum.elim (fun i => closure (c i).target) fun k => closure (c' k).target)))
    (hU : IsRegion U (fun i => earlyEnd (c i)) fun k => lateEnd (c' k)) (hne : U.Nonempty)
    (hend : ∀ x ∈ U, ∃ A ⊆ U, IsPreconnected A ∧ x ∈ A ∧
      (∀ y ∈ A, y ∈ singularSet 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (ConeManifold D) ↔
        x ∈ singularSet 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (ConeManifold D)) ∧
      ((∃ i, (A ∩ (earlyEnd (c i)).target).Nonempty) ∨
        ∃ k, (A ∩ (lateEnd (c' k)).target).Nonempty)) :
    ∃ X : Bordism N N', X.IsSurface G U c c' := by
  have hd1 : Pairwise (onFun Disjoint fun e : ι ⊕ κ => closure (Sum.rec c c' e :
      OpenPartialHomeomorph (ℝ × (datum (Sum.elim N N' e)).Slice) (ConeManifold D)).target) := by
    rintro (i | i) (k | k) hik <;> exact hd hik
  obtain ⟨T, F, hF, h1⟩ := Ground.exists_isTotal_isTiltedNeck hD (κ := ι ⊕ κ)
    (N := fun e => datum (Sum.elim N N' e)) (c := Sum.rec c c') (Sum.rec hc hc') hd1
  have h2 : IsFragment F U (fun i => earlyEnd (c i)) fun k => lateEnd (c' k) := {
    hU with
    exists_mem_target := fun V hV ⟨x, hxV, hxU⟩ => by
      obtain ⟨A, hAU, hA, hxA, hAS, h2⟩ := hend x hxU
      have h3 := ConeManifold.isLocallyDouble.subset_of_isPreconnected hA
        (fun y hy => hV y (hAU hy)) hxA hxV hAS
      exact h2.elim (fun ⟨i, y, hy, hyi⟩ => ⟨y, h3 hy, .inl ⟨i, hyi⟩⟩)
        fun ⟨k, y, hy, hyk⟩ => ⟨y, h3 hy, .inr ⟨k, hyk⟩⟩
    agreesAlong_incoming := fun i => (agreesAlong_earlyTime (N i)).trans (h1 (.inl i)).agreesAlong
    agreesAlong_outgoing := fun k => (agreesAlong_lateTime (N' k)).trans (h1 (.inr k)).agreesAlong }
  obtain ⟨X, a, ha⟩ := h2.exists_isEmbedded_self
    (ConeManifold.isLocallyDouble.hasIndexStep.of_dvd h𝒮) hne
  refine ⟨X, ?_, T, F, a, hF, fun i => h1 (.inl i), fun k => h1 (.inr k), ha⟩
  rintro (i | i) (k | k) hik <;> exact (hd hik).mono subset_closure subset_closure

/-- Frames of one orientation. -/
private theorem isPositive_refl
    {R R' : MetricFrame 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (ConeManifold D) 4}
    (hR : R.IsPositiveOver G.base.cylinder) (hR' : R'.IsPositiveOver G.base.cylinder) :
    R.IsPositive R' (.refl _) :=
  MetricFrame.isPositive_of_over (S := G.base.cylinder)
    (r := (Homeomorph.refl (ℝ × Y) : ConeManifold D ≃ₜ ℝ × Y))
    (r' := (Homeomorph.refl (ℝ × Y) : ConeManifold D ≃ₜ ℝ × Y)) (fun _ _ => rfl)
    (fun y _ => (ConeManifold.contMDiff_proj y).mdifferentiableAt (by simp)) hR' hR
    fun x _ => ⟨_, isLift_refl x⟩

/-- **Isotopic surfaces** give isomorphic bordisms. -/
theorem Bordism.IsSurface.exists_isIsomorphism [Finite ι] [Finite κ] {X X' : Bordism N N'}
    {U : Set (ConeManifold D)} {U' : Set (ConeManifold D')}
    {c : ∀ i, OpenPartialHomeomorph (ℝ × (datum (N i)).Slice) (ConeManifold D)}
    {c' : ∀ k, OpenPartialHomeomorph (ℝ × (datum (N' k)).Slice) (ConeManifold D)}
    {d : ∀ i, OpenPartialHomeomorph (ℝ × (datum (N i)).Slice) (ConeManifold D')}
    {d' : ∀ k, OpenPartialHomeomorph (ℝ × (datum (N' k)).Slice) (ConeManifold D')}
    (hX' : X'.IsSurface G U' d d') (hX : X.IsSurface G U c c')
    {j : OpenPartialHomeomorph (ConeManifold D') (ConeManifold D)} (hjG : G.KeepsCore j)
    {R' : MetricFrame 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (ConeManifold D') 4}
    {R : MetricFrame 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (ConeManifold D) 4}
    (hR' : R'.IsPositiveOver G.base.cylinder) (hR : R.IsPositiveOver G.base.cylinder)
    (hj : R'.IsPositive R j) (hU' : U' ⊆ j.source) (hU : j '' U' = U)
    (hc : ∀ i, ∀ p ∈ (d i).source, d i p ∈ j.source → j (d i p) = c i p)
    (hc' : ∀ k, ∀ p ∈ (d' k).source, d' k p ∈ j.source → j (d' k p) = c' k p) :
    ∃ i V, X'.IsIsomorphism X i V := by
  obtain ⟨T', F', a', hF', hd, hd', ha'⟩ := hX'.exists_isEmbedded
  obtain ⟨T, F, a, hF, hcc, hcc', ha⟩ := hX.exists_isEmbedded
  have hTj : T'.IsPositive T j := by
    have h1 := ((isPositive_refl hF'.isPositiveOver hR').trans hj).trans
      (isPositive_refl hR hF.isPositiveOver)
    rwa [OpenPartialHomeomorph.refl_trans, OpenPartialHomeomorph.trans_refl] at h1
  have hdisj : Pairwise (onFun Disjoint fun e : ι ⊕ κ => (Sum.rec d d' e :
      OpenPartialHomeomorph (ℝ × (datum (Sum.elim N N' e)).Slice) (ConeManifold D')).target) := by
    rintro (i | i) (k | k) hik <;> exact hX'.disjoint hik
  obtain ⟨V, hV, hVj, h1, -⟩ := hF'.exists_isCovered hF hTj hjG (Q := ι ⊕ κ)
    (N := fun e => datum (Sum.elim N N' e)) (c := Sum.rec d d') (d := Sum.rec c c')
    (Sum.rec hd hd') (Sum.rec hcc hcc') hdisj (Sum.rec hc hc') (O := ∅) (fun _ h => h.elim)
    fun _ => empty_disjoint _
  have hU'a (x : X'.Space) : a' x ∈ j.source :=
    hU' (ha'.target_eq ▸ a'.map_source (ha'.source_eq.ge trivial))
  refine ⟨_, _, ha'.isIsomorphism ha hTj hV hVj hU' hU zero_le_one (fun i p hp => ?_)
    fun k p hp => ?_⟩
  · have h2 : 0 < (1 - p.1)⁻¹ := inv_pos.2 (by linarith)
    have h3 : (1 - p.1)⁻¹ ≤ 2⁻¹ := inv_anti₀ two_pos (by linarith)
    have h4 : ((1 - p.1)⁻¹, p.2) ∈ (d i).source :=
      (hd i).source_eq.ge ⟨⟨by linarith, by linarith⟩, trivial⟩
    have h5 : d i ((1 - p.1)⁻¹, p.2) ∈ j.source :=
      ha'.incoming i p (by linarith) ▸ hU'a _
    have h6 : |(1 - p.1)⁻¹| ≤ 1 / 2 := abs_le.2 ⟨by linarith, by linarith⟩
    exact ⟨hc i _ h4 h5, h1 (.inl i) ((1 - p.1)⁻¹, p.2) h4 h6 h5⟩
  · have h2 : 0 < (1 + p.1)⁻¹ := inv_pos.2 (by linarith)
    have h3 : (1 + p.1)⁻¹ ≤ 2⁻¹ := inv_anti₀ two_pos (by linarith)
    have h4 : (-(1 + p.1)⁻¹, p.2) ∈ (d' k).source :=
      (hd' k).source_eq.ge ⟨⟨by linarith, by linarith⟩, trivial⟩
    have h5 : d' k (-(1 + p.1)⁻¹, p.2) ∈ j.source :=
      ha'.outgoing k p (by linarith) ▸ hU'a _
    have h6 : |-(1 + p.1)⁻¹| ≤ 1 / 2 := abs_le.2 ⟨by linarith, by linarith⟩
    exact ⟨hc' k _ h4 h5, h1 (.inr k) (-(1 + p.1)⁻¹, p.2) h4 h6 h5⟩

section Unique

variable [Finite ι] [Finite κ] {X : Bordism N N'} {U : Set (ConeManifold D)}
  {c : ∀ i, OpenPartialHomeomorph (ℝ × (datum (N i)).Slice) (ConeManifold D)}
  {c' : ∀ k, OpenPartialHomeomorph (ℝ × (datum (N' k)).Slice) (ConeManifold D)}

/-- **A part of a surface gives one bordism** up to isomorphisms. -/
theorem Bordism.IsSurface.exists_isIsomorphism_of_eq {X' : Bordism N N'}
    (hX' : X'.IsSurface G U c c') (hX : X.IsSurface G U c c') : ∃ i V, X'.IsIsomorphism X i V := by
  obtain ⟨T, F, a, hF, -⟩ := hX.exists_isEmbedded
  refine hX'.exists_isIsomorphism hX (j := .refl _) ⟨fun _ h => h, fun {x} _ _ => ⟨id, contDiff_id,
    fun t => ?_, .of_forall fun _ => rfl⟩⟩ hF.isPositiveOver hF.isPositiveOver
    (isPositive_refl hF.isPositiveOver hF.isPositiveOver) (subset_univ U) (image_id U)
    (fun _ _ _ _ => rfl) fun _ _ _ _ => rfl
  rw [deriv_id]
  exact one_pos

/-- The bundle may be chosen. -/
theorem Bordism.IsSurface.exists_isEmbedded_of_isTotal (hX : X.IsSurface G U c c')
    (h𝒮 : indexStep 𝒮 ∣ 4) (hU : U.Nonempty)
    {T : MetricFrame 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (ConeManifold D) 4} {F : QuaternionBundle T}
    (hF : G.IsTotal F) (hc : ∀ i, F.IsTiltedNeck (datum (N i)).bundle (c i))
    (hc' : ∀ k, F.IsTiltedNeck (datum (N' k)).bundle (c' k)) :
    ∃ (X₀ : Bordism N N') (a : OpenPartialHomeomorph X₀.Space (ConeManifold D)),
      X₀.IsEmbedded F U (fun i => earlyEnd (c i)) (fun k => lateEnd (c' k)) a ∧
        ∃ i V, X.IsIsomorphism X₀ i V := by
  obtain ⟨T₁, F₁, a₁, -, hd, hd', h1⟩ := hX.exists_isEmbedded
  have h2 := h1.isFragment (fun i => source_earlyEnd (hd i).source_eq)
    fun k => source_lateEnd (hd' k).source_eq
  obtain ⟨X₀, a, ha⟩ := IsFragment.exists_isEmbedded_self (F := F)
    (ConeManifold.isLocallyDouble.hasIndexStep.of_dvd h𝒮) {
      h2 with
      agreesAlong_incoming := fun i => (agreesAlong_earlyTime (N i)).trans (hc i).agreesAlong
      agreesAlong_outgoing := fun k => (agreesAlong_lateTime (N' k)).trans (hc' k).agreesAlong } hU
  exact ⟨X₀, a, ha, hX.exists_isIsomorphism_of_eq ⟨hX.disjoint, T, F, a, hF, hc, hc', ha⟩⟩

end Unique

/-- **Surfaces which are cut along necks** give composites up to isomorphisms. -/
theorem Bordism.IsSurface.exists_isComposite {ι₁ ι₂ κ₁ κ₂ η η' : Type} [Finite ι₁] [Finite ι₂]
    [Finite κ₁] [Finite κ₂] [Finite η] [Finite η'] {N₁ : ι₁ → 𝒮} {N₂ : ι₂ → 𝒮} {N₁' : κ₁ → 𝒮}
    {N₂' : κ₂ → 𝒮} {K : η → 𝒮} {K' : η' → 𝒮} {X : Bordism (Sum.elim N₁ N₂) (Sum.elim N₁' N₂')}
    {L : Bordism (Sum.elim N₁ K') (Sum.elim N₁' K)} {R : Bordism (Sum.elim N₂ K) (Sum.elim N₂' K')}
    {e : ∀ i, OpenPartialHomeomorph (ℝ × (datum (Sum.elim N₁ N₂ i)).Slice) (ConeManifold D)}
    {e' : ∀ k, OpenPartialHomeomorph (ℝ × (datum (Sum.elim N₁' N₂' k)).Slice) (ConeManifold D)}
    {c : ∀ k, OpenPartialHomeomorph (ℝ × (datum (K k)).Slice) (ConeManifold D)}
    {c' : ∀ k, OpenPartialHomeomorph (ℝ × (datum (K' k)).Slice) (ConeManifold D)}
    {U V W : Set (ConeManifold D)} (hX : X.IsSurface G W e e')
    (hL : L.IsSurface G U (Sum.rec (fun i => e (.inl i)) c') (Sum.rec (fun k => e' (.inl k)) c))
    (hR : R.IsSurface G V (Sum.rec (fun i => e (.inr i)) c) (Sum.rec (fun k => e' (.inr k)) c'))
    (h𝒮 : indexStep 𝒮 ∣ 4) (hU : U.Nonempty) (hV : V.Nonempty) (hUW : U ⊆ W) (hVW : V ⊆ W)
    (hUV : Disjoint U V)
    (hW : W \ (U ∪ V) = (⋃ k, range fun y => c k (0, y)) ∪ ⋃ k, range fun y => c' k (0, y))
    (hD : (univ ×ˢ closure G.region : Set (ℝ × Y)) ⊆ G.link.stillSet D)
    (he : ∀ i, G.IsNeck (datum (Sum.elim N₁ N₂ i)) (e i))
    (he' : ∀ k, G.IsNeck (datum (Sum.elim N₁' N₂' k)) (e' k))
    (hc : ∀ k, G.IsNeck (datum (K k)) (c k)) (hc' : ∀ k, G.IsNeck (datum (K' k)) (c' k))
    (hd : Pairwise (onFun Disjoint (Sum.elim
      (Sum.elim (fun i => closure (e i).target) fun k => closure (e' k).target)
      (Sum.elim (fun k => closure (c k).target) fun k => closure (c' k).target)))) :
    ∃ (X₀ : Bordism (Sum.elim N₁ N₂) (Sum.elim N₁' N₂'))
      (L₀ : Bordism (Sum.elim N₁ K') (Sum.elim N₁' K))
      (R₀ : Bordism (Sum.elim N₂ K) (Sum.elim N₂' K')),
      (∃ a b n n', X₀.IsComposite L₀ R₀ a b n n') ∧ (∃ i V, X.IsIsomorphism X₀ i V) ∧
        (∃ i V, L.IsIsomorphism L₀ i V) ∧ ∃ i V, R.IsIsomorphism R₀ i V := by
  have hd1 : Pairwise (onFun Disjoint fun k : ((ι₁ ⊕ ι₂) ⊕ κ₁ ⊕ κ₂) ⊕ η ⊕ η' => closure
      (Sum.rec (Sum.rec e e') (Sum.rec c c') k : OpenPartialHomeomorph (ℝ × (datum (Sum.elim
        (Sum.elim (Sum.elim N₁ N₂) (Sum.elim N₁' N₂')) (Sum.elim K K') k)).Slice)
          (ConeManifold D)).target) := by
    rintro ((i | i) | i | i) ((k | k) | k | k) hik <;> exact hd hik
  obtain ⟨T, F, hF, h1⟩ := Ground.exists_isTotal_isTiltedNeck hD (N := fun k => datum (Sum.elim
    (Sum.elim (Sum.elim N₁ N₂) (Sum.elim N₁' N₂')) (Sum.elim K K') k))
    (c := Sum.rec (Sum.rec e e') (Sum.rec c c')) (Sum.rec (Sum.rec he he') (Sum.rec hc hc')) hd1
  obtain ⟨X₀, a, ha, hX₀⟩ := hX.exists_isEmbedded_of_isTotal h𝒮 (hU.mono hUW) hF
    (fun i => h1 (.inl (.inl i))) fun k => h1 (.inl (.inr k))
  obtain ⟨L₀, b, hb, hL₀⟩ := hL.exists_isEmbedded_of_isTotal h𝒮 hU hF
    (Sum.rec (fun i => h1 (.inl (.inl (.inl i)))) fun k => h1 (.inr (.inr k)))
    (Sum.rec (fun k => h1 (.inl (.inr (.inl k)))) fun k => h1 (.inr (.inl k)))
  obtain ⟨R₀, b', hb', hR₀⟩ := hR.exists_isEmbedded_of_isTotal h𝒮 hV hF
    (Sum.rec (fun i => h1 (.inl (.inl (.inr i)))) fun k => h1 (.inr (.inl k)))
    (Sum.rec (fun k => h1 (.inl (.inr (.inr k)))) fun k => h1 (.inr (.inr k)))
  refine ⟨X₀, L₀, R₀, ⟨_, _, _, _, ha.isComposite_of_subset
    ⟨hb.source_eq, hb.target_eq, hb.agreesAlong, Sum.rec (fun i => hb.incoming (.inl i))
      fun k => hb.incoming (.inr k), Sum.rec (fun k => hb.outgoing (.inl k))
      fun k => hb.outgoing (.inr k)⟩
    ⟨hb'.source_eq, hb'.target_eq, hb'.agreesAlong, Sum.rec (fun i => hb'.incoming (.inl i))
      fun k => hb'.incoming (.inr k), Sum.rec (fun k => hb'.outgoing (.inl k))
      fun k => hb'.outgoing (.inr k)⟩ hUW hVW hUV hW (fun k => (h1 (.inr (.inl k))).source_eq)
    (fun k => (h1 (.inr (.inr k))).source_eq) (fun k => (h1 (.inr (.inl k))).agreesAlong)
    (fun k => (h1 (.inr (.inr k))).agreesAlong) ?_⟩, hX₀, hL₀, hR₀⟩
  have h2 := hd.comp_of_injective Sum.inr_injective
  rintro (k | k) (l | l) hkl <;> exact (h2 hkl).mono subset_closure subset_closure

end FurtherProofs.Orbifold
