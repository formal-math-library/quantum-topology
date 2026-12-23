/-
Drawings at a fork leave the rest of the graph alone.
-/
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.ForkStates
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.ForkRim

/-!
# Curves off a fork

A drawing in the collar of a planar handlebody, over the arc of the rim on which the two coloured
points of a fork lie, changes the curves at the fork only.

## Main results

* `FurtherTheorems.GraphLikeBasis.IsFlatPresentation.exists_inter_offFork_eq`: the curves off the fork
  do not change.
* `FurtherTheorems.GraphLikeBasis.IsForkState.of_inter_offFork_eq`: so they are still a state there.
-/

open scoped Manifold ContDiff
open BordismB WRT Set TemperleyLiebB Skein Skein.StripGraph

noncomputable section

namespace FurtherTheorems.GraphLikeBasis

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] {nV nE : ℕ}
  {G : StripGraph F nV nE} {h₁ h₂ h₃ : Fin nE × Bool} {C C' : Set F}

/-- The half-edges at the other vertices belong to the edges off a fork. -/
theorem IsFork.fst_ne_of_mem (hf : IsFork G h₁ h₂ h₃) {v : Fin nV} (hv : (G.halfEdges v).card ≠ 1)
    (hv' : v ≠ G.ends h₃.1 h₃.2) {h : Fin nE × Bool} (hh : h ∈ G.halfEdges v) :
    h.1 ≠ h₁.1 ∧ h.1 ≠ h₂.1 := by
  obtain rfl := (Finset.mem_filter.1 hh).2
  have key : ∀ {h' : Fin nE × Bool}, G.ends h'.1 h'.2 = G.ends h₃.1 h₃.2 →
      (G.halfEdges (G.ends h'.1 !h'.2)).card = 1 → h.1 ≠ h'.1 := fun {h'} h1 h2 he => by
    rcases Bool.eq_or_eq_not h.2 h'.2 with hb | hb
    · exact hv' (by rw [he, hb, h1])
    · exact hv (by rw [he, hb, h2])
  exact ⟨key hf.ends_left hf.left, key hf.ends_right hf.right⟩

/-- If curves agree with a state off a fork there, then they are a state there, too, for the same
colours and diagrams. -/
theorem IsForkState.of_inter_offFork_eq {σ σ' : Fin nE → ℕ} {D : ∀ e, Diagram (σ e) (σ e)}
    {D' : ∀ e, Diagram (σ' e) (σ' e)} {B : Set F} (hC : IsForkState G h₁ h₂ h₃ B σ' D' C)
    (hf : IsFork G h₁ h₂ h₃) (hσ : ∀ e, e ≠ h₁.1 → e ≠ h₂.1 → σ' e = σ e ∧ HEq (D' e) (D e))
    (h : C' ∩ offFork G h₁ h₂ h₃ = C ∩ offFork G h₁ h₂ h₃) :
    (∀ h, h.1 ≠ h₁.1 → h.1 ≠ h₂.1 → C' ∩ stripEnd G h = range (G.endPoint σ h.1 h.2)) ∧
      (∀ e, e ≠ h₁.1 → e ≠ h₂.1 → ∀ x ∈ C' ∩ edgeStrip G e, ∃ a,
        connectedComponentIn (C' ∩ edgeStrip G e) x ∩ range (G.diagramPoint σ e) =
          {G.diagramPoint σ e a, G.diagramPoint σ e ((D e).1 a)}) ∧
      ∀ v, (G.halfEdges v).card ≠ 1 → v ≠ G.ends h₃.1 h₃.2 → ∀ x ∈ C' ∩ G.disc v,
        ∃ h ∈ G.halfEdges v, ∃ h' ∈ G.halfEdges v, h ≠ h' ∧ ∃ k k',
          connectedComponentIn (C' ∩ G.disc v) x ∩ G.vertexPoints σ v =
            {G.endPoint σ h.1 h.2 k, G.endPoint σ h'.1 h'.2 k'} := by
  have hX : ∀ {X}, X ⊆ offFork G h₁ h₂ h₃ → C' ∩ X = C ∩ X := fun {X} hX => by
    rw [← inter_eq_right.2 hX, ← inter_assoc, h, inter_assoc]
  have hstrip : ∀ e, e ≠ h₁.1 → e ≠ h₂.1 → edgeStrip G e ⊆ offFork G h₁ h₂ h₃ := fun e h1 h2 =>
    subset_union_of_subset_right (subset_biUnion_of_mem (u := edgeStrip G)
      (show e ∈ {e | e ≠ h₁.1 ∧ e ≠ h₂.1} from ⟨h1, h2⟩)) _
  have hr : ∀ h : Fin nE × Bool, h.1 ≠ h₁.1 → h.1 ≠ h₂.1 →
      range (G.endPoint σ' h.1 h.2) = range (G.endPoint σ h.1 h.2) := fun h h1 h2 =>
    congrArg (fun n => range (G.endPoint (fun _ => n) h.1 h.2)) (hσ h.1 h1 h2).1
  refine ⟨fun h h1 h2 => ?_, fun e h1 h2 => ?_, fun v hv hv' => ?_⟩
  · rw [hX ((stripEnd_subset G h).trans (hstrip _ h1 h2)), ← hr h h1 h2]
    exact hC.gate h (fun he => h1 (he ▸ rfl)) fun he => h2 (he ▸ rfl)
  · have key : ∀ {n n'} {A : Diagram n n} {A' : Diagram n' n'}, n' = n → HEq A' A → ∀ K : Set F,
        (∃ a, K ∩ range (G.diagramPoint (fun _ => n') e) =
          {G.diagramPoint (fun _ => n') e a, G.diagramPoint (fun _ => n') e (A'.1 a)}) →
        ∃ a, K ∩ range (G.diagramPoint (fun _ => n) e) =
          {G.diagramPoint (fun _ => n) e a, G.diagramPoint (fun _ => n) e (A.1 a)} := by
      rintro n _ A _ rfl h K hK
      exact eq_of_heq h ▸ hK
    rw [hX (hstrip e h1 h2)]
    exact fun x hx => key (hσ e h1 h2).1 (hσ e h1 h2).2 _ (hC.strip e h1 h2 x hx)
  · have hvp : G.vertexPoints σ' v = G.vertexPoints σ v := by
      ext x
      refine exists_congr fun h => and_congr_right fun hh => ?_
      obtain ⟨h1, h2⟩ := hf.fst_ne_of_mem hv hv' hh
      exact Set.ext_iff.1 (hr h h1 h2) x
    rw [hX (subset_union_of_subset_left (subset_biUnion_of_mem (u := G.disc)
      (show v ∈ {v | (G.halfEdges v).card ≠ 1 ∧ v ≠ _} from ⟨hv, hv'⟩)) _), ← hvp]
    intro x hx
    obtain ⟨h, hh, h', hh', hne, k, k', he⟩ := hC.disc v hv hv' x hx
    obtain ⟨l, hl⟩ := (hr h (hf.fst_ne_of_mem hv hv' hh).1 (hf.fst_ne_of_mem hv hv' hh).2).subset
      (mem_range_self k)
    obtain ⟨l', hl'⟩ := (hr h' (hf.fst_ne_of_mem hv hv' hh').1
      (hf.fst_ne_of_mem hv hv' hh').2).subset (mem_range_self k')
    exact ⟨h, hh, h', hh', hne, l, l', by rw [he, hl, hl']⟩

variable [IsManifold (𝓡 2) ∞ F] [T2Space F] {S E : ExtendedSurface} {P : BandedPoints S}
  {H : ExtendedBordismB E S} {κ : H.toBordismB.carrier → F × ℝ}
  {o : Manifold.Orientation (𝓡 2) F} {point : Fin nV → ℕ} {i₁ i₂ : Fin P.count}

/-- **A drawing over the wide interval of a fork does not change the curves off the fork.** -/
theorem IsFlatPresentation.exists_inter_offFork_eq (hκ : IsFlatPresentation G o point P H κ)
    (hi₁ : κ (H.toBordismB.outCollar (Manifold.halfLineMk 0, P.interval i₁ 0)) =
      (G.strip h₁.1 (if !h₁.2 then 1 else 0, 0), 0))
    (hi₂ : κ (H.toBordismB.outCollar (Manifold.halfLineMk 0, P.interval i₂ 0)) =
      (G.strip h₂.1 (if !h₂.2 then 1 else 0, 0), 0))
    (hf : IsFork G h₁ h₂ h₃) {γ : ℝ → S.surface.carrier} (hγ : IsWideInterval P i₁ i₂ γ) {ε₁ : ℝ}
    (hε₁ : 0 < ε₁) (hv : IsVertical H κ ε₁ C) :
    ∃ ε₀ > 0, ∀ (d : ℝ) (Y : Set (ℝ × ℝ)) (C' : Set F), d < ε₀ → (∀ z ∈ Y, |z.1| ≤ 1) →
      IsDrawnOver H κ γ d Y C C' → C' ∩ offFork G h₁ h₂ h₃ = C ∩ offFork G h₁ h₂ h₃ := by
  have hκc := hκ.contMDiff.continuous
  have hc := H.toBordismB.isCollarMap_outCollar
  have hoff : ∀ {h : Fin nE × Bool}, (G.halfEdges (G.ends h.1 !h.2)).card = 1 →
      (h = h₁ ∨ h = h₂) → ∀ {i : Fin P.count},
      κ (H.toBordismB.outCollar (Manifold.halfLineMk 0, P.interval i 0)) =
        (G.strip h.1 (if !h.2 then 1 else 0, 0), 0) → ∀ t ∈ Icc (-1 : ℝ) 1,
      shadow H κ 0 (P.interval i t) ∉ offFork G h₁ h₂ h₃ := fun {h} h1 h2 {i} hi t ht hx => by
    have h3 := ((hκ.image_interval (h := (h.1, !h.2)) (Finset.mem_filter.2 ⟨Finset.mem_univ _, h1⟩)
      hi).subset (mem_image_of_mem _ ht)).1
    have h4 := stripEnd_subset G _ h3
    rcases hx with hx | hx
    · obtain ⟨v, hv, hx⟩ := mem_iUnion₂.1 hx
      obtain ⟨b, hb, hxb⟩ := mem_stripEnd_of_mem_disc h4 hx
      have h5 := eq_of_mem_stripEnd h3 hxb
      simp only [Prod.mk.injEq, true_and] at h5
      exact hv.1 (by rw [← hb, ← h5, h1])
    · obtain ⟨e, he, hx⟩ := mem_iUnion₂.1 hx
      obtain rfl := eq_of_mem_edgeStrip h4 hx
      rcases h2 with rfl | rfl
      exacts [he.1 rfl, he.2 rfl]
  have hrim : IsClosed (levelZero H κ) := isClosed_singleton.preimage (continuous_snd.comp
    (hκc.comp ((continuous_outCollar_mk H).comp (Continuous.prodMk_right (0 : ℝ)))))
  have hγc : IsCompact (levelZero H κ ∩ γ '' Icc (-1) 1) :=
    (isCompact_Icc.image hγ.contMDiff.continuous).inter_left hrim
  obtain ⟨η, hη, hnot⟩ := exists_shadow_notMem (H := H) hκc (hγc.image (f := shadow H κ 0)
    (continuous_fst.comp (hκc.comp ((continuous_outCollar_mk H).comp
      (Continuous.prodMk_right (0 : ℝ)))))) (isClosed_partSupport G _ _ : IsClosed
        (offFork G h₁ h₂ h₃)) fun y hy ⟨y', ⟨hy', u, hu, hu'⟩, he⟩ hx => by
    obtain rfl : y' = y := congrArg Prod.snd (hc.injective (hκ.injective
      (Prod.ext he (Eq.trans hy' hy.symm))))
    have hps : shadow H κ 0 y' ∈ G.pointSurface := hx.imp
      (fun h => by
        obtain ⟨v, hv, h⟩ := mem_iUnion₂.1 h
        exact mem_iUnion₂.2 ⟨v, hv.1, h⟩)
      fun h => by
        obtain ⟨e, -, h⟩ := mem_iUnion₂.1 h
        exact mem_iUnion.2 ⟨e, h⟩
    obtain ⟨z, hz, hb⟩ := hκ.inside _ hps
    obtain rfl : z = H.toBordismB.outCollar (Manifold.halfLineMk 0, y') :=
      hκ.injective (hz.trans (Prod.ext rfl hy.symm))
    obtain ⟨i, t, ht, hit⟩ := hb ((hc.mem_boundary_iff _).2
      (Manifold.halfLineCoord_mk_of_nonneg le_rfl))
    obtain rfl : P.interval i t = y' := congrArg Prod.snd (hc.injective hit)
    by_cases h1 : i = i₁
    · exact hoff hf.left (Or.inl rfl) hi₁ t ht (h1 ▸ hx)
    · by_cases h2 : i = i₂
      · exact hoff hf.right (Or.inr rfl) hi₂ t ht (h2 ▸ hx)
      · exact hγ.off i h1 h2 t ht ⟨u, hu, hu'⟩
  refine ⟨min η ε₁, lt_min hη hε₁, fun d Y C' hd hY h => ?_⟩
  ext x
  refine and_congr_left fun hx => ?_
  by_cases hxd : ∀ y ∈ levelZero H κ, ∀ r ∈ Ico 0 d, shadow H κ r y ≠ x
  · exact h.off x hxd
  · push Not at hxd
    obtain ⟨y, hy, r, hr, rfl⟩ := hxd
    have hy' : y ∉ γ '' Icc (-1) 1 := fun h1 => hnot y hy 0 ⟨le_rfl, hη⟩ r
      ⟨hr.1, hr.2.trans (hd.trans_le (min_le_left _ _))⟩ ⟨y, ⟨hy, h1⟩, rfl⟩ hx
    rw [h.mem_iff y hy r (Ico_subset_Icc_self hr),
      hv y hy r ⟨hr.1, hr.2.trans (hd.trans_le (min_le_right _ _))⟩]
    refine ⟨fun h1 => h1.elim (fun ⟨z, hz, _, hzy⟩ => ?_) And.left, fun h1 => Or.inr ⟨h1, hy'⟩⟩
    exact (hy' ⟨z.1, abs_le.1 (hY z hz), hzy⟩).elim

end FurtherTheorems.GraphLikeBasis
