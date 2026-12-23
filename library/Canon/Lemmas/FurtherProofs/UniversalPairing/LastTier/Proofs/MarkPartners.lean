/-
Marks of two unions with a common part have the same footprints in its group.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.LastTier.Footprints
import Canon.Lemmas.FurtherProofs.UniversalPairing.LastTier.Proofs.AgreeingMarks
import Canon.Lemmas.FurtherProofs.UniversalPairing.TorusCount.Proofs.SurfaceTori

/-!
# Partners of marks

Two closed three-manifolds are unions of a common part and of other parts.  Let the other parts look
the same from the common surface, and let the fibre classes at the tori of the surface be the same
in both manifolds.  Then every mark of the one manifold that is visible in the group of the common
part has the same footprint there as a mark of the other manifold.

## Main results

* `UniversalPairing.IsFibreClass.map_of_map`: the fibre classes with members in the common part.
* `UniversalPairing.Mark.exists_footprint_eq`: the marks that are visible in the common part.
-/

open SimpleGraph MulAction Function

namespace UniversalPairing

/-- The elements of a subgroup that keep the image of a class. -/
theorem PowerClass.comap_stabilizer_map {P G : Type*} [Group P] [Group G] {f : P →* G}
    (hf : Injective f) (d : PowerClass P) :
    (stabilizer G (d.map f)).comap f = stabilizer P d :=
  Subgroup.ext fun x => (PowerClass.map_smul f x d).symm.congr_left.trans
    (PowerClass.map_injective hf).eq_iff

variable {G G' P E U U' : Type} [Group G] [Group G'] [Group P] [MulAction P E] [MulAction G U]
  [MulAction G' U'] {R : SimpleGraph U} {R' : SimpleGraph U'} {u : U} {u' : U'} {ε : E → U}
  {ε' : E → U'}

variable (hR : IsSurfaceTree G R) (hR' : IsSurfaceTree G' R')
include hR hR'

/-- **The fibre classes at a vertex** do not depend on the other parts if the classes at the tori
do not. -/
theorem IsFibreClass.map_of_map {f : P →* G} {f' : P →* G'} (h : IsVertexModel R u f ε)
    (h' : IsVertexModel R' u' f' ε') (hE : ∀ a : E, IsTorusGroup (stabilizer P a) →
      ∀ c : PowerClass P, c.Meets (stabilizer P a) → IsFibreClass (c.map f) →
        IsFibreClass (c.map f')) {c : PowerClass P} (hc : IsFibreClass (c.map f)) :
    IsFibreClass (c.map f') := by
  by_cases hcE : c ∈ edgeMarks P E
  · exact hR'.isFibreClass_map h' hcE
  · obtain ⟨a, ha, hca, -⟩ := hR.exists_torus h hc hcE
    rw [← h.map_stabilizer_edge, isTorusGroup_map_iff h.injective] at ha
    exact hE a ha c hca hc

namespace Mark

variable {H V V' : Type} [Group H] [MulAction G V] [MulAction G' V'] {T : SimpleGraph V}
  {T' : SimpleGraph V'} {v : V} {v' : V'} {k : P →* H} {f : H →* G} {f' : H →* G'}

/-- **Partners of marks**: a mark that is visible in the group of a common part has the same
footprint there as a mark of the other manifold. -/
theorem exists_footprint_eq (hf : IsVertexMap T v f) (hf' : IsVertexMap T' v' f')
    (h : IsVertexModel R u (f.comp k) ε) (h' : IsVertexModel R' u' (f'.comp k) ε')
    (hE : ∀ a : E, IsTorusGroup (stabilizer P a) → ∀ c : PowerClass P, c.Meets (stabilizer P a) →
      (IsFibreClass (c.map (f.comp k)) ↔ IsFibreClass (c.map (f'.comp k)))) {w : Mark G}
    (hw : (w.footprint (f.comp k)).IsVisible) :
    ∃ w' : Mark G', w'.footprint (f'.comp k) = w.footprint (f.comp k) := by
  -- classes of elements
  have hclass : ∀ {Q : Type} [Group Q] {g : Q →* G} {g' : Q →* G'}, Injective g → Injective g' →
      ∀ (j : P →* Q) {d : PowerClass Q} (hd : IsFibreClass (d.map g))
        (hd' : IsFibreClass (d.map g')), (fibre _ hd').footprint (g'.comp j) =
          (fibre _ hd).footprint (g.comp j) := fun {Q} _ {g g'} hg hg' j {d} hd hd' => by
    have key : ∀ {G : Type} [Group G] {g : Q →* G} (hg : Injective g) (hd : IsFibreClass (d.map g)),
        (fibre _ hd).footprint g = ⟨0, {x | .mk x = d}, stabilizer Q d⟩ := fun {G} _ {g} hg hd =>
      Footprint.ext rfl (Set.ext fun x => (PowerClass.map_injective hg).eq_iff (a := .mk x))
        (PowerClass.comap_stabilizer_map hg d)
    rw [footprint_comp, footprint_comp, key hg, key hg']
  have hk : Injective k := h.injective.of_comp (g := k)
  cases w with
  | fibre c hc =>
    rcases id hw with ⟨x, hx⟩ | hw'
    · replace hx : (PowerClass.mk x).map (f.comp k) = c := hx
      subst hx
      have hx := IsFibreClass.map_of_map hR hR' h h' (fun a ha c hca => (hE a ha c hca).1) hc
      exact ⟨fibre _ hx, hclass h.injective h'.injective (.id P) hc hx⟩
    · obtain ⟨a, ha, b, hb, hab⟩ := hw'.exists_not_commute
      have haa : a * a ∈ (stabilizer G c).comap (f.comp k) := mul_mem ha ha
      have hbb : b * b ∈ (stabilizer G c).comap (f.comp k) := mul_mem hb hb
      have hmem : ∀ x, f x • v = v := fun x => hf.range_eq.le ⟨x, rfl⟩
      obtain ⟨d, rfl⟩ := PowerClass.meets_range.1 (hf.range_eq.symm ▸ hc.meets_stabilizer
        hf.toIsCommutativeTree haa hbb (hmem _) (hmem _) fun h' => hab (h'.of_map h.injective))
      have hw₁ : IsLarge ((stabilizer H d).comap k) := by
        rw [← PowerClass.comap_stabilizer_map hf.injective]
        exact hw'
      have hw₂ : IsLarge (stabilizer H d) :=
        ((isLarge_map_iff hk).2 hw₁).mono (Subgroup.map_comap_le _ _)
      have hd : IsFibreClass (d.map f') := by
        refine ⟨fun e => hc.ne_one ?_, ((isLarge_map_iff hf'.injective).2 hw₂).mono ?_⟩
        · rw [← map_one f', ← PowerClass.map_mk] at e
          rw [PowerClass.map_injective hf'.injective e, PowerClass.map_mk, map_one]
        · rw [← PowerClass.comap_stabilizer_map hf'.injective]
          exact Subgroup.map_comap_le _ _
      exact ⟨fibre _ hd, hclass hf.injective hf'.injective k hc hd⟩
  | rigid K hK =>
    obtain ⟨x, hx, y, hy, hxy⟩ := hw
    obtain ⟨z, hz, -⟩ :=
      IsUnsplit.existsUnique_le_stabilizer hK.isRigidPiece.1 hf.toIsCommutativeTree
    have hmem : ∀ x, f x • v = v := fun x => hf.range_eq.le ⟨x, rfl⟩
    obtain rfl : z = v := by
      by_contra hne
      exact hxy ((Canon.TreeSplitting.commute_of_fix_two hf.isTree hf.adj_smul hf.commute hne
        (hz hx) (hmem _) (hz hy) (hmem _)).of_map h.injective)
    have e : (K.comap f).map f = K := Subgroup.map_comap_eq_self (hf.range_eq.symm ▸ hz)
    have hK' : IsSolidPiece ((K.comap f).map f') :=
      (isSolidPiece_map_iff hf'.toIsCommutativeTree hf'.injective hf'.range_eq).2
        ((isSolidPiece_map_iff hf.toIsCommutativeTree hf.injective hf.range_eq).1 (e.symm ▸ hK))
    have e' : ((K.comap f).map f').comap (f'.comp k) = K.comap (f.comp k) := by
      rw [← Subgroup.comap_comap, Subgroup.comap_map_eq_self_of_injective hf'.injective,
        Subgroup.comap_comap]
    exact ⟨rigid _ hK', Footprint.ext rfl (congrArg SetLike.coe e') e'⟩
  | torus A hA =>
    have hmap : (A.comap (f.comp k)).map (f.comp k) = A ⊓ stabilizer G u := by
      rw [Subgroup.map_comap_eq, h.range_eq, inf_comm]
    have hA0 : A ⊓ stabilizer G u ≠ ⊥ := fun e => hw
      ((Subgroup.map_eq_bot_iff_of_injective _ h.injective).1 (hmap.trans e))
    -- it is enough to find a bare torus with the same intersection
    suffices ∃ B, IsBareTorus B ∧ B.comap (f'.comp k) = A.comap (f.comp k) by
      obtain ⟨B, hB, e⟩ := this
      exact ⟨torus B hB, Footprint.ext rfl (congrArg SetLike.coe e) e⟩
    by_cases hAu : A ≤ stabilizer G u
    · rw [inf_eq_left.2 hAu] at hmap
      by_cases hAE : ∃ a : E, A.comap (f.comp k) ≤ stabilizer P a
      · -- a torus of the surface
        obtain ⟨a, ha⟩ := hAE
        obtain ⟨h1, h2⟩ := hR.eq_of_isFlat_of_le hA.toIsFlat (h.adj a) (by
          rw [← h.map_stabilizer_edge, ← hmap]
          exact Subgroup.map_mono ha)
        rw [← h.map_stabilizer_edge] at h1 h2
        have h3 : A.comap (f.comp k) = stabilizer P a :=
          Subgroup.map_injective h.injective (hmap.trans h2)
        have h4 := (isTorusGroup_map_iff h.injective).1 h1
        have h5 := (isTorusGroup_map_iff h'.injective).2 h4
        refine ⟨(stabilizer P a).map (f'.comp k), ⟨?_, ?_⟩, ?_⟩
        · rw [h'.map_stabilizer_edge] at h5 ⊢
          exact hR'.isFlat_of_isTorusGroup (h'.adj a) h5
        · rintro c hc ⟨_, ⟨x, hx, rfl⟩, rfl⟩
          refine hA.not_meets _ ((hE a h4 (.mk x) ⟨x, hx, rfl⟩).2 hc) ⟨_, ?_, rfl⟩
          exact h2.ge ⟨x, hx, rfl⟩
        · rw [Subgroup.comap_map_eq_self_of_injective h'.injective, h3]
      · have huniq : ∀ w : U, A ≤ stabilizer G w ↔ w = u := fun w => by
          refine ⟨fun hw => ?_, fun e => e ▸ hAu⟩
          by_contra hne
          obtain ⟨x, hx, hx'⟩ := exists_adj_between hR.isTree (Ne.symm hne)
          obtain ⟨a, rfl⟩ := h.adj_iff.1 hx
          refine hAE ⟨a, ?_⟩
          rw [← h.comap_stabilizer]
          exact Subgroup.comap_mono fun y hy =>
            smul_eq_of_between hR.isTree hR.adj_smul (hAu hy) (hw hy) hx'
        refine ⟨_, (hR'.isBareTorus_map h' (hR.comap_mem_innerTori h hA huniq)).1,
          Subgroup.comap_map_eq_self_of_injective h'.injective _⟩
    · have h1 := (hR.bijOn_inf_stabilizer u).mapsTo ⟨hA, hA0, hAu⟩
      replace h1 : A ⊓ stabilizer G u ∈ thinOverlaps G R u := h1
      rw [← hmap, h.map_mem_thinOverlaps, ← h'.map_mem_thinOverlaps] at h1
      obtain ⟨B, hB, e, -⟩ := hR'.exists_isBareTorus h1
      refine ⟨B, hB, Subgroup.map_injective h'.injective ?_⟩
      rw [Subgroup.map_comap_eq, h'.range_eq, inf_comm, e]

end Mark

end UniversalPairing
