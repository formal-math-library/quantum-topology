/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.FittedSheets

/-!
# The triangles on the boundary under a fitted isomorphism

An isomorphism of `G`-graphs is isotopic to a homeomorphism that carries boxes to boxes.  The
isotopy moves triangles on the boundary of the manifold.  This is an isotopy of the triangles on the
boundary of the exterior, where the sheets stay.

## Main results

* `FurtherTheorems.GraphHQFT.Thickening.Fitting.nonempty_rimIsotopy`
-/

open Set Function
open scoped Manifold ContDiff unitInterval

universe v'

noncomputable section

namespace FurtherTheorems.GraphHQFT.Thickening.Fitting

open FurtherTheory.GraphHQFT (GGraph)

variable {X : Type v'} [TopologicalSpace X] {x : X} {P Q : GGraph X x} {f : P.Iso Q} (F : Fitting f)

/-- The maps of the complements of the graphs are bijections. -/
theorem bijective_offGraph (u : I) : Bijective (F.offGraph u) := by
  refine ⟨fun w w' h => Subtype.ext ((F.isHomeomorph_move u).injective (congrArg Subtype.val h)),
    fun q => ?_⟩
  obtain ⟨w, hw⟩ := (F.isHomeomorph_move u).surjective q
  exact ⟨⟨w, fun h => q.2 ((F.image_support u).le ⟨w, h, hw⟩)⟩, Subtype.ext hw⟩

/-- **Paths carried along the isotopy** on the boundary. -/
theorem exists_paths (g : C(↥Q.graph.supportᶜ, X)) (η : ∀ q, Path (g q) x) :
    ∃ η' : ∀ q, Path (g q) x, (∀ w : ↥P.graph.supportᶜ, (w : P.space.W) ∈
      (𝓡∂ (2 + 1)).boundary P.space.W → (η (F.offGraph 0 w)).Homotopic
        (((F.homotopy.evalAt w).map g.continuous).trans (η' (F.offGraph 1 w)))) ∧
      ∀ q : ↥Q.graph.supportᶜ, (q : Q.space.W) ∉ (𝓡∂ (2 + 1)).boundary Q.space.W → η' q = η q := by
  have key : ∀ q : ↥Q.graph.supportᶜ, ∃ p : Path (g q) x, (∀ (w : ↥P.graph.supportᶜ)
      (h : F.offGraph 1 w = q), (w : P.space.W) ∈ (𝓡∂ (2 + 1)).boundary P.space.W →
        (η (F.offGraph 0 w)).Homotopic (((F.homotopy.evalAt w).map g.continuous).trans
          (p.cast (congrArg g h) rfl))) ∧
      ((q : Q.space.W) ∉ (𝓡∂ (2 + 1)).boundary Q.space.W → p = η q) := fun q => by
    by_cases hq : (q : Q.space.W) ∈ (𝓡∂ (2 + 1)).boundary Q.space.W
    · obtain ⟨w, rfl⟩ := (F.bijective_offGraph 1).2 q
      refine ⟨((F.homotopy.evalAt w).map g.continuous).symm.trans (η (F.offGraph 0 w)),
        fun w' h _ => ?_, fun h => (h hq).elim⟩
      obtain rfl := (F.bijective_offGraph 1).1 h
      refine .symm (.trans (.symm (.trans_assoc _ _ _)) ?_)
      exact .trans (.hcomp (.trans_symm _) (.refl _)) (.refl_trans _)
    · refine ⟨η q, fun w h hw => (hq ?_).elim, fun _ => rfl⟩
      rw [← h]
      exact (F.move_mem_boundary_iff 1).2 hw
  choose η' h₁ h₂ using key
  exact ⟨η', fun w hw => h₁ _ w rfl hw, h₂⟩

/-- The map at the time `u` of the isotopy as a map of continuous maps. -/
def moveMap (u : I) : C(P.space.W, Q.space.W) :=
  ⟨F.move u, (F.isHomeomorph_move u).continuous⟩

variable (hF : ∀ u, ∀ w ∈ P.graph.body, w ∈ (𝓡∂ (2 + 1)).boundary P.space.W →
  F.move u w = f.toDiffeomorph w)

include hF in
/-- The isotopy moves the part of the boundary outside the boxes in itself. -/
theorem exists_move_eq (u : I) {w : P.space.W} (hw : w ∈ P.graph.exterior)
    (hb : w ∈ (𝓡∂ (2 + 1)).boundary P.space.W) :
    (∃ w' ∈ P.graph.exterior ∩ (𝓡∂ (2 + 1)).boundary P.space.W,
      f.toDiffeomorph w' = F.move u w) ∧
    ∃ w' ∈ P.graph.exterior ∩ (𝓡∂ (2 + 1)).boundary P.space.W,
      F.move u w' = f.toDiffeomorph w := by
  have hm : ∀ {w'}, f.toDiffeomorph w' ∈ (𝓡∂ (2 + 1)).boundary Q.space.W ↔
      w' ∈ (𝓡∂ (2 + 1)).boundary P.space.W := fun {w'} => by
    rw [← F.move_zero, F.move_mem_boundary_iff]
  constructor
  · obtain ⟨w', h⟩ : ∃ w', f.toDiffeomorph w' = F.move u w := f.toDiffeomorph.surjective _
    have hb' := hm.1 (h ▸ (F.move_mem_boundary_iff u).2 hb)
    refine ⟨w', ⟨fun hi => hw ?_, hb'⟩, h⟩
    rwa [← (F.isHomeomorph_move u).injective ((hF u w' (interior_subset hi) hb').trans h)]
  · obtain ⟨w', h⟩ := (F.isHomeomorph_move u).surjective (f.toDiffeomorph w)
    have hb' := (F.move_mem_boundary_iff u).1 (h ▸ hm.2 hb)
    refine ⟨w', ⟨fun hi => hw ?_, hb'⟩, h⟩
    rwa [← f.toDiffeomorph.injective ((hF u w' (interior_subset hi) hb').symm.trans h)]

variable {g : C(↥Q.graph.supportᶜ, X)} {η η' : ∀ q, Path (g q) x}
  (h₁ : ∀ w : ↥P.graph.supportᶜ, (w : P.space.W) ∈ (𝓡∂ (2 + 1)).boundary P.space.W →
    (η (F.offGraph 0 w)).Homotopic
      (((F.homotopy.evalAt w).map g.continuous).trans (η' (F.offGraph 1 w))))
  (h₂ : ∀ q : ↥Q.graph.supportᶜ, (q : Q.space.W) ∉ (𝓡∂ (2 + 1)).boundary Q.space.W → η' q = η q)
  {ι κ : Type} {s : ι → C(stdSimplex ℝ (Fin 3), Q.space.W)}
  (hs : ∀ i q, s i q ∈ Q.graph.body) {t : κ → C(stdSimplex ℝ (Fin 3), P.space.W)}
  (ht : ⋃ i, range (t i) = P.graph.exterior ∩ (𝓡∂ (2 + 1)).boundary P.space.W)
  (hv : ∀ i l, s i (stdSimplex.vertex l) ∉ Q.graph.support)
  (hv' : ∀ i l, t i (stdSimplex.vertex l) ∉ P.graph.support)

include hF h₁ h₂ hs ht hv hv' in
/-- **The isotopy of the triangles.** -/
theorem nonempty_rimIsotopy : Nonempty
    ((Q.graph.region g η (Sum.elim s fun i => (F.moveMap 0).comp (t i))).RimIsotopy
      (Sum.elim s fun i => (F.moveMap 1).comp (t i)) η') := by
  classical
  set R := Q.graph.region g η (Sum.elim s fun i => (F.moveMap 0).comp (t i))
  let B := (𝓡∂ (2 + 1)).boundary Q.space.W
  have hB : IsClosed B := (𝓡∂ (2 + 1)).isClosed_boundary (M := Q.space.W) (n := ∞) (by simp)
  let J : I → Q.space.W → Q.space.W := fun u q => F.move u (f.toDiffeomorph.symm q)
  have hJ : ∀ u w, J u (F.move 0 w) = F.move u w := fun u w => by
    rw [F.move_zero]
    exact congrArg (F.move u) (f.toDiffeomorph.toEquiv.symm_apply_apply w)
  have hJc : Continuous fun p : I × Q.space.W => J p.1 p.2 := F.continuous_move.comp
    (continuous_fst.prodMk (f.toDiffeomorph.symm.continuous.comp continuous_snd))
  -- the squares across the ends stay
  have hfix : ∀ u, ∀ q ∈ Q.graph.body, q ∈ B → J u q = q := by
    intro u q hq hqB
    obtain ⟨w, hw, rfl⟩ := F.image_body.ge hq
    have hwB := (F.move_mem_boundary_iff 1).1 hqB
    rw [hF 1 w hw hwB, ← F.move_zero, hJ, F.move_zero, hF u w hw hwB]
  -- the points of the triangles
  have hmem : ∀ w ∈ P.graph.exterior ∩ (𝓡∂ (2 + 1)).boundary P.space.W, F.move 0 w ∈ R.rim :=
    fun w hw => by
      obtain ⟨i, q, rfl⟩ := mem_iUnion.1 (ht.ge hw)
      exact mem_iUnion.2 ⟨.inr i, q, rfl⟩
  have hcases : ∀ q ∈ R.rim, q ∈ Q.graph.body ∨
      ∃ w ∈ P.graph.exterior ∩ (𝓡∂ (2 + 1)).boundary P.space.W, F.move 0 w = q := fun q hq => by
    obtain ⟨i | i, p, rfl⟩ := mem_iUnion.1 hq
    exacts [.inl (hs i p), .inr ⟨_, ht.le (mem_iUnion.2 ⟨i, p, rfl⟩), rfl⟩]
  let m : I × R.rim → Q.space.W := fun z => if z.2.1 ∈ B then J z.1 z.2.1 else z.2.1
  have hc : Continuous fun z : I × R.rim => z.2.1 := continuous_subtype_val.comp continuous_snd
  have hmc : Continuous m := by
    refine Continuous.if (fun z hz => ?_) (hJc.comp (continuous_fst.prodMk hc)) hc
    have h₀ : z.2.1 ∈ B := (hB.preimage hc).frontier_subset hz
    refine hfix _ _ ?_ h₀
    have h₃ : z ∈ closure {z : I × R.rim | z.2.1 ∉ B} := by
      rw [frontier_eq_closure_inter_closure] at hz
      exact hz.2
    refine closure_minimal (fun z hz => ?_)
      (Q.graph.isCompact_body.isClosed.preimage hc) h₃
    refine (hcases _ z.2.2).resolve_right ?_
    rintro ⟨w, hw, h⟩
    exact hz (h ▸ (F.move_mem_boundary_iff 0).2 hw.2)
  have hmB : ∀ u (q : R.rim), m (u, q) ∈ B ↔ q.1 ∈ B := fun u q => by
    by_cases hq : q.1 ∈ B
    · refine iff_of_true ?_ hq
      rw [show m (u, q) = J u q.1 from if_pos hq]
      refine (F.move_mem_boundary_iff u).2 ((F.move_mem_boundary_iff 0).1 ?_)
      rwa [F.move_zero, show f.toDiffeomorph (f.toDiffeomorph.symm q.1) = q.1 from
        f.toDiffeomorph.toEquiv.apply_symm_apply q.1]
    · exact iff_of_eq (congrArg (· ∈ B) (if_neg hq))
  have hmr : ∀ z, m z ∈ R.rim := fun z => by
    by_cases hq : z.2.1 ∈ B
    · rw [show m z = J z.1 z.2.1 from if_pos hq]
      rcases hcases _ z.2.2 with h | ⟨w, hw, h⟩
      · rw [hfix _ _ h hq]
        exact z.2.2
      · obtain ⟨w', hw', h'⟩ := (F.exists_move_eq hF z.1 hw.1 hw.2).1
        rw [← h, hJ, ← h', ← F.move_zero]
        exact hmem w' hw'
    · rw [show m z = z.2.1 from if_neg hq]
      exact z.2.2
  have hJi : ∀ u, Injective (J u) := fun u =>
    (F.isHomeomorph_move u).injective.comp f.toDiffeomorph.toEquiv.symm.injective
  have hJ₀ : ∀ q, J 0 q = q := fun q =>
    (F.move_zero _).trans (f.toDiffeomorph.toEquiv.apply_symm_apply q)
  have hms : ∀ u (q : R.rim), q.1 ∈ Q.graph.body → m (u, q) = q.1 := fun u q hq => by
    by_cases hB : q.1 ∈ B
    exacts [(if_pos hB).trans (hfix u _ hq hB), if_neg hB]
  have hface : ∀ i q, (Sum.elim s fun i => (F.moveMap 1).comp (t i) : ι ⊕ κ → _) i q =
      m (1, R.rimFace i q) := by
    rintro (i | i) q
    · exact (hms 1 (R.rimFace (.inl i) q) (hs i q)).symm
    · refine .symm ((if_pos ((F.move_mem_boundary_iff 0).2 ?_)).trans (hJ 1 (t i q)))
      exact (ht.le (mem_iUnion.2 ⟨i, q, rfl⟩)).2
  have hway : ∀ (v v' : ↥Q.graph.supportᶜ) (hr : v.1 ∈ R.rim), v'.1 = m (1, ⟨v.1, hr⟩) →
      ∃ p : Path v v', (∀ t, (p t : Q.space.W) = m (t, ⟨v.1, hr⟩)) ∧
        (η v).Homotopic ((p.map g.continuous).trans (η' v')) := by
    intro v v' hr h
    by_cases hv : v.1 ∈ B
    · obtain ⟨w, rfl⟩ := (F.bijective_offGraph 0).2 v
      have hm : ∀ t, m (t, ⟨(F.offGraph 0 w).1, hr⟩) = F.move t w := fun t =>
        (if_pos hv).trans (hJ t w)
      obtain rfl : v' = F.offGraph 1 w := Subtype.ext (h.trans (hm 1))
      exact ⟨F.homotopy.evalAt w, fun t => (hm t).symm, h₁ w ((F.move_mem_boundary_iff 0).1 hv)⟩
    · obtain rfl : v' = v := Subtype.ext (h.trans (if_neg hv))
      refine ⟨.refl v', fun t => (if_neg hv).symm, ?_⟩
      rw [h₂ v' hv]
      exact (Path.Homotopic.refl_trans _).symm
  have hn : ∀ i l, R.face i (stdSimplex.vertex l) ∉ Q.graph.support := by
    rintro (i | i) l
    exacts [hv i l, (F.offGraph 0 ⟨_, hv' i l⟩).2]
  have hn' : ∀ i l, (Sum.elim s fun i => (F.moveMap 1).comp (t i) : ι ⊕ κ → _) i
      (stdSimplex.vertex l) ∉ Q.graph.support := by
    rintro (i | i) l
    exacts [hv i l, (F.offGraph 1 ⟨_, hv' i l⟩).2]
  refine ⟨⟨⟨fun z => ⟨m z, hmr z⟩, hmc.subtype_mk _⟩, fun q => Subtype.ext ?_, fun u =>
    ⟨fun q q' h => ?_, fun q => ?_⟩, hface, fun i l => ?_⟩⟩
  · by_cases hq : q.1 ∈ B
    exacts [(if_pos hq).trans (hJ₀ _), if_neg hq]
  · have h : m (u, q) = m (u, q') := congrArg Subtype.val h
    have hB : q.1 ∈ B ↔ q'.1 ∈ B := by rw [← hmB u q, ← hmB u q', h]
    by_cases hq : q.1 ∈ B
    · exact Subtype.ext (hJi u ((if_pos hq).symm.trans (h.trans (if_pos (hB.1 hq)))))
    · exact Subtype.ext ((if_neg hq).symm.trans (h.trans (if_neg fun h => hq (hB.2 h))))
  · rcases hcases _ q.2 with h | ⟨w, hw, h⟩
    · exact ⟨q, Subtype.ext (hms u q h)⟩
    · obtain ⟨w', hw', h'⟩ := (F.exists_move_eq hF u hw.1 hw.2).2
      exact ⟨⟨_, hmem w' hw'⟩, Subtype.ext ((if_pos ((F.move_mem_boundary_iff 0).2 hw'.2)).trans
        ((hJ u w').trans (h'.trans ((F.move_zero w).symm.trans h))))⟩
  · obtain ⟨p, hp, hη⟩ := hway ⟨_, hn i l⟩ ⟨_, hn' i l⟩ (R.rimFace i (stdSimplex.vertex l)).2
      (hface i _)
    exact Region.RimIsotopy.exists_way_of_eq ⟨hn i l, hn' i l, p, hp, hη⟩

end FurtherTheorems.GraphHQFT.Thickening.Fitting

end
