/-
Lemmas only: a copy of the development in Detection/Proofs/Collar/CanCollar
over the quick check of stars.
-/
import Canon.Lemmas.FloerLinks.Detection.Lattice.CollarRefine
import Canon.Lemmas.FloerLinks.Detection.Proofs.Collar.Assembly
import Canon.Lemmas.FloerLinks.Detection.Proofs.Collar.RimMargins
import Canon.Lemmas.FloerLinks.Detection.Proofs.Collar.RimPlacing
import Canon.Lemmas.FloerLinks.Detection.Proofs.Collar.RimStart
import Canon.Lemmas.FurtherTheory.GrigsbyNi.Proofs.SampledAssembly
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.Placing.SmallPath
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.Splitting.Children.Modelled
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.Splitting.SlabIsProduct

/-!
# Collars of regions of sampled layouts

In the lattice refined three times a parallel sheet of a twin is placed with its rim in the faces
of the other sign, next to those of its own.  Cutting along it keeps the layout sampled, leaves no
corner of the sign of the sheet in the faces of the region beyond and none of the other sign if
there was none before.  So two such cuts, one for each sign, collar the region.

## Main results

* `FurtherTheory.GrigsbyNi.collarPlaced`: a parallel sheet is placed, without new corners.
* `FurtherTheory.GrigsbyNi.canBeCollared_closed`: a modelled piece can be collared.
-/

noncomputable section

open Set Grid.Cubical Canon.Sutured
open Canon (SphereThree toSphereThree)
open FloerLinks.Detection (scaled refinedCurve refinedNext)
open FloerLinks.Detection.Collar (collarSheet exists_isNarrow exists_isVertical)
open scoped Manifold ContDiff

namespace FurtherTheory.GrigsbyNi

open FloerLinks FloerLinks.Lattice

/-- **A collar is placed without new corners**: if fine samplings split a layout along it, then
the region beyond has no corner of the sign of the collar in its faces, nor of a sign of which the
region had none. -/
theorem collarPlaced (hchild : ChildrenModelled) {a : ℝ} (ha : a = 1 ∨ a = -1)
    (T : Bool → Prop) :
    CollarPlaced a
      (fun L K c => ∃ S next, L.IsSampledAt K S next ∧ ∀ b, T b → L.HasNoCornerAt S next c b)
      fun L K c => ∃ S next, L.IsSampledAt K S next ∧
        ∀ b, b = decide (a < 0) ∨ T b → L.HasNoCornerAt S next c b := by
  intro P N κ L c₀ e hN ht hE hf hreg hm b hb
  have ha2 : a ^ 2 = 1 := by rcases ha with rfl | rfl <;> norm_num
  choose δ hδ using fun Q : Piece SphereThree => exists_isNarrow Q
  choose Φ ρ hΦ using fun Q : Piece SphereThree => exists_isVertical Q
  obtain ⟨κ', e', hκ', hreg₁, hL, hm'⟩ := hm.exists_collarModel hN hreg
  have hk : (0 : ℕ) < 3 := by norm_num
  have hN' : 0 < N * 3 := Nat.mul_pos hN hk
  obtain ⟨c₁, hc₁, hsmall⟩ := exists_extendedSheet_small hN' hreg₁ hL hm' hκ' hf
  obtain ⟨c₂, hc₂, hmargins⟩ := hm'.exists_rimMargins hN' hreg₁ hκ' hf
    (fun v C hC o A B hAB hAC hBC => Layout.isPlanarAt_refined hk
      (fun h => hC (by cases C <;> exact h)) hAB hAC hBC) ha
  obtain ⟨P₂, η, e₂, g, htw, hη, hg, heq, hzero, b₀, hb₀, hkept⟩ :=
    hmargins (max c₁ c₂) (le_max_right _ _) (max_lt hc₁ hc₂)
      (fun Q => min (b Q) (min (δ Q) (ρ Q))) fun Q =>
        lt_min (hb Q) (lt_min (hδ Q).pos (hΦ Q).pos)
  simp only [mem_Ioo, lt_min_iff] at hη
  obtain ⟨hη₀, hηb, hηδ, hηρ⟩ := hη
  have hf₂ : P₂.filled = ∅ := htw.2.1.trans hf
  have hsheet := (hδ P₂).isSheet ha2 hη₀ hηδ.le hf₂
  obtain ⟨W, hW, hWsub, hslab⟩ := hg.exists_slabLike_of_rim hN' hreg₁.acute ha hzero
  obtain ⟨b₁, g₂, hb₁, hb₁7, hb₁15, hext, -, hr, hne, hst, hsm⟩ :=
    hsmall P₂ _ e₂ g W htw hsheet hg heq hW (fun y hy => hWsub ⟨by
      have hx : e'.symm (toSphereThree y) ∈ P.edge := hy.1
      show P₂.height (e₂.symm (toSphereThree y)) = 0
      rw [← e'.apply_symm_apply (toSphereThree y), ← heq hx, e₂.symm_apply_apply]
      exact (htw.edge_eq.symm ▸ hx : e'.symm (toSphereThree y) ∈ P₂.edge),
      hy.2.mono (le_max_left _ _)⟩) hslab b₀ hb₀
  obtain ⟨hnone, hsame, hopp, hgraph, hascent⟩ := hkept b₁ g₂ hb₁ hb₁7 hb₁15 hr hne
  obtain ⟨g', hg', hrim⟩ := exists_placed_hasOppositeRim hN' hreg₁ hf₂ hext hsm hst ha hnone
    hsame hopp hgraph hascent
  refine ⟨3, P₂, η, κ', e₂, g', hk, htw, ⟨hη₀, hηb⟩, hg', ?_⟩
  obtain ⟨ε, -, hadm⟩ := hsheet.exists_isAdmissibleWidth one_pos
  have hE₂ := htw.hasEdgeSutures hE
  have hi :
      IsInsertable P₂ (collarSheet P₂ a η) ε (N * 3) κ' (L.refined 3) (scaled 3 c₀) e₂ g' :=
    ⟨hN', htw.isTaut ht, hE₂, hf₂, hsheet,
      Detection.Collar.meetsEdge (hΦ P₂) ha2 hη₀ hηρ hE₂,
      Detection.Collar.hasReachingRim ha2, hadm, hreg₁, hg'⟩
  refine ((IsInsertable.collar_sampled (hi := hi)) hchild ha (d := κ' / 2) (by linarith) hrim).mono fun M R d l h => ?_
  intro slab L' c hc hcs hfar K hK
  rintro ⟨S, next, hS, hT⟩
  have hcoarse : coarseCube 3 (scaled 3 c₀) = c₀ := (Detection.coarseCube_scaled hk c₀).1
  have hc' : SameRegion L.sheets c₀ (coarseCube 3 (scaled 3 c₀)) := by rw [hcoarse]; exact .refl
  have hiff : ∀ c, SameRegion (L.refined 3).sheets (scaled 3 c₀) (coarseCube M c) ↔
      SameRegion L.sheets c₀ (coarseCube (3 * M) c) := fun c => by
    rw [Layout.sameRegion_refined_iff hk, hcoarse, coarseCube_coarseCube]
  obtain ⟨S', next', hS', hno⟩ := h c ((hiff c).2 hc) hcs hfar (coarseCube 3 ⁻¹' K)
    (by rwa [Set.mem_preimage, hcoarse]) _ _
    (hS.refine hreg hk (Layout.mem_refined hk) fun _ _ _ hs => Layout.refined_keep hk hs)
  refine ⟨S', next', ?_, fun b' hb' => hno b' (hb'.imp_right fun hb' =>
    (hT b' hb').refined hS.curve hk hc')⟩
  simpa only [Set.preimage, mem_ofPred_eq, coarseCube_coarseCube, hiff] using hS'

/-- **A modelled piece can be collared.** -/
theorem canBeCollared_closed : CanBeCollared := by
  refine canBeCollared childrenModelled slabIsProduct
    (fun P N κ L c₀ e hN ht hE hf hreg hm b hb => ?_) (J := fun L K c => ∃ S next,
      L.IsSampledAt K S next ∧
        ∀ b, b = decide ((1 : ℝ) < 0) ∨ False → L.HasNoCornerAt S next c b)
    fun P N κ L c₀ e hN ht hE hf hreg hm b hb => ?_
  · obtain ⟨k, P₂, η, κ', e', g, hk, htw, hη, hg, h⟩ :=
      collarPlaced childrenModelled (.inl rfl) (fun _ => False) P N κ L c₀ e hN ht hE hf hreg hm
        b hb
    refine ⟨k, P₂, η, κ', e', g, hk, htw, hη, hg, h.mono fun M R d l h => ?_⟩
    intro slab L' c hc hcs hfar K hK
    rintro ⟨S, next, hS⟩
    exact h c hc hcs hfar K hK ⟨S, next, hS, fun _ h => h.elim⟩
  · obtain ⟨k, P₂, η, κ', e', g, hk, htw, hη, hg, h⟩ :=
      collarPlaced childrenModelled (.inr rfl) _ P N κ L c₀ e hN ht hE hf hreg hm b hb
    refine ⟨k, P₂, η, κ', e', g, hk, htw, hη, hg, h.mono fun M R d l h => ?_⟩
    intro slab L' c hc hcs hfar K hK hs
    obtain ⟨S₀, next₀, hS₀, -⟩ := id hs
    obtain ⟨S, next, hS, hno⟩ := h c hc hcs hfar K hK hs
    refine ⟨S, next, Layout.isCollaredAt_of_hasNoCornerAt hS ?_ (fun b' => hno b' ?_), hS⟩
    · rintro (h' | ⟨-, h'⟩)
      · exact hK (hS₀.regions _ _ hc.symm h')
      · exact h' .refl
    · cases b' <;> norm_num

end FurtherTheory.GrigsbyNi

end
