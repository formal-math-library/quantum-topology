import Canon.Lemmas.FurtherTheorems.TangleCobordism.Assembly.Proofs.Class
import Canon.Lemmas.FurtherTheorems.TangleCobordism.OneMark.ErasedFactors
import Canon.Lemmas.FurtherTheorems.TangleCobordism.OneMark.Forget
import Canon.Lemmas.FurtherTheorems.TangleCobordism.OneMark.TwoArcs

/-!
# The class of the maps that erase and add a mark

Between two frames of a movie of tangles the tangle rests and a mark is erased.  Both frames are
closed by one frame outside and drawn on one link frame.  The map that erases the mark, tensored
with the identity outside, induces a multiple of the identity of link homology: if the arc that
disappears does not close a component, it is compatible with erasing all marks but one.  So the map
and its sections have the class of the identity.

## Main results

* `FurtherTheorems.TangleCobordism.exists_induces_smul_id_of_isErasure`: a multiple of the identity.
* `FurtherTheorems.TangleCobordism.hasClass_id_of_isErasure`: the class of the identity.
-/

noncomputable section

open CategoryTheory KhovanovRozansky KhovanovRozansky.DiscMatching FurtherTheorems.TangleMovie
open scoped DirectSum

namespace FurtherTheorems.TangleCobordism

variable {X : Σ P : Diagram.PD, P.Orientation} {n : ℕ} {K : Knot.Frame X} {ι ι' : Type*}
  [Finite ι] [Finite ι'] {M : PlacedMarks (framePlacement K) ι}
  {M' : PlacedMarks (framePlacement K) ι'} {a b : ℕ} {ε : Fin a ⊕ Fin b → Bool}

section Arc

variable {D₀ D D' : MarkedCode ε} {c : ClosureDatum D₀ D M.linkMarking}
  {c' : ClosureDatum D₀ D' M'.linkMarking} {ρ : M.linkMarking.MarkVar → M'.linkMarking.MarkVar}
  {x y : M.linkMarking.MarkVar} {E : ErasedArc D D'} {γ₀ : D'.Index n}

/-- **Erasing a mark** together with an arc that does not close a component induces a multiple of
the identity. -/
theorem ErasesMark.exists_induces_smul_id (h : ErasesMark M M' ρ x y)
    (hM : ∀ l, 0 < M.linkMarking.loopMarks l) (hM' : ∀ l, 0 < M'.linkMarking.loopMarks l)
    (h₀ : ∀ z, ρ (c.mark₀ z) = c'.mark₀ z) (h₁ : ∀ z, ρ (c.mark₁ z) = c'.mark₁ (E.mark z))
    {i : Fin M.linkMarking.linkArcs.length}
    (hi : c.factor.symm (.inr (.inr (.inl E.arc))) = .inr (.inl i))
    (hc : ¬ M.linkMarking.IsClosingArc i)
    {F : M.linkMarking.Chain n →ₗ[ℚ] M'.linkMarking.Chain n} (hF : c.Extends c' (E.erase γ₀) F) :
    ∃ k : ℚ, Induces (X := X) (Y := X) ⟨M.linkMarking, M'.linkMarking, ⊥, ⊥⟩ n 0 0 0 F
      (k • LinearMap.id) := by
  have e := c.ends₁ (.inr (.inl E.arc))
  rw [hi] at e
  have e₁ : (M.linkMarking.linkArcs.get i).1 = c.mark₁ (D.arcs.get E.arc).1 :=
    List.head_eq_of_cons_eq e
  have e₂ : (M.linkMarking.linkArcs.get i).2 = c.mark₁ (D.arcs.get E.arc).2 :=
    List.head_eq_of_cons_eq (List.tail_eq_of_cons_eq e)
  have hg := hF.isChainMap (E.isMorphism_erase γ₀)
  have h₂ : ∀ d, IsLinkIdentityAt 0 0 F (.inl d : M.linkMarking.Position)
      (.inl d : M'.linkMarking.Position) := fun d => by
    obtain ⟨r', -, h₂, h₃⟩ := hF.exists_isLinkIdentityAt h₀ h₁ hi (r := .inl d) Sum.inl_ne_inr
    rwa [← ends_injOn _ ((h.ends_crossing d).trans h₂.symm) (by simp [LinkMarking.ends])] at h₃
  obtain ⟨k, hk⟩ := exists_forget_eq_smul hM hM' h.markLocation_apply (hF.map_smul_of_erase h₀ h₁)
    (by simpa only [add_zero] using (LinkMarking.isChainMap_zero_iff.1 hg).1) h₂ hc
    (hF.map_arcUp_of_erase hi) fun a ha => by
      obtain ⟨d | a' | q, hk, h₃, h₄⟩ := hF.exists_isLinkIdentityAt h₀ h₁ hi (r := .inr (.inl a))
        (by simpa using ha)
      · exact absurd hk Sum.inl_ne_inr
      · refine ⟨a', h₄, h.isClosingArc_iff ?_ ?_ hc ha h₃⟩
        · rw [e₁, e₂]
          exact c.mark₁_injective.ne E.ends_ne
        · rw [e₁, e₂, h₁, h₁, E.mark_ends]
      · exact absurd (Sum.inr.inj hk) Sum.inr_ne_inl
  exact ⟨k, induces_smul_id_of_forget_eq hg hk⟩

end Arc

section Frames

variable {F G H : Frame ε} {A : Set ((ℝ × ℝ × ℝ) × ℝ)} {r t : ℝ}
  {R : G.diagram.Mark → H.diagram.Mark → Prop} {E : ErasedArc G.diagram H.diagram}
  {c : ClosureDatum F.diagram G.diagram M.linkMarking}
  {c' : ClosureDatum F.diagram H.diagram M'.linkMarking} {γ₀ : H.diagram.Index n}

/-- **Erasing a mark** of a closed frame induces a multiple of the identity: a mark next to an arc
that closes a component can also be erased together with the other arc. -/
theorem exists_induces_smul_id_of_isErasure (hw : H.tangle.width = G.tangle.width)
    (hh : H.tangle.height = G.tangle.height) (h : IsClosedMarks M c) (h' : IsClosedMarks M' c')
    (hR : IsErasure A G H r t R) (hE : ∀ x y, R x y ↔ E.mark x = y)
    {f : M.linkMarking.Chain n →ₗ[ℚ] M'.linkMarking.Chain n} (hf : c.Extends c' (E.erase γ₀) f) :
    ∃ k : ℚ, Induces (X := X) (Y := X) ⟨M.linkMarking, M'.linkMarking, ⊥, ⊥⟩ n 0 0 0 f
      (k • LinearMap.id) := by
  classical
  have key : ∀ {R : G.diagram.Mark → H.diagram.Mark → Prop} {E : ErasedArc G.diagram H.diagram},
      IsErasure A G H r t R → (∀ x y, R x y ↔ E.mark x = y) → ∀ {i},
      c.factor.symm (.inr (.inr (.inl E.arc))) = .inr (.inl i) → ¬ M.linkMarking.IsClosingArc i →
      ∀ {f}, c.Extends c' (E.erase γ₀) f → ∃ k : ℚ,
        Induces (X := X) (Y := X) ⟨M.linkMarking, M'.linkMarking, ⊥, ⊥⟩ n 0 0 0 f
          (k • LinearMap.id) := fun hR hE i hi hc f hf => by
    obtain ⟨ρ, x, y, hρ, hρ'⟩ := exists_erasesMark h h' hR
    exact hρ.exists_induces_smul_id h.loopMarks_pos h'.loopMarks_pos
      (fun z => (hρ' _ _).1 (.inl ⟨z, rfl, rfl⟩))
      (fun z => (hρ' _ _).1 (.inr ⟨z, _, (hE z _).2 rfl, rfl, rfl⟩)) hi hc hf
  obtain ⟨i, hi, hi'⟩ := c.exists_linkArc E.arc
  by_cases hc : M.linkMarking.IsClosingArc i
  swap
  · exact key hR hE hi hc hf
  obtain ⟨h0, hT, x, y, hxy, -, h1, h2, h3, h4⟩ := hR
  have hb : ∀ q, G.diagram.marking.boundaryMark _ q ≠ y := by
    rintro q rfl
    obtain ⟨z, hz, h5⟩ := h4 (H.diagram.marking.boundaryMark _ q)
    exact hz (h.place_injective (h5.trans
      ((h'.place_boundaryMark q).trans (h.place_boundaryMark q).symm)))
  have hy : y = (G.diagram.arcs.get E.arc).1 ∨ y = (G.diagram.arcs.get E.arc).2 := by
    rcases E.eq_or_eq x y ((hE y _).1 ((h1 _).2 ((hE x _).2 rfl))).symm hxy with e | e <;> rw [← e]
    exacts [.inr rfl, .inl rfl]
  -- the other arc
  obtain ⟨j, hj, hj', hjc, hends⟩ := exists_other_arc M (y := c.mark₁ y) (i := i)
    (by rw [hi']; exact hy.imp (congrArg _) (congrArg _))
    (by rw [hi']; exact c.mark₁_injective.ne E.ends_ne) hc
  obtain ⟨j₀, hj₀⟩ : ∃ j₀, c.factor.symm (.inr (.inr (.inl j₀))) = .inr (.inl j) := by
    obtain ⟨s | s, hs⟩ := c.factor.symm.surjective (.inr (.inl j))
    · have e : c.mark₁ y ∈ M.linkMarking.ends (c.factor.symm (.inl s)) := by
        rw [hs]
        exact hj.elim (fun e => e ▸ .head _) fun e => e ▸ .tail _ (.head _)
      rw [c.ends₀, List.mem_reverse, List.mem_map] at e
      obtain ⟨z, -, hz⟩ := e
      obtain ⟨q, -, hq⟩ := (c.mark_eq_iff _ _).1 hz
      exact absurd hq.symm (hb q)
    · have hk := (c.kind₁ s).symm.trans (congrArg _ hs)
      rcases s with d | j₀ | q
      exacts [absurd hk Sum.inl_ne_inr, ⟨j₀, hs⟩, absurd (Sum.inr.inj hk) Sum.inr_ne_inl]
  obtain ⟨j', e, hj₁⟩ := c.exists_linkArc j₀
  obtain rfl := Sum.inl.inj (Sum.inr.inj (e.symm.trans hj₀))
  rw [hj₁] at hj hj'
  obtain ⟨w, hwy, hw'⟩ :
      ∃ w ≠ y, (w, y) = G.diagram.arcs.get j₀ ∨ (y, w) = G.diagram.arcs.get j₀ := by
    rcases hj with e | e <;> obtain rfl := c.mark₁_injective e
    exacts [⟨_, fun e => hj' (congrArg _ e.symm), .inr rfl⟩,
      ⟨_, fun e => hj' (congrArg _ e), .inl rfl⟩]
  have hu : ∀ z ≠ y, ∀ z', R (Function.update id y w z) z' ↔ R z z' := fun z hz z' => by
    rw [Function.update_of_ne hz]
    rfl
  have hR' : IsErasure A G H r t fun z z' => R (Function.update id y w z) z' := by
    refine ⟨h0, hT, w, y, hwy, ?_, fun z' => Iff.trans ?_ (hu w hwy z').symm,
      fun z hz z' => (hu z hz z').trans (h2 z hz z'), h3, h4⟩
    · rcases hw' with e | e
      exacts [.inl (e ▸ List.get_mem _ _), .inr (e ▸ List.get_mem _ _)]
    · show R (Function.update id y w y) z' ↔ R w z'
      rw [Function.update_self]
  obtain ⟨E', rfl, hE'⟩ := exists_erasedArc_of_isErasure hw hh hR' (j := j₀)
    (fun e => hj' (congrArg _ e)) ⟨E.mark w, by
      rcases hw' with e | e <;> rw [← e]
      exacts [⟨(hu w hwy _).2 ((hE _ _).2 rfl), by rw [Function.update_self]; exact (hE _ _).2 rfl⟩,
        ⟨by rw [Function.update_self]; exact (hE _ _).2 rfl, (hu w hwy _).2 ((hE _ _).2 rfl)⟩]⟩
  obtain ⟨f', hf'⟩ := c.exists_extends c' (E'.erase γ₀) (E'.isMorphism_erase γ₀).linear
  obtain ⟨k, hk⟩ := key hR' hE' e hjc hf'
  refine exists_induces_smul_id_of_erase F.isPlaced.2.2.1 H.isPlaced.2.2.1 h.loopMarks_pos
    h'.loopMarks_pos (fun _ _ e => ends_injective H e) hy
    (hj.imp (fun e => c.mark₁_injective e) fun e => c.mark₁_injective e) hb
    (fun z hz => (hE z _).1 ((hu z hz _).1 ((hE' z _).2 rfl))) (fun e' => hjc ?_) (fun s hs => ?_)
    hf hf' hk
  · rw [← e', hi] at e
    exact Sum.inl.inj (Sum.inr.inj e) ▸ hc
  · refine (hends (c.factor.symm (.inr s)) ?_).imp (fun e' => ?_) fun e' => ?_
    · rw [c.ends₁]
      exact List.mem_map_of_mem hs
    · exact Sum.inr_injective (c.factor.symm.injective (e'.trans hi.symm))
    · exact Sum.inr_injective (c.factor.symm.injective (e'.trans e.symm))

/-- When a mark is erased, the maps that erase it are those that identify the ends of an arc. -/
theorem exists_eq_erase (hw : H.tangle.width = G.tangle.width)
    (hh : H.tangle.height = G.tangle.height) (hR : IsErasure A G H r t R)
    {e : G.diagram.Chain n →ₗ[ℚ] H.diagram.Chain n} (he : IsErasing R n e) :
    ∃ (E : ErasedArc G.diagram H.diagram) (γ₀ : H.diagram.Index n),
      (∀ x y, R x y ↔ E.mark x = y) ∧ e = E.erase γ₀ := by
  obtain ⟨hX, j, hj, hy, hi, hu, hb⟩ := he
  obtain ⟨E, rfl, hE⟩ := exists_erasedArc_of_isErasure hw hh hR hj hy
  obtain ⟨γ₀, hγ₀⟩ := exists_isBase_tangle (n := n) (ends_ne_nil H.isPlaced.2.2.1)
  exact ⟨E, γ₀, hE, E.eq_erase (fun x => (hE x _).2 rfl) (ends_ne_nil G.isPlaced.2.2.1) hγ₀ hX hi hu
    hb⟩

/-- A multiple of the identity is homogeneous of degree zero. -/
theorem isHomogeneous_smul_id (c : ℚ) : GradedModule.IsHomogeneous
    (M := fun a : ℤ × ℤ => ModuleCat.of ℚ (linkHomology n X.1 X.2 a.1 a.2))
    (N := fun a : ℤ × ℤ => ModuleCat.of ℚ (linkHomology n X.1 X.2 a.1 a.2))
    (c • LinearMap.id) 0 := fun i y => by
  rw [add_zero]
  exact ⟨c • y, by rw [LinearMap.smul_apply, LinearMap.id_apply, map_smul]⟩

/-- A morphism that induces a nonzero multiple of the identity has the class of the identity. -/
theorem hasClass_id_of_induces {m m' : LinkMarking X} {f : m.Chain n →ₗ[ℚ] m'.Chain n} {k : ℚ}
    (hk : k ≠ 0)
    (h : Induces (X := X) (Y := X) ⟨m, m', ⊥, ⊥⟩ n 0 0 0 f (k • LinearMap.id)) :
    HasClass f (𝟙 (homologyObject n X)) :=
  ⟨0, 0, ⟨_, 0, isHomogeneous_smul_id k⟩, h, Quot.sound ⟨Units.mk0 k hk, rfl⟩⟩

/-- **The class of an erased mark**: a map that erases a mark, tensored with the identity outside,
has the class of the identity, and so has each of its sections. -/
theorem hasClass_id_of_isErasure (hw : H.tangle.width = G.tangle.width)
    (hh : H.tangle.height = G.tangle.height) (h : IsClosedMarks M c) (h' : IsClosedMarks M' c')
    (hR : IsErasure A G H r t R) {e : G.diagram.Chain n →ₗ[ℚ] H.diagram.Chain n}
    {g : H.diagram.Chain n →ₗ[ℚ] G.diagram.Chain n} (he : IsErasing R n e) (hg : IsMorphism 0 0 g)
    (heg : e ∘ₗ g = LinearMap.id) {e' : M.linkMarking.Chain n →ₗ[ℚ] M'.linkMarking.Chain n}
    {g' : M'.linkMarking.Chain n →ₗ[ℚ] M.linkMarking.Chain n} (he' : c.Extends c' e e')
    (hg' : c'.Extends c g g') :
    HasClass e' (𝟙 (homologyObject n X)) ∧ HasClass g' (𝟙 (homologyObject n X)) := by
  obtain ⟨E, γ₀, hE, rfl⟩ := exists_eq_erase hw hh hR he
  obtain ⟨k, hk⟩ := exists_induces_smul_id_of_isErasure hw hh h h' hR hE he'
  obtain ⟨k, hk₀, h₁, h₂⟩ := exists_ne_zero_induces_smul_id h.loopMarks_pos h'.loopMarks_pos hk
    (hg'.isChainMap hg) (ClosureDatum.Extends.unique c' c' (heg ▸ he'.comp hg')
      (ClosureDatum.extends_id c'))
  exact ⟨hasClass_id_of_induces hk₀ h₁, hasClass_id_of_induces (inv_ne_zero hk₀) h₂⟩

end Frames

end FurtherTheorems.TangleCobordism
