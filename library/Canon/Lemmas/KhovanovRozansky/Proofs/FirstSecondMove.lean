import Canon.Bridge.Proofs.KhovanovRozansky.CommonMatching
import Canon.Bridge.Proofs.KhovanovRozansky.ShownSteps
import Canon.Lemmas.Diagram.ComponentEquiv
import Canon.Lemmas.KhovanovRozansky.InsideScalar
import Canon.Lemmas.KhovanovRozansky.MarkAction
import Canon.Lemmas.KhovanovRozansky.TriangleDisc

/-!
# First and second Reidemeister moves have one map

A step of a movie that is a Reidemeister move adding or removing crossings has one map on
Khovanov-Rozansky homology, even where several discs of the diagram could carry the move.  The map
of one disc followed by the inverse of that of another is induced inside one disc that contains,
without the crossings, at most two strands and some circles.  It commutes with the marks on these
circles, because the step tells to which component each circle goes, and so is a multiple of the
identity.

## Main results

* `KhovanovRozansky.DiscMatching.IsCreation.exists_eq_smul_id`: the multiple of the identity.
* `KhovanovRozansky.IsStepMap.eq_of_numCrossings_ne`: the step has one map.
-/

noncomputable section

open CategoryTheory
open scoped DirectSum

namespace Canon.LinkHomology

/-- A Reidemeister move takes a crossing to one crossing and different ones to different ones. -/
theorem ReidemeisterMove.crossing_eq_iff {D D' : LinkDiagram} (m : ReidemeisterMove D D')
    {c c' : Fin D.numCrossings} {d d' : Fin D'.numCrossings} (h : m.stepRel.crossing c d)
    (h' : m.stepRel.crossing c' d') : c = c' ↔ d = d' := by
  suffices key : ∃ f : Fin D.numCrossings → Fin D'.numCrossings, Function.Injective f ∧
      ∀ c d, m.stepRel.crossing c d → d = f c by
    obtain ⟨f, hf, he⟩ := key
    rw [he _ _ h, he _ _ h', hf.eq_iff]
  cases m with
  | one M => exact ⟨M.old, (Fin.cast_injective _).comp (Fin.castSucc_injective _), fun _ _ => id⟩
  | two M => exact ⟨M.old, (Fin.cast_injective _).comp (Fin.castAdd_injective _ _), fun _ _ => id⟩
  | three M =>
    exact ⟨_, (Fin.cast_injective _).comp (Equiv.injective (Equiv.swap _ _)), fun _ _ => id⟩
  | mirrorThree M =>
    exact ⟨_, (Fin.cast_injective _).comp (Equiv.injective (Equiv.swap _ _)), fun _ _ => id⟩

end Canon.LinkHomology

namespace KhovanovRozansky

open Canon.LinkHomology (DressedStep ReidemeisterMove)
open Canon.LinkHomology.KhovanovRozansky (resolutionParity DiagramMatching exists_isStepMap)
open Canon.Bridge.KhovanovRozansky

variable {X Y : Σ P : Diagram.PD, P.Orientation} {n : ℕ} {s : Knot.MovieStep X Y}
  {F : Knot.Frame X} {G : Knot.Frame Y} {E : Knot.LinkCobordism F.link G.link}

/-- A Reidemeister move takes darts at one crossing to darts at one crossing, and darts at two
crossings to darts at two. -/
theorem crossing_eq_iff_of_dart (hk : s.kind = .reidemeister)
    (hs : Knot.IsReidemeisterStep F G E s) {a b : X.1.Dart} {a' b' : Y.1.Dart}
    (ha : s.dart a a') (hb : s.dart b b') : a.1 = b.1 ↔ a'.1 = b'.1 := by
  obtain ⟨μ, -, -, -, -, -, hμ⟩ := hs.exists_dressedStep hk
  have key : ∀ {d d'}, s.dart d d' → μ.step.stepRel.crossing (μ.pre.crossing d.1)
      (μ.post.crossing.symm d'.1) := fun {d d'} h => by
    obtain ⟨x, rfl⟩ := (X.1.slotDart X.2).surjective d
    obtain ⟨y, rfl⟩ := (Y.1.slotDart Y.2).surjective d'
    rw [Diagram.PD.slotDart_fst, Diagram.PD.slotDart_fst]
    exact (μ.stepRel_crossing_iff_symm _ _).1 (hμ.2.1 x y h).1
  have h₁ := key ha
  have h₂ := key hb
  have hkind := hμ.1.trans hk
  refine (μ.pre.crossing.injective.eq_iff.symm.trans ?_).trans μ.post.crossing.symm.injective.eq_iff
  obtain ⟨S, T, pre, step, post⟩ := μ
  cases step with
  | move m => exact m.crossing_eq_iff h₁ h₂
  | unmove m => exact (m.crossing_eq_iff h₁ h₂).symm
  | relabel _ | birth _ | death _ | saddle _ _ => exact nomatch hkind

/-- A Reidemeister move takes components to components, and marks on components without crossings,
before or after the move, follow it. -/
theorem exists_component_equiv (hk : s.kind = .reidemeister)
    (hs : Knot.IsReidemeisterStep F G E s) :
    ∃ e : X.1.Component ≃ Y.1.Component,
      (∀ l l', s.loop l l' → e (X.1.loopComponent l) = Y.1.loopComponent l') ∧
      ∀ {L : DiscMatching X Y}, L.IsMadeBy s → ∀ x x', x' ∈ L.marks x →
        ((∃ l, L.marking.markLocation x = .inr l) ∨ ∃ l, L.marking'.markLocation x' = .inr l) →
          e (L.marking.markComponent x) = L.marking'.markComponent x' := by
  obtain ⟨Φ, e, -, -, -, -, -, -, -, -, -, -, -, -, hloop, hld, hdl⟩ := hs
  obtain ⟨a, ha, ha'⟩ := F.isMarking.exists_componentEquiv_of_loops F.loop
  obtain ⟨b, hb, hb'⟩ := G.isMarking.exists_componentEquiv_of_loops G.loop
  have key : ∀ l l', s.loop l l' → e (a (X.1.loopComponent l)) = b (Y.1.loopComponent l') :=
    fun l l' h => by rw [ha', hb', (hloop _ _).1 h]
  refine ⟨(a.trans e).trans b.symm, fun l l' h => b.symm_apply_eq.2 (key l l' h),
    fun {L} hL x x' hx hl => ?_⟩
  have h := hL.2.2.2.2.2.1 x x' hx
  have hedge : ∀ {Z : Σ P : Diagram.PD, P.Orientation} (d : Z.1.Dart),
      Z.1.componentOf (Z.1.edge d) = Z.1.componentOf d := fun d =>
    congrArg Sum.inl (Quotient.sound (.symm _ _ (.rel _ _ (.inl rfl))))
  rw [Equiv.trans_apply, Equiv.trans_apply, Equiv.symm_apply_eq]
  unfold LinkMarking.markComponent
  rcases hl₁ : L.marking.markLocation x with d | l <;>
    rcases hl₂ : L.marking'.markLocation x' with d' | l' <;> rw [hl₁, hl₂] at h
  · simp [hl₁, hl₂] at hl
  · show e (a (X.1.componentOf d)) = b (Y.1.loopComponent l')
    rw [hb']
    rcases h with h | h
    · rw [ha, (hdl _ _).1 h]
    · rw [← hedge, ha, (hdl _ _).1 h]
  · show e (a (X.1.loopComponent l)) = b (Y.1.componentOf d')
    rw [ha']
    rcases h with h | h
    · rw [hb, (hld _ _).1 h]
    · rw [← hedge, hb, (hld _ _).1 h]
  · exact key l l' (h.resolve_right fun h => by simp [hk] at h)

/-- The parity of the circles of the resolutions changes by that of a Reidemeister move. -/
theorem resolutionParity_add_stepParity (hs : Knot.IsReidemeisterStep F G E s) :
    resolutionParity (X.1.toLinkDiagram X.2) + stepParity X Y .reidemeister =
      resolutionParity (Y.1.toLinkDiagram Y.2) := by
  obtain ⟨-, e, -⟩ := hs
  have key : ∀ {Z : Σ P : Diagram.PD, P.Orientation} (K : Knot.Frame Z),
      resolutionParity (Z.1.toLinkDiagram Z.2) = (Z.1.numCrossings : ZMod 2) + K.n := fun K =>
    resolutionParity_toLinkDiagram
      ⟨K.diagram, ⟨K.comp, K.par, K.isMarking⟩, K.isProjectionOf.isDiagramOf⟩
  rw [key F, key G, ← Fin.equiv_iff_eq.1 ⟨e⟩, stepParity, add_right_comm, ← add_assoc,
    CharTwo.add_self_eq_zero, zero_add, add_comm]

/-- The mark of an arc from a mark to itself lies on a component without crossings. -/
theorem LinkMarking.exists_markComponent_of_get_eq {m : LinkMarking X}
    {a : Fin m.linkArcs.length} {x : m.MarkVar} (h : m.linkArcs.get a = (x, x)) :
    ∃ l, m.markComponent x = X.1.loopComponent l := by
  rcases m.mem_linkArcs_iff.1 (h ▸ List.get_mem m.linkArcs a) with ⟨e, r, r', hr, h⟩ | ⟨l, r, h⟩
  · have := (congrArg Prod.fst h).symm.trans (congrArg Prod.snd h)
    simp only [Marking.arcMark] at this
    obtain rfl : r = r' := by simpa using this
    omega
  · obtain rfl := congrArg Prod.fst h
    exact ⟨l, rfl⟩

namespace DiscMatching

variable {L : DiscMatching X Y} {p : ZMod 2}
  {R : Fin X.1.numCrossings → Fin Y.1.numCrossings → Prop}
  {C : Fin X.1.loops → Fin Y.1.loops → Prop}

/-- A matching with one or two arcs inside on the one side, and crossings on the other. -/
theorem isCreation_of_hasInside {k : ℕ} (hk : k ∈ ({1, 2} : Set ℕ))
    (hm : ∀ l, 0 < L.marking.loopMarks l) (hm' : ∀ l, 0 < L.marking'.loopMarks l)
    (hout : ∀ r r', r' ∈ L.positions r → L.marking.kind r = L.marking'.kind r' ∧
      List.Forall₂ (fun x x' => x' ∈ L.marks x) (L.marking.ends r) (L.marking'.ends r'))
    (hin : L.HasInside 0 k 0) (hin' : L.symm.HasInside k 0 k)
    (hR : ∀ c c', Sum.inl c' ∈ L.positions (.inl c) → R c c')
    (hC : ∀ x x' i k, x' ∈ L.marks x → L.marking.markLocation x = .inr i →
      L.marking'.markLocation x' = .inr k → C i k) : L.IsCreation R C :=
  let ⟨hc, hx, h2⟩ := arcs_of_hasInside (P := L.positions) (M := L.marks)
    (by rcases hk with rfl | rfl <;> decide) hm hin
  ⟨hm, hm', hout, hc, hR, hx, fun a h => by
    have : Nonempty {x // L.symm.positions (.inr (.inl x)) = none} := ⟨a, h⟩
    exact Nat.card_pos.ne' hin'.2.1, h2, hC⟩

/-- A matching made by a Reidemeister move that adds crossings, and the reverse of one made by a
move that removes crossings. -/
theorem isCreation_of_isMadeBy (hL : L.IsMadeBy s) (hk : s.kind = .reidemeister) :
    (X.1.numCrossings < Y.1.numCrossings →
      L.IsCreation (fun c c' => ∃ i i', s.dart (c, i) (c', i')) s.loop) ∧
    (Y.1.numCrossings < X.1.numCrossings →
      L.symm.IsCreation (fun c' c => ∃ i i', s.dart (c, i) (c', i')) fun l' l => s.loop l l') := by
  have key := card_inside_add_numCrossings fun r r' h => (hL.2.2.1 r r' h).1
  obtain ⟨hm, hm', hout, -, -, hloc, -, h⟩ := hL
  have hdart : ∀ c c', Sum.inl c' ∈ L.positions (.inl c) → ∃ i i', s.dart (c, i) (c', i') :=
    fun c c' h => ⟨_, _, (hout _ _ h).2.2 c c' rfl rfl⟩
  have hloop : ∀ x x' i k, x' ∈ L.marks x → L.marking.markLocation x = .inr i →
      L.marking'.markLocation x' = .inr k → s.loop i k := fun x x' i k hx hi hk' => by
    have := hloc x x' hx
    rw [hi, hk'] at this
    exact this.resolve_right fun h => by simp [hk] at h
  rw [hk] at h
  refine ⟨fun hlt => ?_, fun hlt => ?_⟩ <;> rcases h with h | ⟨k, hk, ⟨h, h'⟩ | ⟨h, h'⟩⟩
  · rw [h.1.1.1, h.2.1.1] at key
    omega
  · exact isCreation_of_hasInside hk hm hm' (fun r r' h => ⟨(hout r r' h).1, (hout r r' h).2.1⟩)
      h h'.1 hdart hloop
  · rw [h.1.1, h'.1] at key
    omega
  · rw [h.1.1.1, h.2.1.1] at key
    omega
  · rw [h.1, h'.1.1] at key
    omega
  · exact isCreation_of_hasInside (L := L.symm) hk hm' hm
      (fun r' r h => by
        have h := hout r r' (L.positions.mem_iff_mem.1 h)
        exact ⟨h.1.symm, (h.2.1.imp fun _ _ h => L.marks.mem_iff_mem.2 h).flip⟩)
      h' h.1 (fun c' c h => hdart c c' (L.positions.mem_iff_mem.1 h))
      fun x' x k i hx hk hi => hloop x x' i k (L.marks.mem_iff_mem.1 hx) hi hk

/-- A map of link homology that creates crossings in one disc, followed by one that removes them in
another disc, is a multiple of the identity. -/
theorem IsCreation.exists_eq_smul_id (hn : 0 < n) {L L' : DiscMatching X Y}
    (hL : L.IsCreation R C) (hL' : L'.IsCreation R C) (hR : ∀ c d d', R c d → R c d' → d = d')
    (hC : ∀ i j k, C i k → C j k → i = j)
    (hp : resolutionParity (X.1.toLinkDiagram X.2) + p =
      resolutionParity (Y.1.toLinkDiagram Y.2))
    {e : Fin X.1.loops → Y.1.Component} (he : ∀ M ∈ [L, L'], ∀ x x' l, x' ∈ M.marks x →
      M.marking.markLocation x = .inr l → M.marking'.markComponent x' = e l)
    {g : L.marking.Chain n →ₗ[ℚ] L.marking'.Chain n}
    {f : TotalHomology n X →ₗ[ℚ] TotalHomology n Y}
    (hg : L.IsInsideMap n p 0 0 g) (hf : L.Induces n p 0 0 g f)
    {g' : L'.marking'.Chain n →ₗ[ℚ] L'.marking.Chain n}
    {f' : TotalHomology n Y →ₗ[ℚ] TotalHomology n X}
    (hg' : L'.symm.IsInsideMap n p 0 0 g') (hf' : L'.symm.Induces n p 0 0 g' f') :
    ∃ c : ℚ, f' ∘ₗ f = c • LinearMap.id := by
  obtain ⟨M, hm, hm', hout, hends, hcr, hin, hun, h2, ⟨hLM, -⟩, -, hLM'⟩ :=
    hL.exists_common (n := n) hL' hR hC hp
  obtain ⟨h₁, u, hh₁, hi₁⟩ := hLM hg hf
  obtain ⟨h₂, v, hh₂, hi₂⟩ := hLM' hg' hf'
  obtain ⟨m, m', P, N⟩ := M
  have hA : CirclesInside m (P.trans P.symm) (N.trans N.symm) :=
    .of_matching hm (fun r r' h => (hout r r' h).2) hends hcr fun a ha x hx hN => by
      rcases hin a _ _ ha rfl with ⟨e, -⟩ | ⟨-, h, h'⟩
      · have hx' : x ∈ [(m.linkArcs.get a).1, (m.linkArcs.get a).2] := hx
        rw [← e, List.mem_cons, List.mem_singleton, or_self] at hx'
        exact Prod.ext hx'.symm (e.symm.trans hx'.symm)
      · have hx' : x ∈ [(m.linkArcs.get a).1, (m.linkArcs.get a).2] := hx
        rw [List.mem_cons, List.mem_singleton] at hx'
        rcases hx' with rfl | rfl
        · exact absurd hN h
        · exact absurd hN h'
  have hT := isInsideMap_comp (passesThrough_symm fun r r' h => (hout r r' h).1) hh₁ hh₂
  have hφ := Checks.KhovanovRozansky.induces_comp (P'' := P.trans P.symm) (M'' := N.trans N.symm)
    hi₁ hi₂
  rw [CharTwo.add_self_eq_zero] at hT hφ
  rw [add_zero (0 : ℤ), show (v • f') ∘ₗ (u • f) = ((v : ℚ) * u) • (f' ∘ₗ f) by
    rw [Units.smul_def, Units.smul_def, LinearMap.smul_comp, LinearMap.comp_smul, smul_smul]] at hφ
  have hN : ∀ {x}, x ∉ (N.trans N.symm) x → N x = none := fun {x} hx => by
    by_contra h
    obtain ⟨x', hx'⟩ := Option.ne_none_iff_exists'.1 h
    exact hx ((PEquiv.mem_trans _ _ _ _).2 ⟨x', hx', N.mem_iff_mem.2 hx'⟩)
  obtain ⟨c, hc⟩ := hA.exists_eq_smul_id hn hm
    (fun a b c ha hb hc => h2 a b c fun d hd => by
      have hd' : d = a ∨ d = b ∨ d = c := by simpa using hd
      have : IsStrand m (P.trans P.symm) d := by
        rcases hd' with rfl | rfl | rfl <;> assumption
      exact ⟨trans_symm_eq_none_iff.1 this.1, this.2⟩) hT hφ
    (A := fun x => markAction n (m.markComponent x))
    (fun x _ ε i j w z hw hz => by
      have h := (induces_markAction (n := n) hm x).2 ε i j w z ⟨hw.1, hw.2.1, hw.2.2, hz⟩
      rw [add_zero, add_zero] at h
      exact h)
    fun x hx => by
      obtain ⟨a, -, ha⟩ := hun x (hN hx)
      obtain ⟨l, hl⟩ := LinkMarking.exists_markComponent_of_get_eq ha
      have key : ∀ M ∈ [L, L'], M.IsCreation R C → ∃ x x', x' ∈ M.marks x ∧
          M.marking.markComponent x = X.1.loopComponent l ∧ M.marking'.markComponent x' = e l :=
        fun M hM h => by
          let y : M.marking.MarkVar := .inr (.inr ⟨l, ⟨0, h.loopMarks_pos l⟩⟩)
          obtain ⟨y', hy⟩ := Option.ne_none_iff_exists'.1 (h.mark_ne_none y)
          exact ⟨y, y', hy, rfl, he M hM y y' l hy rfl⟩
      obtain ⟨y, y', hy, ey, ey'⟩ := key L (by simp) hL
      obtain ⟨z, z', hz, ez, ez'⟩ := key L' (by simp) hL'
      have h₁ := hf.comp_markAction hL.loopMarks_pos hL.loopMarks_pos' (hg.1.1 y y' hy)
      have h₂ := hf'.comp_markAction hL'.loopMarks_pos' hL'.loopMarks_pos
        (hg'.1.1 z' z (L'.marks.mem_iff_mem.2 hz))
      change f' ∘ₗ markAction n (L'.marking'.markComponent z') =
        markAction n (L'.marking.markComponent z) ∘ₗ f' at h₂
      rw [ey, ey'] at h₁
      rw [ez, ez'] at h₂
      show (_ • (f' ∘ₗ f)) ∘ₗ markAction n (m.markComponent x) = _
      rw [hl, LinearMap.smul_comp, LinearMap.comp_smul, LinearMap.comp_assoc, h₁,
        ← LinearMap.comp_assoc, h₂, LinearMap.comp_assoc]
  refine ⟨((v : ℚ) * u)⁻¹ * c, ?_⟩
  rw [← smul_smul, ← hc, smul_smul, inv_mul_cancel₀ (mul_ne_zero v.ne_zero u.ne_zero), one_smul]

end DiscMatching

/-- What a morphism inside the disc of a Reidemeister move that adds or removes crossings induces is
a multiple of what an isomorphism inside another such disc induces. -/
theorem exists_eq_smul_of_isMadeBy (hn : 0 < n) (hk : s.kind = .reidemeister)
    (hne : X.1.numCrossings ≠ Y.1.numCrossings) (hs : Knot.IsReidemeisterStep F G E s)
    {L L₀ : DiscMatching X Y} (hL : L.IsMadeBy s) (hL₀ : L₀.IsMadeBy s)
    {g : L.marking.Chain n →ₗ[ℚ] L.marking'.Chain n}
    {g₀ : L₀.marking.Chain n →ₗ[ℚ] L₀.marking'.Chain n}
    {f f₀ : TotalHomology n X →ₗ[ℚ] TotalHomology n Y}
    (hg : L.IsInsideMap n (stepParity X Y .reidemeister) 0 0 g)
    (hf : L.Induces n (stepParity X Y .reidemeister) 0 0 g f)
    (hg₀ : L₀.IsLocalEquivalence n (stepParity X Y .reidemeister) g₀)
    (hf₀ : L₀.Induces n (stepParity X Y .reidemeister) 0 0 g₀ f₀) : ∃ c : ℚ, f = c • f₀ := by
  obtain ⟨-, h, hh, hN, hN'⟩ := hg₀
  obtain ⟨ψ, hψ, -⟩ := DiscMatching.existsUnique_induces (L := L₀.symm) hL₀.2.1 hL₀.1 hh.isChainMap
  have e₁ := DiscMatching.Induces.comp_eq_id hL₀.1 hN.isNullHomotopic hf₀ hψ
  have e₂ := DiscMatching.Induces.comp_eq_id (L := L₀.symm) hL₀.2.1 hN'.isNullHomotopic hψ hf₀
  obtain ⟨e, hloop, he⟩ := exists_component_equiv hk hs
  have hp := resolutionParity_add_stepParity hs
  have hcross := @crossing_eq_iff_of_dart X Y s F G E hk hs
  have hmade : ∀ M ∈ [L, L₀], M.IsMadeBy s := by simp [hL, hL₀]
  rcases hne.lt_or_gt with hlt | hlt
  · obtain ⟨c, hc⟩ := ((DiscMatching.isCreation_of_isMadeBy hL hk).1 hlt).exists_eq_smul_id hn
      ((DiscMatching.isCreation_of_isMadeBy hL₀ hk).1 hlt)
      (fun c d d' ⟨_, _, h⟩ ⟨_, _, h'⟩ => (hcross h h').1 rfl)
      (fun i j k h h' => Sum.inr_injective (e.injective ((hloop _ _ h).trans (hloop _ _ h').symm)))
      hp (e := fun l => e (X.1.loopComponent l)) (fun M hM x x' l hx hl =>
        (he (hmade M hM) x x' hx (.inl ⟨l, hl⟩)).symm.trans
          (congrArg (fun r => e (Sum.elim X.1.componentOf X.1.loopComponent r)) hl))
      hg hf hh hψ
    refine ⟨c, ?_⟩
    rw [← LinearMap.id_comp f, ← e₂, LinearMap.comp_assoc, hc, LinearMap.comp_smul,
      LinearMap.comp_id]
  · obtain ⟨c, hc⟩ := ((DiscMatching.isCreation_of_isMadeBy hL₀ hk).2 hlt).exists_eq_smul_id hn
      ((DiscMatching.isCreation_of_isMadeBy hL hk).2 hlt)
      (fun c d d' ⟨_, _, h⟩ ⟨_, _, h'⟩ => (hcross h h').2 rfl)
      (fun i j k h h' => Sum.inr_injective ((hloop _ _ h).symm.trans (hloop _ _ h')))
      (by rw [← hp, add_assoc, CharTwo.add_self_eq_zero, add_zero])
      (e := fun l => e.symm (Y.1.loopComponent l)) (fun M hM x x' l hx hl => by
        obtain ⟨N, hN, rfl⟩ := List.mem_map.1 (show M ∈ [L₀, L].map DiscMatching.symm from hM)
        rw [Equiv.eq_symm_apply]
        exact (he (hmade N (by simpa [or_comm] using hN)) x' x (N.marks.mem_iff_mem.1 hx)
          (.inr ⟨l, hl⟩)).trans (congrArg (Sum.elim Y.1.componentOf Y.1.loopComponent) hl))
      hh hψ hg hf
    refine ⟨c, ?_⟩
    rw [← LinearMap.comp_id f, ← e₁, ← LinearMap.comp_assoc, hc, LinearMap.smul_comp,
      LinearMap.id_comp]

/-- A Reidemeister move has an isomorphism inside one of its discs. -/
theorem exists_isLocalEquivalence (hn : 0 < n) (hk : s.kind = .reidemeister)
    (hs : Knot.IsReidemeisterStep F G E s) : ∃ L : DiscMatching X Y, L.IsMadeBy s ∧
      ∃ g, L.IsLocalEquivalence n (stepParity X Y .reidemeister) g := by
  obtain ⟨μ, V, V', -, -, hw, hμ⟩ := hs.exists_dressedStep hk
  obtain ⟨L₀, hL₀⟩ : ∃ L₀ : DiagramMatching μ.source μ.target, L₀.IsMadeBy μ.step := by
    have hkind := hμ.1.trans hk
    obtain ⟨S, T, pre, step, post⟩ := μ
    cases step with
    | move _ | unmove _ =>
      obtain ⟨-, L₀, -, hL₀, -⟩ := exists_isStepMap hn _
      exact ⟨L₀, hL₀⟩
    | relabel _ | birth _ | death _ | saddle _ _ => exact nomatch hkind
  rcases hd : DiagramMatching.dress μ.pre μ.post L₀ with ⟨ν, ν', h₁, h₂, σ, τ, α, h₃, h₄, h₅⟩
  obtain ⟨m, rfl⟩ : ∃ m, toLinkMarking X.2 m = ν := ⟨_, toLinkMarking_ofLinkMarking X.2 ν⟩
  obtain ⟨m', rfl⟩ : ∃ m, toLinkMarking Y.2 m = ν' := ⟨_, toLinkMarking_ofLinkMarking Y.2 ν'⟩
  have hL := isMadeBy_discMatching_reidemeister hμ hk (μ.hasOuterPoints_of_isSweptOut hw) hL₀ hd
  obtain ⟨g, hg⟩ := exists_isLocallyAssignedMap_of_isMadeBy_dress_inverse (h₁ := h₁) (h₂ := h₂)
    (h₃ := h₃) (h₄ := h₄) (h₅ := h₅) hn μ hμ.1 hL
    (isMadeBy_dress_inverse_reidemeister hμ.1 hk hL₀ hd hL hL (DiscMatching.hasDiscOf_self _))
    fun h => by simp [hk] at h
  rw [hk] at hg
  exact ⟨_, hL, g, hg⟩

/-- **A first or second Reidemeister move has one map.**  For `0 < n` a step of a movie that is a
Reidemeister move and changes the number of crossings has at most one map
`KhovanovRozansky.IsStepMap`, whatever discs can carry the move. -/
theorem IsStepMap.eq_of_numCrossings_ne (hn : 0 < n) (hk : s.kind = .reidemeister)
    (hne : X.1.numCrossings ≠ Y.1.numCrossings) {φ ψ : homologyObject n X ⟶ homologyObject n Y}
    (hφ : IsStepMap n s φ) (hψ : IsStepMap n s ψ) : φ = ψ := by
  obtain ⟨F, G, E, hE⟩ := hφ.1
  obtain ⟨-, F', G', -, E', -, -, hs, -, -⟩ := (Knot.Movie.represents_single s F [] G E).1 hE
  unfold Knot.MovieStep.IsRealizedBy at hs
  rw [hk] at hs
  obtain ⟨L₀, hL₀, g₀, hg₀⟩ := exists_isLocalEquivalence hn hk hs
  obtain ⟨f₀, hf₀, hi₀⟩ := DiscMatching.exists_induces_of_lift hL₀.2.1 hg₀.1.isChainMap
    (fun _ _ _ _ => LinkMarking.exists_isCycle_forget_eq hL₀.1)
    fun _ _ _ _ => DiscMatching.represents_zero_of_isCycleOver_zero hL₀.1 hL₀.2.1 hg₀.1.isChainMap
  suffices key : ∀ φ, IsStepMap n s φ → φ = Quot.mk _ ⟨f₀, _, hf₀⟩ from
    (key φ hφ).trans (key ψ hψ).symm
  rintro _ ⟨-, L, hL, ⟨g, f, hg, rfl, -, hi⟩, -⟩
  rw [hk] at hg hi
  replace hi : L.Induces n (stepParity X Y .reidemeister) 0 0 g f.1 :=
    (mul_zero (1 - (n : ℤ))) ▸ hi
  obtain ⟨c, hc⟩ := exists_eq_smul_of_isMadeBy hn hk hne hs hL hL₀ hg.1.2.2.2.1 hi hg₀ hi₀
  rcases eq_or_ne c 0 with rfl | h0
  · rw [hc, zero_smul] at hi
    have := hg.2.subsingleton_hom hL.1 hL.2.1 hi
    exact Subsingleton.elim _ _
  · exact (Quot.sound ⟨Units.mk0 c h0, hc⟩ : Quot.mk _ (⟨f₀, _, hf₀⟩ : {f : _ →ₗ[ℚ] _ //
      ∃ d, GradedModule.IsHomogeneous f d}) = _).symm

end KhovanovRozansky
