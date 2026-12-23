/-
Loops of steps are trivial when those off the parallel copies of sides are.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.Proofs.BasedSides.AnchorExists
import Canon.Lemmas.FurtherTheory.FloerNaturality.Proofs.BasedSides.Bends
import Canon.Lemmas.FurtherProofs.FloerNaturality.GenericSide.Proofs.Generic

/-!
# Loops of steps

The sides that a composite of steps passes through are turned near the basepoint until they have one
germ there. The turned composite consists of bends off the basepoint and of diffeomorphisms at rest
near it, so it respects the comparison with a side in general position to all of them. Hence all
loops of steps are trivial as soon as the loops off a parallel copy of a side are.

## Main definitions

* `FurtherProofs.FloerNaturality.SameGerm`: sides that agree near the basepoint.

## Main results

* `FurtherProofs.FloerNaturality.exists_sameGerm_image`: sides are turned to a given germ.
* `FurtherProofs.FloerNaturality.isSimpleOff_of_parallels`: all loops of steps are trivial.
-/

noncomputable section

open CategoryTheory Set Metric Filter Function FloerAnalysis
open scoped Manifold ContDiff Topology

universe u v

namespace FurtherProofs.FloerNaturality

open Canon HandleCalculus FurtherTheory.FloerNaturality SideFunctor

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {X : BasedThreeManifold} {U V W U' V' : BasedSide X}

/-! ### Sides with one germ -/

/-- The sides agree near the basepoint. -/
def SameGerm (U V : BasedSide X) : Prop :=
  ∀ᶠ x in 𝓝 X.basepoint, (x ∈ U.carrier ↔ x ∈ V.carrier)

theorem SameGerm.symm (h : SameGerm U V) : SameGerm V U :=
  h.mono fun _ hx => hx.symm

theorem SameGerm.trans (h : SameGerm U V) (h' : SameGerm V W) : SameGerm U W :=
  (h.and h').mono fun _ hx => hx.1.trans hx.2

/-- The points of the image of a side. -/
theorem mem_image_iff (U : BasedSide X) (d : BasedDiffeomorphism X X) (x : X.carrier) :
    x ∈ (U.image d).carrier ↔ d.toDiffeomorph.symm x ∈ U.carrier :=
  Set.ext_iff.1 (d.toDiffeomorph.toHomeomorph.image_eq_preimage_symm U.carrier) x

/-- Based diffeomorphisms carry sides with one germ to such. -/
theorem SameGerm.image (h : SameGerm U V) (d : BasedDiffeomorphism X X) :
    SameGerm (U.image d) (V.image d) := by
  have h1 : Tendsto d.toDiffeomorph.symm (𝓝 X.basepoint) (𝓝 X.basepoint) :=
    d.toDiffeomorph.symm.continuous.tendsto' _ _
      (d.toDiffeomorph.symm_apply_eq.2 d.map_basepoint.symm)
  exact (h1.eventually h).mono fun x hx => by rw [mem_image_iff, mem_image_iff, hx]

/-- **Sides are turned to a given germ** at the basepoint. -/
theorem exists_sameGerm_image (U V : BasedSide X) :
    ∃ d : BasedDiffeomorphism X X, d.IsIsotopicToId ∧ SameGerm (V.image d) U := by
  obtain ⟨f, hf, hf0, hfw, hfU⟩ := U.exists_function
  obtain ⟨g, hg, hg0, hgw, hgV⟩ := V.exists_function
  obtain ⟨B, L, -, -, hB, hBfg⟩ := exists_isIsotopyOn_turning (P := ∅) hf hfw hg hgw
    (.of_forall fun x hx => hx.elim) univ_mem
  rw [insert_empty_eq] at hB
  refine ⟨hB.based 1, hB.isIsotopicToId 1, ?_⟩
  have h1 : Tendsto (B 1).symm (𝓝 X.basepoint) (𝓝 X.basepoint) :=
    (B 1).symm.continuous.tendsto' _ _ ((B 1).symm_apply_eq.2 (hB.eq_of_mem 1 _ rfl).symm)
  filter_upwards [h1.eventually hBfg] with x hx
  rw [(B 1).apply_symm_apply, hf0, hg0, sub_zero, sub_zero] at hx
  rw [mem_image_iff, hgV, hfU, hx]
  rfl

/-! ### Bends -/

/-- A bend carried back by a diffeomorphism. -/
theorem isBendIn_trans {ψ : OpenPartialHomeomorph X.carrier E3} (h : IsBendIn ψ U.carrier V.carrier)
    (d : BasedDiffeomorphism X X) (hU : d.toDiffeomorph '' U'.carrier = U.carrier)
    (hV : d.toDiffeomorph '' V'.carrier = V.carrier) :
    IsBendIn (d.toDiffeomorph.toHomeomorph.transOpenPartialHomeomorph ψ) U'.carrier V'.carrier := by
  have hU' : ∀ x, x ∈ U'.carrier ↔ d.toDiffeomorph x ∈ U.carrier := fun x => by
    rw [← hU]
    exact (d.toDiffeomorph.injective.mem_set_image).symm
  have hV' : ∀ x, x ∈ V'.carrier ↔ d.toDiffeomorph x ∈ V.carrier := fun x => by
    rw [← hV]
    exact (d.toDiffeomorph.injective.mem_set_image).symm
  refine ⟨OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _
    ((contMDiffOn_of_mem_maximalAtlas h.mem_maximalAtlas).comp
      d.toDiffeomorph.contMDiff.contMDiffOn fun x hx => hx)
    (d.toDiffeomorph.symm.contMDiff.comp_contMDiffOn
      (contMDiffOn_symm_of_mem_maximalAtlas h.mem_maximalAtlas)), h.closedBall_subset,
    fun x hx => ?_, fun x hx => ?_⟩
  · rw [hU', hV']
    exact h.mem_iff _ hx
  · rw [hU', hV']
    exact h.mem_iff_of_notMem _ hx

/-- A bend off the basepoint does not change the side near it. -/
theorem sameGerm_of_isBendIn {ψ : OpenPartialHomeomorph X.carrier E3}
    (h : IsBendIn ψ U.carrier V.carrier) (hw : X.basepoint ∉ ψ.source) : SameGerm V U := by
  have h1 : X.basepoint ∉ ψ.symm '' closedBall 0 128 := fun ⟨y, hy, hyx⟩ =>
    hw (hyx ▸ ψ.map_target (h.closedBall_subset hy))
  filter_upwards [(isClosed_symm_image_closedBall h.closedBall_subset).isOpen_compl.mem_nhds h1]
    with x hx
  refine Bridge.Stable.mem_iff_of_notMem_core h.mem_iff h.mem_iff_of_notMem fun hxs =>
    not_lt.1 fun hlt => hx ⟨ψ x, mem_closedBall_zero_iff.2 (hlt.le.trans (by norm_num)),
      ψ.left_inv hxs⟩

/-! ### Composites -/

variable {C : Type u} [Category.{v} C] {S : SideFunctor X C} {U₀ : BasedSide X}

variable (S) in
/-- The isomorphism read after the diffeomorphisms `r` have been applied to the sides. -/
def turnedIso (r : BasedSide X → BasedDiffeomorphism X X) (hr : ∀ V, (r V).IsIsotopicToId)
    (φ : S.obj U ≅ S.obj V) : S.obj (U.image (r U)) ≅ S.obj (V.image (r V)) :=
  (S.carry (V := U.image (r U)) (r U) (hr U) rfl).symm ≪≫ φ ≪≫
    S.carry (V := V.image (r V)) (r V) (hr V) rfl

variable (S) in
/-- The isomorphism respects the comparison with a generic side, for every anchor near the basepoint
of which finitely many sides are made. -/
def IsNearlyConsistent (U₀ : BasedSide X) (φ : S.obj U ≅ S.obj V) : Prop :=
  ∃ O ∈ 𝓝 X.basepoint, ∃ T : Set (BasedSide X), T.Finite ∧ (∀ V ∈ T, SameGerm V U₀) ∧
    ∀ ⦃g : X.carrier → ℝ⦄ ⦃Z : X.carrier → E3⦄ ⦃E : Set X.carrier⦄ ⦃m m' : X.carrier⦄,
      IsAnchor g Z E X.basepoint m m' → (∀ x ∈ E, O ∈ 𝓝 x) → (∀ V ∈ T, ∃ p, IsSideOf g Z E p V) →
      ∀ p p', IsSideOf g Z E p U → IsSideOf g Z E p' V → S.IsConsistent g Z E p p' φ

theorem IsNearlyConsistent.symm {φ : S.obj U ≅ S.obj V} (h : IsNearlyConsistent S U₀ φ) :
    IsNearlyConsistent S U₀ φ.symm := by
  obtain ⟨O, hO, T, hT, hTU, h⟩ := h
  exact ⟨O, hO, T, hT, hTU, fun g Z E m m' hE hOE hTE p p' hp hp' =>
    (h hE hOE hTE p' p hp' hp).symm⟩

theorem IsNearlyConsistent.trans {φ : S.obj U ≅ S.obj V} {φ' : S.obj V ≅ S.obj W}
    (hV : SameGerm V U₀) (h : IsNearlyConsistent S U₀ φ) (h' : IsNearlyConsistent S U₀ φ') :
    IsNearlyConsistent S U₀ (φ ≪≫ φ') := by
  obtain ⟨O, hO, T, hT, hTU, h⟩ := h
  obtain ⟨O', hO', T', hT', hTU', h'⟩ := h'
  refine ⟨O ∩ O', inter_mem hO hO', insert V (T ∪ T'), (hT.union hT').insert _,
    fun Y hY => ?_, fun g Z E m m' hE hOE hTE p p' hp hp' => ?_⟩
  · rcases hY with rfl | hY | hY
    exacts [hV, hTU Y hY, hTU' Y hY]
  · obtain ⟨q, hq⟩ := hTE _ (mem_insert _ _)
    exact (h hE (fun x hx => mem_of_superset (hOE x hx) inter_subset_left)
      (fun Y hY => hTE Y (.inr (.inl hY))) p q hp hq).trans hE hq
        (h' hE (fun x hx => mem_of_superset (hOE x hx) inter_subset_right)
          (fun Y hY => hTE Y (.inr (.inr hY))) q p' hq hp')

/-- A diffeomorphism between sides with one germ respects the comparison with a generic side. -/
theorem isNearlyConsistent_carry (hS : S.IsSimpleOffParallels) (hl : S.IsLocal) (hn : S.IsNatural)
    (hUV : SameGerm U V) (d : BasedDiffeomorphism X X) (hd : d.IsIsotopicToId)
    (h : d.toDiffeomorph '' U.carrier = V.carrier) :
    IsNearlyConsistent S U₀ (S.carry d hd h) := by
  obtain ⟨a, ha, h', A, P, hA, hP, haA, he⟩ := hn.exists_carry_eq hUV d hd h
  refine ⟨P, hP, ∅, finite_empty, fun _ h => h.elim, fun g Z E m m' hE hPE _ p p' hp hp' => he ▸ ?_⟩
  exact IsConsistent.of_isIsotopyOn hS hl hE hp hp' hA hPE a ha haA h'

/-- A bend off the basepoint respects the comparison with a generic side. -/
theorem isNearlyConsistent_bend (hS : S.IsSimpleOffParallels) (hn : S.IsNatural)
    {ψ : OpenPartialHomeomorph X.carrier E3} {φ : S.obj U ≅ S.obj V}
    (hψ : IsBendIn ψ U.carrier V.carrier) (hw : X.basepoint ∉ ψ.source) (hφ : S.IsBend ψ φ) :
    IsNearlyConsistent S U₀ φ := by
  obtain ⟨s, hs, hst⟩ := exists_closedBall_subset_target hψ.closedBall_subset (by norm_num)
  have h₂ := hψ.restr (closedBall_subset_restr_target hψ.closedBall_subset hs)
  refine ⟨(ψ.symm '' closedBall 0 s)ᶜ, (isClosed_symm_image_closedBall hst).isOpen_compl.mem_nhds
    fun ⟨y, hy, hyx⟩ => hw (hyx ▸ ψ.map_target (hst hy)), ∅, finite_empty, fun _ h => h.elim,
    fun g Z E m m' hE hO _ p p' hp hp' => ?_⟩
  exact IsConsistent.of_isBend hS hn hE hp hp' h₂
    (disjoint_left.2 fun x hx hxE => mem_of_mem_nhds (hO x hxE) (restr_source_subset s hx))
    (hn.isBend_restr hψ hw hφ (ψ.isOpen_inter_preimage isOpen_ball) h₂)

variable {r : BasedSide X → BasedDiffeomorphism X X} (hr : ∀ V, (r V).IsIsotopicToId)
  (hrU : ∀ V : BasedSide X, SameGerm (V.image (r V)) U₀)

include hrU in
/-- **Composites of steps**, turned, respect the comparison with a generic side. -/
theorem isNearlyConsistent_turnedIso (hS : S.IsSimpleOffParallels) (hl : S.IsLocal)
    (hn : S.IsNatural) {P : BasedSide X → Prop} {K : Set X.carrier} {φ : S.obj U ≅ S.obj V}
    (hφ : S.IsCompositeOff P K φ) : IsNearlyConsistent S U₀ (turnedIso S r hr φ) := by
  induction hφ with
  | refl U hU =>
    refine ⟨univ, univ_mem, ∅, finite_empty, fun _ h => h.elim,
      fun g Z E m m' hE _ _ p p' hp hp' => ?_⟩
    rw [turnedIso, Iso.refl_trans, Iso.symm_self_id]
    exact IsConsistent.refl hS hp hp'
  | carry d hd hU hV h hK =>
    rename_i U V
    set e := (r V).comp (d.comp (r U).inv)
    have he : e.IsIsotopicToId := isIsotopicToId_comp
      (isIsotopicToId_comp (isIsotopicToId_inv (hr U)) hd) (hr V)
    have heU : e.toDiffeomorph '' (U.image (r U)).carrier = (V.image (r V)).carrier := by
      show e.toDiffeomorph '' ((r U).toDiffeomorph '' U.carrier) = (r V).toDiffeomorph '' V.carrier
      rw [← h, image_image, image_image]
      exact image_congr fun x _ => congrArg (fun y => r V (d y)) ((r U).inv_apply_apply x)
    have hVd : ((r V).comp d).toDiffeomorph '' U.carrier = (V.image (r V)).carrier := by
      show _ = (r V).toDiffeomorph '' V.carrier
      rw [← h, image_image]
      rfl
    have h1 : S.carry d hd h ≪≫ S.carry (V := V.image (r V)) (r V) (hr V) rfl =
        S.carry (V := U.image (r U)) (r U) (hr U) rfl ≪≫ S.carry e he heU :=
      (S.carry_trans d (r V) ((r V).comp d) hd (hr V) (isIsotopicToId_comp hd (hr V)) h rfl
        (fun _ => rfl) hVd).trans (S.carry_trans (r U) e ((r V).comp d) (hr U) he _ rfl heU
          (fun x => (congrArg (fun y => r V (d y)) ((r U).inv_apply_apply x)).symm) hVd).symm
    rw [turnedIso, h1, ← Iso.trans_assoc, Iso.symm_self_id, Iso.refl_trans]
    exact isNearlyConsistent_carry hS hl hn ((hrU U).trans (hrU V).symm) e he heU
  | bend hU hV hψ hw hK hφ =>
    rename_i U V ψ φ
    -- the bend carried along by the diffeomorphism of its first side, and a diffeomorphism
    set d := (r U).inv
    have hd : d.IsIsotopicToId := isIsotopicToId_inv (hr U)
    have hback : ∀ Y : BasedSide X, d.toDiffeomorph '' (Y.image (r U)).carrier = Y.carrier :=
      fun Y => (image_image _ _ _).trans
        ((image_congr fun x _ => (r U).inv_apply_apply x).trans (image_id _))
    have hb := isBendIn_trans hψ d (hback U) (hback V)
    have hwd : X.basepoint ∉ (d.toDiffeomorph.toHomeomorph.transOpenPartialHomeomorph ψ).source :=
      fun h => hw (d.map_basepoint ▸ h)
    set e := (r V).comp d
    have he : e.IsIsotopicToId := isIsotopicToId_comp hd (hr V)
    have heV : e.toDiffeomorph '' (V.image (r U)).carrier = (V.image (r V)).carrier := by
      show e.toDiffeomorph '' ((r U).toDiffeomorph '' V.carrier) = (r V).toDiffeomorph '' V.carrier
      rw [image_image]
      exact image_congr fun x _ => congrArg (r V) ((r U).inv_apply_apply x)
    have h1 : S.carry d hd (hback V) ≪≫ S.carry (V := V.image (r V)) (r V) (hr V) rfl =
        S.carry e he heV := S.carry_trans d (r V) e hd (hr V) he (hback V) rfl (fun _ => rfl) heV
    have h2 : (S.carry (V := U.image (r U)) (r U) (hr U) rfl).symm = S.carry d hd (hback U) := by
      have h3 := (S.carry_trans (r U) d (d.comp (r U)) (hr U) hd (isIsotopicToId_comp (hr U) hd) rfl
        (hback U) (fun _ => rfl) ((image_image d.toDiffeomorph (r U).toDiffeomorph
          U.carrier).symm.trans (hback U))).trans
        (hl.carry_eq_refl _ _ _ fun x => (r U).inv_apply_apply x)
      rw [← Iso.refl_trans (S.carry d hd (hback U)), ← Iso.symm_self_id, Iso.trans_assoc, h3,
        Iso.trans_refl]
    have h3 : turnedIso S r hr φ = (S.carry d hd (hback U) ≪≫ φ ≪≫ (S.carry d hd (hback V)).symm) ≪≫
        S.carry e he heV := by
      rw [turnedIso, h2, ← h1]
      simp
    have hVU : SameGerm (V.image (r U)) (U.image (r U)) := (sameGerm_of_isBendIn hψ hw).image (r U)
    rw [h3]
    exact (isNearlyConsistent_bend hS hn hb hwd (hn.isBend_carry hψ hw hφ d hd (hback U)
      (hback V))).trans (hVU.trans (hrU U))
        (isNearlyConsistent_carry hS hl hn ((hVU.trans (hrU U)).trans (hrU V).symm) e he heV)
  | symm _ ih =>
    rename_i U V φ _
    have h1 : turnedIso S r hr φ.symm = (turnedIso S r hr φ).symm := by simp [turnedIso]
    exact h1 ▸ ih.symm
  | trans _ _ ih ih' =>
    rename_i U V W φ φ' _ _
    have h1 : turnedIso S r hr (φ ≪≫ φ') = turnedIso S r hr φ ≪≫ turnedIso S r hr φ' := by
      simp [turnedIso]
    exact h1 ▸ ih.trans (hrU V) ih'

/-- **Loops of steps are trivial** when those off a parallel copy of a side are. -/
theorem isSimpleOff_of_parallels (hS : S.IsSimpleOffParallels) (hl : S.IsLocal) (hn : S.IsNatural)
    (P : BasedSide X → Prop) (K : Set X.carrier) (U : BasedSide X) : S.IsSimpleOff P K U := by
  intro φ hφ
  choose r hr hrU using exists_sameGerm_image U
  obtain ⟨O, hO, T, hT, hTU, h⟩ := isNearlyConsistent_turnedIso hr hrU hS hl hn hφ
  obtain ⟨g, Z, E, m, m', hE, hEO, hEs⟩ := exists_isAnchor (hT.insert (U.image (r U)))
    (fun V hV => hV.elim (fun h => h ▸ hrU U) (hTU V)) hO
  obtain ⟨p, hp⟩ := hEs _ (mem_insert _ _)
  have h1 := (h hE hEO (fun V hV => hEs V (.inr hV)) p p hp hp).eq_refl hE hp
    fun D hD hne hDa => exists_generic_anchored hE hD hne hDa
  have h2 : φ = S.carry (V := U.image (r U)) (r U) (hr U) rfl ≪≫ turnedIso S r hr φ ≪≫
      (S.carry (V := U.image (r U)) (r U) (hr U) rfl).symm := by simp [turnedIso]
  rw [h2, h1, Iso.refl_trans, Iso.self_symm_id]

end FurtherProofs.FloerNaturality

end
