import Canon.Lemmas.InfinityCat.CompactObjects.InitialTargets
import Canon.Lemmas.InfinityCat.CompactObjects.SliceLifts

/-!
# Compactness from homotopy classes of maps

Let `P` be a class of objects of a quasicategory `C` with an initial object, such that the
colimit of a span from an object in `P` to initial objects is in `P` and every object in `P` is
such a colimit.  Suppose that in the homotopy category maps out of objects in `P` to the colimit
of a filtered diagram factor through a value, and that a map to a value whose image in the
colimit factors through an initial object does so at a later value.  Then the objects in `P` are
compact.

For a stable quasicategory and a class closed under shifts this is the criterion that an object is
compact when homotopy classes of maps out of it commute with filtered colimits (Lurie, *Higher
algebra*, Proposition 1.4.4.1).

## Main results

* `InfinityCat.isCardinalCompact_aleph0_of_homMk`: the criterion.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

variable {C : SSet.{u}} [Quasicategory C]

omit [Quasicategory C] in
/-- The image of a span. -/
theorem edgeSpan_comp {D : SSet.{u}} {e o o' : D _⦋0⦌} (q : Edge e o) (q' : Edge e o')
    (f : D ⟶ C) : edgeSpan q q' ≫ f = edgeSpan (q.map f) (q'.map f) := by
  refine horn₂₀.isPushout.hom_ext ?_ ?_
  · rw [ι₀₁_edgeSpan, ι₀₁_edgeSpan_assoc, toMap_map]
  · rw [ι₀₂_edgeSpan, ι₀₂_edgeSpan_assoc, toMap_map]

/-- A colimit cocone under a span lifts to the slice, over a given lift of its vertex, to a colimit
cocone under a span. -/
theorem exists_span_lift {y : C _⦋0⦌} {e o o' x : C _⦋0⦌} (q : Edge e o) (q' : Edge e o')
    {h : (Λ[2, 0] : SSet.{u}) ⊗ Δ[1] ⟶ C} (h₀ : ι₀ ≫ h = edgeSpan q q')
    (hh : IsColimitCocone h x) (g : (altSliceOver (yonedaEquiv.symm y)) _⦋0⦌)
    (hg : (altSliceOver.forget _).app _ g = x) :
    ∃ (e₁ o₁ o₁' : (altSliceOver (yonedaEquiv.symm y)) _⦋0⦌) (q₁ : Edge e₁ o₁) (q₁' : Edge e₁ o₁')
      (H : (Λ[2, 0] : SSet.{u}) ⊗ Δ[1] ⟶ altSliceOver (yonedaEquiv.symm y)),
      ι₀ ≫ H = edgeSpan q₁ q₁' ∧ IsColimitCocone H g ∧
        (altSliceOver.forget _).app _ e₁ = e ∧ (altSliceOver.forget _).app _ o₁ = o ∧
        (altSliceOver.forget _).app _ o₁' = o' := by
  let U : SSet.{u} := (Λ[2, 0] : SSet.{u})
  have hx : ι₁ ≫ h = SSet.const x := hh.1
  obtain ⟨g₂⟩ := exists_hom_bot_tensor (Δ[0] : SSet.{u}) (cone U)
    (altSliceOver (yonedaEquiv.symm y))
  obtain ⟨L, hLpt, -, hL⟩ := (LiftsHomotopiesFromOne.altSliceOver_forget y).isOrth_conePoint
    (coneDesc h x hx) (⊥ : (Δ[0] : SSet.{u}).Subcomplex)
    (SSet.const g : (Δ[0] : SSet.{u}) ⊗ Δ[0] ⟶ _) g₂
    (by rw [const_comp, hg, conePoint, coneDesc, pushout.inr_desc, comp_const])
    (bot_tensor_hom_ext _ _) (bot_tensor_hom_ext _ _)
  let H : U ⊗ Δ[1] ⟶ altSliceOver (yonedaEquiv.symm y) :=
    lift (stdSimplex.isTerminalObj₀.from _) (pushout.inl _ _) ≫ L
  have hH : H ≫ altSliceOver.forget _ = h := by
    rw [Category.assoc, hL, lift_snd_assoc, coneDesc, pushout.inl_desc]
  have hH₁ : ι₁ ≫ H = SSet.const g := by
    have e : ι₁ ≫ lift (stdSimplex.isTerminalObj₀.from (U ⊗ Δ[1]))
        (pushout.inl (ι₁ : U ⟶ U ⊗ Δ[1]) (stdSimplex.isTerminalObj₀.from U)) =
        lift (stdSimplex.isTerminalObj₀.from U) (stdSimplex.isTerminalObj₀.from U) ≫
          (Δ[0] : SSet.{u}) ◁ conePoint U := by
      rw [lift_whiskerLeft]
      refine CartesianMonoidalCategory.hom_ext _ _ (stdSimplex.isTerminalObj₀.hom_ext _ _) ?_
      rw [Category.assoc, lift_snd, lift_snd, conePoint, pushout.condition]
    rw [reassoc_of% e, hLpt, comp_const]
  let u₀ : (Δ[1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  let u₁ : (Δ[1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 1
  let B : U ⟶ altSliceOver (yonedaEquiv.symm y) := ι₀ ≫ H
  have hv : (horn₂₀.ι₀₂ : (Δ[1] : SSet.{u}) ⟶ _).app _ u₀ =
      (horn₂₀.ι₀₁ : (Δ[1] : SSet.{u}) ⟶ _).app _ u₀ :=
    Subtype.ext (SSet.stdSimplex.ext _ _ fun i => by fin_cases i; rfl)
  let q₁ : Edge (B.app _ (horn₂₀.ι₀₁.app _ u₀)) (B.app _ (horn₂₀.ι₀₁.app _ u₁)) :=
    (unitEdge.map horn₂₀.ι₀₁).map B
  let q₁' : Edge (B.app _ (horn₂₀.ι₀₁.app _ u₀)) (B.app _ (horn₂₀.ι₀₂.app _ u₁)) :=
    ((unitEdge.map horn₂₀.ι₀₂).map B).ofEq (congrArg (B.app _) hv) rfl
  have hu : (unitEdge.{u}).toMap = 𝟙 (Δ[1] : SSet.{u}) :=
    SSet.yonedaEquiv.injective ((Equiv.apply_symm_apply _ _).trans rfl)
  have hq : q₁.toMap = horn₂₀.ι₀₁ ≫ B := by rw [toMap_map, toMap_map, hu, Category.id_comp]
  have hq' : q₁'.toMap = horn₂₀.ι₀₂ ≫ B := by
    change ((unitEdge.map horn₂₀.ι₀₂).map B).toMap = _
    rw [toMap_map, toMap_map, hu, Category.id_comp]
  have hspan : ι₀ ≫ H = edgeSpan q₁ q₁' := by
    refine horn₂₀.isPushout.hom_ext ?_ ?_
    · exact (hq.symm.trans (ι₀₁_edgeSpan q₁ q₁').symm)
    · exact (hq'.symm.trans (ι₀₂_edgeSpan q₁ q₁').symm)
  have hcol : IsColimitCocone H g := IsColimitCocone.of_comp_forget hH₁ (by rwa [hH, hg])
  have hf : (ι₀ ≫ H) ≫ altSliceOver.forget _ = edgeSpan q q' := by rw [Category.assoc, hH, h₀]
  refine ⟨_, _, _, q₁, q₁', H, hspan, hcol, ?_, ?_, ?_⟩
  · refine (congrArg (fun f : (Δ[1] : SSet.{u}) ⟶ C => f.app _ (stdSimplex.obj₀Equiv.symm 0))
      ((congrArg (horn₂₀.ι₀₁ ≫ ·) hf).trans (ι₀₁_edgeSpan q q'))).trans ?_
    have h' := congrArg SSet.yonedaEquiv (δ_one_toMap q)
    rwa [yonedaEquiv_const, stdSimplex.δ_one_eq_const, const_comp, yonedaEquiv_const] at h'
  · refine (congrArg (fun f : (Δ[1] : SSet.{u}) ⟶ C => f.app _ (stdSimplex.obj₀Equiv.symm 1))
      ((congrArg (horn₂₀.ι₀₁ ≫ ·) hf).trans (ι₀₁_edgeSpan q q'))).trans ?_
    have h' := congrArg SSet.yonedaEquiv (δ_zero_toMap q)
    rwa [yonedaEquiv_const, stdSimplex.δ_zero_eq_const, const_comp, yonedaEquiv_const] at h'
  · refine (congrArg (fun f : (Δ[1] : SSet.{u}) ⟶ C => f.app _ (stdSimplex.obj₀Equiv.symm 1))
      ((congrArg (horn₂₀.ι₀₂ ≫ ·) hf).trans (ι₀₂_edgeSpan q q'))).trans ?_
    have h' := congrArg SSet.yonedaEquiv (δ_zero_toMap q')
    rwa [yonedaEquiv_const, stdSimplex.δ_zero_eq_const, const_comp, yonedaEquiv_const] at h'

/-- **Compactness from homotopy classes.**  The objects of a class closed under suspension, each
of which is a suspension, are compact as soon as homotopy classes of maps out of them commute
with filtered colimits: maps to the colimit factor, and maps to a value that become null in the
colimit are null at a later value. -/
theorem isCardinalCompact_aleph0_of_homMk (P : C _⦋0⦌ → Prop) (hinit : ∃ z, IsHomInitial C z)
    (hpush : ∀ {z o o' : C _⦋0⦌} (q : Edge z o) (q' : Edge z o'), P z → IsHomInitial C o →
      IsHomInitial C o' → ∃ (h : (Λ[2, 0] : SSet.{u}) ⊗ Δ[1] ⟶ C) (c : C _⦋0⦌),
        ι₀ ≫ h = edgeSpan q q' ∧ IsColimitCocone h c ∧ P c)
    (hdesusp : ∀ x, P x → ∃ (z o o' : C _⦋0⦌) (q : Edge z o) (q' : Edge z o')
      (h : (Λ[2, 0] : SSet.{u}) ⊗ Δ[1] ⟶ C), P z ∧ IsHomInitial C o ∧ IsHomInitial C o' ∧
        ι₀ ≫ h = edgeSpan q q' ∧ IsColimitCocone h x)
    (hfac : ∀ (K : SSet.{u}), (∀ n, Small.{w} (K.obj n)) →
      SSet.IsCardinalFiltered.{w} Cardinal.aleph0 K → ∀ (h : K ⊗ Δ[1] ⟶ C) (y : C _⦋0⦌),
      IsColimitCocone h y → ∀ {x : C _⦋0⦌}, P x → ∀ f : Edge x y,
      ∃ (k : K _⦋0⦌) (g : Edge x ((ι₀ ≫ h).app _ k)) (ℓ : Edge ((ι₀ ≫ h).app _ k) y),
        ℓ.edge = SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ h) ∧
        Truncated.HomotopyCategory.homMk g.toTruncated ≫
            Truncated.HomotopyCategory.homMk ℓ.toTruncated =
          Truncated.HomotopyCategory.homMk f.toTruncated)
    (hker : ∀ (K : SSet.{u}), (∀ n, Small.{w} (K.obj n)) →
      SSet.IsCardinalFiltered.{w} Cardinal.aleph0 K → ∀ (h : K ⊗ Δ[1] ⟶ C) (y : C _⦋0⦌),
      IsColimitCocone h y → ∀ {x o : C _⦋0⦌}, P x → IsHomInitial C o → ∀ (k : K _⦋0⦌)
      (g : Edge x ((ι₀ ≫ h).app _ k)) (ℓ : Edge ((ι₀ ≫ h).app _ k) y) (q : Edge x o)
      (r : Edge o y), ℓ.edge = SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ h) →
      Truncated.HomotopyCategory.homMk g.toTruncated ≫
          Truncated.HomotopyCategory.homMk ℓ.toTruncated =
        Truncated.HomotopyCategory.homMk q.toTruncated ≫
          Truncated.HomotopyCategory.homMk r.toTruncated →
      ∃ (k' : K _⦋0⦌) (l : Edge k k') (o' : C _⦋0⦌) (q' : Edge x o')
        (j : Edge o' ((ι₀ ≫ h).app _ k')), IsHomInitial C o' ∧
        Truncated.HomotopyCategory.homMk g.toTruncated ≫
            Truncated.HomotopyCategory.homMk (l.map (ι₀ ≫ h)).toTruncated =
          Truncated.HomotopyCategory.homMk q'.toTruncated ≫
            Truncated.HomotopyCategory.homMk j.toTruncated)
    {x : C _⦋0⦌} (hx : P x) : SSet.IsCardinalCompact.{w} Cardinal.aleph0 x := by
  obtain ⟨z, hz⟩ := hinit
  refine isCardinalCompact_of_isGoodDiagram le_rfl fun K hKs hK y π hπ g hg => ?_
  have := quasicategory_altSliceOver y
  have := hK.1
  let F := altSliceOver.forget (yonedaEquiv.symm y : (Δ[0] : SSet.{u}) ⟶ C)
  let h₀ : K ⊗ Δ[1] ⟶ C := π ▷ Δ[1] ≫ altSliceOver.cocone y
  have hbase : ι₀ ≫ h₀ = π ≫ F := by rw [ι₀_comp_assoc, altSliceOver.ι₀_cocone]
  have hval : ∀ k : K _⦋0⦌, (ι₀ ≫ h₀).app _ k = F.app _ (π.app _ k) := fun k => by rw [hbase]; rfl
  -- the edge of a value is its leg
  have hleg : ∀ k : K _⦋0⦌, SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ h₀) =
      SSet.yonedaEquiv (sliceEdge (π.app _ k)) := fun k => by
    refine congrArg SSet.yonedaEquiv ?_
    rw [lift_whiskerRight_assoc, const_comp, ← const_comp_cocone _ 0, lift_whiskerRight_assoc,
      comp_const]
  have hedge : ∀ {b : C _⦋0⦌} (g₀ : (altSliceOver (yonedaEquiv.symm y)) _⦋0⦌) (f : Edge b y),
      f.edge = SSet.yonedaEquiv (sliceEdge g₀) → f.toMap = sliceEdge g₀ := fun g₀ f hf => by
    rw [Edge.toMap, hf, Equiv.symm_apply_apply]
  let S : (altSliceOver (yonedaEquiv.symm y)) _⦋0⦌ → Prop := fun c => P (F.app _ c)
  have hspan : ∀ {e o o' : (altSliceOver (yonedaEquiv.symm y)) _⦋0⦌} (q : Edge e o)
      (q' : Edge e o'), S e → IsHomInitial _ o → IsHomInitial _ o' →
      ∃ (h : (Λ[2, 0] : SSet.{u}) ⊗ Δ[1] ⟶ _) (c : _),
        ι₀ ≫ h = edgeSpan q q' ∧ IsColimitCocone h c ∧ S c := fun q q' he ho ho' => by
    obtain ⟨h, c, hh₀, hh, hc⟩ := hpush (q.map F) (q'.map F) he
      ((isHomInitial_slice_iff hz _).1 ho) ((isHomInitial_slice_iff hz _).1 ho')
    obtain ⟨H, c', hH₀, hH, -, rfl⟩ := altSliceOver.exists_isColimitCocone (edgeSpan q q')
      (hh₀.trans (edgeSpan_comp q q' F).symm) hh
    exact ⟨H, c', hH₀, hH, hc⟩
  have hfacD : ∀ c, S c → ∃ k, Nonempty (Edge c (π.app _ k)) := fun c hc => by
    obtain ⟨f, hf⟩ := exists_sliceEdge c
    obtain ⟨k, g', ℓ, hℓ, e⟩ := hfac K hKs hK h₀ y hπ hc f
    obtain ⟨s⟩ := (TwoCells.nonempty_compStruct_iff g' ℓ f).2 e
    exact ⟨k, exists_edge_of_triangle (g := c) (g' := π.app _ k) (e := g'.ofEq rfl (hval k))
      (f' := ℓ.ofEq (hval k) rfl) hf (hedge _ _ (hℓ.trans (hleg k))) (s.ofEq rfl rfl rfl)⟩
  have hkerD : ∀ {e o : (altSliceOver (yonedaEquiv.symm y)) _⦋0⦌}, S e → IsHomInitial _ o →
      Edge e o → ∀ (k : K _⦋0⦌) (t : Edge e (π.app _ k)),
      ∃ (k' : K _⦋0⦌) (l : Edge k k') (o' : _) (q' : Edge e o') (j : Edge o' (π.app _ k')),
        IsHomInitial _ o' ∧
        Truncated.HomotopyCategory.homMk t.toTruncated ≫
            Truncated.HomotopyCategory.homMk (l.map π).toTruncated =
          Truncated.HomotopyCategory.homMk q'.toTruncated ≫
            Truncated.HomotopyCategory.homMk j.toTruncated := by
    intro e o he ho q k t
    obtain ⟨f, hf⟩ := exists_sliceEdge e
    obtain ⟨r, hr⟩ := exists_sliceEdge o
    let ℓ : Edge (F.app _ (π.app _ k)) y := (exists_sliceEdge (π.app _ k)).choose
    have hℓ : ℓ.toMap = sliceEdge (π.app _ k) := (exists_sliceEdge (π.app _ k)).choose_spec
    have e₁ := (homMk_sliceEdge t hf hℓ).trans (homMk_sliceEdge q hf hr).symm
    let g' : Edge (F.app _ e) ((ι₀ ≫ h₀).app _ k) := (t.map F).ofEq rfl (hval k).symm
    let ℓ' : Edge ((ι₀ ≫ h₀).app _ k) y := ℓ.ofEq (hval k).symm rfl
    obtain ⟨a, ha⟩ := TwoCells.exists_homMk_eq
      (Truncated.HomotopyCategory.homMk (t.map F).toTruncated ≫
        Truncated.HomotopyCategory.homMk ℓ.toTruncated)
    obtain ⟨s⟩ := (TwoCells.nonempty_compStruct_iff (t.map F) ℓ a).2 ha.symm
    have e₂ : Truncated.HomotopyCategory.homMk g'.toTruncated ≫
        Truncated.HomotopyCategory.homMk ℓ'.toTruncated =
          Truncated.HomotopyCategory.homMk (q.map F).toTruncated ≫
            Truncated.HomotopyCategory.homMk r.toTruncated :=
      (Truncated.HomotopyCategory.homMk_comp_homMk
        ((s.ofEq (f₀₁ := g') (f₁₂ := ℓ') (f₀₂ := a) rfl rfl rfl)).toTruncated).trans
        (ha.trans e₁)
    have hℓ' : ℓ'.edge = SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ h₀) :=
      ((Equiv.apply_symm_apply SSet.yonedaEquiv ℓ.edge).symm.trans
        (congrArg SSet.yonedaEquiv hℓ)).trans (hleg k).symm
    obtain ⟨k', l, o', q', j, ho', e₃⟩ := hker K hKs hK h₀ y hπ he
      ((isHomInitial_slice_iff hz o).1 ho) k g' ℓ' (q.map F) r hℓ' e₂
    obtain ⟨t₂, ht₂⟩ := TwoCells.exists_homMk_eq (E := altSliceOver (yonedaEquiv.symm y))
      (x := e) (y := π.app _ k')
      (Truncated.HomotopyCategory.homMk t.toTruncated ≫
        Truncated.HomotopyCategory.homMk (l.map π).toTruncated)
    obtain ⟨T⟩ := (TwoCells.nonempty_compStruct_iff t (l.map π) t₂).2 ht₂.symm
    obtain ⟨b, hb⟩ := TwoCells.exists_homMk_eq
      (Truncated.HomotopyCategory.homMk g'.toTruncated ≫
        Truncated.HomotopyCategory.homMk (l.map (ι₀ ≫ h₀)).toTruncated)
    obtain ⟨T₁⟩ := (TwoCells.nonempty_compStruct_iff g' (l.map (ι₀ ≫ h₀)) b).2 hb.symm
    let b' : Edge (F.app _ e) (F.app _ (π.app _ k')) := b.ofEq rfl (hval k')
    have hlF : (l.map (ι₀ ≫ h₀)).edge = ((l.map π).map F).edge := by
      change (ι₀ ≫ h₀).app _ l.edge = _
      rw [hbase]
      rfl
    have e₄ : Truncated.HomotopyCategory.homMk (t₂.map F).toTruncated =
        Truncated.HomotopyCategory.homMk b'.toTruncated :=
      (Truncated.HomotopyCategory.homMk_comp_homMk (T.map F).toTruncated).symm.trans
        (Truncated.HomotopyCategory.homMk_comp_homMk
          ((T₁.ofEq (f₀₁ := t.map F) (f₁₂ := (l.map π).map F) (f₀₂ := b')
            rfl hlF rfl)).toTruncated)
    obtain ⟨T₂⟩ := (TwoCells.nonempty_compStruct_iff q' j b).2 (hb ▸ e₃).symm
    have e₅ : Truncated.HomotopyCategory.homMk q'.toTruncated ≫
        Truncated.HomotopyCategory.homMk (j.ofEq rfl (hval k')).toTruncated =
          Truncated.HomotopyCategory.homMk (t₂.map F).toTruncated :=
      (Truncated.HomotopyCategory.homMk_comp_homMk
        ((T₂.ofEq (f₀₁ := q') (f₁₂ := j.ofEq rfl (hval k')) (f₀₂ := b')
          rfl rfl rfl)).toTruncated).trans e₄.symm
    obtain ⟨T₃⟩ := (TwoCells.nonempty_compStruct_iff q' _ (t₂.map F)).2 e₅
    obtain ⟨o₂, q₂, j₂, ho₂, e₆⟩ := exists_factor_lift t₂ T₃
    exact ⟨k', l, o₂, q₂, j₂, (isHomInitial_slice_iff hz o₂).2 (ho₂ ▸ ho'),
      ht₂.symm.trans e₆.symm⟩
  obtain ⟨x₁, o, o', q, q', h, hx₁, ho, ho', hh₀, hh⟩ := hdesusp x hx
  obtain ⟨e₁, o₁, o₁', q₁, q₁', H, hH₀, hH, he₁, ho₁, ho₁'⟩ := exists_span_lift q q' hh₀ hh g hg
  exact IsColimitCocone.isGoodDiagram_of_edgeSpan hK hspan hfacD hkerD
    (show P (F.app _ e₁) from he₁.symm ▸ hx₁) ((isHomInitial_slice_iff hz o₁).2 (ho₁.symm ▸ ho))
    ((isHomInitial_slice_iff hz o₁').2 (ho₁'.symm ▸ ho')) q₁ q₁' hH₀ hH

end InfinityCat
