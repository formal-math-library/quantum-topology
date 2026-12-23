import Canon.Lemmas.InfinityCat.LeftAnodyneDescent
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.Affine
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.StableSquares
import Canon.Lemmas.InfinityCat.Proofs.UniversalArrowEquivalence
import Canon.Lemmas.InfinityCat.StableSections.SectionsOverValues
import Canon.Lemmas.InfinityCat.UniversalArrowIsomorphism

/-!
# Universal arrows to the end of sections over an edge

The coCartesian sections over a point are the fibre, and over an edge they are equivalent to the
fibre at its start, by a transport.  So an arrow into the end of a transport that is universal for
the functor of the transport gives a universal arrow to restriction of sections to the end.

## Main results

* `InfinityCat.MarkedPair.isIso_sectionsOverValue`: the sections over a point.
* `InfinityCat.MarkedPair.isEquivalence_sectionsOverValue_start`: the sections over an edge.
* `InfinityCat.MarkedPair.isUniversalAlong_of_transport`: the universal arrows.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

noncomputable section

namespace InfinityCat.MarkedPair

variable {E S K : SSet.{u}} {q : E ⟶ S}

/-- The start of an edge is left anodyne. -/
theorem leftAnodyne_edgeStart : SSet.leftAnodyne (edgeStart : (Δ[0] : SSet.{u}) ⟶ Δ[1]) := by
  let i : (Δ[0] : SSet.{u}) ⊗ Δ[1] ≅ Δ[1] :=
    { hom := snd _ _
      inv := lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _)
      hom_inv_id := CartesianMonoidalCategory.hom_ext _ _
        (stdSimplex.isTerminalObj₀.hom_ext _ _) (by simp) }
  refine (MorphismProperty.arrow_mk_iso_iff _ (Arrow.isoMk
    (f := Arrow.mk (SSet.ι₀ : (Δ[0] : SSet.{u}) ⟶ Δ[0] ⊗ Δ[1])) (g := Arrow.mk edgeStart)
    (Iso.refl _) i ?_)).1 leftAnodyne_ι₀_point
  simp [i, edgeStart]

/-- The coCartesian sections over a point are the fibre. -/
theorem isIso_sectionsOverValue [Quasicategory S] (hq : InnerFibration q) (v : (Δ[0] : SSet.{u}) ⟶ S) :
    IsIso (sectionsOverValue q v (stdSimplex.obj₀Equiv.symm 0)) := by
  let p : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  have hp : SSet.const p = 𝟙 (Δ[0] : SSet.{u}) := stdSimplex.isTerminalObj₀.hom_ext _ _
  let F : SSet.{u} := fibre q (v.app _ p)
  obtain ⟨h, hh⟩ := sectionsAt.exists_lift (q := q) (G := fst (Δ[0] : SSet.{u}) Δ[0] ≫ v)
    (t := p) (snd (Δ[0] : SSet.{u}) F ≫ (fibre q (v.app _ p)).ι) (by
      rw [Category.assoc, fibre_ι_comp, comp_const, sectionsAt.base, lift_fst_assoc,
        Category.id_comp, ← comp_const (fst _ _) (v.app _ p), ← const_comp, hp, Category.id_comp])
    (fun y e => by
      rw [lift_snd_assoc, const_comp]
      refine cast (congrArg (IsCoCartesianEdge q) ?_) (isCoCartesianEdge_σ (p := q) hq y.1)
      exact congrArg (fun r : ⦋1⦌ ⟶ ⦋0⦌ => E.map r.op _) (Subsingleton.elim _ _))
  refine ⟨h, ?_, ?_⟩
  · refine sectionsAt.hom_ext ?_
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, hh, whiskerLeft_snd_assoc,
      sectionsOverValue, Subcomplex.lift_ι, MonoidalCategory.whiskerLeft_id, Category.id_comp,
      ← Category.assoc]
    conv_rhs => rw [← Category.id_comp (sectionsAt.family q _ _)]
    refine congrArg (· ≫ _) (CartesianMonoidalCategory.hom_ext _ _
      (stdSimplex.isTerminalObj₀.hom_ext _ _) (by simp))
  · refine (cancel_mono (fibre q (v.app _ p)).ι).1 ?_
    rw [Category.assoc, sectionsOverValue, Subcomplex.lift_ι, Category.id_comp, ← Category.assoc,
      comp_lift, Category.comp_id, comp_const]
    have e := congrArg (lift (SSet.const p : F ⟶ Δ[0]) (𝟙 F) ≫ ·) hh
    rw [lift_whiskerLeft_assoc, Category.id_comp, lift_snd_assoc, Category.id_comp] at e
    exact e

/-- The coCartesian sections over an edge are, at its start, the fibre. -/
theorem isEquivalence_sectionsOverValue_start [Quasicategory S] (hq : IsCoCartesianFibration q)
    (γ : (Δ[1] : SSet.{u}) ⟶ S) :
    IsEquivalence (sectionsOverValue q γ (stdSimplex.obj₀Equiv.symm 0)) := by
  have := mono_of_point (edgeStart : (Δ[0] : SSet.{u}) ⟶ Δ[1])
  have hd : IsEquivalence (restriction q edgeStart (rfl : edgeStart ≫ γ = _)) :=
    descends_of_leftAnodyne hq leftAnodyne_edgeStart γ
  have := isIso_sectionsOverValue hq.1 (edgeStart ≫ γ)
  have := quasicategory_sectionsOver hq.1 γ
  have := quasicategory_sectionsOver hq.1 (edgeStart ≫ γ)
  have := hq.1
  have := quasicategory_fibre q ((edgeStart ≫ γ).app _ (stdSimplex.obj₀Equiv.symm 0))
  have h := IsEquivalence.comp hd
    (isEquivalence_of_isIso (sectionsOverValue q (edgeStart ≫ γ) (stdSimplex.obj₀Equiv.symm 0)))
  rwa [show restriction q edgeStart (rfl : edgeStart ≫ γ = _) ≫
      sectionsOverValue q (edgeStart ≫ γ) (stdSimplex.obj₀Equiv.symm 0) =
        sectionsOverValue q γ (stdSimplex.obj₀Equiv.symm 0) from
      (cancel_mono (fibre q _).ι).1 ((Category.assoc _ _ _).trans
        (restriction_comp_sectionsOverValue_ι edgeStart _))] at h

/-- A transport gives sections over its edge, with the components as values. -/
theorem exists_sectionsOver_transport [Quasicategory S] (hq : InnerFibration q) {γ : (Δ[1] : SSet.{u}) ⟶ S}
    {s : S _⦋0⦌} (P : (fibre q s : SSet.{u}) ⊗ Δ[1] ⟶ E) (hP : P ≫ q = snd _ _ ≫ γ)
    (hPc : ∀ x : (fibre q s : SSet.{u}) _⦋0⦌,
      IsCoCartesianEdge q (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ P))) :
    ∃ Φ : (fibre q s : SSet.{u}) ⟶ sectionsOver q γ,
      (Δ[1] : SSet.{u}) ◁ Φ ≫ sectionsAt.family q _ _ = (β_ _ _).hom ≫ P := by
  refine sectionsAt.exists_lift _ ?_ fun x e => ?_
  · rw [Category.assoc, hP, braiding_hom_snd_assoc, sectionsAt.base, lift_fst_assoc,
      Category.id_comp]
  · rw [← Category.assoc, lift_braiding_hom]
    obtain rfl | ⟨i, rfl⟩ : e = SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u})) ∨ ∃ i,
        e = SSet.yonedaEquiv (SSet.const (stdSimplex.obj₀Equiv.symm i) : (Δ[1] : SSet.{u}) ⟶ _) := by
      obtain ⟨j, rfl⟩ := stdSimplex.objMk₁_surjective e
      fin_cases j
      · exact Or.inr ⟨1, SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl⟩
      · exact Or.inl (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl)
      · exact Or.inr ⟨0, SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl⟩
    · rw [← SSet.yonedaEquiv_comp, Category.id_comp]
      exact hPc x
    · rw [← SSet.yonedaEquiv_comp, const_comp]
      refine cast (congrArg (IsCoCartesianEdge q) ?_) (isCoCartesianEdge_σ (p := q) hq
        ((lift (SSet.const x) (𝟙 Δ[1]) ≫ P).app _ (stdSimplex.obj₀Equiv.symm i)))
      exact congrArg (fun r : ⦋1⦌ ⟶ ⦋0⦌ => E.map r.op _) (Subsingleton.elim _ _)

/-- **Universal arrows to the end of a transport give universal arrows to restriction to the
end.** -/
theorem isUniversalArrow_sectionsOverValue_end [Quasicategory S] (hq : IsCoCartesianFibration q)
    (γ : (Δ[1] : SSet.{u}) ⟶ S)
    (P : (fibre q (γ.app _ (stdSimplex.obj₀Equiv.symm 0)) : SSet.{u}) ⊗ Δ[1] ⟶ E)
    (hP : P ≫ q = snd _ _ ≫ γ) (hP₀ : ι₀ ≫ P = (fibre q _).ι)
    (hPc : ∀ x : (fibre q (γ.app _ (stdSimplex.obj₀Equiv.symm 0)) : SSet.{u}) _⦋0⦌,
      IsCoCartesianEdge q (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ P)))
    (F : (fibre q (γ.app _ (stdSimplex.obj₀Equiv.symm 0)) : SSet.{u}) ⟶
      fibre q (γ.app _ (stdSimplex.obj₀Equiv.symm 1)))
    (hF : F ≫ (fibre q _).ι = ι₁ ≫ P)
    {A : (fibre q (γ.app _ (stdSimplex.obj₀Equiv.symm 0)) : SSet.{u}) _⦋0⦌}
    {X : (fibre q (γ.app _ (stdSimplex.obj₀Equiv.symm 1)) : SSet.{u}) _⦋0⦌}
    {e : Edge X (F.app _ A)} (he : IsUniversalArrow F e) {a : (sectionsOver q γ) _⦋0⦌}
    (ha : sectionsAt.value q _ _ a = lift (SSet.const A) (𝟙 Δ[1]) ≫ P)
    (e' : Edge X ((sectionsOverValue q γ (stdSimplex.obj₀Equiv.symm 1)).app _ a))
    (he' : e'.edge = e.edge) :
    IsUniversalArrow (sectionsOverValue q γ (stdSimplex.obj₀Equiv.symm 1)) e' := by
  let o : Fin 2 → (Δ[1] : SSet.{u}) _⦋0⦌ := fun i => stdSimplex.obj₀Equiv.symm i
  have := hq.1
  have := quasicategory_sectionsOver hq.1 γ
  have := quasicategory_fibre q (γ.app _ (o 0))
  have := quasicategory_fibre q (γ.app _ (o 1))
  obtain ⟨Φ, hΦ⟩ := exists_sectionsOver_transport hq.1 P hP hPc
  have hV : ∀ i, Φ ≫ sectionsOverValue q γ (o i) ≫ (fibre q _).ι =
      lift (𝟙 _) (SSet.const (o i)) ≫ P := fun i => by
    rw [sectionsOverValue, Subcomplex.lift_ι, ← Category.assoc, comp_lift, Category.comp_id,
      comp_const]
    have e := congrArg (lift (SSet.const (o i)) (𝟙 _) ≫ ·) hΦ
    rw [lift_whiskerLeft_assoc, Category.id_comp] at e
    refine e.trans ?_
    rw [← Category.assoc, lift_braiding_hom]
  have h₀ : Φ ≫ sectionsOverValue q γ (o 0) = 𝟙 _ := (cancel_mono (fibre q _).ι).1
    ((Category.assoc _ _ _).trans ((hV 0).trans (hP₀.trans (Category.id_comp _).symm)))
  obtain rfl : Φ ≫ sectionsOverValue q γ (o 1) = F := (cancel_mono (fibre q _).ι).1
    ((Category.assoc _ _ _).trans ((hV 1).trans hF.symm))
  have hΦe : IsEquivalence Φ :=
    IsEquivalence.of_comp_right (isEquivalence_sectionsOverValue_start hq γ)
      (h₀ ▸ isEquivalence_of_isIso (𝟙 (fibre q (γ.app _ (o 0)) : SSet.{u})))
  have hA : a = Φ.app _ A := by
    suffices hs : (SSet.const a : Δ[0] ⟶ sectionsOver q γ) = SSet.const (Φ.app _ A) by
      have := congrArg (fun f : (Δ[0] : SSet.{u}) ⟶ sectionsOver q γ =>
        f.app _ (stdSimplex.obj₀Equiv.symm 0)) hs
      exact (const_app_vertex a _).symm.trans (this.trans (const_app_vertex _ _))
    refine sectionsAt.hom_ext ?_
    have hl : ∀ z : (sectionsOver q γ) _⦋0⦌,
        (Δ[1] : SSet.{u}) ◁ (SSet.const z : Δ[0] ⟶ _) ≫ sectionsAt.family q _ _ =
          fst _ _ ≫ sectionsAt.value q _ _ z := fun z => by
      refine Eq.trans ?_ (Category.assoc _ _ _)
      refine congrArg (· ≫ sectionsAt.family q _ _) ?_
      exact CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp [comp_const])
    rw [hl, ha, ← const_comp, MonoidalCategory.whiskerLeft_comp, Category.assoc, hΦ,
      ← Category.assoc, ← Category.assoc]
    refine congrArg (· ≫ P) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
    · simp [comp_const]
    · simp
  exact (he.of_isEquivalence_comp hΦe).of_endpoints_eq rfl hA.symm e' he'

/-- **Universal arrows along a transport.**  An arrow of sections whose image has the edge of a
universal arrow to the transport, at the section of its component, is universal along restriction
to the end. -/
theorem isUniversalAlong_of_transport [Quasicategory S] (hq : IsCoCartesianFibration q)
    {γ : (Δ[1] : SSet.{u}) ⟶ S} {C D : SSet.{u}} {R : C ⟶ D} {a : C ⟶ sectionsOver q γ}
    {c : D ⟶ sectionsOver q (edgeEnd ≫ γ)}
    (h : R ≫ c = a ≫ restriction q edgeEnd (rfl : edgeEnd ≫ γ = _))
    (P : (fibre q (γ.app _ (stdSimplex.obj₀Equiv.symm 0)) : SSet.{u}) ⊗ Δ[1] ⟶ E)
    (hP : P ≫ q = snd _ _ ≫ γ) (hP₀ : ι₀ ≫ P = (fibre q _).ι)
    (hPc : ∀ x : (fibre q (γ.app _ (stdSimplex.obj₀Equiv.symm 0)) : SSet.{u}) _⦋0⦌,
      IsCoCartesianEdge q (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ P)))
    (F : (fibre q (γ.app _ (stdSimplex.obj₀Equiv.symm 0)) : SSet.{u}) ⟶
      fibre q (γ.app _ (stdSimplex.obj₀Equiv.symm 1)))
    (hF : F ≫ (fibre q _).ι = ι₁ ≫ P)
    {A : (fibre q (γ.app _ (stdSimplex.obj₀Equiv.symm 0)) : SSet.{u}) _⦋0⦌}
    {X : (fibre q (γ.app _ (stdSimplex.obj₀Equiv.symm 1)) : SSet.{u}) _⦋0⦌}
    {e : Edge X (F.app _ A)} (he : IsUniversalArrow F e) {x : C _⦋0⦌} {w : D _⦋0⦌}
    (hx : sectionsAt.value q _ _ (a.app _ x) = lift (SSet.const A) (𝟙 Δ[1]) ≫ P)
    (ε : Edge w (R.app _ x))
    (hε : ((sectionsOverValue q (edgeEnd ≫ γ) (stdSimplex.obj₀Equiv.symm 0)).app _
      (c.app _ ε.edge)).1 = e.edge.1) :
    IsUniversalAlong a c (restriction q edgeEnd (rfl : edgeEnd ≫ γ = _)) ε := by
  let p : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  have := hq.1
  have := isIso_sectionsOverValue hq.1 (edgeEnd ≫ γ)
  have := quasicategory_sectionsOver hq.1 γ
  have := quasicategory_sectionsOver hq.1 (edgeEnd ≫ γ)
  have := quasicategory_fibre q ((edgeEnd ≫ γ).app _ p)
  have hr : restriction q edgeEnd (rfl : edgeEnd ≫ γ = _) ≫ sectionsOverValue q (edgeEnd ≫ γ) p =
      sectionsOverValue q γ (stdSimplex.obj₀Equiv.symm 1) :=
    (cancel_mono (fibre q _).ι).1 ((Category.assoc _ _ _).trans
      (restriction_comp_sectionsOverValue_ι edgeEnd p))
  have htgt : F.app _ A =
      (sectionsOverValue q γ (stdSimplex.obj₀Equiv.symm 1)).app _ (a.app _ x) := by
    refine Subtype.ext ?_
    rw [sectionsOverValue_app_val, hx]
    refine (congrArg (fun f : _ ⟶ E => f.app (op ⦋0⦌) A) hF).trans ?_
    exact congrArg (fun w => P.app (op ⦋0⦌) w) (Prod.ext
      (const_app_vertex A (stdSimplex.obj₀Equiv.symm 1 : (Δ[1] : SSet.{u}) _⦋0⦌)).symm rfl)
  have hu := isUniversalArrow_sectionsOverValue_end hq γ P hP hP₀ hPc F hF he hx
    (Edge.mk e.edge e.src_eq (e.tgt_eq.trans htgt)) rfl
  let b := (asIso (sectionsOverValue q (edgeEnd ≫ γ) p)).symm
  let e₁ : Edge (c.app _ w) ((restriction q edgeEnd (rfl : edgeEnd ≫ γ = _)).app _ (a.app _ x)) :=
    Edge.mk (c.app _ ε.edge) (ε.map c).src_eq ((ε.map c).tgt_eq.trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌)) x))
  have hb : b.hom.app _ e.edge = e₁.edge := by
    rw [show e.edge = (sectionsOverValue q (edgeEnd ≫ γ) p).app _ (c.app _ ε.edge) from
      Subtype.ext hε.symm]
    exact Iso.hom_inv_id_app_apply (asIso (sectionsOverValue q (edgeEnd ≫ γ) p)) _ _
  let e₂ : Edge (b.hom.app _ X)
      ((restriction q edgeEnd (rfl : edgeEnd ≫ γ = _)).app _ (a.app _ x)) :=
    Edge.mk e₁.edge (hb ▸ (e.map b.hom).src_eq) e₁.tgt_eq
  have hu₂ := IsUniversalArrow.of_isos (Iso.refl (sectionsOver q γ)) b
    (by
      refine (Category.id_comp _).trans ((Iso.eq_comp_inv _).2 ?_)
      exact hr) hu e₂ hb.symm
  refine ⟨e₁, rfl, hu₂.of_endpoints_eq ?_ rfl e₁ rfl⟩
  exact e₂.src_eq.symm.trans e₁.src_eq

end InfinityCat.MarkedPair
