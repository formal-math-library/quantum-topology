import Canon.Lemmas.InfinityCat.Descent.PairingSections

/-!
# Extending a functor made up by initial vertices

Let `q : E ⟶ A ⊗ K` be a left fibration and `add : J ⟶ K` a monomorphism.  A functor on the
reversal of `J` with a map from the intervals of `J` to `E` over it, whose values at the intervals
of length zero are initial in their fibres over `K`, extends to the reversal of `K` as soon as
the fibres over the other vertices of `K` have initial vertices (compare Lurie, *Higher algebra*,
Section 5.2.1).

## Main results

* `InfinityCat.intervalFamilies.exists_lift`: maps to the families on intervals.
* `InfinityCat.exists_representingPair_extending`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet
  SSet.Intervals

namespace InfinityCat

variable {A E J K T Z : SSet.{u}}

namespace intervalFamilies

variable {q : E ⟶ A ⊗ K} {Z₀ : Z.Subcomplex}
  {U₀ : (reindexing SimplexCategory.rev).obj K ⊗ (Z₀ : SSet.{u}) ⟶ A}
  {F₀ : edgewiseSubdivision.obj K ⊗ (Z₀ : SSet.{u}) ⟶ E}

/-- Global families on intervals give maps to the simplicial set of families. -/
theorem exists_lift (t : T ⟶ K) (u : (reindexing SimplexCategory.rev).obj T ⊗ Z ⟶ A)
    (f : edgewiseSubdivision.obj T ⊗ Z ⟶ E) (hf : f ≫ q = intervalEnds u t)
    (hu₀ : _ ◁ Z₀.ι ≫ u = (reindexing SimplexCategory.rev).map t ▷ _ ≫ U₀)
    (hf₀ : _ ◁ Z₀.ι ≫ f = edgewiseSubdivision.map t ▷ _ ≫ F₀) :
    ∃ g : T ⟶ intervalFamilies q Z₀ U₀ F₀, g ≫ proj q Z₀ U₀ F₀ = t ∧
      ∀ (n : ℕ) (x : T _⦋n⦌),
        IntervalFamily.low (g.app _ x) =
            (reindexing SimplexCategory.rev).map (SSet.yonedaEquiv.symm x) ▷ Z ≫ u ∧
          IntervalFamily.interval (g.app _ x) =
            edgewiseSubdivision.map (SSet.yonedaEquiv.symm x) ▷ Z ≫ f := by
  let F : ∀ (d : SimplexCategory) (x : T.obj (op d)), IntervalFamily q Z₀ U₀ F₀ d := fun d x =>
    { base := SSet.yonedaEquiv.symm x ≫ t
      low := (reindexing SimplexCategory.rev).map (SSet.yonedaEquiv.symm x) ▷ Z ≫ u
      interval := edgewiseSubdivision.map (SSet.yonedaEquiv.symm x) ▷ Z ≫ f
      interval_comp := by rw [Category.assoc, hf, intervalEnds_natural]
      low_restrict := by
        rw [whisker_exchange_assoc, hu₀, Functor.map_comp, comp_whiskerRight_assoc]
      interval_restrict := by
        rw [whisker_exchange_assoc, hf₀, Functor.map_comp, comp_whiskerRight_assoc] }
  refine ⟨{ app := fun d => ↾fun x => F d.unop x, naturality := fun d e θ => ?_ }, ?_,
    fun n x => ⟨rfl, rfl⟩⟩
  · refine ConcreteCategory.hom_ext _ _ fun x => ?_
    have hx : SSet.yonedaEquiv.symm (T.map θ x) =
        SSet.stdSimplex.map θ.unop ≫ SSet.yonedaEquiv.symm x :=
      (SSet.yonedaEquiv_symm_naturality_left θ.unop x).symm
    refine IntervalFamily.ext ?_ ?_ ?_
    · change SSet.yonedaEquiv.symm (T.map θ x) ≫ t = _ ≫ SSet.yonedaEquiv.symm x ≫ t
      rw [hx, Category.assoc]
    · change (reindexing SimplexCategory.rev).map (SSet.yonedaEquiv.symm (T.map θ x)) ▷ Z ≫ u =
        (reindexing SimplexCategory.rev).map (SSet.stdSimplex.map θ.unop) ▷ Z ≫
          (reindexing SimplexCategory.rev).map (SSet.yonedaEquiv.symm x) ▷ Z ≫ u
      rw [hx, Functor.map_comp, comp_whiskerRight_assoc]
    · change edgewiseSubdivision.map (SSet.yonedaEquiv.symm (T.map θ x)) ▷ Z ≫ f =
        edgewiseSubdivision.map (SSet.stdSimplex.map θ.unop) ▷ Z ≫
          edgewiseSubdivision.map (SSet.yonedaEquiv.symm x) ▷ Z ≫ f
      rw [hx, Functor.map_comp, comp_whiskerRight_assoc]
  · refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_)
    refine SSet.yonedaEquiv.symm.injective ?_
    change SSet.yonedaEquiv.symm (SSet.yonedaEquiv (SSet.yonedaEquiv.symm x ≫ t)) = _
    rw [Equiv.symm_apply_apply, SSet.yonedaEquiv_symm_comp]

end intervalFamilies

open intervalFamilies in
/-- **A functor made up by initial vertices extends along a monomorphism.** -/
theorem exists_representingPair_extending {q : E ⟶ A ⊗ K} (hq : leftFibrations q) (add : J ⟶ K)
    [Mono add] (u : (reindexing SimplexCategory.rev).obj J ⟶ A)
    (f : edgewiseSubdivision.obj J ⟶ E)
    (hf : f ≫ q = lift (leftEnds J ≫ u) (edgewiseSubdivision.toSelf J ≫ add))
    (hinit : ∀ i, IsFibrewiseInitialOver (q ≫ snd A K) (𝟙 K) (f.app _ (pointInterval i)))
    (hK : ∀ k : K _⦋0⦌, (∃ i, add.app _ i = k) ∨ ∃ z, (q ≫ snd A K).app _ z = k ∧
      IsFibrewiseInitialOver (q ≫ snd A K) (𝟙 K) z) :
    ∃ U : (reindexing SimplexCategory.rev).obj K ⟶ A,
      (reindexing SimplexCategory.rev).map add ≫ U = u := by
  classical
  let Z₀ : (Δ[0] : SSet.{u}).Subcomplex := ⊥
  let U₀ := fromProdBot ((reindexing SimplexCategory.rev).obj K) Δ[0] A
  let F₀ := fromProdBot (edgewiseSubdivision.obj K) Δ[0] E
  have hbot : ∀ {X W : SSet.{u}} (a b : X ⊗ (Z₀ : SSet.{u}) ⟶ W), a = b := fun a b =>
    NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun x => x.2.2.elim)
  obtain ⟨g, hg, hgx⟩ := exists_lift (q := q) (Z₀ := Z₀) (U₀ := U₀) (F₀ := F₀) add
    (fst _ _ ≫ u) (fst _ _ ≫ f) (by
      rw [Category.assoc, hf, intervalEnds, comp_lift]
      rfl)
    (hbot _ _) (hbot _ _)
  -- the values at the vertices
  have hval : ∀ k : K _⦋0⦌, ∃ x : (intervalFamilies q Z₀ U₀ F₀) _⦋0⦌,
      (proj q Z₀ U₀ F₀).app _ x = k ∧ (∀ i, add.app _ i = k → g.app _ i = x) ∧
        ∀ w, IsFibrewiseInitialOver (q ≫ snd A K) (𝟙 K) ((IntervalFamily.interval x).app _ w) := by
    intro k
    by_cases h : ∃ i, add.app _ i = k
    · obtain ⟨i, rfl⟩ := h
      refine ⟨g.app _ i, (congrArg (fun φ : J ⟶ K => φ.app _ i) hg :), fun i' hi' => by
        rw [(mono_iff_injective (add.app (op ⦋0⦌))).1 inferInstance hi'], fun w => ?_⟩
      rw [(hgx 0 i).2]
      refine Eq.mp (congrArg (IsFibrewiseInitialOver (q ≫ snd A K) (𝟙 K)) ?_) (hinit i)
      exact (congrArg (f.app _) (edgewise_map_symm_app i w.1)).symm
    · obtain ⟨z, hz, hzi⟩ := (hK k).resolve_left h
      let x : IntervalFamily q Z₀ U₀ F₀ ⦋0⦌ :=
        { base := SSet.yonedaEquiv.symm k
          low := SSet.const ((q ≫ fst A K).app _ z)
          interval := SSet.const z
          interval_comp := by
            refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
            · rw [intervalEnds, lift_fst, comp_const, Category.assoc, const_comp]
            · rw [intervalEnds, lift_snd, Category.assoc, const_comp, hz,
                show SSet.yonedaEquiv.symm k = SSet.const k from SSet.yonedaEquiv.injective (by
                  rw [Equiv.apply_symm_apply, yonedaEquiv_const]), comp_const, comp_const]
          low_restrict := hbot _ _
          interval_restrict := hbot _ _ }
      exact ⟨x, SSet.yonedaEquiv.apply_symm_apply k, fun i hi => absurd ⟨i, hi⟩ h,
        fun w => Eq.mp (congrArg (IsFibrewiseInitialOver (q ≫ snd A K) (𝟙 K))
          (const_app_vertex _ _).symm) hzi⟩
  choose χ hχp hχg hχi using hval
  obtain ⟨gV, hgV⟩ := exists_hom_vertexSubcomplex χ
  have : IsIso (Subcomplex.toRange add) := inferInstance
  obtain ⟨g', hgR, hgW⟩ := exists_glue (Subcomplex.range add) (vertexSubcomplex K)
    (Subcomplex.range add ⊔ vertexSubcomplex K) le_rfl (inv (Subcomplex.toRange add) ≫ g) gV (by
      rintro d x ⟨y, rfl⟩ hx'
      have e : (inv (Subcomplex.toRange add)).app d ⟨add.app d y, y, rfl⟩ = y :=
        congrArg (fun φ : J ⟶ J => φ.app d y) (IsIso.hom_inv_id (Subcomplex.toRange add))
      change g.app d ((inv (Subcomplex.toRange add)).app d ⟨add.app d y, _⟩) = _
      rw [e]
      obtain ⟨b, hb⟩ := exists_eq_map_const ⟨add.app d y, hx'⟩
      have hb' : K.map (SimplexCategory.const d.unop ⦋0⦌ 0).op b = add.app d y :=
        (congrArg Subtype.val hb).symm
      obtain ⟨y₀, rfl⟩ : ∃ y₀, J.map (SimplexCategory.const d.unop ⦋0⦌ 0).op y₀ = y := by
        have hret : K.map (SimplexCategory.const ⦋0⦌ d.unop 0).op
            (K.map (SimplexCategory.const d.unop ⦋0⦌ 0).op b) = b := by
          rw [← Functor.map_comp_apply, ← op_comp, Subsingleton.elim
            (SimplexCategory.const ⦋0⦌ d.unop 0 ≫ SimplexCategory.const d.unop ⦋0⦌ 0) (𝟙 _),
            op_id, Functor.map_id_apply]
        refine ⟨J.map (SimplexCategory.const ⦋0⦌ d.unop 0).op y,
          (mono_iff_injective (add.app d)).1 inferInstance ?_⟩
        rw [NatTrans.naturality_apply, NatTrans.naturality_apply, ← hb', hret]
      have hb₀ : add.app _ y₀ = b := by
        rw [NatTrans.naturality_apply] at hb'
        have := congrArg (K.map (SimplexCategory.const ⦋0⦌ d.unop 0).op) hb'
        rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, Subsingleton.elim
          (SimplexCategory.const ⦋0⦌ d.unop 0 ≫ SimplexCategory.const d.unop ⦋0⦌ 0) (𝟙 _),
          op_id, Functor.map_id_apply, Functor.map_id_apply] at this
        exact this.symm
      refine (NatTrans.naturality_apply g _ y₀).trans ?_
      rw [hχg b y₀ hb₀]
      refine Eq.trans ?_ (congrArg (gV.app d) hb).symm
      exact ((NatTrans.naturality_apply gV _ _).trans (congrArg _ (hgV b))).symm)
  have hA : ∀ b : K _⦋0⦌, b ∈ (Subcomplex.range add ⊔ vertexSubcomplex K).obj (op ⦋0⦌) :=
    fun b => Or.inr (mem_vertexSubcomplex b)
  obtain ⟨s, hs, hsp⟩ := exists_section_extending hq (hbot _ _) _ hA g' (by
      ext d ⟨x, hx⟩
      change (proj q Z₀ U₀ F₀).app d (g'.app d ⟨x, hx⟩) = x
      rcases id hx with hx' | hx'
      · obtain ⟨y, rfl⟩ := hx'
        rw [hgR d _ hx ⟨y, rfl⟩]
        have e : (inv (Subcomplex.toRange add)).app d ⟨add.app d y, y, rfl⟩ = y :=
          congrArg (fun φ : J ⟶ J => φ.app d y) (IsIso.hom_inv_id (Subcomplex.toRange add))
        change (proj q Z₀ U₀ F₀).app d (g.app d ((inv (Subcomplex.toRange add)).app d _)) = _
        rw [e]
        exact congrArg (fun φ : J ⟶ K => φ.app d y) hg
      · rw [hgW d x hx hx']
        obtain ⟨b, hb⟩ := exists_eq_map_const ⟨x, hx'⟩
        refine (congrArg (fun z => (proj q Z₀ U₀ F₀).app d (gV.app d z)) hb).trans
          (((congrArg ((proj q Z₀ U₀ F₀).app d) (NatTrans.naturality_apply gV _ _)).trans
            (NatTrans.naturality_apply (proj q Z₀ U₀ F₀) _ _)).trans ?_)
        rw [hgV, hχp]
        exact (congrArg Subtype.val hb).symm)
    fun i m z hz w => by
      rw [hgW _ i _ (mem_vertexSubcomplex i), hgV]
      exact hχi i _
  let toPt : ∀ X : SSet.{u}, X ⟶ X ⊗ Δ[0] := fun X =>
    lift (𝟙 X) (SSet.stdSimplex.isTerminalObj₀.from X)
  refine ⟨toPt _ ≫ lowPart s, ?_⟩
  have hgs : g = add ≫ s := by
    ext d y
    have h₁ := congrArg (fun φ => φ.app d ⟨add.app d y, Or.inl ⟨y, rfl⟩⟩) hs
    refine Eq.trans ?_ h₁.symm
    change g.app d y = g'.app d ⟨add.app d y, Or.inl ⟨y, rfl⟩⟩
    exact ((hgR d (add.app d y) (Or.inl ⟨y, rfl⟩) ⟨y, rfl⟩).trans (congrArg (g.app d)
      (congrArg (fun φ : J ⟶ J => φ.app d y) (IsIso.hom_inv_id (Subcomplex.toRange add))))).symm
  let a₁ := (reindexing SimplexCategory.rev).map add
  have e : a₁ ≫ toPt _ = toPt _ ≫ a₁ ▷ _ :=
    CartesianMonoidalCategory.hom_ext _ _ (by simp [toPt])
      (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  change a₁ ≫ toPt _ ≫ lowPart s = u
  rw [reassoc_of% e]
  have : (reindexing SimplexCategory.rev).map add ▷ _ ≫ lowPart s = fst _ _ ≫ u := by
    refine reindexing.hom_ext fun n x => ?_
    rw [← comp_whiskerRight_assoc, ← Functor.map_comp, SSet.yonedaEquiv_symm_comp, map_lowPart,
      ← (hgx n x).1]
    exact congrArg (fun φ => IntervalFamily.low (φ.app _ x)) hgs.symm
  refine (congrArg (toPt _ ≫ ·) this).trans ?_
  exact (lift_fst_assoc _ _ _).trans (Category.id_comp u)

end InfinityCat
