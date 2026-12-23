import Canon.AlgebraicTopology.Quasicategory.Joyal
import Canon.Lemmas.SSet.HomSpaceNerve

/-!
# Nerves of partial orders are fibrant for the categorical anodyne extensions

Every map from Cisinski's interval `J` into the nerve of a partial order is constant. So restriction
along each categorical anodyne generator is bijective on maps into such a nerve: the nerve is
fibrant, and `J`-homotopic maps into it are equal.

These test objects separate weak categorical equivalences from weak homotopy equivalences and from
the two halves of bijectivity: `Δ¹ ⟶ Δ⁰`, the fold map of a point, and the inclusion of a point
into two are not weak categorical equivalences.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial SSet

namespace FoundationalLemmas.Joyal

variable {P : Type u} [PartialOrder P]

/-- A triangle of a partial order whose edge from `0` to `2` is degenerate is constant. -/
theorem triangle_eq (t : Δ[2] ⟶ nerve P) (d : Δ[0] ⟶ nerve P)
    (h : stdSimplex.δ 1 ≫ t = stdSimplex.isTerminalObj₀.from Δ[1] ≫ d) :
    t = stdSimplex.isTerminalObj₀.from Δ[2] ≫ d := by
  let σ : ComposableArrows P 2 := yonedaEquiv t
  let c : ComposableArrows P 0 := yonedaEquiv d
  have ht (k : Fin 3) : (show ComposableArrows P 0 from
      t.app _ (stdSimplex.obj₀Equiv.symm k)).obj 0 = σ.obj k := by
    obtain ⟨s, rfl⟩ : ∃ s, t = yonedaEquiv.symm s := ⟨_, (Equiv.symm_apply_apply _ _).symm⟩
    simp only [σ, Equiv.apply_symm_apply]
    rfl
  have hd (x : (Δ[0] : SSet.{u}) _⦋0⦌) : d.app _ x = c :=
    congrArg (d.app _) (stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _))
  have e (i : Fin 2) : σ.obj ((Fin.succAbove 1) i) = c.obj 0 := by
    have := congrArg (fun F : ComposableArrows P 0 => F.obj 0)
      ((ConcreteCategory.congr_hom (NatTrans.congr_app h (Opposite.op ⦋0⦌))
        (stdSimplex.obj₀Equiv.symm i)).trans (hd _))
    exact (ht _).symm.trans this
  have e0 : σ.obj 0 = c.obj 0 := e 0
  have e2 : σ.obj 2 = c.obj 0 := e 1
  have e1 : σ.obj 1 = c.obj 0 := le_antisymm
    (e2 ▸ leOfHom (σ.map (homOfLE (by decide : (1 : Fin 3) ≤ 2))))
    (e0 ▸ leOfHom (σ.map (homOfLE (by decide : (0 : Fin 3) ≤ 1))))
  refine nerve_hom_ext_of_vertices fun z => ?_
  obtain ⟨k, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective z
  refine Eq.trans (ComposableArrows.ext₀ ((ht k).trans ?_)) (hd _).symm
  fin_cases k <;> assumption

/-- A map from a collapsed triangle to a partial order is constant. -/
theorem collapsedTriangle_eq (g : collapsedTriangle.{u} ⟶ nerve P) :
    g = stdSimplex.isTerminalObj₀.from _ ≫ pushout.inr _ _ ≫ g := by
  refine pushout.hom_ext ?_ ?_
  · exact (triangle_eq _ _ (pushout.condition_assoc g)).trans ((congrArg (· ≫ _)
      (stdSimplex.isTerminalObj₀.hom_ext _ _)).trans (Category.assoc _ _ _))
  · exact (Category.id_comp _).symm.trans ((congrArg (· ≫ _)
      (stdSimplex.isTerminalObj₀.hom_ext _ _)).trans (Category.assoc _ _ _))

/-- A map from `J` to a partial order is constant. -/
theorem freeInversionInterval_eq (g : freeInversionInterval.{u} ⟶ nerve P)
    (e : Δ[0] ⟶ freeInversionInterval.{u}) :
    g = stdSimplex.isTerminalObj₀.from _ ≫ e ≫ g := by
  suffices ∃ d, g = stdSimplex.isTerminalObj₀.from _ ≫ d by
    obtain ⟨d, rfl⟩ := this
    rw [← Category.assoc e, stdSimplex.isTerminalObj₀.hom_ext (e ≫ _) (𝟙 _), Category.id_comp]
  have hl := collapsedTriangle_eq (pushout.inl _ _ ≫ g)
  have hr := collapsedTriangle_eq (pushout.inr _ _ ≫ g)
  have hab : (pushout.inr _ _ : (Δ[0] : SSet.{u}) ⟶ collapsedTriangle) ≫ pushout.inl _ _ ≫ g =
      pushout.inr _ _ ≫ pushout.inr _ _ ≫ g := by
    have := (pushout.condition_assoc g :
      (stdSimplex.δ 2 ≫ collapsedTriangle.σ : Δ[1] ⟶ _) ≫ pushout.inl _ _ ≫ g = _)
    rw [hl, hr] at this
    have h' := (stdSimplex.δ 0 : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫= this
    simp only [← Category.assoc] at h'
    rw [stdSimplex.isTerminalObj₀.hom_ext (_ ≫ _) (𝟙 Δ[0]),
      stdSimplex.isTerminalObj₀.hom_ext (_ ≫ _) (𝟙 Δ[0])] at h'
    simp only [Category.id_comp] at h'
    exact h'
  refine ⟨(pushout.inr _ _ : (Δ[0] : SSet.{u}) ⟶ collapsedTriangle) ≫ pushout.inl _ _ ≫ g,
    pushout.hom_ext ?_ ?_⟩
  · exact hl.trans ((congrArg (· ≫ _) (stdSimplex.isTerminalObj₀.hom_ext _ _)).trans
      (Category.assoc _ _ _))
  · exact (hr.trans (congrArg (_ ≫ ·) hab.symm)).trans
      ((congrArg (· ≫ _) (stdSimplex.isTerminalObj₀.hom_ext _ _)).trans (Category.assoc _ _ _))

/-- A map out of `J × L` into a partial order depends only on the factor `L`. -/
theorem cylinder_eq {L : SSet.{u}} (m : freeInversionInterval.{u} ⊗ L ⟶ nerve P)
    (e : Δ[0] ⟶ freeInversionInterval.{u}) :
    m = snd _ _ ≫ lift (stdSimplex.isTerminalObj₀.from L ≫ e) (𝟙 L) ≫ m := by
  refine nerve_hom_ext_of_vertices fun ⟨j, l⟩ => ?_
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app
    (freeInversionInterval_eq (lift (𝟙 _) (const l) ≫ m) e) (Opposite.op ⦋0⦌)) j
  have hl : (SSet.const l : freeInversionInterval.{u} ⟶ L).app _ j = l := const_app_vertex l j
  refine Eq.trans ((congrArg (fun x => m.app _ (j, x)) hl).symm.trans h) ?_
  show m.app _ (_, (SSet.const l : freeInversionInterval.{u} ⟶ L).app _ _) = m.app _ (_, l)
  rw [const_app_vertex]
  exact congrArg (fun x => m.app _ (e.app _ x, l))
    (stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _))

/-- Maps out of two copies of `L` into a partial order agree if they agree on each copy. -/
theorem twoCopies_ext {L : SSet.{u}} {f g : (Δ[0] ⨿ Δ[0] : SSet.{u}) ⊗ L ⟶ nerve P}
    (hl : coprod.inl ▷ L ≫ f = coprod.inl ▷ L ≫ g)
    (hr : coprod.inr ▷ L ≫ f = coprod.inr ▷ L ≫ g) : f = g := by
  refine nerve_hom_ext_of_vertices fun ⟨c, l⟩ => ?_
  have h : lift (𝟙 _) (const l) ≫ f = lift (𝟙 _) (const l) ≫ g := by
    refine coprod.hom_ext ?_ ?_
    · have e : (coprod.inl : (Δ[0] : SSet.{u}) ⟶ Δ[0] ⨿ Δ[0]) ≫ lift (𝟙 _) (const l) =
          lift (𝟙 (Δ[0] : SSet.{u})) (const l) ≫ coprod.inl ▷ L := by simp
      rw [reassoc_of% e, reassoc_of% e, hl]
    · have e : (coprod.inr : (Δ[0] : SSet.{u}) ⟶ Δ[0] ⨿ Δ[0]) ≫ lift (𝟙 _) (const l) =
          lift (𝟙 (Δ[0] : SSet.{u})) (const l) ≫ coprod.inr ▷ L := by simp
      rw [reassoc_of% e, reassoc_of% e, hr]
  have := ConcreteCategory.congr_hom (NatTrans.congr_app h (Opposite.op ⦋0⦌)) c
  have hc : (SSet.const l : (Δ[0] ⨿ Δ[0] : SSet.{u}) ⟶ L).app _ c = l := const_app_vertex l c
  exact (congrArg (fun x => f.app _ (c, x)) hc).symm.trans
    (this.trans (congrArg (fun x => g.app _ (c, x)) hc))

/-- Restriction along a categorical anodyne generator is bijective on maps into a partial order. -/
theorem bijective_restriction_of_generator {A B : SSet.{u}} (s : A ⟶ B)
    (hs : anodyneGenerators (stdSimplex.δ 1 ≫ freeInversionInterval.edge.{u})
      (stdSimplex.δ 0 ≫ freeInversionInterval.edge) innerHornInclusions s) :
    Function.Bijective fun b : B ⟶ nerve P => s ≫ b := by
  let J := freeInversionInterval.{u}
  have hend {K L : SSet.{u}} (i : Δ[0] ⟶ J) (k : K ⟶ L) :
      Function.Bijective fun b => (Arrow.mk i □ Arrow.mk k).hom ≫ (b : J ⊗ L ⟶ nerve P) := by
    let S := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet.{u}) i k
    refine ⟨fun f g h => ?_, fun a => ?_⟩
    · have h' := S.inr ≫= h
      change S.inr ≫ S.ι ≫ f = S.inr ≫ S.ι ≫ g at h'
      rw [S.inr_ι_assoc, S.inr_ι_assoc] at h'
      have hi : lift (stdSimplex.isTerminalObj₀.from L ≫ i) (𝟙 L) =
          lift (stdSimplex.isTerminalObj₀.from L) (𝟙 L) ≫ i ▷ L := by simp
      rw [cylinder_eq f i, cylinder_eq g i, hi]
      simp only [Category.assoc]
      exact congrArg (fun φ => snd _ _ ≫ lift (stdSimplex.isTerminalObj₀.from L) (𝟙 L) ≫ φ) h'
    · let b : J ⊗ L ⟶ nerve P :=
        snd _ _ ≫ lift (stdSimplex.isTerminalObj₀.from L) (𝟙 L) ≫ S.inr ≫ a
      have hb : i ▷ L ≫ b = S.inr ≫ a := by
        have : snd (Δ[0] : SSet.{u}) L ≫ lift (stdSimplex.isTerminalObj₀.from L) (𝟙 L) = 𝟙 _ :=
          CartesianMonoidalCategory.hom_ext _ _ (stdSimplex.isTerminalObj₀.hom_ext _ _) (by simp)
        rw [show i ▷ L ≫ b = (i ▷ L ≫ snd J L) ≫ lift (stdSimplex.isTerminalObj₀.from L) (𝟙 L) ≫
          S.inr ≫ a from (Category.assoc _ _ _).symm, whiskerRight_snd, reassoc_of% this]
      refine ⟨b, ?_⟩
      change S.ι ≫ b = a
      refine pushout.hom_ext ?_ ?_
      · change S.inl ≫ S.ι ≫ b = S.inl ≫ a
        rw [S.inl_ι_assoc, cylinder_eq (S.inl ≫ a) i]
        change J ◁ k ≫ b = _
        rw [cylinder_eq (J ◁ k ≫ b) i]
        refine congrArg (snd _ _ ≫ ·) ?_
        have hi : lift (stdSimplex.isTerminalObj₀.from K ≫ i) (𝟙 K) =
            lift (stdSimplex.isTerminalObj₀.from K) (𝟙 K) ≫ i ▷ K := by simp
        rw [hi, Category.assoc, Category.assoc]
        refine congrArg (lift (stdSimplex.isTerminalObj₀.from K) (𝟙 K) ≫ ·) ?_
        rw [← whisker_exchange_assoc, hb]
        exact (pushout.condition_assoc a).symm
      · change S.inr ≫ S.ι ≫ b = S.inr ≫ a
        rw [S.inr_ι_assoc]
        exact hb
  induction hs with
  | of s hs =>
    obtain ⟨i, h0, hn⟩ := hs
    refine ⟨fun f g h => nerve_hom_ext_of_vertices fun z => ?_, fun a => ?_⟩
    · exact ConcreteCategory.congr_hom (NatTrans.congr_app h (Opposite.op ⦋0⦌))
        ⟨z, (by rw [horn_obj_zero]; trivial)⟩
    · obtain ⟨b, hb⟩ := Quasicategory.hornFilling h0 hn a
      exact ⟨b, hb.symm⟩
  | end₀ n => exact hend _ _
  | end₁ n => exact hend _ _
  | @cylinder K L k hk ih =>
    let i₀ : Δ[0] ⟶ J := stdSimplex.δ 1 ≫ freeInversionInterval.edge
    let i₁ : Δ[0] ⟶ J := stdSimplex.δ 0 ≫ freeInversionInterval.edge
    let S := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet.{u}) (coprod.desc i₀ i₁) k
    let r (L : SSet.{u}) := lift (stdSimplex.isTerminalObj₀.from L) (𝟙 L)
    refine ⟨fun (f g : J ⊗ L ⟶ nerve P) h => ?_, fun a => ?_⟩
    · have h' : coprod.desc i₀ i₁ ▷ L ≫ f = coprod.desc i₀ i₁ ▷ L ≫ g :=
        (S.inr_ι_assoc f).symm.trans ((S.inr ≫= h).trans (S.inr_ι_assoc g))
      have hi : lift (stdSimplex.isTerminalObj₀.from L ≫ i₀) (𝟙 L) =
          r L ≫ coprod.inl ▷ L ≫ coprod.desc i₀ i₁ ▷ L := by
        simp only [r, ← comp_whiskerRight, lift_whiskerRight]
        rw [coprod.inl_desc]
      rw [cylinder_eq f i₀, cylinder_eq g i₀, hi]
      simp only [Category.assoc]
      exact congrArg (fun φ => snd _ _ ≫ r L ≫ coprod.inl ▷ L ≫ φ) h'
    · let a₀ := r L ≫ coprod.inl ▷ L ≫ S.inr ≫ a
      let a₁ := r L ≫ coprod.inr ▷ L ≫ S.inr ≫ a
      have hK (c : (Δ[0] : SSet.{u}) ⟶ Δ[0] ⨿ Δ[0]) : k ≫ r L ≫ c ▷ L ≫ S.inr ≫ a =
          lift (stdSimplex.isTerminalObj₀.from K ≫ c ≫ coprod.desc i₀ i₁) (𝟙 K) ≫ S.inl ≫ a := by
        have e : k ≫ r L ≫ c ▷ L = lift (stdSimplex.isTerminalObj₀.from K ≫ c) (𝟙 K) ≫ _ ◁ k := by
          simp [r]
          rw [← Category.assoc k, stdSimplex.isTerminalObj₀.hom_ext (k ≫ _)
            (stdSimplex.isTerminalObj₀.from K)]
        have e' : lift (stdSimplex.isTerminalObj₀.from K ≫ c ≫ coprod.desc i₀ i₁) (𝟙 K) =
            lift (stdSimplex.isTerminalObj₀.from K ≫ c) (𝟙 K) ≫ coprod.desc i₀ i₁ ▷ K := by simp
        rw [reassoc_of% e, e', Category.assoc]
        exact congrArg (lift _ _ ≫ ·) (pushout.condition_assoc a).symm
      have h01 : a₀ = a₁ := by
        refine ih.1 ?_
        change k ≫ a₀ = k ≫ a₁
        rw [hK, hK, coprod.inl_desc, coprod.inr_desc]
        exact (congrArg (lift _ _ ≫ ·) (cylinder_eq (S.inl ≫ a) i₁)).trans
          ((lift_snd_assoc _ _ _).trans (Category.id_comp _))
      have hcopy (c : (Δ[0] : SSet.{u}) ⟶ Δ[0] ⨿ Δ[0]) (hc : r L ≫ c ▷ L ≫ S.inr ≫ a = a₀) :
          c ▷ L ≫ coprod.desc i₀ i₁ ▷ L ≫ snd J L ≫ a₀ = c ▷ L ≫ S.inr ≫ a := by
        rw [← hc]
        have : snd (Δ[0] : SSet.{u}) L ≫ r L = 𝟙 _ :=
          CartesianMonoidalCategory.hom_ext _ _ (stdSimplex.isTerminalObj₀.hom_ext _ _)
            (by simp [r])
        simp only [whiskerRight_snd_assoc]
        rw [reassoc_of% this]
      refine ⟨snd J L ≫ a₀, ?_⟩
      change S.ι ≫ snd J L ≫ a₀ = a
      refine pushout.hom_ext ?_ ?_
      · change S.inl ≫ S.ι ≫ snd J L ≫ a₀ = S.inl ≫ a
        rw [S.inl_ι_assoc]
        change J ◁ k ≫ snd J L ≫ a₀ = _
        rw [whiskerLeft_snd_assoc, cylinder_eq (S.inl ≫ a) i₀]
        have := hK coprod.inl
        rw [coprod.inl_desc] at this
        rw [← this]
      · change S.inr ≫ S.ι ≫ snd J L ≫ a₀ = S.inr ≫ a
        rw [S.inr_ι_assoc]
        exact twoCopies_ext (hcopy _ rfl) (hcopy _ h01.symm)

/-- The nerve of a partial order is fibrant for the categorical anodyne extensions. -/
theorem rlp_categoricalAnodyneExtensions_nerve :
    categoricalAnodyneExtensions.rlp (terminal.from (nerve P)) := by
  rw [categoricalAnodyneExtensions, intervalAnodyneExtensions, MorphismProperty.rlp_llp_rlp]
  intro A B s hs
  refine ⟨fun {f _} _ => ?_⟩
  obtain ⟨b, hb⟩ := (bijective_restriction_of_generator s hs).2 f
  exact ⟨⟨{ l := b, fac_left := hb, fac_right := terminal.hom_ext _ _ }⟩⟩

/-- Maps into the nerve of a partial order joined by `J`-homotopies are equal. -/
theorem eq_of_eqvGen_homotopic {A : SSet.{u}} {f g : A ⟶ nerve P}
    (h : Relation.EqvGen freeInversionInterval.Homotopic f g) : f = g := by
  induction h with
  | rel f g h =>
    obtain ⟨m, rfl, rfl⟩ := h
    conv_lhs => rw [cylinder_eq m (stdSimplex.δ 0 ≫ freeInversionInterval.edge)]
    simp
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

/-- The vertices `0` and `1` of the nerve of `0 < 1` differ. -/
theorem const_zero_ne_const_one :
    (const (nerveEquiv.symm (ULift.up 0)) : (Δ[0] : SSet.{u}) ⟶ nerve (ULift.{u} (Fin 2))) ≠
      const (nerveEquiv.symm (ULift.up 1)) := fun h => by
  have := congrArg (fun φ : (Δ[0] : SSet.{u}) ⟶ nerve (ULift.{u} (Fin 2)) =>
    φ.app _ (stdSimplex.obj₀Equiv.symm 0)) h
  exact (by decide : (0 : Fin 2) ≠ 1) (congrArg ULift.down (nerveEquiv.symm.injective
    (((const_app_vertex _ _).symm.trans this).trans (const_app_vertex _ _))))

/-- `Δ¹ ⟶ Δ⁰` is not a weak categorical equivalence, though it is a weak homotopy equivalence:
the edge `0 < 1` of a partial order is not `J`-homotopic to a constant map. -/
theorem not_weakCategoricalEquivalences_stdSimplex_one_toPoint :
    ¬ modelCategoryJoyal.weakCategoricalEquivalences
      (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u})) := by
  intro h
  let e := nerve.edgeMk (homOfLE (show (ULift.up.{u} (0 : Fin 2)) ≤ ULift.up 1 by
    change (0 : Fin 2) ≤ 1; decide))
  obtain ⟨b, hb⟩ := (h _ rlp_categoricalAnodyneExtensions_nerve).1 (yonedaEquiv.symm e.edge)
  replace hb := eq_of_eqvGen_homotopic hb
  have key (z : (Δ[1] : SSet.{u}) _⦋0⦌) : (yonedaEquiv.symm e.edge).app _ z = yonedaEquiv b := by
    rw [← hb]
    exact congrArg (b.app _) (stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _))
  have := congrArg nerveEquiv (((Edge.yonedaEquiv_symm_app_zero e).symm.trans (key _)).trans
    ((key _).symm.trans (Edge.yonedaEquiv_symm_app_one e)))
  simp at this

/-- The fold map of a point is not a weak categorical equivalence: it misses a pair of
non-homotopic maps. -/
theorem not_weakCategoricalEquivalences_fold :
    ¬ modelCategoryJoyal.weakCategoricalEquivalences
      (coprod.desc (𝟙 _) (𝟙 _) : (Δ[0] : SSet.{u}) ⨿ Δ[0] ⟶ Δ[0]) := by
  intro h
  obtain ⟨b, hb⟩ := (h (nerve (ULift.{u} (Fin 2))) rlp_categoricalAnodyneExtensions_nerve).1
    (coprod.desc (const (nerveEquiv.symm (ULift.up 0))) (const (nerveEquiv.symm (ULift.up 1))))
  replace hb := eq_of_eqvGen_homotopic hb
  have h0 := coprod.inl ≫= hb
  have h1 := coprod.inr ≫= hb
  rw [coprod.inl_desc_assoc, coprod.inl_desc] at h0
  rw [coprod.inr_desc_assoc, coprod.inr_desc] at h1
  exact const_zero_ne_const_one (h0.symm.trans h1)

/-- The inclusion of a point into two is not a weak categorical equivalence: it identifies
non-homotopic maps on restriction. -/
theorem not_weakCategoricalEquivalences_inl :
    ¬ modelCategoryJoyal.weakCategoricalEquivalences
      (coprod.inl : (Δ[0] : SSet.{u}) ⟶ Δ[0] ⨿ Δ[0]) := by
  intro h
  let x (i : Fin 2) : (Δ[0] : SSet.{u}) ⟶ nerve (ULift.{u} (Fin 2)) :=
    const (nerveEquiv.symm (ULift.up i))
  have hb : coprod.inl ≫ coprod.desc (x 0) (x 0) = coprod.inl ≫ coprod.desc (x 0) (x 1) :=
    (coprod.inl_desc _ _).trans (coprod.inl_desc _ _).symm
  have := coprod.inr ≫= eq_of_eqvGen_homotopic
    ((h _ rlp_categoricalAnodyneExtensions_nerve).2 (coprod.desc (x 0) (x 0))
      (coprod.desc (x 0) (x 1)) (by rw [hb]; exact .refl _))
  rw [coprod.inr_desc, coprod.inr_desc] at this
  exact const_zero_ne_const_one this

end FoundationalLemmas.Joyal
