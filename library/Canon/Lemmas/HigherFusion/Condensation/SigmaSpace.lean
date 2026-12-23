import Canon.HigherCat.HomotopyPullback
import Canon.Lemmas.HigherCat.HomotopyPullback
import Canon.Lemmas.HigherCat.MonoWeakEquivalence
import Canon.Lemmas.HigherCat.DiscretePullback

/-!
# Disjoint unions of simplicial sets

The disjoint union of a family of simplicial sets, as a simplicial set. It is a Kan complex when
the members are, disjoint unions of weak equivalences are weak equivalences, and disjoint unions
of homotopy pullback squares of Kan complexes are homotopy pullback squares.

## Main definitions

* `HigherFusion.sigmaSpace F`: the disjoint union of the family `F`.

## Main results

* `HigherFusion.sigmaSpace.isWeakEquivalence_map`
* `HigherFusion.sigmaSpace.isHomotopyPullback_map`
-/

universe u

open CategoryTheory Simplicial Opposite Limits MonoidalCategory CartesianMonoidalCategory

namespace HigherFusion

open HigherCat

variable {T : Type u}

/-- The disjoint union of a family of simplicial sets. -/
def sigmaSpace (F : T → SSet.{u}) : SSet.{u} where
  obj l := Σ t, (F t).obj l
  map θ := ↾fun x => ⟨x.1, (F x.1).map θ x.2⟩
  map_id l := ConcreteCategory.hom_ext _ _ fun ⟨t, x⟩ =>
    Sigma.ext rfl (heq_of_eq (congrArg (fun f => f x) ((F t).map_id l)))
  map_comp θ θ' := ConcreteCategory.hom_ext _ _ fun ⟨t, x⟩ =>
    Sigma.ext rfl (heq_of_eq (congrArg (fun f => f x) ((F t).map_comp θ θ')))

namespace sigmaSpace

variable {F G H : T → SSet.{u}} {K W : SSet.{u}}

/-- The inclusion of a member. -/
def ι (F : T → SSet.{u}) (t : T) : F t ⟶ sigmaSpace F where
  app _ := ↾fun x => ⟨t, x⟩
  naturality _ _ _ := rfl

/-- The map out of a disjoint union given on the members. -/
def desc (f : ∀ t, F t ⟶ W) : sigmaSpace F ⟶ W where
  app l := ↾fun x => (f x.1).app l x.2
  naturality _ _ θ := ConcreteCategory.hom_ext _ _ fun x => NatTrans.naturality_apply (f x.1) θ x.2

/-- A map out of a disjoint union restricted to a member. -/
@[reassoc (attr := simp)]
theorem ι_desc (f : ∀ t, F t ⟶ W) (t : T) : ι F t ≫ desc f = f t := rfl

/-- Maps out of a disjoint union are determined on the members. -/
theorem hom_ext {f g : sigmaSpace F ⟶ W} (h : ∀ t, ι F t ≫ f = ι F t ≫ g) : f = g := by
  ext l ⟨t, x⟩
  exact congrArg (fun k => k.app l x) (h t)

/-- The inclusions are monomorphisms. -/
instance mono_ι (F : T → SSet.{u}) (t : T) : Mono (ι F t) :=
  have : ∀ l, Mono ((ι F t).app l) := fun _ =>
    (mono_iff_injective _).2 fun _ _ h => eq_of_heq (Sigma.mk.inj h).2
  NatTrans.mono_of_mono_app _

/-- The map of disjoint unions given on the members. -/
def map (φ : ∀ t, F t ⟶ G t) : sigmaSpace F ⟶ sigmaSpace G :=
  desc fun t => φ t ≫ ι G t

/-- A map of disjoint unions on a member. -/
@[reassoc (attr := simp)]
theorem ι_map (φ : ∀ t, F t ⟶ G t) (t : T) : ι F t ≫ map φ = φ t ≫ ι G t := rfl

/-- Maps of disjoint unions compose memberwise. -/
theorem map_comp (φ : ∀ t, F t ⟶ G t) (ψ : ∀ t, G t ⟶ H t) :
    map φ ≫ map ψ = map fun t => φ t ≫ ψ t :=
  rfl

/-- The projection to the indices. -/
def label (F : T → SSet.{u}) : sigmaSpace F ⟶ discrete.obj T where
  app _ := ↾fun x => x.1
  naturality _ _ _ := rfl

/-- A map with constant index factors through a member. -/
theorem exists_factor (f : K ⟶ sigmaSpace F) (t : T)
    (h : f ≫ label F = SSet.const (Y := discrete.obj T) t) : ∃ g : K ⟶ F t, g ≫ ι F t = f := by
  have h' : ∀ l x, (f.app l x).1 = t := fun l x => congrArg (fun k => k.app l x) h
  have aux : ∀ {l} (p : Σ s, (F s).obj l) (e : p.1 = t),
      (⟨t, e ▸ p.2⟩ : Σ s, (F s).obj l) = p := by
    rintro l ⟨s, y⟩ rfl
    rfl
  have key : ∀ l x, (⟨t, h' l x ▸ (f.app l x).2⟩ : Σ s, (F s).obj l) = f.app l x := fun l x =>
    aux (f.app l x) (h' l x)
  refine ⟨{ app := fun l => ↾fun x => h' l x ▸ (f.app l x).2
            naturality := fun l l' θ => ConcreteCategory.hom_ext _ _ fun x =>
              eq_of_heq (Sigma.mk.inj ((key l' _).trans ((NatTrans.naturality_apply f θ x).trans
                (congrArg (fun p => (sigmaSpace F).map θ p) (key l x).symm)))).2 }, ?_⟩
  ext l x
  exact key l x

/-- A map out of a preconnected simplicial set factors through one member. -/
theorem exists_factor_of_isPreconnected [K.IsPreconnected] (f : K ⟶ sigmaSpace F)
    (x : K _⦋0⦌) : ∃ (t : T) (g : K ⟶ F t), g ≫ ι F t = f := by
  refine ⟨(f.app _ x).1, exists_factor f _ (discrete_hom_ext fun y => ?_)⟩
  have h := congrArg (discreteHomEquiv (f ≫ label F))
    (Subsingleton.elim (SSet.π₀.mk y) (SSet.π₀.mk x))
  refine Eq.trans h ?_
  exact (const_app_vertex (Z := discrete.obj T) (f.app _ x).1 y).symm

open HomotopicalAlgebra SSet.modelCategoryQuillen in
/-- A disjoint union of Kan complexes is a Kan complex. -/
instance kanComplex [∀ t, SSet.KanComplex (F t)] : SSet.KanComplex (sigmaSpace F) := by
  rw [SSet.KanComplex, isFibrant_iff, fibration_iff]
  intro A B i hi
  simp only [J, MorphismProperty.iSup_iff] at hi
  obtain ⟨n, ⟨i⟩⟩ := hi
  constructor
  intro f g sq
  obtain ⟨c, hc⟩ := discrete_horn_const n i (f ≫ label F)
  obtain ⟨g', hg'⟩ := exists_factor f c hc
  obtain ⟨σ, hσ⟩ := SSet.KanComplex.hornFilling g'
  exact ⟨⟨{ l := σ ≫ ι F c
            fac_left := by rw [← Category.assoc, ← hσ, hg']
            fac_right := terminalIsTerminal.hom_ext _ _ }⟩⟩

/-- A disjoint union of weak equivalences is a weak equivalence. -/
theorem isWeakEquivalence_map {φ : ∀ t, F t ⟶ G t} (hφ : ∀ t, IsWeakEquivalence (φ t)) :
    IsWeakEquivalence (map φ) := by
  intro W _
  constructor
  · intro c c' h
    obtain ⟨k, rfl⟩ := HomotopyClass.mk_surjective c
    obtain ⟨k', rfl⟩ := HomotopyClass.mk_surjective c'
    have key : ∀ t, Nonempty (SSet.Homotopy (ι G t ≫ k) (ι G t ≫ k')) := fun t => by
      refine nonempty_homotopy_of_mk_eq ((hφ t W).1 ?_)
      simp only [HomotopyClass.precomp_mk] at h ⊢
      have := HomotopyClass.mk_comp_congr_right (ι F t) h
      rwa [ι_map_assoc, ι_map_assoc] at this
    let H : sigmaSpace G ⊗ Δ[1] ⟶ W :=
      { app := fun l => ↾fun x => (key x.1.1).some.h.app l
          ((x.1.2, x.2) : (G x.1.1).obj l × (Δ[1] : SSet.{u}).obj l)
        naturality := fun l l' θ => ConcreteCategory.hom_ext _ _ fun x =>
          NatTrans.naturality_apply (key x.1.1).some.h θ
            ((x.1.2, x.2) : (G x.1.1).obj l × (Δ[1] : SSet.{u}).obj l) }
    refine HomotopyClass.mk_eq_of_homotopy ⟨H, ?_, ?_, ?_⟩
    · refine hom_ext fun t => ?_
      exact SSet.Homotopy.h₀ (key t).some
    · refine hom_ext fun t => ?_
      exact SSet.Homotopy.h₁ (key t).some
    · ext _ ⟨⟨_, hx⟩, _⟩
      simp at hx
  · intro c
    obtain ⟨k, rfl⟩ := HomotopyClass.mk_surjective c
    have key : ∀ t, ∃ e : G t ⟶ W, HomotopyClass.mk (φ t ≫ e) = HomotopyClass.mk (ι F t ≫ k) :=
      fun t => by
        obtain ⟨d, hd⟩ := (hφ t W).2 (HomotopyClass.mk (ι F t ≫ k))
        obtain ⟨e, rfl⟩ := HomotopyClass.mk_surjective d
        exact ⟨e, hd⟩
    choose e he using key
    have key' := fun t => (nonempty_homotopy_of_mk_eq (he t))
    let H : sigmaSpace F ⊗ Δ[1] ⟶ W :=
      { app := fun l => ↾fun x => (key' x.1.1).some.h.app l
          ((x.1.2, x.2) : (F x.1.1).obj l × (Δ[1] : SSet.{u}).obj l)
        naturality := fun l l' θ => ConcreteCategory.hom_ext _ _ fun x =>
          NatTrans.naturality_apply (key' x.1.1).some.h θ
            ((x.1.2, x.2) : (F x.1.1).obj l × (Δ[1] : SSet.{u}).obj l) }
    refine ⟨HomotopyClass.mk (desc e), HomotopyClass.mk_eq_of_homotopy ⟨H, ?_, ?_, ?_⟩⟩
    · refine hom_ext fun t => ?_
      exact SSet.Homotopy.h₀ (key' t).some
    · refine hom_ext fun t => ?_
      exact SSet.Homotopy.h₁ (key' t).some
    · ext _ ⟨⟨_, hx⟩, _⟩
      simp at hx

section Square

variable {A B C D : T → SSet.{u}} {a : ∀ t, A t ⟶ B t} {b : ∀ t, A t ⟶ C t}
  {f : ∀ t, B t ⟶ D t} {g : ∀ t, C t ⟶ D t}

/-- The comparison from the disjoint union of homotopy fibre products. -/
noncomputable def toHoPullback (f : ∀ t, B t ⟶ D t) (g : ∀ t, C t ⟶ D t) :
    sigmaSpace (fun t => hoPullback (f t) (g t)) ⟶ hoPullback (map f) (map g) :=
  desc fun t => hoPullback.map (ι B t) (ι C t) (ι D t) rfl rfl

/-- Homotopy fibre products commute with disjoint unions. -/
instance isIso_toHoPullback : IsIso (toHoPullback f g) := by
  have : ∀ l, IsIso ((toHoPullback f g).app l) := fun l => by
    rw [isIso_iff_bijective]
    induction l using Opposite.rec with | _ n
    induction n using SimplexCategory.rec with | _ n
    let x₀ : (Δ[n] : SSet.{u}) _⦋0⦌ := SSet.stdSimplex.obj₀Equiv.symm 0
    constructor
    · rintro ⟨t, p⟩ ⟨t', p'⟩ h
      have h₁ := congrArg (fun q => (hoPullback.fst (map f) (map g)).app _ q) h
      have e := hoPullback.map_fst (ι B t) (ι C t) (ι D t)
        (show f t ≫ ι D t = ι B t ≫ map f from rfl) (show g t ≫ ι D t = ι C t ≫ map g from rfl)
      have e' := hoPullback.map_fst (ι B t') (ι C t') (ι D t')
        (show f t' ≫ ι D t' = ι B t' ≫ map f from rfl)
        (show g t' ≫ ι D t' = ι C t' ≫ map g from rfl)
      obtain rfl : t = t' := congrArg Sigma.fst
        ((congrArg (fun k => k.app _ p) e).symm.trans
          (h₁.trans (congrArg (fun k => k.app _ p') e')))
      have : Mono ((ihom (Δ[1] : SSet.{u})).map (ι D t)) := inferInstance
      have : Mono (hoPullback.map (ι B t) (ι C t) (ι D t)
          (show f t ≫ ι D t = ι B t ≫ map f from rfl)
          (show g t ≫ ι D t = ι C t ≫ map g from rfl)) := by
        refine ⟨fun u v huv => hoPullback.hom_ext ?_ ?_ ?_⟩
        · have := huv =≫ hoPullback.fst _ _
          simp only [Category.assoc, hoPullback.map_fst] at this
          exact (cancel_mono (ι B t)).1 (by simpa only [Category.assoc] using this)
        · have := huv =≫ hoPullback.snd _ _
          simp only [Category.assoc, hoPullback.map_snd] at this
          exact (cancel_mono (ι C t)).1 (by simpa only [Category.assoc] using this)
        · have := huv =≫ hoPullback.path _ _
          simp only [Category.assoc, hoPullback.map_path] at this
          exact (cancel_mono ((ihom (Δ[1] : SSet.{u})).map (ι D t))).1
            (by simpa only [Category.assoc] using this)
      exact congrArg (Sigma.mk t) ((mono_iff_injective _).1 inferInstance h)
    · intro y
      let ψ : Δ[n] ⟶ hoPullback (map f) (map g) := SSet.yonedaEquiv.symm y
      obtain ⟨t, a', ha⟩ := exists_factor_of_isPreconnected (ψ ≫ hoPullback.fst _ _) x₀
      obtain ⟨s, b', hb⟩ := exists_factor_of_isPreconnected (ψ ≫ hoPullback.snd _ _) x₀
      let Φ := MonoidalClosed.uncurry (ψ ≫ hoPullback.path _ _)
      let i₀ : (Δ[1] : SSet.{u}) _⦋0⦌ := SSet.stdSimplex.obj₀Equiv.symm 0
      have hΦ := hasConstantPaths_discrete T _ (Φ ≫ label D)
      have hconst : Φ ≫ label D = SSet.const (Y := discrete.obj T) t := by
        refine hΦ.trans ?_
        have h₀ : pathSpace.incl _ 0 ≫ Φ = a' ≫ f t ≫ ι D t := by
          rw [← pathSpace.comp_ev, Category.assoc, ← hoPullback.condition₀, ← Category.assoc, ← ha,
            Category.assoc, ι_map]
        change snd _ _ ≫ pathSpace.incl _ 0 ≫ Φ ≫ label D = _
        rw [reassoc_of% h₀]
        rfl
      obtain ⟨Φ', hp⟩ := exists_factor Φ t hconst
      have hp' : MonoidalClosed.curry Φ' ≫ (ihom Δ[1]).map (ι D t) = ψ ≫ hoPullback.path _ _ := by
        rw [← MonoidalClosed.curry_natural_right, hp, MonoidalClosed.curry_uncurry]
      have hs : t = s := by
        have h₁ : pathSpace.incl _ 1 ≫ Φ = b' ≫ g s ≫ ι D s := by
          rw [← pathSpace.comp_ev, Category.assoc, ← hoPullback.condition₁, ← Category.assoc, ← hb,
            Category.assoc, ι_map]
        have := congrArg (fun k => (k ≫ label D).app _ x₀) h₁
        rw [← hp] at this
        exact this
      subst hs
      let q := hoPullback.mk (f := f t) (g := g t) a' b' (MonoidalClosed.curry Φ')
        (by
          rw [← cancel_mono (ι D t), Category.assoc, Category.assoc, ← pathSpace.map_ev,
            reassoc_of% hp', ← hoPullback.condition₀, ← Category.assoc ψ, ← ha, Category.assoc,
            ι_map])
        (by
          rw [← cancel_mono (ι D t), Category.assoc, Category.assoc, ← pathSpace.map_ev,
            reassoc_of% hp', ← hoPullback.condition₁, ← Category.assoc ψ, ← hb, Category.assoc,
            ι_map])
      refine ⟨⟨t, SSet.yonedaEquiv q⟩, ?_⟩
      change (hoPullback.map (ι B t) (ι C t) (ι D t) rfl rfl).app _ (SSet.yonedaEquiv q) = y
      rw [← SSet.yonedaEquiv_comp]
      refine (congrArg SSet.yonedaEquiv ?_).trans (SSet.yonedaEquiv.apply_symm_apply y)
      refine hoPullback.hom_ext ?_ ?_ ?_
      · exact (Category.assoc _ _ _).trans ((congrArg (q ≫ ·)
          (hoPullback.map_fst (ι B t) (ι C t) (ι D t) rfl rfl)).trans
          ((hoPullback.mk_fst_assoc _ _ _ _ _ _).trans ha))
      · exact (Category.assoc _ _ _).trans ((congrArg (q ≫ ·)
          (hoPullback.map_snd (ι B t) (ι C t) (ι D t) rfl rfl)).trans
          ((hoPullback.mk_snd_assoc _ _ _ _ _ _).trans hb))
      · exact (Category.assoc _ _ _).trans ((congrArg (q ≫ ·)
          (hoPullback.map_path (ι B t) (ι C t) (ι D t) rfl rfl)).trans
          ((hoPullback.mk_path_assoc _ _ _ _ _ _).trans hp'))
  exact NatIso.isIso_of_isIso_app _

/-- A disjoint union of homotopy pullback squares of Kan complexes is one. -/
theorem isHomotopyPullback_map [∀ t, SSet.KanComplex (B t)] [∀ t, SSet.KanComplex (C t)]
    [∀ t, SSet.KanComplex (D t)] (h : ∀ t, IsHomotopyPullback (a t) (b t) (f t) (g t)) :
    IsHomotopyPullback (map a) (map b) (map f) (map g) := by
  have w : map a ≫ map f = map b ≫ map g := by
    rw [map_comp, map_comp]
    exact congrArg map (funext fun t => (h t).w)
  refine .of_isWeakEquivalence_lift w ?_
  have e : hoPullback.lift w =
      map (fun t => hoPullback.lift (h t).w) ≫ toHoPullback f g := by
    refine hom_ext fun t => ?_
    refine (hoPullback.comp_lift w (ι A t)).trans ?_
    refine Eq.trans ?_ (hoPullback.lift_map (h t).w (ι B t) (ι C t) (ι D t) rfl rfl).symm
    exact hoPullback.lift_congr _ rfl rfl
  rw [e]
  exact (isWeakEquivalence_map fun t => (h t).isWeakEquivalence_lift).comp
    (isWeakEquivalence_of_isIso _)

end Square

end sigmaSpace

end HigherFusion
