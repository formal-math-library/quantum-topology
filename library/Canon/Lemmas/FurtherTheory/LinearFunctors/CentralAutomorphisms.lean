import Canon.Lemmas.FurtherTheory.LinearFunctors.LinearSection
import Canon.Lemmas.FurtherTheory.LinearFunctors.Twist
import Canon.Lemmas.FurtherTheory.LinearFunctors.UnitTransformation
import Canon.Lemmas.FurtherTheory.LinearFunctors.ValueTransformation
import Canon.Lemmas.InfinityCat.LinearAdjoint.ActionSpan
import Canon.Lemmas.InfinityCat.ModuleObjectSource

/-!
# Automorphisms of a monoidal functor and linear endofunctors

A monoidal functor `f : A ⟶ B` makes `B` a module over `A`.  An automorphism `σ` of `f` twists the
identity of `B` to a linear functor whose value at the unit is the unit.  If the linear endofunctors
of `B` that preserve small colimits are the objects of `B`, by the value at the unit, then the twist
is equivalent to the identity, and `σ` commutes with all arrows between objects in the image of `f`.

## Main results

* `FurtherTheory.UnitValue.homMk_comp_eq`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat leftModuleOfFunctor InfinityCat.HomotopyAction
open LanglandsTheory.RankOne (isLeftTensored_leftModuleOfFunctor)
open InfinityCat.MapEdge (component)
open SSet.Truncated (HomotopyCategory)

namespace FurtherTheory.UnitValue

variable {A B : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {q : B ⟶ NDelta.{u} 1} {f : A ⟶ B}
  {σ : A ⊗ Δ[1] ⟶ B}

/-- The image of a component of a transformation. -/
theorem app_component_edge {K L X Y : SSet.{u}} {F G : K ⟶ X} {H : K ⊗ Δ[1] ⟶ X} {h₀ : ι₀ ≫ H = F}
    {h₁ : ι₁ ≫ H = G} {F' G' : L ⟶ Y} {H' : L ⊗ Δ[1] ⟶ Y} {h₀' : ι₀ ≫ H' = F'}
    {h₁' : ι₁ ≫ H' = G'} {v : L ⟶ K} {r : Y ⟶ X} (h : H' ≫ r = v ▷ Δ[1] ≫ H) (l : L _⦋0⦌) :
    r.app _ (component H' h₀' h₁' l).edge = (component H h₀ h₁ (v.app _ l)).edge := by
  refine (SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv ?_)
  rw [Category.assoc, h, lift_whiskerRight_assoc, const_comp]

/-- Edges with the same underlying simplex have the same class. -/
theorem homMk_comp_eqToHom {X : SSet.{u}} {x y y' : X _⦋0⦌} {a : SSet.Edge x y}
    {a' : SSet.Edge x y'} (ha : a.edge = a'.edge) (h : y = y') :
    HomotopyCategory.homMk a.toTruncated ≫ eqToHom (congrArg HomotopyCategory.mk h) =
      HomotopyCategory.homMk a'.toTruncated := by
  subst h
  obtain rfl := SSet.Edge.ext ha
  exact Category.comp_id _

/-- Whether a square of edges commutes up to homotopy depends on the edges alone. -/
theorem homMk_square_of_edge_eq {X : SSet.{u}} {x y z w x' y' z' w' : X _⦋0⦌} {a : SSet.Edge x y}
    {b : SSet.Edge y w} {c : SSet.Edge x z} {d : SSet.Edge z w} {a' : SSet.Edge x' y'}
    {b' : SSet.Edge y' w'} {c' : SSet.Edge x' z'} {d' : SSet.Edge z' w'} (ha : a.edge = a'.edge)
    (hb : b.edge = b'.edge) (hc : c.edge = c'.edge) (hd : d.edge = d'.edge)
    (h : HomotopyCategory.homMk a.toTruncated ≫ HomotopyCategory.homMk b.toTruncated =
      HomotopyCategory.homMk c.toTruncated ≫ HomotopyCategory.homMk d.toTruncated) :
    HomotopyCategory.homMk a'.toTruncated ≫ HomotopyCategory.homMk b'.toTruncated =
      HomotopyCategory.homMk c'.toTruncated ≫ HomotopyCategory.homMk d'.toTruncated := by
  obtain rfl : x = x' := a.src_eq.symm.trans ((congrArg _ ha).trans a'.src_eq)
  obtain rfl : y = y' := a.tgt_eq.symm.trans ((congrArg _ ha).trans a'.tgt_eq)
  obtain rfl : z = z' := c.tgt_eq.symm.trans ((congrArg _ hc).trans c'.tgt_eq)
  obtain rfl : w = w' := b.tgt_eq.symm.trans ((congrArg _ hb).trans b'.tgt_eq)
  obtain rfl := SSet.Edge.ext ha
  obtain rfl := SSet.Edge.ext hb
  obtain rfl := SSet.Edge.ext hc
  obtain rfl := SSet.Edge.ext hd
  exact h

/-- An automorphism `σ` of `f` lifts to one of `B` as a module over `A`, with any given value at
`x`, if taking the value at `x` is an equivalence on linear functors. -/
theorem exists_natTrans_over (hp : IsDeltaMonoidal 1 p) (hq : IsDeltaMonoidal 1 q)
    (hf : IsMonoidalFunctor p q f) (σ₀ : ι₀ ≫ σ = f) (σ₁ : ι₁ ≫ σ = f)
    (hσq : σ ≫ q = fst _ _ ≫ p) (hσ : IsInvertibleTransformation σ)
    {Z : ((ihom (leftModuleOfFunctor q f)).obj (leftModuleOfFunctor q f)).Subcomplex}
    (hZ : Z ≤ linearFunctors p (toAlgebra q f) (toAlgebra q f))
    (hZe : ∀ {F : leftModuleOfFunctor q f ⟶ leftModuleOfFunctor q f}
      (hF : IsLinearFunctor p (toAlgebra q f) (toAlgebra q f) F),
      InfinityCat.IsEquivalence hF.underlying → homVertexEquiv _ _ F ∈ Z.obj (op ⦋0⦌))
    {x : (tensoredUnderlying p (toAlgebra q f) : SSet.{u}) _⦋0⦌}
    (h : InfinityCat.IsEquivalence
      (Subcomplex.homOfLE hZ ≫ linearFunctorsForget p _ _ ≫ SSet.evalAt _ x))
    {j : leftModuleOfFunctor q f ⟶ leftModuleOfFunctor q (𝟙 B)}
    (hj : j ≫ toAlgebra q (𝟙 B) = toAlgebra q f ≫ f) (hj' : j ≫ arrow q (𝟙 B) = arrow q f)
    (b : SSet.Edge (j.app _ x.1) (j.app _ x.1)) (hb : (toAlgebra q (𝟙 B)).app _ b.edge =
      (component σ σ₀ σ₁ ((toAlgebra q f).app _ x.1)).edge) :
    ∃ τ : toBaseHo j ⟶ toBaseHo j,
      τ.app (HomotopyCategory.mk x.1) = HomotopyCategory.homMk b.toTruncated ∧
        ∀ (y : (leftModuleOfFunctor q f) _⦋0⦌)
          (a : SSet.Edge ((toAlgebra q (𝟙 B)).app _ (j.app _ y)) ((toAlgebra q (𝟙 B)).app _ _)),
            a.edge = (component σ σ₀ σ₁ ((toAlgebra q f).app _ y)).edge →
              (toBaseHo (toAlgebra q (𝟙 B))).map (τ.app (HomotopyCategory.mk y)) =
                HomotopyCategory.homMk a.toTruncated := by
  have hE := isLeftTensored_leftModuleOfFunctor hp hq hf
  have := hE.isCoCartesianFibration.1
  have := hE.isCoCartesianFibration.quasicategory_nDelta
  have : Quasicategory (tensoredUnderlying p (toAlgebra q f) : SSet.{u}) :=
    quasicategory_fibre (toAlgebra q f ≫ p) _
  have hB := (isLeftTensored_leftModuleOfFunctor hq hq (isMonoidalFunctor_id q)).isIsofibration
  have := hB.1
  have := hB.2.1
  have := hB.2.2.1
  obtain ⟨Θ, G, hΘ, G₀, G₁, Gt, hG⟩ := exists_twist hp.isCoCartesianFibration
    hq.isCoCartesianFibration hf σ₀ σ₁ hσ hj hj'
  have hr : ∀ y, (toAlgebra q (𝟙 B)).app _ (component G G₀ G₁ y).edge =
      (component σ σ₀ σ₁ ((toAlgebra q f).app _ y)).edge := app_component_edge Gt
  have hΘr : (toAlgebra q f).app _ (Θ.app _ x.1) = (toAlgebra q f).app _ x.1 :=
    congrArg (fun φ : leftModuleOfFunctor q f ⟶ A => φ.app _ x.1) hΘ.1
  have hjr : ∀ y : (leftModuleOfFunctor q f) _⦋0⦌, (toAlgebra q (𝟙 B)).app _ (j.app _ y) =
      f.app _ ((toAlgebra q f).app _ y) := fun y =>
    congrArg (fun φ : leftModuleOfFunctor q f ⟶ B => φ.app _ y) hj
  -- an edge from the twisted object to the object, over an identity
  let R := toBaseHo (toAlgebra q (𝟙 B))
  let a := component G G₀ G₁ x.1
  have ha : IsIso (HomotopyCategory.homMk a.toTruncated) :=
    (MapEdge.isInvertibleTransformation_iff_at G G₀ G₁ x.1).1 (hG x.1)
  obtain ⟨c, hc⟩ : ∃ c : SSet.Edge ((Θ ≫ j).app _ x.1) (j.app _ x.1),
      HomotopyCategory.homMk a.toTruncated ≫ HomotopyCategory.homMk c.toTruncated =
        HomotopyCategory.homMk b.toTruncated := by
    obtain ⟨c, hc⟩ := TwoCells.exists_homMk_eq
      (inv (HomotopyCategory.homMk a.toTruncated) ≫ HomotopyCategory.homMk b.toTruncated)
    exact ⟨c, (congrArg (_ ≫ ·) hc).trans (IsIso.hom_inv_id_assoc _ _)⟩
  have hΘj : (toAlgebra q (𝟙 B)).app _ ((Θ ≫ j).app _ x.1) = f.app _ ((toAlgebra q f).app _ x.1) :=
    (hjr _).trans (congrArg (f.app _) hΘr)
  obtain ⟨d, hd, hdc⟩ := exists_edge_over_id c hΘj (hjr _)
    ((cancel_epi (R.map (HomotopyCategory.homMk a.toTruncated))).1
      ((R.map_comp _ _).symm.trans ((congrArg R.map hc).trans
        (homMk_comp_eqToHom (a := a.map _) (a' := b.map _) ((hr x.1).trans hb.symm)
          (hΘj.trans (hjr _).symm)).symm)))
  have sq := isPullback_moduleMap (φ := f) (Category.comp_id f).symm hj hj'
  obtain ⟨e, he, he'⟩ := exists_app_of_isPullback sq d.edge
    (SSet.Edge.id ((toAlgebra q f).app _ x.1)).edge (hd.trans (by rw [← SSet.Edge.map_id]; rfl))
  let e₀ : SSet.Edge (Θ.app _ x.1) x.1 := SSet.Edge.mk e
    (app_ext_of_isPullback sq ((δ_naturality_apply _ 1 e).trans
        ((congrArg ((leftModuleOfFunctor q (𝟙 B)).δ 1) he).trans d.src_eq))
      ((δ_naturality_apply _ 1 e).trans ((congrArg (A.δ 1) he').trans
        ((SSet.Edge.id _).src_eq.trans hΘr.symm))))
    (app_ext_of_isPullback sq ((δ_naturality_apply _ 0 e).trans
        ((congrArg ((leftModuleOfFunctor q (𝟙 B)).δ 0) he).trans d.tgt_eq))
      ((δ_naturality_apply _ 0 e).trans ((congrArg (A.δ 0) he').trans (SSet.Edge.id _).tgt_eq)))
  have hid := isLinearFunctor_id p (toAlgebra q f)
  obtain ⟨θ, θ₀, θ₁, θr, hθ⟩ := exists_transformation hZ h
    (hZe hΘ (isEquivalence_underlying_twist hp hq hf hσq hj' hΘ G₀ G₁ Gt hG))
    (hZe hid ((show hid.underlying = 𝟙 _ from (cancel_mono (tensoredUnderlying p _).ι).1 rfl) ▸
      isEquivalence_of_isIso (𝟙 _))) e₀ ((congrArg (p.app _) he').trans
        ((σ_naturality_apply p 0 _).trans
          (congrArg ((NDelta.{u} 1).σ 0) ((vertex_mem_fibre_iff _ _ _).1 x.2))))
  have θj₀ : ι₀ ≫ θ ≫ j = Θ ≫ j := by rw [← Category.assoc, θ₀]
  have θj₁ : ι₁ ≫ θ ≫ j = j := by rw [← Category.assoc, θ₁, Category.id_comp]
  have θjr : (θ ≫ j) ≫ toAlgebra q (𝟙 B) = toAlgebra q f ▷ Δ[1] ≫ fst _ _ ≫ f := by
    rw [Category.assoc, hj, reassoc_of% θr, whiskerRight_fst_assoc]
  refine ⟨homotopyNatTrans G G₀ G₁ ≫ homotopyNatTrans (θ ≫ j) θj₀ θj₁, ?_, fun y b' hb' => ?_⟩
  · exact (congrArg (HomotopyCategory.homMk a.toTruncated ≫ ·) ((homMk_eq_of_edge_eq
      (a := (component θ θ₀ θ₁ x.1).map j) (b := e₀.map j) (a' := component (θ ≫ j) θj₀ θj₁ x.1)
      ((SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv (Category.assoc _ _ _)))
      he (congrArg (toBaseHo j).map hθ)).trans hdc)).trans hc
  · let s := (toAlgebra q f).app _ y
    have h₁ : (SSet.Edge.id (f.app _ s)).edge = ((component (θ ≫ j) θj₀ θj₁ y).map
        (toAlgebra q (𝟙 B))).edge :=
      (congrArg SSet.Edge.edge (MapEdge.component_fst f s rfl rfl)).symm.trans
        (app_component_edge θjr y).symm
    have h₂ := homMk_square_of_edge_eq (a := component σ σ₀ σ₁ s) (b := SSet.Edge.id (f.app _ s))
      (c := component σ σ₀ σ₁ s) (d := SSet.Edge.id (f.app _ s))
      (a' := (component G G₀ G₁ y).map (toAlgebra q (𝟙 B)))
      (b' := (component (θ ≫ j) θj₀ θj₁ y).map (toAlgebra q (𝟙 B))) (c' := b')
      (d' := SSet.Edge.id _) (hr y).symm h₁ hb'.symm
      (congrArg (fun y => (SSet.Edge.id y).edge) (hjr y).symm) rfl
    exact (R.map_comp _ _).trans (h₂.trans
      ((congrArg (_ ≫ ·) (HomotopyCategory.homMk_id _)).trans (Category.comp_id _)))

/-- An automorphism `σ` of `f` commutes with the arrows between the images of objects of `A`, if
taking the value at the unit is an equivalence on linear functors. -/
theorem homMk_source_comp_eq (hp : IsDeltaMonoidal 1 p) (hq : IsDeltaMonoidal 1 q)
    (hf : IsMonoidalFunctor p q f) (σ₀ : ι₀ ≫ σ = f) (σ₁ : ι₁ ≫ σ = f)
    (hσq : σ ≫ q = fst _ _ ≫ p) (hσ : IsInvertibleTransformation σ)
    {Z : ((ihom (leftModuleOfFunctor q f)).obj (leftModuleOfFunctor q f)).Subcomplex}
    (hZ : Z ≤ linearFunctors p (toAlgebra q f) (toAlgebra q f))
    (hZe : ∀ {F : leftModuleOfFunctor q f ⟶ leftModuleOfFunctor q f}
      (hF : IsLinearFunctor p (toAlgebra q f) (toAlgebra q f) F),
      InfinityCat.IsEquivalence hF.underlying → homVertexEquiv _ _ F ∈ Z.obj (op ⦋0⦌))
    {i : leftModuleOfFunctor p (𝟙 A) ⟶ leftModuleOfFunctor q f}
    (hi : IsLinearFunctor p (toAlgebra p (𝟙 A)) (toAlgebra q f) i)
    (hi' : i ≫ arrow q f = arrow p (𝟙 A) ≫ (ihom (Δ[1] : SSet.{u})).map f)
    {u₀ : (tensoredUnderlying p (toAlgebra p (𝟙 A)) : SSet.{u}) _⦋0⦌}
    (hu : IsMonoidalUnit p ((source₀ p).app _ u₀))
    (h : InfinityCat.IsEquivalence (Subcomplex.homOfLE hZ ≫ linearFunctorsForget p _ _ ≫
      SSet.evalAt _ (hi.underlying.app _ u₀)))
    {z z' : (tensoredUnderlying p (toAlgebra p (𝟙 A)) : SSet.{u}) _⦋0⦌}
    (g : SSet.Edge (i.app _ z.1) (i.app _ z'.1))
    {g' : SSet.Edge (f.app _ ((source p (𝟙 A)).app _ z.1)) (f.app _ ((source p (𝟙 A)).app _ z'.1))}
    (hg : (source q f).app _ g.edge = g'.edge) :
    HomotopyCategory.homMk (component σ σ₀ σ₁ ((source p (𝟙 A)).app _ z.1)).toTruncated ≫
        HomotopyCategory.homMk g'.toTruncated =
      HomotopyCategory.homMk g'.toTruncated ≫
        HomotopyCategory.homMk (component σ σ₀ σ₁ ((source p (𝟙 A)).app _ z'.1)).toTruncated := by
  have hB := isLeftTensored_leftModuleOfFunctor hq hq (isMonoidalFunctor_id q)
  have := hB.isIsofibration.1
  obtain ⟨j, hj, hj'⟩ := exists_moduleMap (F := f) (F' := 𝟙 B) (φ := f) (isMonoidalFunctor_id q) rfl
  rw [(ihom (Δ[1] : SSet.{u})).map_id, Category.comp_id] at hj'
  have hij : (i ≫ j) ≫ toAlgebra q (𝟙 B) = toAlgebra p (𝟙 A) ≫ f := by
    rw [Category.assoc, hj, reassoc_of% hi.1]
  have hij' : (i ≫ j) ≫ arrow q (𝟙 B) = arrow p (𝟙 A) ≫ (ihom (Δ[1] : SSet.{u})).map f := by
    rw [Category.assoc, hj', hi']
  obtain ⟨H, H₀, H₁, Ht, Hs⟩ := exists_moduleTransformation hf σ₀ σ₁ hσq hij hij'
  have hr : ∀ z, (toAlgebra q (𝟙 B)).app _ (component H H₀ H₁ z).edge =
      (component σ σ₀ σ₁ ((toAlgebra q f).app _ (i.app _ z))).edge := fun z =>
    (app_component_edge Ht z).trans (congrArg (fun s => (component σ σ₀ σ₁ s).edge)
      (congrArg (fun φ : leftModuleOfFunctor p (𝟙 A) ⟶ A => φ.app _ z) hi.1.symm))
  obtain ⟨τ, hτ, hτr⟩ := exists_natTrans_over hp hq hf σ₀ σ₁ hσq hσ hZ hZe h hj hj'
    (component H H₀ H₁ u₀.1) (hr u₀.1)
  have hF : ∀ e, IsCoCartesianEdge (toAlgebra p (𝟙 A) ≫ p) e →
      IsCoCartesianEdge (toAlgebra q (𝟙 B) ≫ q) ((i ≫ j).app _ e) := fun e he => by
    obtain ⟨h₁, h₂⟩ := (hf.isCoCartesianEdge_module_iff hp.isCoCartesianFibration
      hq.isCoCartesianFibration _).1 (hi.2 e he)
    refine ((isMonoidalFunctor_id q).isCoCartesianEdge_module_iff hq.isCoCartesianFibration
      hq.isCoCartesianFibration _).2 ⟨?_, ?_⟩
    · rw [NatTrans.comp_app_apply, ← NatTrans.comp_app_apply, hj, NatTrans.comp_app_apply]
      exact hf.2 _ h₁
    · rwa [NatTrans.comp_app_apply, ← NatTrans.comp_app_apply,
        show j ≫ source q (𝟙 B) = source q f from congrArg (· ≫ arrowEnd B 0) hj']
  have hα := natTrans_app_eq hp hB (F := i ≫ j) (F' := i ≫ j)
    (α := HomotopyCategory.mkNatTrans (fun z => τ.app (HomotopyCategory.mk (i.app _ z)))
      fun _ _ e => τ.naturality (HomotopyCategory.homMk ((Edge.ofTruncated e).map i).toTruncated))
    (β := homotopyNatTrans H H₀ H₁) (by rw [← Category.assoc, hij, Category.assoc, hf.1]) hF hF
    (fun z => hτr _ ((component H H₀ H₁ z.as.as).map _) (hr _)) hu hτ
  have hH := app_component_edge (h₀ := σ₀) (h₁ := σ₁) (h₀' := H₀) (h₁' := H₁) Hs
  have hg' : (source q (𝟙 B)).app _ (g.map j).edge = g'.edge := Eq.trans (congrArg
    (fun φ : leftModuleOfFunctor q f ⟶ B => φ.app _ g.edge) (congrArg (· ≫ arrowEnd B 0) hj')) hg
  have hn : HomotopyCategory.homMk (component H H₀ H₁ z.1).toTruncated ≫
      HomotopyCategory.homMk (g.map j).toTruncated = HomotopyCategory.homMk (g.map j).toTruncated ≫
        HomotopyCategory.homMk (component H H₀ H₁ z'.1).toTruncated :=
    (congrArg (· ≫ _) (hα z).symm).trans ((τ.naturality (HomotopyCategory.homMk
      g.toTruncated)).symm.trans (congrArg (_ ≫ ·) (hα z')))
  let R := toBaseHo (source q (𝟙 B))
  exact homMk_square_of_edge_eq (a := (component H H₀ H₁ z.1).map (source q (𝟙 B)))
    (b := (g.map j).map (source q (𝟙 B))) (c := (g.map j).map (source q (𝟙 B)))
    (d := (component H H₀ H₁ z'.1).map (source q (𝟙 B))) (hH z.1) hg' hg' (hH z'.1)
    ((R.map_comp _ _).symm.trans ((congrArg R.map hn).trans (R.map_comp _ _)))

/-- **Automorphisms of a monoidal functor.**  Let `σ` be an automorphism of `f`.  If the value at
the unit is an equivalence from the endofunctors of `B` that are linear over `A` and preserve small
colimits to `B`, then `σ s ≫ g = g ≫ σ t` for every arrow `g : f s ⟶ f t`, up to homotopy. -/
theorem homMk_comp_eq (hp : IsDeltaMonoidal 1 p) (hq : IsDeltaMonoidal 1 q)
    (hf : IsMonoidalFunctor p q f) (σ₀ : ι₀ ≫ σ = f) (σ₁ : ι₁ ≫ σ = f)
    (hσq : σ ≫ q = fst _ _ ≫ p) (hσ : IsInvertibleTransformation σ)
    {x : (tensoredUnderlying p (toAlgebra q f) : SSet.{u}) _⦋0⦌}
    {v : (deltaUnderlying 1 q : SSet.{u}) _⦋0⦌} (hv : IsMonoidalUnit q v)
    (hx : v.1 = (source q f).app _ x.1)
    (h : InfinityCat.IsEquivalence (Subcomplex.homOfLE
      (inf_le_left : cocontinuousLinearFunctors.{w} p (toAlgebra q f) (toAlgebra q f) ≤ _) ≫
        linearFunctorsForget p _ _ ≫ SSet.evalAt _ x))
    {s t : (deltaUnderlying 1 p : SSet.{u}) _⦋0⦌} (g : SSet.Edge (f.app _ s.1) (f.app _ t.1))
    (hg : q.app _ g.edge = (NDelta.{u} 1).σ 0 (NDelta.corolla 1)) :
    HomotopyCategory.homMk (component σ σ₀ σ₁ s.1).toTruncated ≫
        HomotopyCategory.homMk g.toTruncated =
      HomotopyCategory.homMk g.toTruncated ≫
        HomotopyCategory.homMk (component σ σ₀ σ₁ t.1).toTruncated := by
  have hid := isMonoidalFunctor_id p
  have hE := isLeftTensored_leftModuleOfFunctor hp hq hf
  have := hE.isCoCartesianFibration.1
  have : Quasicategory (tensoredUnderlying p (toAlgebra q f) : SSet.{u}) :=
    quasicategory_fibre (toAlgebra q f ≫ p) _
  obtain ⟨u₀, hu₀⟩ := exists_unit hp
  obtain ⟨i, hi₁, hi₂⟩ := exists_moduleMap (F := 𝟙 A) (F' := f) (φ := 𝟙 A) hf rfl
  rw [Category.comp_id] at hi₁
  have his : i ≫ source q f = source p (𝟙 A) ≫ f := congrArg (· ≫ arrowEnd B 0) hi₂
  have hi := isLinearFunctor_moduleMap hp.isCoCartesianFibration hp.isCoCartesianFibration
    hq.isCoCartesianFibration hid hf hf hi₁ his
  let S : (tensoredUnderlying p (toAlgebra q f) : SSet.{u}) ⟶ deltaUnderlying 1 q :=
    ModuleAlong.fibreSource hf.1 0
  have hS : InfinityCat.IsEquivalence S := ModuleAlong.isEquivalence_fibreSource_zero hp hq hf.1
  -- the unit of the module
  have hx₀ : IsMonoidalUnit q (S.app _ (hi.underlying.app _ u₀)) := by
    have hiS : hi.underlying ≫ S = source₀ p ≫ fibreMap f hf.1 (NDelta.corolla 1) := by
      have hg : fibreMap f hf.1 (NDelta.corolla 1) ≫ (deltaUnderlying 1 q).ι =
        (deltaUnderlying 1 p).ι ≫ f := Subcomplex.lift_ι _ _
      have hSι : S ≫ (deltaUnderlying 1 q).ι = (tensoredUnderlying p _).ι ≫ source q f :=
        ModuleAlong.fibreSource_ι hf.1 0
      have hiι : hi.underlying ≫ (tensoredUnderlying p _).ι = (tensoredUnderlying p _).ι ≫ i := rfl
      rw [← cancel_mono (deltaUnderlying 1 q).ι, Category.assoc, Category.assoc, hSι, hg,
        reassoc_of% hiι, his, reassoc_of% source₀_ι]
    exact (congrArg (fun φ : (tensoredUnderlying p (toAlgebra p (𝟙 A)) : SSet.{u}) ⟶
      deltaUnderlying 1 q => IsMonoidalUnit q (φ.app _ u₀)) hiS).mpr
        (isMonoidalUnit_fibreMap hq hf hu₀)
  obtain ⟨e₀, he₀⟩ := FoundationalLemmas.MonoidalTensor.exists_isInvertibleEdge_of_isMonoidalUnit
    ((show S.app _ x = v from Subtype.ext hx.symm) ▸ hv) hx₀
  obtain ⟨e, he⟩ := exists_edge_homMk_eq hS e₀
  have hei : InfinityCat.IsInvertibleEdge e := by
    have := hS.2.1
    refine (isInvertibleEdge_iff_edge _).2 (hS.isInvertibleEdge_of_app
      ((isInvertibleEdge_iff_edge (e.map S)).1 ((isInvertibleEdge_iff_isIso_class _).2 ?_)))
    rw [he]
    exact (isInvertibleEdge_iff_isIso_class _).1 he₀
  -- the arrow comes from the module
  obtain ⟨z, hz⟩ := exists_tensoredUnderlying_source_eq hp hp (Category.id_comp p) s
  obtain ⟨z', hz'⟩ := exists_tensoredUnderlying_source_eq hp hp (Category.id_comp p) t
  obtain ⟨s, hs⟩ := s
  obtain ⟨t, ht⟩ := t
  obtain rfl : _ = s := hz
  obtain rfl : _ = t := hz'
  have hS' : ∀ y : (tensoredUnderlying p (toAlgebra p (𝟙 A)) : SSet.{u}) _⦋0⦌,
      (S.app _ (hi.underlying.app _ y)).1 = f.app _ ((source p (𝟙 A)).app _ y.1) := fun y =>
    congrArg (fun φ : leftModuleOfFunctor p (𝟙 A) ⟶ B => φ.app _ y.1) his
  obtain ⟨g₁, hg₁⟩ := exists_fibre_edge_of_app_eq (x := S.app _ (hi.underlying.app _ z))
    (y := S.app _ (hi.underlying.app _ z')) g.edge (g.src_eq.trans (hS' z).symm)
    (g.tgt_eq.trans (hS' z').symm) hg
  obtain ⟨c, hc⟩ := exists_edge_homMk_eq hS g₁
  let ι := (deltaUnderlying 1 q).ι
  have hg' : HomotopyCategory.homMk (((c.map S).map ι).ofEq (hS' z) (hS' z')).toTruncated =
      HomotopyCategory.homMk g.toTruncated :=
    homMk_eq_of_edge_eq (a := (c.map S).map ι) (b := g₁.map ι) rfl hg₁
      (congrArg (toBaseHo ι).map hc)
  rw [← hg']
  refine homMk_source_comp_eq hp hq hf σ₀ σ₁ hσq hσ (Z := cocontinuousLinearFunctors.{w} p _ _)
    inf_le_left ?_ hi hi₂ hu₀ ?_ (c.map (tensoredUnderlying p (toAlgebra q f)).ι) rfl
  · intro F hF hFe
    have e := (homVertexEquiv (leftModuleOfFunctor q f) _).symm_apply_apply F
    exact ⟨(vertex_mem_linearFunctors_iff _).2 (e.symm ▸ hF),
      (vertex_mem_fullSubcomplex_iff _).2 (e.symm ▸ ⟨hF, hFe.preservesSmallColimits⟩)⟩
  · rw [← Category.assoc] at h ⊢
    exact isEquivalence_comp_evalAt hei h

end FurtherTheory.UnitValue
