import Canon.Lemmas.InfinityCat.CylinderNerve
import Canon.Lemmas.InfinityCat.LeftFibrationLocality
import Canon.Lemmas.InfinityCat.MarkedDescent.Arrows
import Canon.Lemmas.InfinityCat.NerveSlice
import Mathlib.CategoryTheory.Comma.StructuredArrow.Basic

/-!
# Descent from the categories of structured arrows

Let `π : K ⥤ K₀` be a functor and `P` a full subcategory of `K`.  A left fibration under the
nerve of `K` is local along the inclusion of `P` as soon as, for every object `x` of `K₀`, it is
local along the inclusion of the arrows from `x` into the image of `P` among all arrows from `x`
into the image of `π`: the sections are then right Kan extended from `P`.

## Main results

* `InfinityCat.exists_lift_structuredArrow`: maps into the nerve of structured arrows.
* `InfinityCat.mem_range_nerveMap_ι`: the chains in a full subcategory.
* `InfinityCat.MarkedPair.Extends.of_forall_structuredArrow`: extension of coCartesian sections.
* `InfinityCat.isLocalAlong_nerveMap_ι_of_forall_structuredArrow`: the criterion.
* `InfinityCat.MarkedPair.arrowFamily.exists_lift`, `InfinityCat.MarkedPair.arrowFamily.hom_ext`:
  maps to the arrow family.
-/

universe v u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet

noncomputable section

namespace InfinityCat

namespace MarkedPair

section

variable {B K Z X : SSet.{u}}

/-- The part over a vertex lies over it. -/
theorem simplexPartFst_comp (π : Z ⟶ K) (x : K _⦋0⦌) :
    simplexPartFst π x ≫ π = SSet.const x := by
  ext Δ z
  exact (z.2 : π.app Δ z.1.1 = _).trans (congrArg (fun τ : Δ.unop ⟶ ⦋0⦌ => K.map τ.op x)
    (Subsingleton.elim _ _))

/-- A map over a vertex factors through the part over it. -/
theorem exists_lift_simplexPart {π : Z ⟶ K} {x : K _⦋0⦌} (a : X ⟶ Z)
    (ha : a ≫ π = SSet.const x) :
    ∃ q : X ⟶ (simplexPart π x : SSet.{u}), q ≫ simplexPartFst π x = a := by
  refine ⟨Subcomplex.lift (lift a (stdSimplex.isTerminalObj₀.from X)) ?_, rfl⟩
  rintro Δ _ ⟨n, rfl⟩
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app ha Δ) n).trans
    (congrArg (fun τ : Δ.unop ⟶ ⦋0⦌ => K.map τ.op x) (Subsingleton.elim _ _))

/-- Maps to the part over a vertex are determined by their objects. -/
theorem simplexPart_vertex_hom_ext {π : Z ⟶ K} {x : K _⦋0⦌}
    {q q' : X ⟶ (simplexPart π x : SSet.{u})}
    (h : q ≫ simplexPartFst π x = q' ≫ simplexPartFst π x) : q = q' := by
  rw [← cancel_mono (simplexPart π x).ι]
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)
  rw [Category.assoc, Category.assoc]
  exact h

namespace arrowFamily

/-- A family of arrows with objects over their ends is a map to the arrow family. -/
theorem exists_lift (r : B ⟶ K) (H : (Δ[1] : SSet.{u}) ⊗ X ⟶ K) (g : X ⟶ B)
    (h : lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 X) ≫ H = g ≫ r) :
    ∃ a : X ⟶ (arrowFamily r : SSet.{u}), a ≫ endObject r = g ∧ Δ[1] ◁ a ≫ arrow r = H ∧
      a ≫ start r = lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 X) ≫ H := by
  let a : X ⟶ (arrowFamily r : SSet.{u}) :=
    Subcomplex.lift (lift (MonoidalClosed.curry H) g) (by
      rintro Δ _ ⟨n, rfl⟩
      exact (ev_app_curry H _ n).trans (ConcreteCategory.congr_hom (NatTrans.congr_app h Δ) n))
  have ha : Δ[1] ◁ a ≫ arrow r = H := by
    ext Δ ⟨t, n⟩
    exact ev_app_curry H t n
  refine ⟨a, rfl, ha, ?_⟩
  rw [← ha]
  rfl

/-- Maps to the arrow family are determined by their arrows and their objects. -/
theorem hom_ext {r : B ⟶ K} {a a' : X ⟶ (arrowFamily r : SSet.{u})}
    (h : Δ[1] ◁ a ≫ arrow r = Δ[1] ◁ a' ≫ arrow r)
    (h' : a ≫ endObject r = a' ≫ endObject r) : a = a' := by
  rw [← cancel_mono (arrowFamily r).ι]
  refine CartesianMonoidalCategory.hom_ext _ _ (MonoidalClosed.uncurry_injective ?_) ?_
  · simpa only [MonoidalClosed.uncurry_eq, arrow, MonoidalCategory.whiskerLeft_comp,
      Category.assoc] using h
  · rw [Category.assoc, Category.assoc]
    exact h'

end arrowFamily

end

end MarkedPair

variable {K K₀ : Type max u v} [Category.{v} K] [Category.{v} K₀]

/-- The arrows out of `x`, as a transformation from the constant functor. -/
def structuredArrowHom (x : K₀) (π : K ⥤ K₀) :
    (Functor.const (StructuredArrow x π)).obj x ⟶ StructuredArrow.proj x π ⋙ π where
  app c := c.hom
  naturality _ _ f := (Category.id_comp _).trans (StructuredArrow.w f).symm

/-- The morphism of an edge of a chain is the morphism of the chain. -/
theorem homEquiv_eq_map {n : ℕ} (c : ComposableArrows K n) {i i' : Fin (n + 1)} (h : i ≤ i')
    {y y' : (nerve K) _⦋0⦌} (e : Edge y y') (hy : nerveEquiv y = c.obj i)
    (hy' : nerveEquiv y' = c.obj i')
    (he : e.edge = (nerve K).map (SimplexCategory.mkOfLe i i' h).op c) :
    nerve.homEquiv e ≫ eqToHom hy' = eqToHom hy ≫ c.map (homOfLE h) := by
  obtain ⟨f, hf₁, hf₂⟩ := e
  subst he
  obtain rfl : y = (nerve K).δ 1 _ := hf₁.symm
  obtain rfl : y' = (nerve K).δ 0 _ := hf₂.symm
  erw [nerve.homEquiv_apply]
  simp only [Category.assoc, eqToHom_trans]
  refine Eq.trans ?_ (congrArg (eqToHom _ ≫ ·) (Category.comp_id _))
  rfl

/-- A map to the nerve of `K` with a homotopy from the constant map at `x` to its image in `K₀`
lifts to the nerve of the arrows from `x`. -/
theorem exists_lift_structuredArrow (x : K₀) (π : K ⥤ K₀) {X : SSet.{max u v}}
    (b : X ⟶ nerve K) (G : X ⊗ Δ[1] ⟶ nerve K₀) (h₀ : ι₀ ≫ G = SSet.const (nerveEquiv.symm x))
    (h₁ : ι₁ ≫ G = b ≫ nerveMap π) :
    ∃ j : X ⟶ nerve (StructuredArrow x π), j ≫ nerveMap (StructuredArrow.proj x π) = b ∧
      (j ▷ Δ[1]) ≫ nerveHomotopy (structuredArrowHom x π) = G := by
  let a : ∀ y : X _⦋0⦌, x ⟶ π.obj (nerveEquiv (b.app _ y)) :=
    fun y => nerve.homEquiv (componentEdge G h₀ h₁ y)
  have ha : ∀ {y y' : X _⦋0⦌} (e : Edge y y'),
      a y ≫ π.map (nerve.homEquiv (e.map b)) = a y' := fun {y y'} e => by
    have key := homEquiv_map_comp_componentEdge G h₀ h₁ e
    have hc : nerve.homEquiv (e.map (SSet.const (nerveEquiv.symm x) : X ⟶ nerve K₀)) = 𝟙 x := by
      refine Eq.trans (congrArg nerve.homEquiv (Edge.ext ?_)) (nerve.homEquiv_id _)
      exact (const_app_one (A := X) (K := nerve K₀) (nerveEquiv.symm x) _).trans
        (Edge.id_edge _).symm
    exact ((congrArg (_ ≫ ·) (homEquiv_map_comp_nerveMap b π e)).symm.trans
      (key.symm.trans ((congrArg (· ≫ _) hc).trans (Category.id_comp _))))
  let vtx : ∀ {n : ℕ}, X _⦋n⦌ → Fin (n + 1) → X _⦋0⦌ := fun z i =>
    X.map (SimplexCategory.const ⦋0⦌ _ i).op z
  let edg : ∀ {n : ℕ} (z : X _⦋n⦌) {i i' : Fin (n + 1)} (_ : i ≤ i'),
      Edge (vtx z i) (vtx z i') := fun {n} z {i i'} h =>
    Edge.mk (X.map (SimplexCategory.mkOfLe i i' h).op z)
      (((Functor.map_comp_apply X _ _ z).symm.trans
        (congrArg (fun θ : ⦋0⦌ ⟶ ⦋n⦌ => X.map θ.op z) (SimplexCategory.Hom.ext _ _
          (OrderHom.ext _ _ (funext fun l => by fin_cases l; rfl))))))
      (((Functor.map_comp_apply X _ _ z).symm.trans
        (congrArg (fun θ : ⦋0⦌ ⟶ ⦋n⦌ => X.map θ.op z) (SimplexCategory.Hom.ext _ _
          (OrderHom.ext _ _ (funext fun l => by fin_cases l; rfl))))))
  let c : ∀ {n : ℕ}, X _⦋n⦌ → ComposableArrows K n := fun z => b.app _ z
  have hobj : ∀ {n : ℕ} (z : X _⦋n⦌) (i : Fin (n + 1)),
      nerveEquiv (b.app _ (vtx z i)) = (c z).obj i := fun {n} z i =>
    (congrArg (fun w : (nerve K) _⦋0⦌ => nerveEquiv w)
      (NatTrans.naturality_apply b (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op z)).trans rfl
  let arr : ∀ {n : ℕ} (z : X _⦋n⦌) (i : Fin (n + 1)), x ⟶ π.obj ((c z).obj i) :=
    fun z i => a (vtx z i) ≫ π.map (eqToHom (hobj z i))
  have harr : ∀ {n : ℕ} (z : X _⦋n⦌) {i i' : Fin (n + 1)} (f : i ⟶ i'),
      arr z i ≫ π.map ((c z).map f) = arr z i' := fun {n} z {i i'} f => by
    have h := leOfHom f
    obtain rfl : f = homOfLE h := Subsingleton.elim _ _
    have hz := homEquiv_eq_map (c z) h ((edg z h).map b) (hobj z i) (hobj z i')
      (NatTrans.naturality_apply b _ z)
    calc (a (vtx z i) ≫ π.map (eqToHom (hobj z i))) ≫ π.map ((c z).map (homOfLE h))
        = a (vtx z i) ≫ π.map (nerve.homEquiv ((edg z h).map b) ≫ eqToHom (hobj z i')) := by
          rw [hz, Category.assoc, π.map_comp]
      _ = (a (vtx z i) ≫ π.map (nerve.homEquiv ((edg z h).map b))) ≫
            π.map (eqToHom (hobj z i')) := by rw [π.map_comp, Category.assoc]
      _ = arr z i' := by rw [ha (edg z h)]
  let chain : ∀ {n : ℕ}, X _⦋n⦌ → ComposableArrows (StructuredArrow x π) n := fun {n} z =>
    { obj := fun i => StructuredArrow.mk (arr z i)
      map := fun {i i'} f => StructuredArrow.homMk ((c z).map f) (harr z f)
      map_id := fun i => StructuredArrow.ext _ _ ((c z).map_id i)
      map_comp := fun f g => StructuredArrow.ext _ _ ((c z).map_comp f g) }
  have hnat : ∀ {n m : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) (z : X _⦋n⦌) (i : Fin (m + 1))
      (e : (c (X.map θ.op z)).obj i = (c z).obj (θ.toOrderHom i)),
      arr (X.map θ.op z) i ≫ eqToHom (congrArg π.obj e) = arr z (θ.toOrderHom i) := by
    intro n m θ z i e
    have e' : vtx (X.map θ.op z) i = vtx z (θ.toOrderHom i) :=
      (Functor.map_comp_apply X _ _ z).symm.trans
        (congrArg (fun τ : ⦋0⦌ ⟶ ⦋n⦌ => X.map τ.op z) (SimplexCategory.const_comp _ _ _))
    have key : ∀ (y y' : X _⦋0⦌) (_ : y = y') (K₁ : K) (p : nerveEquiv (b.app _ y) = K₁)
        (q : nerveEquiv (b.app _ y') = K₁),
        a y ≫ π.map (eqToHom p) = a y' ≫ π.map (eqToHom q) := by
      rintro y _ rfl K₁ p q
      rfl
    refine Eq.trans ?_ (key _ _ e' _ ((hobj _ i).trans e) (hobj z _))
    change (a _ ≫ π.map (eqToHom (hobj _ i))) ≫ eqToHom (congrArg π.obj e) = _
    rw [← eqToHom_map π e, Category.assoc, ← π.map_comp, eqToHom_trans]
  have hJ : ∀ ⦃Δ Δ' : SimplexCategoryᵒᵖ⦄ (θ : Δ ⟶ Δ'), X.map θ ≫ ↾(fun z => chain z) =
      (↾(fun z => chain z)) ≫ (nerve (StructuredArrow x π)).map θ := by
    intro Δ Δ' θ
    induction Δ using Opposite.rec with | _ Δ => ?_
    induction Δ' using Opposite.rec with | _ Δ' => ?_
    induction Δ using SimplexCategory.rec with | _ n => ?_
    induction Δ' using SimplexCategory.rec with | _ m => ?_
    obtain ⟨θ, rfl⟩ : ∃ τ, θ = Quiver.Hom.op τ := ⟨θ.unop, rfl⟩
    refine ConcreteCategory.hom_ext _ _ fun z => ?_
    change chain (X.map θ.op z) = (nerve (StructuredArrow x π)).map θ.op (chain z)
    have hbz : c (X.map θ.op z) = (nerve K).map θ.op (c z) :=
      NatTrans.naturality_apply b _ z
    have ho : ∀ i, (c (X.map θ.op z)).obj i = (c z).obj (θ.toOrderHom i) := fun i =>
      congrArg (fun w : ComposableArrows K m => w.obj i) hbz
    have key : ∀ (y y' : K) (f : x ⟶ π.obj y) (g : x ⟶ π.obj y') (e : y = y'),
        f ≫ eqToHom (congrArg π.obj e) = g →
        (StructuredArrow.mk f : StructuredArrow x π) = StructuredArrow.mk g := by
      rintro y _ f g rfl h
      rw [← h, eqToHom_refl, Category.comp_id]
    refine CategoryTheory.Functor.ext (fun i => key _ _ _ _ (ho i) (hnat θ z i (ho i)))
      fun i i' f => StructuredArrow.ext _ _ ?_
    refine (Functor.congr_hom hbz f).trans ?_
    simp only [StructuredArrow.comp_right]
    erw [StructuredArrow.eqToHom_right, StructuredArrow.eqToHom_right]
    rfl
  refine ⟨{ app := fun Δ => ↾fun z => chain z, naturality := hJ }, ?_, ?_⟩
  · refine NatTrans.ext (funext fun Δ => ConcreteCategory.hom_ext _ _ fun z => ?_)
    induction Δ using Opposite.rec with | _ Δ => ?_
    induction Δ using SimplexCategory.rec with | _ n => ?_
    exact CategoryTheory.Functor.ext (fun _ => rfl) fun i i' f =>
      (Category.id_comp _).symm.trans (congrArg (_ ≫ ·) (Category.comp_id _).symm)
  · refine cylinder_hom_ext ?_ ?_ fun y => ?_
    · rw [ι₀_comp_assoc, ι₀_nerveHomotopy, h₀, nerveMap_const]
      rfl
    · rw [ι₁_comp_assoc, ι₁_nerveHomotopy, h₁]
      refine NatTrans.ext (funext fun Δ => ConcreteCategory.hom_ext _ _ fun z => ?_)
      induction Δ using Opposite.rec with | _ Δ => ?_
      induction Δ using SimplexCategory.rec with | _ n => ?_
      exact CategoryTheory.Functor.ext (fun _ => rfl) fun i i' f =>
        (Category.id_comp _).symm.trans (congrArg (_ ≫ ·) (Category.comp_id _).symm)
    · have hy : vtx y 0 = y :=
        (congrArg (fun τ : ⦋0⦌ ⟶ ⦋0⦌ => X.map τ.op y) (Subsingleton.elim _ (𝟙 _))).trans
          (Functor.map_id_apply X _ y)
      have hj : chain y = nerveEquiv.symm (StructuredArrow.mk (arr y 0)) :=
        ComposableArrows.ext₀ rfl
      have h1 := (component_eq_app_σ (nerveHomotopy (structuredArrowHom x π))
        (nerveEquiv.symm (StructuredArrow.mk (arr y 0)))).symm.trans
        (component_nerveHomotopy (structuredArrowHom x π) (StructuredArrow.mk (arr y 0)))
      rw [← hj] at h1
      refine Eq.trans ?_ (h1.trans ?_)
      · exact congrArg (fun w => (nerveHomotopy (structuredArrowHom x π)).app _ w)
          (Prod.ext (σ_naturality_apply
            ({ app := fun Δ => ↾fun z => chain z, naturality := hJ } :
              X ⟶ nerve (StructuredArrow x π)) 0 y) rfl)
      · refine Eq.trans ?_ ((nerve.mk₁_homEquiv_apply (componentEdge G h₀ h₁ y)).trans
          (ComposableArrows.mk₁_hom _))
        have key : ∀ (y' : X _⦋0⦌) (_ : y' = y) (K₁ : K) (p : nerveEquiv (b.app _ y') = K₁),
            ComposableArrows.mk₁ (a y' ≫ π.map (eqToHom p)) = ComposableArrows.mk₁ (a y) := by
          rintro _ rfl K₁ rfl
          rw [eqToHom_refl, π.map_id, Category.comp_id]
        exact key _ hy _ (hobj y 0)

/-- The chains in a full subcategory are those all whose objects are in it. -/
theorem mem_range_nerveMap_ι {C : Type max u v} [Category.{v} C] (P : ObjectProperty C)
    {Δ : SimplexCategoryᵒᵖ} (c : (nerve C).obj Δ) :
    c ∈ (Subcomplex.range (nerveMap P.ι)).obj Δ ↔ ∀ i, P (c.obj i) := by
  constructor
  · rintro ⟨d, rfl⟩ i
    exact (d.obj i).property
  · intro h
    exact ⟨P.lift c h, rfl⟩

/-- The nerve of the inclusion of a full subcategory is a monomorphism. -/
theorem mono_nerveMap_ι {C : Type max u v} [Category.{v} C] (P : ObjectProperty C) :
    Mono (nerveMap P.ι) := by
  have : ∀ Δ, Mono ((nerveMap P.ι).app Δ) := fun Δ => (mono_iff_injective _).2 fun a b h =>
    CategoryTheory.Functor.ext (fun i => ObjectProperty.FullSubcategory.ext
      (congrArg (fun F : ComposableArrows C Δ.unop.len => F.obj i) h)) fun i j f =>
      P.ι.map_injective ((Functor.congr_hom h f).trans (by
        rw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
        rfl))
  exact NatTrans.mono_of_mono_app _

/-- Locality along the nerve of a full subcategory is stable extension from its chains. -/
theorem isLocalAlong_nerveMap_ι_iff {C : Type max u v} [Category.{v} C] (P : ObjectProperty C)
    {B : SSet.{max u v}} (w : nerve C ⟶ B) {W : Over B} (hW : leftFibrations W.hom) :
    IsLocalAlong (Over.homMk (nerveMap P.ι) rfl : Over.mk (nerveMap P.ι ≫ w) ⟶ Over.mk w) W ↔
      MarkedPair.Extends W.hom w (Subcomplex.range (nerveMap P.ι)) ⊤ := by
  rw [MarkedPair.extends_iff_isStablyExtendable, ← isLocalAlong_iff_isStablyExtendable w _ hW]
  have := mono_nerveMap_ι P
  let e : (Over.mk (nerveMap P.ι ≫ w) : Over B) ⟶
      Over.mk ((Subcomplex.range (nerveMap P.ι)).ι ≫ w) :=
    Over.homMk (Subcomplex.toRange (nerveMap P.ι))
      (Subcomplex.toRange_ι_assoc (nerveMap P.ι) w)
  have : IsIso ((Over.forget B).map e) :=
    inferInstanceAs (IsIso (Subcomplex.toRange (nerveMap P.ι)))
  have : IsIso e := isIso_of_reflects_iso e (Over.forget B)
  have he := isLocalAlong_of_isIso hW e
  have hee : e ≫ (Over.homMk (Subcomplex.range (nerveMap P.ι)).ι rfl :
      Over.mk ((Subcomplex.range (nerveMap P.ι)).ι ≫ w) ⟶ Over.mk w) =
        Over.homMk (nerveMap P.ι) rfl :=
    Over.OverMorphism.ext (Subcomplex.toRange_ι _)
  rw [← hee]
  exact ⟨fun h => IsLocalAlong.of_comp_left he h, fun h => he.comp h⟩

/-- **Extension from structured arrows**: coCartesian sections extend from a full subcategory if,
for every object `x`, they extend from the arrows out of `x` into it. -/
theorem MarkedPair.Extends.of_forall_structuredArrow (π : K ⥤ K₀) (P : ObjectProperty K)
    {X B : SSet.{max u v}} [Quasicategory B] {p : X ⟶ B} (hp : IsCoCartesianFibration p)
    (w : nerve K ⟶ B)
    (h : ∀ x : K₀, MarkedPair.Extends p (nerveMap (StructuredArrow.proj x π) ≫ w)
      (Subcomplex.range (nerveMap (P.inverseImage (StructuredArrow.proj x π)).ι)) ⊤) :
    MarkedPair.Extends p w (Subcomplex.range (nerveMap P.ι)) ⊤ := by
  refine MarkedPair.Extends.of_forall_under hp (nerveMap π) _ fun x₀ => ?_
  obtain ⟨x, rfl⟩ := nerveEquiv.symm.surjective x₀
  let S := MarkedPair.simplexPart (MarkedPair.arrowFamily.start (nerveMap π)) (nerveEquiv.symm x)
  let f : (S : SSet.{max u v}) ⟶ _ :=
    MarkedPair.simplexPartFst (MarkedPair.arrowFamily.start (nerveMap π)) (nerveEquiv.symm x)
  let G : (S : SSet.{max u v}) ⊗ Δ[1] ⟶ nerve K₀ :=
    lift (snd _ _) (fst _ _) ≫ Δ[1] ◁ f ≫ MarkedPair.arrowFamily.arrow (nerveMap π)
  have h₀ : ι₀ ≫ G = SSet.const (nerveEquiv.symm x) := by
    rw [← MarkedPair.simplexPartFst_comp (MarkedPair.arrowFamily.start (nerveMap π))
      (nerveEquiv.symm x)]
    rfl
  have h₁ : ι₁ ≫ G = (f ≫ MarkedPair.arrowFamily.endObject (nerveMap π)) ≫ nerveMap π := by
    rw [Category.assoc, ← MarkedPair.arrowFamily.arrow_one]
    rfl
  obtain ⟨j, hj, hjG⟩ := exists_lift_structuredArrow x π _ G h₀ h₁
  obtain ⟨a, hae, haa, has⟩ := MarkedPair.arrowFamily.exists_lift (nerveMap π)
    (lift (snd _ _) (fst _ _) ≫ nerveHomotopy (structuredArrowHom x π))
    (nerveMap (StructuredArrow.proj x π))
    (Eq.trans (ι₁_nerveHomotopy (structuredArrowHom x π)) rfl)
  have hstart : a ≫ MarkedPair.arrowFamily.start (nerveMap π) = SSet.const (nerveEquiv.symm x) :=
    has.trans ((ι₀_nerveHomotopy (structuredArrowHom x π)).trans (nerveMap_const x))
  obtain ⟨q, hq⟩ := MarkedPair.exists_lift_simplexPart a hstart
  have hjq : j ≫ q = 𝟙 _ := by
    refine MarkedPair.simplexPart_vertex_hom_ext ?_
    rw [Category.assoc, hq, Category.id_comp]
    have : IsIso (lift (snd (S : SSet.{max u v}) Δ[1]) (fst _ _)) :=
      ⟨lift (snd _ _) (fst _ _), by ext Δ z <;> rfl, by ext Δ z <;> rfl⟩
    refine MarkedPair.arrowFamily.hom_ext ?_ ?_
    · rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, haa,
        ← cancel_epi (lift (snd (S : SSet.{max u v}) Δ[1]) (fst _ _))]
      exact hjG
    · rw [Category.assoc, hae]
      exact hj
  refine MarkedPair.Extends.of_retract j q hjq ?_
  have hx := h x
  have hqe : q ≫ f ≫ MarkedPair.arrowFamily.endObject (nerveMap π) =
      nerveMap (StructuredArrow.proj x π) := by
    rw [← Category.assoc, hq, hae]
  have hA : Subcomplex.range (nerveMap (P.inverseImage (StructuredArrow.proj x π)).ι) =
      (Subcomplex.range (nerveMap P.ι)).preimage (nerveMap (StructuredArrow.proj x π)) := by
    ext Δ n
    exact (mem_range_nerveMap_ι _ n).trans
      (mem_range_nerveMap_ι P ((nerveMap (StructuredArrow.proj x π)).app Δ n)).symm
  rw [hA, ← hqe, Category.assoc, Category.assoc] at hx
  exact hx

/-- **Descent from structured arrows**: locality along a full subcategory can be checked on the
arrows out of each object. -/
theorem isLocalAlong_nerveMap_ι_of_forall_structuredArrow (π : K ⥤ K₀) (P : ObjectProperty K)
    {B : SSet.{max u v}} [Quasicategory B] (w : nerve K ⟶ B) {W : Over B}
    (hW : leftFibrations W.hom)
    (h : ∀ x : K₀, IsLocalAlong
      (Over.homMk (nerveMap (P.inverseImage (StructuredArrow.proj x π)).ι) rfl :
        Over.mk (nerveMap (P.inverseImage (StructuredArrow.proj x π)).ι ≫
          nerveMap (StructuredArrow.proj x π) ≫ w) ⟶
            Over.mk (nerveMap (StructuredArrow.proj x π) ≫ w)) W) :
    IsLocalAlong (Over.homMk (nerveMap P.ι) rfl : Over.mk (nerveMap P.ι ≫ w) ⟶ Over.mk w) W := by
  rw [isLocalAlong_nerveMap_ι_iff P w hW]
  exact .of_forall_structuredArrow π P hW.isCoCartesianFibration w fun x =>
    (isLocalAlong_nerveMap_ι_iff _ _ hW).1 (h x)

end InfinityCat
