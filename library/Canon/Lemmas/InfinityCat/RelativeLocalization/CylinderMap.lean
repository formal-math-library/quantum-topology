import Canon.Lemmas.InfinityCat.RelativeLocalization.Lifting
import Canon.Lemmas.InfinityCat.RelativeLocalization.MappingCylinder

/-!
# Maps of cylinders with the lifting property

A monomorphism `i : F ⟶ G` that carries a simplicial subset `A` of `F` into one `A'` of `G` gives
a map of their cylinders.  It has the lifting property of localizations as soon as `i` and its
restriction `A ⟶ A'` have it, both being surjective on vertices: on the mapping cylinders this is
a gluing, and the mapping cylinders are inner anodyne in the cylinders.

## Main results

* `InfinityCat.RelativeLocalization.liftsInverting_cylinderMap`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite
  SSet

namespace InfinityCat.RelativeLocalization

open LocalizationExistence

variable {F G : SSet.{u}} (i : F ⟶ G) {A : F.Subcomplex} {A' : G.Subcomplex}
  (hle : A ≤ A'.preimage i)

/-- The restriction of a map to simplicial subsets. -/
def restrictMap : (A : SSet.{u}) ⟶ (A' : SSet.{u}) :=
  Subcomplex.lift (A.ι ≫ i) (by rintro m _ ⟨x, rfl⟩; exact hle m x.2)

/-- The map of cylinders. -/
def cylinderMap : (cylinder A : SSet.{u}) ⟶ (cylinder A' : SSet.{u}) :=
  Subcomplex.lift ((cylinder A).ι ≫ (i ▷ Δ[1])) (by
    rintro m _ ⟨x, rfl⟩ l θ hθ
    change G.map θ (i.app m x.1.1) ∈ A'.obj l
    rw [← NatTrans.naturality_apply]
    exact hle l (x.2 θ hθ))

instance mono_cylinderMap [Mono i] : Mono (cylinderMap i hle) := by
  rw [NatTrans.mono_iff_mono_app]
  intro m
  rw [mono_iff_injective]
  intro x y h
  have h' : ((i.app m x.1.1, x.1.2) : (G ⊗ Δ[1] : SSet.{u}).obj m) = (i.app m y.1.1, y.1.2) :=
    congrArg Subtype.val h
  exact Subtype.ext (Prod.ext (injective_of_mono (i.app m) (congrArg Prod.fst h'))
    (congrArg Prod.snd h' :))

/-- The map of mapping cylinders. -/
def baseMap : (cylinderBase A : SSet.{u}) ⟶ (cylinderBase A' : SSet.{u}) :=
  Subcomplex.lift ((cylinderBase A).ι ≫ (i ▷ Δ[1])) (by
    rintro m _ ⟨x, rfl⟩
    exact x.2.imp (fun h => hle m h) fun h => h)

/-- Two simplices of `Δ[1]` over `1` are equal. -/
theorem eq_of_forall_eq_one {m : SimplexCategoryᵒᵖ} {t t' : (Δ[1] : SSet.{u}).obj m}
    (h : ∀ l, stdSimplex.asOrderHom t l = 1) (h' : ∀ l, stdSimplex.asOrderHom t' l = 1) :
    t = t' :=
  stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
    (funext fun l => (h l).trans (h' l).symm)))

/-- The side over `1` of the mapping cylinder. -/
def topSide : F ⟶ (cylinderBase A : SSet.{u}) :=
  Subcomplex.lift (lift (𝟙 F) (SSet.const (stdSimplex.obj₀Equiv.symm 1)))
    (by rintro m _ ⟨x, rfl⟩; exact Or.inr fun l => rfl)

/-- The prism in the mapping cylinder. -/
def prism : (A : SSet.{u}) ⊗ Δ[1] ⟶ (cylinderBase A : SSet.{u}) :=
  Subcomplex.lift (A.ι ▷ Δ[1]) (by rintro m _ ⟨x, rfl⟩; exact Or.inl x.1.2)

variable {SA : (A : SSet.{u}) _⦋1⦌ → Prop} {SF : F _⦋1⦌ → Prop}
  {T : (cylinderBase A : SSet.{u}) _⦋1⦌ → Prop}

/-- The map of mapping cylinders has the lifting property. -/
theorem liftsInverting_baseMap (hA : LiftsInverting SA (restrictMap i hle))
    (hi : LiftsInverting SF i)
    (hTA : ∀ e v, SA e → T (prism.app _ ((lift (𝟙 (A : SSet.{u})) (SSet.const v)).app _ e)))
    (hTF : ∀ e, SF e → T ((topSide (A := A)).app _ e)) :
    LiftsInverting T (baseMap i hle) := by
  refine liftsInverting_of_uncurried fun E _ n U V hUV hV => ?_
  obtain ⟨W₁, hW₁U, hW₁V⟩ := hi.exists_extension ∂Δ[n] ((topSide (A := A') ▷ _) ≫ U)
    ((topSide (A := A) ▷ _) ≫ V) (by
      ext m ⟨x, d⟩
      exact congrArg (fun φ => φ.app m ((topSide (A := A)).app m x, d)) hUV)
    fun k e he => hV k _ (hTF e he)
  let B : (Δ[1] ⊗ Δ[n] : SSet.{u}).Subcomplex :=
    { obj := fun m => {x | (∀ l, stdSimplex.asOrderHom x.1 l = 1) ∨
        x.2 ∈ (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).obj m}
      map := fun θ x hx => hx.imp (fun h _ => h _) fun h => (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).map θ h }
  let B₁ : ((A' : SSet.{u}) ⊗ (Δ[1] ⊗ Δ[n])).Subcomplex :=
    { obj := fun m => {x | ∀ l, stdSimplex.asOrderHom x.2.1 l = 1}
      map := fun θ x hx l => hx _ }
  let B₂ : ((A' : SSet.{u}) ⊗ (Δ[1] ⊗ Δ[n])).Subcomplex :=
    Subcomplex.preimage ∂Δ[n] (snd _ _ ≫ snd _ _)
  let u₁ : (B₁ : SSet.{u}) ⟶ E :=
    lift (B₁.ι ≫ fst _ _ ≫ A'.ι) (B₁.ι ≫ snd _ _ ≫ snd _ _) ≫ W₁
  let u₂ : (B₂ : SSet.{u}) ⟶ E :=
    lift (lift (B₂.ι ≫ fst _ _) (B₂.ι ≫ snd _ _ ≫ fst _ _) ≫ prism)
      (Subcomplex.lift (B₂.ι ≫ snd _ _ ≫ snd _ _) (by rintro m _ ⟨x, rfl⟩; exact x.2)) ≫ U
  obtain ⟨u, hu₁, hu₂⟩ := exists_glue B₁ B₂
    (Subcomplex.preimage B (snd (A' : SSet.{u}) _)) (fun m x hx => hx) u₁ u₂ fun m x h₁ h₂ => by
      refine ((congrArg (fun φ => φ.app m (x.1.1, ⟨x.2.2, h₂⟩)) hW₁U)).trans ?_
      exact congrArg (fun y => U.app m (y, ⟨x.2.2, h₂⟩))
        (Subtype.ext (Prod.ext rfl (eq_of_forall_eq_one (fun _ => rfl) h₁)))
  obtain ⟨W₂, hW₂U, hW₂V⟩ := hA.exists_extension B
    (Subcomplex.lift ((A' : SSet.{u}) ◁ B.ι) (by rintro m _ ⟨x, rfl⟩; exact x.2.2) ≫ u)
    ((α_ _ _ _).inv ≫ (prism ▷ _) ≫ V) (by
      ext m ⟨a, ⟨⟨t, d⟩, hb⟩⟩
      rcases hb with hb | hb
      · refine (hu₁ m ((restrictMap i hle).app m a, (t, d)) (Or.inl hb) hb).trans
          ((congrArg (fun φ => φ.app m (a.1, d)) hW₁V).trans ?_)
        exact congrArg (fun y => V.app m (y, d))
          (Subtype.ext (Prod.ext rfl (eq_of_forall_eq_one (fun _ => rfl) hb)))
      · exact (hu₂ m ((restrictMap i hle).app m a, (t, d)) (Or.inr hb) hb).trans
          (congrArg (fun φ => φ.app m (prism.app m (a, t), ⟨d, hb⟩)) hUV))
    fun k e he => hV k.2 _ (hTA e k.1 he)
  let P₁ : ((cylinderBase A' : SSet.{u}) ⊗ Δ[n]).Subcomplex :=
    { obj := fun m => {x | x.1.1.1 ∈ A'.obj m}
      map := fun θ x hx => A'.map θ hx }
  let P₂ : ((cylinderBase A' : SSet.{u}) ⊗ Δ[n]).Subcomplex :=
    { obj := fun m => {x | ∀ l, stdSimplex.asOrderHom x.1.1.2 l = 1}
      map := fun θ x hx l => hx _ }
  obtain ⟨W, hW₁, hW₂⟩ := exists_glue P₁ P₂ ⊤ (fun m x _ => x.1.2)
    (lift (Subcomplex.lift (P₁.ι ≫ fst _ _ ≫ (cylinderBase A').ι ≫ fst _ _)
        (by rintro m _ ⟨x, rfl⟩; exact x.2))
      (lift (P₁.ι ≫ fst _ _ ≫ (cylinderBase A').ι ≫ snd _ _) (P₁.ι ≫ snd _ _)) ≫ W₂)
    (lift (P₂.ι ≫ fst _ _ ≫ (cylinderBase A').ι ≫ fst _ _) (P₂.ι ≫ snd _ _) ≫ W₁)
    fun m x h₁ h₂ => by
      refine (congrArg (fun φ => φ.app m (⟨x.1.1.1, h₁⟩, ⟨(x.1.1.2, x.2), Or.inl h₂⟩))
        hW₂U).trans ?_
      exact hu₁ m (⟨x.1.1.1, h₁⟩, (x.1.1.2, x.2)) (Or.inl h₂) h₂
  refine ⟨(Subcomplex.topIso _).inv ≫ W, ?_, ?_⟩
  · ext m ⟨x, d⟩
    rcases x.2 with h | h
    · refine (hW₁ m (x, d.1) trivial h).trans
        ((congrArg (fun φ => φ.app m (⟨x.1.1, h⟩, ⟨(x.1.2, d.1), Or.inr d.2⟩)) hW₂U).trans ?_)
      exact hu₂ m (⟨x.1.1, h⟩, (x.1.2, d.1)) (Or.inr d.2) d.2
    · refine (hW₂ m (x, d.1) trivial h).trans
        ((congrArg (fun φ => φ.app m (x.1.1, d)) hW₁U).trans ?_)
      exact congrArg (fun y => U.app m (y, d))
        (Subtype.ext (Prod.ext rfl (eq_of_forall_eq_one (fun _ => rfl) h)))
  · ext m ⟨x, d⟩
    rcases x.2 with h | h
    · exact (hW₁ m ((baseMap i hle).app m x, d) trivial (hle m h)).trans
        (congrArg (fun φ => φ.app m (⟨x.1.1, h⟩, (x.1.2, d))) hW₂V)
    · refine (hW₂ m ((baseMap i hle).app m x, d) trivial h).trans
        ((congrArg (fun φ => φ.app m (x.1.1, d)) hW₁V).trans ?_)
      exact congrArg (fun y => V.app m (y, d))
        (Subtype.ext (Prod.ext rfl (eq_of_forall_eq_one (fun _ => rfl) h)))

/-- The map of cylinders has the lifting property for every class that contains the edges of `A`
along the prism and the edges of `F` over `1`. -/
theorem liftsInverting_cylinderMap [Mono i] (hA : LiftsInverting SA (restrictMap i hle))
    (hi : LiftsInverting SF i) {S : (cylinder A : SSet.{u}) _⦋1⦌ → Prop}
    (hSA : ∀ e v, SA e → S ((Subcomplex.homOfLE (cylinderBase_le A)).app _
      (prism.app _ ((lift (𝟙 (A : SSet.{u})) (SSet.const v)).app _ e))))
    (hSF : ∀ e, SF e → S ((Subcomplex.homOfLE (cylinderBase_le A)).app _
      ((topSide (A := A)).app _ e)))
    (hAv : Function.Surjective ((restrictMap i hle).app (op ⦋0⦌)))
    (hiv : Function.Surjective (i.app (op ⦋0⦌))) :
    LiftsInverting S (cylinderMap i hle) := by
  let S₀ : (cylinderBase A : SSet.{u}) _⦋1⦌ → Prop := fun e =>
    S ((Subcomplex.homOfLE (cylinderBase_le A)).app _ e)
  refine LiftsInverting.cancel_left (S := S₀) (f := Subcomplex.homOfLE (cylinderBase_le A))
    (liftsInverting_of_innerAnodyne _ _ (innerAnodyneExtensions_cylinderBase A)) ?_
    (fun E _ G hG e he => hG _ he) ?_ ?_
  · have h := (liftsInverting_baseMap i hle hA hi (T := S₀) hSA hSF).comp
      (liftsInverting_of_innerAnodyne (fun _ => False) _
        (innerAnodyneExtensions_cylinderBase A')) fun _ _ _ _ _ h => h.elim
    exact h
  · intro x
    refine ⟨⟨x.1, ?_⟩, Subtype.ext rfl⟩
    rcases Fin.eq_zero_or_eq_succ (stdSimplex.asOrderHom x.1.2 0) with h | ⟨j, h⟩
    · left
      have := x.2 (𝟙 _) fun l => by
        rw [CategoryTheory.Functor.map_id_apply, Subsingleton.elim (α := Fin 1) l 0]
        exact h
      rwa [CategoryTheory.Functor.map_id_apply] at this
    · right
      intro l
      rw [Subsingleton.elim (α := Fin 1) l 0, h, Subsingleton.elim j 0]
      rfl
  · intro y
    rcases Fin.eq_zero_or_eq_succ (stdSimplex.asOrderHom y.1.2 0) with h | ⟨j, h⟩
    · have hy : y.1.1 ∈ A'.obj (op ⦋0⦌) := by
        have := y.2 (𝟙 _) fun l => by
          rw [CategoryTheory.Functor.map_id_apply, Subsingleton.elim (α := Fin 1) l 0]
          exact h
        rwa [CategoryTheory.Functor.map_id_apply] at this
      obtain ⟨a, ha⟩ := hAv ⟨y.1.1, hy⟩
      exact ⟨(Subcomplex.homOfLE (cylinderBase_le A)).app _ (prism.app _ (a, y.1.2)),
        Subtype.ext (Prod.ext (congrArg Subtype.val ha :) rfl)⟩
    · obtain ⟨a, ha⟩ := hiv y.1.1
      refine ⟨(Subcomplex.homOfLE (cylinderBase_le A)).app _ ((topSide (A := A)).app _ a),
        Subtype.ext (Prod.ext ha (eq_of_forall_eq_one (fun _ => rfl) fun l => ?_))⟩
      rw [Subsingleton.elim (α := Fin 1) l 0, h, Subsingleton.elim j 0]
      rfl

end InfinityCat.RelativeLocalization
