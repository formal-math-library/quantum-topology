import Canon.Lemmas.InfinityCat.LocalizationExistence
import Canon.Lemmas.TangleGeneral.Fibration.Cofree
import Mathlib.CategoryTheory.Adhesive.Basic
import Mathlib.CategoryTheory.SmallObject.Basic

/-!
# Functorial localizations

For a diagram of simplicial sets with classes of edges that the transition maps preserve, the
localizations can be chosen as one diagram, the maps into it being monomorphisms that are
surjective on vertices: the squares of the construction are glued in all values at once, and the
inner horns are added by the functorial factorisation of the small object argument.

## Main results

* `InfinityCat.RelativeLocalization.exists_functorialLocalization`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite SSet

namespace InfinityCat.RelativeLocalization

open LocalizationExistence

variable {I : Type u} [SmallCategory I] {F : I ⥤ SSet.{u}}

/-- The simplices with all vertices in a set. -/
def verticesIn {Y : SSet.{u}} (S : Set (Y _⦋0⦌)) : Y.Subcomplex where
  obj m := {y | ∀ l, Y.map (SimplexCategory.const ⦋0⦌ m.unop l).op y ∈ S}
  map {m m'} θ y hy l := by
    change Y.map _ (Y.map θ y) ∈ _
    rw [← Functor.map_comp_apply, ← Quiver.Hom.op_unop θ, ← op_comp,
      SimplexCategory.const_comp]
    exact hy _

theorem mem_verticesIn_zero {Y : SSet.{u}} {S : Set (Y _⦋0⦌)} (y : Y _⦋0⦌) :
    y ∈ (verticesIn S).obj (op ⦋0⦌) ↔ y ∈ S := by
  have e : ∀ l, SimplexCategory.const ⦋0⦌ ⦋0⦌ l = 𝟙 ⦋0⦌ := fun l => Subsingleton.elim _ _
  refine ⟨fun h => ?_, fun h l => ?_⟩
  · have h0 := h 0
    change Y.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op y ∈ S at h0
    rwa [e, op_id, CategoryTheory.Functor.map_id_apply] at h0
  · change Y.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ l).op y ∈ S
    rwa [e, op_id, CategoryTheory.Functor.map_id_apply]

/-- The simplices with all vertices in a set form an inner fibration over the whole, as inner
horns contain all vertices. -/
theorem innerFibrations_verticesIn {Z : SSet.{u}} (S : Set (Z _⦋0⦌)) :
    innerFibrations (verticesIn S).ι := by
  rintro A B g hg
  simp only [innerHornInclusions_eq_iSup, MorphismProperty.iSup_iff] at hg
  obtain ⟨n, ⟨⟨i, h₀, hn⟩⟩⟩ := hg
  refine ⟨fun {a v} sq => ?_⟩
  have hv : ∀ (m : SimplexCategoryᵒᵖ) (x : (Δ[n + 2] : SSet.{u}).obj m),
      v.app m x ∈ (verticesIn S).obj m := by
    intro m x l
    rw [← NatTrans.naturality_apply v]
    have hmem : (Δ[n + 2] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ m.unop l).op x ∈
        (Λ[n + 2, i] : (Δ[n + 2] : SSet.{u}).Subcomplex).obj (op ⦋0⦌) := by
      rw [horn_obj_eq_univ i 0 (by omega)]
      exact Set.mem_univ _
    have e := ConcreteCategory.congr_hom (NatTrans.congr_app sq.w (op ⦋0⦌)) ⟨_, hmem⟩
    exact e ▸ (mem_verticesIn_zero (Y := Z) _).1 (a.app _ ⟨_, hmem⟩).2
  exact ⟨⟨{ l := Subcomplex.lift v (by rintro m _ ⟨x, rfl⟩; exact hv m x)
            fac_left := by rw [← cancel_mono (verticesIn S).ι, Category.assoc, sq.w]; rfl
            fac_right := rfl }⟩⟩

/-- Inner anodyne maps are surjective on vertices: lift against the simplices with all vertices in
the image. -/
theorem surjective_app_of_innerAnodyne {X Y : SSet.{u}} {f : X ⟶ Y}
    (hf : innerAnodyneExtensions f) : Function.Surjective (f.app (op ⦋0⦌)) := by
  have := hf _ (innerFibrations_verticesIn (Set.range (f.app (op ⦋0⦌))))
  have sq : CommSq (Subcomplex.lift f (by
      rintro m _ ⟨x, rfl⟩ l
      exact ⟨X.map _ x, NatTrans.naturality_apply f _ x⟩)) f
      (verticesIn (Set.range (f.app (op ⦋0⦌)))).ι (𝟙 Y) := ⟨rfl⟩
  intro y
  have e := ConcreteCategory.congr_hom (NatTrans.congr_app sq.fac_right (op ⦋0⦌)) y
  exact (mem_verticesIn_zero y).1 ((congrArg (· ∈ (verticesIn _).obj _) e).mp (sq.lift.app _ y).2)

/-- Inner anodyne maps are monomorphisms: they extend a map that is injective into a cofree
simplicial set, which is a Kan complex. -/
theorem mono_of_innerAnodyne {X Y : SSet.{u}} {f : X ⟶ Y} (hf : innerAnodyneExtensions f) :
    Mono f := by
  let κ : Type u := Option (Σ m : SimplexCategory, X.obj (op m))
  let e : X ⟶ TangleGeneral.cofree κ := TangleGeneral.cofreeLift fun m x => some ⟨m, x⟩
  have he : Mono e := by
    rw [NatTrans.mono_iff_mono_app]
    rintro ⟨m⟩
    rw [mono_iff_injective]
    intro x y h
    have h' := congrFun (congrFun h m) (𝟙 m)
    rw [TangleGeneral.cofreeLift_app_id, TangleGeneral.cofreeLift_app_id] at h'
    exact eq_of_heq (Sigma.mk.inj_iff.1 (Option.some.inj h')).2
  have := TangleGeneral.kanComplex_cofree (κ := κ)
  have := hf _ (mem_innerFibrations (terminal.from (TangleGeneral.cofree κ)))
  have sq : CommSq e f (terminal.from _) (terminal.from Y) := ⟨terminal.hom_ext _ _⟩
  exact mono_of_mono_fac sq.fac_left

/-- The glued squares of a diagram: the squares are indexed by the edges in the classes. -/
def squareFunctor (K : SSet.{u}) (W : ∀ i, (F.obj i) _⦋1⦌ → Prop)
    (hW : ∀ ⦃i j : I⦄ (f : i ⟶ j) (e), W i e → W j ((F.map f).app _ e)) : I ⥤ SSet.{u} where
  obj i := discrete {e : (F.obj i) _⦋1⦌ // W i e} ⊗ K
  map {i j} f :=
    { app := fun m => ↾fun x => ((⟨(F.map f).app _ x.1.1, hW f _ x.1.2⟩ :
        {e : (F.obj j) _⦋1⦌ // W j e}), x.2)
      naturality := fun _ _ _ => rfl }
  map_id i := by
    ext m x
    exact Prod.ext (Subtype.ext (congrArg (fun f => f.app (op ⦋1⦌) x.1.1) (F.map_id i))) rfl
  map_comp f g := by
    ext m x
    exact Prod.ext (Subtype.ext (congrArg (fun h => h.app (op ⦋1⦌) x.1.1) (F.map_comp f g))) rfl

/-- **One round of gluing squares, functorially.** -/
theorem exists_attachFunctor (W : ∀ i, (F.obj i) _⦋1⦌ → Prop)
    (hW : ∀ ⦃i j : I⦄ (f : i ⟶ j) (e), W i e → W j ((F.map f).app _ e)) :
    ∃ (G : I ⥤ SSet.{u}) (j : F ⟶ G), ∀ i,
      Mono (j.app i) ∧ Function.Surjective ((j.app i).app (op ⦋0⦌)) ∧
        LiftsInverting (W i) (j.app i) ∧ ∀ e, W i e →
          ∃ sq : Δ[1] ⊗ Δ[1] ⟶ G.obj i, corner.ι ≫ sq = attachMap e ≫ j.app i := by
  let A := squareFunctor (F := F) (corner.{u} : SSet.{u}) W hW
  let B := squareFunctor (F := F) (Δ[1] ⊗ Δ[1] : SSet.{u}) W hW
  let top : A ⟶ F :=
    { app := fun i => attachMaps (Subtype.val (p := W i))
      naturality := fun i k f => by
        ext m x
        exact congrArg (fun ψ => ψ.app m (cornerMap.app m x.2))
          (SSet.yonedaEquiv.symm_apply_eq.2 (SSet.yonedaEquiv_comp _ (F.map f) |>.trans
            (congrArg ((F.map f).app _) (Equiv.apply_symm_apply SSet.yonedaEquiv x.1.1))).symm :
            SSet.yonedaEquiv.symm ((F.map f).app _ x.1.1) =
              SSet.yonedaEquiv.symm x.1.1 ≫ F.map f) }
  let left : A ⟶ B :=
    { app := fun i => discrete _ ◁ corner.ι
      naturality := fun _ _ _ => rfl }
  refine ⟨pushout top left, pushout.inl top left, fun i => ?_⟩
  have h : IsPushout (attachMaps (Subtype.val (p := W i))) (discrete _ ◁ corner.ι)
      ((pushout.inl top left).app i) ((pushout.inr top left).app i) :=
    (IsPushout.of_hasPushout top left).map ((CategoryTheory.evaluation _ _).obj i)
  have hm : Mono (discrete {e // W i e} ◁ (corner.{u}).ι) := by
    rw [NatTrans.mono_iff_mono_app]
    intro m
    rw [mono_iff_injective]
    intro x y hxy
    exact Prod.ext (congrArg Prod.fst hxy :) (Subtype.ext (congrArg Prod.snd hxy :))
  refine ⟨Adhesive.mono_of_isPushout_of_mono_right h, ?_, ?_, fun e he => ?_⟩
  · have h₀ := h.map ((CategoryTheory.evaluation _ (Type u)).obj (op ⦋0⦌))
    have : Epi ((discrete {e // W i e} ◁ (corner.{u}).ι).app (op ⦋0⦌)) := by
      rw [epi_iff_surjective]
      rintro ⟨t, a, b⟩
      refine ⟨(t, ⟨(a, b), Or.inl ⟨Set.mem_univ _, ?_⟩⟩), rfl⟩
      rw [boundary_obj_eq_univ 0 1]
      exact Set.mem_univ _
    exact (epi_iff_surjective _).1 (MorphismProperty.IsStableUnderCobaseChange.of_isPushout
      (P := MorphismProperty.epimorphisms (Type u)) h₀ this)
  · intro E _ n u v huv hv
    exact liftsInverting_attach _ h E n u v huv fun k a ⟨t, ht⟩ => hv k a (ht ▸ t.2)
  · refine ⟨lift { app := fun _ => ↾fun _ => (⟨e, he⟩ : {e // W i e}) } (𝟙 _) ≫
      (pushout.inr top left).app i, ?_⟩
    ext m c
    exact (congrArg (fun φ => φ.app m ((⟨e, he⟩ : {e // W i e}), c)) h.w).symm

/-- **Functorial localization.** A diagram with preserved classes of edges maps to a diagram of
quasicategories, by monomorphisms surjective on vertices that invert the classes and have the
lifting property of localizations. -/
theorem exists_functorialLocalization (W : ∀ i, (F.obj i) _⦋1⦌ → Prop)
    (hW : ∀ ⦃i j : I⦄ (f : i ⟶ j) (e), W i e → W j ((F.map f).app _ e)) :
    ∃ (G : I ⥤ SSet.{u}) (L : F ⟶ G), ∀ i,
      Quasicategory (G.obj i) ∧ Mono (L.app i) ∧
        Function.Surjective ((L.app i).app (op ⦋0⦌)) ∧ InvertsEdges (W i) (L.app i) ∧
          LiftsInverting (W i) (L.app i) := by
  obtain ⟨G₁, j₁, h₁⟩ := exists_attachFunctor W hW
  let W₁ : ∀ i, (G₁.obj i) _⦋1⦌ → Prop := fun i a => ∃ e sq, W i e ∧
    corner.ι ≫ sq = attachMap e ≫ j₁.app i ∧
      ((sqEdge (le_refl 0) zero_le_one).map sq).edge = a
  have hW₁ : ∀ ⦃i j : I⦄ (f : i ⟶ j) (a), W₁ i a → W₁ j ((G₁.map f).app _ a) := by
    rintro i j f _ ⟨e, sq, he, hsq, rfl⟩
    refine ⟨(F.map f).app _ e, sq ≫ G₁.map f, hW f e he, ?_, rfl⟩
    have hnat : attachMap ((F.map f).app _ e) = attachMap e ≫ F.map f := by
      rw [attachMap, attachMap, Category.assoc]
      refine congrArg (cornerMap ≫ ·) (SSet.yonedaEquiv.injective ?_)
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    rw [← Category.assoc, hsq, hnat, Category.assoc, Category.assoc, j₁.naturality]
  obtain ⟨G₂, j₂, h₂⟩ := exists_attachFunctor W₁ hW₁
  let fd := MorphismProperty.factorizationData
    (innerHornInclusions.{u}.rlp.llp.functorCategory I)
    (innerHornInclusions.{u}.rlp.functorCategory I)
    (Functor.whiskerLeft G₂ ({ app := fun X => terminal.from X } :
      𝟭 SSet.{u} ⟶ (Functor.const SSet.{u}).obj (⊤_ SSet.{u})))
  refine ⟨fd.Z, j₁ ≫ j₂ ≫ fd.i, fun i => ?_⟩
  obtain ⟨hm₁, hv₁, hl₁, hs₁⟩ := h₁ i
  obtain ⟨hm₂, hv₂, hl₂, hs₂⟩ := h₂ i
  have hi : innerAnodyneExtensions (fd.i.app i) := fd.hi i
  have hm₃ := mono_of_innerAnodyne hi
  refine ⟨(quasicategory_iff_of_isTerminal (fd.p.app i) terminalIsTerminal).2 ⟨fd.hp i⟩,
    inferInstanceAs (Mono (j₁.app i ≫ j₂.app i ≫ fd.i.app i)), ?_, fun e he => ?_,
    hl₁.comp (hl₂.comp (liftsInverting_of_innerAnodyne (fun _ => False) _ hi)
      fun _ _ _ _ _ h => h.elim) ?_⟩
  · exact ((surjective_app_of_innerAnodyne hi).comp hv₂).comp hv₁
  · have hq : Quasicategory (fd.Z.obj i) :=
      (quasicategory_iff_of_isTerminal (fd.p.app i) terminalIsTerminal).2 ⟨fd.hp i⟩
    obtain ⟨sq₁, hsq₁⟩ := hs₁ e he
    obtain ⟨sq₂, hsq₂⟩ := hs₂ _ ⟨e, sq₁, he, hsq₁, rfl⟩
    obtain ⟨s₀, s₁, s₂⟩ := sides_attach hsq₁
    obtain ⟨t₀, t₁, t₂⟩ := sides_attach hsq₂
    have := isInvertibleEdge_of_two_squares (sq₁ ≫ j₂.app i ≫ fd.i.app i) (sq₂ ≫ fd.i.app i)
      (isInvertibleEdge_app (j₂.app i ≫ fd.i.app i) s₀)
      (isInvertibleEdge_app (j₂.app i ≫ fd.i.app i) s₁)
      (isInvertibleEdge_app (fd.i.app i) t₀) (isInvertibleEdge_app (fd.i.app i) t₁)
      (congrArg ((fd.i.app i).app _) t₂)
    have e' := congrArg ((j₂.app i ≫ fd.i.app i).app _) s₂
    exact e' ▸ this
  · rintro E _ H hH _ ⟨e, sq, he, hsq, rfl⟩
    exact isInvertibleEdge_newSide_attach hsq H (hH e he)

end InfinityCat.RelativeLocalization
