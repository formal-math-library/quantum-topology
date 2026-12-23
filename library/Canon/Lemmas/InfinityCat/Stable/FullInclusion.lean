/-
Colimits, limits and zero objects in full subcategories of simplicial sets.
-/
import Canon.AlgebraicTopology.Quasicategory.Limit.ConeSpaceMap
import Canon.AlgebraicTopology.Quasicategory.Stable
import Canon.InfinityCat.FullSubcomplex
import Canon.Lemmas.SSet.CoconeSpaceMap
import Canon.Lemmas.SSet.HomSpaceNerveCat

/-!
# Colimits and limits in full subcategories

A full inclusion of simplicial sets is a monomorphism `i : S ⟶ X` through which every map to `X`
with all vertices in the image factors.  It reflects initial and terminal vertices, in the sense
of mapping spaces, and it induces full inclusions of functor simplicial sets and of the spaces of
cocones and of cones.  So a cocone of `S` that is a colimit cocone of `X` is one of `S`, and every
cocone of `X` under a diagram of `S` whose apex comes from `S` comes from a cocone of `S` (Lurie,
*Higher topos theory*, Remark 1.2.2.5 and Proposition 1.2.13.7).

## Main definitions and results

* `SSet.IsFullInclusion`: full inclusions.
* `SSet.IsFullInclusion.ihom`: postcomposition with a full inclusion is one.
* `SSet.IsFullInclusion.isHomInitial_of_app`, `SSet.IsFullInclusion.isHomTerminal_of_app`: they
  reflect initial and terminal vertices.
* `SSet.IsFullInclusion.exists_isColimitCocone`, `SSet.IsFullInclusion.exists_isLimitCone`: a
  colimit cocone or limit cone of `X` on a diagram of `S` with apex in `S` is one of `S`.
-/

universe u

open CategoryTheory SimplicialCategory MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Limits Simplicial Opposite

namespace SSet

variable {S X Y K : SSet.{u}}

/-- A monomorphism through which every map with all vertices in the image factors. -/
structure IsFullInclusion (i : S ⟶ X) : Prop where
  /-- it is a monomorphism -/
  mono : Mono i
  /-- maps with all vertices in the image factor through it -/
  exists_lift : ∀ {T : SSet.{u}} (f : T ⟶ X),
    (∀ t : T _⦋0⦌, ∃ s, i.app _ s = f.app _ t) → ∃ g : T ⟶ S, g ≫ i = f

/-- A full simplicial subset in the sense of vertices of simplices gives a full inclusion. -/
theorem IsFullInclusion.of_subcomplex (A : X.Subcomplex)
    (hA : ∀ (n : SimplexCategoryᵒᵖ) (σ : X.obj n),
      (∀ v : ⦋0⦌ ⟶ n.unop, X.map v.op σ ∈ A.obj (op ⦋0⦌)) → σ ∈ A.obj n) :
    IsFullInclusion A.ι where
  mono := inferInstance
  exists_lift {T} f hf := by
    have hrange : Subcomplex.range f ≤ A := by
      rintro n _ ⟨t, rfl⟩
      refine hA n _ fun v => ?_
      obtain ⟨⟨s, hs⟩, h⟩ := hf (T.map v.op t)
      rw [← NatTrans.naturality_apply]
      change s = _ at h
      exact h ▸ hs
    exact ⟨Subcomplex.lift f hrange, Subcomplex.lift_ι _ _⟩

/-- The full simplicial subset on a set of vertices gives a full inclusion. -/
theorem isFullInclusion_fullSubcomplex (P : X _⦋0⦌ → Prop) :
    IsFullInclusion (fullSubcomplex X P).ι :=
  .of_subcomplex _ fun _ σ h f => by
    have h' := h f (𝟙 _)
    rwa [op_id, Functor.map_id_apply] at h'

/-- The full simplicial subset on a set of vertices gives a full inclusion. -/
theorem isFullInclusion_infinityCat_fullSubcomplex (P : Set (X _⦋0⦌)) :
    IsFullInclusion (InfinityCat.fullSubcomplex X P).ι :=
  .of_subcomplex _ fun _ σ h f => by
    have h' := h f (𝟙 _)
    rwa [op_id, Functor.map_id_apply] at h'

namespace IsFullInclusion

variable {i : S ⟶ X}

/-- A full inclusion is injective on simplices. -/
theorem app_injective (hi : IsFullInclusion i) {n : SimplexCategoryᵒᵖ} :
    Function.Injective (i.app n) := by
  have := hi.mono
  exact (mono_iff_injective (i.app n)).1 inferInstance

/-- Postcomposition with a full inclusion is a full inclusion of functor simplicial sets. -/
theorem ihom (hi : IsFullInclusion i) (K : SSet.{u}) :
    IsFullInclusion ((CategoryTheory.ihom K).map i) where
  mono := by
    have := hi.mono
    infer_instance
  exists_lift f hf := by
    obtain ⟨g, hg⟩ := hi.exists_lift (uncurry f) fun x => by
      obtain ⟨k, t⟩ := x
      obtain ⟨v, hv⟩ := hf t
      refine ⟨((ihom.ev K).app S).app _ (k, v), ?_⟩
      change ((ihom.ev K).app X).app _ (k, ((CategoryTheory.ihom K).map i).app _ v) = _
      rw [hv]
      rfl
    exact ⟨curry g, by rw [← curry_natural_right, hg, curry_uncurry]⟩

/-- A vertex of a functor simplicial set is in the image of postcomposition with a full inclusion
as soon as all its values are in the image of the inclusion. -/
theorem exists_ihom_app_eq (hi : IsFullInclusion i) (v : ((CategoryTheory.ihom K).obj X) _⦋0⦌)
    (h : ∀ k : K _⦋0⦌, ∃ s, i.app _ s = ((ihom.ev K).app X).app _ (k, v)) :
    ∃ w, ((CategoryTheory.ihom K).map i).app _ w = v := by
  obtain ⟨g, hg⟩ := hi.exists_lift (uncurry (yonedaEquiv.symm v)) fun x => by
    obtain ⟨k, t⟩ := x
    obtain ⟨s, hs⟩ := h k
    refine ⟨s, hs.trans ?_⟩
    have ht : (yonedaEquiv.symm v).app _ t = v := by
      obtain rfl : t = yonedaEquiv (𝟙 Δ[0]) :=
        stdSimplex.ext _ _ fun _ => Subsingleton.elim (α := Fin 1) _ _
      exact yonedaEquiv_symm_app_id _
    exact (congrArg (fun e => ((ihom.ev K).app X).app _ (k, e)) ht).symm
  refine ⟨yonedaEquiv (curry g), ?_⟩
  rw [← yonedaEquiv_comp, ← curry_natural_right, hg, curry_uncurry, Equiv.apply_symm_apply]

/-- A map into a pullback factors through a map of pullbacks whose components are full
inclusions, over a monomorphism, as soon as its vertices do componentwise. -/
theorem exists_pullbackMap_lift {A B C A' B' C' T : SSet.{u}} {g₁ : A ⟶ C} {g₂ : B ⟶ C}
    {g₁' : A' ⟶ C'} {g₂' : B' ⟶ C'} {i₁ : A ⟶ A'} {i₂ : B ⟶ B'} {i₃ : C ⟶ C'}
    (h₁ : IsFullInclusion i₁) (h₂ : IsFullInclusion i₂) [Mono i₃] (eq₁ : g₁ ≫ i₃ = i₁ ≫ g₁')
    (eq₂ : g₂ ≫ i₃ = i₂ ≫ g₂') (f : T ⟶ pullback g₁' g₂')
    (hf₁ : ∀ t : T _⦋0⦌, ∃ v, i₁.app _ v = (f ≫ pullback.fst _ _).app _ t)
    (hf₂ : ∀ t : T _⦋0⦌, ∃ v, i₂.app _ v = (f ≫ pullback.snd _ _).app _ t) :
    ∃ g, g ≫ pullback.map g₁ g₂ g₁' g₂' i₁ i₂ i₃ eq₁ eq₂ = f := by
  obtain ⟨a, ha⟩ := h₁.exists_lift _ hf₁
  obtain ⟨b, hb⟩ := h₂.exists_lift _ hf₂
  refine ⟨pullback.lift a b ?_, pullback.hom_ext ?_ ?_⟩
  · rw [← cancel_mono i₃, Category.assoc, Category.assoc, eq₁, eq₂, reassoc_of% ha,
      reassoc_of% hb, pullback.condition]
  · simp only [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, ha]
  · simp only [Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc, hb]

/-- A map of pullbacks whose components are full inclusions, over a monomorphism, is a full
inclusion. -/
theorem pullbackMap {A B C A' B' C' : SSet.{u}} {g₁ : A ⟶ C} {g₂ : B ⟶ C} {g₁' : A' ⟶ C'}
    {g₂' : B' ⟶ C'} {i₁ : A ⟶ A'} {i₂ : B ⟶ B'} {i₃ : C ⟶ C'} (h₁ : IsFullInclusion i₁)
    (h₂ : IsFullInclusion i₂) [Mono i₃] (eq₁ : g₁ ≫ i₃ = i₁ ≫ g₁') (eq₂ : g₂ ≫ i₃ = i₂ ≫ g₂') :
    IsFullInclusion (pullback.map g₁ g₂ g₁' g₂' i₁ i₂ i₃ eq₁ eq₂) where
  mono := by
    have := h₁.mono
    have := h₂.mono
    refine ⟨fun a b h => pullback.hom_ext ?_ ?_⟩
    · have h' := h =≫ pullback.fst _ _
      simp only [Category.assoc, pullback.lift_fst] at h'
      exact (cancel_mono i₁).1 (by simpa only [Category.assoc] using h')
    · have h' := h =≫ pullback.snd _ _
      simp only [Category.assoc, pullback.lift_snd] at h'
      exact (cancel_mono i₂).1 (by simpa only [Category.assoc] using h')
  exists_lift f hf := exists_pullbackMap_lift h₁ h₂ eq₁ eq₂ f
    (fun t => by
      obtain ⟨v, hv⟩ := hf t
      refine ⟨(pullback.fst g₁ g₂).app _ v, ?_⟩
      change _ = (pullback.fst g₁' g₂').app _ (f.app _ t)
      rw [← hv]
      exact (congrArg (fun φ : pullback g₁ g₂ ⟶ A' => φ.app _ v)
        (pullback.lift_fst (f := g₁') (g := g₂') (pullback.fst g₁ g₂ ≫ i₁) _ _)).symm)
    (fun t => by
      obtain ⟨v, hv⟩ := hf t
      refine ⟨(pullback.snd g₁ g₂).app _ v, ?_⟩
      change _ = (pullback.snd g₁' g₂').app _ (f.app _ t)
      rw [← hv]
      exact (congrArg (fun φ : pullback g₁ g₂ ⟶ B' => φ.app _ v)
        (pullback.lift_snd (f := g₁') (g := g₂') _ (pullback.snd g₁ g₂ ≫ i₂) _)).symm)

/-- The tensor product of two monomorphisms of simplicial sets is a monomorphism. -/
theorem mono_tensorHom {A A' B B' : SSet.{u}} (f : A ⟶ A') (g : B ⟶ B') [Mono f] [Mono g] :
    Mono (f ⊗ₘ g) := by
  refine ⟨fun a b h => CartesianMonoidalCategory.hom_ext _ _ ?_ ?_⟩
  · rw [← cancel_mono f, Category.assoc, Category.assoc, ← tensorHom_fst f g, reassoc_of% h]
  · rw [← cancel_mono g, Category.assoc, Category.assoc, ← tensorHom_snd f g, reassoc_of% h]

/-- The mapping spaces of the source of a full inclusion satisfy every lifting property against
monomorphisms that those of the target satisfy. -/
theorem trivialFibrations_homSpace (hi : IsFullInclusion i) {a b : S _⦋0⦌}
    (h : trivialFibrations (toUnit (homSpace X (i.app _ a) (i.app _ b)))) :
    trivialFibrations (toUnit (homSpace S a b)) := by
  intro A B j hj
  have := hi.mono
  have hj' : Mono j := hj
  refine ⟨fun {k t} sq => ?_⟩
  obtain ⟨k', hk'⟩ := exists_homSpaceCylinder_eq (x := i.app _ a) (y := i.app _ b)
    (homSpaceCylinder k ≫ i)
    (by rw [← Category.assoc, lift_const_zero_homSpaceCylinder, const_comp])
    (by rw [← Category.assoc, lift_const_one_homSpaceCylinder, const_comp])
  have sq' : CommSq k' j (toUnit _) (toUnit B) := ⟨toUnit_unique _ _⟩
  have := h j hj
  obtain ⟨l, hl⟩ : ∃ l : B ⟶ homSpace X (i.app _ a) (i.app _ b), j ≫ l = k' :=
    ⟨sq'.lift, sq'.fac_left⟩
  obtain ⟨g, hg⟩ := hi.exists_lift (homSpaceCylinder l) fun x => by
    obtain ⟨v, t⟩ := x
    obtain ⟨v, rfl⟩ := (stdSimplex.obj₀Equiv (n := 1)).symm.surjective v
    fin_cases v
    · refine ⟨a, ((congrArg (fun e => (homSpaceCylinder l).app (op ⦋0⦌) (e, t))
        (const_app_vertex (stdSimplex.obj₀Equiv.symm 0) t)).symm.trans
          ((congrArg (fun φ : B ⟶ X => φ.app _ t) (lift_const_zero_homSpaceCylinder l)).trans
            (const_app_vertex _ t))).symm⟩
    · refine ⟨b, ((congrArg (fun e => (homSpaceCylinder l).app (op ⦋0⦌) (e, t))
        (const_app_vertex (stdSimplex.obj₀Equiv.symm 1) t)).symm.trans
          ((congrArg (fun φ : B ⟶ X => φ.app _ t) (lift_const_one_homSpaceCylinder l)).trans
            (const_app_vertex _ t))).symm⟩
  obtain ⟨m, hm⟩ := exists_homSpaceCylinder_eq (x := a) (y := b) g
    (by rw [← cancel_mono i, Category.assoc, hg, lift_const_zero_homSpaceCylinder, const_comp])
    (by rw [← cancel_mono i, Category.assoc, hg, lift_const_one_homSpaceCylinder, const_comp])
  refine ⟨⟨⟨m, homSpaceCylinder_injective ?_, toUnit_unique _ _⟩⟩⟩
  rw [← cancel_mono i, homSpaceCylinder_comp, hm, Category.assoc, hg, ← homSpaceCylinder_comp, hl,
    hk']

/-- A full inclusion reflects initial vertices. -/
theorem isHomInitial_of_app (hi : IsFullInclusion i) {a : S _⦋0⦌}
    (h : IsHomInitial X (i.app _ a)) : IsHomInitial S a :=
  fun _ => hi.trivialFibrations_homSpace (h _)

/-- A full inclusion reflects terminal vertices. -/
theorem isHomTerminal_of_app (hi : IsFullInclusion i) {a : S _⦋0⦌}
    (h : IsHomTerminal X (i.app _ a)) : IsHomTerminal S a :=
  fun _ => hi.trivialFibrations_homSpace (h _)

/-- A full inclusion reflects zero vertices. -/
theorem isZeroVertex_of_app (hi : IsFullInclusion i) {a : S _⦋0⦌}
    (h : IsZeroVertex X (i.app _ a)) : IsZeroVertex S a :=
  ⟨hi.isHomInitial_of_app h.1, hi.isHomTerminal_of_app h.2⟩

end IsFullInclusion

/-- The value at the point of a vertex read as a map out of the point. -/
theorem ev_toEHomStdSimplexZero (x : X _⦋0⦌) :
    ((ihom.ev Δ[0]).app X).app (op ⦋0⦌)
      (stdSimplex.obj₀Equiv.symm 0, X.toEHomStdSimplexZero.app _ x) = x := by
  have h : uncurry (curry (snd Δ[0] X)) = snd Δ[0] X := uncurry_curry _
  rw [toEHomStdSimplexZero_eq_curry_snd]
  exact congrArg (fun φ : Δ[0] ⊗ X ⟶ X => φ.app _ (stdSimplex.obj₀Equiv.symm 0, x)) h

namespace IsFullInclusion

variable {i : S ⟶ X}

/-- A vertex of `Fun(K, Fun(Δ¹, X))` whose two ends take their values in the image of a full
inclusion comes from the source. -/
theorem exists_legs_app_eq (hi : IsFullInclusion i)
    (l : ((CategoryTheory.ihom K).obj (sHom Δ[1] X)) _⦋0⦌) {d₀ d₁ : K _⦋0⦌ → S _⦋0⦌}
    (h₀ : ∀ k, ((ihom.ev K).app _).app _
        (k, ((CategoryTheory.ihom K).map (X.evVertex 0)).app _ l) =
      X.toEHomStdSimplexZero.app _ (i.app _ (d₀ k)))
    (h₁ : ∀ k, ((ihom.ev K).app _).app _
        (k, ((CategoryTheory.ihom K).map (X.evVertex 1)).app _ l) =
      X.toEHomStdSimplexZero.app _ (i.app _ (d₁ k))) :
    ∃ l', ((CategoryTheory.ihom K).map ((CategoryTheory.ihom Δ[1]).map i)).app _ l' = l := by
  refine (hi.ihom Δ[1]).exists_ihom_app_eq l fun k => hi.exists_ihom_app_eq _ fun j => ?_
  obtain ⟨j, rfl⟩ := (stdSimplex.obj₀Equiv (n := 1)).symm.surjective j
  fin_cases j
  · exact ⟨d₀ k, ((congrArg (fun e => ((ihom.ev Δ[0]).app X).app (op ⦋0⦌)
      (stdSimplex.obj₀Equiv.symm 0, e)) (h₀ k)).trans (ev_toEHomStdSimplexZero _)).symm⟩
  · exact ⟨d₁ k, ((congrArg (fun e => ((ihom.ev Δ[0]).app X).app (op ⦋0⦌)
      (stdSimplex.obj₀Equiv.symm 0, e)) (h₁ k)).trans (ev_toEHomStdSimplexZero _)).symm⟩

/-- A full inclusion induces a full inclusion of cocone spaces. -/
theorem coconeSpaceMap (hi : IsFullInclusion i) (p : K ⟶ S) :
    IsFullInclusion (SSet.coconeSpaceMap i p) := by
  have := hi.mono
  have : Mono (eHomWhiskerLeft SSet Δ[0] i) := inferInstanceAs (Mono ((CategoryTheory.ihom Δ[0]).map i))
  have := mono_tensorHom ((CategoryTheory.ihom K).map (eHomWhiskerLeft SSet Δ[0] i))
    ((CategoryTheory.ihom K).map (eHomWhiskerLeft SSet Δ[0] i))
  unfold SSet.coconeSpaceMap
  exact pullbackMap (i₃ := (CategoryTheory.ihom K).map (eHomWhiskerLeft SSet Δ[0] i) ⊗ₘ
    (CategoryTheory.ihom K).map (eHomWhiskerLeft SSet Δ[0] i)) ((hi.ihom Δ[1]).ihom K) hi _ _

/-- A cocone of `X` under a diagram of `S` with apex in `S` comes from a cocone of `S`. -/
theorem exists_coconeSpaceMap_app_eq (hi : IsFullInclusion i) (p : K ⟶ S)
    (c : (coconeSpace (p ≫ i)) _⦋0⦌) {x : S _⦋0⦌} (hx : i.app _ x = coconeApex c) :
    ∃ c₀ : (coconeSpace p) _⦋0⦌,
      (SSet.coconeSpaceMap i p).app _ c₀ = c ∧ coconeApex c₀ = x := by
  have hc := congrArg (fun φ : coconeSpace (p ≫ i) ⟶
    (CategoryTheory.ihom K).obj (sHom Δ[0] X) ⊗ (CategoryTheory.ihom K).obj (sHom Δ[0] X) =>
      φ.app _ c) pullback.condition
  obtain ⟨l, hl⟩ := hi.exists_legs_app_eq (coconeLegs c) (d₀ := fun k => p.app _ k)
    (d₁ := fun _ => x)
    (fun k => by
      have h := congrArg (fun e => ((ihom.ev K).app (sHom Δ[0] X)).app (op ⦋0⦌) (k, e.1)) hc
      exact h)
    (fun k => by
      have h := congrArg (fun e => ((ihom.ev K).app (sHom Δ[0] X)).app (op ⦋0⦌) (k, e.2)) hc
      have hconst : uncurry (curry (snd K X ≫ X.toEHomStdSimplexZero)) =
          snd K X ≫ X.toEHomStdSimplexZero := uncurry_curry _
      exact h.trans ((congrArg (fun φ : K ⊗ X ⟶ sHom Δ[0] X => φ.app (op ⦋0⦌) (k, coconeApex c))
        hconst).trans (congrArg (X.toEHomStdSimplexZero.app _) hx.symm)))
  have := hi.mono
  have : Mono (eHomWhiskerLeft SSet Δ[0] i) :=
    inferInstanceAs (Mono ((CategoryTheory.ihom Δ[0]).map i))
  have := mono_tensorHom ((CategoryTheory.ihom K).map (eHomWhiskerLeft SSet Δ[0] i))
    ((CategoryTheory.ihom K).map (eHomWhiskerLeft SSet Δ[0] i))
  obtain ⟨g, hg⟩ : ∃ g, g ≫ SSet.coconeSpaceMap i p = yonedaEquiv.symm c := by
    unfold SSet.coconeSpaceMap
    exact exists_pullbackMap_lift (i₃ := (CategoryTheory.ihom K).map (eHomWhiskerLeft SSet Δ[0] i) ⊗ₘ
      (CategoryTheory.ihom K).map (eHomWhiskerLeft SSet Δ[0] i)) ((hi.ihom Δ[1]).ihom K) hi _ _ _
      (fun t => ⟨l, by
        obtain rfl : t = yonedaEquiv (𝟙 Δ[0]) :=
          stdSimplex.ext _ _ fun _ => Subsingleton.elim (α := Fin 1) _ _
        exact hl.trans (congrArg ((pullback.fst _ _ : coconeSpace (p ≫ i) ⟶ _).app _)
          (yonedaEquiv_symm_app_id c)).symm⟩)
      (fun t => ⟨x, by
        obtain rfl : t = yonedaEquiv (𝟙 Δ[0]) :=
          stdSimplex.ext _ _ fun _ => Subsingleton.elim (α := Fin 1) _ _
        exact hx.trans (congrArg ((pullback.snd _ _ : coconeSpace (p ≫ i) ⟶ _).app _)
          (yonedaEquiv_symm_app_id c)).symm⟩)
  refine ⟨yonedaEquiv g, ?_, ?_⟩
  · rw [← yonedaEquiv_comp, hg, Equiv.apply_symm_apply]
  · apply hi.app_injective
    rw [← coconeApex_coconeSpaceMap i p, hx, ← yonedaEquiv_comp, hg, Equiv.apply_symm_apply]

end IsFullInclusion

namespace IsFullInclusion

variable {i : S ⟶ X}

/-- A full inclusion induces a full inclusion of cone spaces. -/
theorem coneSpaceMap (hi : IsFullInclusion i) (p : K ⟶ S) :
    IsFullInclusion (SSet.coneSpaceMap i p) := by
  have := hi.mono
  have : Mono (eHomWhiskerLeft SSet Δ[0] i) :=
    inferInstanceAs (Mono ((CategoryTheory.ihom Δ[0]).map i))
  have := mono_tensorHom ((CategoryTheory.ihom K).map (eHomWhiskerLeft SSet Δ[0] i))
    ((CategoryTheory.ihom K).map (eHomWhiskerLeft SSet Δ[0] i))
  unfold SSet.coneSpaceMap
  exact pullbackMap (i₃ := (CategoryTheory.ihom K).map (eHomWhiskerLeft SSet Δ[0] i) ⊗ₘ
    (CategoryTheory.ihom K).map (eHomWhiskerLeft SSet Δ[0] i)) ((hi.ihom Δ[1]).ihom K) hi _ _

/-- A cone of `X` over a diagram of `S` with apex in `S` comes from a cone of `S`. -/
theorem exists_coneSpaceMap_app_eq (hi : IsFullInclusion i) (p : K ⟶ S)
    (c : (coneSpace (p ≫ i)) _⦋0⦌) {x : S _⦋0⦌} (hx : i.app _ x = coneApex c) :
    ∃ c₀ : (coneSpace p) _⦋0⦌, (SSet.coneSpaceMap i p).app _ c₀ = c ∧ coneApex c₀ = x := by
  have hc := congrArg (fun φ : coneSpace (p ≫ i) ⟶
    (CategoryTheory.ihom K).obj (sHom Δ[0] X) ⊗ (CategoryTheory.ihom K).obj (sHom Δ[0] X) =>
      φ.app _ c) pullback.condition
  obtain ⟨l, hl⟩ := hi.exists_legs_app_eq (coneLegs c) (d₀ := fun _ => x)
    (d₁ := fun k => p.app _ k)
    (fun k => by
      have h := congrArg (fun e => ((ihom.ev K).app (sHom Δ[0] X)).app (op ⦋0⦌) (k, e.1)) hc
      have hconst : uncurry (curry (snd K X ≫ X.toEHomStdSimplexZero)) =
          snd K X ≫ X.toEHomStdSimplexZero := uncurry_curry _
      exact h.trans ((congrArg (fun φ : K ⊗ X ⟶ sHom Δ[0] X => φ.app (op ⦋0⦌) (k, coneApex c))
        hconst).trans (congrArg (X.toEHomStdSimplexZero.app _) hx.symm)))
    (fun k => by
      have h := congrArg (fun e => ((ihom.ev K).app (sHom Δ[0] X)).app (op ⦋0⦌) (k, e.2)) hc
      exact h.trans ((congrArg (fun e => ((ihom.ev K).app (sHom Δ[0] X)).app (op ⦋0⦌) (k, e))
        (const_app_vertex (Z := X) (diagramVertex ((p ≫ i) ≫ X.toEHomStdSimplexZero))
          (coneApex c))).trans rfl))
  have := hi.mono
  have : Mono (eHomWhiskerLeft SSet Δ[0] i) :=
    inferInstanceAs (Mono ((CategoryTheory.ihom Δ[0]).map i))
  have := mono_tensorHom ((CategoryTheory.ihom K).map (eHomWhiskerLeft SSet Δ[0] i))
    ((CategoryTheory.ihom K).map (eHomWhiskerLeft SSet Δ[0] i))
  obtain ⟨g, hg⟩ : ∃ g, g ≫ SSet.coneSpaceMap i p = yonedaEquiv.symm c := by
    unfold SSet.coneSpaceMap
    exact exists_pullbackMap_lift (i₃ := (CategoryTheory.ihom K).map (eHomWhiskerLeft SSet Δ[0] i) ⊗ₘ
      (CategoryTheory.ihom K).map (eHomWhiskerLeft SSet Δ[0] i)) ((hi.ihom Δ[1]).ihom K) hi _ _ _
      (fun t => ⟨l, by
        obtain rfl : t = yonedaEquiv (𝟙 Δ[0]) :=
          stdSimplex.ext _ _ fun _ => Subsingleton.elim (α := Fin 1) _ _
        exact hl.trans (congrArg ((pullback.fst _ _ : coneSpace (p ≫ i) ⟶ _).app _)
          (yonedaEquiv_symm_app_id c)).symm⟩)
      (fun t => ⟨x, by
        obtain rfl : t = yonedaEquiv (𝟙 Δ[0]) :=
          stdSimplex.ext _ _ fun _ => Subsingleton.elim (α := Fin 1) _ _
        exact hx.trans (congrArg ((pullback.snd _ _ : coneSpace (p ≫ i) ⟶ _).app _)
          (yonedaEquiv_symm_app_id c)).symm⟩)
  refine ⟨yonedaEquiv g, ?_, ?_⟩
  · rw [← yonedaEquiv_comp, hg, Equiv.apply_symm_apply]
  · apply hi.app_injective
    rw [← coneApex_coneSpaceMap i p, hx, ← yonedaEquiv_comp, hg, Equiv.apply_symm_apply]

/-- A cocone of `S` whose image is a colimit cocone of `X` is a colimit cocone. -/
theorem isColimitCocone_of_map (hi : IsFullInclusion i) {p : K ⟶ S} {c : (coconeSpace p) _⦋0⦌}
    (h : IsColimitCocone ((SSet.coconeSpaceMap i p).app _ c)) : IsColimitCocone c :=
  (hi.coconeSpaceMap p).isHomInitial_of_app h

/-- A cone of `S` whose image is a limit cone of `X` is a limit cone. -/
theorem isLimitCone_of_map (hi : IsFullInclusion i) {p : K ⟶ S} {c : (coneSpace p) _⦋0⦌}
    (h : IsLimitCone ((SSet.coneSpaceMap i p).app _ c)) : IsLimitCone c :=
  (hi.coneSpaceMap p).isHomTerminal_of_app h

/-- A colimit cocone of `X` on a diagram of `S` with apex in `S` is one of `S`. -/
theorem exists_isColimitCocone (hi : IsFullInclusion i) (p : K ⟶ S)
    {c : (coconeSpace (p ≫ i)) _⦋0⦌} (hc : IsColimitCocone c) {x : S _⦋0⦌}
    (hx : i.app _ x = coconeApex c) :
    ∃ c₀ : (coconeSpace p) _⦋0⦌, (SSet.coconeSpaceMap i p).app _ c₀ = c ∧
      coconeApex c₀ = x ∧ IsColimitCocone c₀ := by
  obtain ⟨c₀, rfl, h₁⟩ := hi.exists_coconeSpaceMap_app_eq p c hx
  exact ⟨c₀, rfl, h₁, hi.isColimitCocone_of_map hc⟩

/-- A limit cone of `X` over a diagram of `S` with apex in `S` is one of `S`. -/
theorem exists_isLimitCone (hi : IsFullInclusion i) (p : K ⟶ S)
    {c : (coneSpace (p ≫ i)) _⦋0⦌} (hc : IsLimitCone c) {x : S _⦋0⦌}
    (hx : i.app _ x = coneApex c) :
    ∃ c₀ : (coneSpace p) _⦋0⦌, (SSet.coneSpaceMap i p).app _ c₀ = c ∧
      coneApex c₀ = x ∧ IsLimitCone c₀ := by
  obtain ⟨c₀, rfl, h₁⟩ := hi.exists_coneSpaceMap_app_eq p c hx
  exact ⟨c₀, rfl, h₁, hi.isLimitCone_of_map hc⟩

end IsFullInclusion

end SSet
