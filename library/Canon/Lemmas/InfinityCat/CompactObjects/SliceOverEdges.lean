import Canon.Lemmas.InfinityCat.CompactObjects.GoodDiagrams
import Canon.Lemmas.InfinityCat.Generation.CompactFactor
import Canon.Lemmas.InfinityCat.LocalObjects.MappingSpace
import Canon.Lemmas.InfinityCat.TwoCells

/-!
# Cocones under points, edges and pushouts

For a family `π : K ⟶ D` a cocone under an object `e` with vertex in the family is an edge from
`e` to a value of `π`, and a transport of such a cocone along an edge of `K` composes the edge with
the image of that edge.  A triangle gives a cocone under its first edge.  Cocones under a pushout
of diagrams are the fibre product of those under the two parts, and restriction along an inclusion
that is orthogonal to the fat slices lifts families in a fibre.  Objects with contractible
mapping spaces out of them are good.

## Main results

* `InfinityCat.sliceOver.exists_vertex`, `InfinityCat.sliceOver.exists_edge`: the dictionary.
* `InfinityCat.sliceOver.isPullback_restrict`: pushouts of diagrams.
* `InfinityCat.sliceOver.exists_fibre_lift_of_isOrth`: lifts in the fibres.
* `InfinityCat.IsGoodDiagram.of_isHomInitial`: initial objects.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

variable {D K : SSet.{u}} {π : K ⟶ D}

namespace sliceOver

section Pushout

variable {N₀ N₁ N₂ N : SSet.{u}} {f : N₀ ⟶ N₁} {g : N₀ ⟶ N₂} {i₁ : N₁ ⟶ N} {i₂ : N₂ ⟶ N}

/-- Cocones under a pushout of diagrams are the fibre product of the cocones under the parts. -/
theorem isPullback_restrict (sq : IsPushout f g i₁ i₂) {q : N ⟶ D} {q₁ : N₁ ⟶ D} {q₂ : N₂ ⟶ D}
    {q₀ : N₀ ⟶ D} (h₁ : i₁ ≫ q = q₁) (h₂ : i₂ ≫ q = q₂) (h₀₁ : f ≫ q₁ = q₀)
    (h₀₂ : g ≫ q₂ = q₀) :
    IsPullback (restrict π i₁ h₁) (restrict π i₂ h₂) (restrict π f h₀₁) (restrict π g h₀₂) := by
  have hw : restrict π i₁ h₁ ≫ restrict π f h₀₁ = restrict π i₂ h₂ ≫ restrict π g h₀₂ := by
    rw [restrict_comp, restrict_comp]
    exact restrict_congr sq.w _
  have key : ∀ s : PullbackCone (restrict π f h₀₁) (restrict π g h₀₂),
      ∃ l : s.pt ⟶ sliceOver π q, l ≫ restrict π i₁ h₁ = s.fst ∧ l ≫ restrict π i₂ h₂ = s.snd := by
    intro s
    obtain ⟨G₁, a₀, a₁, ha⟩ := exists_hom_eq s.fst
    obtain ⟨G₂, b₀, b₁, hb⟩ := exists_hom_eq s.snd
    have hc : s.fst ≫ proj π q₁ = s.snd ≫ proj π q₂ := by
      simpa only [Category.assoc, restrict_proj] using congrArg (· ≫ proj π q₀) s.condition
    have e := s.condition
    rw [← ha, ← hb, hom_restrict, hom_restrict] at e
    let F := cylinderFunctor s.pt
    let G : F.obj N ⟶ D := (sq.map F).desc G₁ G₂ (hom_inj e)
    have hG₁ : (i₁ ▷ s.pt) ▷ Δ[1] ≫ G = G₁ := (sq.map F).inl_desc _ _ _
    have hG₂ : (i₂ ▷ s.pt) ▷ Δ[1] ≫ G = G₂ := (sq.map F).inr_desc _ _ _
    have e₀ : ι₀ ≫ G = fst N s.pt ≫ q := by
      refine (sq.map (tensorRight s.pt)).hom_ext ?_ ?_
      · change (i₁ ▷ s.pt) ≫ ι₀ ≫ G = (i₁ ▷ s.pt) ≫ _
        rw [← ι₀_comp_assoc, hG₁, a₀, whiskerRight_fst_assoc, h₁]
      · change (i₂ ▷ s.pt) ≫ ι₀ ≫ G = (i₂ ▷ s.pt) ≫ _
        rw [← ι₀_comp_assoc, hG₂, b₀, whiskerRight_fst_assoc, h₂]
    have e₁ : ι₁ ≫ G = snd N s.pt ≫ (s.fst ≫ proj π q₁) ≫ π := by
      refine (sq.map (tensorRight s.pt)).hom_ext ?_ ?_
      · change (i₁ ▷ s.pt) ≫ ι₁ ≫ G = (i₁ ▷ s.pt) ≫ _
        rw [← ι₁_comp_assoc, hG₁, a₁, whiskerRight_snd_assoc]
      · change (i₂ ▷ s.pt) ≫ ι₁ ≫ G = (i₂ ▷ s.pt) ≫ _
        rw [← ι₁_comp_assoc, hG₂, b₁, whiskerRight_snd_assoc, hc]
    refine ⟨hom G _ e₀ e₁, ?_, ?_⟩
    · rw [hom_restrict]
      conv_rhs => rw [← ha]
      congr 1
    · rw [hom_restrict]
      conv_rhs => rw [← hb]
      congr 1
  choose l hl₁ hl₂ using key
  refine ⟨⟨hw⟩, ⟨PullbackCone.IsLimit.mk _ l hl₁ hl₂ fun s m hm₁ hm₂ => ?_⟩⟩
  have h₁' : m ≫ restrict π i₁ h₁ = l s ≫ restrict π i₁ h₁ := hm₁.trans (hl₁ s).symm
  have h₂' : m ≫ restrict π i₂ h₂ = l s ≫ restrict π i₂ h₂ := hm₂.trans (hl₂ s).symm
  have hp : m ≫ proj π q = l s ≫ proj π q := by
    simpa only [Category.assoc, restrict_proj] using congrArg (· ≫ proj π q₁) h₁'
  obtain ⟨G, g₀, g₁, hG⟩ := exists_hom_eq m
  obtain ⟨G', g₀', g₁', hG'⟩ := exists_hom_eq (l s)
  rw [← hG, ← hG', hom_restrict, hom_restrict] at h₁' h₂'
  rw [← hG, ← hG']
  congr 1
  exact (sq.map (cylinderFunctor s.pt)).hom_ext (hom_inj h₁') (hom_inj h₂')

end Pushout

variable {N' N Z : SSet.{u}} [Quasicategory D]

omit [Quasicategory D] in
/-- Families of cocones in a fibre lift along an inclusion that is orthogonal to the fat slice
over the vertex. -/
theorem exists_fibre_lift_of_isOrth (i : N' ⟶ N) {q : N ⟶ D} {q' : N' ⟶ D} (hq : i ≫ q = q')
    {k : K _⦋0⦌}
    (h : IsOrth (altSliceOver.forget (SSet.yonedaEquiv.symm (π.app _ k) : Δ[0] ⟶ D)) q i)
    (v : Z ⟶ sliceOver π q') (hv : v ≫ proj π _ = SSet.const k) :
    ∃ w : Z ⟶ sliceOver π q, w ≫ restrict π i hq = v ∧ w ≫ proj π q = SSet.const k := by
  subst hq
  obtain ⟨G, g₀, g₁, hG⟩ := exists_hom_eq v
  have hp : (SSet.modelCategoryQuillen.I.{u}).rlp
      (restrict (SSet.const (π.app _ k) : Δ[0] ⟶ D) i (q' := i ≫ q) rfl) := by
    rintro _ _ _ ⟨n⟩
    exact (isOrth_iff_hasLiftingProperty_restrict _ q i).1 h n
  rw [← SSet.rlp_monomorphisms] at hp
  have := hp (⊥ : Z.Subcomplex).ι (MorphismProperty.monomorphisms.infer_property _)
  let vz : Z ⟶ sliceOver (SSet.const (π.app _ k) : Δ[0] ⟶ D) (i ≫ q) :=
    hom G (stdSimplex.isTerminalObj₀.from Z) g₀
      (by rw [g₁, hv, const_comp, comp_const, comp_const, comp_const])
  have sq : CommSq (Subcomplex.isInitialBot.to _) (⊥ : Z.Subcomplex).ι
      (restrict (SSet.const (π.app _ k) : Δ[0] ⟶ D) i (q' := i ≫ q) rfl) vz :=
    ⟨Subcomplex.isInitialBot.hom_ext _ _⟩
  have hl : sq.lift ≫ restrict (SSet.const (π.app _ k) : Δ[0] ⟶ D) i rfl = vz := sq.fac_right
  obtain ⟨W, w₀, w₁, hW⟩ := exists_hom_eq sq.lift
  rw [← hW, hom_restrict] at hl
  have hWG := hom_inj hl
  refine ⟨hom W (SSet.const k) w₀ (by rw [w₁, const_comp, comp_const, comp_const]), ?_,
    hom_proj _ _ _ _⟩
  rw [hom_restrict]
  conv_rhs => rw [← hG]
  congr 1
  exact hv.symm

omit [Quasicategory D] in
/-- The map of the only edge of a cocone under a point. -/
theorem eq_snd_comp (G : ((Δ[0] : SSet.{u}) ⊗ Δ[0]) ⊗ Δ[1] ⟶ D) :
    G = snd _ _ ≫ lift (SSet.const (stdSimplex.obj₀Equiv.symm 0,
      stdSimplex.obj₀Equiv.symm 0)) (𝟙 Δ[1]) ≫ G := by
  have : 𝟙 (((Δ[0] : SSet.{u}) ⊗ Δ[0]) ⊗ Δ[1]) = snd ((Δ[0] : SSet.{u}) ⊗ Δ[0]) Δ[1] ≫
      lift (SSet.const (stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm 0)) (𝟙 Δ[1]) :=
    CartesianMonoidalCategory.hom_ext _ _ (CartesianMonoidalCategory.hom_ext _ _
      (stdSimplex.isTerminalObj₀.hom_ext _ _) (stdSimplex.isTerminalObj₀.hom_ext _ _))
      (by simp)
  rw [← Category.assoc, ← this, Category.id_comp]

omit [Quasicategory D] in
/-- An edge to a value of the family is a vertex of the cocones under its source. -/
theorem exists_vertex {e : D _⦋0⦌} {k : K _⦋0⦌} (t : Edge e (π.app _ k)) :
    ∃ (w : Δ[0] ⟶ sliceOver π (SSet.const e : Δ[0] ⟶ D))
      (h₀ : ι₀ ≫ snd _ _ ≫ t.toMap = fst (Δ[0] : SSet.{u}) Δ[0] ≫ SSet.const e)
      (h₁ : ι₁ ≫ snd _ _ ≫ t.toMap = snd (Δ[0] : SSet.{u}) Δ[0] ≫ SSet.const k ≫ π),
      w = hom (snd _ _ ≫ t.toMap) (SSet.const k) h₀ h₁ :=
  ⟨hom (snd _ _ ≫ t.toMap) (SSet.const k) (by rw [Edge.ι₀_snd_toMap, comp_const])
    (by rw [Edge.ι₁_snd_toMap, const_comp, comp_const]), _, _, rfl⟩

omit [Quasicategory D] in
/-- A vertex of the cocones under an object is an edge to a value of the family. -/
theorem exists_edge {e : D _⦋0⦌} {k : K _⦋0⦌} (w : Δ[0] ⟶ sliceOver π (SSet.const e : Δ[0] ⟶ D))
    (hw : w ≫ proj π _ = SSet.const k) :
    ∃ (t : Edge e (π.app _ k)) (h₀ : ι₀ ≫ snd _ _ ≫ t.toMap = fst (Δ[0] : SSet.{u}) Δ[0] ≫
        SSet.const e) (h₁ : ι₁ ≫ snd _ _ ≫ t.toMap = snd (Δ[0] : SSet.{u}) Δ[0] ≫
        SSet.const k ≫ π), w = hom (snd _ _ ≫ t.toMap) (SSet.const k) h₀ h₁ := by
  obtain ⟨G, g₀, g₁, hG⟩ := exists_hom_eq w
  let φ : Δ[1] ⟶ D := lift (SSet.const (stdSimplex.obj₀Equiv.symm 0,
      stdSimplex.obj₀Equiv.symm 0)) (𝟙 Δ[1]) ≫ G
  have hφ : G = snd _ _ ≫ φ := eq_snd_comp G
  rw [hw] at g₁
  have h0 : φ.app _ (stdSimplex.obj₀Equiv.symm 0) = e := by
    rw [hφ, ι₀_snd_assoc, const_comp, comp_const] at g₀
    exact (SSet.const_app_vertex _ _).symm.trans ((congrArg (fun x : (Δ[0] ⊗ Δ[0] : SSet.{u}) ⟶ D =>
      x.app _ (stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm 0)) g₀).trans
      (SSet.const_app_vertex _ _))
  have h1 : φ.app _ (stdSimplex.obj₀Equiv.symm 1) = π.app _ k := by
    rw [hφ, ι₁_snd_assoc, const_comp, const_comp, comp_const] at g₁
    exact (SSet.const_app_vertex _ _).symm.trans ((congrArg (fun x : (Δ[0] ⊗ Δ[0] : SSet.{u}) ⟶ D =>
      x.app _ (stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm 0)) g₁).trans
      (SSet.const_app_vertex _ _))
  let t : Edge e (π.app _ k) := ((Edge.mk (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))
    (stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext
      fun i => by fin_cases i; rfl))))
    (stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext
      fun i => by fin_cases i; rfl))))) : Edge (stdSimplex.obj₀Equiv.symm (0 : Fin 2) :
        (Δ[1] : SSet.{u}) _⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)).map φ |>.ofEq h0 h1
  have ht : t.toMap = φ := yonedaEquiv.injective ((Equiv.apply_symm_apply _ _).trans rfl)
  refine ⟨t, by rw [Edge.ι₀_snd_toMap, comp_const],
    by rw [Edge.ι₁_snd_toMap, const_comp, comp_const], ?_⟩
  conv_lhs => rw [← hG]
  congr 1
  rw [ht]
  exact hφ

omit [Quasicategory D] in
/-- Restriction along an inclusion that is orthogonal to all fat slices over objects is eventually
trivial, for any name of the restricted diagram. -/
theorem eventuallyTrivial_restrict_of_isOrth (i : N' ⟶ N) {q : N ⟶ D} {q' : N' ⟶ D}
    (hq : i ≫ q = q')
    (h : ∀ z : D _⦋0⦌, IsOrth (altSliceOver.forget (SSet.yonedaEquiv.symm z : Δ[0] ⟶ D)) q i) :
    EventuallyTrivial (restrict π i hq) (proj π q') := by
  subst hq
  exact eventuallyTrivial_of_isOrth i q h

end sliceOver

/-- An object with contractible spaces of maps out of it is good. -/
theorem IsGoodDiagram.of_isHomInitial [Quasicategory D] {o : D _⦋0⦌}
    (ho : IsHomInitial D o) : IsGoodDiagram π (SSet.const o : Δ[0] ⟶ D) := by
  refine EventuallyTrivial.of_rlp fun n => ?_
  exact MorphismProperty.of_isPullback (P := (MorphismProperty.monomorphisms SSet.{u}).rlp)
    (IsPullback.of_hasPullback (altSlice.forget (SSet.const o : Δ[0] ⟶ D)) π)
    (HomInitial.trivialFibrations_forget ho) _ (MorphismProperty.monomorphisms.infer_property _)

end InfinityCat
