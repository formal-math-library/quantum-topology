import Canon.Lemmas.HigherCat.Bar
import Canon.Lemmas.HigherCat.HoArrow
import Canon.Lemmas.HigherCat.InvertibleComponent
import Canon.Lemmas.HigherCat.ToInvSpace
import Canon.Lemmas.HigherFusion.Condensation.FullSubArrows

/-!
# A full subobject of a complete n-fold Segal space is one

Restricted to the components over a componentwise inclusion, a weak equivalence stays one.  A
componentwise inclusion of simplicial spaces that contains every simplex with all of its objects
in it therefore inherits the Segal condition, reflects invertibility of arrows and inherits
completeness; the slices of the inclusion of a full subobject are of this kind.

## Main results

* `HigherFusion.Condensation.isWeakEquivalence_of_isComponentwiseMono`
* `HigherFusion.Condensation.isCompleteSegalSpace_of_full`
* `HigherFusion.Condensation.isCompleteNFoldSegal_fullSub`
-/

universe u

open CategoryTheory Simplicial Opposite Limits MonoidalCategory CartesianMonoidalCategory
open HigherCat

namespace HigherFusion.Condensation

/-- A weak equivalence restricts to one of componentwise inclusions as soon as only the simplices
of the first land in the second. -/
theorem isWeakEquivalence_of_isComponentwiseMono {A B A' B' : SSet.{u}} {a : A ⟶ B} {a' : A' ⟶ B'}
    (ha : IsComponentwiseMono a) (ha' : IsComponentwiseMono a') {f : A ⟶ A'} {g : B ⟶ B'}
    (w : f ≫ a' = a ≫ g) (hg : IsWeakEquivalence g)
    (h : ∀ b : B _⦋0⦌, g.app (op ⦋0⦌) b ∈ Set.range (a'.app (op ⦋0⦌)) →
      b ∈ Set.range (a.app (op ⦋0⦌))) : IsWeakEquivalence f := by
  rcases isEmpty_or_nonempty (A _⦋0⦌) with hA | ⟨⟨t₀⟩⟩
  · have hA' : IsEmpty (A' _⦋0⦌) := ⟨fun v => by
      obtain ⟨c, hc⟩ := hg.bijective_mapπ₀.2 (SSet.π₀.mk (a'.app (op ⦋0⦌) v))
      obtain ⟨b, rfl⟩ := SSet.π₀.mk_surjective c
      obtain ⟨t, -⟩ := h b ((ha'.mem_range_of_π₀_mk_eq ((SSet.mapπ₀_mk _ _).symm.trans hc)).2
        ⟨v, rfl⟩)
      exact hA.false t⟩
    have : ∀ L, IsIso (f.app L) := fun L => (isIso_iff_bijective _).2
      ⟨fun s => hA.elim (vertex (n := L.unop) s 0), fun s => hA'.elim (vertex (n := L.unop) s 0)⟩
    have : IsIso f := NatIso.isIso_of_isIso_app _
    exact isWeakEquivalence_of_isIso f
  · obtain ⟨r, hr, hr₀⟩ := ha.exists_retraction t₀
    obtain ⟨r', hr', hr₀'⟩ := ha'.exists_retraction (f.app (op ⦋0⦌) t₀)
    have e : r ≫ f = g ≫ r' := by
      refine SSet.hom_ext fun L => ConcreteCategory.hom_ext _ _ fun b => ?_
      change f.app L (r.app L b) = r'.app L (g.app L b)
      by_cases hb : b ∈ Set.range (a.app L)
      · obtain ⟨t, rfl⟩ := hb
        refine (congrArg (f.app L)
          (ConcreteCategory.congr_hom (NatTrans.congr_app hr L) t)).trans ?_
        refine (ConcreteCategory.congr_hom (NatTrans.congr_app hr' L) (f.app L t)).symm.trans ?_
        exact congrArg (r'.app L) (ConcreteCategory.congr_hom (NatTrans.congr_app w L) t)
      · have hgb : g.app L b ∉ Set.range (a'.app L) := fun hgb => hb <| by
          refine (ha.mem_range_iff (L := L.unop) b 0).2 (h _ ?_)
          rw [vertex, NatTrans.naturality_apply g]
          exact (ha'.mem_range_iff (L := L.unop) _ 0).1 hgb
        refine (congrArg (f.app L) (hr₀ L.unop b hb)).trans ?_
        exact (NatTrans.naturality_apply f _ t₀).trans (hr₀' L.unop _ hgb).symm
    exact IsWeakEquivalence.of_retractArrow (f := f) (f' := g)
      { i := Arrow.homMk a a' w.symm
        r := Arrow.homMk r r' e
        retract := Arrow.hom_ext _ _ hr hr' } hg

section HoPullback

variable {A B C A' B' C' : SSet.{u}} {f : A ⟶ C} {g : B ⟶ C} {f' : A' ⟶ C'} {g' : B' ⟶ C'}
  (α : A ⟶ A') (β : B ⟶ B') (γ : C ⟶ C') (hf : f ≫ γ = α ≫ f') (hg : g ≫ γ = β ≫ g')
  (hγ : IsComponentwiseMono γ)

include hγ in
/-- A family of points of a homotopy fibre product whose ends come from componentwise inclusions
comes from the homotopy fibre product of these. -/
theorem exists_lift_hoPullback {W : SSet.{u}} (x : W ⟶ hoPullback f' g') (a : W ⟶ A) (b : W ⟶ B)
    (ha : x ≫ hoPullback.fst f' g' = a ≫ α) (hb : x ≫ hoPullback.snd f' g' = b ≫ β) :
    ∃ x', x' ≫ hoPullback.map α β γ hf hg = x := by
  let p : W ⟶ pathSpace C' := x ≫ hoPullback.path f' g'
  have hp : pathSpace.incl W 1 ≫ MonoidalClosed.uncurry p = (b ≫ g) ≫ γ := by
    rw [← pathSpace.comp_ev, Category.assoc, ← hoPullback.condition₁, reassoc_of% hb,
      Category.assoc, hg]
  obtain ⟨δ, hδ⟩ := hγ.exists_lift_homotopy _ _ hp
  have hq : MonoidalClosed.curry δ ≫ (ihom Δ[1]).map γ = p := by
    apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_natural_right, MonoidalClosed.uncurry_curry, hδ]
  have hev : ∀ i : Fin 2, (MonoidalClosed.curry δ ≫ pathSpace.ev C i) ≫ γ =
      p ≫ pathSpace.ev C' i := fun i => by
    rw [← hq, Category.assoc, Category.assoc, ← pathSpace.map_ev]
  have h₀ : a ≫ f = MonoidalClosed.curry δ ≫ pathSpace.ev C 0 := hγ.eq_of_comp <| by
    rw [hev, Category.assoc, hf, ← reassoc_of% ha, hoPullback.condition₀, Category.assoc]
  have h₁ : b ≫ g = MonoidalClosed.curry δ ≫ pathSpace.ev C 1 := hγ.eq_of_comp <| by
    rw [hev, Category.assoc, hg, ← reassoc_of% hb, hoPullback.condition₁, Category.assoc]
  exact ⟨hoPullback.mk a b _ h₀ h₁, hoPullback.hom_ext (by simp [ha]) (by simp [hb])
    (by simp [hq, p])⟩

variable (hα : IsComponentwiseMono α) (hβ : IsComponentwiseMono β)

include hγ in
/-- A point of a homotopy fibre product lies over componentwise inclusions exactly when its two
ends do. -/
theorem mem_range_hoPullback_map_iff {L : SimplexCategory}
    (s : (hoPullback f' g').obj (op L)) :
    s ∈ Set.range ((hoPullback.map α β γ hf hg).app (op L)) ↔
      (hoPullback.fst f' g').app (op L) s ∈ Set.range (α.app (op L)) ∧
        (hoPullback.snd f' g').app (op L) s ∈ Set.range (β.app (op L)) := by
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨⟨_, (ConcreteCategory.congr_hom (NatTrans.congr_app
        (hoPullback.map_fst α β γ hf hg) (op L)) t).symm⟩,
      ⟨_, (ConcreteCategory.congr_hom (NatTrans.congr_app
        (hoPullback.map_snd α β γ hf hg) (op L)) t).symm⟩⟩
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    induction L using SimplexCategory.rec with | _ l => ?_
    obtain ⟨x', hx'⟩ := exists_lift_hoPullback α β γ hf hg hγ (SSet.yonedaEquiv.symm s)
      (SSet.yonedaEquiv.symm a) (SSet.yonedaEquiv.symm b)
      ((yonedaEquiv_symm_comp s _).trans
        ((congrArg SSet.yonedaEquiv.symm ha.symm).trans (yonedaEquiv_symm_comp a _).symm))
      ((yonedaEquiv_symm_comp s _).trans
        ((congrArg SSet.yonedaEquiv.symm hb.symm).trans (yonedaEquiv_symm_comp b _).symm))
    refine ⟨SSet.yonedaEquiv x', (SSet.yonedaEquiv_comp x' _).symm.trans ?_⟩
    exact (congrArg SSet.yonedaEquiv hx').trans (Equiv.apply_symm_apply _ _)

include hγ hα hβ in
/-- The map of homotopy fibre products of componentwise inclusions is one. -/
theorem isComponentwiseMono_hoPullback_map :
    IsComponentwiseMono (hoPullback.map α β γ hf hg) := by
  refine ⟨fun L z z' h => ?_, fun L s v hv => ?_⟩
  · obtain ⟨L⟩ := L
    induction L using SimplexCategory.rec with | _ l => ?_
    apply SSet.yonedaEquiv.symm.injective
    have h' : SSet.yonedaEquiv.symm z ≫ hoPullback.map α β γ hf hg =
        SSet.yonedaEquiv.symm z' ≫ hoPullback.map α β γ hf hg :=
      (yonedaEquiv_symm_comp z _).trans
        ((congrArg SSet.yonedaEquiv.symm h).trans (yonedaEquiv_symm_comp z' _).symm)
    refine hoPullback.hom_ext (hα.eq_of_comp ?_) (hβ.eq_of_comp ?_) ?_
    · rw [Category.assoc, Category.assoc, ← hoPullback.map_fst α β γ hf hg, reassoc_of% h']
    · rw [Category.assoc, Category.assoc, ← hoPullback.map_snd α β γ hf hg, reassoc_of% h']
    · apply MonoidalClosed.uncurry_injective
      refine hγ.eq_of_comp ?_
      rw [← MonoidalClosed.uncurry_natural_right, ← MonoidalClosed.uncurry_natural_right]
      rw [Category.assoc, Category.assoc, ← hoPullback.map_path α β γ hf hg, reassoc_of% h']
  · obtain ⟨h₁, h₂⟩ := (mem_range_hoPullback_map_iff α β γ hf hg hγ _).1 hv
    rw [NatTrans.naturality_apply] at h₁ h₂
    exact (mem_range_hoPullback_map_iff α β γ hf hg hγ s).2 ⟨hα.2 L _ v h₁, hβ.2 L _ v h₂⟩

end HoPullback

section Full

variable {S X : SimplicialObject SSet.{u}} (φ : S ⟶ X)
  (hφ : ∀ m : ℕ, IsComponentwiseMono (φ.app (op ⦋m⦌)))
  (hfull : ∀ (m : ℕ) (x : (X _⦋m⦌) _⦋0⦌),
    (∀ j : Fin (m + 1), (X.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ j).op).app (op ⦋0⦌) x ∈
      Set.range ((φ.app (op ⦋0⦌)).app (op ⦋0⦌))) →
    x ∈ Set.range ((φ.app (op ⦋m⦌)).app (op ⦋0⦌)))

include hφ hfull in
/-- A simplex whose objects all come from the source comes from it. -/
theorem mem_range_of_full {m : ℕ} {L : SimplexCategoryᵒᵖ} (z : (X _⦋m⦌).obj L)
    (h : ∀ j : Fin (m + 1), (X.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ j).op).app L z ∈
      Set.range ((φ.app (op ⦋0⦌)).app L)) :
    z ∈ Set.range ((φ.app (op ⦋m⦌)).app L) := by
  refine ((hφ m).mem_range_iff (L := L.unop) z 0).2 (hfull m _ fun j => ?_)
  rw [vertex, NatTrans.naturality_apply (X.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ j).op)]
  exact ((hφ 0).mem_range_iff (L := L.unop) _ 0).1 (h j)

include hφ hfull in
/-- The arrows of the source are those of the target with both ends in it. -/
theorem isPullback_ends_of_full :
    IsPullback (φ.app (op ⦋1⦌))
      (lift (S.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
        (S.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op))
      (lift (X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
        (X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op))
      (φ.app (op ⦋0⦌) ⊗ₘ φ.app (op ⦋0⦌)) := by
  refine IsPullback.of_forall_isPullback_app fun L => (Types.isPullback_iff _ _ _ _).2 ⟨?_, ?_, ?_⟩
  · refine congrArg (fun t => t.app L) (?_ : φ.app (op ⦋1⦌) ≫ lift _ _ = lift _ _ ≫ _)
    ext : 1 <;> simp
  · rintro x y ⟨h, -⟩
    exact (hφ 1).1 L h
  · intro z p h
    obtain ⟨t, rfl⟩ := mem_range_of_full φ hφ hfull z fun j => by
      fin_cases j
      exacts [⟨p.1, (congrArg Prod.fst h).symm⟩, ⟨p.2, (congrArg Prod.snd h).symm⟩]
    have e : lift (S.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
          (S.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op) ≫ (φ.app (op ⦋0⦌) ⊗ₘ φ.app (op ⦋0⦌)) =
        φ.app (op ⦋1⦌) ≫ lift (X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
          (X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op) := by
      ext : 1 <;> simp
    exact ⟨t, rfl, ((hφ 0).tensorHom (hφ 0)).1 L
      ((ConcreteCategory.congr_hom (NatTrans.congr_app e L) t).trans h)⟩

include hφ hfull in
/-- The triangles of the source are those of the target with their three objects in it. -/
theorem isPullback_vertices_of_full :
    IsPullback (φ.app (op ⦋2⦌))
      (lift (S.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0).op)
        (lift (S.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1).op)
          (S.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2).op)))
      (lift (X.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0).op)
        (lift (X.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1).op)
          (X.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2).op)))
      (φ.app (op ⦋0⦌) ⊗ₘ (φ.app (op ⦋0⦌) ⊗ₘ φ.app (op ⦋0⦌))) := by
  refine IsPullback.of_forall_isPullback_app fun L => (Types.isPullback_iff _ _ _ _).2 ⟨?_, ?_, ?_⟩
  · refine congrArg (fun t => t.app L) (?_ : φ.app (op ⦋2⦌) ≫ lift _ _ = lift _ _ ≫ _)
    ext : 1
    · simp
    · ext : 1 <;> simp
  · rintro x y ⟨h, -⟩
    exact (hφ 2).1 L h
  · intro z p h
    obtain ⟨t, rfl⟩ := mem_range_of_full φ hφ hfull z fun j => by
      fin_cases j
      exacts [⟨p.1, (congrArg Prod.fst h).symm⟩,
        ⟨p.2.1, (congrArg (fun q => q.2.1) h).symm⟩, ⟨p.2.2, (congrArg (fun q => q.2.2) h).symm⟩]
    have e : lift (S.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0).op)
          (lift (S.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1).op)
            (S.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2).op)) ≫
          (φ.app (op ⦋0⦌) ⊗ₘ (φ.app (op ⦋0⦌) ⊗ₘ φ.app (op ⦋0⦌))) =
        φ.app (op ⦋2⦌) ≫ lift (X.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0).op)
          (lift (X.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1).op)
            (X.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2).op)) := by
      ext : 1
      · simp
      · ext : 1 <;> simp
    exact ⟨t, rfl, ((hφ 0).tensorHom ((hφ 0).tensorHom (hφ 0))).1 L
      ((ConcreteCategory.congr_hom (NatTrans.congr_app e L) t).trans h)⟩

include hφ hfull in
/-- Between objects of the source, the spaces of arrows are those of the target. -/
theorem isIso_mapSpace_map_of_full (x y : (S _⦋0⦌) _⦋0⦌) : IsIso (mapSpace.map φ x y) :=
  isIso_hoPullback_map_of_isPullback _ _ _ _ _ ((hφ 0).tensorHom (hφ 0))
    (isPullback_ends_of_full φ hφ hfull)

include hφ hfull in
/-- Between objects of the source, the composition witnesses are those of the target. -/
theorem isIso_compSpace_map_of_full (x y z : (S _⦋0⦌) _⦋0⦌) :
    IsIso (compSpace.map φ x y z) :=
  isIso_hoPullback_map_of_isPullback _ _ _ _ _ ((hφ 0).tensorHom ((hφ 0).tensorHom (hφ 0)))
    (isPullback_vertices_of_full φ hφ hfull)

include hφ hfull in
/-- Composites between objects of the source are reflected. -/
theorem isComposite_of_map_of_full {x y z : (S _⦋0⦌) _⦋0⦌} (u : SSet.π₀ (mapSpace S x y))
    (v : SSet.π₀ (mapSpace S y z)) (w : SSet.π₀ (mapSpace S x z))
    (h : HigherCat.IsComposite X (SSet.mapπ₀ (mapSpace.map φ x y) u)
      (SSet.mapπ₀ (mapSpace.map φ y z) v) (SSet.mapπ₀ (mapSpace.map φ x z) w)) :
    HigherCat.IsComposite S u v w := by
  obtain ⟨t, h₁, h₂, h₃⟩ := h
  have := isIso_compSpace_map_of_full φ hφ hfull x y z
  obtain ⟨t, rfl⟩ : ∃ t', (compSpace.map φ x y z).app (op ⦋0⦌) t' = t :=
    ((isIso_iff_bijective ((compSpace.map φ x y z).app (op ⦋0⦌))).1 inferInstance).2 t
  have inj : ∀ x y, Function.Injective (SSet.mapπ₀ (mapSpace.map φ x y)) := fun x y =>
    have := isIso_mapSpace_map_of_full φ hφ hfull x y
    (isWeakEquivalence_of_isIso (mapSpace.map φ x y)).bijective_mapπ₀.1
  refine ⟨t, inj _ _ ?_, inj _ _ ?_, inj _ _ ?_⟩
  · rw [SSet.mapπ₀_mk, ← h₁]
    exact congrArg SSet.π₀.mk
      (congrArg (fun f => f.app (op ⦋0⦌) t) (compSpace.map_first φ x y z)).symm
  · rw [SSet.mapπ₀_mk, ← h₂]
    exact congrArg SSet.π₀.mk
      (congrArg (fun f => f.app (op ⦋0⦌) t) (compSpace.map_second φ x y z)).symm
  · rw [SSet.mapπ₀_mk, ← h₃]
    exact congrArg SSet.π₀.mk
      (congrArg (fun f => f.app (op ⦋0⦌) t) (compSpace.map_composite φ x y z)).symm

include hφ hfull in
/-- **Invertibility is reflected.** An arrow of the source is invertible when its image is. -/
theorem isInvertible_of_map_of_full {e : (S _⦋1⦌) _⦋0⦌}
    (h : IsInvertible X ((φ.app (op ⦋1⦌)).app (op ⦋0⦌) e)) : IsInvertible S e := by
  rw [← HoArrow.isIso_ofEdge_iff, ← HoArrow.map_ofEdge] at h
  obtain ⟨⟨v, x, y, z, u', v', w', hv, h₁, rfl, h₃⟩,
    ⟨v₂, x₂, y₂, z₂, u₂, v₂', w₂, hv₂, rfl, h₂', h₃'⟩⟩ := h
  cases h₁
  cases h₃
  cases h₂'
  cases h₃'
  have surj : ∀ x y, Function.Surjective (SSet.mapπ₀ (mapSpace.map φ x y)) := fun x y =>
    have := isIso_mapSpace_map_of_full φ hφ hfull x y
    (isWeakEquivalence_of_isIso (mapSpace.map φ x y)).bijective_mapπ₀.2
  obtain ⟨g, rfl⟩ := surj (edgeTarget S e) (edgeSource S e) v'
  obtain ⟨g', rfl⟩ := surj (edgeTarget S e) (edgeSource S e) u₂
  refine ⟨⟨g, isComposite_of_map_of_full φ hφ hfull _ _ _ ?_⟩,
    ⟨g', isComposite_of_map_of_full φ hφ hfull _ _ _ ?_⟩⟩
  · rw [mapSpace.mapπ₀_map_idPoint]
    exact hv
  · rw [mapSpace.mapπ₀_map_idPoint]
    exact hv₂

/-- A vertex of an initial segment is a vertex of the whole simplex. -/
theorem const_comp_subinterval {m k : ℕ} (a : ℕ) (h : a + k ≤ m) (j : Fin (k + 1)) :
    SimplexCategory.const ⦋0⦌ ⦋k⦌ j ≫ SimplexCategory.subinterval (n := m) a k h =
      SimplexCategory.const ⦋0⦌ ⦋m⦌ ⟨j + a, Nat.lt_succ_of_le ((Nat.add_le_add_right
        (Nat.le_of_lt_succ j.isLt) a).trans ((Nat.add_comm k a).trans_le h))⟩ := by
  rw [SimplexCategory.const_comp]
  exact congrArg (SimplexCategory.const ⦋0⦌ ⦋m⦌) (Fin.ext rfl)

include hφ hfull in
/-- **The Segal condition is inherited.** -/
theorem isSegalSpace_of_full (kS : ∀ m : ℕ, SSet.KanComplex (S _⦋m⦌)) (hX : IsSegalSpace X) :
    IsSegalSpace S := by
  refine ⟨kS, fun m k => ?_⟩
  have := kS m
  have := kS k
  have := kS 0
  have := hX.1 m
  have := hX.1 k
  have := hX.1 0
  let front : (⦋m⦌ : SimplexCategory) ⟶ ⦋m + k⦌ := SimplexCategory.subinterval 0 m (by omega)
  let back : (⦋k⦌ : SimplexCategory) ⟶ ⦋m + k⦌ := SimplexCategory.subinterval m k le_rfl
  have w : S.map front.op ≫ S.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m)).op =
      S.map back.op ≫ S.map (SimplexCategory.const ⦋0⦌ ⦋k⦌ 0).op := by
    rw [← S.map_comp, ← S.map_comp, ← op_comp, ← op_comp, const_comp_subinterval,
      const_comp_subinterval]
    exact congrArg (fun j => S.map (SimplexCategory.const ⦋0⦌ ⦋m + k⦌ j).op) (Fin.ext (by simp))
  refine IsHomotopyPullback.of_isWeakEquivalence_lift w ?_
  refine isWeakEquivalence_of_isComponentwiseMono (hφ (m + k))
    (isComponentwiseMono_hoPullback_map (φ.app (op ⦋m⦌)) (φ.app (op ⦋k⦌)) (φ.app (op ⦋0⦌))
      (φ.naturality _) (φ.naturality _) (hφ 0) (hφ m) (hφ k)) ?_
    (hX.2 m k).isWeakEquivalence_lift ?_
  · rw [hoPullback.lift_map, hoPullback.comp_lift]
    exact hoPullback.lift_congr _ (φ.naturality _) (φ.naturality _)
  · intro b hb
    obtain ⟨⟨p, hp⟩, ⟨q, hq⟩⟩ := (mem_range_hoPullback_map_iff _ _ _ _ _ (hφ 0) _).1 hb
    have hp' : (φ.app (op ⦋m⦌)).app (op ⦋0⦌) p = (X.map front.op).app (op ⦋0⦌) b :=
      hp.trans (ConcreteCategory.congr_hom
        (NatTrans.congr_app (hoPullback.lift_fst _) (op ⦋0⦌)) b)
    have hq' : (φ.app (op ⦋k⦌)).app (op ⦋0⦌) q = (X.map back.op).app (op ⦋0⦌) b :=
      hq.trans (ConcreteCategory.congr_hom
        (NatTrans.congr_app (hoPullback.lift_snd _) (op ⦋0⦌)) b)
    refine hfull _ b fun j => ?_
    have key : ∀ {l : ℕ} (θ : (⦋l⦌ : SimplexCategory) ⟶ ⦋m + k⦌) (r : (S _⦋l⦌) _⦋0⦌),
        (φ.app (op ⦋l⦌)).app (op ⦋0⦌) r = (X.map θ.op).app (op ⦋0⦌) b →
        ∀ i, SimplexCategory.const ⦋0⦌ ⦋l⦌ i ≫ θ = SimplexCategory.const ⦋0⦌ ⦋m + k⦌ j →
        (X.map (SimplexCategory.const ⦋0⦌ ⦋m + k⦌ j).op).app (op ⦋0⦌) b ∈
          Set.range ((φ.app (op ⦋0⦌)).app (op ⦋0⦌)) := by
      intro l θ r hr i hi
      refine ⟨(S.map (SimplexCategory.const ⦋0⦌ ⦋l⦌ i).op).app (op ⦋0⦌) r, ?_⟩
      rw [← hi, op_comp, X.map_comp]
      refine (ConcreteCategory.congr_hom (NatTrans.congr_app (φ.naturality _) (op ⦋0⦌)) r).trans ?_
      exact congrArg ((X.map (SimplexCategory.const ⦋0⦌ ⦋l⦌ i).op).app (op ⦋0⦌)) hr
    by_cases hj : (j : ℕ) ≤ m
    · refine key front p hp' ⟨j, Nat.lt_succ_of_le hj⟩ ?_
      rw [const_comp_subinterval]
      rfl
    · refine key back q hq' ⟨(j : ℕ) - m, Nat.lt_succ_of_le
        (Nat.sub_le_iff_le_add'.2 (Nat.le_of_lt_succ j.isLt))⟩ ?_
      rw [const_comp_subinterval]
      exact congrArg (SimplexCategory.const ⦋0⦌ ⦋m + k⦌) (Fin.ext (Nat.sub_add_cancel (by omega)))

include hφ hfull in
/-- **Completeness is inherited.** -/
theorem isCompleteSegalSpace_of_full (kS : ∀ m : ℕ, SSet.KanComplex (S _⦋m⦌))
    (hX : IsCompleteSegalSpace X) : IsCompleteSegalSpace S := by
  refine ⟨isSegalSpace_of_full φ hφ hfull kS hX.1, ?_⟩
  have hle : SSet.Subcomplex.range ((invSpace S).ι ≫ φ.app (op ⦋1⦌)) ≤ invSpace X :=
    range_le_invSpace _ fun t => (isInvertible_of_mem_invSpace t.2).map φ
  let a' : (invSpace S : SSet.{u}) ⟶ (invSpace X : SSet.{u}) := SSet.Subcomplex.lift _ hle
  have ha' : IsComponentwiseMono a' := by
    refine ⟨fun L s s' h => Subtype.ext ((hφ 1).1 L (congrArg Subtype.val h)),
      fun L s v ⟨r, hr⟩ => ?_⟩
    obtain ⟨t, ht⟩ := (hφ 1).2 L s.1 v ⟨r.1, congrArg Subtype.val hr⟩
    refine ⟨⟨t, fun i => isInvertible_of_map_of_full φ hφ hfull ?_⟩, Subtype.ext ht⟩
    rw [NatTrans.naturality_apply (φ.app (op ⦋1⦌)), ht]
    exact s.2 i
  refine isWeakEquivalence_of_isComponentwiseMono (hφ 0) ha' ?_ hX.2 fun b ⟨r, hr⟩ => ?_
  · rw [← cancel_mono (invSpace X).ι, Category.assoc, SSet.Subcomplex.lift_ι,
      ← Category.assoc, toInvSpace_ι, Category.assoc, toInvSpace_ι]
    exact φ.naturality _
  · refine ⟨(S.δ 0).app (op ⦋0⦌) r.1, ?_⟩
    have h : (φ.app (op ⦋1⦌)).app (op ⦋0⦌) r.1 = (X.σ 0).app (op ⦋0⦌) b :=
      congrArg Subtype.val hr
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app
      (φ.naturality (SimplexCategory.δ 0).op) (op ⦋0⦌)) r.1).trans ?_
    refine (congrArg ((X.δ 0).app (op ⦋0⦌)) h).trans ?_
    exact ConcreteCategory.congr_hom (NatTrans.congr_app
      (X.δ_comp_σ_self (i := (0 : Fin 1))) (op ⦋0⦌)) b

end Full

variable {n : ℕ}

/-- A simplex of a slice lies in a full subobject when its objects do. -/
theorem mem_range_fullSubι_slice (X : NUpleSimplicialSpace.{u} n)
    (S : Set (SSet.π₀ (X.obj (op (zeroIndex n))))) (i : Fin n) (k : Fin n → SimplexCategory)
    (m : ℕ) (x : (X.obj (op ((sliceFunctor i k).obj ⦋m⦌))) _⦋0⦌)
    (h : ∀ j : Fin (m + 1),
      (X.map ((sliceFunctor i k).map (SimplexCategory.const ⦋0⦌ ⦋m⦌ j)).op).app (op ⦋0⦌) x ∈
        Set.range (((fullSubι X S).app (op ((sliceFunctor i k).obj ⦋0⦌))).app (op ⦋0⦌))) :
    x ∈ Set.range (((fullSubι X S).app (op ((sliceFunctor i k).obj ⦋m⦌))).app (op ⦋0⦌)) := by
  refine ⟨⟨x, fun v => ?_⟩, rfl⟩
  have hl : ((sliceFunctor i k).obj ⦋m⦌ i).len = m := by
    rw [sliceFunctor_len, if_pos rfl]
  obtain ⟨j, hj⟩ : ∃ j : Fin (m + 1), (j : ℕ) = ((v i).toOrderHom 0 : ℕ) :=
    ⟨⟨((v i).toOrderHom 0 : ℕ), by
      exact Nat.lt_of_lt_of_eq ((v i).toOrderHom 0).isLt (congrArg (· + 1) hl)⟩, rfl⟩
  have hv : v = (v ≫ (sliceFunctor i k).map (SimplexCategory.const ⦋m⦌ ⦋0⦌ 0)) ≫
      (sliceFunctor i k).map (SimplexCategory.const ⦋0⦌ ⦋m⦌ j) := by
    rw [Category.assoc, ← Functor.map_comp, SimplexCategory.const_comp]
    funext l
    refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun t => Fin.ext ?_))
    obtain rfl : t = 0 := Subsingleton.elim (α := Fin 1) _ _
    change _ = (((sliceFunctor i k).map (SimplexCategory.const ⦋m⦌ ⦋m⦌ j) l).toOrderHom
      ((v l).toOrderHom 0) : ℕ)
    by_cases e : l = i
    · subst e
      rw [sliceFunctor_map_val_self l k _ _ (Nat.lt_of_lt_of_eq ((v l).toOrderHom 0).isLt
        (congrArg (· + 1) hl))]
      exact hj.symm
    · rw [sliceFunctor_map_val_of_ne i k _ e]
  obtain ⟨y, hy⟩ := h j
  rw [hv, op_comp, X.map_comp]
  exact (congrArg (fun t => (X.map (v ≫ (sliceFunctor i k).map
    (SimplexCategory.const ⦋m⦌ ⦋0⦌ 0)).op).app (op ⦋0⦌) t ∈
      (componentsSubcomplex _ S).obj (op ⦋0⦌)) hy).mp (y.2 _)

/-- A full subobject of a diagram of Kan complexes is one. -/
theorem kanComplex_fullSubLevel {X : NUpleSimplicialSpace.{u} n}
    (S : Set (SSet.π₀ (X.obj (op (zeroIndex n))))) (K : Fin n → SimplexCategory)
    [SSet.KanComplex (X.obj (op K))] : SSet.KanComplex (fullSubLevel X S K : SSet.{u}) := by
  have e : fullSubLevel X S K = componentsSubcomplex (X.obj (op K))
      {c | ∀ v : zeroIndex n ⟶ K, SSet.mapπ₀ (X.map v.op) c ∈ S} := by
    ext L x
    refine ⟨fun h i v => ?_, fun h v i => ?_⟩
    · rw [SSet.mapπ₀_mk, vertex, NatTrans.naturality_apply (X.map v.op)]
      exact h v i
    · have h' := h i v
      rw [SSet.mapπ₀_mk, vertex, NatTrans.naturality_apply (X.map v.op)] at h'
      exact h'
  rw [e]
  exact kanComplex_componentsSubcomplex _

/-- **Full subobjects.** A full subobject of a complete n-fold Segal space is one. -/
theorem isCompleteNFoldSegal_fullSub {X : NUpleSimplicialSpace.{u} n}
    (hX : IsCompleteNFoldSegal X) (S : Set (SSet.π₀ (X.obj (op (zeroIndex n))))) :
    IsCompleteNFoldSegal (fullSub X S) := by
  have kS : ∀ K : Fin n → SimplexCategory, SSet.KanComplex ((fullSub X S).obj (op K)) :=
    fun K => have := hX.2.1 K; kanComplex_fullSubLevel S K
  refine ⟨⟨fun i k => ?_, fun i k l => ?_⟩, kS, fun i k => ?_⟩
  · exact isSegalSpace_of_full (Functor.whiskerLeft (sliceFunctor i k).op (fullSubι X S))
      (fun m => isComponentwiseMono_fullSubι X S _) (mem_range_fullSubι_slice X S i k)
      (fun m => kS _) (hX.1.1 i k)
  · refine isWeakEquivalence_of_isComponentwiseMono (isComponentwiseMono_fullSubι X S _)
      (isComponentwiseMono_fullSubι X S _) ((fullSubι X S).naturality _) (hX.1.2 i k l)
      fun b ⟨r, hr⟩ => ?_
    let s : zeroIndex n ⟶ l := fun j => SimplexCategory.const ⦋0⦌ (l j) 0
    have hs : (freezeFunctor i k).map s ≫ (freezeFunctor i k).map (toZero l) = 𝟙 _ := by
      rw [← Functor.map_comp, hom_zeroIndex_ext (s ≫ toZero l) (𝟙 _)]
      exact (freezeFunctor i k).map_id _
    refine ⟨((fullSub X S).map ((freezeFunctor i k).map s).op).app (op ⦋0⦌) r, ?_⟩
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app
      ((fullSubι X S).naturality ((freezeFunctor i k).map s).op) (op ⦋0⦌)) r).trans ?_
    refine (congrArg ((X.map ((freezeFunctor i k).map s).op).app (op ⦋0⦌)) hr).trans ?_
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app
      (X.map_comp ((freezeFunctor i k).map (toZero l)).op
        ((freezeFunctor i k).map s).op).symm (op ⦋0⦌)) b).trans ?_
    rw [← op_comp, hs, op_id, X.map_id]
    rfl
  · exact isCompleteSegalSpace_of_full
      (Functor.whiskerLeft (sliceFunctor i (zeroAfter i k)).op (fullSubι X S))
      (fun m => isComponentwiseMono_fullSubι X S _)
      (mem_range_fullSubι_slice X S i (zeroAfter i k)) (fun m => kS _) (hX.2.2 i k)

end HigherFusion.Condensation
