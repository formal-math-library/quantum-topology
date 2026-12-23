/-
Natural maps between functors to sets on the small families.
-/
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Centre.SmallSkeleton

/-!
# Natural maps between functors to sets on the small families

A small family has at most one point of each colour.  A functor to sets on the small families that
is the product of its values at the two colours at their pair, and has one element at the empty
family, is determined by its values at the two colours, and maps there that respect the unit and the
action extend to a natural map.  The functors may depend on a further variable.

## Main results

* `FurtherNotions.SetEndomorphisms.IsSplit.exists_hom`: the natural map.
-/

universe w v' u' u

open CategoryTheory CategoryTheory.Prod FieldTheoryResults.DefectTriple FieldTheoryResults.DefectTriple.SmallFamily

noncomputable section

namespace FurtherNotions.SetEndomorphisms

/-- A morphism from a small family to the algebra colour that forgets all algebra points is the
unit. -/
theorem eq_unit_of_forall {X : SmallFamily.{u}} (g : X ⟶ SmallFamily.algebra)
    (h : ∀ i, i ∉ (points X).2 → (onPoints g).map i = none) : g = toEmpty X ≫ unit :=
  hom_ext_of_algebra fun i hi => (h i hi).trans rfl

/-- A morphism out of the algebra colour to itself is the identity or the unit. -/
theorem eq_id_or_unit (g : SmallFamily.algebra.{u} ⟶ SmallFamily.algebra) :
    g = 𝟙 _ ∨ g = toEmpty _ ≫ unit := by
  rcases h : (onPoints g).map (0 : Fin 1) with _ | j
  · refine Or.inr (eq_unit_of_forall g fun (i : Fin 1) _ => ?_)
    obtain rfl : i = 0 := Subsingleton.elim _ _
    exact h
  · refine Or.inl (hom_ext_of_algebra fun (i : Fin 1) _ => ?_)
    obtain rfl : i = 0 := Subsingleton.elim _ _
    exact h.trans (congrArg some (Subsingleton.elim (α := Fin 1) _ _))

/-- The algebra point of the pair is the first one. -/
theorem eq_zero_of_notMem {i : Fin 2} (hi : i ∉ (points pair.{u}).2) : i = 0 :=
  (by decide : ∀ i : Fin 2, i ≠ 1 → i = 0) i fun h => hi (Set.mem_singleton_iff.2 h)

/-- A morphism from the pair to the algebra colour is the projection or the unit. -/
theorem eq_toAlgebra_or_unit (g : pair.{u} ⟶ SmallFamily.algebra) :
    g = toAlgebra ∨ g = toEmpty _ ≫ unit := by
  rcases h : (onPoints g).map (0 : Fin 2) with _ | j
  · refine Or.inr (eq_unit_of_forall g fun (i : Fin 2) hi => ?_)
    obtain rfl := eq_zero_of_notMem.{u} hi
    exact h
  · refine Or.inl (hom_ext_of_algebra fun (i : Fin 2) hi => ?_)
    obtain rfl := eq_zero_of_notMem.{u} hi
    exact h.trans (congrArg some (Subsingleton.elim (α := Fin 1) _ _))

/-- A morphism from the pair to the module colour is the projection or the action. -/
theorem eq_projection_or_action (g : pair.{u} ⟶ smallModule) : g = projection ∨ g = action := by
  rcases h : (onPoints g).map (0 : Fin 2) with _ | j
  · refine Or.inl (hom_ext_of_algebra fun (i : Fin 2) hi => ?_)
    obtain rfl := eq_zero_of_notMem.{u} hi
    exact h.trans rfl
  · refine Or.inr (hom_ext_of_algebra fun (i : Fin 2) hi => ?_)
    obtain rfl := eq_zero_of_notMem.{u} hi
    exact h.trans (congrArg some (Subsingleton.elim (α := Fin 1) _ _))

/-- No morphism goes from a family without module point to the module colour. -/
theorem exists_modulePoint {X : SmallFamily.{u}} (g : X ⟶ smallModule) : ∃ i, i ∈ (points X).2 := by
  obtain ⟨l, s, -, hs, -⟩ := (onPoints g).exists_fibre_eq (j := (0 : Fin 1)) (Set.mem_univ _)
  exact ⟨s, hs⟩

variable {K : Type u'} [Category.{v'} K]

/-- The map of the values of a functor of two variables at a morphism of small families. -/
abbrev onFamily (F : SmallFamily.{u} × K ⥤ Type w) (k : K) {s t : SmallFamily.{u}} (g : s ⟶ t) :
    F.obj (s, k) ⟶ F.obj (t, k) :=
  F.map (g ×ₘ 𝟙 k)

/-- The maps at a composite of morphisms of small families. -/
theorem onFamily_comp (F : SmallFamily.{u} × K ⥤ Type w) (k : K) {s t r : SmallFamily.{u}}
    (g : s ⟶ t) (h : t ⟶ r) (x : F.obj (s, k)) :
    onFamily F k (g ≫ h) x = onFamily F k h (onFamily F k g x) := by
  have e : (g ≫ h) ×ₘ 𝟙 k = (g ×ₘ 𝟙 k) ≫ (h ×ₘ 𝟙 k) :=
    Prod.hom_ext rfl (Category.comp_id (𝟙 k)).symm
  exact (congrArg (fun f => F.map f x) e).trans (F.map_comp_apply _ _ x)

/-- The map at an identity. -/
theorem onFamily_id (F : SmallFamily.{u} × K ⥤ Type w) (k : K) {s : SmallFamily.{u}}
    (x : F.obj (s, k)) : onFamily F k (𝟙 s) x = x :=
  F.map_id_apply (s, k) x

/-- Maps in the two variables commute. -/
theorem onFamily_map (F : SmallFamily.{u} × K ⥤ Type w) {k l : K} {s t r : SmallFamily.{u}}
    (f : (s, k) ⟶ (t, l)) (g : t ⟶ r) (x : F.obj (s, k)) :
    onFamily F l g (F.map f x) =
      F.map (𝟙 r ×ₘ f.2) (onFamily F k (f.1 ≫ g) x) := by
  refine (F.map_comp_apply f (g ×ₘ 𝟙 l) x).symm.trans
    (Eq.trans ?_ (F.map_comp_apply _ _ x))
  exact congrArg (fun f => F.map f x) (Prod.hom_ext (Category.comp_id _).symm
    ((Category.comp_id _).trans (Category.id_comp _).symm))

/-- A functor on the small families, and of one more variable, is *split* if its values at the pair
of the two colours are the products of those at the colours, and those at the empty family have one
element. -/
structure IsSplit (F : SmallFamily.{u} × K ⥤ Type w) : Prop where
  /-- The values at the pair are products. -/
  bijective (k : K) : Function.Bijective fun x : F.obj (pair, k) =>
    (onFamily F k toAlgebra x, onFamily F k projection x)
  /-- The values at the empty family have an element. -/
  nonempty (k : K) : Nonempty (F.obj (SmallFamily.empty, k))
  /-- The values at the empty family have at most one element. -/
  subsingleton (k : K) : Subsingleton (F.obj (SmallFamily.empty, k))

variable {F G : SmallFamily.{u} × K ⥤ Type w}

/-- The elements of a split functor are determined by their images at the two colours. -/
theorem IsSplit.ext (hG : IsSplit G) {s : SmallFamily.{u}} {k : K} {y y' : G.obj (s, k)}
    (ha : ∀ g : s ⟶ SmallFamily.algebra, onFamily G k g y = onFamily G k g y')
    (hm : ∀ g : s ⟶ smallModule, onFamily G k g y = onFamily G k g y') : y = y' := by
  obtain ⟨t, ht, ⟨e⟩⟩ := exists_iso_standard s
  have key : onFamily G k e.inv y = onFamily G k e.inv y' := by
    have ha' (g : t ⟶ SmallFamily.algebra) :
        onFamily G k g (onFamily G k e.inv y) = onFamily G k g (onFamily G k e.inv y') := by
      rw [← onFamily_comp, ← onFamily_comp, ha]
    have hm' (g : t ⟶ smallModule) :
        onFamily G k g (onFamily G k e.inv y) = onFamily G k g (onFamily G k e.inv y') := by
      rw [← onFamily_comp, ← onFamily_comp, hm]
    obtain rfl | rfl | rfl | rfl := ht
    · exact (hG.subsingleton k).elim _ _
    · exact (onFamily_id G k _).symm.trans ((ha' (𝟙 _)).trans (onFamily_id G k _))
    · exact (onFamily_id G k _).symm.trans ((hm' (𝟙 _)).trans (onFamily_id G k _))
    · exact (hG.bijective k).1 (Prod.ext (ha' _) (hm' _))
  have h := congrArg (onFamily G k e.hom) key
  rwa [← onFamily_comp, ← onFamily_comp, e.inv_hom_id, onFamily_id, onFamily_id] at h

/-- A natural map to a split functor is determined by its values at the two colours. -/
theorem IsSplit.hom_ext (hG : IsSplit G) {θ θ' : F ⟶ G}
    (ha : ∀ k, θ.app (SmallFamily.algebra, k) = θ'.app (SmallFamily.algebra, k))
    (hm : ∀ k, θ.app (smallModule, k) = θ'.app (smallModule, k)) : θ = θ' := by
  refine NatTrans.ext (funext fun ⟨s, k⟩ => ConcreteCategory.hom_ext _ _ fun x =>
    hG.ext (fun g => ?_) fun g => ?_)
  · exact (NatTrans.naturality_apply θ _ x).symm.trans
      ((ConcreteCategory.congr_hom (ha k) (onFamily F k g x)).trans
        (NatTrans.naturality_apply θ' _ x))
  · exact (NatTrans.naturality_apply θ _ x).symm.trans
      ((ConcreteCategory.congr_hom (hm k) (onFamily F k g x)).trans
        (NatTrans.naturality_apply θ' _ x))

/-- **Maps at the two colours that respect the unit and the action extend to a natural map.** -/
theorem IsSplit.exists_hom (hG : IsSplit G)
    (α : ∀ k, F.obj (SmallFamily.algebra, k) → G.obj (SmallFamily.algebra, k))
    (β : ∀ k, F.obj (smallModule, k) → G.obj (smallModule, k))
    (hα : ∀ {k l : K} (f : k ⟶ l) x, α l (F.map (𝟙 _ ×ₘ f) x) = G.map (𝟙 _ ×ₘ f) (α k x))
    (hβ : ∀ {k l : K} (f : k ⟶ l) x, β l (F.map (𝟙 _ ×ₘ f) x) = G.map (𝟙 _ ×ₘ f) (β k x))
    (hu : ∀ k x y, α k (onFamily F k unit x) = onFamily G k unit y)
    (ha : ∀ k x y, onFamily G k toAlgebra y = α k (onFamily F k toAlgebra x) →
      onFamily G k projection y = β k (onFamily F k projection x) →
        onFamily G k action y = β k (onFamily F k action x)) :
    ∃ θ : F ⟶ G, (∀ k, θ.app (SmallFamily.algebra, k) = ↾α k) ∧
      ∀ k, θ.app (smallModule, k) = ↾β k := by
  have hu' {s : SmallFamily.{u}} {k : K} (x : F.obj (s, k)) (y : G.obj (s, k)) :
      onFamily G k (toEmpty s ≫ unit) y = α k (onFamily F k (toEmpty s ≫ unit) x) := by
    rw [onFamily_comp, onFamily_comp, hu]
  have key : ∀ s k (x : F.obj (s, k)), ∃ y : G.obj (s, k),
      (∀ g : s ⟶ SmallFamily.algebra, onFamily G k g y = α k (onFamily F k g x)) ∧
        ∀ g : s ⟶ smallModule, onFamily G k g y = β k (onFamily F k g x) := fun s k x => by
    obtain ⟨t, ht, ⟨e⟩⟩ := exists_iso_standard s
    obtain ⟨y, hy, hy'⟩ : ∃ y : G.obj (t, k),
        (∀ g : t ⟶ SmallFamily.algebra, onFamily G k g y =
          α k (onFamily F k g (onFamily F k e.inv x))) ∧
        ∀ g : t ⟶ smallModule, onFamily G k g y =
          β k (onFamily F k g (onFamily F k e.inv x)) := by
      generalize onFamily F k e.inv x = x'
      obtain rfl | rfl | rfl | rfl := ht
      · refine ⟨(hG.nonempty k).some, fun g => ?_, fun g => ?_⟩
        · obtain rfl : g = toEmpty _ ≫ unit :=
            hom_ext_of_isWithoutAlgebra (fun i => Fin.elim0 i) _ _
          exact hu' _ _
        · exact (exists_modulePoint g).elim fun i _ => Fin.elim0 i
      · refine ⟨α k x', fun g => ?_, fun g => ?_⟩
        · obtain rfl | rfl := eq_id_or_unit g
          · rw [onFamily_id, onFamily_id]
          · exact hu' _ _
        · exact (exists_modulePoint g).elim fun i hi => absurd hi id
      · refine ⟨β k x', fun g => ?_, fun g => ?_⟩
        · obtain rfl : g = toEmpty _ ≫ unit :=
            hom_ext_of_isWithoutAlgebra (fun _ => Set.mem_univ _) _ _
          exact hu' _ _
        · obtain rfl : g = 𝟙 _ := hom_ext_of_isWithoutAlgebra (fun _ => Set.mem_univ _) _ _
          rw [onFamily_id, onFamily_id]
      · obtain ⟨y, hy⟩ := (hG.bijective k).2 (α k (onFamily F k toAlgebra x'),
          β k (onFamily F k projection x'))
        have h₁ := congrArg Prod.fst hy
        have h₂ := congrArg Prod.snd hy
        refine ⟨y, fun g => ?_, fun g => ?_⟩
        · obtain rfl | rfl := eq_toAlgebra_or_unit g
          · exact h₁
          · exact hu' _ _
        · obtain rfl | rfl := eq_projection_or_action g
          · exact h₂
          · exact ha k x' y h₁ h₂
    have hx {r : SmallFamily.{u}} (g : s ⟶ r) :
        onFamily F k (e.hom ≫ g) (onFamily F k e.inv x) = onFamily F k g x := by
      rw [← onFamily_comp, e.inv_hom_id_assoc]
    refine ⟨onFamily G k e.hom y, fun g => ?_, fun g => ?_⟩
    · rw [← onFamily_comp, hy, hx]
    · rw [← onFamily_comp, hy', hx]
  choose θ hθ hθ' using key
  refine ⟨{ app := fun x => ↾θ x.1 x.2, naturality := fun ⟨s, k⟩ ⟨t, l⟩ f =>
    ConcreteCategory.hom_ext _ _ fun x => hG.ext (fun g => ?_) fun g => ?_ },
      fun k => ConcreteCategory.hom_ext _ _ fun x => ?_,
      fun k => ConcreteCategory.hom_ext _ _ fun x => ?_⟩
  · change onFamily G l g (θ t l (F.map f x)) = onFamily G l g (G.map f (θ s k x))
    rw [hθ, onFamily_map, onFamily_map, hα, hθ]
  · change onFamily G l g (θ t l (F.map f x)) = onFamily G l g (G.map f (θ s k x))
    rw [hθ', onFamily_map, onFamily_map, hβ, hθ']
  · have h := hθ _ k x (𝟙 _)
    rwa [onFamily_id, onFamily_id] at h
  · have h := hθ' _ k x (𝟙 _)
    rwa [onFamily_id, onFamily_id] at h

end FurtherNotions.SetEndomorphisms

end
