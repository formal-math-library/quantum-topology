import Canon.Lemmas.InfinityCat.FamilyValues

/-!
# Diagrams on a chain that extend a family

Let a coherent family be given on a simplicial subset of a nerve and let the chains of paths in a
chain of the category that avoid the first vertex have known vertices.  Then a coherent diagram on
the chain extending the family is the same as values on the chains of paths from the first vertex
that are compatible with the operators, agree with the known ones and absorb a known last part.

## Main definitions and results

* `CoherentNerve.Chains.pull`: a chain of paths between images, pulled back along an embedding;
* `CoherentNerve.Family.exists_diagram`: the diagrams extending a family.
-/

universe v u

open CategoryTheory Simplicial SimplicialCategory Opposite

namespace CoherentNerve

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]

/-- Simplices of one mapping object that are equal with their ends are equal. -/
theorem eq_of_sigma_eq {X Y : C} {d : SimplexCategoryᵒᵖ} {p q : (sHom X Y).obj d}
    (h : (⟨X, Y, p⟩ : Σ X Y : C, (sHom X Y).obj d) = ⟨X, Y, q⟩) : p = q :=
  eq_of_heq (Sigma.mk.inj_iff.1 (eq_of_heq (Sigma.mk.inj_iff.1 h).2)).2

/-- Simplices that are equal with their ends restrict equally. -/
theorem sigma_map_congr {X Y X' Y' : C} {d d' : SimplexCategoryᵒᵖ} {p : (sHom X Y).obj d}
    {p' : (sHom X' Y').obj d} (θ : d ⟶ d')
    (h : (⟨X, Y, p⟩ : Σ X Y : C, (sHom X Y).obj d) = ⟨X', Y', p'⟩) :
    (⟨X, Y, (sHom X Y).map θ p⟩ : Σ X Y : C, (sHom X Y).obj d') =
      ⟨X', Y', (sHom X' Y').map θ p'⟩ :=
  congrArg (fun w : Σ X Y : C, (sHom X Y).obj d =>
    (⟨w.1, w.2.1, (sHom w.1 w.2.1).map θ w.2.2⟩ : Σ X Y : C, (sHom X Y).obj d')) h

namespace Chains

variable {J K : Type v} [LinearOrder J] [LinearOrder K]

/-- The only vertex of an identity is its end. -/
theorem support_id (a : J) (d : SimplexCategoryᵒᵖ) : support (id a d) = {a} := by
  ext v
  exact ⟨fun ⟨_, hl⟩ => hl, fun h => ⟨0, h⟩⟩

/-- The vertices lie before the last. -/
theorem mem_support_le {a b v : J} {d : SimplexCategoryᵒᵖ} {s : (Chains a b).obj d}
    (h : v ∈ support s) : v ≤ b :=
  let ⟨l, hl⟩ := h; (s.obj l).le_right v hl

/-- The chain of paths before an embedding of one between two images. -/
def pull (f : K ↪o J) {i j : K} {d : SimplexCategoryᵒᵖ} (s : (Chains (f i) (f j)).obj d) :
    (Chains i j).obj d where
  obj l :=
    { I := f ⁻¹' (s.obj l).I
      left := (s.obj l).left
      right := (s.obj l).right
      left_le := fun _ hx => f.le_iff_le.1 ((s.obj l).left_le _ hx)
      le_right := fun _ hx => f.le_iff_le.1 ((s.obj l).le_right _ hx) }
  map g := ⟨⟨⟨Set.preimage_mono (path_subset (s.map g))⟩⟩⟩
  map_id _ := InducedCategory.hom_ext (Subsingleton.elim _ _)
  map_comp _ _ := InducedCategory.hom_ext (Subsingleton.elim _ _)

/-- Pulling back an image gives the chain. -/
theorem pull_push (f : K ↪o J) {i j : K} {d : SimplexCategoryᵒᵖ} (t : (Chains i j).obj d) :
    pull f (push f.toOrderHom t) = t :=
  ext fun _ => Set.preimage_image_eq _ f.injective

/-- A chain whose vertices are images is the image of its pullback. -/
theorem push_pull (f : K ↪o J) {i j : K} {d : SimplexCategoryᵒᵖ}
    (s : (Chains (f i) (f j)).obj d) (hs : support s ⊆ Set.range f) :
    push f.toOrderHom (pull f s) = s :=
  ext fun l => Set.image_preimage_eq_of_subset fun _ hx => hs ⟨l, hx⟩

/-- Pushing forward commutes with the simplicial operators. -/
theorem push_map (f : K →o J) {i j : K} {d d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d')
    (t : (Chains i j).obj d) :
    push f ((Chains i j).map θ t) = (Chains (f i) (f j)).map θ (push f t) :=
  ext fun _ => rfl

/-- Pushing forward respects composition. -/
theorem push_comp (f : K →o J) {i e j : K} {d : SimplexCategoryᵒᵖ} (s : (Chains i e).obj d)
    (t : (Chains e j).obj d) : push f (comp s t) = comp (push f s) (push f t) :=
  ext fun _ => Set.image_union f _ _

end Chains

variable {Q : Type (max u v)} [Category.{max u v} Q]

namespace Family

variable {A : (nerve Q).Subcomplex} {obj : Q → C} (F : Family A obj) {r : ℕ}
  {x : ComposableArrows Q r}

/-- The value on an identity is the identity. -/
theorem value_id {i : ULift.{v} (Fin (r + 1))} {d : SimplexCategoryᵒᵖ}
    (h : IsKnown A x (Chains.id i d)) : F.value x (Chains.id i d) h = sId _ d :=
  (congrArg (sCast _ _) (F.app_id _ i d)).trans (sCast_sId _ d)

/-- The values at equal chains agree. -/
theorem sigma_value_congr {x' : ComposableArrows Q r} (e : x = x') {i j : ULift.{v} (Fin (r + 1))}
    {d : SimplexCategoryᵒᵖ} (s : (Chains i j).obj d) (h : IsKnown A x s) (h' : IsKnown A x' s) :
    (⟨_, _, F.value x s h⟩ : Σ X Y : C, (sHom X Y).obj d) = ⟨_, _, F.value x' s h'⟩ := by
  subst e
  rfl

/-- On a face in `A` every chain of paths is known. -/
theorem isKnown_push_of_mem {l : ℕ} {h : ⦋l⦌ ⟶ ⦋r⦌}
    (hh : x.whiskerLeft (SimplexCategory.toCat.map h).toFunctor ∈ A.obj (op ⦋l⦌))
    {i j : ULift.{v} (Fin (l + 1))} {d : SimplexCategoryᵒᵖ} (s : (Chains i j).obj d) :
    IsKnown A x (Chains.push (vertexMap h) s) :=
  (isKnown_push_iff h s).2 fun _ g _ => A.map g.op hh

/-- The value on an image in a face in `A` is the value of the family. -/
theorem sigma_value_push {l : ℕ} {h : ⦋l⦌ ⟶ ⦋r⦌}
    (hh : x.whiskerLeft (SimplexCategory.toCat.map h).toFunctor ∈ A.obj (op ⦋l⦌))
    {i j : ULift.{v} (Fin (l + 1))} {d : SimplexCategoryᵒᵖ} (s : (Chains i j).obj d)
    (hs : IsKnown A x (Chains.push (vertexMap h) s)) :
    (⟨_, _, F.value x _ hs⟩ : Σ X Y : C, (sHom X Y).obj d) = ⟨_, _, F.app ⟨_, hh⟩ i j d s⟩ := by
  refine (F.value_push h s hs).trans ?_
  rw [F.value_of_mem s _ hh]

/-- Values on the chains from the first vertex that extend the family and absorb known parts
give a diagram on the chain. -/
theorem exists_diagram (z : ULift.{v} (Fin (r + 1))) (hbot : ∀ i, z ≤ i)
    (hz : ∀ {i j d} (s : (Chains i j).obj d), z ∉ Chains.support s → IsKnown A x s)
    (hzz : ∀ d, IsKnown A x (Chains.id z d))
    (v : ∀ j d, (Chains z j).obj d →
      (sHom (obj (x.obj z.down)) (obj (x.obj j.down))).obj d)
    (v_map : ∀ j {d d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d') (s : (Chains z j).obj d),
      v j d' ((Chains z j).map θ s) = (sHom _ _).map θ (v j d s))
    (v_known : ∀ j d s (h : IsKnown A x s), v j d s = F.value x s h)
    (v_comp : ∀ e j d (s : (Chains z e).obj d) (u : (Chains e j).obj d) (hu : IsKnown A x u),
      e ≠ z → v j d (Chains.comp s u) = sComp (v e d s) (F.value x u hu)) :
    ∃ T : Diagram fun i : ULift.{v} (Fin (r + 1)) => obj (x.obj i.down),
      (∀ j d s, T.app z j d s = v j d s) ∧
        ∀ i j d s (h : IsKnown A x s), T.app i j d s = F.value x s h := by
  classical
  have hne : ∀ {i j d} (s : (Chains i j).obj d), i ≠ z → z ∉ Chains.support s := fun s hi h =>
    hi (le_antisymm (Chains.le_of_mem_support h) (hbot _))
  let app : ∀ (i j : ULift.{v} (Fin (r + 1))) d, (Chains i j).obj d →
      (sHom (obj (x.obj i.down)) (obj (x.obj j.down))).obj d := fun i j d s =>
    if hi : i = z then
      sCast (congrArg (fun i => obj (x.obj i.down)) hi.symm) rfl (v j d (hi ▸ s))
    else F.value x s (hz s (hne s hi))
  have hv : ∀ j d s, app z j d s = v j d s := fun j d s => dif_pos rfl
  have hk : ∀ i j d s (h : IsKnown A x s), app i j d s = F.value x s h := fun i j d s h => by
    by_cases hi : i = z
    · subst hi
      rw [hv, v_known]
    · exact dif_neg hi
  refine ⟨⟨app, fun i j d d' θ s => ?_, fun i d => ?_, fun i e j d s t => ?_⟩, hv, hk⟩
  · by_cases hi : i = z
    · subst hi
      rw [hv, hv, v_map]
    · rw [hk _ _ _ _ (hz _ (hne _ hi)), hk _ _ _ _ (hz _ (hne _ hi))]
      exact F.value_map θ s _
  · by_cases hi : i = z
    · subst hi
      rw [hk _ _ _ _ (hzz d), F.value_id]
    · rw [hk _ _ _ _ (hz _ (hne _ hi)), F.value_id]
  · by_cases hi : i = z
    · subst hi
      by_cases he : e = i
      · subst he
        rw [Chains.eq_id s, Chains.id_comp, hk _ _ _ (Chains.id e d) (hzz d), F.value_id, sId_comp]
      · rw [hv, hv, v_comp e j d s t (hz t (hne t he)) he,
          hk _ _ _ _ (hz t (hne t he))]
    · have he : e ≠ z := fun he => hi (le_antisymm (he ▸ Chains.le_of_chain s) (hbot i))
      rw [hk _ _ _ _ (hz _ (hne _ hi)), hk _ _ _ s (hz _ (hne _ hi)),
        hk _ _ _ t (hz _ (hne _ he))]
      exact F.value_comp s t _ _ _

end Family

end CoherentNerve
