import Canon.Lemmas.InfinityCat.FamilyExtension

/-!
# Images of coherent families and of their values

A simplicial functor carries a coherent family to a coherent family, and carries values and split
values to values of any family on a larger simplicial subset that extends the image.

## Main definitions and results

* `CoherentNerve.Family.image`, with `toMap_image`;
* `CoherentNerve.Family.map_app_value`, `CoherentNerve.Family.map_app_splitValue`;
* `CoherentNerve.Family.splitValue_of_known`, `CoherentNerve.Family.sigma_splitValue_push`.
-/

universe v u

open CategoryTheory Simplicial SimplicialCategory Opposite

namespace CoherentNerve

variable {C D : Type u} [Category.{v} C] [SimplicialCategory C] [Category.{v} D]
  [SimplicialCategory D] {Q : Type (max u v)} [Category.{max u v} Q]

/-- A simplicial functor commutes with identity simplices. -/
theorem map_app_sId (G : EnrichedFunctor SSet.{v} C D) (X : C) (d : SimplexCategoryᵒᵖ) :
    (G.map X X).app d (sId X d) = sId (G.obj X) d :=
  congrArg (fun φ => φ.app d PUnit.unit) (G.map_id X)

/-- Simplices that are equal with their ends have equal images. -/
theorem sigma_map_app_congr (G : EnrichedFunctor SSet.{v} C D) {X Y X' Y' : C}
    {d : SimplexCategoryᵒᵖ} {p : (sHom X Y).obj d} {p' : (sHom X' Y').obj d}
    (h : (⟨X, Y, p⟩ : Σ X Y : C, (sHom X Y).obj d) = ⟨X', Y', p'⟩) :
    (⟨G.obj X, G.obj Y, (G.map X Y).app d p⟩ : Σ X Y : D, (sHom X Y).obj d) =
      ⟨G.obj X', G.obj Y', (G.map X' Y').app d p'⟩ :=
  congrArg (fun w : Σ X Y : C, (sHom X Y).obj d =>
    (⟨G.obj w.1, G.obj w.2.1, (G.map w.1 w.2.1).app d w.2.2⟩ : Σ X Y : D, (sHom X Y).obj d)) h

namespace Family

variable {A A' : (nerve Q).Subcomplex} {obj : Q → C}

/-- The image of a family under a simplicial functor. -/
noncomputable def image (F : Family A obj) (G : EnrichedFunctor SSet.{v} C D) :
    Family A fun p => G.obj (obj p) where
  app x i j d s := (G.map _ _).app d (F.app x i j d s)
  app_map x i j d d' θ s :=
    (congrArg _ (F.app_map x i j θ s)).trans (NatTrans.naturality_apply (G.map _ _) θ _)
  app_id x i d := (congrArg _ (F.app_id x i d)).trans (map_app_sId G _ d)
  app_comp x i e j d s t := (congrArg _ (F.app_comp x i e j d s t)).trans (map_app_sComp G _ _)
  app_face f x i j d s := congrArg _ (F.app_face f x i j d s)

/-- The map of the image is the map followed by the map of nerves of the functor. -/
theorem toMap_image (F : Family A obj) (G : EnrichedFunctor SSet.{v} C D) :
    (F.image G).toMap = F.toMap ≫ mapOfEnriched G :=
  (F.image G).toMap_eq _ fun _ _ _ _ _ => rfl

variable (F : Family A obj) (G : EnrichedFunctor SSet.{v} C D)
  (T : Family A' fun p => G.obj (obj p))
  (hAA' : A ≤ A')
  (hT : ∀ {n : ℕ} (x : A.obj (op ⦋n⦌)) (i j : ULift.{v} (Fin (n + 1))) (d : SimplexCategoryᵒᵖ)
    (s : (Chains i j).obj d),
    (G.map _ _).app d (F.app x i j d s) = T.app ⟨x.1, hAA' _ x.2⟩ i j d s)
  {r : ℕ} {x : ComposableArrows Q r} (hx : x ∈ A'.obj (op ⦋r⦌))

include hT in
/-- The image of a value is the value of a family that extends the image. -/
theorem map_app_value {i j : ULift.{v} (Fin (r + 1))} {d : SimplexCategoryᵒᵖ}
    (s : (Chains i j).obj d) (hs : IsKnown A x s) :
    (G.map _ _).app d (F.value x s hs) = T.app ⟨x, hx⟩ i j d s := by
  obtain ⟨f, hf, hf'⟩ := Chains.exists_retraction s
  have hs' : IsKnown A' x s := fun _ g _ => A'.map g.op hx
  apply eq_of_sigma_eq
  refine (sigma_map_app_congr G (F.sigma_value s hs f hf' (hs r f hf))).trans ?_
  refine (congrArg (fun p => (⟨_, _, p⟩ : Σ X Y : D, (sHom X Y).obj d))
    (hT ⟨_, hs r f hf⟩ i j d s)).trans ?_
  refine ((T.sigma_value s hs' f hf' (A'.map f.op hx)).symm).trans ?_
  rw [T.value_of_mem s hs' hx]

include hT in
/-- The image of a split value is the value of a family that extends the image. -/
theorem map_app_splitValue {i j : ULift.{v} (Fin (r + 1))} {d : SimplexCategoryᵒᵖ}
    (s : (Chains i j).obj d) (hs : IsSplit A x s) :
    (G.map _ _).app d (F.splitValue x s hs) = T.app ⟨x, hx⟩ i j d s := by
  obtain ⟨e, s₁, s₂, rfl, h₁, h₂⟩ := hs
  refine (congrArg _ (F.splitValue_comp s₁ s₂ h₁ h₂ _)).trans ?_
  rw [map_app_sComp, F.map_app_value G T hAA' hT hx s₁ h₁,
    F.map_app_value G T hAA' hT hx s₂ h₂]
  exact (T.app_comp ⟨x, hx⟩ i e j d s₁ s₂).symm

omit hAA' in
/-- The split value at known vertices is the value. -/
theorem splitValue_of_known {i j : ULift.{v} (Fin (r + 1))} {d : SimplexCategoryᵒᵖ}
    (s : (Chains i j).obj d) (hs : IsKnown A x s) (hs' : IsSplit A x s) :
    F.splitValue x s hs' = F.value x s hs := by
  have h₁ : IsKnown A x (Chains.id i d) := hs.mono fun v hv => by
    rw [Chains.support_id] at hv
    exact (show v = i from hv) ▸ Chains.left_mem_support s
  have key : ∀ (t : (Chains i j).obj d) (ht : IsSplit A x t),
      t = Chains.comp (Chains.id i d) s →
        F.splitValue x t ht = sComp (F.value x _ h₁) (F.value x s hs) := by
    rintro t ht rfl
    exact F.splitValue_comp _ _ h₁ hs ht
  rw [key s hs' (Chains.id_comp s).symm, F.value_id, sId_comp]

/-- The split value on an image is the split value in the pulled back chain. -/
theorem sigma_splitValue_push {l : ℕ} (g : ⦋l⦌ ⟶ ⦋r⦌) {i j : ULift.{v} (Fin (l + 1))}
    {d : SimplexCategoryᵒᵖ} (s : (Chains i j).obj d)
    (h : IsSplit A x (Chains.push (vertexMap g) s))
    (h' : IsSplit A (x.whiskerLeft (SimplexCategory.toCat.map g).toFunctor) s) :
    (⟨_, _, F.splitValue x _ h⟩ : Σ X Y : C, (sHom X Y).obj d) =
      ⟨_, _, F.splitValue _ s h'⟩ := by
  obtain ⟨e, s₁, s₂, rfl, h₁, h₂⟩ := h'
  have e' := Chains.push_comp (vertexMap g) s₁ s₂
  revert h
  rw [e']
  intro h
  refine Eq.trans (congrArg (fun p => (⟨_, _, p⟩ : Σ X Y : C, (sHom X Y).obj d))
    (F.splitValue_comp _ _ ((isKnown_push_iff g s₁).2 h₁) ((isKnown_push_iff g s₂).2 h₂) h)) ?_
  refine Eq.trans ?_ (congrArg (fun p => (⟨_, _, p⟩ : Σ X Y : C, (sHom X Y).obj d))
    (F.splitValue_comp s₁ s₂ h₁ h₂ _)).symm
  exact sigma_sComp_congr (F.value_push g s₁ _) (F.value_push g s₂ _)

end Family

end CoherentNerve
