import Canon.Lemmas.InfinityCat.NerveColimit
import Canon.Lemmas.InfinityCat.TruthValuesMonoidal

/-!
# Uniqueness of associated functors over the nerve of a functor

For the map of nerves induced by a functor `P : E ⥤ B`, a functor associated to the edge of a
morphism `f : b ⟶ b'` of `B` is unique up to natural isomorphism.  The fibres of the nerve of
`P` over `b` and `b'` being given as nerves of categories `J` and `J'`, every associated
functor is the nerve of a functor `J ⥤ J'`, and any two such functors are naturally
isomorphic, because two coCartesian morphisms with the same source over the same morphism
differ by a unique isomorphism of their targets.

## Main results

* `InfinityCat.exists_iso_of_coCartesian`: two coCartesian morphisms with the same source
  and the same image have isomorphic targets.
* `InfinityCat.exists_map_eq_of_fibre`, `InfinityCat.faithful_of_fibre`,
  `InfinityCat.obj_injective_of_fibre`: a functor through which the nerve of a category is a
  fibre of the nerve of `P` is injective on objects, faithful, and full onto the morphisms
  over identities.
* `InfinityCat.exists_iso_of_isAssociatedFunctor`: every functor associated to the edge of
  `f` is the nerve of a functor naturally isomorphic to a given one that comes with a
  coCartesian natural transformation over `f`.
-/

universe v u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

variable {J J' E B : Type u} [Category.{v} J] [Category.{v} J'] [Category.{v} E]
  [Category.{v} B]

/-- The constant map at the vertex of an object `b` sends every edge to the edge of the
identity of `b`. -/
theorem const_app_one_eq_mk₁_id {X : SSet.{max u v}} (b : B) (x : X _⦋1⦌) :
    (const (nerveEquiv.symm b) : X ⟶ nerve B).app (op ⦋1⦌) x = ComposableArrows.mk₁ (𝟙 b) := by
  refine ComposableArrows.ext₁ rfl rfl ?_
  change 𝟙 b = 𝟙 _ ≫ 𝟙 b ≫ 𝟙 _
  rw [Category.id_comp, Category.id_comp]

/-- If the map of a natural transformation `θ`, followed by the nerve of `P`, is the
projection to `Δ[1]` followed by the edge of a morphism `f`, then the components of `θ` lie
over `f`. -/
theorem mk₁_map_app_eq_of_nerveHomotopy_comp {G₀ G₁ : J ⥤ E} (θ : G₀ ⟶ G₁) (P : E ⥤ B)
    {b b' : B} (f : b ⟶ b')
    (h : nerveHomotopy θ ≫ nerveMap P =
      snd _ _ ≫ SSet.yonedaEquiv.symm (ComposableArrows.mk₁ f : (nerve B) _⦋1⦌)) (j : J) :
    ComposableArrows.mk₁ (P.map (θ.app j)) = ComposableArrows.mk₁ f := by
  have h1 := congrArg
    (fun φ => SSet.yonedaEquiv (lift (const (nerveEquiv.symm j)) (𝟙 Δ[1]) ≫ φ)) h
  have h2 : lift (const (nerveEquiv.symm j)) (𝟙 Δ[1]) ≫ snd (nerve J) Δ[1] ≫
      (SSet.yonedaEquiv (X := nerve B)).symm (ComposableArrows.mk₁ f) =
        (SSet.yonedaEquiv (X := nerve B)).symm (ComposableArrows.mk₁ f) := by
    rw [lift_snd_assoc, Category.id_comp]
  exact (nerveMap_app_mk₁ P _).symm.trans
    ((congrArg ((nerveMap P).app _) (component_nerveHomotopy θ j)).symm.trans
      ((component_comp _ _ _).symm.trans (h1.trans
        ((congrArg SSet.yonedaEquiv h2).trans (Equiv.apply_symm_apply _ _)))))


/-- Two coCartesian morphisms with the same source and the same image, up to an equality of
the images of their targets, have isomorphic targets: there is an isomorphism between the
targets, compatible with the two morphisms, whose image is that equality. -/
theorem exists_iso_of_coCartesian (P : E ⥤ B) {x y y' : E} (t : x ⟶ y) (t' : x ⟶ y')
    (ht : ∀ ⦃z : E⦄ (g : x ⟶ z) (w : P.obj y ⟶ P.obj z), P.map t ≫ w = P.map g →
      ∃! h : y ⟶ z, P.map h = w ∧ t ≫ h = g)
    (ht' : ∀ ⦃z : E⦄ (g : x ⟶ z) (w : P.obj y' ⟶ P.obj z), P.map t' ≫ w = P.map g →
      ∃! h : y' ⟶ z, P.map h = w ∧ t' ≫ h = g)
    (hy : P.obj y = P.obj y') (htt' : P.map t ≫ eqToHom hy = P.map t') :
    ∃ u : y ≅ y', t ≫ u.hom = t' ∧ P.map u.hom = eqToHom hy ∧
      P.map u.inv = eqToHom hy.symm := by
  obtain ⟨a, ⟨ha₁, ha₂⟩, -⟩ := ht t' (eqToHom hy) htt'
  obtain ⟨c, ⟨hc₁, hc₂⟩, -⟩ := ht' t (eqToHom hy.symm) (by
    rw [← htt', Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id])
  refine ⟨⟨a, c, ?_, ?_⟩, ha₂, ha₁, hc₁⟩
  · refine (ht t (𝟙 _) (Category.comp_id _)).unique ⟨?_, ?_⟩ ⟨P.map_id y, Category.comp_id t⟩
    · rw [P.map_comp, ha₁, hc₁, eqToHom_trans, eqToHom_refl]
    · rw [← Category.assoc, ha₂, hc₂]
  · refine (ht' t' (𝟙 _) (Category.comp_id _)).unique ⟨?_, ?_⟩
      ⟨P.map_id y', Category.comp_id t'⟩
    · rw [P.map_comp, ha₁, hc₁, eqToHom_trans, eqToHom_refl]
    · rw [← Category.assoc, hc₂, ha₂]

/-- Two morphisms out of the target of a coCartesian morphism `t` with the same image and
the same composite with `t` are equal. -/
theorem hom_ext_of_coCartesian (P : E ⥤ B) {x y z : E} (t : x ⟶ y)
    (ht : ∀ ⦃z : E⦄ (g : x ⟶ z) (w : P.obj y ⟶ P.obj z), P.map t ≫ w = P.map g →
      ∃! h : y ⟶ z, P.map h = w ∧ t ≫ h = g)
    {h₁ h₂ : y ⟶ z} (hP : P.map h₁ = P.map h₂) (hc : t ≫ h₁ = t ≫ h₂) : h₁ = h₂ :=
  (ht (t ≫ h₂) (P.map h₂) (P.map_comp t h₂).symm).unique ⟨hP, hc⟩ ⟨rfl, rfl⟩

/-- If the nerve of `J'` is a fibre of the nerve of `P` through a functor `G'`, then the nerve
of `G'` followed by the nerve of `P` is constant. -/
theorem nerveMap_comp_nerveMap_eq_const_of_fibre (P : E ⥤ B) {b' : B} {G' : J' ⥤ E}
    (e' : nerve J' ≅ (fibre (nerveMap P) (nerveEquiv.symm b') : SSet.{max u v}))
    (he' : e'.hom ≫ (fibre (nerveMap P) (nerveEquiv.symm b')).ι = nerveMap G') :
    nerveMap G' ≫ nerveMap P = const (nerveEquiv.symm b') :=
  (congrArg (· ≫ nerveMap P) he').symm.trans ((Category.assoc _ _ _).trans
    ((congrArg (e'.hom ≫ ·) (fibre_ι_comp (nerveMap P) (nerveEquiv.symm b'))).trans
      (comp_const _ _)))

/-- If the nerve of a functor `G'` followed by the nerve of `P` is constant at `b'`, then `P`
sends the objects in the image of `G'` to `b'` and the morphisms in the image of `G'` to
identities, up to these equalities. -/
theorem exists_map_map_eq_eqToHom (P : E ⥤ B) {b' : B} {G' : J' ⥤ E}
    (hG' : nerveMap G' ≫ nerveMap P = const (nerveEquiv.symm b')) {y₁ y₂ : J'}
    (w : y₁ ⟶ y₂) :
    ∃ (h₁ : P.obj (G'.obj y₁) = b') (h₂ : P.obj (G'.obj y₂) = b'),
      P.map (G'.map w) = eqToHom (h₁.trans h₂.symm) := by
  have h := congrArg (fun φ => φ.app (op ⦋1⦌) (ComposableArrows.mk₁ w)) hG'
  obtain ⟨h₁, h₂, h₃⟩ := (mk₁_eq_mk₁_iff _ _).1
    ((nerveMap_app_mk₁ P _).symm.trans ((congrArg ((nerveMap P).app _)
      (nerveMap_app_mk₁ G' w)).symm.trans (h.trans (const_app_one_eq_mk₁_id b' _))))
  exact ⟨h₁, h₂, h₃.trans (by rw [Category.id_comp, eqToHom_trans])⟩

/-- If the nerve of `J'` is a fibre of the nerve of `P` through a functor `G'`, then the nerve
of `G'` is injective on simplices. -/
theorem nerveMap_app_injective_of_fibre (P : E ⥤ B) {b' : B} {G' : J' ⥤ E}
    (e' : nerve J' ≅ (fibre (nerveMap P) (nerveEquiv.symm b') : SSet.{max u v}))
    (he' : e'.hom ≫ (fibre (nerveMap P) (nerveEquiv.symm b')).ι = nerveMap G')
    (Δ : SimplexCategoryᵒᵖ) : Function.Injective ((nerveMap G').app Δ) := by
  have : Mono (nerveMap G') := he' ▸ mono_comp _ _
  exact (mono_iff_injective _).1 ((NatTrans.mono_iff_mono_app _).1 this Δ)

/-- If the nerve of `J'` is a fibre of the nerve of `P` through a functor `G'`, then `G'` is
injective on objects. -/
theorem obj_injective_of_fibre (P : E ⥤ B) {b' : B} {G' : J' ⥤ E}
    (e' : nerve J' ≅ (fibre (nerveMap P) (nerveEquiv.symm b') : SSet.{max u v}))
    (he' : e'.hom ≫ (fibre (nerveMap P) (nerveEquiv.symm b')).ι = nerveMap G') :
    Function.Injective G'.obj := fun y₁ y₂ h =>
  congrArg (fun s : ComposableArrows J' 0 => s.obj 0)
    (nerveMap_app_injective_of_fibre P e' he' _
      ((nerveMap_app_mk₀ G' y₁).trans ((congrArg ComposableArrows.mk₀ h).trans
        (nerveMap_app_mk₀ G' y₂).symm)))

/-- If the nerve of `J'` is a fibre of the nerve of `P` through a functor `G'`, then `G'` is
faithful. -/
theorem faithful_of_fibre (P : E ⥤ B) {b' : B} {G' : J' ⥤ E}
    (e' : nerve J' ≅ (fibre (nerveMap P) (nerveEquiv.symm b') : SSet.{max u v}))
    (he' : e'.hom ≫ (fibre (nerveMap P) (nerveEquiv.symm b')).ι = nerveMap G') :
    G'.Faithful where
  map_injective {y₁ y₂} v v' h := by
    have h1 := nerveMap_app_injective_of_fibre P e' he' _
      ((nerveMap_app_mk₁ G' v).trans ((congrArg ComposableArrows.mk₁ h).trans
        (nerveMap_app_mk₁ G' v').symm))
    obtain ⟨_, _, h2⟩ := (mk₁_eq_mk₁_iff _ _).1 h1
    simpa using h2

/-- If the nerve of `J'` is the fibre over `b'` of the nerve of `P` through a functor `G'`,
then every morphism between objects in the image of `G'` that `P` sends to the identity of
`b'`, up to the equalities of objects, is in the image of `G'`. -/
theorem exists_map_eq_of_fibre (P : E ⥤ B) {b' : B} {G' : J' ⥤ E}
    (e' : nerve J' ≅ (fibre (nerveMap P) (nerveEquiv.symm b') : SSet.{max u v}))
    (he' : e'.hom ≫ (fibre (nerveMap P) (nerveEquiv.symm b')).ι = nerveMap G')
    {y₁ y₂ : J'} (u : G'.obj y₁ ⟶ G'.obj y₂) (h₁ : P.obj (G'.obj y₁) = b')
    (h₂ : P.obj (G'.obj y₂) = b') (hu : P.map u = eqToHom (h₁.trans h₂.symm)) :
    ∃ v : y₁ ⟶ y₂, G'.map v = u := by
  have hmem : ComposableArrows.mk₁ u ∈
      (fibre (nerveMap P) (nerveEquiv.symm b')).obj (op ⦋1⦌) := by
    refine (Subcomplex.mem_ofSimplex_obj_iff _ _).2 ⟨SimplexCategory.const _ _ 0, ?_⟩
    refine (const_app_one_eq_mk₁_id (X := nerve E) b' (ComposableArrows.mk₁ u)).trans
      (Eq.trans ?_ (nerveMap_app_mk₁ P u).symm)
    refine (mk₁_eq_mk₁_iff _ _).2 ⟨h₁.symm, h₂.symm, ?_⟩
    rw [hu, eqToHom_trans, eqToHom_trans, eqToHom_refl]
  obtain ⟨s, hs⟩ : ∃ s : (nerve J') _⦋1⦌, (nerveMap G').app _ s = ComposableArrows.mk₁ u := by
    refine ⟨e'.inv.app (op ⦋1⦌) ⟨ComposableArrows.mk₁ u, hmem⟩, ?_⟩
    rw [← he']
    exact congrArg Subtype.val (congrArg (fun φ => φ.app (op ⦋1⦌)
      (⟨ComposableArrows.mk₁ u, hmem⟩ :
        (fibre (nerveMap P) (nerveEquiv.symm b') : SSet.{max u v}) _⦋1⦌)) e'.inv_hom_id)
  obtain ⟨a, c, v, hv⟩ := ComposableArrows.mk₁_surjective s
  rw [hv, nerveMap_app_mk₁] at hs
  obtain ⟨ha, hc, h3⟩ := (mk₁_eq_mk₁_iff _ _).1 hs
  obtain rfl := obj_injective_of_fibre P e' he' ha
  obtain rfl := obj_injective_of_fibre P e' he' hc
  exact ⟨v, by simpa using h3⟩

/-- Functors associated to an edge of the nerve of `B`, for the nerve of a functor
`P : E ⥤ B`, are unique up to natural isomorphism: if the fibres of the nerve of `P` over `b`
and `b'` are the nerves of categories `J` and `J'` through functors `G` and `G'` to `E`, and
`θ` is a natural transformation from `G` to `Φ ⋙ G'` lying over `f : b ⟶ b'` whose components
give coCartesian edges, then every functor associated to the edge of `f` is the nerve of a
functor naturally isomorphic to `Φ`. -/
theorem exists_iso_of_isAssociatedFunctor (P : E ⥤ B) {b b' : B} (f : b ⟶ b')
    {G : J ⥤ E} {G' : J' ⥤ E} (Φ : J ⥤ J') (θ : G ⟶ Φ ⋙ G')
    (e : nerve J ≅ (fibre (nerveMap P) (nerveEquiv.symm b) : SSet.{max u v}))
    (he : e.hom ≫ (fibre (nerveMap P) (nerveEquiv.symm b)).ι = nerveMap G)
    (e' : nerve J' ≅ (fibre (nerveMap P) (nerveEquiv.symm b') : SSet.{max u v}))
    (he' : e'.hom ≫ (fibre (nerveMap P) (nerveEquiv.symm b')).ι = nerveMap G')
    (h : transformationFunctor θ ⋙ P =
      CategoryTheory.Prod.fst (Fin 2) J ⋙ ComposableArrows.mk₁ f)
    (hco : ∀ j, IsCoCartesianEdge (nerveMap P) (ComposableArrows.mk₁ (θ.app j)))
    {F : (fibre (nerveMap P) (nerveEquiv.symm b) : SSet.{max u v}) ⟶
      fibre (nerveMap P) (nerveEquiv.symm b')}
    (hF : IsAssociatedFunctor (nerveMap P) (nerve.edgeMk f) F) :
    ∃ Φ' : J ⥤ J', Nonempty (Φ' ≅ Φ) ∧ F = e.inv ≫ nerveMap Φ' ≫ e'.hom := by
  obtain ⟨H, ⟨hHp, hHco⟩, hH₀, hH₁⟩ := hF
  have hφ := nerveMap_functorOfNerveMap (e.hom ≫ F ≫ e'.inv)
  generalize functorOfNerveMap (e.hom ≫ F ≫ e'.inv) = Φ' at hφ
  have h₀ : ι₀ ≫ (e.hom ▷ Δ[1]) ≫ H = nerveMap G := by
    rw [← Category.assoc, ι₀_comp, Category.assoc, hH₀, he]
  have h₁ : ι₁ ≫ (e.hom ▷ Δ[1]) ≫ H = nerveMap (Φ' ⋙ G') := by
    rw [← Category.assoc, ι₁_comp, Category.assoc, hH₁, nerveMap_comp', hφ, ← he']
    simp
  have hθ' := eq_nerveHomotopy _ h₀ h₁
  generalize homotopyTransformation _ h₀ h₁ = θ' at hθ'
  have hover' : nerveHomotopy θ' ≫ nerveMap P =
      snd _ _ ≫ SSet.yonedaEquiv.symm (ComposableArrows.mk₁ f : (nerve B) _⦋1⦌) := by
    rw [← hθ', Category.assoc, hHp, whiskerRight_snd_assoc]
    rfl
  have hco' : ∀ j, IsCoCartesianEdge (nerveMap P) (ComposableArrows.mk₁ (θ'.app j)) := by
    intro j
    have hj := hHco (e.hom.app _ (nerveEquiv.symm j))
    have hk : lift (const (e.hom.app _ (nerveEquiv.symm j))) (𝟙 Δ[1]) ≫ H =
        lift (const (nerveEquiv.symm j)) (𝟙 Δ[1]) ≫ (e.hom ▷ Δ[1]) ≫ H := by
      rw [← Category.assoc, lift_whiskerRight]
      exact congrArg (fun c => lift c (𝟙 Δ[1]) ≫ H) (const_comp _ _).symm
    rwa [hk, hθ', component_nerveHomotopy] at hj
  have hm := mk₁_map_app_eq_of_nerveHomotopy_comp θ P f (nerveHomotopy_comp_nerveMap θ P f h)
  have hm' := mk₁_map_app_eq_of_nerveHomotopy_comp θ' P f hover'
  have hG' := nerveMap_comp_nerveMap_eq_const_of_fibre P e' he'
  have key : ∀ j, ∃ u : G'.obj (Φ.obj j) ≅ G'.obj (Φ'.obj j), θ.app j ≫ u.hom = θ'.app j ∧
      ∃ (h₁ : P.obj (G'.obj (Φ.obj j)) = b') (h₂ : P.obj (G'.obj (Φ'.obj j)) = b'),
        P.map u.hom = eqToHom (h₁.trans h₂.symm) ∧
          P.map u.inv = eqToHom (h₂.trans h₁.symm) := by
    intro j
    obtain ⟨a₁, a₂, a₃⟩ := (mk₁_eq_mk₁_iff _ _).1 ((hm j).trans (hm' j).symm)
    obtain ⟨u, hu₁, hu₂, hu₃⟩ := exists_iso_of_coCartesian P (θ.app j) (θ'.app j)
      ((isCoCartesianEdge_nerveMap_mk₁_iff P _).1 (hco j))
      ((isCoCartesianEdge_nerveMap_mk₁_iff P _).1 (hco' j)) a₂ (by rw [a₃]; simp)
    obtain ⟨c₁, -, -⟩ := exists_map_map_eq_eqToHom P hG' (𝟙 (Φ.obj j))
    obtain ⟨c₂, -, -⟩ := exists_map_map_eq_eqToHom P hG' (𝟙 (Φ'.obj j))
    exact ⟨u, hu₁, c₁, c₂, hu₂, hu₃⟩
  choose u hu₁ hb₁ hb₂ hu₂ hu₃ using key
  have lift₁ : ∀ j, ∃ v : Φ.obj j ⟶ Φ'.obj j, G'.map v = (u j).hom := fun j =>
    exists_map_eq_of_fibre P e' he' _ (hb₁ j) (hb₂ j) (hu₂ j)
  have lift₂ : ∀ j, ∃ v : Φ'.obj j ⟶ Φ.obj j, G'.map v = (u j).inv := fun j =>
    exists_map_eq_of_fibre P e' he' _ (hb₂ j) (hb₁ j) (hu₃ j)
  choose v hv using lift₁
  choose w hw using lift₂
  have : G'.Faithful := faithful_of_fibre P e' he'
  refine ⟨Φ', ⟨(NatIso.ofComponents (fun j => ⟨v j, w j, ?_, ?_⟩) ?_).symm⟩, ?_⟩
  · exact G'.map_injective (by rw [G'.map_comp, hv, hw, Iso.hom_inv_id, G'.map_id])
  · exact G'.map_injective (by rw [G'.map_comp, hv, hw, Iso.inv_hom_id, G'.map_id])
  · intro j j₂ g
    change Φ.map g ≫ v j₂ = v j ≫ Φ'.map g
    apply G'.map_injective
    rw [G'.map_comp, G'.map_comp, hv, hv]
    refine hom_ext_of_coCartesian P (θ.app j)
      ((isCoCartesianEdge_nerveMap_mk₁_iff P _).1 (hco j)) ?_ ?_
    · obtain ⟨_, _, q₁⟩ := exists_map_map_eq_eqToHom P hG' (Φ.map g)
      obtain ⟨_, _, q₂⟩ := exists_map_map_eq_eqToHom P hG' (Φ'.map g)
      rw [P.map_comp, P.map_comp, q₁, q₂, hu₂, hu₂, eqToHom_trans, eqToHom_trans]
    · have n₁ : G.map g ≫ θ.app j₂ = θ.app j ≫ G'.map (Φ.map g) := θ.naturality g
      have n₂ : G.map g ≫ θ'.app j₂ = θ'.app j ≫ G'.map (Φ'.map g) := θ'.naturality g
      rw [← Category.assoc, ← n₁, Category.assoc, hu₁, n₂, ← Category.assoc, hu₁]
  · rw [hφ]
    simp

end InfinityCat
