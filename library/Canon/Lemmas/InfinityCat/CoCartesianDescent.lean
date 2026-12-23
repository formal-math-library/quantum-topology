import Canon.Lemmas.InfinityCat.BaseChange
import Canon.Lemmas.InfinityCat.CoCartesianThree

/-!
# Descent of coCartesian edges along a base change of a nerve

For a pullback square of simplicial sets

```
C ----t----> N(E)
|             |
p            N(P)
v             v
S ----g----> N(B)
```

in which the right-hand map is the nerve of a functor `P : E ⥤ B` and is a coCartesian
fibration, an edge of `C` is `p`-coCartesian only if its image in the nerve of `E` is
coCartesian: it is compared with the lift of a coCartesian edge of the nerve, and the
comparison is an isomorphism by the uniqueness property of coCartesian edges in dimension
three.  So the functors associated to an edge of `S` are those associated to its image.

## Main results

* `InfinityCat.eq_id_of_isCoCartesianEdge_of_isPullback`: an endomorphism over an identity of
  the target of the image of a `p`-coCartesian edge that fixes this image is an identity.
* `InfinityCat.isCoCartesianEdge_app_of_isPullback`: the image of a `p`-coCartesian edge is
  coCartesian.
* `InfinityCat.IsAssociatedFunctor.of_isPullback_of_forall`: descent of associated functors.
-/

universe v u

open CategoryTheory SSet Simplicial Opposite Limits

namespace InfinityCat

variable {E B : Type u} [Category.{v} E] [Category.{v} B]

set_option backward.isDefEq.respectTransparency false in
/-- The degeneracy of index `1` of a one-step chain of the nerve repeats its target. -/
theorem nerve_σ₁_mk₁ {x y : E} (f : x ⟶ y) :
    (nerve E).σ 1 (ComposableArrows.mk₁ f) = ComposableArrows.mk₂ f (𝟙 y) :=
  ComposableArrows.ext₂ rfl rfl rfl (by simp; rfl) (by simp; rfl)

variable (P : E ⥤ B) {C S : SSet.{max u v}} {t : C ⟶ nerve E} {p : C ⟶ S} {g : S ⟶ nerve B}

/-- In a pullback of the nerve of a functor `P`, let `e` be an edge that is coCartesian for the
projection to the base, with image the morphism `f`.  An endomorphism `θ` of the target of `f`
that lies over an identity and satisfies `f ≫ θ = f` is an identity. -/
theorem eq_id_of_isCoCartesianEdge_of_isPullback (sq : IsPullback t p (nerveMap P) g)
    {e : C _⦋1⦌} (he : IsCoCartesianEdge p e) {x y : E} (f : x ⟶ y)
    (hf : t.app _ e = ComposableArrows.mk₁ f) (θ : y ⟶ y) (hθ : P.map θ = 𝟙 _)
    (hfθ : f ≫ θ = f) : θ = 𝟙 y := by
  have hw : ∀ (Δ : SimplexCategoryᵒᵖ) (a : C.obj Δ),
      (nerveMap P).app Δ (t.app Δ a) = g.app Δ (p.app Δ a) :=
    fun Δ a => congrArg (fun φ => φ.app Δ a) sq.w
  obtain ⟨σ₃, hσ₃t, hσ₃p⟩ := exists_app_of_isPullback sq (Δ := op ⦋2⦌)
    (ComposableArrows.mk₂ f θ) (S.σ 1 (p.app _ e)) (by
      rw [nerveMap_app_mk₂, hθ, σ_naturality_apply, ← hw, hf, nerveMap_app_mk₁, nerve_σ₁_mk₁])
  have h23 : C.δ 2 σ₃ = e := by
    apply app_ext_of_isPullback sq
    · rw [δ_naturality_apply, hσ₃t, nerve.δ₂_mk₂_eq, hf]
    · rw [δ_naturality_apply, hσ₃p]
      exact δ_comp_σ_succ_apply 1 _
  have h13 : C.δ 1 σ₃ = e := by
    apply app_ext_of_isPullback sq
    · rw [δ_naturality_apply, hσ₃t, nerve.δ₁_mk₂_eq, hf, hfθ]
    · rw [δ_naturality_apply, hσ₃p]
      exact δ_comp_σ_self_apply 1 _
  have hpσ : p.app _ (C.σ 1 e) = S.σ 1 (p.app _ e) := σ_naturality_apply p 1 e
  obtain ⟨ρ, hρ₁, hρ₂, hρ₃, -⟩ := he.exists_three_simplex (C.σ 1 e) (C.σ 1 e) σ₃ h23
    ((δ_comp_σ_succ_apply 1 e).trans h23.symm) ((δ_comp_σ_succ_apply 1 e).trans h13.symm) rfl
    (S.σ 2 (S.σ 1 (p.app _ e)))
    ((δ_comp_σ_of_le_apply (n := 1) (i := 1) (j := 1) le_rfl _).trans
      ((congrArg (S.σ 1) (δ_comp_σ_self_apply 1 _)).trans hpσ.symm))
    ((δ_comp_σ_self_apply 2 _).trans hpσ.symm)
    ((δ_comp_σ_succ_apply 2 _).trans hσ₃p.symm)
  have hdeg : (nerve E).δ 0 (t.app _ (C.σ 1 e)) = ComposableArrows.mk₁ (𝟙 y) := by
    rw [σ_naturality_apply, hf, nerve_σ₁_mk₁, nerve.δ₀_mk₂_eq]
  have c2 : (nerve E).δ 2 (t.app _ (C.δ 0 ρ)) = ComposableArrows.mk₁ θ :=
    (δ_naturality_apply t 2 _).symm.trans ((congrArg (t.app _)
      (δ_comp_δ_apply (S := C) (i := (0 : Fin 3)) (j := (2 : Fin 3)) (Fin.zero_le _) ρ).symm).trans
      ((congrArg (fun s => t.app _ (C.δ 0 s)) hρ₃).trans
        ((δ_naturality_apply t 0 σ₃).trans ((congrArg _ hσ₃t).trans (nerve.δ₀_mk₂_eq _ _)))))
  have c1 : (nerve E).δ 1 (t.app _ (C.δ 0 ρ)) = ComposableArrows.mk₁ (𝟙 y) :=
    (δ_naturality_apply t 1 _).symm.trans ((congrArg (t.app _)
      (δ_comp_δ_apply (S := C) (i := (0 : Fin 3)) (j := (1 : Fin 3)) (Fin.zero_le _) ρ).symm).trans
      ((congrArg (fun s => t.app _ (C.δ 0 s)) hρ₂).trans
        ((δ_naturality_apply t 0 _).trans hdeg)))
  have c0 : (nerve E).δ 0 (t.app _ (C.δ 0 ρ)) = ComposableArrows.mk₁ (𝟙 y) :=
    (δ_naturality_apply t 0 _).symm.trans ((congrArg (t.app _)
      (δ_comp_δ_apply (S := C) (i := (0 : Fin 3)) (j := (0 : Fin 3)) le_rfl ρ).symm).trans
      ((congrArg (fun s => t.app _ (C.δ 0 s)) hρ₁).trans
        ((δ_naturality_apply t 0 _).trans hdeg)))
  obtain ⟨a₀, a₁, a₂, u, v, ht⟩ := ComposableArrows.mk₂_surjective (t.app _ (C.δ 0 ρ))
  rw [ht, nerve.δ₂_mk₂_eq] at c2
  rw [ht, nerve.δ₁_mk₂_eq] at c1
  rw [ht, nerve.δ₀_mk₂_eq] at c0
  obtain ⟨k0, k1, hu⟩ := (mk₁_eq_mk₁_iff _ _).1 c2
  subst k0 k1
  obtain ⟨_, k2, hv⟩ := (mk₁_eq_mk₁_iff _ _).1 c0
  subst k2
  obtain ⟨_, _, huv⟩ := (mk₁_eq_mk₁_iff _ _).1 c1
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp] at hu hv huv
  rw [← hu, ← huv, hv, Category.comp_id]

/-- A `2`-simplex of the nerve whose first edge is `f` and whose long edge is `f₀` is the chain
of `f` and a morphism `ψ` with `f ≫ ψ = f₀`. -/
theorem exists_eq_mk₂_of_δ_eq {x y y₀ : E} (f : x ⟶ y) (f₀ : x ⟶ y₀) (σ : (nerve E) _⦋2⦌)
    (h2 : (nerve E).δ 2 σ = ComposableArrows.mk₁ f)
    (h1 : (nerve E).δ 1 σ = ComposableArrows.mk₁ f₀) :
    ∃ ψ : y ⟶ y₀, σ = ComposableArrows.mk₂ f ψ ∧ f ≫ ψ = f₀ := by
  obtain ⟨a₀, a₁, a₂, u, v, rfl⟩ := ComposableArrows.mk₂_surjective σ
  rw [nerve.δ₂_mk₂_eq] at h2
  rw [nerve.δ₁_mk₂_eq] at h1
  obtain ⟨e0, e1, hu⟩ := (mk₁_eq_mk₁_iff _ _).1 h2
  subst e0 e1
  obtain ⟨_, e2, huv⟩ := (mk₁_eq_mk₁_iff _ _).1 h1
  subst e2
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp] at hu huv
  subst hu
  exact ⟨v, rfl, huv⟩

/-- In a pullback of the nerve of a functor `P` that is a coCartesian fibration, the image of an
edge that is coCartesian for the projection to the base is coCartesian for the nerve of `P`. -/
theorem isCoCartesianEdge_app_of_isPullback (sq : IsPullback t p (nerveMap P) g)
    (hP : IsCoCartesianFibration (nerveMap P)) {e : C _⦋1⦌} (he : IsCoCartesianEdge p e) :
    IsCoCartesianEdge (nerveMap P) (t.app _ e) := by
  have hw : ∀ (Δ : SimplexCategoryᵒᵖ) (a : C.obj Δ),
      (nerveMap P).app Δ (t.app Δ a) = g.app Δ (p.app Δ a) :=
    fun Δ a => congrArg (fun φ => φ.app Δ a) sq.w
  obtain ⟨e₀, he₀s, he₀p, he₀⟩ := hP.2 ((nerve E).δ 1 (t.app _ e))
    ((nerveMap P).app _ (t.app _ e)) (δ_naturality_apply (nerveMap P) 1 _).symm
  obtain ⟨e', he't, he'p⟩ := exists_app_of_isPullback sq (Δ := op ⦋1⦌) e₀ (p.app _ e)
    (he₀p.trans (hw _ e))
  have he' : IsCoCartesianEdge p e' := .of_isPullback sq (he't.symm ▸ he₀)
  have hs : C.δ 1 e' = C.δ 1 e := by
    apply app_ext_of_isPullback sq
    · rw [δ_naturality_apply, δ_naturality_apply, he't, he₀s]
    · rw [δ_naturality_apply, δ_naturality_apply, he'p]
  obtain ⟨σ, h2, h1, hσ⟩ := he.exists_two_simplex e' hs (S.σ 1 (p.app _ e))
    (δ_comp_σ_succ_apply 1 _) ((δ_comp_σ_self_apply 1 _).trans he'p.symm)
  obtain ⟨σ', h2', h1', hσ'⟩ := he'.exists_two_simplex e hs.symm (S.σ 1 (p.app _ e))
    ((δ_comp_σ_succ_apply 1 _).trans he'p.symm) (δ_comp_σ_self_apply 1 _)
  obtain ⟨x, y, f, hf⟩ := ComposableArrows.mk₁_surjective (t.app _ e)
  obtain ⟨x₀, y₀, f₀, rfl⟩ := ComposableArrows.mk₁_surjective e₀
  obtain rfl : x₀ = x := congrArg (fun s : ComposableArrows E 0 => s.obj 0) (hf ▸ he₀s)
  -- the two comparison morphisms
  obtain ⟨ψ, hψ, hfψ⟩ := exists_eq_mk₂_of_δ_eq f f₀ (t.app _ σ)
    ((δ_naturality_apply t 2 σ).symm.trans ((congrArg (t.app _) h2).trans hf))
    ((δ_naturality_apply t 1 σ).symm.trans ((congrArg (t.app _) h1).trans he't))
  obtain ⟨ψ', hψ', hfψ'⟩ := exists_eq_mk₂_of_δ_eq f₀ f (t.app _ σ')
    ((δ_naturality_apply t 2 σ').symm.trans ((congrArg (t.app _) h2').trans he't))
    ((δ_naturality_apply t 1 σ').symm.trans ((congrArg (t.app _) h1').trans hf))
  -- their images are identities
  have key : ∀ τ : C _⦋2⦌, p.app _ τ = S.σ 1 (p.app _ e) →
      (nerveMap P).app _ ((nerve E).δ 0 (t.app _ τ)) = ComposableArrows.mk₁ (𝟙 (P.obj y)) := by
    intro τ hτ
    have key0 : S.δ 0 (S.σ 1 (p.app _ e)) = S.σ 0 (S.δ 0 (p.app _ e)) :=
      δ_comp_σ_of_le_apply (n := 0) (i := 0) (j := 0) le_rfl _
    rw [← δ_naturality_apply, hw, δ_naturality_apply, hτ, key0, σ_naturality_apply,
      δ_naturality_apply, ← hw, hf, nerveMap_app_mk₁]
    exact (congrArg ((nerve B).σ 0) (show (nerve B).δ 0 (ComposableArrows.mk₁ (P.map f)) =
      ComposableArrows.mk₀ (P.obj y) from ComposableArrows.ext₀ rfl)).trans
      (nerve.σ₀_mk₀_eq (P.obj y))
  have hPψ := key σ hσ
  rw [hψ, nerve.δ₀_mk₂_eq, nerveMap_app_mk₁] at hPψ
  obtain ⟨q₁, q₂, hq⟩ := (mk₁_eq_mk₁_iff _ _).1 hPψ
  have hPψ' := key σ' hσ'
  rw [hψ', nerve.δ₀_mk₂_eq, nerveMap_app_mk₁] at hPψ'
  obtain ⟨q₁', q₂', hq'⟩ := (mk₁_eq_mk₁_iff _ _).1 hPψ'
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp] at hq hq'
  have hid : ψ ≫ ψ' = 𝟙 y :=
    eq_id_of_isCoCartesianEdge_of_isPullback P sq he f hf (ψ ≫ ψ')
      (by rw [P.map_comp, hq, hq', eqToHom_trans, eqToHom_refl])
      (by rw [← Category.assoc, hfψ, hfψ'])
  have hid' : ψ' ≫ ψ = 𝟙 y₀ :=
    eq_id_of_isCoCartesianEdge_of_isPullback P sq he' f₀ he't (ψ' ≫ ψ)
      (by rw [P.map_comp, hq, hq', eqToHom_trans, eqToHom_refl])
      (by rw [← Category.assoc, hfψ', hfψ])
  rw [hf, isCoCartesianEdge_nerveMap_mk₁_iff]
  intro z k w hk
  obtain ⟨h₀, ⟨hh₀, hfh₀⟩, huniq⟩ := (isCoCartesianEdge_nerveMap_mk₁_iff P f₀).1 he₀ k
    (P.map ψ' ≫ w) (by rw [← Category.assoc, ← P.map_comp, hfψ', hk])
  refine ⟨ψ ≫ h₀, ⟨?_, ?_⟩, fun h' ⟨hh', hfh'⟩ => ?_⟩
  · rw [P.map_comp, hh₀, ← Category.assoc, ← P.map_comp, hid, P.map_id, Category.id_comp]
  · rw [← Category.assoc, hfψ, hfh₀]
  · have := huniq (ψ' ≫ h') ⟨by rw [P.map_comp, hh'], by rw [← Category.assoc, hfψ', hfh']⟩
    rw [← this, ← Category.assoc, hid, Category.id_comp]

end InfinityCat

namespace InfinityCat

open MonoidalCategory CartesianMonoidalCategory

variable {X' X S' S : SSet.{u}} {t : X' ⟶ X} {p' : X' ⟶ S'} {p : X ⟶ S} {g : S' ⟶ S}

/-- In a pullback square of simplicial sets in which the top map carries coCartesian edges of
the left-hand map to coCartesian edges of the right-hand map, a functor associated to an edge
`f` for the left-hand map gives, through the isomorphisms of the fibres, a functor associated
to the image of `f` for the right-hand map. -/
theorem IsAssociatedFunctor.of_isPullback_of_forall (sq : IsPullback t p' p g)
    (hdesc : ∀ e : X' _⦋1⦌, IsCoCartesianEdge p' e → IsCoCartesianEdge p (t.app _ e))
    {s s' : S' _⦋0⦌} (f : Edge s s') {F : (fibre p' s : SSet.{u}) ⟶ (fibre p' s' : SSet.{u})}
    (hF : IsAssociatedFunctor p' f F) :
    IsAssociatedFunctor p (f.map g)
      ((fibreIsoOfIsPullback sq s).inv ≫ F ≫ (fibreIsoOfIsPullback sq s').hom) := by
  obtain ⟨h, ⟨hp, hco⟩, h0, h1⟩ := hF
  refine ⟨((fibreIsoOfIsPullback sq s).inv ▷ Δ[1]) ≫ h ≫ t, ⟨?_, fun k => ?_⟩, ?_, ?_⟩
  · rw [Category.assoc, Category.assoc, sq.w, ← Category.assoc h, hp, Category.assoc,
      whiskerRight_snd_assoc, Edge.map_edge, yonedaEquiv_symm_comp]
  · rw [← Category.assoc, lift_whiskerRight, const_comp, component_comp]
    exact hdesc _ (hco _)
  · rw [← Category.assoc, ι₀_comp, Category.assoc, ← Category.assoc ι₀, h0,
      fibreIsoOfIsPullback_inv_ι]
  · rw [← Category.assoc, ι₁_comp, Category.assoc, ← Category.assoc ι₁, h1]
    simp only [Category.assoc]
    rw [fibreIsoOfIsPullback_hom_ι]

end InfinityCat
