import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.Chart.ClassifiedFibration
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.SectionLoops
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.TensorComponents

/-!
# Classified left fibrations with components given by tensor products

Let a left fibration be classified by a category over vector spaces.  If the isomorphism classes
of the objects over `V` are `N ⊗ V`, naturally in `V`, so are its components.  If also the
automorphisms of the object of zero are `L ⊗ V`, naturally, so are the components of the loops at
every section, the loop of `t` having the class of the automorphism of `t` conjugated to the value
of the section.  Functors of the classifying categories given by linear maps give maps given by
linear maps.

## Main definitions

* `LanglandsSpectral.IsClassifiedLoops`.

## Main results

* `LanglandsSpectral.exists_isTensorComponents_of_classified`,
  `LanglandsSpectral.exists_isClassifiedLoops`.
* `LanglandsSpectral.isTensorComponentsMap_of_classified`,
  `LanglandsSpectral.isTensorComponentsMap_mapTerms_of_classified`.
-/

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  InfinityCat TensorProduct
open HigherCat (hoMap hoVertex)
open SSet (leftFibrations overFibreMap)

noncomputable section

namespace LanglandsSpectral

/-- The image of a relation under a functor that agrees with another up to a natural
transformation. -/
theorem conj_map_comp_eq {A B E F : Type*} [Category A] [Category B] [Category E] [Category F]
    {P : A ⥤ B} {R : B ⥤ E} {P' : F ⥤ E} (G : A ⥤ F) (η : P ⋙ R ⟶ G ⋙ P')
    {a : A} {a' : F} {X : B} {Y : E} (h : Y = R.obj X) {l : Y ⟶ Y} {m : X ⟶ X}
    (hl : l = eqToHom h ≫ R.map m ≫ eqToHom h.symm) {c : X ⟶ P.obj a} {g : a ⟶ a}
    (hc : m ≫ c = c ≫ P.map g) {u : G.obj a ⟶ a'} {g' : a' ⟶ a'}
    (hu : G.map g ≫ u = u ≫ g') :
    l ≫ eqToHom h ≫ R.map c ≫ η.app a ≫ P'.map u =
      (eqToHom h ≫ R.map c ≫ η.app a ≫ P'.map u) ≫ P'.map g' := by
  subst h
  have n := η.naturality g
  simp only [Functor.comp_map] at n
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hl ⊢
  rw [hl, ← R.map_comp_assoc, hc, R.map_comp_assoc, reassoc_of% n, ← P'.map_comp, hu,
    P'.map_comp]
  simp

variable {K : Type u} [CommRing K] {C 𝔇 : Type (u + 1)} [Category.{u} C] [Category.{u} 𝔇]
  {p : 𝔇 ⥤ ModuleCat.{u} K} {T : ModuleCat.{u} K ⥤ C} {D : Over (nerve C : SSet.{u + 1})}

/-- A section takes the components of the zero elements. -/
theorem π₀_mk_sectionValue_eq {N : ModuleCat.{u} K}
    {φ : ∀ V : ModuleCat.{u} K, N ⊗[K] V ≃ SSet.π₀ (objectFibre D (T.obj V))}
    (hφ : IsTensorComponents T N φ) (s : Over.mk (𝟙 (nerve C : SSet.{u + 1})) ⟶ D)
    (V : ModuleCat.{u} K) :
    SSet.π₀.mk (sectionValue s (objectVertex (T.obj V))) = φ V 0 := by
  obtain ⟨y, hy⟩ := Transports.exists_right (leftFibrations_id (nerve C : SSet.{u + 1}))
    (arrowClass (T.map (0 : V ⟶ V))) (identityFibrePoint (objectVertex (T.obj V)))
  rw [eq_identityFibrePoint y] at hy
  rw [hφ V V 0 _ _ _ ((φ V).apply_symm_apply _).symm (hy.map s), ModuleCat.hom_zero,
    LinearMap.lTensor_zero, LinearMap.zero_apply]

variable (Ψ : nerve 𝔇 ⟶ D.left) (hΨ : Ψ ≫ D.hom = nerveMap p ≫ nerveMap T)

/-- The bijections send `t` to the loops whose class is conjugate to that of `tw t` by some
morphism from the value of the section to the point of the object. -/
def IsClassifiedLoops (s : Over.mk (𝟙 (nerve C : SSet.{u + 1})) ⟶ D) {L : ModuleCat.{u} K}
    (o : ∀ V : ModuleCat.{u} K, p.Fiber V) (tw : ∀ V : ModuleCat.{u} K, L ⊗[K] V → (o V ⟶ o V))
    (φm : ∀ V : ModuleCat.{u} K,
      L ⊗[K] V ≃ SSet.π₀ (objectFibre (pathFibreProduct s s) (T.obj V))) : Prop :=
  ∀ (V : ModuleCat.{u} K) (t : L ⊗[K] V)
    (z : (objectFibre (pathFibreProduct s s) (T.obj V)) _⦋0⦌),
    SSet.π₀.mk z = φm V t ↔
      ∃ c : hoVertex (sectionValue s (objectVertex (T.obj V))) ⟶
          (classifiedFunctor Ψ hΨ V).obj (o V),
        loopAtSection s z ≫ c = c ≫ (classifiedFunctor Ψ hΨ V).map (tw V t)

variable (hp : leftFibrations (nerveMap p)) (hD : leftFibrations D.hom)
  (hfib : ∀ a, HigherCat.IsWeakEquivalence
    (mapOver.fibrePushforward (P := Over.mk (nerveMap p)) Ψ hΨ
      (rfl : (nerveMap T).app _ a = _)))

include hp hD hfib in
/-- **Components given by a tensor product.** -/
theorem exists_isTensorComponents_of_classified {N : ModuleCat.{u} K}
    (obj : ∀ V : ModuleCat.{u} K, N ⊗[K] V → p.Fiber V)
    (hsurj : ∀ V (x : p.Fiber V), ∃ t, Nonempty (obj V t ⟶ x))
    (hinj : ∀ V t t', Nonempty (obj V t ⟶ obj V t') → t = t')
    (hmap : ∀ {V V' : ModuleCat.{u} K} (f : V ⟶ V') (t : N ⊗[K] V),
      ∃ φ : (obj V t).1 ⟶ (obj V' (f.hom.lTensor N t)).1, p.IsHomLift f φ) :
    ∃ φ : ∀ V : ModuleCat.{u} K, N ⊗[K] V ≃ SSet.π₀ (objectFibre D (T.obj V)),
      IsTensorComponents T N φ ∧
        ∀ V t, φ V t = SSet.π₀.mk (classifiedPoint Ψ hΨ (obj V t)) := by
  refine ⟨fun V ↦ Equiv.ofBijective (fun t ↦ SSet.π₀.mk (classifiedPoint Ψ hΨ (obj V t)))
    ⟨fun t t' h ↦ hinj V t t' ((π₀_mk_classifiedPoint_eq_iff Ψ hΨ hp hD hfib).1 h), fun c ↦ ?_⟩,
    fun V V' f t x x' hx hxx' ↦ ?_, fun V t ↦ rfl⟩
  · obtain ⟨x, rfl⟩ := exists_π₀_mk_classifiedPoint_eq Ψ hΨ hp hD hfib c
    obtain ⟨t, ⟨g⟩⟩ := hsurj V x
    exact ⟨t, (π₀_mk_classifiedPoint_eq_iff Ψ hΨ hp hD hfib).2 ⟨g⟩⟩
  · obtain ⟨φ, hφ⟩ := hmap f t
    exact (hxx'.congr hD hx rfl).π₀_mk_eq hD (transports_classifiedPoint Ψ hΨ (f := f) φ)

include hp hD hfib in
/-- **Components of the loops given by a tensor product.** -/
theorem exists_isClassifiedLoops (s : Over.mk (𝟙 (nerve C : SSet.{u + 1})) ⟶ D)
    {L : ModuleCat.{u} K} (o : ∀ V : ModuleCat.{u} K, p.Fiber V)
    (ho : ∀ V, SSet.π₀.mk (sectionValue s (objectVertex (T.obj V))) =
      SSet.π₀.mk (classifiedPoint Ψ hΨ (o V)))
    (tw : ∀ V : ModuleCat.{u} K, L ⊗[K] V → (o V ⟶ o V)) (htw : ∀ V, Function.Bijective (tw V))
    (hadd : ∀ V t t', tw V (t + t') = tw V t ≫ tw V t')
    (hmap : ∀ {V V' : ModuleCat.{u} K} (f : V ⟶ V'), ∃ φ : (o V).1 ⟶ (o V').1,
      p.IsHomLift f φ ∧ ∀ t, (tw V t).1 ≫ φ = φ ≫ (tw V' (f.hom.lTensor L t)).1) :
    ∃ φm : ∀ V : ModuleCat.{u} K,
        L ⊗[K] V ≃ SSet.π₀ (objectFibre (pathFibreProduct s s) (T.obj V)),
      IsTensorComponents T L φm ∧ IsClassifiedLoops Ψ hΨ s o tw φm := by
  have := fun b ↦ InfinityCat.kanComplex_fibre_of_leftFibration hD b
  have := fun V ↦ isEquivalence_classifiedFunctor Ψ hΨ hp hD hfib V
  let e (V : ModuleCat.{u} K) : hoVertex (sectionValue s (objectVertex (T.obj V))) ⟶
      (classifiedFunctor Ψ hΨ V).obj (o V) := (π₀_mk_eq_iff_nonempty_hom.1 (ho V)).some
  have he : ∀ V, IsIso (e V) := fun V ↦ isIso_hom (e V)
  choose rep hrep using fun (V : ModuleCat.{u} K) (t : L ⊗[K] V) ↦
    exists_loopAtSection_eq s (b := objectVertex (T.obj V))
    (e V ≫ (classifiedFunctor Ψ hΨ V).map (tw V t) ≫ inv (e V))
  have hbij : ∀ V : ModuleCat.{u} K, Function.Bijective fun t : L ⊗[K] V ↦ SSet.π₀.mk (rep V t) :=
      fun V ↦ by
    refine ⟨fun t t' h ↦ ?_, fun c ↦ ?_⟩
    · rw [π₀_mk_eq_iff_loopAtSection s hD, hrep, hrep, cancel_epi, cancel_mono] at h
      exact (htw V).1 ((classifiedFunctor Ψ hΨ V).map_injective h)
    · obtain ⟨z, rfl⟩ := SSet.π₀.mk_surjective c
      obtain ⟨g, hg⟩ :=
        (classifiedFunctor Ψ hΨ V).map_surjective (inv (e V) ≫ loopAtSection s z ≫ e V)
      obtain ⟨t, rfl⟩ := (htw V).2 g
      exact ⟨t, (π₀_mk_eq_iff_loopAtSection s hD).2 (by rw [hrep, hg]; simp)⟩
  -- conjugation does not depend on the morphism
  have hcomm : ∀ V (a b : (classifiedFunctor Ψ hΨ V).obj (o V) ⟶
      (classifiedFunctor Ψ hΨ V).obj (o V)),
      a ≫ b = b ≫ a := fun V a b ↦ by
    obtain ⟨g, rfl⟩ := (classifiedFunctor Ψ hΨ V).map_surjective a
    obtain ⟨g', rfl⟩ := (classifiedFunctor Ψ hΨ V).map_surjective b
    obtain ⟨t, rfl⟩ := (htw V).2 g
    obtain ⟨t', rfl⟩ := (htw V).2 g'
    rw [← Functor.map_comp, ← Functor.map_comp, ← hadd, ← hadd, add_comm]
  have hiff : IsClassifiedLoops Ψ hΨ s o tw fun V ↦ Equiv.ofBijective _ (hbij V) := fun V t z ↦ by
    change SSet.π₀.mk z = SSet.π₀.mk (rep V t) ↔ _
    refine (π₀_mk_eq_iff_loopAtSection s hD).trans ?_
    rw [hrep]
    refine ⟨fun h ↦ ⟨e V, by rw [h]; simp⟩, fun ⟨c, hc⟩ ↦ ?_⟩
    have := isIso_hom c
    rw [← cancel_mono c, hc, Category.assoc, Category.assoc, hcomm V _ (inv (e V) ≫ c),
      ← Category.assoc (e V), IsIso.hom_inv_id_assoc]
  refine ⟨_, fun V V' f t z w hz hzw ↦ ?_, hiff⟩
  obtain ⟨c, hc⟩ := (hiff V t z).1 hz
  obtain ⟨φ, hφ, hsq⟩ := hmap f
  obtain ⟨Φ, hΦ⟩ := exists_isTransport hD (arrowClass (T.map f))
  obtain ⟨θ, hθ⟩ := exists_hom_map_classifiedFunctor Ψ hΨ hD φ hΦ
  obtain ⟨θ', hθ'⟩ := exists_hom_map_loopAtSection s hD hΦ
  have := isIso_hom θ'
  refine (hiff V' _ w).2 ⟨inv θ' ≫ Φ.map c ≫ θ, ?_⟩
  rw [← cancel_epi θ', ← Category.assoc, ← hθ' hzw, Category.assoc, IsIso.hom_inv_id_assoc,
    ← Φ.map_comp_assoc, hc, Φ.map_comp_assoc, hθ _ _ (hsq t)]
  simp

section Maps

variable {𝔇' : Type (u + 1)} [Category.{u} 𝔇'] {p' : 𝔇' ⥤ ModuleCat.{u} K}
  {D' : Over (nerve C : SSet.{u + 1})} (Ψ' : nerve 𝔇' ⟶ D'.left)
  (hΨ' : Ψ' ≫ D'.hom = nerveMap p' ≫ nerveMap T) (G : 𝔇 ⥤ 𝔇') (hG : G ⋙ p' = p)
  (hD' : leftFibrations D'.hom) (r : D ⟶ D')
  (H : nerve 𝔇 ⊗ Δ[1] ⟶ D'.left) (h₀ : SSet.ι₀ ≫ H = Ψ ≫ r.left)
  (h₁ : SSet.ι₁ ≫ H = nerveMap G ≫ Ψ')
  (hH : H ≫ D'.hom = fst _ _ ≫ nerveMap p ≫ nerveMap T)

include hp hD' h₀ h₁ hH in
/-- **A map given by a linear map on components.** -/
theorem isTensorComponentsMap_of_classified {N N' : ModuleCat.{u} K}
    {φ : ∀ V : ModuleCat.{u} K, N ⊗[K] V ≃ SSet.π₀ (objectFibre D (T.obj V))}
    {φ' : ∀ V : ModuleCat.{u} K, N' ⊗[K] V ≃ SSet.π₀ (objectFibre D' (T.obj V))}
    (obj : ∀ V : ModuleCat.{u} K, N ⊗[K] V → p.Fiber V)
    (obj' : ∀ V : ModuleCat.{u} K, N' ⊗[K] V → p'.Fiber V)
    (hφ : ∀ V t, φ V t = SSet.π₀.mk (classifiedPoint Ψ hΨ (obj V t)))
    (hφ' : ∀ V t, φ' V t = SSet.π₀.mk (classifiedPoint Ψ' hΨ' (obj' V t))) (ρ : N ⟶ N')
    (hobj : ∀ V t,
      Nonempty ((fiberMapFunctor G hG V).obj (obj V t) ⟶ obj' V (ρ.hom.rTensor V t))) :
    IsTensorComponentsMap r ρ φ φ' := by
  intro V t
  obtain ⟨u⟩ := hobj V t
  obtain ⟨η⟩ := nonempty_iso_classifiedFunctor Ψ hΨ hp Ψ' hΨ' G hG hD' r H h₀ h₁ hH V
  have := InfinityCat.kanComplex_fibre_of_leftFibration hD' (objectVertex (T.obj V))
  rw [hφ, hφ', SSet.mapπ₀_mk, π₀_mk_eq_iff_nonempty_hom]
  exact ⟨η.hom.app (obj V t) ≫ (classifiedFunctor Ψ' hΨ' V).map u⟩

include hp hD' h₀ h₁ hH in
/-- **A map given by a linear map on loops.** -/
theorem isTensorComponentsMap_mapTerms_of_classified
    (s : Over.mk (𝟙 (nerve C : SSet.{u + 1})) ⟶ D) (s' : Over.mk (𝟙 (nerve C : SSet.{u + 1})) ⟶ D')
    (hs : s ≫ r = 𝟙 _ ≫ s') {L L' : ModuleCat.{u} K}
    {o : ∀ V : ModuleCat.{u} K, p.Fiber V} {o' : ∀ V : ModuleCat.{u} K, p'.Fiber V}
    {tw : ∀ V : ModuleCat.{u} K, L ⊗[K] V → (o V ⟶ o V)}
    {tw' : ∀ V : ModuleCat.{u} K, L' ⊗[K] V → (o' V ⟶ o' V)}
    {φm : ∀ V : ModuleCat.{u} K,
      L ⊗[K] V ≃ SSet.π₀ (objectFibre (pathFibreProduct s s) (T.obj V))}
    {φm' : ∀ V : ModuleCat.{u} K,
      L' ⊗[K] V ≃ SSet.π₀ (objectFibre (pathFibreProduct s' s') (T.obj V))}
    (hφm : IsClassifiedLoops Ψ hΨ s o tw φm) (hφm' : IsClassifiedLoops Ψ' hΨ' s' o' tw' φm')
    (ρ : L ⟶ L')
    (hρ : ∀ V, ∃ u : (fiberMapFunctor G hG V).obj (o V) ⟶ o' V, ∀ t,
      (fiberMapFunctor G hG V).map (tw V t) ≫ u = u ≫ tw' V (ρ.hom.rTensor V t)) :
    IsTensorComponentsMap (pathFibreProduct.mapTerms (𝟙 _) (𝟙 _) r hs hs) ρ φm φm' := by
  intro V t
  obtain ⟨z, hz⟩ := SSet.π₀.mk_surjective (φm V t)
  obtain ⟨c, hc⟩ := (hφm V t z).1 hz
  obtain ⟨P, hP⟩ := loopAtSection_mapTerms s r hs z
  obtain ⟨u, hu⟩ := hρ V
  obtain ⟨η⟩ := nonempty_iso_classifiedFunctor Ψ hΨ hp Ψ' hΨ' G hG hD' r H h₀ h₁ hH V
  rw [← hz, SSet.mapπ₀_mk]
  refine (hφm' V _ _).2 ⟨eqToHom P ≫ (hoMap (overFibreMap r _)).map c ≫ η.hom.app (o V) ≫
    (classifiedFunctor Ψ' hΨ' V).map u, ?_⟩
  exact conj_map_comp_eq _ η.hom P hP hc (hu t)

end Maps

end LanglandsSpectral

end
