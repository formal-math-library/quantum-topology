import Canon.Lemmas.InfinityCat.CoCartesianHomotopyUnique
import Canon.Lemmas.InfinityCat.EvalAtEdge
import Canon.Lemmas.InfinityCat.FamilyMemberTransport
import Canon.Lemmas.InfinityCat.FamilyTransport
import Canon.Lemmas.InfinityCat.HomotopyIndex
import Canon.Lemmas.InfinityCat.TransportCalculus
import Canon.Lemmas.InfinityCat.CatTransfer.OverEquivalence

/-!
# Transport in a family is unique over pointed finite sets

The projection to pointed finite sets of a coCartesian fibration has no automorphism but the
identity, as the points of a pointed set are told apart by the maps to the pointed set with one
element.  So equivalent maps over pointed finite sets are equivalent over them, and in a family
over `S × N(Fin_*)` all symmetric monoidal functors associated to one edge of `S` are.  The
values of coCartesian sections at the ends of an edge of their index differ by such a functor.

## Main results

* `InfinityCat.eq_fst_comp_of_invertible`: the automorphisms of the projection are trivial.
* `InfinityCat.areNaturallyEquivalentOver_of_areNaturallyEquivalent`.
* `InfinityCat.IsCoCartesianFibration.areNaturallyEquivalentOver_eval_edge`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

/-- A pointed map with a right inverse of the pointed set with one element is the identity. -/
theorem FinPtd.eq_id_of_comp_eq_id {f g : FinPtd.of.{u} 1 ⟶ FinPtd.of 1} (h : f ≫ g = 𝟙 _) :
    f = 𝟙 _ := by
  funext j
  have hj : (f j).bind g = some j := congrFun h j
  rcases hf : f j with _ | i
  · rw [hf] at hj
    exact absurd hj (by simp)
  · exact congrArg some (Subsingleton.elim (α := Fin 1) i j)

/-- An endomorphism of a pointed set which commutes with all the maps `ρⁱ` is the identity. -/
theorem FinPtd.eq_id_of_forall_rho {n : ℕ} {f : FinPtd.of.{u} n ⟶ FinPtd.of n}
    (h : ∀ i, f ≫ FinPtd.rho n i = FinPtd.rho n i) : f = 𝟙 _ := by
  funext j
  have hj : (f j).bind (FinPtd.rho.{u} n j) = FinPtd.rho.{u} n j j := congrFun (h j) j
  rcases hf : f j with _ | i
  · rw [hf] at hj
    simp [FinPtd.rho] at hj
  · rw [hf] at hj
    by_cases hij : i = j
    · exact congrArg some hij
    · simp [FinPtd.rho, hij] at hj

variable {C D : SSet.{u}}

/-- Equal arrows out of one object are equal up to the equality of their targets. -/
theorem comp_eqToHom_of_arrowMk_eq {E : Type*} [Category E] {a b c : E} {f : a ⟶ b} {g : a ⟶ c}
    (h : Arrow.mk f = Arrow.mk g) (hc : b = c) : f ≫ eqToHom hc = g := by
  subst hc
  simpa using (Arrow.mk_inj _ _).1 h

/-- An invertible endomorphism of the projection of a coCartesian fibration over pointed finite
sets is the identity. -/
theorem eq_fst_comp_of_invertible {p : C ⟶ NFin.{u}} (hp : IsCoCartesianFibration p)
    (H : C ⊗ Δ[1] ⟶ NFin.{u}) (h₀ : ι₀ ≫ H = p) (h₁ : ι₁ ≫ H = p)
    (hH : IsInvertibleTransformation H) : H = fst C Δ[1] ≫ p := by
  let α : ∀ x : C _⦋0⦌, nerveEquiv (p.app _ x) ⟶ nerveEquiv (p.app _ x) := fun x =>
    nerve.homEquiv (componentEdge (Y := nerve FinPtd.{u}) H h₀ h₁ x)
  have hnat : ∀ {x x' : C _⦋0⦌} (e : Edge x x'),
      nerve.homEquiv (e.map (p : C ⟶ nerve FinPtd.{u})) ≫ α x' =
        α x ≫ nerve.homEquiv (e.map (p : C ⟶ nerve FinPtd.{u})) := fun e =>
    homEquiv_map_comp_componentEdge H h₀ h₁ e
  have hinv : ∀ x, ∃ g, α x ≫ g = 𝟙 _ := fun x => by
    obtain ⟨g, -, ⟨s⟩, -⟩ := isInvertibleEdge_of_edge_eq
      (f := Edge.mk' (yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ H)))
      (f' := componentEdge (Y := nerve FinPtd.{u}) H h₀ h₁ x) (component_eq_app_σ H x) (hH x)
    exact ⟨nerve.homEquiv g, (nerve.homEquiv_comp s).trans (nerve.homEquiv_id _)⟩
  have hone : ∀ x : C _⦋0⦌, (nerveEquiv (p.app _ x) : FinPtd.{u}) = FinPtd.of 1 →
      α x = 𝟙 _ := by
    intro x hx
    obtain ⟨g, hg⟩ := hinv x
    revert hg
    generalize α x = f
    revert f g
    rw [hx]
    exact fun g f hg => FinPtd.eq_id_of_comp_eq_id hg
  have hα : ∀ x, α x = 𝟙 _ := by
    intro x
    have hrho : ∀ i, α x ≫ FinPtd.rho (nerveEquiv (p.app _ x) : FinPtd.{u}).card i =
        FinPtd.rho (nerveEquiv (p.app _ x) : FinPtd.{u}).card i := fun i => by
      obtain ⟨y, e, he, -⟩ := IsCoCartesianFibration.exists_edge (D := FinPtd.{u}) hp x
        (FinPtd.rho (nerveEquiv (p.app _ x) : FinPtd.{u}).card i)
      have hy : (nerveEquiv (p.app _ y) : FinPtd.{u}) = FinPtd.of 1 :=
        congrArg nerveEquiv ((e.map p).tgt_eq.symm.trans
          ((congrArg ((nerve FinPtd.{u}).δ 0) he).trans (nerve.edgeMk _).tgt_eq))
      have := hnat e
      rw [hone y hy, Category.comp_id] at this
      have hh : nerve.homEquiv (e.map (p : C ⟶ nerve FinPtd.{u})) ≫ eqToHom hy =
          FinPtd.rho (nerveEquiv (p.app _ x) : FinPtd.{u}).card i := by
        exact comp_eqToHom_of_arrowMk_eq (ComposableArrows.arrowEquiv.symm.injective
          ((mk₁_arrowBelow (D := FinPtd.{u}) p e).trans he)) hy
      rw [← hh, ← Category.assoc, ← this]
    exact FinPtd.eq_id_of_forall_rho hrho
  refine cylinder_hom_ext (Y := nerve FinPtd.{u}) (h₀.trans ((Category.id_comp p).symm.trans
      ((congrArg (· ≫ p) (SSet.ι₀_fst (X := C)).symm).trans (Category.assoc _ _ _))))
    (h₁.trans ((Category.id_comp p).symm.trans
      ((congrArg (· ≫ p) (SSet.ι₁_fst (X := C)).symm).trans (Category.assoc _ _ _)))) fun x => ?_
  have hx : componentEdge (Y := nerve FinPtd.{u}) H h₀ h₁ x = Edge.id (p.app _ x) :=
    nerve.homEquiv.injective ((hα x).trans (nerve.homEquiv_id _).symm)
  exact (congrArg Edge.edge hx).trans (σ_naturality_apply p 0 x).symm

/-- Equivalent maps over pointed finite sets out of a coCartesian fibration over them are
equivalent over them. -/
theorem areNaturallyEquivalentOver_of_areNaturallyEquivalent {p : C ⟶ NFin.{u}}
    (hp : IsCoCartesianFibration p) {q : D ⟶ NFin.{u}} [InnerFibration q] {F G : C ⟶ D}
    (hF : F ≫ q = p) (hG : G ≫ q = p) (h : AreNaturallyEquivalent F G) :
    AreNaturallyEquivalentOver q F G := by
  obtain ⟨h, h₀, h₁, hh⟩ := h
  refine areNaturallyEquivalentOver_of_transformation h h₀ h₁ ?_ hh
  rw [hF]
  refine eq_fst_comp_of_invertible hp (h ≫ q) (by rw [reassoc_of% h₀, hF])
    (by rw [reassoc_of% h₁, hG]) fun x => ?_
  exact isInvertibleEdge_of_edge_eq (f := (Edge.mk' _).map q) (SSet.yonedaEquiv_comp _ _).symm
    ((hh x).map q)

variable {X S K : SSet.{u}} {q₁ : X ⟶ S} {q₂ : X ⟶ NFin.{u}}

/-- If `E'` is the end of a coCartesian transport of `E` along an edge which is constant over
pointed finite sets, then any symmetric monoidal functor associated to the edge carries `E` to a
map equivalent to `E'` over pointed finite sets. -/
theorem IsCoCartesianFibration.areNaturallyEquivalentOver_comp_of_transport [Quasicategory S]
    (hq : IsCoCartesianFibration (lift q₁ q₂)) {s t : S _⦋0⦌} {f : SSet.Edge s t}
    {E : K ⟶ fibre q₁ s} {E' : K ⟶ fibre q₁ t}
    {F : (fibre q₁ s : SSet.{u}) ⟶ fibre q₁ t} (hF : IsAssociatedFunctor q₁ f F)
    (hFm : IsSymMonFunctor ((fibre q₁ s).ι ≫ q₂) ((fibre q₁ t).ι ≫ q₂) F)
    (h : K ⊗ Δ[1] ⟶ X) (hh₁ : h ≫ q₁ = snd _ _ ≫ yonedaEquiv.symm f.edge)
    (hh₂ : h ≫ q₂ = fst _ _ ≫ E ≫ (fibre q₁ s).ι ≫ q₂) (h₀ : ι₀ ≫ h = E ≫ (fibre q₁ s).ι)
    (h₁ : ι₁ ≫ h = E' ≫ (fibre q₁ t).ι)
    (hc : ∀ x, IsCoCartesianEdge (lift q₁ q₂) (yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ h))) :
    AreNaturallyEquivalentOver ((fibre q₁ t).ι ≫ q₂) (E ≫ F) E' := by
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  have : Quasicategory (S ⊗ NFin.{u}) :=
    have := innerFibration_fst (S := S) (K := NFin.{u})
    quasicategory_of_innerFibration (fst S NFin.{u})
  have hs := hq.of_isPullback (isPullback_fibre_lift q₁ q₂ s)
  have ht := hq.of_isPullback (isPullback_fibre_lift q₁ q₂ t)
  have := ht.1
  obtain ⟨G, F', hG₁, hG₂, hG₀, hF', hGc⟩ := hq.exists_fibre_transport f
  obtain ⟨hA, hM⟩ :=
    hq.isAssociatedFunctor_isSymMonFunctor_of_transport hG₁ hG₂ hG₀ hF' hGc
  have hFF := areNaturallyEquivalentOver_of_areNaturallyEquivalent hs hFm.1 hM.1
    (hF.areNaturallyEquivalent hq.of_lift_fst rfl hA)
  refine CatTransfer.areNaturallyEquivalentOver_trans ht
    (CatTransfer.areNaturallyEquivalentOver_comp_left E hFF) ?_
  let h' : K ⊗ Δ[1] ⟶ X := E ▷ Δ[1] ≫ G
  have hhp : h ≫ lift q₁ q₂ = h' ≫ lift q₁ q₂ := by
    rw [comp_lift, comp_lift, Category.assoc, Category.assoc, hG₁, hG₂, whiskerRight_snd_assoc,
      whiskerRight_fst_assoc, hh₁, hh₂]
  obtain ⟨c, L, -, c₀, c₁, cp, hc'⟩ := hq.exists_homotopy_between_ends h' h hhp
    (by rw [h₀, ι₀_comp_assoc, hG₀])
    (fun x => by
      rw [lift_whiskerRight_assoc, const_comp]
      exact hGc _)
    hc
  have hend : ι₁ ≫ h' = (E ≫ F') ≫ (fibre q₁ t).ι := by
    rw [ι₁_comp_assoc, hF', Category.assoc]
  rw [hend] at c₀
  rw [← Category.assoc ι₁, hend, Category.assoc] at cp
  have cp₁ : c ≫ q₁ = SSet.const t := by
    rw [← lift_fst q₁ q₂, ← Category.assoc, cp]
    simp only [Category.assoc, lift_fst, fibre_ι_comp, comp_const]
  have cp₂ : c ≫ q₂ = fst _ _ ≫ (E ≫ F') ≫ (fibre q₁ t).ι ≫ q₂ := by
    rw [← lift_snd q₁ q₂, ← Category.assoc, cp, lift_snd]
    simp only [Category.assoc, lift_snd]
  have hm : Subcomplex.lift c (range_le_fibre q₁ t _ cp₁) ≫ (fibre q₁ t).ι = c :=
    Subcomplex.lift_ι _ _
  refine areNaturallyEquivalentOver_of_transformation
    (Subcomplex.lift c (range_le_fibre q₁ t _ cp₁)) ?_ ?_ ?_ fun x => ?_
  · rw [← cancel_mono (fibre q₁ t).ι, Category.assoc, hm, c₀]
  · rw [← cancel_mono (fibre q₁ t).ι, Category.assoc, hm, c₁, h₁]
  · rw [reassoc_of% hm, cp₂]
  · have := hq.of_lift_fst.1
    obtain ⟨w, hw, hwi⟩ := exists_invertible_fibre_edge (q := q₁) (s := t) (hc' x)
      ((ConcreteCategory.congr_hom (NatTrans.congr_app cp₁ _) _).trans (const_app_one t
        (yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1])))))
    refine isInvertibleEdge_of_edge_eq (f := Edge.mk' w) (Subtype.ext (hw.trans ?_)) hwi
    change yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ c) = (fibre q₁ t).ι.app _
      (yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ Subcomplex.lift c (range_le_fibre q₁ t _ cp₁)))
    rw [← SSet.yonedaEquiv_comp, Category.assoc, hm]

/-- The values of coCartesian sections at the ends of an edge of their index differ, over pointed
finite sets, by any symmetric monoidal functor associated to the image of that edge. -/
theorem IsCoCartesianFibration.areNaturallyEquivalentOver_eval_edge [Quasicategory S]
    (hq : IsCoCartesianFibration (lift q₁ q₂)) {a : K ⟶ S} {v w : K _⦋0⦌} (ε : SSet.Edge v w)
    {s t : S _⦋0⦌} {f : SSet.Edge s t} (hf : a.app _ ε.edge = f.edge)
    {F : (fibre q₁ s : SSet.{u}) ⟶ fibre q₁ t} (hF : IsAssociatedFunctor q₁ f F)
    (hFm : IsSymMonFunctor ((fibre q₁ s).ι ≫ q₂) ((fibre q₁ t).ι ≫ q₂) F)
    {E : (coCartesianSections (lift q₁ q₂) (a ▷ NFin.{u}) : SSet.{u}) ⟶ fibre q₁ s}
    (hE : E ≫ (fibre q₁ s).ι = coCartesianSectionsEval (lift q₁ q₂) (a ▷ NFin.{u}) v)
    {E' : (coCartesianSections (lift q₁ q₂) (a ▷ NFin.{u}) : SSet.{u}) ⟶ fibre q₁ t}
    (hE' : E' ≫ (fibre q₁ t).ι = coCartesianSectionsEval (lift q₁ q₂) (a ▷ NFin.{u}) w) :
    AreNaturallyEquivalentOver ((fibre q₁ t).ι ≫ q₂) (E ≫ F) E' := by
  let j := (coCartesianSections (lift q₁ q₂) (a ▷ NFin.{u})).ι ≫ fst _ _
  let h := lift (snd _ _ ≫ yonedaEquiv.symm ε.edge) (fst _ _) ≫ MonoidalClosed.uncurry j
  have hj : h ≫ lift q₁ q₂ = lift (snd _ _ ≫ yonedaEquiv.symm f.edge)
      (fst _ _ ≫ coCartesianSectionsProj (lift q₁ q₂) (a ▷ NFin.{u})) := by
    rw [Category.assoc, ← MonoidalClosed.uncurry_natural_right,
      show j ≫ (ihom K).map (lift q₁ q₂) = _ from
        (Category.assoc _ _ _).trans (coCartesianSectionsFamily_comp _ _),
      MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry, lift_whiskerLeft_assoc,
      lift_whiskerRight, Category.assoc, SSet.yonedaEquiv_symm_comp, hf]
  have hh₂ : h ≫ q₂ = fst _ _ ≫ coCartesianSectionsProj (lift q₁ q₂) (a ▷ NFin.{u}) := by
    rw [show h ≫ q₂ = (h ≫ lift q₁ q₂) ≫ snd _ _ from
      (congrArg (fun r => h ≫ r) (lift_snd q₁ q₂).symm).trans (Category.assoc _ _ _).symm,
      hj, lift_snd]
  have hend : ∀ {u₀ : K _⦋0⦌}, lift (SSet.const u₀) (𝟙 _) ≫ MonoidalClosed.uncurry j =
      coCartesianSectionsEval (lift q₁ q₂) (a ▷ NFin.{u}) u₀ := fun {u₀} => rfl
  have hι₀ : ι₀ ≫ h = coCartesianSectionsEval (lift q₁ q₂) (a ▷ NFin.{u}) v := by
    rw [comp_lift_assoc, ι₀_snd_yonedaEquiv_symm, ι₀_fst, ε.src_eq, hend]
  have hι₁ : ι₁ ≫ h = coCartesianSectionsEval (lift q₁ q₂) (a ▷ NFin.{u}) w := by
    rw [comp_lift_assoc, ι₁_snd_yonedaEquiv_symm, ι₁_fst, ε.tgt_eq, hend]
  refine hq.areNaturallyEquivalentOver_comp_of_transport hF hFm h ?_ ?_
    (hι₀.trans hE.symm) (hι₁.trans hE'.symm) fun x => ?_
  · rw [show h ≫ q₁ = (h ≫ lift q₁ q₂) ≫ fst _ _ from
      (congrArg (fun r => h ≫ r) (lift_fst q₁ q₂).symm).trans (Category.assoc _ _ _).symm,
      hj, lift_fst]
  · rw [hh₂, reassoc_of% hE]
    rw [show coCartesianSectionsEval (lift q₁ q₂) (a ▷ NFin.{u}) v ≫ q₂ =
        (coCartesianSectionsEval (lift q₁ q₂) (a ▷ NFin.{u}) v ≫ lift q₁ q₂) ≫ snd _ _ by
      rw [Category.assoc, lift_snd], coCartesianSectionsEval_comp]
    simp
  · have hx := x.2.2 (𝟙 _) ε.edge
    rw [op_id, CategoryTheory.Functor.map_id] at hx
    have hh : h = j ▷ Δ[1] ≫ evalAtEdge X ε := by
      rw [evalAtEdge, comp_lift_assoc, whiskerRight_snd_assoc, whiskerRight_fst]
      change _ ≫ MonoidalClosed.uncurry j = _
      rw [MonoidalClosed.uncurry_eq, lift_whiskerLeft_assoc]
    rw [hh, lift_whiskerRight_assoc, const_comp, component_evalAtEdge]
    exact hx

end InfinityCat
