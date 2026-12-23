import Canon.Lemmas.InfinityCat.CatElements.EdgeTransport
import Canon.Lemmas.InfinityCat.CatElements.FibreEquivalence
import Canon.Lemmas.InfinityCat.CoCartesianArrowsOver.Transport
import Canon.Lemmas.InfinityCat.EquivalenceOverFibres
import Canon.Lemmas.InfinityCat.ModuleCategory.TransportArrows

/-!
# Associated maps on the fibres

Let the map `r : X ⟶ Y` over `K` be associated to a coCartesian fibration `P` over `K × Δ¹`.  On the
fibres over `k` it is transport along `{k} × Δ¹`.

## Main results

* `InfinityCat.IsAssociatedMap.exists_fibres`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

open coCartesianArrowsOver

variable {K E X Y : SSet.{u}} {P : E ⟶ K ⊗ Δ[1]} {q : Y ⟶ K} {r : X ⟶ Y}

/-- **On the fibres over `k` an associated map is transport along `{k} × Δ¹`.** -/
theorem IsAssociatedMap.exists_fibres (hP : IsCoCartesianFibration P)
    (h : IsAssociatedMap P q r) (k : K _⦋0⦌)
    {G : (fibre P ((cylinderArrows K ≫ arrowEnd _ 0).app _ k) : SSet.{u}) ⟶
      fibre P ((cylinderArrows K ≫ arrowEnd _ 1).app _ k)}
    (hG : IsAssociatedFunctor P (edgeAt (cylinderArrows K) k) G) :
    ∃ (a : (fibre P ((cylinderArrows K ≫ arrowEnd _ 0).app _ k) : SSet.{u}) ⟶ fibre (r ≫ q) k)
      (b : (fibre P ((cylinderArrows K ≫ arrowEnd _ 1).app _ k) : SSet.{u}) ⟶ fibre q k),
      IsEquivalence a ∧ IsEquivalence b ∧
        AreNaturallyEquivalent (a ≫ fibreMap r rfl k) (G ≫ b) := by
  obtain ⟨m, t, hm, ht, hmt⟩ := h
  have hA := isCoCartesianFibration_proj (g := cylinderArrows K) hP
  have hL := isCoCartesianFibration_lastPart hP
  have := hA.1
  have := hL.1
  have : InnerFibration q := hmt.1
  have : InnerFibration (r ≫ q) := hm.2.choose_spec.2.2.1
  have hcomp : ∀ {A B C : SSet.{u}} {a : A ⟶ K} {b : B ⟶ K} {c : C ⟶ K} (f : A ⟶ B) (g : B ⟶ C)
      (hf : f ≫ b = a) (hg : g ≫ c = b) (hfg : (f ≫ g) ≫ c = a),
      fibreMap f hf k ≫ fibreMap g hg k = fibreMap (f ≫ g) hfg k := fun f g hf hg hfg => by
    rw [← cancel_mono (fibre _ k).ι, Category.assoc, Straightening.fibreMap_ι,
      Straightening.fibreMap_ι_assoc, Straightening.fibreMap_ι]
  let Φ := fibreIsoOfIsPullback (isPullback_lastPart P) k
  have hΦ : fibreMap (transportArrows.target P) (transportArrows.target_proj P) k ≫ Φ.hom =
      finishAt P (cylinderArrows K) k := by
    rw [← cancel_mono (fibre P _).ι, Category.assoc, fibreIsoOfIsPullback_hom_ι, fibreMap,
      Subcomplex.lift_ι_assoc, Category.assoc, transportArrows.target_ι]
    exact (Subcomplex.lift_ι _ _).symm
  have hstart := isEquivalence_startFibre (f := cylinderArrows K) hP k
  obtain ⟨hX, hY, s, hs₁, hs₂⟩ := id hstart
  have hs : IsEquivalence s := ⟨hY, hX, _, hs₂.symm, hs₁.symm⟩
  have : Quasicategory (fibre q k : SSet.{u}) := quasicategory_fibre q k
  have := hP.1
  have : Quasicategory (fibre P ((cylinderArrows K ≫ arrowEnd _ 1).app _ k) : SSet.{u}) :=
    quasicategory_fibre P _
  refine ⟨s ≫ fibreMap m hm.1 k, Φ.inv ≫ fibreMap t ht.1 k, hs.comp (hm.isEquivalence_fibreMap k),
    ?_, ?_⟩
  · have : IsIso Φ.inv := Φ.symm.isIso_hom
    exact (isEquivalence_of_isIso Φ.inv).comp (ht.isEquivalence_fibreMap k)
  · have h₁ := hmt.fibreMap (p := transportArrows.proj P) (hF := by rw [Category.assoc, hm.1])
      (hG := by rw [Category.assoc, ht.1, transportArrows.target_proj]) k
    rw [← hcomp m r hm.1 rfl, ← hcomp _ t (transportArrows.target_proj P) ht.1] at h₁
    have h₂ := (areNaturallyEquivalent_start_comp hP k hG).symm.comp_right
      (Φ.inv ≫ fibreMap t ht.1 k)
    rw [← hΦ] at h₂
    simp only [Category.assoc, Iso.hom_inv_id_assoc] at h₂
    have h₃ := hs₂.comp_right (G ≫ Φ.inv ≫ fibreMap t ht.1 k)
    have h₄ := (h₁.trans h₂).comp_left s
    simp only [Category.assoc, Category.id_comp] at h₃ h₄ ⊢
    exact h₄.trans h₃

/-- **On the values at `(k, 0)` and `(k, 1)` a map associated to the elements of a diagram on
`K × Δ¹` is the functor of the edge `{k} × Δ¹`.** -/
theorem IsAssociatedMap.exists_values
    {D : SSet.uliftFunctor.{u + 1, u}.obj (K ⊗ Δ[1]) ⟶ CatInfty.{u}}
    (h : IsAssociatedMap (catElements.proj D) q r) (k : K _⦋0⦌) :
    ∃ (a : (CatInfty.obj (D.app _ ⟨(cylinderArrows K ≫ arrowEnd _ 0).app _ k⟩)).obj ⟶
        fibre (r ≫ q) k)
      (b : (CatInfty.obj (D.app _ ⟨(cylinderArrows K ≫ arrowEnd _ 1).app _ k⟩)).obj ⟶ fibre q k),
      IsEquivalence a ∧ IsEquivalence b ∧ AreNaturallyEquivalent (a ≫ fibreMap r rfl k)
        ((CatInfty.functor ((Edge.mk (X := SSet.uliftFunctor.{u + 1, u}.obj (K ⊗ Δ[1]))
          (ULift.up (edgeAt (cylinderArrows K) k).edge)
          (congrArg ULift.up (edgeAt (cylinderArrows K) k).src_eq)
          (congrArg ULift.up (edgeAt (cylinderArrows K) k).tgt_eq)).map D)).hom ≫ b) := by
  have hP := isCoCartesianFibration_catElementsProj D
  obtain ⟨G, hG⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hP
    (edgeAt (cylinderArrows K) k)
  obtain ⟨a, b, ha, hb, hab⟩ := h.exists_fibres hP k hG
  have : Quasicategory (fibre q k : SSet.{u}) := hb.2.1
  have key : ∀ {A B : SSet.{u}} {i : A ⟶ (fibre (catElements.proj D)
        ((cylinderArrows K ≫ arrowEnd _ 0).app _ k) : SSet.{u})}
      {j : B ⟶ (fibre (catElements.proj D) ((cylinderArrows K ≫ arrowEnd _ 1).app _ k) : SSet.{u})}
      {F : A ⟶ B}, IsEquivalence i → IsEquivalence j → AreNaturallyEquivalent (i ≫ G) (F ≫ j) →
      ∃ (a : A ⟶ fibre (r ≫ q) k) (b : B ⟶ fibre q k), IsEquivalence a ∧ IsEquivalence b ∧
        AreNaturallyEquivalent (a ≫ fibreMap r rfl k) (F ≫ b) := fun {A B i j F} hi hj hF => by
    refine ⟨i ≫ a, j ≫ b, hi.comp ha, hj.comp hb, ?_⟩
    have h₁ := hab.comp_left i
    have h₂ := hF.comp_right b
    simp only [Category.assoc] at h₁ h₂ ⊢
    exact h₁.trans h₂
  exact key (isEquivalence_fibreInclusion D _) (isEquivalence_fibreInclusion D _)
    (areNaturallyEquivalent_fibreInclusion_comp_associated D _ G hG)

end InfinityCat
