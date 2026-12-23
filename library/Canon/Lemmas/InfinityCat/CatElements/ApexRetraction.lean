import Canon.InfinityCat.NerveHomotopy
import Canon.Lemmas.InfinityCat.CatColimits.CoconeOfMap
import Canon.Lemmas.InfinityCat.CatElements.EdgeTransport
import Canon.Lemmas.InfinityCat.CatTransfer.LastVertex
import Canon.Lemmas.InfinityCat.EquivalenceCalculus
import Mathlib.AlgebraicTopology.Quasicategory.Nerve

/-!
# The retraction of elements to an apex

Let the shape of a diagram of infinity-categories contract onto a vertex, the apex, as the nerve
of a category with a terminal object does.  The elements of the diagram retract onto the value at
the apex, and a map out of the elements that inverts the transport edges is determined, up to
natural equivalence, by its restriction to that value (Lurie, *Higher topos theory*,
Corollary 3.3.4.3).

## Main results

* `InfinityCat.areNaturallyEquivalent_inclusion_comp_of_edge`: such a map turns the functor of an
  edge into a natural equivalence of its restrictions.
* `InfinityCat.exists_apexRetraction`, `InfinityCat.exists_apexRetraction_of_isTerminal`: the
  retraction.
* `InfinityCat.InvertsTransport.areNaturallyEquivalent_of_inclusion`,
  `InfinityCat.InvertsTransport.areNaturallyEquivalent_of_isTerminal`: uniqueness.
-/

universe v w

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet Limits

namespace InfinityCat

section Edge

variable {K : SSet.{w}} {p : SSet.uliftFunctor.{w + 1, w}.obj K ⟶ CatInfty.{w}}
  {T : SSet.{w}} [Quasicategory T] {R : catElements p ⟶ T}

/-- A homotopy of elements with transport edges as components becomes, after a map that inverts
them, a natural equivalence. -/
theorem InvertsTransport.areNaturallyEquivalent_of_homotopy (hR : InvertsTransport p R)
    {A : SSet.{w}} (G : A ⊗ Δ[1] ⟶ catElements p)
    (hG : ∀ k : A _⦋0⦌, IsTransportEdge CatObj.forget p
      (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ G))) :
    AreNaturallyEquivalent ((ι₀ ≫ G) ≫ R) ((ι₁ ≫ G) ≫ R) := by
  refine ⟨G ≫ R, (Category.assoc _ _ _).symm, (Category.assoc _ _ _).symm, fun k => ?_⟩
  refine (isInvertibleEdge_iff_edge _).2 ?_
  exact cast (congrArg T.IsInvertibleEdge
    ((SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv (Category.assoc _ _ _))))
    (hR _ (hG k))

/-- **Along an edge, a map that inverts transport restricts at the start to the functor of the
edge followed by its restriction at the end.** -/
theorem areNaturallyEquivalent_inclusion_comp_of_edge (hR : InvertsTransport p R)
    {s t : K _⦋0⦌} (a : Edge s t) :
    AreNaturallyEquivalent (catElements.inclusion p s ≫ R)
      ((CatInfty.functor ((Edge.mk (X := SSet.uliftFunctor.{w + 1, w}.obj K) (ULift.up a.edge)
        (congrArg ULift.up a.src_eq) (congrArg ULift.up a.tgt_eq)).map p)).hom ≫
          catElements.inclusion p t ≫ R) := by
  obtain ⟨σ, rfl, rfl⟩ := a
  obtain ⟨-, hc⟩ := isCoCartesianTransformation_edgeTransport p σ
  have h := hR.areNaturallyEquivalent_of_homotopy (edgeTransport p σ) fun k =>
    (isCoCartesianEdge_iff_isTransportEdge p).1 (hc k)
  have e := congrArg₂ (fun U V => AreNaturallyEquivalent (U ≫ R) (V ≫ R))
    (ι₀_edgeTransport p σ) (ι₁_edgeTransport p σ)
  refine cast ?_ (e.mp h)
  exact congrArg₂ AreNaturallyEquivalent rfl
    ((Category.assoc _ _ _).trans ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) (Category.assoc _ _ _).symm)))

end Edge

section Contraction

variable {K : SSet.{w}} [Quasicategory K]
  {p : SSet.uliftFunctor.{w + 1, w}.obj K ⟶ CatInfty.{w}} {t : K _⦋0⦌} {H : K ⊗ Δ[1] ⟶ K}
  (h₀ : ι₀ ≫ H = 𝟙 K) (h₁ : ι₁ ≫ H = SSet.const t)
  (ht : lift (SSet.const t) (𝟙 (Δ[1] : SSet.{w})) ≫ H = SSet.const t)

include h₀ h₁ ht

/-- **The elements retract onto the value at an apex**, by a map that inverts transport. -/
theorem exists_apexRetraction :
    ∃ R : catElements p ⟶ (CatInfty.obj (p.app _ ⟨t⟩)).obj, InvertsTransport p R ∧
      AreNaturallyEquivalent (catElements.inclusion p t ≫ R) (𝟙 _) := by
  obtain ⟨r, -, hr, -, -, -, hi⟩ :=
    CatTransfer.exists_retraction_of_contraction (isCoCartesianFibration_catElementsProj p)
      t H h₀ h₁ ht
  obtain ⟨hV, -, γ, hγ, -⟩ := isEquivalence_fibreInclusion p t
  refine ⟨r ≫ γ, fun c hc => LocalizationExistence.isInvertibleEdge_app γ
    (hi c ((isCoCartesianEdge_iff_isTransportEdge p).2 hc)), ?_⟩
  have e : catElements.inclusion p t ≫ r ≫ γ =
      elements.fibreInclusion CatObj.forget p t ≫ γ :=
    (Category.assoc _ _ _).trans (congrArg (elements.fibreInclusion CatObj.forget p t ≫ ·)
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ γ) hr).trans (Category.id_comp γ))))
  exact e ▸ hγ.symm

/-- **A map that inverts transport is determined by its restriction to the value at an apex.** -/
theorem InvertsTransport.areNaturallyEquivalent_of_inclusion {T : SSet.{w}} [Quasicategory T]
    {R R' : catElements p ⟶ T} (hR : InvertsTransport p R) (hR' : InvertsTransport p R')
    (h : AreNaturallyEquivalent (catElements.inclusion p t ≫ R)
      (catElements.inclusion p t ≫ R')) :
    AreNaturallyEquivalent R R' := by
  obtain ⟨r, G, -, hG₀, hG₁, hG, -⟩ :=
    CatTransfer.exists_retraction_of_contraction (isCoCartesianFibration_catElementsProj p)
      t H h₀ h₁ ht
  obtain ⟨-, hF, γ, -, hγ⟩ := isEquivalence_fibreInclusion p t
  have key : ∀ {U : catElements p ⟶ T}, InvertsTransport p U →
      AreNaturallyEquivalent U ((r ≫ γ) ≫ catElements.inclusion p t ≫ U) := fun {U} hU => by
    have e := hU.areNaturallyEquivalent_of_homotopy G fun k =>
      (isCoCartesianEdge_iff_isTransportEdge p).1 (CatTransfer.component_eq G k ▸ hG k _)
    rw [hG₀, Category.id_comp, hG₁] at e
    refine e.trans ?_
    have e' := ((hγ.symm.comp_left r).comp_right
      ((fibre (catElements.proj p) t).ι ≫ U))
    simp only [Category.assoc] at e' ⊢
    exact e'
  exact (key hR).trans ((h.comp_left _).trans (key hR').symm)

end Contraction

section Terminal

variable {J : Type w} [Category.{v} J]

/-- The homotopy of the nerve from the identity to a terminal object is constant there. -/
theorem lift_const_nerveHomotopy_of_isTerminal {t : J} (ht : IsTerminal t)
    (α : 𝟭 J ⟶ (Functor.const J).obj t) :
    lift (SSet.const (nerveEquiv.symm t)) (𝟙 (Δ[1] : SSet.{max w v})) ≫ nerveHomotopy α =
      SSet.const (nerveEquiv.symm t) := by
  ext n s
  have hobj : ∀ i, (((lift (SSet.const (nerveEquiv.symm t)) (𝟙 _) ≫ nerveHomotopy α).app n)
      s).obj i = t := fun i => by
    change (transformationFunctor α).obj ((stdSimplex.objEquiv s).toOrderHom i, t) = t
    generalize (stdSimplex.objEquiv s).toOrderHom i = b
    match b with
    | 0 => rfl
    | 1 => rfl
  exact CategoryTheory.Functor.ext hobj fun _ j _ =>
    (ht.ofIso (eqToIso (hobj j).symm)).hom_ext _ _

variable {p : SSet.uliftFunctor.{(max w v) + 1, max w v}.obj (nerve J) ⟶ CatInfty.{max w v}}
  {t : J} (ht : IsTerminal t)

include ht

/-- The contraction of the nerve onto a terminal object. -/
theorem exists_nerve_contraction :
    ∃ H : nerve J ⊗ Δ[1] ⟶ nerve J, ι₀ ≫ H = 𝟙 _ ∧ ι₁ ≫ H = SSet.const (nerveEquiv.symm t) ∧
      lift (SSet.const (nerveEquiv.symm t)) (𝟙 _) ≫ H = SSet.const (nerveEquiv.symm t) := by
  let α : 𝟭 J ⟶ (Functor.const J).obj t :=
    { app := fun j => ht.from j, naturality := fun _ _ _ => ht.hom_ext _ _ }
  refine ⟨nerveHomotopy α, ?_, ?_, lift_const_nerveHomotopy_of_isTerminal ht α⟩
  · rw [ι₀_nerveHomotopy]
    ext n σ
    rfl
  · rw [ι₁_nerveHomotopy, nerveMap_const]

/-- Over a category with a terminal object the elements retract onto the value there. -/
theorem exists_apexRetraction_of_isTerminal :
    ∃ R : catElements p ⟶ (CatInfty.obj (p.app _ ⟨nerveEquiv.symm t⟩)).obj,
      InvertsTransport p R ∧
        AreNaturallyEquivalent (catElements.inclusion p (nerveEquiv.symm t) ≫ R) (𝟙 _) := by
  obtain ⟨H, h₀, h₁, hs⟩ := exists_nerve_contraction ht
  exact exists_apexRetraction h₀ h₁ hs

/-- Over a category with a terminal object a map that inverts transport is determined by its
restriction to the value there. -/
theorem InvertsTransport.areNaturallyEquivalent_of_isTerminal {T : SSet.{max w v}}
    [Quasicategory T] {R R' : catElements p ⟶ T} (hR : InvertsTransport p R)
    (hR' : InvertsTransport p R')
    (h : AreNaturallyEquivalent (catElements.inclusion p (nerveEquiv.symm t) ≫ R)
      (catElements.inclusion p (nerveEquiv.symm t) ≫ R')) :
    AreNaturallyEquivalent R R' := by
  obtain ⟨H, h₀, h₁, hs⟩ := exists_nerve_contraction ht
  exact InvertsTransport.areNaturallyEquivalent_of_inclusion h₀ h₁ hs hR hR' h

end Terminal

end InfinityCat
