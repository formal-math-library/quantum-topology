import Canon.Lemmas.InfinityCat.CatElements.ClassifiedEdge
import Canon.Lemmas.InfinityCat.TraceFunctor.Cone
import Canon.Lemmas.Supplements.AlgebrasUnder.HomotopicMaps
import Canon.Lemmas.SSet.CodiscreteHomotopy

/-!
# Diagrams on a cylinder that connect two maps

A diagram of infinity-categories on `K × Δ¹` classifies a functor over `K` from the fibration of its
first end to that of its last end.  Without a choice of this functor, a map over `K` from the whole
fibration to a coCartesian fibration `Y` restricts to maps from the two ends; if the second of these
identifies the last end with `Y`, then the first is the functor.

## Main definitions and results

* `InfinityCat.ConnectsMaps`: the diagram connects the maps.
* `InfinityCat.ConnectsMaps.areNaturallyEquivalentOver`: the functor at a vertex.
* `InfinityCat.ConnectsMaps.of_homotopy`: a natural equivalence of diagrams that is constant at both
  ends does not change the maps.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Limits Opposite
open FurtherTheory Supplements.AlgebrasUnder

noncomputable section

namespace InfinityCat

variable {K Y : SSet.{u}} {p p' : SSet.uliftFunctor.{u + 1, u}.obj K ⟶ CatInfty.{u}}
  {D D' : SSet.uliftFunctor.{u + 1, u}.obj (K ⊗ Δ[1]) ⟶ CatInfty.{u}}

/-- The diagram `D` on `K × Δ¹`, with the ends `p` and `p'`, *connects* the map `u` from the
fibration of `p` with the map `v` from that of `p'`: a map over `K` from the fibration of `D`, which
keeps coCartesian edges, restricts to `u` and to `v`, up to equivalence over `K`. -/
def ConnectsMaps (h₀ : p = SSet.uliftFunctor.{u + 1, u}.map ι₀ ≫ D)
    (h₁ : p' = SSet.uliftFunctor.{u + 1, u}.map ι₁ ≫ D) (q : Y ⟶ K) (u : catElements p ⟶ Y)
    (v : catElements p' ⟶ Y) : Prop :=
  ∃ G : catElements D ⟶ Y, G ≫ q = catElements.proj D ≫ fst K Δ[1] ∧
    (∀ e, IsCoCartesianEdge (catElements.proj D) e → IsCoCartesianEdge q (G.app _ e)) ∧
      AreNaturallyEquivalentOver q (partOf h₀ ≫ G) u ∧
        AreNaturallyEquivalentOver q (partOf h₁ ≫ G) v

variable {h₀ : p = SSet.uliftFunctor.{u + 1, u}.map ι₀ ≫ D}
  {h₁ : p' = SSet.uliftFunctor.{u + 1, u}.map ι₁ ≫ D} {q : Y ⟶ K} {u : catElements p ⟶ Y}
  {v : catElements p' ⟶ Y}

/-- At a vertex of `K` the maps differ by the functor of the diagram. -/
theorem ConnectsMaps.areNaturallyEquivalentOver [Quasicategory K] (hq : IsCoCartesianFibration q)
    (h : ConnectsMaps h₀ h₁ q u v) (k : K _⦋0⦌) (e : Edge (p.app _ ⟨k⟩) (p'.app _ ⟨k⟩))
    (he : e.edge = D.app _ ⟨SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]))⟩) :
    AreNaturallyEquivalentOver q (catElements.inclusion p k ≫ u)
      ((CatInfty.functor e).hom ≫ catElements.inclusion p' k ≫ v) := by
  subst h₀ h₁
  obtain ⟨G, hG, hGc, hu, hv⟩ := h
  have := quasicategory_cylinder K
  have hD := isCoCartesianFibration_catElementsProj D
  have := hD.1
  let α : Edge ((ι₀ : K ⟶ K ⊗ Δ[1]).app _ k) ((ι₁ : K ⟶ K ⊗ Δ[1]).app _ k) :=
    Edge.mk (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1])))
      ((congrArg _ (congrArg SSet.yonedaEquiv (Category.comp_id _)).symm).trans
        ((δ_one_component (𝟙 _) k).trans rfl))
      ((congrArg _ (congrArg SSet.yonedaEquiv (Category.comp_id _)).symm).trans
        ((δ_zero_component (𝟙 _) k).trans rfl))
  have key := (show IsClassifyingEquivalence D (catElements.proj D) (𝟙 _) from
    ⟨hD, CatTransfer.isEquivalenceOver_refl _⟩).areNaturallyEquivalentOver_functor_comp hq
      (fst K Δ[1]) G hG hGc α (SSet.yonedaEquiv_const_one k)
  have hi (i : K ⟶ K ⊗ Δ[1]) : catElements.inclusion (SSet.uliftFunctor.{u + 1, u}.map i ≫ D) k ≫
      partOf (r := i) (χ := D) rfl = catElements.inclusion D (i.app _ k) :=
    (congrArg (_ ≫ ·) (Category.id_comp _)).trans (inclusion_comp_elementsPull D i k)
  obtain rfl : e = (Edge.mk (X := SSet.uliftFunctor.{u + 1, u}.obj (K ⊗ Δ[1])) (ULift.up α.edge)
    (congrArg ULift.up α.src_eq) (congrArg ULift.up α.tgt_eq)).map D := Edge.ext he
  have h₀ := CatTransfer.areNaturallyEquivalentOver_comp_left (catElements.inclusion _ k) hu
  have h₁ := CatTransfer.areNaturallyEquivalentOver_comp_left (catElements.inclusion _ k) hv
  rw [← Category.assoc, hi] at h₀ h₁
  rw [Category.id_comp] at key
  exact CatTransfer.areNaturallyEquivalentOver_trans hq
    (CatTransfer.areNaturallyEquivalentOver_symm hq h₀)
    (CatTransfer.areNaturallyEquivalentOver_trans hq key
      (CatTransfer.areNaturallyEquivalentOver_comp_left _ h₁))

/-- The two ends of a cylinder, as one map. -/
def cylinderEnds (K : SSet.{u}) :
    K ⊗ (Functor.const SimplexCategoryᵒᵖ).obj (ULift.{u} (Fin 2)) ⟶ K ⊗ Δ[1] :=
  K ◁ { app := fun d => ↾fun i => stdSimplex.const 1 i.down d }

instance : Mono (cylinderEnds K) :=
  have : ∀ d, Mono ((cylinderEnds K).app d) := fun d => (mono_iff_injective _).2 fun _ _ h =>
    Prod.ext (congrArg (fun z : (K ⊗ Δ[1] : SSet.{u}).obj d => z.1) h) (ULift.ext _ _ (congrArg
      (fun z : (K ⊗ Δ[1] : SSet.{u}).obj d => stdSimplex.asOrderHom z.2 0) h))
  NatTrans.mono_of_mono_app _

/-- **Naturally equivalent diagrams connect the same maps**, if the natural equivalence is constant
at both ends. -/
theorem ConnectsMaps.of_homotopy [Quasicategory K]
    {H : SSet.uliftFunctor.{u + 1, u}.obj (K ⊗ Δ[1]) ⊗ Δ[1] ⟶ CatInfty.{u}} (hD : ι₀ ≫ H = D')
    (hD' : ι₁ ≫ H = D) (hH : IsInvertibleTransformation H)
    (hp : SSet.uliftFunctor.{u + 1, u}.map ι₀ ▷ Δ[1] ≫ H = fst _ _ ≫ p)
    (hp' : SSet.uliftFunctor.{u + 1, u}.map ι₁ ▷ Δ[1] ≫ H = fst _ _ ≫ p')
    (k₀ : p = SSet.uliftFunctor.{u + 1, u}.map ι₀ ≫ D')
    (k₁ : p' = SSet.uliftFunctor.{u + 1, u}.map ι₁ ≫ D') (h : ConnectsMaps h₀ h₁ q u v) :
    ConnectsMaps k₀ k₁ q u v := by
  have := quasicategory_cylinder K
  have : KanComplex ((Functor.const SimplexCategoryᵒᵖ).obj (ULift.{u} (Fin 2)) : SSet.{u}) :=
    SSet.kanComplex_const _
  let N : SSet.{u} := K ⊗ (Functor.const SimplexCategoryᵒᵖ).obj (ULift.{u} (Fin 2))
  have : Quasicategory N := quasicategory_tensorObj _ _
  let i : N ⟶ K ⊗ Δ[1] := cylinderEnds K
  let φ := SSet.uliftFunctor.{u + 1, u}.map i ≫ D'
  have hφ : SSet.uliftFunctor.{u + 1, u}.map i ▷ Δ[1] ≫ H = fst _ _ ≫ φ := by
    ext d ⟨⟨k, ⟨l⟩⟩, s⟩
    let a : (SSet.uliftFunctor.{u + 1, u}.obj K).obj d := ⟨k⟩
    let z : (SSet.uliftFunctor.{u + 1, u}.obj K ⊗ Δ[1] : SSet.{u + 1}).obj d := (a, s)
    fin_cases l
    · exact (ConcreteCategory.congr_hom (NatTrans.congr_app hp d) z).trans
        (ConcreteCategory.congr_hom (NatTrans.congr_app k₀ d) a)
    · exact (ConcreteCategory.congr_hom (NatTrans.congr_app hp' d) z).trans
        (ConcreteCategory.congr_hom (NatTrans.congr_app k₁ d) a)
  have hφ' : φ = SSet.uliftFunctor.{u + 1, u}.map i ≫ D := by
    rw [← hD', ← SSet.ι₁_comp_assoc, hφ, reassoc_of% SSet.ι₁_fst]
  obtain ⟨g, hg, hg'⟩ := exists_isEquivalenceOver_of_constant hD hD' hH hφ rfl hφ'
  obtain ⟨G, hG, hGc, hu, hv⟩ := h
  obtain ⟨-, hgc, -⟩ := CatTransfer.exists_inverse_preserving
    (isCoCartesianFibration_catElementsProj D') (isCoCartesianFibration_catElementsProj D) hg
  have key {r : K ⟶ K ⊗ Δ[1]} {r' : K ⟶ N} (hr : r = r' ≫ i)
      {ψ : SSet.uliftFunctor.{u + 1, u}.obj K ⟶ CatInfty.{u}}
      (h : ψ = SSet.uliftFunctor.{u + 1, u}.map r ≫ D')
      (h' : ψ = SSet.uliftFunctor.{u + 1, u}.map r ≫ D) : partOf h ≫ g = partOf h' := by
    subst hr
    have e : ψ = SSet.uliftFunctor.{u + 1, u}.map r' ≫ φ := h
    rw [← partOf_comp (χ := D') rfl e, ← partOf_comp hφ' e, Category.assoc, hg']
  let j (l : Fin 2) : K ⟶ N := lift (𝟙 K) { app := fun d => ↾fun _ => ⟨l⟩ }
  refine ⟨g ≫ G, by rw [Category.assoc, hG, reassoc_of% hg.1], fun e he => hGc _ (hgc _ he),
    (congrArg (AreNaturallyEquivalentOver q · u) ?_).mpr hu,
    (congrArg (AreNaturallyEquivalentOver q · v) ?_).mpr hv⟩
  · exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ G) (key (r' := j 0) rfl k₀ h₀))
  · exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ G) (key (r' := j 1) rfl k₁ h₁))

end InfinityCat
