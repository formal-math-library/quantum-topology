import Canon.InfinityCat.SymmetricMonoidalFamily
import Canon.Lemmas.InfinityCat.CoCartesianEdgeComp
import Canon.Lemmas.InfinityCat.CoCartesianQuasicategoryBase
import Canon.Lemmas.InfinityCat.CoCartesianTransport
import Canon.Lemmas.InfinityCat.CylinderNerve
import Canon.Lemmas.InfinityCat.FamilyFibres
import Canon.Lemmas.InfinityCat.PrLDuality.InvertibleExtension
import Canon.Lemmas.InfinityCat.Segal.PullbackEdges
import Canon.Lemmas.InfinityCat.Thickening
import Canon.Lemmas.SSet.HomotopyEdge

/-!
# Transport in a family is symmetric monoidal

Let `X` map by a coCartesian fibration to `S × N(Fin_*)`.  Along every edge of `S` the fibre over
its source has an associated functor to the fibre over its target which is compatible with the
maps to `N(Fin_*)` and preserves coCartesian edges.

## Main results

* `InfinityCat.isCoCartesianEdge_fst_of_invertible`: edges of a product with an invertible
  second component are coCartesian for the first projection.
* `InfinityCat.IsCoCartesianFibration.exists_fibre_transport`: the transformation, over the
  product.
* `InfinityCat.IsCoCartesianFibration.exists_isAssociatedFunctor_isSymMonFunctor`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {X S : SSet.{u}}

/-- An edge of a product with a quasicategory whose second component is invertible is coCartesian
for the first projection. -/
theorem isCoCartesianEdge_fst_of_invertible {S K : SSet.{u}} [Quasicategory K]
    {e : (S ⊗ K : SSet.{u}) _⦋1⦌} (he : K.IsInvertibleEdge e.2) :
    IsCoCartesianEdge (fst S K) e := by
  intro n σ₀ τ h hd
  obtain ⟨σ, hσ, -⟩ := isCoCartesianEdge_of_invertible he n (σ₀ ≫ snd S K)
    (stdSimplex.isTerminalObj₀.from _) (stdSimplex.isTerminalObj₀.hom_ext _ _)
    (congrArg Prod.snd hd)
  refine ⟨lift τ σ, ?_, lift_fst _ _⟩
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, lift_fst, h]
  · rw [Category.assoc, lift_snd, hσ]

/-- The fibre of the first component over a vertex is the pullback along the slice at it. -/
theorem isPullback_fibre_lift {T : SSet.{u}} (q₁ : X ⟶ S) (q₂ : X ⟶ T) (s : S _⦋0⦌) :
    IsPullback (fibre q₁ s).ι ((fibre q₁ s).ι ≫ q₂) (lift q₁ q₂) (lift (SSet.const s) (𝟙 T)) := by
  have h := isPullback_fibre_slice (lift q₁ q₂) s
  rw [lift_fst, lift_snd] at h
  exact h

/-- The end of a transformation out of a fibre with coCartesian components preserves coCartesian
edges. -/
theorem IsCoCartesianFibration.isCoCartesianEdge_app_of_transformation [Quasicategory S]
    {q₁ : X ⟶ S} {q₂ : X ⟶ NFin.{u}} (hq : IsCoCartesianFibration (lift q₁ q₂))
    {s t : S _⦋0⦌} {G : (fibre q₁ s : SSet.{u}) ⊗ Δ[1] ⟶ X}
    {F : (fibre q₁ s : SSet.{u}) ⟶ fibre q₁ t} (hG₀ : ι₀ ≫ G = (fibre q₁ s).ι)
    (hG₁ : ι₁ ≫ G = F ≫ (fibre q₁ t).ι)
    (hGc : ∀ x, IsCoCartesianEdge (lift q₁ q₂) (yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ G)))
    {e : (fibre q₁ s : SSet.{u}) _⦋1⦌} (he : IsCoCartesianEdge ((fibre q₁ s).ι ≫ q₂) e) :
    IsCoCartesianEdge ((fibre q₁ t).ι ≫ q₂) (F.app _ e) := by
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  have : Quasicategory (S ⊗ NFin.{u}) :=
    have := innerFibration_fst S NFin.{u}
    quasicategory_of_innerFibration (fst S NFin.{u})
  refine IsCoCartesianEdge.of_isPullback (isPullback_fibre_lift q₁ q₂ t) ?_
  have hvert : ∀ x : (fibre q₁ s : SSet.{u}) _⦋0⦌, IsCoCartesianEdge (lift q₁ q₂)
      (G.app _ ((fibre q₁ s : SSet.{u}).σ 0 x, yonedaEquiv (𝟙 (Δ[1] : SSet.{u})))) := by
    intro x
    have h := hGc x
    rw [yonedaEquiv_comp, show yonedaEquiv (lift (SSet.const x) (𝟙 (Δ[1] : SSet.{u}))) =
      ((fibre q₁ s : SSet.{u}).σ 0 x, yonedaEquiv (𝟙 (Δ[1] : SSet.{u}))) from
        Prod.ext (yonedaEquiv_const_one x) rfl] at h
    exact h
  have hdiag := IsCoCartesianEdge.long_of_triangle hq.1 (G.app _ (cylinderUpper e))
    (by
      rw [← δ_naturality_apply, δ_two_cylinderUpper]
      exact (congrArg (IsCoCartesianEdge (lift q₁ q₂))
        (congrArg (fun φ => φ.app _ e) hG₀)).mpr
          (hq.isCoCartesianEdge_app_of_isPullback (isPullback_fibre_lift q₁ q₂ s) he))
    (by rw [← δ_naturality_apply, δ_zero_cylinderUpper]; exact hvert _)
  rw [← δ_naturality_apply, δ_one_cylinderUpper] at hdiag
  have hlow := IsCoCartesianEdge.second_of_triangle hq.1 (G.app _ (cylinderLower e))
    (by rw [← δ_naturality_apply, δ_two_cylinderLower]; exact hvert _)
    (by rw [← δ_naturality_apply, δ_one_cylinderLower]; exact hdiag)
  rw [← δ_naturality_apply, δ_zero_cylinderLower] at hlow
  exact (congrArg (IsCoCartesianEdge (lift q₁ q₂))
    (congrArg (fun φ => φ.app _ e) hG₁)).mp hlow

/-- In a coCartesian fibration over `S × N(Fin_*)` the fibre over the source of an edge of `S` has
a transformation over the edge and constant in `N(Fin_*)`, with coCartesian components, to a map
to the fibre over the target. -/
theorem IsCoCartesianFibration.exists_fibre_transport [Quasicategory S]
    {q₁ : X ⟶ S} {q₂ : X ⟶ NFin.{u}} (hq : IsCoCartesianFibration (lift q₁ q₂))
    {s t : S _⦋0⦌} (f : SSet.Edge s t) :
    ∃ (G : (fibre q₁ s : SSet.{u}) ⊗ Δ[1] ⟶ X) (F : (fibre q₁ s : SSet.{u}) ⟶ fibre q₁ t),
      G ≫ q₁ = snd _ _ ≫ yonedaEquiv.symm f.edge ∧
      G ≫ q₂ = fst _ _ ≫ (fibre q₁ s).ι ≫ q₂ ∧
      ι₀ ≫ G = (fibre q₁ s).ι ∧ ι₁ ≫ G = F ≫ (fibre q₁ t).ι ∧
      ∀ x, IsCoCartesianEdge (lift q₁ q₂) (yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ G)) := by
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  have : Quasicategory (S ⊗ NFin.{u}) :=
    have := innerFibration_fst S NFin.{u}
    quasicategory_of_innerFibration (fst S NFin.{u})
  let H : (fibre q₁ s : SSet.{u}) ⊗ Δ[1] ⟶ S ⊗ NFin.{u} :=
    lift (snd _ _ ≫ yonedaEquiv.symm f.edge) (fst _ _ ≫ (fibre q₁ s).ι ≫ q₂)
  have hH : ι₀ ≫ H = (fibre q₁ s).ι ≫ lift q₁ q₂ := by
    rw [comp_lift, comp_lift, ι₀_snd_yonedaEquiv_symm, f.src_eq, ι₀_fst_assoc]
    exact congrArg (fun a => lift a _) (fibre_ι_comp q₁ s).symm
  obtain ⟨G, hG, hG₀, hGc⟩ := hq.exists_coCartesian_homotopy _ H hH
  have hG₁ : G ≫ q₁ = snd _ _ ≫ yonedaEquiv.symm f.edge := by
    exact (congrArg (G ≫ ·) (lift_fst q₁ q₂).symm).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ fst S NFin.{u}) hG).trans (lift_fst _ _)))
  have hG₂ : G ≫ q₂ = fst _ _ ≫ (fibre q₁ s).ι ≫ q₂ := by
    exact (congrArg (G ≫ ·) (lift_snd q₁ q₂).symm).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ snd S NFin.{u}) hG).trans (lift_snd _ _)))
  refine ⟨G, Subcomplex.lift (ι₁ ≫ G) (range_le_fibre _ _ _ (by
      rw [Category.assoc, hG₁, ι₁_snd_yonedaEquiv_symm, f.tgt_eq])), hG₁, hG₂, hG₀,
    (Subcomplex.lift_ι _ _).symm, hGc⟩

/-- A transformation over an edge, constant in `N(Fin_*)`, with coCartesian components, gives an
associated symmetric monoidal functor. -/
theorem IsCoCartesianFibration.isAssociatedFunctor_isSymMonFunctor_of_transport [Quasicategory S]
    {q₁ : X ⟶ S} {q₂ : X ⟶ NFin.{u}} (hq : IsCoCartesianFibration (lift q₁ q₂))
    {s t : S _⦋0⦌} {f : SSet.Edge s t} {G : (fibre q₁ s : SSet.{u}) ⊗ Δ[1] ⟶ X}
    {F : (fibre q₁ s : SSet.{u}) ⟶ fibre q₁ t} (hG₁ : G ≫ q₁ = snd _ _ ≫ yonedaEquiv.symm f.edge)
    (hG₂ : G ≫ q₂ = fst _ _ ≫ (fibre q₁ s).ι ≫ q₂) (hG₀ : ι₀ ≫ G = (fibre q₁ s).ι)
    (hF : ι₁ ≫ G = F ≫ (fibre q₁ t).ι)
    (hGc : ∀ x, IsCoCartesianEdge (lift q₁ q₂)
      (yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ G))) :
    IsAssociatedFunctor q₁ f F ∧
      IsSymMonFunctor ((fibre q₁ s).ι ≫ q₂) ((fibre q₁ t).ι ≫ q₂) F := by
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  refine ⟨⟨G, ⟨hG₁, fun x => ?_⟩, hG₀, hF⟩, ?_, fun e he => ?_⟩
  · refine (congrArg (fun φ => IsCoCartesianEdge φ (yonedaEquiv
      (lift (SSet.const x) (𝟙 (Δ[1] : SSet.{u})) ≫ G))) (lift_fst q₁ q₂)).mp
        ((hGc x).comp_of_app (isCoCartesianEdge_fst_of_invertible ?_))
    have h₂ : (lift (SSet.const x) (𝟙 Δ[1]) ≫ G) ≫ q₂ =
        SSet.const (q₂.app _ x.1) := by
      rw [Category.assoc, hG₂, lift_fst_assoc, const_comp]
      rfl
    have h₃ : ((lift q₁ q₂).app _ (yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ G))).2 =
        NFin.{u}.σ 0 (q₂.app _ x.1) := by
      refine Eq.trans ?_ (yonedaEquiv_const_one _)
      rw [← h₂, yonedaEquiv_comp]
      rfl
    rw [h₃]
    exact ⟨(SSet.Edge.InvStruct.invStructId _).ofEq rfl⟩
  · rw [← Category.assoc, ← hF, Category.assoc, hG₂, ι₁_fst_assoc]
  · exact hq.isCoCartesianEdge_app_of_transformation hG₀ hF hGc he

/-- In a coCartesian fibration over `S × N(Fin_*)` transport along an edge of `S` is compatible
with `N(Fin_*)` and preserves coCartesian edges. -/
theorem IsCoCartesianFibration.exists_isAssociatedFunctor_isSymMonFunctor [Quasicategory S]
    {q₁ : X ⟶ S} {q₂ : X ⟶ NFin.{u}} (hq : IsCoCartesianFibration (lift q₁ q₂))
    {s t : S _⦋0⦌} (f : SSet.Edge s t) :
    ∃ F : (fibre q₁ s : SSet.{u}) ⟶ fibre q₁ t, IsAssociatedFunctor q₁ f F ∧
      IsSymMonFunctor ((fibre q₁ s).ι ≫ q₂) ((fibre q₁ t).ι ≫ q₂) F := by
  obtain ⟨G, F, h₁, h₂, h₀, hF, hc⟩ := hq.exists_fibre_transport f
  exact ⟨F, hq.isAssociatedFunctor_isSymMonFunctor_of_transport h₁ h₂ h₀ hF hc⟩

end InfinityCat
