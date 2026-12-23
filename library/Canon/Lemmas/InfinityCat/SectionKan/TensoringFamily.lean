import Canon.InfinityCat.LeftTensored
import Canon.Lemmas.InfinityCat.BaseChange
import Canon.Lemmas.InfinityCat.CoCartesianTransformationUnique
import Canon.Lemmas.InfinityCat.CoCartesianTransport
import Canon.Lemmas.InfinityCat.EquivalenceCalculus

/-!
# Tensoring read off from a coCartesian family

Let `r : M ⟶ A` be left tensored over `p` and `a` an algebra.  A family of objects of `M` that
lies over `a` and has coCartesian edges over the two maps `[0] ⟶ [1]` of `Δ` is, at the two ends,
the underlying object and its tensor product with `a` (Lurie, *Higher algebra*, Corollary
4.2.4.4).

## Main results

* `InfinityCat.isTensoringBy_of_family`: the far end of such a family is tensoring with `a`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {A M : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {r : M ⟶ A}

/-- An associated functor is naturally equivalent to any coCartesian family over the edge. -/
theorem IsCoCartesianFibration.areNaturallyEquivalent_family {D : Type u} [Category.{0} D]
    {X K Z : SSet.{u}} {π : X ⟶ nerve D} (hπ : IsCoCartesianFibration π) (w : K ⟶ nerve D)
    (L : K ⊗ Z ⟶ X) (hL : L ≫ π = fst K Z ≫ w) {x y : K _⦋0⦌} (e : Edge x y)
    {s t : (nerve D) _⦋0⦌} (f : Edge s t) (he : w.app _ e.edge = f.edge)
    (hc : ∀ z : Z _⦋0⦌, IsCoCartesianEdge π (L.app _ (e.edge, Z.σ 0 z)))
    {N : Z ⟶ (fibre π s : SSet.{u})} (hN : N ≫ (fibre π s).ι = lift (const x) (𝟙 Z) ≫ L)
    {U : Z ⟶ (fibre π t : SSet.{u})} (hU : U ≫ (fibre π t).ι = lift (const y) (𝟙 Z) ≫ L)
    {F : (fibre π s : SSet.{u}) ⟶ fibre π t} (hF : IsAssociatedFunctor π f F) :
    AreNaturallyEquivalent U (N ≫ F) := by
  obtain ⟨h, ⟨hp, hhc⟩, h₀, h₁⟩ := hF
  let k : Z ⊗ Δ[1] ⟶ X := lift (snd Z Δ[1] ≫ SSet.yonedaEquiv.symm e.edge) (fst Z Δ[1]) ≫ L
  have hend : ∀ (i : Z ⟶ Z ⊗ Δ[1]) (v : K _⦋0⦌), i ≫ fst Z Δ[1] = 𝟙 Z →
      i ≫ snd Z Δ[1] ≫ SSet.yonedaEquiv.symm e.edge = const v →
        i ≫ k = lift (const v) (𝟙 Z) ≫ L := fun i v hi hv => by
    change i ≫ lift _ _ ≫ L = _
    rw [← Category.assoc, comp_lift, hi, hv]
  have hk₀ : ι₀ ≫ k = lift (const x) (𝟙 Z) ≫ L := hend ι₀ x (ι₀_fst Z) (by
    rw [ι₀_snd_assoc, const_comp, yonedaEquiv_symm_app_zero, e.src_eq])
  have hk₁ : ι₁ ≫ k = lift (const y) (𝟙 Z) ≫ L := hend ι₁ y (ι₁_fst Z) (by
    rw [ι₁_snd_assoc, const_comp, yonedaEquiv_symm_app_one, e.tgt_eq])
  refine hπ.areNaturallyEquivalent_transport f (h := k) (h' := N ▷ Δ[1] ≫ h) ⟨?_, fun z => ?_⟩
    ⟨by rw [Category.assoc, hp, whiskerRight_snd_assoc], fun z => ?_⟩ ?_ ?_ ?_
  · rw [Category.assoc, hL, lift_fst_assoc, Category.assoc]
    refine congrArg (snd Z Δ[1] ≫ ·) (SSet.yonedaEquiv.injective ?_)
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply, he]
  · have : lift (const z) (𝟙 Δ[1]) ≫ k =
        lift (SSet.yonedaEquiv.symm e.edge) (const z) ≫ L := by
      change lift _ _ ≫ lift _ _ ≫ L = _
      rw [← Category.assoc, comp_lift, lift_snd_assoc, Category.id_comp, lift_fst]
    rw [this, SSet.yonedaEquiv_comp]
    refine (congrArg (IsCoCartesianEdge π) (congrArg (L.app _) ?_)).mpr (hc z)
    refine Prod.ext (SSet.yonedaEquiv.apply_symm_apply e.edge) ?_
    exact const_app_one (A := Δ[1]) z (stdSimplex.objEquiv.symm (𝟙 _))
  · rw [lift_whiskerRight_assoc, const_comp]
    exact hhc _
  · rw [hk₀, ι₀_comp_assoc, h₀, hN]
  · rw [hk₁, hU]
  · rw [ι₁_comp_assoc, h₁, Category.assoc]

/-- The far end of a family of objects over an algebra with coCartesian edges over the two maps
`[0] ⟶ [1]`, whose near end is the identity, is tensoring with the algebra. -/
theorem isTensoringBy_of_family (hr : IsLeftTensored p r) (a : (algebraObjects p) _⦋0⦌)
    {K : SSet.{u}} (w : K ⟶ NDelta.{u} 1) (L : K ⊗ (tensoredUnderlying p r : SSet.{u}) ⟶ M)
    (hL : L ≫ r = fst K _ ≫ w ≫ (homVertexEquiv (NDelta.{u} 1) A).symm a.1)
    {k₁ k k' : K _⦋0⦌} (e : Edge k₁ k) (e' : Edge k₁ k')
    (he : w.app _ e.edge = (NDelta.edgeOf (SimplexCategory.δ (0 : Fin 2))).edge)
    (he' : w.app _ e'.edge = (NDelta.edgeOf (SimplexCategory.δ (1 : Fin 2))).edge)
    (hc : ∀ x : (tensoredUnderlying p r : SSet.{u}) _⦋0⦌, IsCoCartesianEdge (r ≫ p)
      (L.app _ (e.edge, (tensoredUnderlying p r : SSet.{u}).σ 0 x)))
    (hc' : ∀ x : (tensoredUnderlying p r : SSet.{u}) _⦋0⦌, IsCoCartesianEdge (r ≫ p)
      (L.app _ (e'.edge, (tensoredUnderlying p r : SSet.{u}).σ 0 x)))
    {U G : (tensoredUnderlying p r : SSet.{u}) ⟶ tensoredUnderlying p r}
    (hU : U ≫ (tensoredUnderlying p r).ι = lift (const k) (𝟙 _) ≫ L)
    (hG : G ≫ (tensoredUnderlying p r).ι = lift (const k') (𝟙 _) ≫ L)
    (hUid : AreNaturallyEquivalent U (𝟙 (tensoredUnderlying p r : SSet.{u}))) :
    IsTensoringBy p r a G := by
  let π : M ⟶ nerve (DeltaN.{u} 1)ᵒᵖ := r ≫ p
  have hπ : IsCoCartesianFibration π := hr.isCoCartesianFibration
  have := hπ.1
  let M₀ : SSet.{u} := tensoredUnderlying p r
  let P₁ : (NDelta.{u} 1) _⦋0⦌ := NDelta.pt fun _ : Fin 1 => ⦋1⦌
  let M₁ : SSet.{u} := fibre (r ≫ p) P₁
  have : Quasicategory M₀ := quasicategory_fibre π _
  have : Quasicategory M₁ := quasicategory_fibre π _
  have : Quasicategory (fibre π (NDelta.pt fun _ : Fin 1 => ⦋0⦌) : SSet.{u}) :=
    quasicategory_fibre π _
  -- the action functor
  obtain ⟨F, hF, hE⟩ := hr.segal 1
  rw [show NDelta.lastVertexEdge.{u} 1 = NDelta.edgeOf (SimplexCategory.δ (0 : Fin 2)) from
    congrArg NDelta.edgeOf (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => by
      fin_cases i; rfl)))] at hF
  obtain ⟨D, hD⟩ := hπ.exists_isAssociatedFunctor
    (NDelta.edgeOf (SimplexCategory.δ (1 : Fin 2)))
  obtain ⟨-, _, Ψ, hη, -⟩ := hE
  let T : (deltaUnderlying 1 p : SSet.{u}) ⊗ M₀ ⟶ M₀ := Ψ ≫ D
  have hDT : AreNaturallyEquivalent D (lift (fibreMap r rfl P₁) F ≫ T) := by
    have := hη.comp_right D
    erw [Category.id_comp, Category.assoc] at this
    exact this
  refine ⟨T, ⟨F, D, hF, hD, hDT⟩, ?_⟩
  -- the family at `[1]`
  have hsec : (homVertexEquiv (NDelta.{u} 1) A).symm a.1 ≫ p = 𝟙 _ :=
    (homVertexEquiv _ _).injective ((congrArg (((ihom _).map p).app _)
      ((homVertexEquiv _ A).apply_symm_apply a.1)).trans ((vertex_mem_fibre_iff _ _ _).1 a.2.1))
  have hLπ : L ≫ π = fst K M₀ ≫ w := by
    change L ≫ r ≫ p = _
    rw [← Category.assoc, hL, Category.assoc, Category.assoc, hsec, Category.comp_id]
  have hk₁ : w.app _ k₁ = P₁ := by
    rw [← e.src_eq, SSet.δ_naturality_apply, he, Edge.src_eq]
  have hN₀ : Subcomplex.range (lift (const k₁) (𝟙 M₀) ≫ L) ≤ fibre π P₁ := range_le_fibre _ _ _ <| by
    erw [Category.assoc, hLπ, lift_fst_assoc, const_comp]
    exact congrArg SSet.const hk₁
  let N : M₀ ⟶ M₁ := Subcomplex.lift _ hN₀
  have hN : N ≫ (fibre π P₁).ι = lift (const k₁) (𝟙 M₀) ≫ L := Subcomplex.lift_ι _ _
  have hNr : N ≫ fibreMap r rfl P₁ = const ((algebraForget p).app _ a) := by
    refine (cancel_mono (fibre p P₁).ι).1 ?_
    erw [Category.assoc, Subcomplex.lift_ι, ← Category.assoc, hN, Category.assoc, hL,
      lift_fst_assoc, const_comp, const_comp]
    refine congrArg SSet.const ?_
    refine (congrArg (((homVertexEquiv (NDelta.{u} 1) A).symm a.1).app _) hk₁).trans ?_
    refine (evalVertex_homVertexEquiv _ (NDelta.corolla 1)).symm.trans ?_
    exact congrArg ((evalVertex A (NDelta.corolla 1)).app _)
      ((homVertexEquiv (NDelta.{u} 1) A).apply_symm_apply a.1)
  have hU' := hπ.areNaturallyEquivalent_family w L hLπ e _ he hc hN hU hF
  have hG' := hπ.areNaturallyEquivalent_family w L hLπ e' _ he' hc' hN hG hD
  let S : M₀ ⟶ (deltaUnderlying 1 p : SSet.{u}) ⊗ M₀ :=
    lift (const ((algebraForget p).app _ a)) (𝟙 M₀)
  have hS : AreNaturallyEquivalent (N ≫ lift (fibreMap r rfl P₁) F) S := by
    have := (hU'.symm.trans hUid).comp_right S
    erw [Category.id_comp] at this
    refine cast (congrArg (AreNaturallyEquivalent · S) ?_) this
    exact (comp_lift _ _ _).trans ((congrArg₂ lift ((comp_const _ _).trans hNr.symm)
      (Category.comp_id _)).trans (comp_lift N (fibreMap r rfl P₁) F).symm)
  have h₁ : AreNaturallyEquivalent (N ≫ D) (S ≫ T) :=
    (hDT.comp_left N).trans (cast (congrArg (AreNaturallyEquivalent · (S ≫ T))
      (Category.assoc _ _ _)) (hS.comp_right T))
  exact (hG'.trans h₁).symm

end InfinityCat
