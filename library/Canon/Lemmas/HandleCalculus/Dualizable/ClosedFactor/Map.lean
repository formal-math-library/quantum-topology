/-
Maps of products with one further factor.
-/
import Canon.Lemmas.Bordism.ProdCollar
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.DiffeomorphComp
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Lemmas.Manifold.Orientation.Neg
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Manifold.Orientation.Prod
import Canon.Lemmas.Manifold.Orientation.ProdMap

/-!
# Maps of products with a further factor

Let `M'` and `N'` be manifolds identified with `M × C` and `N × C` by diffeomorphisms.  A map
`f : M → N` gives the map `lift dM dN f : M' → N'`, the product of `f` with the identity of
`C`.  It inherits from `f` continuity, injectivity, being a local diffeomorphism and the
behaviour on orientations.  For a map out of a product `A × B`, the identification of `A × B'`
with `(A × B) × C` given by one of `B'` with `B × C` is `dom A dB`.

## Main definitions

* `lift dM dN f`: the product of `f` with the identity of the further factor.
* `dom IA A dB`: the identification of `A × B'` with `(A × B) × C`.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace HandleCalculus.ClosedFactor

open Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']
  {G' : Type*} [TopologicalSpace G'] {J' : ModelWithCorners ℝ F' G'}
  {N' : Type*} [TopologicalSpace N'] [ChartedSpace G' N']
  {EC : Type*} [NormedAddCommGroup EC] [NormedSpace ℝ EC]
  {HC : Type*} [TopologicalSpace HC] {K : ModelWithCorners ℝ EC HC}
  {C : Type*} [TopologicalSpace C] [ChartedSpace HC C]

section Lift

variable (dM : M' ≃ₘ^∞⟮I', I.prod K⟯ M × C) (dN : N' ≃ₘ^∞⟮J', J.prod K⟯ N × C) {f : M → N}

/-- The product of the map `f : M → N` with the identity of `C`, as a map from a copy of `M × C`
to a copy of `N × C`. -/
def lift (f : M → N) (x : M') : N' :=
  dN.symm (f (dM x).1, (dM x).2)

/-- The product map, read in `N × C`. -/
@[simp]
theorem lift_apply (f : M → N) (x : M') :
    dN (lift dM dN f x) = (f (dM x).1, (dM x).2) :=
  dN.apply_symm_apply _

/-- The product map is a product of maps between the identifications. -/
theorem lift_eq_comp (f : M → N) :
    lift dM dN f = dN.symm ∘ Prod.map f (id : C → C) ∘ dM :=
  rfl

/-- The product with the identity of a continuous map is continuous. -/
theorem continuous_lift (hf : Continuous f) : Continuous (lift dM dN f) :=
  dN.symm.continuous.comp ((hf.prodMap continuous_id).comp dM.continuous)

/-- The product with the identity of an injective map is injective. -/
theorem injective_lift (hf : Injective f) : Injective (lift dM dN f) :=
  dN.symm.injective.comp ((hf.prodMap injective_id).comp dM.injective)

/-- A point is a value of the product map exactly when its component in `N` is a value of
`f`. -/
theorem mem_range_lift_iff {y : N'} : y ∈ range (lift dM dN f) ↔ (dN y).1 ∈ range f := by
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨(dM x).1, by rw [lift_apply]⟩
  · rintro ⟨a, ha⟩
    refine ⟨dM.symm (a, (dN y).2), dN.injective ?_⟩
    change dN (lift dM dN f _) = dN y
    rw [lift_apply, dM.apply_symm_apply]
    exact Prod.ext ha rfl

/-- The image under the product map of the points over `s` consists of the points over the image
of `s`. -/
theorem mem_image_lift_iff {s : Set M} {y : N'} :
    y ∈ lift dM dN f '' {x | (dM x).1 ∈ s} ↔ (dN y).1 ∈ f '' s := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨(dM x).1, hx, by rw [lift_apply]⟩
  · rintro ⟨a, hs, ha⟩
    refine ⟨dM.symm (a, (dN y).2), ?_, dN.injective ?_⟩
    · change (dM (dM.symm (a, (dN y).2))).1 ∈ s
      rwa [dM.apply_symm_apply]
    · change dN (lift dM dN f _) = dN y
      rw [lift_apply, dM.apply_symm_apply]
      exact Prod.ext ha rfl

/-- The product with the identity of a local diffeomorphism is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_lift {x : M'} (hf : IsLocalDiffeomorphAt I J ∞ f (dM x).1) :
    IsLocalDiffeomorphAt I' J' ∞ (lift dM dN f) x := by
  rw [lift_eq_comp, Diffeomorph.isLocalDiffeomorphAt_diffeomorph_comp_iff]
  exact (Diffeomorph.isLocalDiffeomorphAt_comp_diffeomorph_iff dM).2
    (hf.prodMap ((Diffeomorph.refl K C ∞).isLocalDiffeomorph _))

/-- The product with the identity of a local diffeomorphism is a local diffeomorphism,
everywhere. -/
theorem isLocalDiffeomorph_lift (hf : IsLocalDiffeomorph I J ∞ f) :
    IsLocalDiffeomorph I' J' ∞ (lift dM dN f) :=
  fun _ => isLocalDiffeomorphAt_lift dM dN (hf _)

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [FiniteDimensional ℝ EC]
  [IsManifold I 1 M] [IsManifold I' 1 M'] [IsManifold J 1 N] [IsManifold J' 1 N']
  [IsManifold K 1 C] {oM : Manifold.Orientation I M} {oM' : Manifold.Orientation I' M'} {oN :
    Manifold.Orientation J N}
  {oN' : Manifold.Orientation J' N'} {oC : Manifold.Orientation K C}

/-- The product with the identity of a map which preserves orientation at a point preserves the
orientations of the products there. -/
theorem preservesAt_lift (hM : oM'.Preserves (oM.prod oC) dM)
    (hN : oN'.Preserves (oN.prod oC) dN) {x : M'} (hf : oM.PreservesAt oN f (dM x).1)
    (hfd : MDifferentiableAt I J f (dM x).1) :
    oM'.PreservesAt oN' (lift dM dN f) x := by
  rw [lift_eq_comp]
  refine Manifold.Orientation.PreservesAt.comp (hN.diffeomorph_symm _) ?_
    (dN.symm.mdifferentiable (by simp) _)
    (MDifferentiableAt.comp x (hfd.prodMap mdifferentiableAt_id) (dM.mdifferentiable (by simp) x))
  exact Manifold.Orientation.PreservesAt.comp (hf.prodMap (oC.preservesAt_id _) hfd
    mdifferentiableAt_id)
    (hM x) (hfd.prodMap mdifferentiableAt_id) (dM.mdifferentiable (by simp) x)

/-- The product with the identity of a map which reverses orientation reverses the orientations
of the products. -/
theorem reverses_lift (hM : oM'.Preserves (oM.prod oC) dM)
    (hN : oN'.Preserves (oN.prod oC) dN) (hf : oM.Reverses oN f)
    (hfd : MDifferentiable I J f) : oM'.Reverses oN' (lift dM dN f) := by
  intro x
  refine preservesAt_lift dM dN (oN := -oN) hM ?_ (hf _) (hfd _)
  rw [Manifold.Orientation.neg_prod]
  exact Manifold.Orientation.preserves_neg_neg_iff.2 hN

end Lift

/-- Two products with the identity of `C` send two points to the same point when the components
in `C` agree and the maps agree on the other components. -/
theorem lift_lift_eq {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {H₂ : Type*} [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂}
    {P : Type*} [TopologicalSpace P] [ChartedSpace H₂ P]
    {E₃ : Type*} [NormedAddCommGroup E₃] [NormedSpace ℝ E₃]
    {H₃ : Type*} [TopologicalSpace H₃] {I₃ : ModelWithCorners ℝ E₃ H₃}
    {P' : Type*} [TopologicalSpace P'] [ChartedSpace H₃ P']
    {E₄ : Type*} [NormedAddCommGroup E₄] [NormedSpace ℝ E₄]
    {H₄ : Type*} [TopologicalSpace H₄] {I₄ : ModelWithCorners ℝ E₄ H₄}
    {Q : Type*} [TopologicalSpace Q] [ChartedSpace H₄ Q]
    {E₅ : Type*} [NormedAddCommGroup E₅] [NormedSpace ℝ E₅]
    {H₅ : Type*} [TopologicalSpace H₅] {I₅ : ModelWithCorners ℝ E₅ H₅}
    {Q' : Type*} [TopologicalSpace Q'] [ChartedSpace H₅ Q']
    (dM : M' ≃ₘ^∞⟮I', I.prod K⟯ M × C) (dN : N' ≃ₘ^∞⟮J', J.prod K⟯ N × C)
    (dP : P' ≃ₘ^∞⟮I₃, I₂.prod K⟯ P × C) (dQ : Q' ≃ₘ^∞⟮I₅, I₄.prod K⟯ Q × C)
    {f : M → N} {g : N → P} {f' : Q → P} {x : M'} {y : Q'}
    (h : g (f (dM x).1) = f' (dQ y).1) (h' : (dM x).2 = (dQ y).2) :
    lift dN dP g (lift dM dN f x) = lift dQ dP f' y := by
  refine dP.injective ?_
  change dP (lift dN dP g _) = dP (lift dQ dP f' y)
  simp only [lift_apply, h, h']

/-- A product of a diffeomorphism with the identity of `C` is a diffeomorphism. -/
def liftDiffeomorph (dM : M' ≃ₘ^∞⟮I', I.prod K⟯ M × C) (dN : N' ≃ₘ^∞⟮J', J.prod K⟯ N × C)
    (φ : M ≃ₘ^∞⟮I, J⟯ N) : M' ≃ₘ^∞⟮I', J'⟯ N' :=
  (dM.trans (φ.prodCongr (Diffeomorph.refl K C ∞))).trans dN.symm

/-- The product of a diffeomorphism with the identity is the product map. -/
theorem liftDiffeomorph_apply (dM : M' ≃ₘ^∞⟮I', I.prod K⟯ M × C)
    (dN : N' ≃ₘ^∞⟮J', J.prod K⟯ N × C) (φ : M ≃ₘ^∞⟮I, J⟯ N) (x : M') :
    liftDiffeomorph dM dN φ x = lift dM dN φ x :=
  rfl

/-- The product of an orientation-preserving diffeomorphism with the identity preserves
orientation. -/
theorem preserves_liftDiffeomorph [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    [FiniteDimensional ℝ EC] [IsManifold I 1 M] [IsManifold I' 1 M'] [IsManifold J 1 N]
    [IsManifold J' 1 N'] [IsManifold K 1 C] {oM : Manifold.Orientation I M} {oM' :
      Manifold.Orientation I' M'}
    {oN : Manifold.Orientation J N} {oN' : Manifold.Orientation J' N'} {oC : Manifold.Orientation
      K C}
    {dM : M' ≃ₘ^∞⟮I', I.prod K⟯ M × C} {dN : N' ≃ₘ^∞⟮J', J.prod K⟯ N × C}
    (hM : oM'.Preserves (oM.prod oC) dM) (hN : oN'.Preserves (oN.prod oC) dN)
    {φ : M ≃ₘ^∞⟮I, J⟯ N} (hφ : oM.Preserves oN φ) :
    oM'.Preserves oN' (liftDiffeomorph dM dN φ) :=
  fun _ => preservesAt_lift dM dN hM hN (hφ _) (φ.mdifferentiable (by simp) _)

section Dom

variable {EA : Type*} [NormedAddCommGroup EA] [NormedSpace ℝ EA] {HA : Type*}
  [TopologicalSpace HA]

/-- The identification of `A × B'` with `(A × B) × C` given by one of `B'` with `B × C`. -/
def dom (IA : ModelWithCorners ℝ EA HA) (A : Type*) [TopologicalSpace A] [ChartedSpace HA A]
    (dM : M' ≃ₘ^∞⟮I', I.prod K⟯ M × C) :
    (A × M') ≃ₘ^∞⟮IA.prod I', (IA.prod I).prod K⟯ (A × M) × C where
  toFun p := ((p.1, (dM p.2).1), (dM p.2).2)
  invFun q := (q.1.1, dM.symm (q.1.2, q.2))
  left_inv p := by simp
  right_inv q := by simp
  contMDiff_toFun :=
    (contMDiff_fst.prodMk (contMDiff_fst.comp (dM.contMDiff.comp contMDiff_snd))).prodMk
      (contMDiff_snd.comp (dM.contMDiff.comp contMDiff_snd))
  contMDiff_invFun :=
    (contMDiff_fst.comp contMDiff_fst).prodMk
      (dM.symm.contMDiff.comp ((contMDiff_snd.comp contMDiff_fst).prodMk contMDiff_snd))

/-- The identification of `A × B'` with `(A × B) × C`, on a point. -/
@[simp]
theorem dom_apply {IA : ModelWithCorners ℝ EA HA} {A : Type*} [TopologicalSpace A]
    [ChartedSpace HA A] (dM : M' ≃ₘ^∞⟮I', I.prod K⟯ M × C) (p : A × M') :
    dom IA A dM p = ((p.1, (dM p.2).1), (dM p.2).2) :=
  rfl

/-- The identification of `A × B'` with `(A × B) × C` preserves the product orientations. -/
theorem preserves_dom [FiniteDimensional ℝ EA] [FiniteDimensional ℝ E]
    [FiniteDimensional ℝ E'] [FiniteDimensional ℝ EC] [IsManifold I 1 M] [IsManifold I' 1 M']
    [IsManifold K 1 C] {IA : ModelWithCorners ℝ EA HA} {A : Type*} [TopologicalSpace A]
    [ChartedSpace HA A] [IsManifold IA 1 A] (oA : Manifold.Orientation IA A) {oM :
      Manifold.Orientation I M}
    {oM' : Manifold.Orientation I' M'} {oC : Manifold.Orientation K C} {dM : M' ≃ₘ^∞⟮I', I.prod
      K⟯ M × C}
    (hM : oM'.Preserves (oM.prod oC) dM) :
    (oA.prod oM').Preserves ((oA.prod oM).prod oC) (dom IA A dM) := by
  have h₁ : (oA.prod oM').Preserves (oA.prod (oM.prod oC)) (Prod.map (id : A → A) dM) :=
    Manifold.Orientation.Preserves.prodMap (fun x => oA.preservesAt_id x) hM mdifferentiable_id
      (dM.mdifferentiable (by simp))
  have h₂ : ((oA.prod oM).prod oC).Preserves (oA.prod (oM.prod oC))
      (BordismB.prodAssocDiffeomorph IA A I M K C) :=
    Manifold.Orientation.preserves_prodAssoc oA oM oC
  intro p
  have h₃ : (oA.prod oM').PreservesAt ((oA.prod oM).prod oC)
      ((BordismB.prodAssocDiffeomorph IA A I M K C).symm ∘ Prod.map (id : A → A) dM) p :=
    Manifold.Orientation.PreservesAt.comp (g := (BordismB.prodAssocDiffeomorph IA A I M K C).symm)
      (f := Prod.map (id : A → A) dM) (h₂.diffeomorph_symm _) (h₁ p)
      ((BordismB.prodAssocDiffeomorph IA A I M K C).symm.mdifferentiable (by simp) _)
      ((mdifferentiableAt_id).prodMap (dM.mdifferentiable (by simp) _))
  exact h₃

end Dom

end HandleCalculus.ClosedFactor
