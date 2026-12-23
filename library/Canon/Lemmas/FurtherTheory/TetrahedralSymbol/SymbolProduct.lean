/-
The product of two tetrahedral symbols, summed over their colours.
-/
import Canon.Lemmas.FurtherTheory.TetrahedralSymbol.MergedFamilies
import Canon.Lemmas.Semisimple.SplitProj
import Canon.Lemmas.TensorCat.Shadow.Bending
import Canon.Lemmas.TensorCat.Shadow.Symmetry
import Canon.Lemmas.TensorCat.RibbonDimSum

/-!
# Two tetrahedral symbols against each other

The tetrahedral symbols of four vectors and of four vectors of the opposite spaces, for dual
families of vectors, are multiplied and summed, with the dimensions of the six colours, over these
families and over all colours.  Two neighbouring nodes are glued by the cut of two strings through
the simple objects; the other two then leave the dimension of a space of vectors on four edges, and
the sum is the cube of the sum of the squares of the dimensions.  No non-degeneracy is needed.

## Main results

* `FurtherTheory.TetrahedralSymbol.sum_normalisedSixJ_mul_normalisedSixJ`: two nodes glued.
* `FurtherTheory.TetrahedralSymbol.sum_pairForm_mergeInner`: the other two nodes.
* `FurtherTheory.TetrahedralSymbol.sum_normalisedSixJ_mul_eq`: the sum over all colours.
* `FurtherTheory.TetrahedralSymbol.exists_isDualPair_legs`: such dual families exist.
-/

noncomputable section

open CategoryTheory MonoidalCategory TensorCat TensorCat.Shadow TensorNetwork
  CategoryTheory.Semisimple

universe w v u

namespace FurtherTheory.TetrahedralSymbol

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  {θ : 𝟭 C ≅ 𝟭 C}

/-- The pairing against four nested caps is symmetric, the caps turned and in the other order. -/
theorem pairVectors_quadCap_symm (hθ : IsTwist θ) {A A' B B' D D' E E' : C} (cA : A ⊗ A' ⟶ 𝟙_ C)
    (cB : B ⊗ B' ⟶ 𝟙_ C) (cD : D ⊗ D' ⟶ 𝟙_ C) (cE : E ⊗ E' ⟶ 𝟙_ C)
    (f : 𝟙_ C ⟶ A ⊗ (B ⊗ (D ⊗ E))) (g : 𝟙_ C ⟶ E' ⊗ (D' ⊗ (B' ⊗ A'))) :
    pairVectors (quadCap (turnCap θ cE) (turnCap θ cD) (turnCap θ cB) (turnCap θ cA)) g f =
      pairVectors (quadCap cA cB cD cE) f g := by
  have h := pairVectors_turnCap hθ (nestCap cA (nestCap cB (nestCap cD cE))) f
    (g ⊗≫ 𝟙 (((E' ⊗ D') ⊗ B') ⊗ A'))
  rw [turnCap_nestCap hθ, turnCap_nestCap hθ, turnCap_nestCap hθ] at h
  refine Eq.trans ?_ (h.trans ?_) <;>
    simp only [pairVectors, quadCap, nestCap, tensorHom_def] <;> monoidal

/-- Two pairs of vectors joined along an inner leg are, turned, joined along the last leg. -/
theorem pairVectors_quadCap_mergeInner (hθ : IsTwist θ) {A A' B B' D D' E E' M M' : C}
    {cA : A ⊗ A' ⟶ 𝟙_ C} (hA : IsBalancedCap θ cA) (cB : B ⊗ B' ⟶ 𝟙_ C) (cD : D ⊗ D' ⟶ 𝟙_ C)
    (cE : E ⊗ E' ⟶ 𝟙_ C) {cM : M ⊗ M' ⟶ 𝟙_ C} (hM : IsBalancedCap θ (turnCap θ cM))
    (w : 𝟙_ C ⟶ E' ⊗ (M ⊗ A')) (x : 𝟙_ C ⟶ M' ⊗ (D' ⊗ B')) (w' : 𝟙_ C ⟶ A ⊗ (M' ⊗ E))
    (x' : 𝟙_ C ⟶ B ⊗ (D ⊗ M)) :
    pairVectors (quadCap cA cB cD cE)
        (mergeInner (turnCap θ cM) w' (turn θ (x' ≫ (α_ B D M).inv))) (mergeInner cM w x) =
      pairVectors (quadCap cB cD cE cA) (mergeEdge cM x' (turn θ w' ⊗≫ 𝟙 (M' ⊗ (E ⊗ A))))
        (mergeEdge cM (turn θ (w ≫ (α_ E' M A').inv)) x) := by
  have h := turn_mergeEdge_turn hθ hM w' (turn θ (x' ≫ (α_ B D M).inv))
  rw [turnCap_turnCap hθ, turn_turn hθ] at h
  rw [mergeInner_eq_turn hθ cM w x, pairVectors_quadCap_turn hA]
  refine congrArg (fun t => pairVectors (quadCap cB cD cE cA) t _) ?_
  have e : ∀ z : 𝟙_ C ⟶ (B ⊗ (D ⊗ E)) ⊗ A, turn θ (turn θ z ⊗≫ 𝟙 (A ⊗ (B ⊗ (D ⊗ E)))) = z :=
    fun z => (congrArg (turn θ) (by monoidal)).trans (turn_turn hθ z)
  have e' : (x' ≫ (α_ B D M).inv) ⊗≫ 𝟙 (B ⊗ (D ⊗ M)) = x' := by monoidal
  rw [← h, e, e']
  monoidal

variable [RightRigidCategory C]

/-- The loop that the two caps of an object close has the dimension of the object. -/
theorem coevaluation_twistedPairing_comp (hθ : IsRibbon θ) (X : C) :
    (twistedPairing θ X).coevaluation' ≫ ε_ X (Xᘁ : C) = ribbonDim θ X := by
  let _ := twistedPairing θ X
  have h := ribbonTrace_eq_rightTrace_of_exactPairing θ (Xᘁ : C) X (𝟙 _)
  rw [← ribbonDim_eq_of_exactPairing hθ X (Xᘁ : C)]
  refine Eq.trans ?_ h.symm
  dsimp only [Pivotal.rightTrace]
  rw [id_whiskerRight, Category.id_comp]
  refine congrArg _ ?_
  exact (turnCap_turnCap hθ.1 (ε_ X (Xᘁ : C))).symm

section Linear

variable {k : Type w} [Field k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [IsFusion k C]

omit [BraidedCategory C] [RightRigidCategory C] in
/-- Dual families carried by isomorphisms that keep the pairing are dual families. -/
theorem isDualPair_comp_iso {A A' B B' : C} {c : A ⊗ B ⟶ 𝟙_ C} {c' : A' ⊗ B' ⟶ 𝟙_ C} (e : A ≅ A')
    (e' : B ≅ B')
    (h : ∀ f g, pairVectors c' (f ≫ e.hom) (g ≫ e'.hom) = pairVectors c f g) {κ : Type*}
    [Fintype κ] {b : κ → (𝟙_ C ⟶ A)} {b' : κ → (𝟙_ C ⟶ B)} (hb : IsDualPair (pairForm k c) b b') :
    IsDualPair (pairForm k c') (fun i => b i ≫ e.hom) fun i => b' i ≫ e'.hom := by
  constructor
  · intro x
    obtain ⟨x, rfl⟩ : ∃ y, y ≫ e.hom = x := ⟨x ≫ e.inv, by simp⟩
    conv_rhs => rw [← hb.1 x]
    simp only [pairForm_apply, h, Preadditive.sum_comp, Linear.smul_comp]
  · intro y
    obtain ⟨y, rfl⟩ : ∃ z, z ≫ e'.hom = y := ⟨y ≫ e'.inv, by simp⟩
    conv_rhs => rw [← hb.2 y]
    simp only [pairForm_apply, h, Preadditive.sum_comp, Linear.smul_comp]

omit [RightRigidCategory C] in
/-- Dual families on three legs, the first leg of one and the last two of the other turned. -/
theorem isDualPair_turn (hθ : IsTwist θ) {A A' M M' E E' : C} {cA : A ⊗ A' ⟶ 𝟙_ C}
    (hA : IsBalancedCap θ cA) {cM : M ⊗ M' ⟶ 𝟙_ C} {cE : E ⊗ E' ⟶ 𝟙_ C} {κ : Type*} [Fintype κ]
    {b : κ → (𝟙_ C ⟶ A ⊗ (M ⊗ E))} {b' : κ → (𝟙_ C ⟶ E' ⊗ (M' ⊗ A'))}
    (hb : IsDualPair (pairForm k (tripleCap cA cM cE)) b b') :
    IsDualPair (pairForm k (tripleCap cM cE cA)) (fun i => turn θ (b i) ⊗≫ 𝟙 (M ⊗ (E ⊗ A)))
      fun i => turn θ (b' i ≫ (α_ E' M' A').inv) := by
  obtain ⟨t, ht⟩ : ∃ t : ∀ X Y : C, X ⊗ Y ≅ Y ⊗ X,
      ∀ {X Y : C} (f : 𝟙_ C ⟶ X ⊗ Y), f ≫ (t X Y).hom = turn θ f :=
    ⟨fun X Y => whiskerRightIso (θ.app X) Y ≪≫ β_ X Y, fun f => rfl⟩
  have h := isDualPair_comp_iso (k := k) (c' := tripleCap cM cE cA) (t A (M ⊗ E) ≪≫ α_ M E A)
    ((α_ E' M' A').symm ≪≫ t (E' ⊗ M') A') (fun f g => ?_) hb
  · convert h using 2 with i i
    · rw [Iso.trans_hom, ← Category.assoc, ht]
      monoidal
    · rw [Iso.trans_hom, ← Category.assoc, ht]
      rfl
  · have h := pairVectors_turn hA (nestCap cM cE) f (turn θ (g ≫ (α_ E' M' A').inv))
    rw [turn_turn hθ] at h
    rw [Iso.trans_hom, Iso.trans_hom, ← Category.assoc, ← Category.assoc, ht, ht]
    refine Eq.trans ?_ (h.symm.trans ?_) <;>
      simp only [pairVectors, tripleCap, nestCap, tensorHom_def, Iso.symm_hom] <;> monoidal

omit [RightRigidCategory C] in
/-- Dual families in the other order, for the turned caps. -/
theorem isDualPair_symm (hθ : IsTwist θ) {A A' B B' D D' : C} {cA : A ⊗ A' ⟶ 𝟙_ C}
    {cB : B ⊗ B' ⟶ 𝟙_ C} {cD : D ⊗ D' ⟶ 𝟙_ C} {κ : Type*} [Fintype κ]
    {b : κ → (𝟙_ C ⟶ A ⊗ (B ⊗ D))} {b' : κ → (𝟙_ C ⟶ D' ⊗ (B' ⊗ A'))}
    (hb : IsDualPair (pairForm k (tripleCap cA cB cD)) b b') :
    IsDualPair (pairForm k (tripleCap (turnCap θ cD) (turnCap θ cB) (turnCap θ cA))) b' b := by
  have h : ∀ f g, pairForm k (tripleCap (turnCap θ cD) (turnCap θ cB) (turnCap θ cA)) g f =
      pairForm k (tripleCap cA cB cD) f g := fun f g =>
    congrArg (endScalar k) (pairVectors_tripleCap_symm hθ cA cB cD f g)
  exact ⟨fun y => by simpa only [h] using hb.2 y, fun x => by simpa only [h] using hb.1 x⟩

/-- The legs have dual families over one set of indices. -/
theorem exists_isDualPair_legs {ι : Type*} [Finite ι] (θ : 𝟭 C ≅ 𝟭 C) (V : ι → C) :
    ∃ (n : ℕ) (u : ∀ x y z : ι × Bool, Fin n → multiplicitySpace V x y z)
      (u' : ∀ x y z : ι × Bool, Fin n → multiplicitySpace V (negLeg z) (negLeg y) (negLeg x)),
      ∀ x y z, IsDualPair (pairForm k (tripleCap (legPairing θ V x) (legPairing θ V y)
        (legPairing θ V z))) (u x y z) (u' x y z) := by
  have := fun X Y : C => IsLocallyFinite.finite_hom (k := k) X Y
  obtain ⟨n, hn⟩ := (Set.finite_range fun t : (ι × Bool) × (ι × Bool) × (ι × Bool) =>
    Module.finrank k (multiplicitySpace V t.1 t.2.1 t.2.2)).bddAbove
  choose b' hb _ using fun x y z => exists_dual_multiplicityPairing V k θ
    (Module.finBasis k (multiplicitySpace V x y z))
  exact ⟨n, _, _, fun x y z => isDualPair_extend (hb x y z)
    (Fin.castLE_injective (hn ⟨(x, y, z), rfl⟩))⟩

variable {ι : Type*} [Fintype ι] {V : ι → C} (hθ : IsRibbon θ)
  (o : HomOrthogonal V) (hs : ∀ i (f : V i ⟶ V i), ∃ a : k, f = a • 𝟙 (V i))
  (hdec : ∀ Z : C, Nonempty (Decomposition V Z))

include hθ o hs hdec

/-- Dual families on four legs, cut by a leg through the simple objects. -/
theorem isDualPair_mergeEdge_legs {A A' B B' D D' E E' : C} {cA : A ⊗ A' ⟶ 𝟙_ C}
    {cB : B ⊗ B' ⟶ 𝟙_ C} {cD : D ⊗ D' ⟶ 𝟙_ C} {cE : E ⊗ E' ⟶ 𝟙_ C} (hA : IsExactCap cA)
    (hB : IsExactCap cB) (hD : IsExactCap cD) (hE : IsExactCap cE) {κ μ : ι → Type*}
    [∀ c, Fintype (κ c)] [∀ c, Fintype (μ c)]
    {u : ∀ c, κ c → (𝟙_ C ⟶ A ⊗ (B ⊗ legObj V (c, true)))}
    {u' : ∀ c, κ c → (𝟙_ C ⟶ legObj V (c, false) ⊗ (B' ⊗ A'))}
    {v : ∀ c, μ c → (𝟙_ C ⟶ legObj V (c, false) ⊗ (D ⊗ E))}
    {v' : ∀ c, μ c → (𝟙_ C ⟶ E' ⊗ (D' ⊗ legObj V (c, true)))}
    (hu : ∀ c, IsDualPair (pairForm k (tripleCap cA cB (legPairing θ V (c, true)))) (u c) (u' c))
    (hv : ∀ c, IsDualPair (pairForm k (tripleCap (legPairing θ V (c, false)) cD cE)) (v c)
      (v' c)) :
    IsDualPair (pairForm k (quadCap cA cB cD cE))
      (fun t : Σ c, κ c × μ c => ribbonScalarDim k θ (V t.1) •
        mergeEdge (legPairing θ V (t.1, true)) (u t.1 t.2.1) (v t.1 t.2.2))
      fun t => mergeEdge (legPairing θ V (t.1, true)) (v' t.1 t.2.2) (u' t.1 t.2.1) := by
  refine isDualPair_mergeEdge (fun c => twistedPairing θ (V c))
    (cM := fun c => legPairing θ V (c, false)) (d := fun c => ribbonScalarDim k θ (V c))
    (fun c => ?_) o hs (hdec _) hv hA hB hD hE hu
  refine (coevaluation_twistedPairing_comp hθ (V c)).trans ?_
  exact (endScalar_smul_id_eq (IsTensor.unit_end (k := k) (C := C)) (ribbonDim θ (V c))).symm

/-- **Two tetrahedral symbols glued at two neighbouring nodes**, summed over the colour of the edge
that joins these nodes. -/
theorem sum_normalisedSixJ_mul_normalisedSixJ {a b d e f g : ι} {κ μ : ι → Type*}
    [∀ c, Fintype (κ c)] [∀ c, Fintype (μ c)]
    {u : ∀ c, κ c → multiplicitySpace V (a, true) (b, true) (c, true)}
    {u' : ∀ c, κ c → multiplicitySpace V (c, false) (b, false) (a, false)}
    {v : ∀ c, μ c → multiplicitySpace V (c, false) (d, true) (e, true)}
    {v' : ∀ c, μ c → multiplicitySpace V (e, false) (d, false) (c, true)}
    (hu : ∀ c, IsDualPair (pairForm k (tripleCap (legPairing θ V (a, true))
      (legPairing θ V (b, true)) (legPairing θ V (c, true)))) (u c) (u' c))
    (hv : ∀ c, IsDualPair (pairForm k (tripleCap (legPairing θ V (c, false))
      (legPairing θ V (d, true)) (legPairing θ V (e, true)))) (v c) (v' c))
    (f₂ : multiplicitySpace V (e, false) (f, true) (a, false))
    (f₃ : multiplicitySpace V (f, false) (d, false) (b, false))
    (g₂ : multiplicitySpace V (a, true) (g, false) (e, true))
    (g₃ : multiplicitySpace V (g, true) (b, true) (d, true)) :
    ∑ c, ∑ p, ∑ q, ribbonScalarDim k θ (V c) *
        (normalisedSixJ k θ V (a := (a, true)) (b := (b, true)) (c := (c, true)) (d := (d, true))
          (e := (e, true)) (f := (f, true)) (u c p) (v c q) f₂ f₃ *
        normalisedSixJ k θ V (a := (e, false)) (b := (d, false)) (c := (c, true)) (d := (b, false))
          (e := (a, false)) (f := (g, false)) (v' c q) (u' c p) g₂ g₃) =
      pairForm k (quadCap (legPairing θ V (a, true)) (legPairing θ V (b, true))
        (legPairing θ V (d, true)) (legPairing θ V (e, true)))
        (mergeInner (legPairing θ V (g, false)) g₂ g₃)
        (mergeInner (legPairing θ V (f, true)) f₂ f₃) := by
  have hx := isExactCap_legPairing V θ
  rw [sum_pairForm_mul_pairForm k (isDualPair_mergeEdge_legs hθ o hs hdec (hx (a, true))
    (hx (b, true)) (hx (d, true)) (hx (e, true)) hu hv), Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  rw [map_smul, LinearMap.smul_apply, smul_eq_mul, normalisedSixJ_eq_pairVectors,
    normalisedSixJ_eq_pairVectors, pairForm_apply, pairForm_apply]
  have h := pairVectors_quadCap_symm hθ.1 (legPairing θ V (a, true)) (legPairing θ V (b, true))
    (legPairing θ V (d, true)) (legPairing θ V (e, true))
    (mergeInner (legPairing θ V (g, false)) g₂ g₃)
    (mergeEdge (legPairing θ V (c, true)) (v' c q) (u' c p))
  rw [turnCap_legPairing_true V hθ.1, turnCap_legPairing_true V hθ.1,
    turnCap_legPairing_true V hθ.1, turnCap_legPairing_true V hθ.1] at h
  rw [← h]
  ring

/-- The other two nodes glued too, summed over the colour of the edge that joins them: the dimension
of the space of vectors on the four edges that are left. -/
theorem sum_pairForm_mergeInner {a b d e : ι} {κ μ : ι → Type*} [∀ f, Fintype (κ f)]
    [∀ f, Fintype (μ f)]
    {w : ∀ f, κ f → multiplicitySpace V (e, false) (f, true) (a, false)}
    {w' : ∀ f, κ f → multiplicitySpace V (a, true) (f, false) (e, true)}
    {x : ∀ f, μ f → multiplicitySpace V (f, false) (d, false) (b, false)}
    {x' : ∀ f, μ f → multiplicitySpace V (b, true) (d, true) (f, true)}
    (hw : ∀ f, IsDualPair (pairForm k (tripleCap (legPairing θ V (e, false))
      (legPairing θ V (f, true)) (legPairing θ V (a, false)))) (w f) (w' f))
    (hx : ∀ f, IsDualPair (pairForm k (tripleCap (legPairing θ V (f, false))
      (legPairing θ V (d, false)) (legPairing θ V (b, false)))) (x f) (x' f)) :
    ∑ f, ∑ p, ∑ q, ribbonScalarDim k θ (V f) *
        pairForm k (quadCap (legPairing θ V (a, true)) (legPairing θ V (b, true))
          (legPairing θ V (d, true)) (legPairing θ V (e, true)))
          (mergeInner (legPairing θ V (f, false)) (w' f p)
            (turn θ (x' f q ≫ (α_ (V b) (V d) (V f)).inv)))
          (mergeInner (legPairing θ V (f, true)) (w f p) (x f q)) =
      Module.finrank k (𝟙_ C ⟶ V b ⊗ (V d ⊗ (V e ⊗ V a))) := by
  have := fun X Y : C => IsLocallyFinite.finite_hom (k := k) X Y
  have hc := isExactCap_legPairing V θ
  have hu := fun f => isDualPair_symm hθ.1 (hx f)
  have hv := fun f => isDualPair_symm hθ.1 (hw f)
  simp only [turnCap_legPairing_true V hθ.1, turnCap_legPairing_false] at hu hv
  have h := sum_apply_eq_finrank (isDualPair_mergeEdge_legs hθ o hs hdec (hc (b, true))
    (hc (d, true)) (hc (e, true)) (hc (a, true)) hu fun f =>
      isDualPair_turn hθ.1 (isBalancedCap_legPairing V hθ (a, true)) (hv f))
  refine Eq.trans ?_ h
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => ?_
  rw [map_smul, LinearMap.smul_apply, smul_eq_mul, pairForm_apply, pairForm_apply]
  have hb := isBalancedCap_legPairing V hθ (f, false)
  rw [← turnCap_legPairing_true V hθ.1] at hb ⊢
  exact congrArg (fun t => _ * endScalar k t) (pairVectors_quadCap_mergeInner hθ.1
    (isBalancedCap_legPairing V hθ (a, true)) _ _ _ hb _ _ _ _)

variable (h0 : ∀ i, 𝟙 (V i) ≠ 0)

include h0

/-- The vectors on a simple object and `W`, weighted by the dimensions, add up to that of `W`. -/
theorem sum_ribbonScalarDim_mul_finrank (W : C) :
    ∑ i, ribbonScalarDim k θ (V i) * (Module.finrank k (𝟙_ C ⟶ V i ⊗ W) : k) =
      ribbonScalarDim k θ W := by
  have hu := IsTensor.unit_end (k := k) (C := C)
  obtain ⟨D⟩ := hdec (Wᘁ : C)
  have h := D.cyclic_id_eq_sum_finrank_to_smul o hs h0
    (fun A f => endScalar k (ribbonTrace θ f)) (fun A => by rw [ribbonTrace_zero, endScalar_zero])
    (fun A f g => by rw [ribbonTrace_add, endScalar_add hu])
    fun A B f g => by rw [ribbonTrace_comm]
  have hW : ribbonDim θ (Wᘁ : C) = ribbonDim θ W := ribbonDim_eq_of_exactPairing hθ W (Wᘁ : C)
  rw [ribbonScalarDim, ← hW]
  refine Eq.trans ?_ h.symm
  refine Finset.sum_congr rfl fun i _ => ?_
  let _ := twistedPairing θ W
  rw [nsmul_eq_mul, mul_comm,
    ← (tensorRightHomLinearEquiv (k := k) (𝟙_ C) (Wᘁ : C) W (V i)).finrank_eq,
    (Linear.homCongr k (λ_ (Wᘁ : C)) (Iso.refl (V i))).finrank_eq]
  rfl

/-- The vectors on four simple objects, weighted by the dimensions. -/
theorem sum_ribbonScalarDim_mul_finrank_four :
    ∑ a, ∑ b, ∑ d, ∑ e, ribbonScalarDim k θ (V a) * ribbonScalarDim k θ (V b) *
        ribbonScalarDim k θ (V d) * ribbonScalarDim k θ (V e) *
          (Module.finrank k (𝟙_ C ⟶ V b ⊗ (V d ⊗ (V e ⊗ V a))) : k) =
      (∑ i, ribbonScalarDim k θ (V i) ^ 2) ^ 3 := by
  have hu := IsTensor.unit_end (k := k) (C := C)
  have h := fun a d e => sum_ribbonScalarDim_mul_finrank hθ o hs hdec h0 (V d ⊗ (V e ⊗ V a))
  simp only [hθ.1.ribbonScalarDim_tensor k hu] at h
  calc
    _ = ∑ a, ∑ d, ∑ e, ribbonScalarDim k θ (V a) * ribbonScalarDim k θ (V d) *
          ribbonScalarDim k θ (V e) * (ribbonScalarDim k θ (V d) *
            (ribbonScalarDim k θ (V e) * ribbonScalarDim k θ (V a))) := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [← h a d e, Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ => by ring
    _ = _ := by
      rw [pow_succ, sq, Finset.sum_mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun e _ => by ring

/-- **The product of two tetrahedral symbols** over all colours and dual families. -/
theorem sum_normalisedSixJ_mul_eq {K : Type*} [Fintype K]
    {u : ∀ x y z : ι × Bool, K → multiplicitySpace V x y z}
    {u' : ∀ x y z : ι × Bool, K → multiplicitySpace V (negLeg z) (negLeg y) (negLeg x)}
    (h : ∀ x y z, IsDualPair (pairForm k (tripleCap (legPairing θ V x) (legPairing θ V y)
      (legPairing θ V z))) (u x y z) (u' x y z)) :
    ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ f, ribbonScalarDim k θ (V a) * ribbonScalarDim k θ (V b) *
        ribbonScalarDim k θ (V c) * ribbonScalarDim k θ (V d) * ribbonScalarDim k θ (V e) *
          ribbonScalarDim k θ (V f) * ∑ p, ∑ q, ∑ s, ∑ t,
        normalisedSixJ k θ V (u (a, true) (b, true) (c, true) p)
          (u (c, false) (d, true) (e, true) q) (u (e, false) (f, true) (a, false) s)
            (u (f, false) (d, false) (b, false) t) *
          normalisedSixJ k θ V (u' (c, false) (d, true) (e, true) q)
            (u' (a, true) (b, true) (c, true) p) (u' (e, false) (f, true) (a, false) s)
              (turn θ (u' (f, false) (d, false) (b, false) t ≫ (α_ (V b) (V d) (V f)).inv)) =
      (∑ i, ribbonScalarDim k θ (V i) ^ 2) ^ 3 := by
  have hswap : ∀ g : ι → K → K → K → K → k, ∑ c, ∑ p, ∑ q, ∑ s, ∑ t, g c p q s t =
      ∑ s, ∑ t, ∑ c, ∑ p, ∑ q, g c p q s t := fun g => by
    simpa only [Fintype.sum_prod_type] using Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun (x : ι × K × K) (y : K × K) => g x.1 x.2.1 x.2.2 y.1 y.2)
  rw [← sum_ribbonScalarDim_mul_finrank_four hθ o hs hdec h0]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Finset.sum_comm, ← sum_pairForm_mergeInner hθ o hs hdec (fun f => h (e, false) (f, true)
    (a, false)) fun f => h (f, false) (d, false) (b, false), Finset.mul_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  simp only [Finset.mul_sum]
  rw [hswap]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
  rw [← sum_normalisedSixJ_mul_normalisedSixJ hθ o hs hdec (fun c => h (a, true) (b, true)
    (c, true)) fun c => h (c, false) (d, true) (e, true)]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun p _ =>
    Finset.sum_congr rfl fun q _ => ?_
  ring

end Linear

end FurtherTheory.TetrahedralSymbol

end
