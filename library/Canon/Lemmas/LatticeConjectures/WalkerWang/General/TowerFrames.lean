import Canon.Lemmas.LatticeConjectures.Modular.PartialTrace
import Canon.Lemmas.LatticeConjectures.WalkerWang.General.Tower
import Canon.Lemmas.LatticeConjectures.WalkerWang.General.TowerTransport

/-!
# Networks of families in frames of their junctions

Morphisms `simple (top x a) ⟶ Z ⊗ simple a` that resolve the identity of `Z` beside every label
`a` are a frame of the junctions of `Z`. A contraction of families along morphisms between the
bundles of the two ends of the edges may be read in any frame at each dart: at an edge the scalar
of the morphism between the vectors of the frames, at a vertex the amplitude of the family
between them. Frames of layers stack to a frame of their tower, in which the amplitude of a tower
of families is the ordered product of the amplitudes of its layers.

## Main definitions

* `LatticeConjectures.SplitFamily.amplitude`, `LatticeConjectures.SplitFamily.frameMatrix`.
* `LatticeConjectures.stackVec`: the vectors of layers as one.

## Main results

* `LatticeConjectures.linkedOperator_eq_sum_frames`: the contraction in frames.
* `LatticeConjectures.frameMatrix_towerFamily`: a tower in stacked frames.
-/

open CategoryTheory MonoidalCategory FusionTheory CombinatorialMapB

universe u

namespace LatticeConjectures

variable {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M} {X Z Zr Z₁ Z₂ : T.Obj}

/-- The coefficient of a morphism into bundle and label at a junction. -/
noncomputable def junctionCoeff {t a : M} (g : simpleObj T t ⟶ Z ⊗ simpleObj T a)
    (k : Junction T Z) : ℂ :=
  scalarOf (g ≫ Z ◁ simpleMap T a k.2.1 ≫ coordinate k.2.2)

/-- A multiple of composed morphisms between labels, where the multiplier is the scalar of the
second one, is that of the morphism between the outer labels. -/
theorem smul_simpleMap_comp_simpleMap {a b c : M} (h : simpleObj T b ⟶ simpleObj T c) :
    scalarOf h • (simpleMap T a b ≫ simpleMap T b c) = scalarOf h • simpleMap T a c := by
  by_cases e : b = c
  · subst e
    rw [simpleMap_self b, Category.comp_id]
  · rw [hom_simpleObj_eq_zero e h, scalarOf_zero, zero_smul, zero_smul]

/-- **A junction in a frame.** -/
theorem junction_eq_sum_frame {κ : Type*} [Fintype κ] {a a₀ : M} {top : κ → M}
    (v : ∀ x, simpleObj T (top x) ⟶ Z ⊗ simpleObj T a₀)
    (hv : ∑ x, adjointHom (v x) ≫ v x = 𝟙 (Z ⊗ simpleObj T a₀)) (k : Junction T Z) :
    simpleMap T a k.1 ≫ component k.2.2 ≫ Z ◁ simpleMap T k.2.1 a₀ =
      ∑ x, star (junctionCoeff (v x) k) • (simpleMap T a (top x) ≫ v x) := by
  conv_lhs => rw [← Category.comp_id (Z ◁ simpleMap T k.2.1 a₀), ← hv]
  simp only [Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  have h : component k.2.2 ≫ Z ◁ simpleMap T k.2.1 a₀ ≫ adjointHom (v x) =
      star (junctionCoeff (v x) k) • simpleMap T k.1 (top x) := by
    conv_lhs => rw [eq_scalarOf_smul (component k.2.2 ≫ Z ◁ simpleMap T k.2.1 a₀ ≫
      adjointHom (v x))]
    rw [junctionCoeff, ← scalarOf_adjointHom]
    simp only [adjointHom_comp, adjointHom_whiskerLeft, adjointHom_coordinate,
      adjointHom_simpleMap, Category.assoc]
  have hs : star (junctionCoeff (v x) k) = scalarOf (component k.2.2 ≫
      Z ◁ simpleMap T k.2.1 a₀ ≫ adjointHom (v x)) := by
    rw [junctionCoeff, ← scalarOf_adjointHom]
    simp only [adjointHom_comp, adjointHom_whiskerLeft, adjointHom_coordinate,
      adjointHom_simpleMap, Category.assoc]
  rw [reassoc_of% h, Linear.smul_comp, Linear.comp_smul]
  conv_rhs => rw [← Linear.smul_comp]
  rw [← Category.assoc, ← Linear.smul_comp, hs, smul_simpleMap_comp_simpleMap]

/-- The scalar of a morphism between two vectors through the junctions of their bundles. -/
theorem sum_junctionMap_mul_junctionCoeff {t t' a : M} (g : simpleObj T t ⟶ X ⊗ simpleObj T a)
    (g' : simpleObj T t' ⟶ Z ⊗ simpleObj T a) (f : X ⟶ Z) :
    ∑ k : Junction T X, ∑ k' : Junction T Z,
        junctionMap f k k' * (junctionCoeff g k * star (junctionCoeff g' k')) =
      scalarOf (g ≫ f ▷ simpleObj T a ≫ adjointHom g') := by
  have hstar : ∀ k', star (junctionCoeff g' k') = scalarOf (component k'.2.2 ≫
      Z ◁ simpleMap T k'.2.1 a ≫ adjointHom g') := fun k' => by
    rw [junctionCoeff, ← scalarOf_adjointHom]
    simp only [adjointHom_comp, adjointHom_whiskerLeft, adjointHom_coordinate,
      adjointHom_simpleMap, Category.assoc]
  simp only [hstar]
  simp only [junctionMap_eq_scalarOf, junctionCoeff]
  refine (Finset.sum_congr rfl fun k _ => (Finset.sum_congr rfl fun k' _ =>
    mul_left_comm _ _ _).trans (Finset.mul_sum _ _ _).symm).trans ?_
  refine Eq.trans (Finset.sum_congr rfl fun k _ => ?_)
    ((sum_scalarOf_junction (fun c => g ≫ X ◁ simpleMap T a c)
      (fun c => ∑ c', (f ⊗ₘ simpleMap T c c') ≫ Z ◁ simpleMap T c' a ≫ adjointHom g')).trans
        (congrArg scalarOf ?_))
  · rw [Category.assoc]
    refine congrArg (_ * ·) (Eq.trans ?_
      ((sum_scalarOf_junction (fun c => component k.2.2 ≫ (f ⊗ₘ simpleMap T k.2.1 c))
        (fun c => Z ◁ simpleMap T c a ≫ adjointHom g')).trans (congrArg scalarOf ?_)))
    · exact Finset.sum_congr rfl fun k' _ => by rw [Category.assoc]
    · simp only [Preadditive.comp_sum, Category.assoc]
  · simp only [Preadditive.comp_sum, Category.assoc, ← id_tensorHom, ← tensorHom_id,
      tensorHom_comp_tensorHom_assoc, Category.id_comp, Category.comp_id]
    rw [Finset.sum_eq_single a (fun c _ hc => Finset.sum_eq_zero fun c' _ => by
      rw [simpleMap_of_ne (Ne.symm hc), Limits.zero_comp, MonoidalPreadditive.tensor_zero,
        Limits.zero_comp, Limits.comp_zero]) (by simp)]
    rw [Finset.sum_eq_single a (fun c' _ hc => by
      rw [simpleMap_of_ne hc, Limits.comp_zero, Limits.comp_zero,
        MonoidalPreadditive.tensor_zero, Limits.zero_comp, Limits.comp_zero]) (by simp)]
    simp only [simpleMap_self, Category.comp_id]

namespace SplitFamily

/-- The amplitude of a family between two states, with morphisms into the strings beside the
labels of the old one in the place of junctions. -/
noncomputable def amplitude (ν : SplitFamily Zr Z₁ Z₂) (y' y : Σ a b c, T.V a b c)
    (g : simpleObj T y'.2.2.1 ⟶ Zr ⊗ simpleObj T y.2.2.1)
    (g₁ : simpleObj T y'.1 ⟶ Z₁ ⊗ simpleObj T y.1)
    (g₂ : simpleObj T y'.2.1 ⟶ Z₂ ⊗ simpleObj T y.2.1) : ℂ :=
  scalarOf (g ≫ Zr ◁ splitting y.2.2.2 ≫ ν.app (simpleObj T y.1) (simpleObj T y.2.1) ≫
    (adjointHom g₁ ⊗ₘ adjointHom g₂) ≫ adjointHom (splitting y'.2.2.2))

/-- The matrix of a family in vectors at the root and the two legs, conjugate where the root
leaves. -/
noncomputable def frameMatrix (out : Bool) (ν : SplitFamily Zr Z₁ Z₂) {tr t₁ t₂ : M → M}
    (vr : ∀ a, simpleObj T (tr a) ⟶ Zr ⊗ simpleObj T a)
    (v₁ : ∀ a, simpleObj T (t₁ a) ⟶ Z₁ ⊗ simpleObj T a)
    (v₂ : ∀ a, simpleObj T (t₂ a) ⟶ Z₂ ⊗ simpleObj T a) :
    Matrix (Σ a b c, T.V a b c) (Σ a b c, T.V a b c) ℂ :=
  Matrix.of fun y' y =>
    let z := ν.amplitude y' y (simpleMap T y'.2.2.1 _ ≫ vr y.2.2.1)
      (simpleMap T y'.1 _ ≫ v₁ y.1) (simpleMap T y'.2.1 _ ≫ v₂ y.2.1)
    bif out then star z else z

/-- The entry of a family in junctions is its amplitude. -/
theorem kernelEntry_eq_amplitude (ν : SplitFamily Zr Z₁ Z₂) (y' y : Σ a b c, T.V a b c)
    (jr : Junction T Zr) (j₁ : Junction T Z₁) (j₂ : Junction T Z₂) :
    kernelEntry ν.kernel y (y', jr, j₁, j₂) = ν.amplitude y' y
      (simpleMap T y'.2.2.1 jr.1 ≫ component jr.2.2 ≫ Zr ◁ simpleMap T jr.2.1 y.2.2.1)
      (simpleMap T y'.1 j₁.1 ≫ component j₁.2.2 ≫ Z₁ ◁ simpleMap T j₁.2.1 y.1)
      (simpleMap T y'.2.1 j₂.1 ≫ component j₂.2.2 ≫ Z₂ ◁ simpleMap T j₂.2.1 y.2.1) := by
  by_cases h : (jr.1 = y'.2.2.1 ∧ j₁.1 = y'.1 ∧ j₂.1 = y'.2.1) ∧
      jr.2.1 = y.2.2.1 ∧ j₁.2.1 = y.1 ∧ j₂.2.1 = y.2.1
  · obtain ⟨⟨u, kr, ⟨a', b'⟩, ⟨l₁, l₂⟩, ψ'⟩, hw⟩ := exists_kernelTarget_eq (y', jr, j₁, j₂) h
    obtain ⟨rfl, rfl, rfl, rfl⟩ : _ ∧ _ ∧ _ ∧ _ := by simpa [kernelTarget] using hw
    refine (kernelEntry_kernelTarget _ (y := y) ⟨u, kr, (a', b'), (l₁, l₂), ψ'⟩).trans ?_
    simp only [amplitude, simpleMap_self, Category.id_comp, whiskerLeft_id, Category.comp_id,
      adjointHom_component]
    have hcol : adjointHom (component (X := tensor (Z₁ ⊗ simpleObj T y.1) (Z₂ ⊗ simpleObj T y.2.1))
        ⟨(a', b'), (l₁, l₂), ψ'⟩) =
        (coordinate l₁ ⊗ₘ coordinate l₂) ≫ adjointHom (splitting ψ') := by
      rw [component_tensor, adjointHom_comp, adjointHom_tensorHom, adjointHom_component,
        adjointHom_component]
    rw [← hcol]
    erw [adjointHom_component]
    simp only [← Category.assoc]
    erw [scalarOf_comp_coordinate]
    simp only [Category.assoc]
    erw [component_comp_apply]
    rfl
  · have h0 : kernelEntry ν.kernel y (y', jr, j₁, j₂) = 0 :=
      by_contra fun e => h (labels_of_kernelEntry_ne_zero e)
    rw [h0, amplitude]
    symm
    simp only [adjointHom_comp, adjointHom_whiskerLeft, adjointHom_simpleMap, adjointHom_component]
    by_cases e₁ : jr.1 = y'.2.2.1
    · by_cases e₂ : j₁.1 = y'.1
      · by_cases e₃ : j₂.1 = y'.2.1
        · by_cases e₄ : jr.2.1 = y.2.2.1
          · by_cases e₅ : j₁.2.1 = y.1
            · have e₆ : ¬j₂.2.1 = y.2.1 := fun e₆ => h ⟨⟨e₁, e₂, e₃⟩, e₄, e₅, e₆⟩
              simp [simpleMap_of_ne (Ne.symm e₆)]
            · simp [simpleMap_of_ne (Ne.symm e₅)]
          · simp [simpleMap_of_ne e₄]
        · simp [simpleMap_of_ne e₃]
      · simp [simpleMap_of_ne e₂]
    · simp [simpleMap_of_ne (Ne.symm e₁)]

/-- The amplitude is linear at the root and conjugate linear at the legs. -/
theorem amplitude_sum {κ κ₁ κ₂ : Type*} [Fintype κ] [Fintype κ₁] [Fintype κ₂]
    (ν : SplitFamily Zr Z₁ Z₂) (y' y : Σ a b c, T.V a b c) (c : κ → ℂ) (c₁ : κ₁ → ℂ)
    (c₂ : κ₂ → ℂ) (g : κ → (simpleObj T y'.2.2.1 ⟶ Zr ⊗ simpleObj T y.2.2.1))
    (g₁ : κ₁ → (simpleObj T y'.1 ⟶ Z₁ ⊗ simpleObj T y.1))
    (g₂ : κ₂ → (simpleObj T y'.2.1 ⟶ Z₂ ⊗ simpleObj T y.2.1)) :
    ν.amplitude y' y (∑ x, c x • g x) (∑ x, c₁ x • g₁ x) (∑ x, c₂ x • g₂ x) =
      ∑ x, ∑ x₁, ∑ x₂, c x * star (c₁ x₁) * star (c₂ x₂) *
        ν.amplitude y' y (g x) (g₁ x₁) (g₂ x₂) := by
  simp only [amplitude, adjointHom_sum, adjointHom_smul, Preadditive.sum_comp, Linear.smul_comp,
    scalarOf_sum, scalarOf_smul]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [sum_whiskerRight, whiskerLeft_sum, Preadditive.comp_sum, Preadditive.sum_comp,
      scalarOf_sum,
    tensorHom_def, MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul,
    Linear.smul_comp, Linear.comp_smul, scalarOf_smul, Finset.mul_sum]
  exact Finset.sum_comm.trans
    (Finset.sum_congr rfl fun x₁ _ => Finset.sum_congr rfl fun x₂ _ => by ring)

/-- **The entry of a family in junctions through frames.** -/
theorem kernelEntry_eq_sum_frame {κ κ₁ κ₂ : Type*} [Fintype κ] [Fintype κ₁] [Fintype κ₂]
    {tr : κ → M → M} {t₁ : κ₁ → M → M} {t₂ : κ₂ → M → M} (ν : SplitFamily Zr Z₁ Z₂)
    (vr : ∀ x a, simpleObj T (tr x a) ⟶ Zr ⊗ simpleObj T a)
    (v₁ : ∀ x a, simpleObj T (t₁ x a) ⟶ Z₁ ⊗ simpleObj T a)
    (v₂ : ∀ x a, simpleObj T (t₂ x a) ⟶ Z₂ ⊗ simpleObj T a)
    (hr : ∀ a, ∑ x, adjointHom (vr x a) ≫ vr x a = 𝟙 (Zr ⊗ simpleObj T a))
    (h₁ : ∀ a, ∑ x, adjointHom (v₁ x a) ≫ v₁ x a = 𝟙 (Z₁ ⊗ simpleObj T a))
    (h₂ : ∀ a, ∑ x, adjointHom (v₂ x a) ≫ v₂ x a = 𝟙 (Z₂ ⊗ simpleObj T a))
    (y' y : Σ a b c, T.V a b c) (jr : Junction T Zr) (j₁ : Junction T Z₁) (j₂ : Junction T Z₂) :
    kernelEntry ν.kernel y (y', jr, j₁, j₂) = ∑ x, ∑ x₁, ∑ x₂,
      star (junctionCoeff (vr x y.2.2.1) jr) * junctionCoeff (v₁ x₁ y.1) j₁ *
        junctionCoeff (v₂ x₂ y.2.1) j₂ * ν.frameMatrix false (vr x) (v₁ x₁) (v₂ x₂) y' y := by
  rw [kernelEntry_eq_amplitude, junction_eq_sum_frame _ (hr y.2.2.1) jr,
    junction_eq_sum_frame _ (h₁ y.1) j₁, junction_eq_sum_frame _ (h₂ y.2.1) j₂, amplitude_sum]
  simp only [star_star, frameMatrix, Matrix.of_apply, cond_false]

end SplitFamily

section Stack

variable {m : ℕ} {L : Fin m → T.Obj} {ι : Fin m → Type*}

/-- The label above stacked vectors. -/
def stackTop : ∀ {m : ℕ} {ι : Fin m → Type*}, (∀ i, ι i → M → M) → (∀ i, ι i) → M → M
  | 0, _, _, _, a => a
  | m + 1, _, top, x, a =>
    top (Fin.last m) (x (Fin.last m)) (stackTop (fun i => top i.castSucc) (fun i => x i.castSucc) a)

/-- The vectors of layers as one vector of their tower, the last layer outside. -/
noncomputable def stackVec : ∀ {m : ℕ} {L : Fin m → T.Obj} {ι : Fin m → Type*}
    {top : ∀ i, ι i → M → M},
    (∀ i x a, simpleObj T (top i x a) ⟶ L i ⊗ simpleObj T a) → ∀ (x : ∀ i, ι i) (a : M),
    simpleObj T (stackTop top x a) ⟶ towerObj L ⊗ simpleObj T a
  | 0, _, _, _, _, _, a => (λ_ (simpleObj T a)).inv
  | m + 1, L, _, _, v, x, a =>
    v (Fin.last m) (x (Fin.last m)) _ ≫
      L (Fin.last m) ◁ stackVec (fun i => v i.castSucc) (fun i => x i.castSucc) a ≫
        (α_ _ _ _).inv

/-- **Frames of layers stack to a frame.** -/
theorem sum_adjointHom_stackVec_comp : ∀ {m : ℕ} {L : Fin m → T.Obj} {ι : Fin m → Type*}
    [∀ i, Fintype (ι i)] {top : ∀ i, ι i → M → M}
    (v : ∀ i x a, simpleObj T (top i x a) ⟶ L i ⊗ simpleObj T a)
    (_ : ∀ i a, ∑ x, adjointHom (v i x a) ≫ v i x a = 𝟙 (L i ⊗ simpleObj T a)) (a : M),
    ∑ x : ∀ i, ι i, adjointHom (stackVec v x a) ≫ stackVec v x a =
      𝟙 (towerObj L ⊗ simpleObj T a)
  | 0, L, ι, _, top, v, _, a => by
    rw [Fintype.sum_unique]
    exact (congrArg (· ≫ (λ_ (simpleObj T a)).inv) (adjointHom_leftUnitor_inv _)).trans
      (Iso.hom_inv_id _)
  | m + 1, L, ι, _, top, v, hv, a => by
    let G : ι (Fin.last m) × (∀ i : Fin m, ι i.castSucc) →
        ((L (Fin.last m) ⊗ towerObj fun i : Fin m => L i.castSucc) ⊗ simpleObj T a ⟶
          (L (Fin.last m) ⊗ towerObj fun i : Fin m => L i.castSucc) ⊗ simpleObj T a) := fun p =>
      adjointHom (v (Fin.last m) p.1 (stackTop (fun i => top i.castSucc) p.2 a) ≫
          L (Fin.last m) ◁ stackVec (fun i => v i.castSucc) p.2 a ≫ (α_ _ _ _).inv) ≫
        v (Fin.last m) p.1 (stackTop (fun i => top i.castSucc) p.2 a) ≫
          L (Fin.last m) ◁ stackVec (fun i => v i.castSucc) p.2 a ≫ (α_ _ _ _).inv
    refine ((Fin.snocEquiv ι).symm.sum_comp G).trans ?_
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    have key : ∀ r : ∀ i : Fin m, ι i.castSucc,
        ∑ l, G (l, r) = ((α_ _ _ _).hom ≫ L (Fin.last m) ◁
          (adjointHom (stackVec (fun i => v i.castSucc) r a) ≫
            stackVec (fun i => v i.castSucc) r a) ≫ (α_ _ _ _).inv : _) := by
      intro r
      simp only [G, adjointHom_comp, adjointHom_whiskerLeft, Modular.adjointHom_associator_inv,
        Category.assoc, whiskerLeft_comp]
      simp only [← Preadditive.comp_sum]
      simp only [← Category.assoc (adjointHom (v (Fin.last m) _ _)), ← Preadditive.sum_comp]
      rw [hv, Category.id_comp]
    refine (Finset.sum_congr rfl fun r _ => key r).trans ?_
    rw [← Preadditive.comp_sum, ← Preadditive.sum_comp, ← whiskerLeft_sum,
      sum_adjointHom_stackVec_comp (fun i => v i.castSucc) (fun i => hv i.castSucc) a]
    simp
    rfl

namespace SplitFamily

variable {Xr X₁ X₂ Yr Y₁ Y₂ : T.Obj} {tr t₁ t₂ sr s₁ s₂ : M → M}

/-- Where the root leaves the matrix of a family is the conjugate one. -/
theorem frameMatrix_true (ν : SplitFamily Zr Z₁ Z₂)
    (vr : ∀ a, simpleObj T (tr a) ⟶ Zr ⊗ simpleObj T a)
    (v₁ : ∀ a, simpleObj T (t₁ a) ⟶ Z₁ ⊗ simpleObj T a)
    (v₂ : ∀ a, simpleObj T (t₂ a) ⟶ Z₂ ⊗ simpleObj T a) :
    ν.frameMatrix true vr v₁ v₂ = (starRingEnd ℂ).mapMatrix (ν.frameMatrix false vr v₁ v₂) :=
  rfl

/-- Empty strings keep the state. -/
theorem frameMatrix_unitFamily :
    (unitFamily (T := T)).frameMatrix false (fun a => (λ_ (simpleObj T a)).inv)
      (fun a => (λ_ (simpleObj T a)).inv) (fun a => (λ_ (simpleObj T a)).inv) = 1 := by
  ext ⟨a', b', c', ψ'⟩ ⟨a, b, c, ψ⟩
  simp only [frameMatrix, Matrix.of_apply, cond_false, amplitude, unitFamily, adjointHom_comp,
    adjointHom_leftUnitor_inv, adjointHom_simpleMap, Category.assoc]
  rw [leftUnitor_naturality_assoc, Iso.inv_hom_id_assoc, tensorHom_comp_tensorHom_assoc,
    Iso.inv_hom_id_assoc, Iso.inv_hom_id_assoc]
  by_cases ha : a = a'
  · by_cases hb : b = b'
    · by_cases hc : c = c'
      · subst ha hb hc
        simp only [simpleMap_self, Category.id_comp, tensorHom_id, id_whiskerRight]
        rw [FusionTheory.splitting_comp_adjointHom, scalarOf_smul, scalarOf_eq_apply,
          Matrix.one_apply]
        refine ((congrArg (_ * ·) (Matrix.one_apply_eq _)).trans (mul_one _)).trans ?_
        exact if_congr ⟨fun e => by rw [e], fun e => by simpa using e.symm⟩ rfl rfl
      · rw [simpleMap_of_ne (Ne.symm hc), Limits.zero_comp, scalarOf_zero,
          Matrix.one_apply_ne fun e => hc (congrArg (·.2.2.1) e).symm]
    · rw [Matrix.one_apply_ne fun e => hb (congrArg (·.2.1) e).symm]
      simp [simpleMap_of_ne hb]
  · rw [Matrix.one_apply_ne fun e => ha (congrArg (·.1) e).symm]
    simp [simpleMap_of_ne ha]

/-- Two layers in pairs of vectors: the product of their matrices. -/
theorem frameMatrix_comp (ν : SplitFamily Xr X₁ X₂) (μ : SplitFamily Yr Y₁ Y₂)
    (vr : ∀ a, simpleObj T (tr a) ⟶ Xr ⊗ simpleObj T a)
    (v₁ : ∀ a, simpleObj T (t₁ a) ⟶ X₁ ⊗ simpleObj T a)
    (v₂ : ∀ a, simpleObj T (t₂ a) ⟶ X₂ ⊗ simpleObj T a)
    (wr : ∀ a, simpleObj T (sr a) ⟶ Yr ⊗ simpleObj T a)
    (w₁ : ∀ a, simpleObj T (s₁ a) ⟶ Y₁ ⊗ simpleObj T a)
    (w₂ : ∀ a, simpleObj T (s₂ a) ⟶ Y₂ ⊗ simpleObj T a) :
    (ν.comp μ).frameMatrix false (fun a => vr (sr a) ≫ Xr ◁ wr a ≫ (α_ _ _ _).inv)
        (fun a => v₁ (s₁ a) ≫ X₁ ◁ w₁ a ≫ (α_ _ _ _).inv)
        (fun a => v₂ (s₂ a) ≫ X₂ ◁ w₂ a ≫ (α_ _ _ _).inv) =
      ν.frameMatrix false vr v₁ v₂ * μ.frameMatrix false wr w₁ w₂ := by
  classical
  ext y'' ⟨a, b, c, ψ⟩
  rw [Matrix.mul_apply]
  let h : simpleObj T (sr c) ⟶ simpleObj T (s₁ a) ⊗ simpleObj T (s₂ b) :=
    wr c ≫ Yr ◁ splitting ψ ≫ μ.app (simpleObj T a) (simpleObj T b) ≫
      (adjointHom (w₁ a) ⊗ₘ adjointHom (w₂ b))
  -- the outer layer pushes the inner one through
  have hcomp : (ν.comp μ).frameMatrix false (fun a => vr (sr a) ≫ Xr ◁ wr a ≫ (α_ _ _ _).inv)
        (fun a => v₁ (s₁ a) ≫ X₁ ◁ w₁ a ≫ (α_ _ _ _).inv)
        (fun a => v₂ (s₂ a) ≫ X₂ ◁ w₂ a ≫ (α_ _ _ _).inv) y'' ⟨a, b, c, ψ⟩ =
      scalarOf ((simpleMap T y''.2.2.1 _ ≫ vr (sr c)) ≫ Xr ◁ h ≫ ν.app _ _ ≫
        (adjointHom (simpleMap T y''.1 _ ≫ v₁ (s₁ a)) ⊗ₘ
          adjointHom (simpleMap T y''.2.1 _ ≫ v₂ (s₂ b))) ≫
            adjointHom (splitting y''.2.2.2)) := by
    simp only [frameMatrix, Matrix.of_apply, cond_false, amplitude, SplitFamily.comp, h]
    simp only [adjointHom_comp, adjointHom_whiskerLeft, Modular.adjointHom_associator_inv,
      Category.assoc, associator_naturality_right_assoc, Iso.inv_hom_id_assoc,
      tensorHom_comp_tensorHom_assoc, whiskerLeft_comp]
    rw [← tensorHom_comp_tensorHom_assoc (X₁ ◁ adjointHom (w₁ a)) (X₂ ◁ adjointHom (w₂ b)),
      ← reassoc_of% ν.naturality (adjointHom (w₁ a)) (adjointHom (w₂ b))]
  -- the states between the layers
  have hh : h = ∑ i : T.V (s₁ a) (s₂ b) (sr c),
      scalarOf (h ≫ adjointHom (splitting i)) • splitting i := by
    conv_lhs => rw [← Category.comp_id h,
      ← sum_adjointHom_splitting_comp (T := T) (s₁ a) (s₂ b)]
    simp only [Preadditive.comp_sum]
    rw [Finset.sum_eq_single (sr c)]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Category.assoc]
      conv_lhs => rw [eq_scalarOf_smul (h ≫ adjointHom (splitting i)), simpleMap_self,
        Linear.smul_comp, Category.id_comp]
    · intro c' _ hc
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [← Category.assoc, hom_simpleObj_eq_zero (Ne.symm hc) (h ≫ _), Limits.zero_comp]
    · simp
  rw [hcomp, hh]
  simp only [whiskerLeft_sum, Preadditive.sum_comp, Preadditive.comp_sum, scalarOf_sum,
    MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul, scalarOf_smul]
  refine Fintype.sum_of_injective (fun i : T.V (s₁ a) (s₂ b) (sr c) =>
    (⟨_, _, _, i⟩ : Σ a b c, T.V a b c)) (fun i i' e => by simpa using e) _ _ ?_ fun i => ?_
  · intro z hz
    refine mul_eq_zero_of_right _ ?_
    simp only [frameMatrix, Matrix.of_apply, cond_false, amplitude]
    obtain ⟨a', b', c', i⟩ := z
    by_cases ha : a' = s₁ a
    · by_cases hb : b' = s₂ b
      · by_cases hc : c' = sr c
        · subst ha hb hc
          exact absurd ⟨i, rfl⟩ hz
        · rw [simpleMap_of_ne hc, Limits.zero_comp, Limits.zero_comp, scalarOf_zero]
      · simp [adjointHom_comp, adjointHom_simpleMap, simpleMap_of_ne (Ne.symm hb)]
    · simp [adjointHom_comp, adjointHom_simpleMap, simpleMap_of_ne (Ne.symm ha)]
  · simp only [frameMatrix, Matrix.of_apply, cond_false, amplitude, simpleMap_self,
      Category.id_comp, h, Category.assoc]
    exact mul_comm _ _

end SplitFamily

/-- **A tower in stacked frames.** Its matrix is the product of those of the layers. -/
theorem frameMatrix_towerFamily (out : Bool) {m : ℕ} {Lr L₁ L₂ : Fin m → T.Obj}
    {ιr ι₁ ι₂ : Fin m → Type*} {tr : ∀ i, ιr i → M → M} {t₁ : ∀ i, ι₁ i → M → M}
    {t₂ : ∀ i, ι₂ i → M → M} (F : ∀ i, SplitFamily (Lr i) (L₁ i) (L₂ i))
    (vr : ∀ i x a, simpleObj T (tr i x a) ⟶ Lr i ⊗ simpleObj T a)
    (v₁ : ∀ i x a, simpleObj T (t₁ i x a) ⟶ L₁ i ⊗ simpleObj T a)
    (v₂ : ∀ i x a, simpleObj T (t₂ i x a) ⟶ L₂ i ⊗ simpleObj T a)
    (xr : ∀ i, ιr i) (x₁ : ∀ i, ι₁ i) (x₂ : ∀ i, ι₂ i) :
    (towerFamily F).frameMatrix out (stackVec vr xr) (stackVec v₁ x₁) (stackVec v₂ x₂) =
      towerProduct fun i => (F i).frameMatrix out (vr i (xr i)) (v₁ i (x₁ i)) (v₂ i (x₂ i)) := by
  induction m with
  | zero =>
    rw [towerProduct, List.ofFn_zero, List.reverse_nil, List.prod_nil]
    cases out
    · exact SplitFamily.frameMatrix_unitFamily
    · rw [SplitFamily.frameMatrix_true]
      exact (congrArg (starRingEnd ℂ).mapMatrix SplitFamily.frameMatrix_unitFamily).trans
        (map_one _)
  | succ m ih =>
    rw [towerProduct_succ, ← ih (fun i => F i.castSucc) (fun i => vr i.castSucc)
      (fun i => v₁ i.castSucc) (fun i => v₂ i.castSucc) (fun i => xr i.castSucc)
      (fun i => x₁ i.castSucc) fun i => x₂ i.castSucc]
    have h := SplitFamily.frameMatrix_comp (F (Fin.last m)) (towerFamily fun i => F i.castSucc)
      (vr (Fin.last m) (xr (Fin.last m))) (v₁ (Fin.last m) (x₁ (Fin.last m)))
      (v₂ (Fin.last m) (x₂ (Fin.last m)))
      (stackVec (fun i => vr i.castSucc) fun i => xr i.castSucc)
      (stackVec (fun i => v₁ i.castSucc) fun i => x₁ i.castSucc)
      (stackVec (fun i => v₂ i.castSucc) fun i => x₂ i.castSucc)
    cases out
    · exact h
    · simp only [SplitFamily.frameMatrix_true]
      exact (congrArg (starRingEnd ℂ).mapMatrix h).trans (map_mul _ _ _)

end Stack

variable {D : Type u} {V E F : Type*} [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V]
  [Fintype E] [DecidableEq E] {Γ : CombinatorialMapB D V E F}
  {b : {dir : E → D // Γ.IsBranching dir}}

/-- The tensor of a vertex in frames at its darts. -/
noncomputable def frameTensor {W : D → T.Obj} {κ : D → Type*} {top : ∀ d, κ d → M → M}
    (vec : ∀ d x a, simpleObj T (top d x a) ⟶ W d ⊗ simpleObj T a) (v : V)
    (ν : ∀ r, SplitFamily (W r) (W (Γ.firstLeg b.1 r)) (W (Γ.secondLeg b.1 r)))
    (ℓ' ℓ : T.LocalConfig Γ v) (x : ∀ d : {d // Γ.vert d = v}, κ d.1) : ℂ :=
  ∑ r : {d // Γ.vert d = v}, if Γ.IsRoot b.1 r.1 then
    ∑ y' : Σ a b c, T.V a b c, ∑ y : Σ a b c, T.V a b c,
      if stateConfig Γ b.1 v y' = ℓ' ∧ stateConfig Γ b.1 v y = ℓ then
        (ν r.1).frameMatrix (decide (b.1 (Γ.edge r.1) = r.1)) (vec r.1 (x r))
          (vec _ (x ⟨_, (vert_legs r.1).1.trans r.2⟩))
          (vec _ (x ⟨_, (vert_legs r.1).2.trans r.2⟩)) y' y
      else 0
    else 0

variable (hΓ : Γ.IsTrivalent)
include hΓ

omit [Fintype V] [Fintype E] [DecidableEq E] in
/-- The tensor of a vertex in frames at its root. -/
theorem frameTensor_eq {W : D → T.Obj} {κ : D → Type*} {top : ∀ d, κ d → M → M}
    (vec : ∀ d x a, simpleObj T (top d x a) ⟶ W d ⊗ simpleObj T a) {v : V} {r : D}
    (hrv : Γ.vert r = v) (hr : Γ.IsRoot b.1 r)
    (ν : ∀ r, SplitFamily (W r) (W (Γ.firstLeg b.1 r)) (W (Γ.secondLeg b.1 r)))
    (ℓ' ℓ : T.LocalConfig Γ v) (x : ∀ d : {d // Γ.vert d = v}, κ d.1) :
    frameTensor vec v ν ℓ' ℓ x = ∑ y' : Σ a b c, T.V a b c, ∑ y : Σ a b c, T.V a b c,
      if stateConfig Γ b.1 v y' = ℓ' ∧ stateConfig Γ b.1 v y = ℓ then
        (ν r).frameMatrix (decide (b.1 (Γ.edge r) = r)) (vec r (x ⟨r, hrv⟩))
          (vec _ (x ⟨_, (vert_legs r).1.trans hrv⟩))
          (vec _ (x ⟨_, (vert_legs r).2.trans hrv⟩)) y' y
      else 0 := by
  rw [frameTensor, Finset.sum_eq_single (⟨r, hrv⟩ : {d // Γ.vert d = v})]
  · rw [if_pos hr]
  · rintro ⟨d, hd⟩ _ hne
    exact if_neg fun h => hne (Subtype.ext (b.2.isRoot_unique hΓ (hd.trans hrv.symm) h hr))
  · simp

/-- The matrix from the frame at a dart to its junctions, conjugate at a head. -/
noncomputable def dartCoeff {W : D → T.Obj} {κ : D → Type*} {top : ∀ d, κ d → M → M}
    (vec : ∀ d x a, simpleObj T (top d x a) ⟶ W d ⊗ simpleObj T a)
    (b : {dir : E → D // Γ.IsBranching dir})
    (c : (x : E ⊕ V) → T.SiteBasis Γ x) (d : D) (x : κ d) (k : Junction T (W d)) : ℂ :=
  if b.1 (Γ.edge d) = d then junctionCoeff (vec d x (T.dartLabel Γ c (b.1 (Γ.edge d)))) k
  else star (junctionCoeff (vec d x (T.dartLabel Γ c (b.1 (Γ.edge d)))) k)

omit [Fintype V] [Fintype E] [DecidableEq E] in
/-- The tensor of a vertex in junctions through frames at its darts. -/
theorem rootTensor_eq_sum_frameTensor {W : D → T.Obj} {κ : D → Type*} [∀ d, Fintype (κ d)]
    {top : ∀ d, κ d → M → M}
    (vec : ∀ d x a, simpleObj T (top d x a) ⟶ W d ⊗ simpleObj T a)
    (hvec : ∀ d a, ∑ x, adjointHom (vec d x a) ≫ vec d x a = 𝟙 (W d ⊗ simpleObj T a))
    (ν : ∀ r, SplitFamily (W r) (W (Γ.firstLeg b.1 r)) (W (Γ.secondLeg b.1 r)))
    (K : ∀ r, VertexKernel T (W r) (W (Γ.firstLeg b.1 r)) (W (Γ.secondLeg b.1 r)))
    (hK : ∀ r, Γ.IsRoot b.1 r →
      K r = if b.1 (Γ.edge r) = r then (ν r).mirror.kernel else (ν r).kernel)
    (c' c : (x : E ⊕ V) → T.SiteBasis Γ x) (v : V)
    (j : ∀ d : {d // Γ.vert d = v}, Junction T (W d.1)) :
    rootTensor v K (localConfig Γ b.1 c' v) (localConfig Γ b.1 c v) j =
      ∑ x : ∀ d : {d // Γ.vert d = v}, κ d.1, (∏ d, dartCoeff vec b c d.1 (x d) (j d)) *
        frameTensor vec v ν (localConfig Γ b.1 c' v) (localConfig Γ b.1 c v) x := by
  classical
  obtain ⟨r, ⟨hrv, hr⟩, -⟩ := b.2.existsUnique_isRoot hΓ v
  obtain ⟨ho₁, ho₂⟩ := decide_edge_legs hr
  subst hrv
  rw [rootTensor_eq hΓ rfl hr]
  simp only [frameTensor_eq hΓ vec rfl hr, Finset.mul_sum]
  refine Eq.symm (Finset.sum_comm.trans (Finset.sum_congr rfl fun y' _ => ?_))
  refine Finset.sum_comm.trans (Finset.sum_congr rfl fun y _ => ?_)
  by_cases h : stateConfig Γ b.1 (Γ.vert r) y' = localConfig Γ b.1 c' (Γ.vert r) ∧
      stateConfig Γ b.1 (Γ.vert r) y = localConfig Γ b.1 c (Γ.vert r)
  · simp only [if_pos h]
    refine (sum_dartsAt (β := κ) hΓ rfl hr
      (fun a a₁ a₂ => (ν r).frameMatrix (decide (b.1 (Γ.edge r) = r)) (vec r a) (vec _ a₁)
        (vec _ a₂) y' y) fun d x => dartCoeff vec b c d.1 x (j d)).trans ?_
    obtain ⟨l₀, l₁, l₂⟩ := stateLabel_root b.2 hΓ hr y
    have hl := congrArg Prod.fst h.2
    have hc₀ : T.dartLabel Γ c (b.1 (Γ.edge r)) = y.2.2.1 :=
      (congrFun hl ⟨r, rfl⟩).symm.trans l₀
    have hc₁ : T.dartLabel Γ c (b.1 (Γ.edge (Γ.firstLeg b.1 r))) = y.1 :=
      (congrFun hl ⟨_, (vert_legs r).1⟩).symm.trans l₁
    have hc₂ : T.dartLabel Γ c (b.1 (Γ.edge (Γ.secondLeg b.1 r))) = y.2.1 :=
      (congrFun hl ⟨_, (vert_legs r).2⟩).symm.trans l₂
    obtain ⟨ya, yb, yc, ψ⟩ := y
    subst hc₀ hc₁ hc₂
    have hsum := SplitFamily.kernelEntry_eq_sum_frame (ν r) (vec r) (vec _) (vec _) (hvec r)
      (hvec (Γ.firstLeg b.1 r)) (hvec (Γ.secondLeg b.1 r)) y' ⟨_, _, _, ψ⟩ (j ⟨r, rfl⟩)
      (j ⟨_, (vert_legs r).1⟩) (j ⟨_, (vert_legs r).2⟩)
    rw [hK r hr]
    by_cases ho : b.1 (Γ.edge r) = r
    · simp only [ho, decide_true, Bool.not_true, decide_eq_false_iff_not] at ho₁ ho₂
      rw [if_pos ho, SplitFamily.kernelEntry_mirror, hsum]
      simp only [dartCoeff, if_pos ho, if_neg ho₁, if_neg ho₂, decide_eq_true ho,
        SplitFamily.frameMatrix, Matrix.of_apply, cond_true, cond_false, star_sum, star_mul',
        star_star]
    · simp only [ho, decide_false, Bool.not_false, decide_eq_true_iff] at ho₁ ho₂
      rw [if_neg ho, hsum]
      simp only [dartCoeff, if_neg ho, if_pos ho₁, if_pos ho₂, decide_eq_false ho]
  · simp only [if_neg h, mul_zero, Finset.sum_const_zero]

/-- **The contraction of families in frames.** -/
theorem linkedOperator_eq_sum_frames {W : D → T.Obj} {κ : D → Type*} [∀ d, Fintype (κ d)]
    {top : ∀ d, κ d → M → M}
    (vec : ∀ d x a, simpleObj T (top d x a) ⟶ W d ⊗ simpleObj T a)
    (hvec : ∀ d a, ∑ x, adjointHom (vec d x a) ≫ vec d x a = 𝟙 (W d ⊗ simpleObj T a))
    (ν : ∀ r, SplitFamily (W r) (W (Γ.firstLeg b.1 r)) (W (Γ.secondLeg b.1 r)))
    (K : ∀ r, VertexKernel T (W r) (W (Γ.firstLeg b.1 r)) (W (Γ.secondLeg b.1 r)))
    (hK : ∀ r, Γ.IsRoot b.1 r →
      K r = if b.1 (Γ.edge r) = r then (ν r).mirror.kernel else (ν r).kernel)
    (f : ∀ e, W (b.1 e) ⟶ W (Γ.flip (b.1 e))) :
    linkedOperator Γ b W K (fun e => junctionMap (f e)) =
      Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.of fun c' c => ∑ x : ∀ d, κ d,
        (∏ e, scalarOf (vec (b.1 e) (x _) (T.dartLabel Γ c (b.1 e)) ≫
          f e ▷ simpleObj T (T.dartLabel Γ c (b.1 e)) ≫
            adjointHom (vec (Γ.flip (b.1 e)) (x _) (T.dartLabel Γ c (b.1 e))))) *
          ∏ v, frameTensor vec v ν (localConfig Γ b.1 c' v) (localConfig Γ b.1 c v)
            fun d => x d.1) := by
  classical
  unfold linkedOperator
  refine congrArg (Matrix.toEuclideanCLM (𝕜 := ℂ)) (Matrix.ext fun c' c => ?_)
  simp only [Matrix.of_apply, rootFactor_eq_rootTensor hΓ]
  refine contraction_gauge (β := fun d => Junction T (W d)) (β' := κ)
    (fun v j => rootTensor v K (localConfig Γ b.1 c' v) (localConfig Γ b.1 c v) j)
    (fun v x => frameTensor vec v ν (localConfig Γ b.1 c' v) (localConfig Γ b.1 c v) x)
    (dartCoeff vec b c) (fun e => junctionMap (f e))
    (fun e x x' => scalarOf (vec (b.1 e) x (T.dartLabel Γ c (b.1 e)) ≫
      f e ▷ simpleObj T (T.dartLabel Γ c (b.1 e)) ≫
        adjointHom (vec (Γ.flip (b.1 e)) x' (T.dartLabel Γ c (b.1 e)))))
    (fun v j => rootTensor_eq_sum_frameTensor hΓ vec hvec ν K hK c' c v j) fun e x x' => ?_
  have ht : b.1 (Γ.edge (b.1 e)) = b.1 e := congrArg b.1 (b.2.1 e)
  have hh : b.1 (Γ.edge (Γ.flip (b.1 e))) ≠ Γ.flip (b.1 e) := by
    rw [Γ.edge_flip_apply, b.2.1 e]
    exact (Γ.flip_ne _).symm
  have he : b.1 (Γ.edge (Γ.flip (b.1 e))) = b.1 e := by rw [Γ.edge_flip_apply, b.2.1 e]
  simp only [dartCoeff, if_pos ht, if_neg hh]
  rw [ht, he]
  exact (sum_junctionMap_mul_junctionCoeff _ _ (f e)).symm

end LatticeConjectures
