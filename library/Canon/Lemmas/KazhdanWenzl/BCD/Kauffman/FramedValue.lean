/-
The morphisms that framed tangles without directions give.
-/
import Canon.Lemmas.BMW.TangleGenerated
import Canon.Lemmas.KazhdanWenzl.BCD.Kauffman.FramedMoves
import Canon.Lemmas.FurtherNotions.UndirectedTangle.KauffmanRelations
import Canon.Lemmas.FurtherNotions.UndirectedTangle.TensorRows

/-!
# The morphisms given by framed tangles

Let `V` be a self-dual object of a braided category in which a curl on the coevaluation is an
invertible scalar.  A framed tangle without directions gives a morphism between powers of `V`:
stacking gives composites, juxtaposition gives tensor products, a crossing gives the braiding or
its inverse, a minimum the coevaluation and a maximum the evaluation.

## Main definitions

* `TubaWenzl.framedValue`: the morphism that a framed tangle gives.

## Main results

* `TubaWenzl.framedValue_comp`, `TubaWenzl.framedValue_strands`, `TubaWenzl.framedValue_tensor`,
  `TubaWenzl.framedValue_crossing`, `TubaWenzl.framedValue_cup`, `TubaWenzl.framedValue_cap`: its
  values.
* `TubaWenzl.exists_algHom_framedValue`: the action of the Kauffman tangle algebra.
-/

open BraidRep (tensorPow)
open CategoryTheory MonoidalCategory Diagram
open FurtherNotions FurtherNotions.UndirectedTangle

noncomputable section

namespace TubaWenzl

universe w v u

variable {D : Type u} [Category.{v} D] [MonoidalCategory D] {V : D}

/-- The tensor product of two powers is a power. -/
def powTensor (V : D) (m n : ℕ) : tensorPow V m ⊗ tensorPow V n ≅ tensorPow V (m + n) :=
  powAppend V m n ≪≫ eqToIso (congrArg (tensorPow V) (Nat.add_comm n m))

variable [BraidedCategory D] (p : ExactPairing V V) {a b i m n m' n' : ℕ}

/-- The morphism that a framed tangle without directions gives: the value of a diagram of it. -/
def framedValue (x : UndirectedTangle m n) : tensorPow V m ⟶ tensorPow V n :=
  tangleValue p _ m n (exists_ofRows x).choose_spec.choose

variable {k : Type w} [Field k] [Preadditive D] [Linear k D] [MonoidalPreadditive D]
  [MonoidalLinear k D] {r : kˣ} {p}
  (hk : p.coevaluation' ≫ (β_ V V).hom = (r⁻¹ : k) • p.coevaluation')

include hk

/-- The value of a framed tangle is that of each of its diagrams. -/
theorem framedValue_ofRows {w : List (List Elementary)} (h : IsSliced w m n) :
    framedValue p (ofRows w h) = tangleValue p w m n h := by
  obtain ⟨h₁, h₂, e⟩ := sameFramed_of_ofRows_eq (exists_ofRows (ofRows w h)).choose_spec.choose_spec
  suffices H : ∀ D E, (Published3.UnorientedSlicedTangle.framedSetoid m n).r D E →
      tangleValue p D.1 m n D.2 = tangleValue p E.1 m n E.2 from H _ _ e
  intro D E e
  induction e with
  | rel D E h => exact tangleValue_eq_of_isFramedStep r.ne_zero hk h D.2 E.2
  | refl D => rfl
  | symm D E _ ih => exact ih.symm
  | trans D E F _ _ ih ih' => exact ih.trans ih'

/-- Stacked tangles give composites. -/
theorem framedValue_comp (x : UndirectedTangle i m) (y : UndirectedTangle m n) :
    framedValue p (comp x y) = framedValue p x ≫ framedValue p y := by
  obtain ⟨w, h, rfl⟩ := exists_ofRows x
  obtain ⟨w', h', rfl⟩ := exists_ofRows y
  rw [comp_ofRows, framedValue_ofRows hk, framedValue_ofRows hk, framedValue_ofRows hk]
  exact (IsWordValue.self _).unique ((IsWordValue.self h').append (.self h))

/-- Vertical strands give the identity. -/
theorem framedValue_strands (n : ℕ) : framedValue p (strands n) = 𝟙 (tensorPow V n) :=
  (congrArg (framedValue p) (ofRows_nil n).symm).trans (framedValue_ofRows hk _)

/-- Juxtaposed tangles give tensor products. -/
theorem framedValue_tensor (x : UndirectedTangle m n) (y : UndirectedTangle m' n') :
    framedValue p (tensor x y) = (powTensor V m m').inv ≫ (framedValue p x ⊗ₘ framedValue p y) ≫
      (powTensor V n n').hom := by
  obtain ⟨w, h, rfl⟩ := exists_ofRows x
  obtain ⟨w', h', rfl⟩ := exists_ofRows y
  obtain ⟨H, e⟩ := tensor_ofRows_ofRows h h'
  rw [e, framedValue_ofRows hk, framedValue_ofRows hk, framedValue_ofRows hk]
  have hl : Sliced.pad n 0 = (.replicate n .id ++ ·) := funext fun s => by simp [Sliced.pad]
  have hr : Sliced.pad 0 m' = (· ++ .replicate m' .id) := funext fun s => by simp [Sliced.pad]
  have h₁ := ((IsWordValue.self (p := p) h').left n).append ((IsWordValue.self h).right m')
  rw [← hl, ← hr, ← beside_comp, Category.id_comp, Category.comp_id] at h₁
  rw [h₁.tangleValue_eq (Nat.add_comm m m') (Nat.add_comm n' n) H]
  simp [powTensor, beside]

/-- The tangle `x` among other tangles gives a linear function of its morphism. -/
theorem exists_linearMap_plug {l i : ℕ} (y : UndirectedTangle m (l + (a + i)))
    (z : UndirectedTangle (l + (b + i)) n) :
    ∃ F : (tensorPow V a ⟶ tensorPow V b) →ₗ[k] (tensorPow V m ⟶ tensorPow V n),
      ∀ x, framedValue p (plug y z x) = F (framedValue p x) := by
  refine ⟨{ toFun x := framedValue p y ≫ ((powTensor V l (a + i)).inv ≫
                (𝟙 _ ⊗ₘ ((powTensor V a i).inv ≫ (x ⊗ₘ 𝟙 _) ≫ (powTensor V b i).hom)) ≫
                  (powTensor V l (b + i)).hom) ≫ framedValue p z
            map_add' x x' := by simp [MonoidalPreadditive.whiskerLeft_add,
              MonoidalPreadditive.add_whiskerRight]
            map_smul' c x := by simp [MonoidalLinear.whiskerLeft_smul,
              MonoidalLinear.smul_whiskerRight] }, fun x => ?_⟩
  rw [plug, framedValue_comp hk, framedValue_comp hk, framedValue_tensor hk,
    framedValue_tensor hk, framedValue_strands hk, framedValue_strands hk]
  rfl

/-- A crossing gives the braiding or its inverse. -/
theorem framedValue_crossing (pos : Bool) : framedValue p (crossing pos) =
    crossOn (bif pos then (β_ V V).hom else (β_ V V).inv) (𝟙_ D) := by
  rw [crossing_eq_ofRows, framedValue_ofRows hk]
  cases pos
  · exact (IsWordValue.self _).unique (.row (.crossNegRow 0))
  · exact (IsWordValue.self _).unique (.row (.crossPosRow 0))

/-- A minimum gives the coevaluation. -/
theorem framedValue_cup : framedValue p cup = cupOn p.coevaluation' (𝟙_ D) := by
  rw [cup_eq_ofRows, framedValue_ofRows hk]
  exact (IsWordValue.self _).unique (.row (.minRow 0))

/-- A maximum gives the evaluation. -/
theorem framedValue_cap : framedValue p cap = capOn p.evaluation' (𝟙_ D) := by
  rw [show cap = ofRows [[.max]] (by decide) from (ofRows_max true _).symm, framedValue_ofRows hk]
  exact (IsWordValue.self _).unique (.row (.maxRow 0))

variable {z d : k}
  (hz : (β_ V V).hom - (β_ V V).inv = z • (𝟙 (V ⊗ V) - p.evaluation' ≫ p.coevaluation'))
  (hd : p.coevaluation' ≫ p.evaluation' = d • 𝟙 (𝟙_ D))

include hz hd

omit hk hd in
/-- The skein relation of the braiding with more strands on the right. -/
theorem crossOn_hom_sub_inv (Y : D) : crossOn (β_ V V).hom Y - crossOn (β_ V V).inv Y =
    -z • (capOn p.evaluation' Y ≫ cupOn p.coevaluation' Y - 𝟙 _) := by
  have h := congrArg (fun x => (α_ V V Y).inv ≫ (tensorRight Y).map x ≫ (α_ V V Y).hom) hz
  simp only [Functor.map_sub, Functor.map_smul, Functor.map_comp,
    Preadditive.sub_comp, Preadditive.comp_sub, Linear.smul_comp, Linear.comp_smul] at h
  rw [neg_smul, ← smul_neg, neg_sub]
  simpa [crossOn, cupOn, capOn] using h

/-- **The Kauffman tangle algebra acts** on the powers of a self-dual object whose braiding
satisfies Kauffman's relations. -/
theorem exists_algHom_framedValue (n : ℕ) :
    ∃ Φ : FramedTangleAlgebra k r d (-z) n →ₐ[k] End (tensorPow V n),
      ∀ x, Φ (FramedTangleAlgebra.mk r d (-z) x) = framedValue p x := by
  let φ : UndirectedTangle n n →* End (tensorPow V n) :=
    { toFun := framedValue p
      map_one' := framedValue_strands hk n
      map_mul' x y := framedValue_comp hk y x }
  have hφ : ∀ x, MonoidAlgebra.lift k _ _ φ (MonoidAlgebra.of k (UndirectedTangle n n) x) =
      framedValue p x := fun x => MonoidAlgebra.lift_of _ _
  refine ⟨RingQuot.liftAlgHom k ⟨MonoidAlgebra.lift k _ _ φ, fun x y h => ?_⟩, fun x =>
    (RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).trans (hφ x)⟩
  obtain ⟨_, _, ⟨v, u, rfl, rfl⟩ | ⟨v, u, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨v, u, rfl, rfl⟩⟩ := h <;>
    obtain ⟨F, hF⟩ := exists_linearMap_plug hk v u <;>
    simp only [Units.smul_def, map_sub, map_smul, hφ, hF]
  · rw [← map_sub, ← map_sub, ← map_smul, framedValue_crossing hk, framedValue_crossing hk,
      framedValue_comp hk, framedValue_cap hk, framedValue_cup hk, framedValue_strands hk]
    exact congrArg F (crossOn_hom_sub_inv hz (𝟙_ D))
  · rw [← map_smul, framedValue_comp hk, framedValue_cup hk, framedValue_crossing hk]
    exact congrArg F ((cupOn_crossOn _ _ _).trans ((congrArg (cupOn · _) hk).trans
      ((cupOn_smul _ _ _).trans
      (congrArg (· • cupOn _ _) r.val_inv_eq_inv_val.symm))))
  · rw [← map_smul, framedValue_comp hk, framedValue_cup hk, framedValue_crossing hk]
    refine congrArg F ((cupOn_crossOn _ _ _).trans ((congrArg (cupOn · _) ?_).trans
      (cupOn_smul _ _ _)))
    exact (Iso.comp_inv_eq _).2 (by rw [Linear.smul_comp, hk, smul_smul]; simp)
  · rw [← map_smul, framedValue_comp hk, framedValue_cup hk, framedValue_cap hk,
      framedValue_strands hk]
    have h : cupOn p.coevaluation' (𝟙_ D) ≫ capOn p.evaluation' (𝟙_ D) = d • 𝟙 (𝟙_ D) := by
      have h := congrArg (fun x => (λ_ (𝟙_ D)).inv ≫ (tensorRight (𝟙_ D)).map x ≫ (λ_ _).hom) hd
      simpa [cupOn, capOn, MonoidalLinear.smul_whiskerRight] using h
    exact congrArg F h

end TubaWenzl
