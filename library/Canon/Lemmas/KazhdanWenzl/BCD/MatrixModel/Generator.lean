/-
The generating object of the model of a braiding datum and its tensor powers.
-/
import Canon.Lemmas.KazhdanWenzl.BCD.CategoryTower
import Canon.Lemmas.KazhdanWenzl.BCD.MatrixModel.Negligible
import Canon.Lemmas.TensorCat.QuotientExactPairing

/-!
# The generating object of the model

* `KazhdanWenzl.BraidDatum.modelPairing`: the degree one is its own dual in the model, by the cup
  and the cap.
* `KazhdanWenzl.BraidDatum.crossingData`: its braiding has the data `q`, `-q⁻¹`, `r⁻¹` with the
  loop value `d`.
* `KazhdanWenzl.BraidDatum.powHom`: the endomorphisms of the degree `n` act on its `n`-th tensor
  power; `powHom_padR`, `powHom_padL` and `partialTrace_powHom` give the images of an added
  strand, of an endomorphism of the last two strands and of the closure of the last strand.
-/

namespace KazhdanWenzl

open CategoryTheory MonoidalCategory WordArray SelfDual

universe u w

namespace BraidDatum

variable {k : Type u} [Field k] {P : TubaWenzl.Param k} {ι : Type w} [Fintype ι]
  [DecidableEq ι] (B : BraidDatum P ι)

/-- The cup as a morphism. -/
def cupHom : 𝟙_ B.system.Cat ⟶ B.obj 1 ⊗ B.obj 1 := WordSystem.homMk B.C B.C_mem_hom

/-- The cap as a morphism. -/
def capHom : B.obj 1 ⊗ B.obj 1 ⟶ 𝟙_ B.system.Cat := WordSystem.homMk B.D B.D_mem_hom

/-- The degree one is its own dual in the generated system. -/
@[implicit_reducible]
def genPairing : ExactPairing (B.obj 1) (B.obj 1) where
  coevaluation' := B.cupHom
  evaluation' := B.capHom
  coevaluation_evaluation' := WordSystem.hom_ext (by
    change comp 3 (padL 1 B.C) (comp 3 (one k ι 3) (padR 2 0 B.D 1)) =
      comp 1 (one k ι 1) (one k ι 1)
    rw [one_comp (n := 3) (padR_mem B.D_mem 1), B.snake₁, one_comp (WordArray.one_mem 1)])
  evaluation_coevaluation' := WordSystem.hom_ext (by
    change comp 3 (padR 0 2 B.C 1) (comp 3 (one k ι 3) (padL 1 B.D)) =
      comp 1 (one k ι 1) (one k ι 1)
    rw [one_comp (n := 3) (padL_mem 1 B.D_mem), B.snake₂, one_comp (WordArray.one_mem 1)])

/-- The braiding of the generator with itself is the crossing. -/
theorem braiding_gen_val : (β_ (B.obj 1) (B.obj 1)).hom.1 = B.X :=
  (B.block_one 1).trans B.strandBlock_one

/-- The generating object of the model. -/
abbrev gen : B.Model := B.toModel.obj (B.obj 1)

/-- The generating object of the model is its own dual. -/
@[implicit_reducible]
noncomputable def modelPairing : ExactPairing B.gen B.gen :=
  (B.negligible.exists_exactPairing_quotientFunctor_obj B.genPairing).choose

/-- The coevaluation of the generator is the cup. -/
theorem modelPairing_coev : B.modelPairing.coevaluation' = B.toModel.map B.cupHom :=
  (B.negligible.exists_exactPairing_quotientFunctor_obj B.genPairing).choose_spec.1

/-- The evaluation of the generator is the cap. -/
theorem modelPairing_ev : B.modelPairing.evaluation' = B.toModel.map B.capHom :=
  (B.negligible.exists_exactPairing_quotientFunctor_obj B.genPairing).choose_spec.2

attribute [local instance] modelPairing

/-- The braiding of the generating object has the data of the parameters. -/
theorem crossingData :
    CrossingData B.gen (P.q : k) (-(P.q : k)⁻¹) (P.r : k)⁻¹ P.d := by
  have hq : (P.q : k) ≠ 0 := P.q.ne_zero
  have hr : (P.r : k) ≠ 0 := P.r.ne_zero
  have hs := P.skein
  have hab : (P.q : k) * -(P.q : k)⁻¹ = -1 := by field_simp
  have hmap : ∀ {a b c : B.system.Cat} (f : a ⟶ b) (g : b ⟶ c) (t : k) (h : a ⟶ c),
      (f ≫ g).1 = t • h.1 → B.toModel.map f ≫ B.toModel.map g = t • B.toModel.map h :=
    fun f g t h e => by
      rw [← Functor.map_comp, ← Functor.map_smul]
      exact congrArg B.toModel.map (WordSystem.hom_ext e)
  refine ⟨inv_ne_zero hr, by rw [hab]; norm_num, ?_, ?_, ?_, ?_, ?_⟩
  · change B.modelPairing.coevaluation' ≫ B.modelPairing.evaluation' = _
    rw [modelPairing_coev, modelPairing_ev]
    exact hmap B.cupHom B.capHom P.d (𝟙 (𝟙_ B.system.Cat)) B.loop
  · rw [hab]
    linear_combination (P.r : k)⁻¹ * hs - inv_mul_cancel₀ hr + mul_inv_cancel₀ hq
  · change B.modelPairing.coevaluation' ≫ B.toModel.map (β_ (B.obj 1) (B.obj 1)).hom =
      _ • B.modelPairing.coevaluation'
    rw [modelPairing_coev]
    refine hmap B.cupHom _ _ B.cupHom ?_
    rw [WordSystem.comp_val, braiding_gen_val]
    exact B.twist_C
  · change B.toModel.map (β_ (B.obj 1) (B.obj 1)).hom ≫ B.modelPairing.evaluation' =
      _ • B.modelPairing.evaluation'
    rw [modelPairing_ev]
    refine hmap _ B.capHom _ B.capHom ?_
    rw [WordSystem.comp_val, braiding_gen_val]
    exact B.twist_D
  · set β := (β_ (B.obj 1) (B.obj 1)).hom with hβ
    have h : β ≫ β = ((P.q : k) + -(P.q : k)⁻¹) • β - (-1 : k) • 𝟙 (B.obj 1 ⊗ B.obj 1) +
        ((P.r : k)⁻¹ * -1 * ((P.q : k) + -(P.q : k)⁻¹)) • (B.capHom ≫ B.cupHom) := by
      refine WordSystem.hom_ext ?_
      simp only [hβ, WordSystem.add_val, WordSystem.sub_val, WordSystem.smul_val,
        WordSystem.comp_val, WordSystem.id_val, braiding_gen_val]
      change comp 2 B.X B.X = _ • B.X - (-1 : k) • one k ι 2 + _ • comp 0 B.D B.C
      rw [B.quad, TubaWenzl.Param.eta]
      module
    have h' := congrArg B.toModel.map h
    rw [Functor.map_add, Functor.map_sub, Functor.map_smul, Functor.map_smul, Functor.map_smul,
      Functor.map_comp, Functor.map_comp, ← modelPairing_coev, ← modelPairing_ev] at h'
    rw [hab]
    exact h'

/-- The degree `n` in the model is the `n`-th tensor power of the generating object. -/
def powIso : ∀ n, B.toModel.obj (B.obj n) ≅ lpow B.gen n
  | 0 => Iso.refl _
  | n + 1 => whiskerRightIso (powIso n) B.gen

/-- The endomorphisms of the degree `n` acting on the `n`-th tensor power of the generating
object. -/
def powHom (n : ℕ) (f : End (B.obj n)) : End (lpow B.gen n) :=
  (B.powIso n).inv ≫ B.toModel.map f ≫ (B.powIso n).hom

/-- The map to endomorphisms of a power sends one to one. -/
theorem powHom_one (n : ℕ) : B.powHom n 1 = 1 := by
  change (B.powIso n).inv ≫ B.toModel.map (𝟙 _) ≫ (B.powIso n).hom = 𝟙 _
  simp

/-- The map to endomorphisms of a power is multiplicative. -/
theorem powHom_mul (n : ℕ) (f g : End (B.obj n)) :
    B.powHom n (f * g) = B.powHom n f * B.powHom n g := by
  change (B.powIso n).inv ≫ B.toModel.map (g ≫ f) ≫ (B.powIso n).hom =
    ((B.powIso n).inv ≫ B.toModel.map g ≫ (B.powIso n).hom) ≫
      (B.powIso n).inv ≫ B.toModel.map f ≫ (B.powIso n).hom
  simp

/-- The endomorphisms of the degree `n` acting on the `n`-th tensor power, as an algebra map. -/
def powAlgHom (n : ℕ) : End (B.obj n) →ₐ[k] End (lpow B.gen n) :=
  AlgHom.ofLinearMap
    { toFun := B.powHom n
      map_add' := fun f g => by
        change (B.powIso n).inv ≫ B.toModel.map ((f : B.obj n ⟶ B.obj n) + g) ≫
            (B.powIso n).hom = _
        rw [Functor.map_add, Preadditive.add_comp, Preadditive.comp_add]
        rfl
      map_smul' := fun c f => by
        change (B.powIso n).inv ≫ B.toModel.map (c • (f : B.obj n ⟶ B.obj n)) ≫
            (B.powIso n).hom = c • B.powHom n f
        rw [Functor.map_smul, Linear.smul_comp, Linear.comp_smul]
        rfl }
    (B.powHom_one n) (B.powHom_mul n)

/-- The algebra map to endomorphisms of a power is that map. -/
theorem powAlgHom_apply (n : ℕ) (f : End (B.obj n)) : B.powAlgHom n f = B.powHom n f := rfl

/-- The map to endomorphisms of a power is surjective. -/
theorem powHom_surjective (n : ℕ) : Function.Surjective (B.powHom n) := fun f => by
  obtain ⟨g, hg⟩ := B.negligible.quotientFunctor_map_surjective _ _
    ((B.powIso n).hom ≫ f ≫ (B.powIso n).inv)
  refine ⟨g, ?_⟩
  rw [powHom, hg]
  simp

/-- An added strand. -/
theorem powHom_padR (n : ℕ) (f : End (B.obj n)) {g : End (B.obj (n + 1))}
    (h : g.1 = padR n n f.1 1) :
    B.powHom (n + 1) g = B.powHom n f ▷ B.gen := by
  have e : g = (f : B.obj n ⟶ B.obj n) ▷ B.obj 1 := WordSystem.hom_ext h
  subst e
  simp only [powHom, powIso, whiskerRightIso_inv, whiskerRightIso_hom, comp_whiskerRight]
  rfl

/-- An endomorphism of two strands on the last two strands. -/
theorem powHom_padL (n : ℕ) (e : B.obj 1 ⊗ B.obj 1 ⟶ B.obj 1 ⊗ B.obj 1)
    {g : End (B.obj (n + 2))} (h : g.1 = padL n e.1) :
    B.powHom (n + 2) g = lastTwo (B.toModel.map e) (lpow B.gen n) := by
  have hg : g = lastTwo e (B.obj n) := WordSystem.hom_ext (by
    simp only [lastTwo, WordSystem.comp_val, WordSystem.associator_hom_val,
      WordSystem.associator_inv_val, WordSystem.whiskerLeft_val, WordSystem.tensorObj_as]
    change g.1 = comp (n + 2) (one k ι (n + 2)) (comp (n + 2) (padL n e.1) (one k ι (n + 2)))
    have he : padL n e.1 ∈ space k ι (n + 2) (n + 2) := padL_mem n (WordSystem.val_mem_space e)
    rw [comp_one he, one_comp he]
    exact h)
  subst hg
  have hn := lastTwo_comm (B.toModel.map e) (B.powIso n).hom
  have hm : B.toModel.map (lastTwo e (B.obj n)) =
      lastTwo (B.toModel.map e) (B.toModel.obj (B.obj n)) := by
    simp only [lastTwo, Functor.map_comp]
    rfl
  refine (congrArg (fun t => (B.powIso (n + 2)).inv ≫ t ≫ (B.powIso (n + 2)).hom) hm).trans ?_
  change ((B.powIso n).inv ▷ B.gen) ▷ B.gen ≫ lastTwo (B.toModel.map e)
      (B.toModel.obj (B.obj n)) ≫ ((B.powIso n).hom ▷ B.gen) ▷ B.gen = _
  have hid : ((B.powIso n).inv ▷ B.gen) ▷ B.gen ≫ ((B.powIso n).hom ▷ B.gen) ▷ B.gen = 𝟙 _ := by
    rw [← comp_whiskerRight, ← comp_whiskerRight, Iso.inv_hom_id, id_whiskerRight, id_whiskerRight]
  exact (congrArg (((B.powIso n).inv ▷ B.gen) ▷ B.gen ≫ ·) hn.symm).trans
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hid).trans (Category.id_comp _)))

/-- The closure of the last strand. -/
theorem partialTrace_powHom (n : ℕ) (f : End (B.obj (n + 1))) :
    partialTrace k (η_ B.gen B.gen) (ε_ B.gen B.gen) (lpow B.gen n) (B.powHom (n + 1) f) =
      B.powHom n (WordSystem.homMk (B.close n n f.1) (B.close_mem_hom f.2)) := by
  set Y := B.toModel.obj (B.obj n)
  set φ := B.powIso n
  have hconj : ∀ g : Y ⊗ B.gen ⟶ Y ⊗ B.gen,
      partialTrace k (η_ B.gen B.gen) (ε_ B.gen B.gen) (lpow B.gen n)
          (φ.inv ▷ B.gen ≫ g ≫ φ.hom ▷ B.gen) =
        φ.inv ≫ partialTrace k (η_ B.gen B.gen) (ε_ B.gen B.gen) Y g ≫ φ.hom := fun g => by
    simp only [partialTrace_apply, comp_whiskerRight, Category.assoc]
    rw [← associator_inv_naturality_left_assoc, associator_naturality_left_assoc,
      whisker_exchange_assoc φ.inv, ← whisker_exchange_assoc φ.hom, rightUnitor_naturality,
      ← rightUnitor_inv_naturality_assoc]
  simp only [powHom, powIso, whiskerRightIso_inv, whiskerRightIso_hom]
  refine (hconj (B.toModel.map f)).trans ?_
  refine congrArg (fun t => φ.inv ≫ t ≫ φ.hom) ?_
  change B.toModel.map (ρ_ (B.obj n)).inv ≫ Y ◁ B.modelPairing.coevaluation' ≫
    B.toModel.map (α_ (B.obj n) (B.obj 1) (B.obj 1)).inv ≫
      B.toModel.map ((f : B.obj n ⊗ B.obj 1 ⟶ B.obj n ⊗ B.obj 1) ▷ B.obj 1) ≫
        B.toModel.map (α_ (B.obj n) (B.obj 1) (B.obj 1)).hom ≫
          Y ◁ B.modelPairing.evaluation' ≫ B.toModel.map (ρ_ (B.obj n)).hom = _
  rw [modelPairing_coev, modelPairing_ev]
  have h : B.toModel.map ((ρ_ (B.obj n)).inv ≫ B.obj n ◁ B.cupHom ≫
      (α_ (B.obj n) (B.obj 1) (B.obj 1)).inv ≫
        (f : B.obj n ⊗ B.obj 1 ⟶ B.obj n ⊗ B.obj 1) ▷ B.obj 1 ≫
          (α_ (B.obj n) (B.obj 1) (B.obj 1)).hom ≫ B.obj n ◁ B.capHom ≫ (ρ_ (B.obj n)).hom) =
      B.toModel.map (WordSystem.homMk (B.close n n f.1) (B.close_mem_hom f.2)) := by
    refine congrArg B.toModel.map (WordSystem.hom_ext ?_)
    change comp n (one k ι n) (comp (n + 2) (padL n B.C) (comp (n + 2) (one k ι (n + 2))
      (comp (n + 2) (padR (n + 1) (n + 1) f.1 1) (comp (n + 2) (one k ι (n + 2))
        (comp n (padL n B.D) (one k ι n)))))) = B.close n n f.1
    have hD : padL n B.D ∈ space k ι (n + 2) n := padL_mem n B.D_mem
    have hF : padR (n + 1) (n + 1) f.1 1 ∈ space k ι (n + 2) (n + 2) :=
      padR_mem (B.system.hom_le _ _ f.2) 1
    rw [comp_one hD, one_comp hD, one_comp (comp_mem hF hD), ← B.close_apply,
      one_comp (B.close_mem (B.system.hom_le _ _ f.2))]
  simp only [Functor.map_comp] at h
  exact h

end BraidDatum

end KazhdanWenzl
