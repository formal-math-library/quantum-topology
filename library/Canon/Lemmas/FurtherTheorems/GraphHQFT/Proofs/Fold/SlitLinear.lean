/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Matrix.GraphWeight

/-!
# The weight of the sheets is linear in the maps of a slit

The slit of an uncut arc has a map from the colour of the arc and one to it.  Each of them occurs at
one coupon, so the weight of the sheets is linear in both.

## Main results

* `FurtherTheorems.GraphHQFT.isLinearMap_rowMap_update`: the morphism of a row is linear in the
  morphism at one colour.
* `FurtherTheorems.GraphHQFT.isLinearMap_couponWeight`: the number of a morphism between slits.
* `FurtherTheorems.GraphHQFT.ColouredCutGraph.isLinearMap_slitWeight`: the weight of the sheets.
-/

open Set CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat DefectTQFT
open DefectTQFT.TetraSystem
open FieldTheoryResults.SurgeryHQFT FieldTheoryResults.CouponRows FieldTheoryResults.CutExterior FurtherProofs.HQFTComparison
open HQFT HQFT.StateSum TensorCat.Grading TensorCat.Grading.GCentre DefectTQFT.SurgeryHQFT
open CenterInduction CategoryTheory.Semisimple

universe w w' v' v u

noncomputable section

namespace FurtherTheorems.GraphHQFT

section Rows

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] (Z : BraidedGCrossed k G C) {ι : Type}
  [DecidableEq ι] {V V' : ι → C} {a : ι} (φ : ∀ c, V c ⟶ V' c)

theorem rowMap_update_of_notMem (f : V a ⟶ V' a) {r : List (G × ι)} (h : a ∉ r.map Prod.snd) :
    rowMap Z r (fun _ => Function.update φ a f) = rowMap Z r fun _ => φ :=
  rowMap_congr Z r fun p hp => Function.update_of_ne
    (fun e => h (List.mem_map.2 ⟨r[p], List.getElem_mem hp, e⟩)) _ _

/-- The morphism of a row is linear in the morphism at a colour that occurs once. -/
theorem isLinearMap_rowMap_update [MonoidalPreadditive C] [MonoidalLinear k C] :
    ∀ {r : List (G × ι)}, (r.map Prod.snd).Nodup → a ∈ r.map Prod.snd →
      IsLinearMap k fun f => rowMap Z r fun _ => Function.update φ a f
  | [], _, h => absurd h (by simp)
  | y :: r, hr, h => by
    have left : ∀ {A B A' B' : C} (c : k) (f : A ⟶ B) (g : A' ⟶ B'),
        (c • f) ⊗ₘ g = c • (f ⊗ₘ g) := by simp [MonoidalCategory.tensorHom_def, Linear.smul_comp]
    have right : ∀ {A B A' B' : C} (c : k) (f : A ⟶ B) (g : A' ⟶ B'),
        f ⊗ₘ (c • g) = c • (f ⊗ₘ g) := by simp [MonoidalCategory.tensorHom_def, Linear.comp_smul]
    rw [List.map_cons, List.nodup_cons] at hr
    by_cases e : a = y.2
    · subst e
      simp only [rowMap, Function.update_self, rowMap_update_of_notMem Z φ _ hr.1]
      exact ⟨fun f f' => (congrArg (· ⊗ₘ _) (Z.map_add _ _ _)).trans
          (MonoidalPreadditive.add_tensor _ _ _),
        fun c f => (congrArg (· ⊗ₘ _) (Z.map_smul _ _ _)).trans (left _ _ _)⟩
    · have ih := isLinearMap_rowMap_update hr.2 (List.mem_of_ne_of_mem e h)
      simp only [rowMap, Function.update_of_ne (Ne.symm e)]
      exact ⟨fun f f' => (congrArg (_ ⊗ₘ ·) (ih.map_add _ _)).trans
          (MonoidalPreadditive.tensor_add _ _ _),
        fun c f => (congrArg (_ ⊗ₘ ·) (ih.map_smul _ _)).trans (right _ _ _)⟩

end Rows

/-- A product with one linear factor. -/
theorem isLinearMap_prod {k M σ : Type*} [CommSemiring k] [AddCommMonoid M] [Module k M]
    [Fintype σ] {w : σ → M → k} {c₀ : σ} (h₀ : IsLinearMap k (w c₀))
    (h : ∀ c ≠ c₀, ∀ x y, w c x = w c y) : IsLinearMap k fun x => ∏ c, w c x := by
  classical
  have e : (fun x => ∏ c, w c x) = fun x => w c₀ x * ∏ c ∈ Finset.univ.erase c₀, w c 0 :=
    funext fun x => by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ c₀)]
      exact congrArg _ (Finset.prod_congr rfl fun c hc => h c (Finset.ne_of_mem_erase hc) _ _)
  rw [e]
  exact ⟨fun x y => by rw [h₀.map_add, add_mul], fun c x => by
    rw [h₀.map_smul, smul_eq_mul, smul_eq_mul, mul_assoc]⟩

section Weight

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RightRigidCategory C] [PivotalCategoryB C] [IsAdditiveSpherical k C] {γ : Grading G C}
  {R : Reps k γ} [∀ (g : G) (V : C), HasBiproduct (summand (R.S g) (duals (R.S g)) V)]
  (hγ : γ.IsGFusion k) [IsIdempotentComplete C]
  (cr : ∀ (g : G) (A : γ.GCentre), Crossing γ g A) {ι : Type} {hi lo : ι → R.Label}
  {r r' : List (G × ι)}

attribute [local instance] PivotalCategoryB.leftDualPairing summandPairing

/-- The mate of a morphism of rows is linear in it. -/
theorem isLinearMap_rowMate (E : Finset G) (hi lo : ι → R.FinLabel E) :
    IsLinearMap k (rowMate hγ R cr E hi lo r r') := by
  let _ := finRowPairing hγ R cr E hi lo (r.map (moveLabel 1))
  let _ := finRowPairing hγ R cr E hi lo (r'.map (moveLabel 1))
  refine ⟨fun f g => Eq.trans ?_ (rightMate_add _ _), fun c f => Eq.trans ?_ (rightMate_smul _ _)⟩
  · rw [rowMate, (Crossing.structure' hγ.anchor cr).map_add, Preadditive.add_comp,
      Preadditive.comp_add]
    rfl
  · rw [rowMate, (Crossing.structure' hγ.anchor cr).map_smul, Linear.smul_comp, Linear.comp_smul]
    rfl

/-- **The number that a morphism between slits gives is linear in it.** -/
theorem isLinearMap_pairingIn {E : Finset G} (hE : ∀ a, (hi a).1 ∈ E ∧ (lo a).1 ∈ E)
    (v t : R.FinLabel E) (l l' : List (Cell (R.FinLabel E) ℕ)) :
    IsLinearMap k fun f : rowObj (Crossing.structure' hγ.anchor cr) (slit hi lo) r ⟶
      rowObj (Crossing.structure' hγ.anchor cr) (slit hi lo) r' =>
        pairingIn hγ cr f hE v t l l' := by
  classical
  have h := isLinearMap_rowMate hγ cr (r := r) (r' := r') E (fun a => labelIn (hi a) (hE a).1)
    fun a => labelIn (lo a) (hE a).2
  refine ⟨fun f g => (congrArg (fun M => segPairing _ _ _ _ _ _ _ _ _ _ _ _ (fun _ => M) 0 _ _ _ _)
    (h.map_add f g)).trans ?_, fun c f => (congrArg (fun M => segPairing _ _ _ _ _ _ _ _ _ _ _ _
      (fun _ => M) 0 _ _ _ _) (h.map_smul c f)).trans ?_⟩ <;>
  · simp only [pairingIn, segPairing, segWeight, slotsHom]
    simp

variable [Finite ι]

/-- **The number that a morphism between slits gives is linear in it.** -/
theorem isLinearMap_couponWeight (v t : R.Label) (l l' : List (Cell R.Label ℕ)) :
    IsLinearMap k fun f : rowObj (Crossing.structure' hγ.anchor cr) (slit hi lo) r ⟶
      rowObj (Crossing.structure' hγ.anchor cr) (slit hi lo) r' =>
        couponWeight hγ cr f v t l l' :=
  isLinearMap_pairingIn hγ cr (slit_mem_weightDegrees hi lo r v t) _ _ _ _

variable {V : ι → γ.GCentre} (f : rowObj (Crossing.structure' hγ.anchor cr) V r ⟶
    rowObj (Crossing.structure' hγ.anchor cr) V r') {n : ℕ} (hn : 0 < n)
  (χ : Bool → couponPage n → R.Label) (s : Bool → couponPage n → ℕ)

/-- **The weight of a coupon is linear in the morphism between slits.** -/
theorem exists_pageWeight_eq (hi lo : ι → R.Label) :
    ∃ L : (rowObj (Crossing.structure' hγ.anchor cr) (slit hi lo) r ⟶
        rowObj (Crossing.structure' hγ.anchor cr) (slit hi lo) r') →ₗ[k] k,
      ∀ (p : ∀ a, V a ⟶ slit hi lo a) (q : ∀ a, slit hi lo a ⟶ V a),
        pageWeight hγ cr (fun a => ⟨hi a, lo a, p a, q a⟩) f hn χ s =
          L (rowMap _ r (fun _ => q) ≫ f ≫ rowMap _ r' fun _ => p) :=
  ⟨((pageCells hn (χ false) (s false)).map fun y => R.weight y.cut).prod⁻¹ •
    (isLinearMap_couponWeight hγ cr _ _ _ _).mk', fun _ _ => mul_comm _ _⟩

end Weight

namespace ColouredCutGraph

attribute [local instance] PivotalCategoryB.leftDualPairing summandPairing

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RightRigidCategory C] [PivotalCategoryB C] [IsAdditiveSpherical k C] {γ : Grading G C}
  {hγ : γ.IsGFusion k} {R : Reps k γ} [IsIdempotentComplete C]
  [∀ (g : G) (V : C), HasBiproduct (summand (R.S g) (duals (R.S g)) V)]
  {cr : ∀ (g : G) (A : γ.GCentre), Crossing γ g A} {φ : FundamentalGroup.Concat X x ≃* G}
  (P : ColouredCutGraph (Crossing.structure' hγ.anchor cr) φ)

open scoped Classical in
/-- The weight of the sheets is linear in the maps of the slit of an uncut arc, with the same
labels. -/
theorem isLinearMap_slitWeight_aux (hP : P.graph.cut = ∅)
    (m : ∀ r, SlitMap R (P.colouring.colour r)) (χ : P.space.W → R.Label)
    (s : P.space.W → ℕ) (u : P.graph.Strand) :
    (∀ q, IsLinearMap k fun p => P.slitWeight
      (Function.update m u ⟨(m u).hi, (m u).lo, p, q⟩) χ s) ∧
    ∀ p, IsLinearMap k fun q => P.slitWeight
      (Function.update m u ⟨(m u).hi, (m u).lo, p, q⟩) χ s := by
  have hstrand : ∀ {a e v}, P.graph.strand a e = v ↔ a = v.1.1 := fun {a e v} => by
    rw [CutGraph.strand, dif_neg (by simp [hP])]
    refine ⟨fun h => h ▸ rfl, fun h => Subtype.ext (Prod.ext h ?_)⟩
    exact (Bool.eq_false_iff.2 fun h' => by simpa [hP] using v.2 h').symm
  have hinj : ∀ {a a' e}, P.graph.strand a e = P.graph.strand a' e → a = a' := fun h =>
    (hstrand.1 h).trans (hstrand.1 rfl).symm
  have hupd : ∀ p q, Function.update m u ⟨(m u).hi, (m u).lo, p, q⟩ = fun a => ⟨(m a).hi, (m a).lo,
      Function.update (fun a => (m a).p) u p a, Function.update (fun a => (m a).q) u q a⟩ :=
    fun p q => funext fun a => by
      by_cases h : a = u
      · subst h
        simp
      · simp [h]
  choose L hL using fun c => exists_pageWeight_eq hγ cr (P.colouring.hom c) (P.graph.size_pos c)
    (fun b => χ ∘ P.graph.sheet c b) (fun b => s ∘ P.graph.sheet c b) (fun a => (m a).hi)
    fun a => (m a).lo
  have key : ∀ p q, P.slitWeight (Function.update m u ⟨(m u).hi, (m u).lo, p, q⟩) χ s =
      (∏ r, P.strandWeight m χ r) * ∏ c, L c
        (rowMap _ _ (fun _ => Function.update (fun a => (m a).q) u q) ≫ P.colouring.hom c ≫
          rowMap _ _ fun _ => Function.update (fun a => (m a).p) u p) := fun p q => by
    rw [hupd, slitWeight]
    exact congrArg _ (Finset.prod_congr rfl fun c _ => hL c _ _)
  have hmul : ∀ {M : Type _} [AddCommGroup M] [Module k M] (b : k) {w : M → k}, IsLinearMap k w →
      IsLinearMap k fun x => b * w x := fun b w h => (b • h.mk').isLinear
  have hin : ∀ c, ((P.colouring.inputs c).map Prod.snd).Nodup ∧
      (u ∈ (P.colouring.inputs c).map Prod.snd ↔ c = u.1.1.1) := fun c => by
    rw [CutGraph.Colouring.inputs, List.map_ofFn, List.nodup_ofFn, List.mem_ofFn]
    refine ⟨fun i j h => eq_of_heq (Sigma.mk.inj (hinj h)).2, ?_, ?_⟩
    · rintro ⟨i, hi⟩
      exact congrArg Sigma.fst (hstrand.1 hi)
    · rintro rfl
      exact ⟨_, hstrand.2 rfl⟩
  have hout : ∀ c, ((P.colouring.outputs c).map Prod.snd).Nodup ∧
      (u ∈ (P.colouring.outputs c).map Prod.snd ↔ c = (P.graph.perm u.1.1).1) := fun c => by
    rw [CutGraph.Colouring.outputs, List.map_ofFn, List.nodup_ofFn, List.mem_ofFn]
    refine ⟨fun i j h => eq_of_heq
      (Sigma.mk.inj (P.graph.perm.symm.injective (hinj h))).2, ?_, ?_⟩
    · rintro ⟨j, hj⟩
      exact congrArg Sigma.fst (P.graph.perm.symm_apply_eq.1 (hstrand.1 hj))
    · rintro rfl
      exact ⟨_, hstrand.2 (P.graph.perm.symm_apply_apply _)⟩
  simp only [key]
  refine ⟨fun q => hmul _ (isLinearMap_prod (c₀ := (P.graph.perm u.1.1).1) ?_ fun c hc x y => ?_),
    fun p => hmul _ (isLinearMap_prod (c₀ := u.1.1.1) ?_ fun c hc x y => ?_)⟩
  · have h := isLinearMap_rowMap_update (Crossing.structure' hγ.anchor cr)
      (fun a => (m a).p) (hout _).1 ((hout _).2.2 rfl)
    exact ((L _).comp ((Linear.leftComp k _ _).comp ((Linear.leftComp k _ _).comp h.mk'))).isLinear
  · have h := fun x => rowMap_update_of_notMem (Crossing.structure' hγ.anchor cr) (fun a => (m a).p)
      x (mt (hout c).2.1 hc)
    exact congrArg (fun f => L c (_ ≫ _ ≫ f)) ((h x).trans (h y).symm)
  · have h := isLinearMap_rowMap_update (Crossing.structure' hγ.anchor cr)
      (fun a => (m a).q) (hin _).1 ((hin _).2.2 rfl)
    exact ((L _).comp ((Linear.rightComp k _ _).comp h.mk')).isLinear
  · have h := fun x => rowMap_update_of_notMem (Crossing.structure' hγ.anchor cr) (fun a => (m a).q)
      x (mt (hin c).2.1 hc)
    exact congrArg (fun f => L c (f ≫ _)) ((h x).trans (h y).symm)

open scoped Classical in
/-- **The weight of the sheets is linear in the maps of the slit of an uncut arc.** -/
theorem isLinearMap_slitWeight (hP : P.graph.cut = ∅)
    (m : ∀ r, SlitMap R (P.colouring.colour r)) (χ : P.space.W → R.Label)
    (s : P.space.W → ℕ) (u : P.graph.Strand) (hi lo : R.Label) :
    (∀ q, IsLinearMap k fun p => P.slitWeight (Function.update m u ⟨hi, lo, p, q⟩) χ s) ∧
      ∀ p, IsLinearMap k fun q => P.slitWeight (Function.update m u ⟨hi, lo, p, q⟩) χ s := by
  have h : ∀ (m : ∀ r, SlitMap R (P.colouring.colour r)) (z : SlitMap R (P.colouring.colour u)),
      m u = z →
      (∀ q, IsLinearMap k fun p => P.slitWeight (Function.update m u ⟨z.hi, z.lo, p, q⟩) χ s) ∧
        ∀ p, IsLinearMap k fun q => P.slitWeight
          (Function.update m u ⟨z.hi, z.lo, p, q⟩) χ s := by
    rintro m _ rfl
    exact P.isLinearMap_slitWeight_aux hP m χ s u
  simpa only [Function.update_idem] using
    h (Function.update m u ⟨hi, lo, 0, 0⟩) _ (Function.update_self ..)

end ColouredCutGraph

end FurtherTheorems.GraphHQFT
end
