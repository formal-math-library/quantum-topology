/-
Maps of the pieces of glued webs.
-/
import Canon.Lemmas.FoamCategories.Comparison.GluedTotal

/-!
# Maps of the pieces of glued webs

Maps of the factorizations of the pieces, linear over their boundaries, give a map of the
factorizations of the glued webs by their product.  If they are morphisms it is one, and if
moreover they do not lower sizes it lifts every map of the modules that agrees with the products
of their values at the empty sets.  With the ends at zero it is the product of the expanded maps.

## Main definitions

* `FoamCat.IsGluing.glueMap`: the product of maps of the pieces.

## Main results

* `FoamCat.IsGluing.glueMap_tensor`: it takes products to products.
* `FoamCat.IsGluing.exists_isLift_glueMap`: it lifts the map of the modules.
* `FoamCat.IsGluing.reduce_glueMap`: the ends at zero.
* `FoamCat.IsGluing.homologyEquiv_homologyMap`: the map of homology through the equivalences with
  the homology of the factors.
-/

open MvPolynomial

noncomputable section

namespace FoamCat

namespace IsGluing

variable {E I : Type} {colE : E → ℕ} {colI : I → ℕ} {m : ℕ} {B : Fin m → Type}
  {col : ∀ i, B i → ℕ} {W W' : ∀ i, MarkedWeb (B i) (col i)} {φ : ∀ i, B i → E ⊕ I}
  (h : IsGluing colE colI W φ) (h' : IsGluing colE colI W' φ) [Fintype I] {k : Type} [CommRing k]
  (f : ∀ i, (W i).Space k →ₗ[k] (W' i).Space k)

/-- The map of the glued webs given by maps of the pieces. -/
def glueMap : h.web.Space k →ₗ[k] h'.web.Space k :=
  Finsupp.lsum k (fun g : Gens W =>
      (LinearMap.toSpanSingleton (MvPolynomial h'.web.Var k) (h'.web.Space k)
        (h'.tensor k fun i => f i (ColouredKR.basisElement k (W i) (g i)))).restrictScalars k ∘ₗ
        (h'.markHom k).toLinearMap) ∘ₗ
    (h.glue k).symm.toLinearMap

/-- The map on a member of the basis with a coefficient. -/
theorem glueMap_glue_single (g : Gens W) (p : MvPolynomial (Σ p, Fin (Sum.elim colE colI p)) k) :
    h.glueMap h' f (h.glue k (Finsupp.single g p)) =
      h'.markHom k p • h'.tensor k fun i => f i (ColouredKR.basisElement k (W i) (g i)) := by
  simp [glueMap]

/-- The map is linear over the ring of the marks. -/
theorem glueMap_markHom_smul (q : MvPolynomial (Σ p, Fin (Sum.elim colE colI p)) k)
    (x : h.web.Space k) :
    h.glueMap h' f (h.markHom k q • x) = h'.markHom k q • h.glueMap h' f x := by
  obtain ⟨z, rfl⟩ := (h.glue k).surjective x
  rw [← h.glue_smul]
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add y z hy hz => simp only [smul_add, map_add, hy, hz]
  | single g p =>
    rw [Finsupp.smul_single, glueMap_glue_single, glueMap_glue_single, smul_eq_mul, map_mul,
      mul_smul]

/-- The map is linear over the ring of the ends. -/
theorem isBoundaryLinear_glueMap : MarkedWeb.IsBoundaryLinear (h.glueMap h' f) := fun p x => by
  rw [h.boundaryInclusion_web, h'.boundaryInclusion_web]
  exact h.glueMap_markHom_smul h' f _ x

variable {f}

/-- **Products go to products.** -/
theorem glueMap_tensor (hf : ∀ i, MarkedWeb.IsBoundaryLinear (f i)) (y : ∀ i, (W i).Space k) :
    h.glueMap h' f (h.tensor k y) = h'.tensor k fun i => f i (y i) := by
  classical
  suffices H : ∀ (s : Finset (Fin m)) (y : ∀ i, (W i).Space k),
      (∀ i ∉ s, ∃ g, y i = ColouredKR.basisElement k (W i) g) →
        h.glueMap h' f (h.tensor k y) = h'.tensor k fun i => f i (y i) from
    H Finset.univ y fun i hi => absurd (Finset.mem_univ i) hi
  intro s
  induction s using Finset.induction with
  | empty =>
    intro y hy
    choose g hg using fun i => hy i (Finset.notMem_empty i)
    obtain rfl : y = fun i => ColouredKR.basisElement k (W i) (g i) := funext hg
    have e := h.glueMap_glue_single h' f g 1
    rwa [h.glue_single, map_one, one_smul, map_one, one_smul] at e
  | insert i s _ ih =>
    intro y hy
    suffices ∀ z, h.glueMap h' f (h.tensor k (Function.update y i z)) =
        h'.tensor k fun l => f l (Function.update y i z l) by
      simpa using this (y i)
    intro z
    simp only [Function.apply_update (fun l => f l)]
    induction z using ColouredKR.boundary_induction with
    | zero => simp [MultilinearMap.map_update_zero]
    | add a b ha hb =>
      rw [MultilinearMap.map_update_add, map_add, map_add, MultilinearMap.map_update_add, ha, hb]
    | basis νb c g =>
      rw [hf i, tensor_update_smul, tensor_update_smul, h.pieceHom_boundaryInclusion,
        h'.pieceHom_boundaryInclusion, glueMap_markHom_smul, ih]
      · simp only [Function.apply_update (fun l => f l)]
      · intro l hl
        rcases eq_or_ne l i with rfl | hli
        · exact ⟨g, Function.update_self ..⟩
        · rw [Function.update_of_ne hli]
          exact hy l fun hl' => (Finset.mem_insert.1 hl').elim hli hl

variable {N : ℕ} {e : Fin m → ℤ}

/-- Maps of degrees `e i` give a map of their sum. -/
theorem isHomogeneous_glueMap (hf : ∀ i, MarkedWeb.IsHomogeneous N (f i) 0 (e i)) :
    MarkedWeb.IsHomogeneous N (h.glueMap h' f) 0 (∑ i, e i) := by
  intro ε j x hx
  obtain ⟨z, rfl⟩ := (h.glue k).surjective x
  have hz := h.glue_symm_mem_totalPiece hx
  rw [LinearEquiv.symm_apply_apply] at hz
  rw [← z.sum_single, Finsupp.sum, map_sum, map_sum]
  refine Submodule.sum_mem _ fun g hg => ?_
  rw [glueMap_glue_single]
  have hε : ∑ l, ((g l).1.card : ZMod 2) = ε :=
    (not_not.1 fun hne => Finsupp.mem_support_iff.1 hg ((hz g).1 hne)).1
  have h₁ := MarkedWeb.isHomogeneous_smul (W := h'.web) (N := N)
    (h'.isWeightedHomogeneous_markHom k (hz g).2) _ _ _
    (h'.tensor_mem_piece N fun l => hf l _ _ _ (ColouredKR.basisElement_mem_piece N (g l)))
  convert h₁ using 2
  · simp only [add_zero, hε]
  · rw [Finset.sum_add_distrib,
      show (fun l => (h.pieceFactors k N l).qDegree (g l)) =
        fun l => ColouredKR.basisDegree (W l) N (g l) from rfl]
    ring
  · rfl

/-- **The product of morphisms commutes with the differentials.** -/
theorem glueMap_differential (hf : ∀ i, MarkedWeb.IsMorphism N (f i) (e i))
    (x : h.web.Space k) :
    h.glueMap h' f (h.web.differential k N x) = h'.web.differential k N (h.glueMap h' f x) := by
  obtain ⟨z, rfl⟩ := (h.glue k).surjective x
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add y z hy hz => simp only [map_add, hy, hz]
  | single g p =>
    have hpar : ∀ (l : Fin m) (S : Finset (Fin (W' l).numRows)),
        f l (ColouredKR.basisElement k (W l) (g l)) S ≠ 0 →
          (S.card : ZMod 2) = ((g l).1.card : ℕ) := fun l S hS => by
      by_contra hne
      refine hS (((hf l).2.1 _ _ _ (ColouredKR.basisElement_mem_piece N (g l)) S).1 ?_)
      simpa using hne
    rw [glueMap_glue_single, glue_single, (h.web.differential k N).map_smul,
      (h'.web.differential k N).map_smul, glueMap_markHom_smul,
      h.differential_tensor N _ (fun l => (g l).1.card) fun l S hS => ?_,
      h'.differential_tensor N _ (fun l => (g l).1.card) hpar, map_sum]
    · refine congrArg (_ • ·) (Finset.sum_congr rfl fun l _ => ?_)
      rw [show ((-1 : MvPolynomial h.web.Var k) ^ ∑ i ∈ Finset.univ.filter (· < l), (g i).1.card) =
          h.markHom k ((-1) ^ ∑ i ∈ Finset.univ.filter (· < l), (g i).1.card) by
            rw [map_pow, map_neg, map_one],
        glueMap_markHom_smul, h.glueMap_tensor h' (fun i => (hf i).1)]
      congr 1
      · rw [map_pow, map_neg, map_one]
      · simp only [Function.apply_update (fun i => f i)]
        exact congrArg (h'.tensor k) (congrArg (Function.update _ l)
          (LinearMap.congr_fun (hf l).2.2 (ColouredKR.basisElement k (W l) (g l))))
    · rw [ColouredKR.basisElement] at hS
      by_cases hSg : (g l).1 = S
      · rw [hSg]
      · exact absurd (Finsupp.single_eq_of_ne' hSg) hS

/-- The product of maps that do not lower sizes does not lower them. -/
theorem atLeast_glueMap (hf : ∀ i n x, Koszul.InCard n x → Koszul.AtLeast n (f i x)) {n : ℕ}
    {x : h.web.Space k} (hx : Koszul.InCard n x) : Koszul.AtLeast n (h.glueMap h' f x) := by
  classical
  rw [← hx.cardPart_eq]
  obtain ⟨z, rfl⟩ := (h.glue k).surjective x
  clear hx
  induction z using Finsupp.induction_linear with
  | zero => simp [Koszul.AtLeast]
  | add y z hy hz =>
    simp only [map_add]
    exact fun S hS => by rw [Finsupp.add_apply, hy S hS, hz S hS, add_zero]
  | single g p =>
    intro T hT
    by_cases hn : (∑ l, (g l).1.card) = n
    · rw [show Koszul.cardPart n (h.glue k (Finsupp.single g p)) = h.glue k (Finsupp.single g p) by
          refine Koszul.InCard.cardPart_eq fun S hS => ?_
          rw [h.glue_single, Finsupp.smul_apply,
            show (fun i => ColouredKR.basisElement k (W i) (g i)) =
              fun i => Finsupp.single (g i).1 ((W i).innerMonomial k (g i).2) from rfl,
            tensor_single, Finsupp.single_eq_of_ne', smul_zero]
          rintro rfl
          exact hS ((h.card_rowsSet _).trans hn),
        glueMap_glue_single, Finsupp.smul_apply]
      obtain ⟨T, rfl⟩ := h'.rowsSetEquiv.surjective T
      rw [show h'.rowsSetEquiv T = h'.rowsSet T from rfl, tensor_apply_rowsSet]
      rw [show h'.rowsSetEquiv T = h'.rowsSet T from rfl, card_rowsSet, ← hn] at hT
      obtain ⟨l, -, hl⟩ := Finset.exists_lt_of_sum_lt hT
      rw [Finset.prod_eq_zero (Finset.mem_univ l), smul_zero]
      rw [ColouredKR.basisElement,
        hf l (g l).1.card _ (fun S hS => Finsupp.single_eq_of_ne' fun e => hS (by rw [← e]))
          (T l) hl, map_zero]
    · rw [Koszul.InCard.cardPart_eq_zero (i := ∑ l, (g l).1.card) (fun S hS => ?_) (Ne.symm hn)]
      · simp
      · rw [h.glue_single, Finsupp.smul_apply,
          show (fun i => ColouredKR.basisElement k (W i) (g i)) =
            fun i => Finsupp.single (g i).1 ((W i).innerMonomial k (g i).2) from rfl,
          tensor_single, Finsupp.single_eq_of_ne', smul_zero]
        rintro rfl
        exact hS (h.card_rowsSet _)

section

variable {K : Type} [Field K] {f : ∀ i, (W i).Space K →ₗ[K] (W' i).Space K}
  {w : MvPolynomial (Σ b, Fin (colE b)) K} {hexact : Koszul.IsExact (h.web.rowRight K)}
  {hw : ∑ r, h.web.rowLeft K N r * h.web.rowRight K r = h.web.boundaryInclusion K w}
  {hexact' : Koszul.IsExact (h'.web.rowRight K)}
  {hw' : ∑ r, h'.web.rowLeft K N r * h'.web.rowRight K r = h'.web.boundaryInclusion K w}

/-- **The product of morphisms that do not lower sizes lifts the map of the modules** that sends
the class of a product to the class of the product of the values at the empty sets. -/
theorem exists_isLift_glueMap (hf : ∀ i, MarkedWeb.IsMorphism N (f i) (e i))
    (hat : ∀ i n x, Koszul.InCard n x → Koszul.AtLeast n (f i x))
    (ψ : (h.web.stabilisation N w hexact hw).Quot →ₗ[MvPolynomial (Σ b, Fin (colE b)) K]
      (h'.web.stabilisation N w hexact' hw').Quot)
    (hψ : ∀ (q : MvPolynomial (Σ p, Fin (Sum.elim colE colI p)) K)
      (p : ∀ i, MvPolynomial (W i).Var K),
      ψ (Submodule.Quotient.mk (show (h.web.stabilisation N w hexact hw).P from
          h.markHom K q * ∏ i, h.pieceHom K i (p i))) =
        Submodule.Quotient.mk (show (h'.web.stabilisation N w hexact' hw').P from
          h'.markHom K q * ∏ i, h'.pieceHom K i (f i (Finsupp.single ∅ (p i)) ∅))) :
    ∃ F : (h.web.stabilisation N w hexact hw).Space →ₗ[MvPolynomial (Σ b, Fin (colE b)) K]
        (h'.web.stabilisation N w hexact' hw').Space,
      Koszul.Stabilisation.IsLift ψ F ∧ ∀ x, F x = h.glueMap h' f x := by
  classical
  let F : (h.web.stabilisation N w hexact hw).Space →ₗ[MvPolynomial (Σ b, Fin (colE b)) K]
      (h'.web.stabilisation N w hexact' hw').Space :=
    { toFun := fun x => (show (h'.web.stabilisation N w hexact' hw').Space from h.glueMap h' f x)
      map_add' := fun x y => (h.glueMap h' f).map_add x y
      map_smul' := fun q x => by
        refine (congrArg (h.glueMap h' f) ?_).trans
          ((h.isBoundaryLinear_glueMap h' f q x).trans ?_)
        · exact Finsupp.ext fun S => rfl
        · exact Finsupp.ext fun S => rfl }
  refine ⟨F, ⟨fun x => h.glueMap_differential h' hf x,
    fun n x hx => h.atLeast_glueMap h' hat hx, fun x => ?_⟩, fun _ => rfl⟩
  obtain ⟨z, rfl⟩ := (h.glue K).surjective x
  let A : Tensors K colE colI W →+ (h'.web.stabilisation N w hexact' hw').Quot :=
    ((h'.web.stabilisation N w hexact' hw').value ∘ₗ F).toAddMonoidHom.comp
      (h.glue K).toLinearMap.toAddMonoidHom
  let A' : Tensors K colE colI W →+ (h'.web.stabilisation N w hexact' hw').Quot :=
    (ψ ∘ₗ (h.web.stabilisation N w hexact hw).value).toAddMonoidHom.comp
      (h.glue K).toLinearMap.toAddMonoidHom
  suffices A = A' from DFunLike.congr_fun this z
  refine Finsupp.addHom_ext fun g p => ?_
  have hb : (fun i => ColouredKR.basisElement K (W i) (g i)) =
      fun i => Finsupp.single (g i).1 ((W i).innerMonomial K (g i).2) := rfl
  have hv : (h.glueMap h' f (h.glue K (Finsupp.single g p))) ∅ =
      h'.markHom K p * ∏ i, h'.pieceHom K i (f i (ColouredKR.basisElement K (W i) (g i)) ∅) := by
    rw [glueMap_glue_single, Finsupp.smul_apply, smul_eq_mul,
      show (∅ : Finset (Fin h'.web.numRows)) = h'.rowsSet fun _ => ∅ by
        simp [rowsSet],
      tensor_apply_rowsSet]
  show Submodule.Quotient.mk (show (h'.web.stabilisation N w hexact' hw').P from
      (h.glueMap h' f (h.glue K (Finsupp.single g p))) ∅) =
    ψ (Submodule.Quotient.mk (show (h.web.stabilisation N w hexact hw).P from
      (h.glue K (Finsupp.single g p)) ∅))
  rw [hv, h.glue_single, hb, tensor_single, Finsupp.smul_apply, smul_eq_mul]
  by_cases hg : ∀ i, (g i).1 = ∅
  · rw [show h.rowsSet (fun i => (g i).1) = ∅ by simp [rowsSet, hg], Finsupp.single_eq_same,
      hψ]
    simp only [hg, ColouredKR.basisElement]
  · push Not at hg
    obtain ⟨l, hl⟩ := hg
    have hne : h.rowsSet (fun i => (g i).1) ≠ ∅ := fun e => by
      obtain ⟨r, hr⟩ := hl
      exact Finset.notMem_empty (h.rowEquiv ⟨l, r⟩) (e ▸ h.mem_rowsSet.2 hr)
    rw [Finsupp.single_eq_of_ne' hne, mul_zero, Finset.prod_eq_zero (Finset.mem_univ l),
      mul_zero]
    · exact (map_zero ψ).symm
    · rw [ColouredKR.basisElement,
        hat l (g l).1.card _ (fun S hS => Finsupp.single_eq_of_ne' fun e => hS (by rw [← e]))
          ∅ (by rw [Finset.card_empty]; exact Finset.card_pos.2 hl), map_zero]

end

/-- The product at one piece with the ends at zero. -/
theorem reduce_tensor_update (g : Gens W) (i : Fin m) (y : (W i).Space k) :
    h.reduce k (h.tensor k
        (Function.update (fun l => ColouredKR.basisElement k (W l) (g l)) i y)) =
      Finsupp.mapRange (killEnds k colE colI) (map_zero _)
        ((ColouredKR.expand (W i) (φ i) (h.colour_eq i) y).mapDomain (Function.update g i)) := by
  rw [← h.glue_mapDomain_expand]
  simp [reduce]

/-- **With the ends at zero the product is linear over the ring of the inner marks.** -/
theorem reduce_glueMap (x : h.web.Space k) :
    h'.reduce k (h.glueMap h' f x) =
      Finsupp.linearCombination (MvPolynomial (Σ s, Fin (colI s)) k) (fun g : Gens W =>
        h'.reduce k (h'.tensor k fun i => f i (ColouredKR.basisElement k (W i) (g i))))
        (h.reduce k x) := by
  obtain ⟨z, rfl⟩ := (h.glue k).surjective x
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add y z hy hz => simp only [map_add, hy, hz]
  | single g p =>
    rw [glueMap_glue_single, h'.reduce_smul]
    simp [reduce]

section

variable {K : Type} [Field K] {f : ∀ i, (W i).Space K →ₗ[K] (W' i).Space K}
  {w : MvPolynomial (Σ b, Fin (colE b)) K} {hexact : Koszul.IsExact (h.web.rowRight K)}
  {hw : ∑ r, h.web.rowLeft K N r * h.web.rowRight K r = h.web.boundaryInclusion K w}
  {hexact' : Koszul.IsExact (h'.web.rowRight K)}
  {hw' : ∑ r, h'.web.rowLeft K N r * h'.web.rowRight K r = h'.web.boundaryInclusion K w}

/-- A product of morphisms takes cycles with the ends at zero to such cycles. -/
theorem glueMap_mem_cycleLifts (hf : ∀ i, MarkedWeb.IsMorphism N (f i) (e i)) (ε : ZMod 2)
    (j : ℤ) (x : h.cycleLifts (K := K) ε j N) :
    h.glueMap h' f x ∈ h'.cycleLifts (K := K) ε (j + ∑ i, e i) N := by
  refine ⟨?_, LinearMap.mem_ker.2 ?_⟩
  · simpa using h.isHomogeneous_glueMap h' (fun i => (hf i).2.1) ε j x x.2.1
  · rw [LinearMap.comp_apply, LinearMap.restrictScalars_apply, ← h.glueMap_differential h' hf,
      h.reduce_glueMap h']
    exact (congrArg _ (LinearMap.mem_ker.1 x.2.2)).trans (map_zero _)

/-- **The map of homology of a map lifted by a product of morphisms.**  Through the equivalences
with the homology of the factors it is that of the product with the ends at zero. -/
theorem homologyEquiv_homologyMap (hf : ∀ i, MarkedWeb.IsMorphism N (f i) (e i))
    {ψ : (h.web.stabilisation N w hexact hw).Quot →ₗ[MvPolynomial (Σ b, Fin (colE b)) K]
      (h'.web.stabilisation N w hexact' hw').Quot}
    {F : (h.web.stabilisation N w hexact hw).Space →ₗ[MvPolynomial (Σ b, Fin (colE b)) K]
      (h'.web.stabilisation N w hexact' hw').Space}
    (hF : Koszul.Stabilisation.IsLift ψ F) (hFx : ∀ x, F x = h.glueMap h' f x) (ε : ZMod 2)
    (j : ℤ) (x : h.cycleLifts (K := K) ε j N) :
    ∃ y : h'.cycleLifts (K := K) ε (j + ∑ i, e i) N,
      Koszul.Stabilisation.homologyMap (h.augmentation K) ψ (h.classLift hexact hw ε j x).1 =
          (h'.classLift hexact' hw' ε (j + ∑ i, e i) y).1 ∧
        (h'.homologyEquiv hexact' hw' ε (j + ∑ i, e i)
            (h'.classLift hexact' hw' ε (j + ∑ i, e i) y)).1 = Submodule.Quotient.mk
          (Finsupp.linearCombination (MvPolynomial (Σ s, Fin (colI s)) K) (fun g : Gens W =>
            h'.reduce K (h'.tensor K fun i => f i (ColouredKR.basisElement K (W i) (g i))))
            (h.reduce K x)) := by
  refine ⟨⟨_, h.glueMap_mem_cycleLifts h' hf ε j x⟩, ?_, ?_⟩
  · rw [Koszul.Stabilisation.homologyMap_eq (h.augmentation K) hF]
    refine (Koszul.Stabilisation.classMap_mk _ _ _ _).trans ?_
    exact congrArg Submodule.Quotient.mk (Subtype.ext
      (congrArg Submodule.Quotient.mk
        (hFx (show (h.web.stabilisation N w hexact hw).Space from x.1))))
  · exact (congrArg Subtype.val (h'.homologyEquiv_apply hexact' hw' ε _ _)).trans
      (congrArg (ColouredKR.boundaryPart (h'.reducedFactors K N)).mkQ (h.reduce_glueMap h' x.1))

end

end IsGluing

end FoamCat

end
