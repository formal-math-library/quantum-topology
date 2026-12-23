/-
A crossing of red strands keeps a black last strand.
-/
import Canon.FoamCategories.Webster.Proofs.RedCut.HalfTwist
import Canon.FoamCategories.Webster.Proofs.RedCut.Restrict
import Canon.FoamCategories.Webster.Proofs.RedCut.Trace
import Canon.FoamCategories.Webster.Proofs.RedCut.Transfer
import Canon.FoamCategories.Webster.Proofs.RedStrip.BraidBase
import Canon.FoamCategories.Webster.Proofs.StandardTransfer
import Canon.FoamCategories.Webster.Proofs.RankTor
import Canon.Lemmas.FloerLinks.Webster.CrossedBox
import Canon.Lemmas.FloerLinks.Webster.KilledMaps
import Canon.Lemmas.FloerLinks.Webster.Moves.InducedExt
import Canon.Lemmas.KLR.TensorProductBlocks

/-!
# The crossing keeps black last strands

The crossing bimodule under a triple with a black last strand is a summand of strips induced from
one strand less. So it has no maps and no extensions into a module killed by the triples with a
black last strand, and the derived category has no maps from it to such a module.

## Main definitions

* `FloerLinks.Webster.RedCut.crossingStrip`: the crossing bimodule as strips of the cut
  quotient.
* `FloerLinks.Webster.regularTensorEquiv`: tensoring with a regular module.

## Main results

* `FloerLinks.Webster.killsMaps_crossing`: black last idempotents kill those maps.
-/

noncomputable section

attribute [local instance] IsIdempotentElem.Corner.instModule
  IsIdempotentElem.Corner.instAlgebra

universe u v

open CategoryTheory

namespace FloerLinks.Webster

section Regular

open MulOpposite BalancedTensorProduct

variable {A : Type u} [Ring A] {M B : Type u} [AddCommGroup M] [Module Aᵐᵒᵖ M] [AddCommGroup B]
  [Module A B]

/-- The tensor product of a copy of the regular right module with a left module is the latter. -/
def regularTensorEquiv (f : M ≃+ A) (hf : ∀ (a : A) (m : M), f (op a • m) = f m * a) :
    BalancedTensorProduct A M B ≃+ B where
  toFun := lift (AddMonoidHom.mk' (fun m => DistribSMul.toAddMonoidHom B (f m))
      fun m m' => AddMonoidHom.ext fun b => by simp [add_smul])
    fun m a b => by
      show f (op a • m) • b = f m • a • b
      rw [hf, mul_smul]
  invFun b := tmulHom A M B (f.symm 1) b
  map_add' := map_add _
  left_inv z := by
    induction z using tmul_induction with
    | zero => exact (congrArg _ (map_zero _)).trans (map_zero _)
    | tmul m b =>
      show tmulHom A M B (f.symm 1) (f m • b) = _
      rw [← tmulHom_balanced]
      refine congrArg (tmulHom A M B · b) (f.injective ?_)
      rw [hf, f.apply_symm_apply, one_mul]
    | add z z' hz hz' => simp only [map_add, hz, hz']
  right_inv b := by
    show f (f.symm 1) • b = b
    rw [f.apply_symm_apply, one_smul]

/-- The value on a tensor. -/
theorem regularTensorEquiv_tmul (f : M ≃+ A) (hf : ∀ (a : A) (m : M), f (op a • m) = f m * a)
    (m : M) (b : B) : regularTensorEquiv f hf (tmulHom A M B m b) = f m • b := rfl

end Regular

end FloerLinks.Webster

namespace FloerLinks.Webster.RedCut

open Canon.Stendhal (Triple RedAlgebra redQuotientMap finP finColour finContent finRelabel
  mapDomain_finContent colours colours_append)
open Canon.KLR.SizeAlgebra
open Canon.KLR (SizeAlgebra SizeWeight seqEquiv)
open KLR KLR.StendhalTriple RedKLR RedStrip
open scoped Classical

attribute [local instance high] instBEqOfDecidableEq
attribute [local instance] tensorLeftModule tensorRightModule

variable {I : Type u} [Fintype I] {k : Type v} [Field k] {C : QuantumGroup.CartanDatum I}
  {Q : I → I → MvPolynomial (Fin 2) k} (hQ : IsParameterPolynomials C Q) {l : ℕ}
  (lam : Fin (l + 1) → I → ℕ) {lam' : Fin (l + 1) → I → ℕ} {ν : Multiset I} {μ : I →₀ ℕ}
  (hν : Finsupp.toMultiset μ = ν) {n : ℕ} (h : Canon.KLR.size μ + (l + 1) = n + 1)
  (π : Equiv.Perm (Fin (l + 1))) (hl : lam' = lam ∘ ⇑π⁻¹)

/-- `T^lam` of the labels in an order as the corner of the order in the cut quotient. -/
def orderAlgebraEquiv : TensorProductAlgebra Q lam' ν ≃+*
    (isIdempotentElem_cutValue_orderUnit hQ.toOther lam h π).Corner :=
  (algebraValue hQ lam hν π hl).trans (blockToCut hQ.toOther lam h π)

/-- Between the idempotent of a triple and a last black colour there is a last black strand. -/
theorem orderAlgebraEquiv_idem_mul_colour (s : StendhalTriple lam' ν) (i : I) :
    let ε := (orderAlgebraEquiv hQ lam hν h π hl (TensorProductAlgebra.idem Q lam' s)).val
    let c := cutMap (finP hQ.toOther lam) (redColours I (l + 1)) (n + 1)
      (colour (finP hQ.toOther lam) n (Sum.inl i))
    (s.word.getLast? = some (some i) → c * ε = ε) ∧
      (s.word.getLast? ≠ some (some i) → c * ε = 0) := by
  subst hl
  let f := orderSeq μ π (s.toTriple hν)
  let t := (seqEquiv (finColour I (l + 1)) (mapDomain_finContent μ h)).symm f
  have hval : (orderAlgebraEquiv hQ lam hν h π rfl (TensorProductAlgebra.idem Q _ s)).val =
      cutMap (finP hQ.toOther lam) (redColours I (l + 1)) (n + 1)
        (E (finP hQ.toOther lam) t.1) := by
    rw [orderAlgebraEquiv, RingEquiv.trans_apply, val_blockToCut, TensorProductAlgebra.idem,
      val_algebraValue_mk, blockValue_blockMap, StendhalAlgebra.toOther_idem, orderEmbedding_e,
      cutValue_mk]
    congr 1
    funext ν'
    rw [finRelabel, show orderSeq μ π (s.toTriple hν) =
        seqEquiv (finColour I (l + 1)) (mapDomain_finContent μ h) t from
      (Equiv.apply_symm_apply _ _).symm, (AlgEquiv.symm_apply_eq _).2
      (Canon.KLR.relabel_e _ _ _ t).symm]
    rcases eq_or_ne ν' (finContent μ h) with rfl | hne
    · rw [Pi.single_eq_same, E_apply]
    · rw [Pi.single_eq_of_ne hne, E_apply_of_ne _ fun e => hne (Subtype.ext
        (Finsupp.orderIsoMultiset.injective (e.symm.trans t.2)))]
  have hf : t.1.map (finColour I (l + 1)) = (colours 0 s.word).map (orderColour I π) := by
    rw [← Canon.KLR.seqEquiv_val _ (mapDomain_finContent μ h), Equiv.apply_symm_apply]
    exact orderSeq_val μ π _
  have hlen : t.1.length = n + 1 := by
    have := congrArg List.length hf
    rw [List.length_map, List.length_map, Canon.Stendhal.length_colours, length_word, ← hν] at this
    rw [this, ← h]
    rfl
  have key : t.1[n]? = some (Sum.inl i) ↔ s.word.getLast? = some (some i) := by
    rw [show t.1[n]? = t.1.getLast? by rw [List.getLast?_eq_getElem?, hlen]; rfl]
    have hne : s.word ≠ [] := fun e => by
      have := congrArg List.length e
      simp at this
    obtain ⟨W, x, hW⟩ : ∃ W x, s.word = W ++ [x] :=
      ⟨s.word.dropLast, s.word.getLast hne, (List.dropLast_append_getLast hne).symm⟩
    have h' := congrArg List.getLast? hf
    rw [List.getLast?_map, hW, colours_append, List.map_append] at h'
    rw [hW, List.getLast?_append]
    rcases x with _ | j
    · have : t.1.getLast?.map (finColour I (l + 1)) ≠ some (Sum.inl i) := by
        rw [h']
        simp [colours, orderColour]
      refine iff_of_false (fun e => this ?_) (by simp)
      rw [e]
      rfl
    · rw [← (Option.map_injective (finColour I (l + 1)).injective).eq_iff, h']
      simp [colours, orderColour, finColour, eq_comm]
  refine ⟨fun hs => ?_, fun hs => ?_⟩
  · rw [hval, ← map_mul, colour_mul_E, if_pos (key.2 hs)]
  · rw [hval, ← map_mul, colour_mul_E, if_neg (fun e => hs (key.1 e)), map_zero]

/-! ### Strips between orders -/

variable (w : Equiv.Perm (Fin (l + 1)))

/-- The idempotent of an order in the cut quotient. -/
theorem isIdempotentElem_orderUnit :
    IsIdempotentElem (cutValue hQ.toOther lam h (orderUnit hQ.toOther lam μ w)) :=
  isIdempotentElem_cutValue_orderUnit hQ.toOther lam h w

/-- `B_σ` to the strip between the orders `1` and `σ` in the cut quotient. -/
def crossingStrip (h₁ : lam = lam ∘ ⇑(1 : Equiv.Perm (Fin (l + 1)))⁻¹) :
    BraidingBimodule Q lam w ν →+
      Strip (NonUnitalRingHom.id _) (isIdempotentElem_orderUnit hQ lam h 1)
        (NonUnitalRingHom.id _) (isIdempotentElem_orderUnit hQ lam h w) :=
  AddMonoidHom.mk' (fun x => Strip.mk
      (blockValue hQ.toOther lam h (braidingStrip hQ lam hν 1 w h₁ (mul_one w).symm x).val)
      (by
        show blockValue hQ.toOther lam h (blockUnit hQ.toOther lam μ 1) * _ = _
        rw [← blockValue_mul]
        exact congrArg (blockValue hQ.toOther lam h)
          (Strip.left_val (braidingStrip hQ lam hν 1 w h₁ (mul_one w).symm x)))
      (by
        show _ * blockValue hQ.toOther lam h (blockUnit hQ.toOther lam μ w) = _
        rw [← blockValue_mul]
        exact congrArg (blockValue hQ.toOther lam h)
          (Strip.val_right (braidingStrip hQ lam hν 1 w h₁ (mul_one w).symm x))))
    fun x y => Strip.ext (by simp)

variable (h₁ : lam = lam ∘ ⇑(1 : Equiv.Perm (Fin (l + 1)))⁻¹)

/-- It respects the algebra at the top. -/
theorem val_crossingStrip_smul (a : TensorProductAlgebra Q lam ν)
    (x : BraidingBimodule Q lam w ν) :
    (crossingStrip hQ lam hν h w h₁ (a • x)).val =
      (orderAlgebraEquiv hQ lam hν h 1 h₁ a).val * (crossingStrip hQ lam hν h w h₁ x).val := by
  show blockValue hQ.toOther lam h (braidingValue hQ lam hν 1 w h₁ (a • x)) = _
  rw [braidingValue_smul, blockValue_mul]
  exact congrArg (· * _) (val_blockToCut h _ _).symm

/-- It respects the algebra at the bottom. -/
theorem val_crossingStrip_op_smul (a : TensorProductAlgebra Q (lam ∘ ⇑w⁻¹) ν)
    (x : BraidingBimodule Q lam w ν) :
    (crossingStrip hQ lam hν h w h₁ (MulOpposite.op a • x)).val =
      (crossingStrip hQ lam hν h w h₁ x).val * (orderAlgebraEquiv hQ lam hν h w rfl a).val := by
  show blockValue hQ.toOther lam h (braidingValue hQ lam hν 1 w h₁ (MulOpposite.op a • x)) = _
  rw [braidingValue_op_smul hQ lam hν 1 w h₁ (mul_one w).symm rfl, blockValue_mul]
  exact congrArg (_ * ·) (val_blockToCut h _ _).symm

/-- For one crossing it is bijective. -/
theorem crossingStrip_bijective (i : Fin (l + 1 - 1)) :
    Function.Bijective (crossingStrip hQ lam hν h (FoamCat.Webster.crossingPerm i) h₁) := by
  have hb := braidingStrip_bijective_crossing hQ lam hν i h₁
  refine ⟨fun x y hxy => hb.1 (Strip.ext ?_), fun y => ?_⟩
  · have := congrArg (cutProj hQ.toOther lam h) (congrArg Strip.val hxy)
    simpa only [crossingStrip, AddMonoidHom.mk'_apply, Strip.val_mk, cutProj_blockValue] using this
  · have hp : ∀ w, blockUnit hQ.toOther lam μ w =
        cutProj hQ.toOther lam h (cutValue hQ.toOther lam h (orderUnit hQ.toOther lam μ w)) :=
      fun w => (cutProj_cutValue h _).symm
    obtain ⟨x, hx⟩ := hb.2 (Strip.mk (cutProj hQ.toOther lam h y.val)
      (by show blockUnit _ _ _ _ * _ = _; rw [hp, ← map_mul]; exact congrArg _ y.left_val)
      (by show _ * blockUnit _ _ _ _ = _; rw [hp, ← map_mul]; exact congrArg _ y.val_right))
    refine ⟨x, Strip.ext ?_⟩
    show blockValue hQ.toOther lam h
      (braidingStrip hQ lam hν 1 (FoamCat.Webster.crossingPerm i) h₁ _ x).val = _
    rw [hx, Strip.val_mk, blockValue_cutProj]
    conv_lhs => rw [← y.left_val]
    show cutValue hQ.toOther lam h 1 *
      (cutValue hQ.toOther lam h (orderUnit hQ.toOther lam μ 1) * y.val) = y.val
    rw [← mul_assoc, ← cutValue_mul, one_mul]
    exact y.left_val

omit h₁ in
/-- The idempotent of an order is that of its lists cut to the weight. -/
theorem orderUnit_mul_cutOrder :
    cutValue hQ.toOther lam h (orderUnit hQ.toOther lam μ w) *
        cutMap (finP hQ.toOther lam) (redColours I (l + 1)) (n + 1)
          (cornerIdem (finP hQ.toOther lam) (n + 1)
            (orderLists (redColours I (l + 1)) (orderList w⁻¹.toEmbedding))) =
      cutValue hQ.toOther lam h (orderUnit hQ.toOther lam μ w) := by
  rw [cutValue_orderUnit, mul_assoc, (commute_cutValue_one h _).eq, ← mul_assoc,
    (isIdempotentElem_cutOrder _ _ _ _).eq]

omit h₁ in
/-- Under a last black strand the idempotent of an order is that of the colour. -/
theorem cutAddLast_cutOrder (i : I) :
    cutAddLast (finP hQ.toOther lam) (redColours I (l + 1)) n (Sum.inl i)
        (cutMap (finP hQ.toOther lam) (redColours I (l + 1)) n
          (cornerIdem (finP hQ.toOther lam) n
            (orderLists (redColours I (l + 1)) (orderList w⁻¹.toEmbedding)))) =
      cutMap (finP hQ.toOther lam) (redColours I (l + 1)) (n + 1)
          (cornerIdem (finP hQ.toOther lam) (n + 1)
            (orderLists (redColours I (l + 1)) (orderList w⁻¹.toEmbedding))) *
        cutMap (finP hQ.toOther lam) (redColours I (l + 1)) (n + 1)
          (colour (finP hQ.toOther lam) n (Sum.inl i)) := by
  rw [cutAddLast_cutMap, IsPiece.addLast_eq ⟨nodup_orderList, .inl ⟨by simp, rfl⟩⟩, map_mul]

omit h₁ in
/-- The idempotent of an order fixes what lies between a last strand and itself. -/
theorem orderUnit_mul_eq (i : I)
    (y : CutAlgebra (finP hQ.toOther lam) (redColours I (l + 1)) (n + 1))
    (hy : cutAddLast (finP hQ.toOther lam) (redColours I (l + 1)) n (Sum.inl i)
        (cutMap (finP hQ.toOther lam) (redColours I (l + 1)) n
          (cornerIdem (finP hQ.toOther lam) n
            (orderLists (redColours I (l + 1)) (orderList w⁻¹.toEmbedding)))) * y = y)
    (hy' : y * cutValue hQ.toOther lam h (orderUnit hQ.toOther lam μ w) = y) :
    cutValue hQ.toOther lam h (orderUnit hQ.toOther lam μ w) * y = y := by
  have hvy : cutMap (finP hQ.toOther lam) (redColours I (l + 1)) (n + 1)
      (cornerIdem (finP hQ.toOther lam) (n + 1)
        (orderLists (redColours I (l + 1)) (orderList w⁻¹.toEmbedding))) * y = y := by
    conv_rhs => rw [← hy]
    conv_lhs => rw [← hy]
    rw [cutAddLast_cutOrder, ← mul_assoc, ← mul_assoc, (isIdempotentElem_cutOrder _ _ _ _).eq]
  have hyz : y * cutValue hQ.toOther lam h 1 = y := by
    conv_lhs => rw [← hy', cutValue_orderUnit, mul_assoc, mul_assoc]
    rw [← cutValue_mul, one_mul, ← cutValue_orderUnit, hy']
  rw [cutValue_orderUnit, mul_assoc, (commute_cutValue_one h y).eq, hyz, hvy]

/-- Multiplication by the idempotent of a triple with a last black strand factors through what
is induced along that strand. -/
theorem exists_factor_idem (s : StendhalTriple lam ν) {i : I}
    (hs : s.word.getLast? = some (some i)) :
    ∃ (W : ModuleCat.{max u v} (isIdempotentElem_orderUnit hQ lam h w).Cornerᵐᵒᵖ)
      (α : Strip (NonUnitalRingHom.id _) (isIdempotentElem_orderUnit hQ lam h 1)
          (NonUnitalRingHom.id _) (isIdempotentElem_orderUnit hQ lam h w)
        →ₗ[(isIdempotentElem_orderUnit hQ lam h w).Cornerᵐᵒᵖ] W)
      (β : W →ₗ[(isIdempotentElem_orderUnit hQ lam h w).Cornerᵐᵒᵖ]
        Strip (NonUnitalRingHom.id _) (isIdempotentElem_orderUnit hQ lam h 1)
          (NonUnitalRingHom.id _) (isIdempotentElem_orderUnit hQ lam h w)),
      (∀ x, β (α x) = orderAlgebraEquiv hQ lam hν h 1 h₁ (TensorProductAlgebra.idem Q lam s) • x) ∧
      ∀ N : ModuleCat.{max u v} (isIdempotentElem_orderUnit hQ lam h w).Cornerᵐᵒᵖ,
        (∀ a : (isIdempotentElem_orderUnit hQ lam h w).Corner, cornerVal a =
          cutAddLast (finP hQ.toOther lam) (redColours I (l + 1)) n (Sum.inl i)
            (cutMap (finP hQ.toOther lam) (redColours I (l + 1)) n
              (cornerIdem (finP hQ.toOther lam) n
                (orderLists (redColours I (l + 1)) (orderList w⁻¹.toEmbedding)))) *
              cutValue hQ.toOther lam h (orderUnit hQ.toOther lam μ w) →
            ∀ x : N, MulOpposite.op a • x = 0) →
        ∀ q, Subsingleton (Abelian.Ext W N q) := by
  let hg := isIdempotentElem_orderUnit hQ lam h w
  let he := isIdempotentElem_orderUnit hQ lam h (1 : Equiv.Perm (Fin (l + 1)))
  let hp' := isIdempotentElem_cutOrder (finP hQ.toOther lam) (redColours I (l + 1)) n
    (orderList (I := I) (1 : Equiv.Perm (Fin (l + 1)))⁻¹.toEmbedding)
  let hq' := isIdempotentElem_cutOrder (finP hQ.toOther lam) (redColours I (l + 1)) n
    (orderList (I := I) w⁻¹.toEmbedding)
  let hv := isIdempotentElem_cutOrder (finP hQ.toOther lam) (redColours I (l + 1)) (n + 1)
    (orderList (I := I) w⁻¹.toEmbedding)
  let ε := (orderAlgebraEquiv hQ lam hν h 1 h₁ (TensorProductAlgebra.idem Q lam s)).val
  have hgv := orderUnit_mul_cutOrder hQ lam h w
  have hεe : cutValue hQ.toOther lam h (orderUnit hQ.toOther lam μ 1) * ε = ε :=
    IsIdempotentElem.Corner.mul_val _
  have hε : cutAddLast (finP hQ.toOther lam) (redColours I (l + 1)) n (Sum.inl i)
      (cutMap _ _ _ (cornerIdem (finP hQ.toOther lam) n (orderLists (redColours I (l + 1))
        (orderList (1 : Equiv.Perm (Fin (l + 1)))⁻¹.toEmbedding)))) * ε = ε := by
    rw [cutAddLast_cutOrder, mul_assoc,
      (orderAlgebraEquiv_idem_mul_colour hQ lam hν h 1 h₁ s i).1 hs]
    show _ * ε = ε
    conv_lhs => rw [← hεe, cutValue_orderUnit, ← mul_assoc, ← mul_assoc,
      (isIdempotentElem_cutOrder _ _ _ _).eq, ← cutValue_orderUnit]
    exact hεe
  obtain ⟨α, β, hαβ⟩ := Strip.exists_factor_induced (hp' := hp') (hq' := hq') (hv := hv)
    (hg := hg) (he := he) hgv (pushHom_cutAddLast_bijective (by simp) _ nodup_orderList) hε hεe
  obtain ⟨t, m', b, b', ht⟩ := exists_isCornerTrace_cutAddLast hQ.toOther (lam := lam)
    (f := w⁻¹.toEmbedding) (n := n) i
  have : Module.Projective hq'.Corner (Strip (cutAddLast (finP hQ.toOther lam)
      (redColours I (l + 1)) n (Sum.inl i)) hq' (NonUnitalRingHom.id _) hv) :=
    ht.projective_left hv hq'
  have := Strip.projective_left_of_le (hv := hv) (hg := hg) (hq' := hq')
    (j := cutAddLast (finP hQ.toOther lam) (redColours I (l + 1)) n (Sum.inl i)) hgv
  have hεε : ε * ε = ε := by
    rw [← IsIdempotentElem.Corner.val_mul, ← map_mul, TensorProductAlgebra.idem_mul_idem]
  exact ⟨ModuleCat.of _ (BalancedTensorProduct hq'.Corner
      (Strip (NonUnitalRingHom.id _) hp' (NonUnitalRingHom.id _) hq')
      (Strip (cutAddLast (finP hQ.toOther lam) (redColours I (l + 1)) n (Sum.inl i)) hq'
        (NonUnitalRingHom.id _) hg)), α, β,
    fun x => Strip.ext ((hαβ x).trans ((mul_assoc _ _ _).symm.trans (congrArg (· * _) hεε))),
    fun N hN => Strip.subsingleton_ext_tensor (orderUnit_mul_eq hQ lam h w i)
      (ModuleCat.of hq'.Cornerᵐᵒᵖ
        (Strip (NonUnitalRingHom.id _) hp' (NonUnitalRingHom.id _) hq')) N hN⟩

/-- The idempotents that end in other colours die on the last strand. -/
theorem idem_mul_eq_zero (i : I) (a : TensorProductAlgebra Q (lam ∘ ⇑w⁻¹) ν)
    (ha : (orderAlgebraEquiv hQ lam hν h w rfl a).val =
      cutAddLast (finP hQ.toOther lam) (redColours I (l + 1)) n (Sum.inl i)
        (cutMap (finP hQ.toOther lam) (redColours I (l + 1)) n
          (cornerIdem (finP hQ.toOther lam) n
            (orderLists (redColours I (l + 1)) (orderList w⁻¹.toEmbedding)))) *
          cutValue hQ.toOther lam h (orderUnit hQ.toOther lam μ w))
    (t : StendhalTriple (lam ∘ ⇑w⁻¹) ν) (ht : t.word.getLast? ≠ some (some i)) :
    a * TensorProductAlgebra.idem Q _ t = 0 := by
  refine (orderAlgebraEquiv hQ lam hν h w rfl).injective (IsIdempotentElem.Corner.val_injective ?_)
  rw [map_mul, IsIdempotentElem.Corner.val_mul, ha, cutAddLast_cutOrder, mul_assoc, mul_assoc,
    IsIdempotentElem.Corner.mul_val,
    (orderAlgebraEquiv_idem_mul_colour hQ lam hν h w rfl t i).2 ht, mul_zero, map_zero]
  rfl

/-- Read through the reflection, the idempotents that end in other colours kill from the left. -/
theorem idem_mul_eq_zero_of_flip (i : I) (a : TensorProductAlgebra Q (lam ∘ ⇑w⁻¹) ν)
    (ha : (orderAlgebraEquiv hQ lam hν h w rfl (TensorProductAlgebra.flip Q _ a)).val =
      cutAddLast (finP hQ.toOther lam) (redColours I (l + 1)) n (Sum.inl i)
        (cutMap (finP hQ.toOther lam) (redColours I (l + 1)) n
          (cornerIdem (finP hQ.toOther lam) n
            (orderLists (redColours I (l + 1)) (orderList w⁻¹.toEmbedding)))) *
          cutValue hQ.toOther lam h (orderUnit hQ.toOther lam μ w))
    (t : StendhalTriple (lam ∘ ⇑w⁻¹) ν) (ht : t.word.getLast? ≠ some (some i)) :
    TensorProductAlgebra.idem Q _ t * a = 0 := by
  have h0 := congrArg (TensorProductAlgebra.flip Q _) (idem_mul_eq_zero hQ lam hν h w i _ ha t ht)
  rwa [TensorProductAlgebra.flip_mul, TensorProductAlgebra.flip_flip,
    TensorProductAlgebra.flip_idem, map_zero] at h0

end FloerLinks.Webster.RedCut

namespace FloerLinks.Webster

open FoamCat.Webster KLR KLR.CupCap QuantumGroup
open RedCut MulOpposite Abelian BalancedTensorProduct
open scoped Classical

attribute [local instance high] instBEqOfDecidableEq
attribute [local instance] tensorLeftModule tensorRightModule

variable {I : Type u} [Fintype I] [DecidableEq I] {k : Type v} [Field k] {C : CartanDatum I}
  {Q : I → I → MvPolynomial (Fin 2) k} {D : ℕ} [NeZero D] [Fact (IsParameterPolynomials C Q)]
  {l : ℕ} (lam : Fin (l + 1) → I → ℕ) (i : Fin (l + 1 - 1)) (ν : Multiset I)
  [Module.Finite k (RestrictScalars k (TensorProductAlgebra Q lam ν)
    (crossingBimodule C D Q lam i ν).carrier)]

/-- The value of the bimodule of a crossing on a shift of the regular module. -/
def crossingCarrierEquiv (m : ℤ) :
    (blockForget C Q D (lam ∘ ⇑(crossingPerm i)⁻¹) ν).obj
        ((tensorWith (crossingBimodule C D Q lam i ν)).obj (regularShift C Q D lam ν m)) ≃+
      (crossingBimodule C D Q lam i ν).carrier :=
  regularTensorEquiv
    ((flipRingEquiv Q lam (ν := ν)).toAddEquiv.trans MulOpposite.opAddEquiv.symm)
    fun a x => by
      show TensorProductAlgebra.flip Q lam
          (TensorProductAlgebra.flip Q lam a * (show TensorProductAlgebra Q lam ν from x)) =
        TensorProductAlgebra.flip Q lam (show TensorProductAlgebra Q lam ν from x) * a
      rw [TensorProductAlgebra.flip_mul, TensorProductAlgebra.flip_flip]

/-- The algebra acts from the bottom, through the reflection. -/
theorem crossingCarrierEquiv_smul (m : ℤ) (a : TensorProductAlgebra Q (lam ∘ ⇑(crossingPerm i)⁻¹) ν)
    (x : (blockForget C Q D (lam ∘ ⇑(crossingPerm i)⁻¹) ν).obj
        ((tensorWith (crossingBimodule C D Q lam i ν)).obj
      (regularShift C Q D lam ν m))) :
    crossingCarrierEquiv lam i ν m (a • x) =
      op (TensorProductAlgebra.flip Q _ a) • crossingCarrierEquiv lam i ν m x := by
  let B := crossingBimodule C D Q lam i ν
  let b' : (TensorProductAlgebra Q (lam ∘ ⇑(crossingPerm i)⁻¹) ν)ᵐᵒᵖ :=
    op (TensorProductAlgebra.flip Q _ a)
  exact DFunLike.congr_fun (addHom_ext
    (φ := (crossingCarrierEquiv lam i ν m).toAddMonoidHom.comp
      (RightGradedModuleCat.GradedBimodule.rightAct b'))
    (ψ := (DistribSMul.toAddMonoidHom B.carrier b').comp
      (crossingCarrierEquiv lam i ν m).toAddMonoidHom)
    fun u y => smul_comm (M := TensorProductAlgebra Q lam ν) _ b' y) x

/-- Multiplication by an element becomes that by its reflection. -/
theorem crossingCarrierEquiv_map_regularMul (m : ℤ) (c : TensorProductAlgebra Q lam ν)
    (hc : c ∈ FoamCat.Webster.grading C Q D lam ν 0)
    (x : (blockForget C Q D (lam ∘ ⇑(crossingPerm i)⁻¹) ν).obj
        ((tensorWith (crossingBimodule C D Q lam i ν)).obj
      (regularShift C Q D lam ν m))) :
    crossingCarrierEquiv lam i ν m (((blockForget C Q D (lam ∘ ⇑(crossingPerm i)⁻¹) ν).map
        ((tensorWith (crossingBimodule C D Q lam i ν)).map
      (regularMul m c hc))).hom x) =
      TensorProductAlgebra.flip Q lam c • crossingCarrierEquiv lam i ν m x := by
  exact DFunLike.congr_fun (addHom_ext
    (φ := (crossingCarrierEquiv lam i ν m).toAddMonoidHom.comp
        ((blockForget C Q D (lam ∘ ⇑(crossingPerm i)⁻¹) ν).map
      ((tensorWith (crossingBimodule C D Q lam i ν)).map (regularMul m c hc))).hom.toAddMonoidHom)
    (ψ := (DistribSMul.toAddMonoidHom (crossingBimodule C D Q lam i ν).carrier
      (TensorProductAlgebra.flip Q lam c)).comp (crossingCarrierEquiv lam i ν m).toAddMonoidHom)
    fun (u : TensorProductAlgebra Q lam ν) (y : (crossingBimodule C D Q lam i ν).carrier) =>
      (congrArg (· • y) (TensorProductAlgebra.flip_mul Q lam u c)).trans
        ((crossingBimodule C D Q lam i ν).instModuleCarrier.mul_smul _ _ y)) x

omit [Fintype I] [DecidableEq I] [NeZero D] [Module.Finite k (RestrictScalars k
  (TensorProductAlgebra Q lam ν)
  (crossingBimodule C D Q lam i ν).carrier)] in
/-- What lies on the last strand of colour `i₀` kills the modules killed by black last strands. -/
theorem smul_eq_zero_of_last (L : Mod C Q D (lam ∘ ⇑(crossingPerm i)⁻¹) ν)
    (hL : IsKilledBy (lastBlockIdems Q (lam ∘ ⇑(crossingPerm i)⁻¹) ν) L) (i₀ : I)
    (a : TensorProductAlgebra Q (lam ∘ ⇑(crossingPerm i)⁻¹) ν)
    (h : ∀ t : StendhalTriple (lam ∘ ⇑(crossingPerm i)⁻¹) ν, t.word.getLast? ≠ some (some i₀) →
      TensorProductAlgebra.idem Q _ t * a = 0) (x : L.obj) : a • x = 0 := by
  let g : TensorProductAlgebra Q (lam ∘ ⇑(crossingPerm i)⁻¹) ν →+ L.obj :=
    AddMonoidHom.mk' (fun b => (b * a) • x) fun b c =>
      (congrArg (· • x) (add_mul b c a)).trans (L.obj.isModule.add_smul _ _ x)
  have hg : a • x = g 1 := congrArg (· • x) (one_mul a).symm
  rw [hg, ← TensorProductAlgebra.sum_idem Q (lam ∘ ⇑(crossingPerm i)⁻¹), map_sum]
  refine Finset.sum_eq_zero fun t _ => ?_
  show (TensorProductAlgebra.idem Q _ t * a) • x = 0
  by_cases ht : t.word.getLast? = some (some i₀)
  · refine (L.obj.isModule.mul_smul _ a x).trans (hL _ ⟨t, ?_, rfl⟩ _)
    show 0 < lastBlockCount _ t
    rw [← tailLength_word, tailLength, List.length_pos_iff]
    obtain ⟨W', hW'⟩ := List.getLast?_eq_some_iff.1 ht
    rw [hW']
    simp
  · rw [h t ht, zero_smul]

variable {μ : I →₀ ℕ} {n : ℕ} (hQ : IsParameterPolynomials C Q)
  (hν : Finsupp.toMultiset μ = ν) (h : Canon.KLR.size μ + (l + 1) = n + 1)

/-- The left modules over `T^lam` of the exchanged labels as right modules over the corner. -/
def crossingRingEquiv : TensorProductAlgebra Q (lam ∘ ⇑(crossingPerm i)⁻¹) ν ≃+*
    (isIdempotentElem_orderUnit hQ lam h (crossingPerm i)).Cornerᵐᵒᵖ :=
  (flipRingEquiv Q (lam ∘ ⇑(crossingPerm i)⁻¹) (ν := ν)).trans
    (orderAlgebraEquiv hQ lam hν h (crossingPerm i) rfl).op

/-- The value of the functor of a crossing on a shift of the regular module is the strip. -/
def crossingRegularEquiv (m : ℤ) :
    (blockForget C Q D (lam ∘ ⇑(crossingPerm i)⁻¹) ν).obj
        ((tensorWith (crossingBimodule C D Q lam i ν)).obj (regularShift C Q D lam ν m)) ≃+
      Strip (NonUnitalRingHom.id _) (isIdempotentElem_orderUnit hQ lam h 1)
        (NonUnitalRingHom.id _) (isIdempotentElem_orderUnit hQ lam h (crossingPerm i)) :=
  (crossingCarrierEquiv (C := C) (Q := Q) (D := D) lam i ν m).trans
    (AddEquiv.ofBijective (crossingStrip hQ lam hν h (crossingPerm i) rfl)
      (crossingStrip_bijective hQ lam hν h rfl i))

/-- It is semilinear. -/
theorem crossingRegularEquiv_smul (m : ℤ)
    (a : TensorProductAlgebra Q (lam ∘ ⇑(crossingPerm i)⁻¹) ν)
    (x : (blockForget C Q D (lam ∘ ⇑(crossingPerm i)⁻¹) ν).obj
        ((tensorWith (crossingBimodule C D Q lam i ν)).obj
      (regularShift C Q D lam ν m))) :
    crossingRegularEquiv lam i ν hQ hν h m (a • x) =
      crossingRingEquiv lam i ν hQ hν h a • crossingRegularEquiv lam i ν hQ hν h m x := by
  refine Strip.ext ?_
  show (crossingStrip hQ lam hν h (crossingPerm i) rfl
    (crossingCarrierEquiv lam i ν m (a • x))).val = _
  rw [crossingCarrierEquiv_smul]
  exact val_crossingStrip_op_smul hQ lam hν h _ rfl _ _

/-- Its inverse is semilinear. -/
theorem crossingRegularEquiv_symm_smul (m : ℤ)
    (a : TensorProductAlgebra Q (lam ∘ ⇑(crossingPerm i)⁻¹) ν) (y) :
    (crossingRegularEquiv (D := D) lam i ν hQ hν h m).symm
        (crossingRingEquiv lam i ν hQ hν h a • y) =
      a • (crossingRegularEquiv (D := D) lam i ν hQ hν h m).symm y :=
  (AddEquiv.symm_apply_eq _).2 (((congrArg (crossingRingEquiv lam i ν hQ hν h a • ·)
    ((crossingRegularEquiv (D := D) lam i ν hQ hν h m).apply_symm_apply y)).symm).trans
      (crossingRegularEquiv_smul lam i ν hQ hν h m a _).symm)

/-- It takes the multiplication by an idempotent of a triple to that by its value. -/
theorem crossingRegularEquiv_map_regularMul (m : ℤ) (s : StendhalTriple lam ν)
    (hc : TensorProductAlgebra.idem Q lam s ∈ FoamCat.Webster.grading C Q D lam ν 0)
    (x : (blockForget C Q D (lam ∘ ⇑(crossingPerm i)⁻¹) ν).obj
        ((tensorWith (crossingBimodule C D Q lam i ν)).obj
      (regularShift C Q D lam ν m))) :
    crossingRegularEquiv lam i ν hQ hν h m
      (((blockForget C Q D (lam ∘ ⇑(crossingPerm i)⁻¹) ν).map
          ((tensorWith (crossingBimodule C D Q lam i ν)).map
        (regularMul m _ hc))).hom x) =
      orderAlgebraEquiv hQ lam hν h 1 rfl (TensorProductAlgebra.idem Q lam s) •
        crossingRegularEquiv lam i ν hQ hν h m x := by
  refine Strip.ext ?_
  show (crossingStrip hQ lam hν h (crossingPerm i) rfl
    (crossingCarrierEquiv lam i ν m _)).val = _
  rw [crossingCarrierEquiv_map_regularMul, TensorProductAlgebra.flip_idem]
  exact val_crossingStrip_smul hQ lam hν h _ rfl _ _

/-- The image of a black last idempotent factors through a module without extensions by those
that the black last idempotents kill. -/
theorem exists_factor_crossing (s : StendhalTriple lam ν) (hs : 0 < lastBlockCount lam s) (m : ℤ)
    (hc : TensorProductAlgebra.idem Q lam s ∈ FoamCat.Webster.grading C Q D lam ν 0)
    (L : Mod C Q D (lam ∘ ⇑(crossingPerm i)⁻¹) ν)
    (hL : IsKilledBy (lastBlockIdems Q (lam ∘ ⇑(crossingPerm i)⁻¹) ν) L) :
    ∃ (W : ModuleCat (TensorProductAlgebra Q (lam ∘ ⇑(crossingPerm i)⁻¹) ν))
      (α : (blockForget C Q D (lam ∘ ⇑(crossingPerm i)⁻¹) ν).obj
          ((tensorWith (crossingBimodule C D Q lam i ν)).obj
        (regularShift C Q D lam ν m)) ⟶ W)
      (β : W ⟶ (blockForget C Q D (lam ∘ ⇑(crossingPerm i)⁻¹) ν).obj
          ((tensorWith (crossingBimodule C D Q lam i ν)).obj
        (regularShift C Q D lam ν m))),
      (∀ n, Subsingleton (Ext W ((blockForget C Q D (lam ∘ ⇑(crossingPerm i)⁻¹) ν).obj L) n)) ∧
        α ≫ β = (blockForget C Q D (lam ∘ ⇑(crossingPerm i)⁻¹) ν).map
            ((tensorWith (crossingBimodule C D Q lam i ν)).map
          (regularMul m _ hc)) := by
  have hQ : IsParameterPolynomials C Q := Fact.out
  obtain ⟨i₀, -, hlast⟩ := exists_getLast?_word lam s hs
  have hν : Finsupp.toMultiset (Multiset.toFinsupp ν) = ν := Multiset.toFinsupp_toMultiset ν
  have h : Canon.KLR.size (Multiset.toFinsupp ν) + (l + 1) =
    Canon.KLR.size (Multiset.toFinsupp ν) + l + 1 := rfl
  obtain ⟨W₀, α₀, β₀, hαβ, hW₀⟩ :=
    exists_factor_idem hQ lam hν h (crossingPerm i) rfl s hlast
  obtain ⟨W, α, β, hW, hv⟩ := exists_factor_of_semilinear (crossingRingEquiv lam i ν hQ hν h)
    (crossingRegularEquiv (D := D) lam i ν hQ hν h m).toAddMonoidHom
    (crossingRegularEquiv_smul lam i ν hQ hν h m)
    (crossingRegularEquiv (D := D) lam i ν hQ hν h m).symm.toAddMonoidHom
    (crossingRegularEquiv_symm_smul lam i ν hQ hν h m)
    α₀ β₀ (K := fun a => cornerVal a.unop = _) (fun N hN => hW₀ N fun a ha x => hN (op a) ha x)
    ((blockForget C Q D (lam ∘ ⇑(crossingPerm i)⁻¹) ν).obj L) fun a ha x => smul_eq_zero_of_last lam
        i ν L hL i₀
      ((crossingRingEquiv lam i ν hQ hν h).symm a)
      (idem_mul_eq_zero_of_flip hQ lam hν h (crossingPerm i) i₀ _
        ((congrArg cornerVal (congrArg unop
          ((crossingRingEquiv lam i ν hQ hν h).apply_symm_apply a))).trans ha)) x
  refine ⟨W, α, β, hW, ModuleCat.hom_ext (LinearMap.ext fun x => (hv x).trans
    ((AddEquiv.symm_apply_eq _).2 ((hαβ _).trans
      (crossingRegularEquiv_map_regularMul lam i ν hQ hν h m s hc x).symm)))⟩

omit hQ hν h in
/-- Multiplication by the idempotent of a triple is idempotent. -/
theorem map_regularMul_idem (m : ℤ) (s : StendhalTriple lam ν)
    (hc : TensorProductAlgebra.idem Q lam s ∈ FoamCat.Webster.grading C Q D lam ν 0) :
    (tensorWith (crossingBimodule C D Q lam i ν)).map (regularMul m _ hc) ≫
        (tensorWith (crossingBimodule C D Q lam i ν)).map (regularMul m _ hc) =
      (tensorWith (crossingBimodule C D Q lam i ν)).map (regularMul m _ hc) := by
  rw [← Functor.map_comp]
  refine congrArg _ (ObjectProperty.hom_ext _ (GradedModuleCatB.hom_ext_apply fun x => ?_))
  exact (mul_assoc (show TensorProductAlgebra Q lam ν from x) _ _).trans
    (congrArg (_ * ·) (TensorProductAlgebra.idem_mul_idem Q lam s))

omit hQ hν h in
/-- **The crossing keeps black last strands**: a black last idempotent kills all maps to a module
killed by those of the exchanged labels. -/
theorem killsMaps_crossing
    (hres : HasUpperResolutions C Q D (lam ∘ ⇑(crossingPerm i)⁻¹) ν)
    (L : Mod C Q D (lam ∘ ⇑(crossingPerm i)⁻¹) ν)
    (hL : IsKilledBy (lastBlockIdems Q (lam ∘ ⇑(crossingPerm i)⁻¹) ν) L) :
    KillsMaps (lastBlockIdems Q lam ν) (tensorWith (crossingBimodule C D Q lam i ν)) L := by
  rintro _ ⟨s, hs, rfl⟩
  have hc := TensorProductAlgebra.idem_mem_grading (form C D) (symmetrizer C D) Q lam s
  refine ⟨hc, fun p m f g => ?_⟩
  obtain ⟨W, α, β, hW, hαβ⟩ := exists_factor_crossing lam i ν s hs m hc L hL
  obtain ⟨Y, ι, π, hιπ, hπι⟩ :=
    IsIdempotentComplete.idempotents_split _ _ (map_regularMul_idem lam i ν m s hc)
  exact map_comp_eq_of_subsingleton_ext hres hπι (fun n =>
    have := hW n
    subsingleton_ext_of_split (blockForget C Q D (lam ∘ ⇑(crossingPerm i)⁻¹) ν) hιπ hπι hαβ
        ((blockForget C Q D (lam ∘ ⇑(crossingPerm i)⁻¹) ν).obj L) n) p f g

end FloerLinks.Webster

end
