/-
Stacks of pieces of foam in a disc.
-/
import Canon.Lemmas.FoamCategories.Lasagna.LocalPieces

/-!
# Stacks of pieces

A foam that is a piece in a disc and walls outside, followed by another one, is the stack of the
two pieces and walls outside.  So sums of pieces compose to sums of stacked pieces, the same
whatever lies outside.

* `FloerLinks.stackTerm`: the stack of two pieces.
* `FloerLinks.isRealizedBy_stack`: stacks of realised pieces realise it.
* `FloerLinks.IsPieceSum`: a map is the sum of a list of realised pieces.
* `FloerLinks.IsPieceSum.comp`, `FloerLinks.IsPieceSum.add`,
  `FloerLinks.IsPieceSum.smul`, `FloerLinks.IsPieceSum.sum`: composites and combinations.
-/

open GlFoam GlFoam.Triangulation FoamCat

namespace FloerLinks

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {N : ℕ}

/-- The piece `T` squeezed into the lower half of the slab and `S` into the upper half. -/
noncomputable def stackTerm (T S : LocalTerm N) : LocalTerm N :=
  (T.coeff * S.coeff,
    (fun p => (fun i => lowerHalf (p.1 i), p.2)) '' T.pieces ∪
      (fun p => (fun i => upperHalf (p.1 i), p.2)) '' S.pieces,
    T.dots.map (fun d => (lowerHalf d.1, d.2)) ++ S.dots.map (fun d => (upperHalf d.1, d.2)))

/-- The coefficient of a stack of pieces. -/
theorem stackTerm_coeff (T S : LocalTerm N) : (stackTerm T S).coeff = T.coeff * S.coeff := rfl

/-- The dots of a piece lie strictly between the two ends. -/
def HasInnerDots (T : LocalTerm N) : Prop :=
  ∀ d ∈ T.dots, d.1.2 ∈ Set.Ioo (0 : ℝ) 1

/-- A stack of pieces with inner dots has inner dots. -/
theorem HasInnerDots.stackTerm {T S : LocalTerm N} (hT : HasInnerDots T) (hS : HasInnerDots S) :
    HasInnerDots (stackTerm T S) := by
  intro d hd
  rcases List.mem_append.1 hd with h | h <;> obtain ⟨a, ha, rfl⟩ := List.mem_map.1 h
  · obtain ⟨h₀, h₁⟩ := hT a ha
    exact ⟨by show 0 < a.1.2 / 2; linarith, by show a.1.2 / 2 < 1; linarith⟩
  · obtain ⟨h₀, h₁⟩ := hS a ha
    exact ⟨by show 0 < (a.1.2 + 1) / 2; linarith, by show (a.1.2 + 1) / 2 < 1; linarith⟩

section Stack

variable {Γ Γ' Γ'' : PlaneWeb} (F : FoamBetween Γ Γ') (G : FoamBetween Γ' Γ'')

/-- The product over the facets glued into one facet of a product of dots on them is the product
of those dots. -/
theorem prod_fibre_esymm {ι α β : Type*} [Fintype α] [DecidableEq α] [DecidableEq β]
    (s : Finset ι) (part : α → β) (site : ι → α) (lev : ι → ℕ) (th : α → ℕ) (th' : β → ℕ)
    (hth : ∀ g, th g = th' (part g)) (dec : ∀ g, MvPolynomial.symmetricSubalgebra (Fin (th g)) ℤ)
    (hdec : ∀ g, (dec g : MvPolynomial (Fin (th g)) ℤ) =
      ∏ k ∈ s.filter (fun k => site k = g), MvPolynomial.esymm (Fin (th g)) ℤ (lev k)) (f : β) :
    ((∏ᶠ (g : α) (h : part g = f), castDecoration ((hth g).trans (congrArg _ h)) (dec g) :
        MvPolynomial.symmetricSubalgebra (Fin (th' f)) ℤ) : MvPolynomial (Fin (th' f)) ℤ) =
      ∏ k ∈ s.filter (fun k => part (site k) = f), MvPolynomial.esymm (Fin (th' f)) ℤ (lev k) := by
  have cast_val : ∀ {l l' : ℕ} (e : l = l') (t : Finset ι)
      (x : MvPolynomial.symmetricSubalgebra (Fin l) ℤ),
      (x : MvPolynomial (Fin l) ℤ) = ∏ k ∈ t, MvPolynomial.esymm (Fin l) ℤ (lev k) →
      (castDecoration e x : MvPolynomial (Fin l') ℤ) =
        ∏ k ∈ t, MvPolynomial.esymm (Fin l') ℤ (lev k) := by
    intro l l' e t x hx
    subst e
    exact hx
  have inner : ∀ g, ((∏ᶠ (h : part g = f), castDecoration ((hth g).trans (congrArg _ h)) (dec g) :
        MvPolynomial.symmetricSubalgebra (Fin (th' f)) ℤ) : MvPolynomial (Fin (th' f)) ℤ) =
      ∏ k ∈ (s.filter fun k => part (site k) = f).filter (fun k => site k = g),
        MvPolynomial.esymm (Fin (th' f)) ℤ (lev k) := by
    intro g
    by_cases hg : part g = f
    · rw [finprod_eq_dif, dif_pos hg, cast_val _ _ _ (hdec g)]
      refine Finset.prod_congr ?_ fun _ _ => rfl
      ext k
      simp only [Finset.mem_filter]
      exact ⟨fun h => ⟨⟨h.1, by rw [h.2]; exact hg⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩
    · rw [finprod_eq_dif, dif_neg hg, Finset.prod_eq_one (fun k hk => ?_)]
      · rfl
      · simp only [Finset.mem_filter] at hk
        exact absurd (hk.2 ▸ hk.1.2) hg
  rw [finprod_eq_prod_of_fintype, SubmonoidClass.coe_finsetProd, Finset.prod_congr rfl
    fun g _ => inner g]
  exact Finset.prod_fiberwise _ _ _

/-- A point strictly inside the lower half lies in triangles of the lower foam alone. -/
theorem exists_castAdd_of_mem {x : (ℝ × ℝ) × ℝ} (hx : x.2 < 1 / 2)
    (t : Fin (F.numTriangles + G.numTriangles))
    (ht : x ∈ convexHull ℝ (Set.range (F.stackVertex G t))) :
    ∃ u, t = Fin.castAdd G.numTriangles u ∧
      (x.1, 2 * x.2) ∈ convexHull ℝ (Set.range (F.vertex u)) := by
  induction t using Fin.addCases with
  | left u =>
    refine ⟨u, rfl, ?_⟩
    rw [F.stackVertex_castAdd G u] at ht
    simp only [← lowerHalfMap_apply] at ht
    rw [Set.range_comp' lowerHalfMap (F.vertex u), ← AffineMap.image_convexHull] at ht
    obtain ⟨y, hy, rfl⟩ := ht
    rw [lowerHalfMap_apply]
    have e : ((lowerHalf y).1, 2 * (lowerHalf y).2) = y := Prod.ext rfl (by simp [lowerHalf]; ring)
    rwa [e]
  | right u =>
    refine absurd hx (not_lt.2 ?_)
    rw [F.stackVertex_natAdd G u] at ht
    simp only [← upperHalfMap_apply] at ht
    rw [Set.range_comp' upperHalfMap (G.vertex u), ← AffineMap.image_convexHull] at ht
    obtain ⟨y, hy, rfl⟩ := ht
    rw [upperHalfMap_apply]
    have hb : 0 ≤ y.2 := by
      have hsub : convexHull ℝ (Set.range (G.vertex u)) ⊆ {p | 0 ≤ p.2} :=
        convexHull_min (Set.range_subset_iff.2 fun i => (G.mem_slab _ (Finset.mem_image.2 ⟨(u, i), Finset.mem_univ _, rfl⟩)).1)
          ((convex_Ici (0 : ℝ)).linear_preimage (LinearMap.snd ℝ (ℝ × ℝ) ℝ))
      exact hsub hy
    show 1 / 2 ≤ (y.2 + 1) / 2
    linarith

/-- A point strictly inside the upper half lies in triangles of the upper foam alone. -/
theorem exists_natAdd_of_mem {x : (ℝ × ℝ) × ℝ} (hx : 1 / 2 < x.2)
    (t : Fin (F.numTriangles + G.numTriangles))
    (ht : x ∈ convexHull ℝ (Set.range (F.stackVertex G t))) :
    ∃ u, t = Fin.natAdd F.numTriangles u ∧
      (x.1, 2 * x.2 - 1) ∈ convexHull ℝ (Set.range (G.vertex u)) := by
  induction t using Fin.addCases with
  | right u =>
    refine ⟨u, rfl, ?_⟩
    rw [F.stackVertex_natAdd G u] at ht
    simp only [← upperHalfMap_apply] at ht
    rw [Set.range_comp' upperHalfMap (G.vertex u), ← AffineMap.image_convexHull] at ht
    obtain ⟨y, hy, rfl⟩ := ht
    rw [upperHalfMap_apply]
    have e : ((upperHalf y).1, 2 * (upperHalf y).2 - 1) = y :=
      Prod.ext rfl (by simp [upperHalf]; ring)
    rwa [e]
  | left u =>
    refine absurd hx (not_lt.2 ?_)
    rw [F.stackVertex_castAdd G u] at ht
    simp only [← lowerHalfMap_apply] at ht
    rw [Set.range_comp' lowerHalfMap (F.vertex u), ← AffineMap.image_convexHull] at ht
    obtain ⟨y, hy, rfl⟩ := ht
    rw [lowerHalfMap_apply]
    have hb : y.2 ≤ 1 := by
      have hsub : convexHull ℝ (Set.range (F.vertex u)) ⊆ {p | p.2 ≤ 1} :=
        convexHull_min (Set.range_subset_iff.2 fun i => (F.mem_slab _ (Finset.mem_image.2 ⟨(u, i), Finset.mem_univ _, rfl⟩)).2)
          ((convex_Iic (1 : ℝ)).linear_preimage (LinearMap.snd ℝ (ℝ × ℝ) ℝ))
      exact hsub hy
    show y.2 / 2 ≤ 1 / 2
    linarith

variable {F G} {T S : LocalTerm N} {U : Set (ℝ × ℝ)}

/-- **Stacks of realised pieces realise the stack of the pieces.** -/
theorem isRealizedBy_stack (hT : T.IsRealizedBy U F) (hS : S.IsRealizedBy U G)
    (hTd : HasInnerDots T) (hSd : HasInnerDots S)
    (hsub : webSupport Γ' \ interior U ⊆ webSupport Γ \ interior U)
    (hcov : webSupport Γ \ U ⊆ webSupport Γ') :
    (stackTerm T S).IsRealizedBy U (F.stack G) := by
  classical
  obtain ⟨hTp, hTw, hTc, hTi, siteT, hsT, hdT⟩ := hT
  obtain ⟨hSp, hSw, hSc, hSi, siteS, hsS, hdS⟩ := hS
  refine ⟨?_, fun t ht => ?_, fun x hx => ?_, fun d hd => ?_, ?_⟩
  · show _ = localPieces U (F.stack G)
    rw [localPieces_stack]
    exact congrArg₂ (fun A B => _ '' A ∪ _ '' B) hTp hSp
  · change Fin (F.numTriangles + G.numTriangles) at t
    change ∃ i, (F.stackVertex G t i).1 ∉ U at ht
    show convexHull ℝ (Set.range (F.stackVertex G t)) ⊆ _
    induction t using Fin.addCases with
    | left u =>
      rw [F.stackVertex_castAdd G u] at ht ⊢
      simp only [← lowerHalfMap_apply]
      rw [Set.range_comp' lowerHalfMap (F.vertex u), ← AffineMap.image_convexHull]
      rintro _ ⟨y, hy, rfl⟩
      rw [lowerHalfMap_apply]
      obtain ⟨h₁, h₂⟩ := hTw u ht hy
      exact ⟨h₁, by show 0 ≤ y.2 / 2; linarith [h₂.1], by show y.2 / 2 ≤ 1; linarith [h₂.2]⟩
    | right u =>
      rw [F.stackVertex_natAdd G u] at ht ⊢
      simp only [← upperHalfMap_apply]
      rw [Set.range_comp' upperHalfMap (G.vertex u), ← AffineMap.image_convexHull]
      rintro _ ⟨y, hy, rfl⟩
      rw [upperHalfMap_apply]
      obtain ⟨h₁, h₂⟩ := hSw u ht hy
      exact ⟨hsub h₁, by show 0 ≤ (y.2 + 1) / 2; linarith [h₂.1],
        by show (y.2 + 1) / 2 ≤ 1; linarith [h₂.2]⟩
  · obtain ⟨⟨hx₁, hxU⟩, hz⟩ := hx
    by_cases hlow : x.2 ≤ 1 / 2
    · obtain ⟨u, hu⟩ := Set.mem_iUnion.1 (hTc (show (x.1, 2 * x.2) ∈ _ from
        ⟨⟨hx₁, hxU⟩, by show 0 ≤ 2 * x.2; linarith [hz.1], by show 2 * x.2 ≤ 1; linarith⟩))
      refine Set.mem_iUnion.2 ⟨Fin.castAdd G.numTriangles u, ?_⟩
      show x ∈ convexHull ℝ (Set.range (F.stackVertex G _))
      rw [F.stackVertex_castAdd G u]
      simp only [← lowerHalfMap_apply]
      rw [Set.range_comp' lowerHalfMap (F.vertex u), ← AffineMap.image_convexHull]
      exact ⟨_, hu, by simp [lowerHalfMap_apply, lowerHalf]⟩
    · have hx' : x.1 ∈ webSupport Γ' \ U := ⟨hcov ⟨hx₁, hxU⟩, hxU⟩
      obtain ⟨u, hu⟩ := Set.mem_iUnion.1 (hSc (show (x.1, 2 * x.2 - 1) ∈ _ from
        ⟨hx', by show 0 ≤ 2 * x.2 - 1; linarith, by show 2 * x.2 - 1 ≤ 1; linarith [hz.2]⟩))
      refine Set.mem_iUnion.2 ⟨Fin.natAdd F.numTriangles u, ?_⟩
      show x ∈ convexHull ℝ (Set.range (F.stackVertex G _))
      rw [F.stackVertex_natAdd G u]
      simp only [← upperHalfMap_apply]
      rw [Set.range_comp' upperHalfMap (G.vertex u), ← AffineMap.image_convexHull]
      exact ⟨_, hu, by simp [upperHalfMap_apply, upperHalf]⟩
  · rcases List.mem_append.1 hd with h | h <;> obtain ⟨a, ha, rfl⟩ := List.mem_map.1 h
    exacts [hTi a ha, hSi a ha]
  · set l₁ := T.dots.map fun d => (lowerHalf d.1, d.2) with hl₁
    set l₂ := S.dots.map fun d => (upperHalf d.1, d.2) with hl₂
    have n₁ : l₁.length = T.dots.length := List.length_map _
    have n₂ : l₂.length = S.dots.length := List.length_map _
    let e : Fin T.dots.length ⊕ Fin S.dots.length ≃ Fin (l₁ ++ l₂).length :=
      finSumFinEquiv.trans (finCongr (by rw [List.length_append, n₁, n₂]))
    let site : Fin T.dots.length ⊕ Fin S.dots.length → Facet (F.stackVertex G) :=
      Sum.elim (fun k => F.lowerPart G (siteT k)) fun k => F.upperPart G (siteS k)
    have get_l : ∀ k, (l₁ ++ l₂)[e (.inl k)] = (lowerHalf T.dots[k].1, T.dots[k].2) := fun k => by
      simp [e, hl₁, k.2]
    have get_r : ∀ k, (l₁ ++ l₂)[e (.inr k)] = (upperHalf S.dots[k].1, S.dots[k].2) := fun k => by
      simp [e, hl₁, hl₂]
    refine ⟨fun k => site (e.symm k), fun k => ?_, fun f => ?_⟩
    · show ((l₁ ++ l₂)[k]).1 ∈ (_ : Set _) ∧ ∀ t, _ → _ = site (e.symm k)
      change Fin (l₁ ++ l₂).length at k
      obtain ⟨k, rfl⟩ := e.surjective k
      simp only [Equiv.symm_apply_apply]
      rcases k with k | k
      · show ((l₁ ++ l₂)[e (.inl k)]).1 ∈ _ ∧ _
        rw [get_l]
        obtain ⟨hmem, huniq⟩ := hsT k
        obtain ⟨u, hu⟩ := Set.mem_iUnion.1 hmem
        have hz : T.dots[k].1.2 ∈ Set.Ioo (0 : ℝ) 1 := hTd _ (List.getElem_mem k.2)
        refine ⟨Set.mem_iUnion.2 ⟨Fin.castAdd G.numTriangles u, ?_⟩, fun t ht => ?_⟩
        · show _ ∈ convexHull ℝ (Set.range (F.stackVertex G _))
          rw [F.stackVertex_castAdd G u]
          simp only [← lowerHalfMap_apply]
          rw [Set.range_comp' lowerHalfMap (F.vertex u), ← AffineMap.image_convexHull]
          exact ⟨_, hu, rfl⟩
        · change Fin (F.numTriangles + G.numTriangles) at t
          have ht' : lowerHalf T.dots[k].1 ∈ convexHull ℝ (Set.range (F.stackVertex G t)) := by
            rw [show lowerHalf T.dots[k].1 = ((l₁ ++ l₂)[e (.inl k)]).1 from
              (congrArg Prod.fst (get_l k)).symm]
            exact ht
          obtain ⟨v, rfl, hv⟩ := exists_castAdd_of_mem F G
            (show (T.dots[k].1.2 / 2 : ℝ) < 1 / 2 by linarith [hz.2]) t ht'
          have e' : ((lowerHalf T.dots[k].1).1, 2 * (lowerHalf T.dots[k].1).2) = T.dots[k].1 :=
            Prod.ext rfl (by simp [lowerHalf]; ring)
          rw [e'] at hv
          show F.lowerPart G (F.toFoam.facet v) = _
          rw [huniq v hv]
          rfl
      · show ((l₁ ++ l₂)[e (.inr k)]).1 ∈ _ ∧ _
        rw [get_r]
        obtain ⟨hmem, huniq⟩ := hsS k
        obtain ⟨u, hu⟩ := Set.mem_iUnion.1 hmem
        have hz : S.dots[k].1.2 ∈ Set.Ioo (0 : ℝ) 1 := hSd _ (List.getElem_mem k.2)
        refine ⟨Set.mem_iUnion.2 ⟨Fin.natAdd F.numTriangles u, ?_⟩, fun t ht => ?_⟩
        · show _ ∈ convexHull ℝ (Set.range (F.stackVertex G _))
          rw [F.stackVertex_natAdd G u]
          simp only [← upperHalfMap_apply]
          rw [Set.range_comp' upperHalfMap (G.vertex u), ← AffineMap.image_convexHull]
          exact ⟨_, hu, rfl⟩
        · change Fin (F.numTriangles + G.numTriangles) at t
          have ht' : upperHalf S.dots[k].1 ∈ convexHull ℝ (Set.range (F.stackVertex G t)) := by
            rw [show upperHalf S.dots[k].1 = ((l₁ ++ l₂)[e (.inr k)]).1 from
              (congrArg Prod.fst (get_r k)).symm]
            exact ht
          obtain ⟨v, rfl, hv⟩ := exists_natAdd_of_mem F G
            (show (1 / 2 : ℝ) < (S.dots[k].1.2 + 1) / 2 by linarith [hz.1]) t ht'
          have e' : ((upperHalf S.dots[k].1).1, 2 * (upperHalf S.dots[k].1).2 - 1) = S.dots[k].1 :=
            Prod.ext rfl (by simp [upperHalf]; ring)
          rw [e'] at hv
          show F.upperPart G (G.toFoam.facet v) = _
          rw [huniq v hv]
          rfl
    · show (F.stackDecoration G f : MvPolynomial (Fin (F.stackThickness G f)) ℤ) =
        ∏ k ∈ Finset.univ.filter (fun k => site (e.symm k) = f),
          MvPolynomial.esymm (Fin (F.stackThickness G f)) ℤ (l₁ ++ l₂)[k].2
      let _ : Fintype (Facet F.vertex) := Fintype.ofFinite _
      let _ : Fintype (Facet G.vertex) := Fintype.ofFinite _
      unfold FoamBetween.stackDecoration
      rw [MulMemClass.coe_mul,
        prod_fibre_esymm Finset.univ (F.lowerPart G) siteT (fun k => T.dots[k].2) F.thickness
          (F.stackThickness G) (F.stackThickness_lowerPart G) F.decoration (fun g => hdT g) f,
        prod_fibre_esymm Finset.univ (F.upperPart G) siteS (fun k => S.dots[k].2) G.thickness
          (F.stackThickness G) (F.stackThickness_upperPart G) G.decoration (fun g => hdS g) f]
      simp only [Finset.prod_filter]
      rw [← e.prod_comp, Fintype.prod_sum_type]
      simp only [Equiv.symm_apply_apply, get_l, get_r]
      rfl

end Stack

/-- The map is the sum, with their coefficients, of the maps of foams that realise the pieces of
the list, whose dots lie strictly between the ends. -/
def IsPieceSum (U : Set (ℝ × ℝ)) {Γ Γ' : PlaneWeb} (L : List (LocalTerm N))
    (φ : StateSpace N ℤ Γ →ₗ[SymPoly N ℤ] StateSpace N ℤ Γ') : Prop :=
  (∀ T ∈ L, HasInnerDots T) ∧ ∃ W : Fin L.length → FoamBetween Γ Γ',
    (∀ k, (L.get k).IsRealizedBy U (W k)) ∧
      φ = ∑ k, (L.get k).coeff • StateSpace.foamMap N ℤ (W k)

/-- The sum over a list with one more term, the entries given by their places. -/
theorem sum_cons_get {ι X R M : Type*} [AddCommMonoid M] [SMul R M] (a : ι) (L : List ι)
    (c : ι → R) (g : X → M) (V : Fin (L.length + 1) → X) :
    (∑ k : Fin (a :: L).length, c ((a :: L).get k) • g (V k)) =
      c a • g (V 0) + ∑ k, c (L.get k) • g (V k.succ) :=
  Fin.sum_univ_succ fun k : Fin (L.length + 1) => c ((a :: L).get k) • g (V k)

/-- Scalars collected in a composite. -/
theorem smul_comp_smul {R M M' M'' : Type*} [CommSemiring R] [AddCommMonoid M] [AddCommMonoid M']
    [AddCommMonoid M''] [Module R M] [Module R M'] [Module R M''] (a b : R) (f : M →ₗ[R] M')
    (g : M' →ₗ[R] M'') : (b • g).comp (a • f) = (a * b) • g.comp f := by
  rw [LinearMap.smul_comp, LinearMap.comp_smul, smul_smul, mul_comm]

/-- A piece with its coefficient multiplied. -/
noncomputable def scaleTerm (c : SymPoly N ℤ) (T : LocalTerm N) : LocalTerm N := (c * T.coeff, T.pieces, T.dots)

/-- All stacks of a piece of the first list with one of the second. -/
noncomputable def stackTerms (L L' : List (LocalTerm N)) : List (LocalTerm N) :=
  L.flatMap fun T => L'.map (stackTerm T)

namespace IsPieceSum

variable {U : Set (ℝ × ℝ)} {Γ Γ' Γ'' : PlaneWeb} {L L' : List (LocalTerm N)}
  {φ φ' : StateSpace N ℤ Γ →ₗ[SymPoly N ℤ] StateSpace N ℤ Γ'}
  {ψ : StateSpace N ℤ Γ' →ₗ[SymPoly N ℤ] StateSpace N ℤ Γ''}

/-- No pieces give zero. -/
theorem nil : IsPieceSum U ([] : List (LocalTerm N))
    (0 : StateSpace N ℤ Γ →ₗ[SymPoly N ℤ] StateSpace N ℤ Γ') :=
  ⟨by simp, fun k => k.elim0, fun k => k.elim0, by simp⟩

/-- One more piece. -/
theorem cons {T : LocalTerm N} {W : FoamBetween Γ Γ'} (hd : HasInnerDots T)
    (hW : T.IsRealizedBy U W) (h : IsPieceSum U L φ) :
    IsPieceSum U (T :: L) (T.coeff • StateSpace.foamMap N ℤ W + φ) := by
  obtain ⟨hL, V, hV, rfl⟩ := h
  refine ⟨List.forall_mem_cons.2 ⟨hd, hL⟩, Fin.cons W V, Fin.cases hW hV, ?_⟩
  rw [sum_cons_get (a := T) (L := L) (c := fun S : LocalTerm N => S.coeff)
    (g := fun Z : FoamBetween Γ Γ' => StateSpace.foamMap N ℤ Z) (V := Fin.cons W V)]
  simp only [Fin.cons_zero, Fin.cons_succ]

/-- A piece and what remains. -/
theorem of_cons {T : LocalTerm N} (h : IsPieceSum U (T :: L) φ) :
    ∃ W φ₀, HasInnerDots T ∧ T.IsRealizedBy U W ∧ IsPieceSum U L φ₀ ∧
      φ = T.coeff • StateSpace.foamMap N ℤ W + φ₀ := by
  obtain ⟨hL, V, hV, rfl⟩ := h
  exact ⟨V 0, _, (List.forall_mem_cons.1 hL).1, hV 0,
    ⟨(List.forall_mem_cons.1 hL).2, fun k => V k.succ, fun k => hV k.succ, rfl⟩,
    sum_cons_get T L (fun S : LocalTerm N => S.coeff)
      (fun Z : FoamBetween Γ Γ' => StateSpace.foamMap N ℤ Z) V⟩

/-- One piece. -/
theorem single {T : LocalTerm N} {W : FoamBetween Γ Γ'} (hd : HasInnerDots T)
    (hW : T.IsRealizedBy U W) : IsPieceSum U [T] (T.coeff • StateSpace.foamMap N ℤ W) := by
  simpa using cons hd hW (nil (U := U) (Γ := Γ) (Γ' := Γ'))

/-- The lists give the sum. -/
theorem add (h : IsPieceSum U L φ) (h' : IsPieceSum U L' φ') :
    IsPieceSum U (L ++ L') (φ + φ') := by
  induction L generalizing φ with
  | nil =>
    obtain ⟨-, V, -, rfl⟩ := h
    simpa using h'
  | cons T L ih =>
    obtain ⟨W, φ₀, hd, hW, h₀, rfl⟩ := of_cons h
    rw [add_assoc]
    exact cons hd hW (ih h₀)

/-- A list of sums gives their sum. -/
theorem sum {n : ℕ} {K : Fin n → List (LocalTerm N)}
    {χ : Fin n → (StateSpace N ℤ Γ →ₗ[SymPoly N ℤ] StateSpace N ℤ Γ')}
    (h : ∀ i, IsPieceSum U (K i) (χ i)) :
    IsPieceSum U (List.ofFn K).flatten (∑ i, χ i) := by
  induction n with
  | zero => simpa using nil (U := U) (N := N) (Γ := Γ) (Γ' := Γ')
  | succ n ih =>
    rw [Fin.sum_univ_succ, List.ofFn_succ, List.flatten_cons]
    exact (h 0).add (ih fun i => h i.succ)

/-- Coefficients multiplied. -/
theorem smul (h : IsPieceSum U L φ) (c : SymPoly N ℤ) :
    IsPieceSum U (L.map (scaleTerm c)) (c • φ) := by
  induction L generalizing φ with
  | nil =>
    obtain ⟨-, V, -, rfl⟩ := h
    simpa using nil (U := U) (N := N) (Γ := Γ) (Γ' := Γ')
  | cons T L ih =>
    obtain ⟨W, φ₀, hd, hW, h₀, rfl⟩ := of_cons h
    rw [smul_add, smul_smul, List.map_cons]
    exact cons (T := scaleTerm c T) hd hW (ih h₀)

/-- The sign changed. -/
theorem neg (h : IsPieceSum U L φ) : IsPieceSum U (L.map (scaleTerm (-1))) (-φ) := by
  simpa using h.smul (-1)

/-- The stacks of the pieces give the composite when the middle web has no points on the edge of
the set but those below. -/
theorem comp_of_subset (h : IsPieceSum U L φ) (h' : IsPieceSum U L' ψ)
    (hsub : webSupport Γ' \ interior U ⊆ webSupport Γ \ interior U)
    (hcov : webSupport Γ \ U ⊆ webSupport Γ') :
    IsPieceSum U (stackTerms L L') (ψ.comp φ) := by
  induction L generalizing φ with
  | nil =>
    obtain ⟨-, V, -, rfl⟩ := h
    simpa [stackTerms] using nil (U := U) (N := N) (Γ := Γ) (Γ' := Γ'')
  | cons T L ih =>
    obtain ⟨W, φ₀, hd, hW, h₀, rfl⟩ := of_cons h
    rw [LinearMap.comp_add, stackTerms, List.flatMap_cons]
    refine add ?_ (ih h₀)
    clear ih h₀
    induction L' generalizing ψ with
    | nil =>
      obtain ⟨-, V, -, rfl⟩ := h'
      simpa using nil (U := U) (N := N) (Γ := Γ) (Γ' := Γ'')
    | cons S L' ih' =>
      obtain ⟨V, ψ₀, hSd, hV, h₁, rfl⟩ := of_cons h'
      rw [List.map_cons, LinearMap.add_comp]
      rw [smul_comp_smul, ← foamMap_stack]
      exact cons (hd.stackTerm hSd) (isRealizedBy_stack hW hV hd hSd hsub hcov) (ih' h₁)

/-- **The stacks of the pieces give the composite.** -/
theorem comp (h : IsPieceSum U L φ) (h' : IsPieceSum U L' ψ)
    (hsame : webSupport Γ' \ interior U = webSupport Γ \ interior U) :
    IsPieceSum U (stackTerms L L') (ψ.comp φ) :=
  comp_of_subset h h' hsame.le fun _ hx =>
    ((Set.ext_iff.1 hsame _).2 ⟨hx.1, fun hi => hx.2 (interior_subset hi)⟩).1

end IsPieceSum

end FloerLinks
