/-
The colour of a coupon of a dual graph from the weights on its lines.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Dual.OfTriangulation
import Canon.Lemmas.FurtherTheory.Ribbonisation.Proofs.Evaluation
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.DualShape
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.OwnerWeights.Step
import Canon.Lemmas.Triangulation.CofaceBound

/-!
# The coupons of a dual graph take the weights of their lines

When the disc dual to every edge puts its weight `ψⁿ` on a line at its boundary and every line gives
its weights to a coupon at one of its ends, the coupons have the colours of a dual graph.

## Main results

* `FurtherNotions.DualGraph.ownerExponent_eq`: the exponents at the edges of a tetrahedron.
* `FurtherNotions.DualGraph.couponLabel_edgeExponents`: the colour of a coupon with these exponents.
* `FurtherNotions.DualGraph.arrow_snd_map_eq_tetrahedronLabel`: it takes the weights of its lines.
-/

open BordismB CategoryTheory MonoidalCategory RibbonGraphB DefectTQFT
  DefectTQFT.SpecialOrbifoldDatum FieldTheoryResults.Orbifold FurtherTheory.Orbifold

noncomputable section

universe w v u

namespace FurtherNotions.DualGraph

/-! ### Exponents -/

/-- The exponents at the edges of a tetrahedron, if its coupon takes weights with the exponents
`x i` from the line of the face without the vertex `i`. -/
def edgeExponents (x : Fin 4 → Fin 3 → ℕ) : Fin 4 → Fin 4 → ℕ :=
  ∑ i, ∑ a, edgeExponent (edgeStart i a) (edgeEnd i a) (x i a)

/-- The vertices of the edge of a region beside a line are in their order. -/
theorem edgeStart_lt_edgeEnd (i : Fin 4) (a : Fin 3) : edgeStart i a < edgeEnd i a := by
  revert i a
  decide

/-- The edge of a region beside the line of a face. -/
theorem face_face {X : Type*} [TopologicalSpace X] {T : TriangulationB X} (s : T.Simplex 3)
    (i : Fin 4) (a : Fin 3) : (s.face i).face (![1, 2, 0] a) =
      s.edge (edgeStart i a) (edgeEnd i a) (edgeStart_lt_edgeEnd i a) := by
  refine Subtype.ext (Finset.eq_of_subset_of_card_le (fun v hv => ?_) ?_).symm
  · have hd : ∀ (i : Fin 4) (a : Fin 3) (j : Fin 4), (j = edgeStart i a ∨ j = edgeEnd i a) →
        j ≠ i.succAbove (![1, 2, 0] a) ∧ j ≠ i := by decide
    have h : ∀ j, (j = edgeStart i a ∨ j = edgeEnd i a) →
        s.vertex j ∈ ((s.face i).face (![1, 2, 0] a)).1 := fun j hj =>
      Finset.mem_erase.2 ⟨fun e => (hd i a j hj).1
        (s.vertex.injective (e.trans (s.vertex_face i _))), Finset.mem_erase.2
          ⟨fun e => (hd i a j hj).2 (s.vertex.injective e), Finset.orderEmbOfFin_mem _ _ _⟩⟩
    rcases Finset.mem_insert.1 hv with rfl | hv
    · exact h _ (Or.inl rfl)
    · rw [Finset.mem_singleton.1 hv]
      exact h _ (Or.inr rfl)
  · rw [((s.face i).face (![1, 2, 0] a)).2.2, (s.edge _ _ (edgeStart_lt_edgeEnd i a)).2.2]

variable {S S' : BordismB.ExtendedSurface} {W : BordismB S.surface S'.surface}
  {τ : OrderedTriangulation S.surface} {τ' : OrderedTriangulation S'.surface}

open Classical in
/-- **The tetrahedra own the weights of their lines**: if the weight of the edge `e` is on the line
of the triangle `f e` and the coupon of the tetrahedron `a F` takes the weights on the line of the
triangle `F`, then `a (f e)` owns the weight of `e`. -/
theorem ownerExponent_eq (t : BordismTriangulation W τ τ')
    {f : t.toTriangulation.Simplex 1 → t.toTriangulation.Simplex 2} (hf : ∀ e, e.1 ⊆ (f e).1)
    {a : t.toTriangulation.Simplex 2 → t.toTriangulation.Simplex 3} (ha : ∀ F, F.1 ⊆ (a F).1)
    (s : t.toTriangulation.Simplex 3) :
    ownerExponent t (fun e => a (f e)) s = edgeExponents fun i =>
      if a (s.face i) = s then lineExponent t f (s.face i) else 0 := by
  funext p q
  simp only [edgeExponents, Finset.sum_apply]
  by_cases hpq : p < q
  · set e := s.edge p q hpq with he
    have key : ∀ i b, edgeExponent (edgeStart i b) (edgeEnd i b)
        ((if a (s.face i) = s then lineExponent t f (s.face i) else 0) b) p q =
        if (p = edgeStart i b ∧ q = edgeEnd i b) ∧ a (f e) = s ∧ f e = s.face i then
          dualWeight t e.1 else 0 := fun i b => by
      unfold edgeExponent
      by_cases h : p = edgeStart i b ∧ q = edgeEnd i b
      · have e' : (s.face i).face (![1, 2, 0] b) = e := by
          rw [face_face, he]
          obtain ⟨rfl, rfl⟩ := h
          rfl
        by_cases h' : f e = s.face i <;> by_cases h'' : a (s.face i) = s <;>
          simp [h, h', h'', lineExponent, e']
      · simp [h]
    simp only [key]
    by_cases h : a (f e) = s
    · obtain ⟨i, hi⟩ := TriangulationB.Simplex.exists_face_eq (h ▸ ha (f e) : (f e).1 ⊆ s.1)
      obtain ⟨b, hb⟩ : ∃ b, p = edgeStart i b ∧ q = edgeEnd i b := by
        have hv : ∀ j, (j = p ∨ j = q) → j ≠ i := fun j hj hji => by
          have : s.vertex j ∈ (s.face i).1 := hi ▸ hf e (by
            rcases hj with rfl | rfl <;> simp [he, TriangulationB.Simplex.edge])
          exact (Finset.mem_erase.1 this).1 (by rw [hji])
        have hd : ∀ p q i : Fin 4, p < q → p ≠ i → q ≠ i →
            ∃ b, p = edgeStart i b ∧ q = edgeEnd i b := by decide
        exact hd p q i hpq (hv p (Or.inl rfl)) (hv q (Or.inr rfl))
      rw [Finset.sum_eq_single i, Finset.sum_eq_single b]
      · rw [if_pos ⟨hb, h, hi.symm⟩, ownerExponent, dif_pos hpq, psiExponent, if_pos h]
      · intro b' _ hb'
        refine if_neg fun h' => hb' ?_
        have hd : ∀ (i : Fin 4) (b b' : Fin 3), edgeStart i b = edgeStart i b' →
            edgeEnd i b = edgeEnd i b' → b' = b := by decide
        exact hd i b b' (hb.1.symm.trans h'.1.1) (hb.2.symm.trans h'.1.2)
      · simp
      · exact fun j _ hj => Finset.sum_eq_zero fun b _ => if_neg fun h' =>
          hj (s.face_injective (h'.2.2.symm.trans hi.symm))
      · simp
    · rw [ownerExponent, dif_pos hpq, psiExponent, if_neg h]
      simp [h]
  · rw [ownerExponent, dif_neg hpq]
    refine (Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun b _ => if_neg fun h => hpq ?_).symm
    rw [h.1, h.2]
    exact edgeStart_lt_edgeEnd i b

/-! ### Colours -/

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} {D : SpecialOrbifoldDatum k θ}

variable (D) in
/-- **The colour of a coupon with the exponents of its lines** is the coupon between the weights of
the lines. -/
theorem couponLabel_edgeExponents (ε : ℤˣ) (x : Fin 4 → Fin 3 → ℕ) :
    couponLabel D ε (edgeExponents x) = orientedCoupon D ε ![x 2, x 0] ![x 1, x 3] := by
  have h0 : couponLabel D ε 0 = orientedCoupon D ε 0 0 := by
    simp [couponLabel, lowRow, highRow, Row.single_zero]
  rw [← zero_add (edgeExponents x), edgeExponents]
  simp only [Fin.sum_univ_four, Fin.sum_univ_three, ← add_assoc, couponLabel_add_edge]
  rw [h0]
  simp only [insertOnLeg_regionWeight, show ((1 : Fin 4) = 0 ∨ (1 : Fin 4) = 2) = False by decide,
    show ((3 : Fin 4) = 0 ∨ (3 : Fin 4) = 2) = False by decide, true_or, or_true, if_true, if_false]
  congr 1 <;> (funext p a; fin_cases p <;> fin_cases a <;> simp [Row.single, legPos])

variable (D) in
/-- The weights of a line are invertible. -/
instance isIso_lineWeight (x : Fin 3 → ℕ) : IsIso (lineWeight D x : D.T ⟶ D.T) := by
  have h : ∀ a, IsUnit (regionWeight D a ^ x a) := fun a =>
    (isUnit_iff_isIso _).2 (isIso_regionWeight_pow D a (x a))
  exact (isUnit_iff_isIso _).1 (((h 0).mul (h 1)).mul (h 2))

/-- **A coupon takes the automorphisms of its lines**, those of the lines below inverted. -/
theorem arrow_snd_map {Γ : RibbonGraphB} {A : Fin Γ.ribbons → IsoGraph (𝟭 C)} {c : Fin Γ.coupons}
    {ε : ℤˣ} {x : Fin 4 → Fin 3 → ℕ} {φ : Fin 4 → (D.T ≅ D.T)}
    (hφ : ∀ i, (φ i).hom = lineWeight D (x i))
    (hA : ∀ top, (Γ.legs c top).map (Γ.legColour A !top) = (legFaces ε top).map fun i =>
      ⟨D.T, D.T, if top then φ i else (φ i).symm⟩)
    (g : Γ.baseColour A c false ⟶ Γ.baseColour A c true)
    (hg : Arrow.mk (IsoGraph.fst.map g) =
      if ε = 1 then Arrow.mk D.alpha else Arrow.mk D.alphaBar) :
    Arrow.mk (IsoGraph.snd.map g) = Arrow.mk (couponLabel D ε (edgeExponents x)) := by
  have e : ∀ top, Γ.baseColour A c top = _ := fun top => congrArg RibbonGraphB.tensorList (hA top)
  have h₁ := Gauge.arrow_mk_map_eqToHom (IsoGraph.fst (F := 𝟭 C)) (e false) (e true) g
  have h₂ := Gauge.arrow_mk_map_eqToHom (IsoGraph.snd (F := 𝟭 C)) (e false) (e true) g
  rw [couponLabel_edgeExponents, ← h₂]
  rcases Int.units_eq_one_or ε with rfl | rfl
  · refine congrArg Arrow.mk ((Gauge.snd_map_pair _ _ _ _ _ (f := D.alpha) ?_).trans ?_)
    · exact Arrow.mk_injective _ _ (h₁.trans (hg.trans (if_pos rfl)))
    · simp [orientedCoupon, weightedCoupon, rowWeight, hφ]
      rfl
  · refine congrArg Arrow.mk ((Gauge.snd_map_pair _ _ _ _ _ (f := D.alphaBar) ?_).trans ?_)
    · exact Arrow.mk_injective _ _ (h₁.trans (hg.trans (if_neg (by decide))))
    · simp [orientedCoupon, weightedCoupon, rowWeight, hφ]
      rfl

variable {t : BordismTriangulation W τ τ'}
  {G : DGGPR.CobordismGraph (S := D.dualSurface S τ) (S' := D.dualSurface S' τ') W}
  {line : Fin G.diagram.graph.ribbons ≃ t.toTriangulation.Simplex 2}
  {point : Fin G.diagram.graph.coupons ≃ t.toTriangulation.Simplex 3}

open Classical in
/-- **A coupon that takes the weights of its lines has the colour of a dual graph.** -/
theorem arrow_snd_map_eq_tetrahedronLabel (hG : IsDualShape t G line point)
    {f : t.toTriangulation.Simplex 1 → t.toTriangulation.Simplex 2} (hf : ∀ e, e.1 ⊆ (f e).1)
    {a : t.toTriangulation.Simplex 2 → t.toTriangulation.Simplex 3} (ha : ∀ F, F.1 ⊆ (a F).1)
    {c : Fin G.diagram.graph.coupons} {A : Fin G.diagram.graph.ribbons → IsoGraph (𝟭 C)}
    (hA : ∀ top, ∀ b ∈ G.diagram.graph.legs c top, A b.1 = ⟨D.T, D.T,
      if a (line b.1) = point c then
        let φ := asIso (lineWeight D (lineExponent t f (line b.1)) : D.T ⟶ D.T)
        if top then φ else φ.symm
      else Iso.refl _⟩)
    (g : G.diagram.graph.baseColour A c false ⟶ G.diagram.graph.baseColour A c true)
    (hg : Arrow.mk (IsoGraph.fst.map g) =
      if t.sign (point c) = 1 then Arrow.mk D.alpha else Arrow.mk D.alphaBar) :
    Arrow.mk (IsoGraph.snd.map g) = D.tetrahedronLabel t (fun e => a (f e)) (point c) := by
  rw [tetrahedronLabel_eq, ownerExponent_eq t hf ha]
  let φ (F : t.toTriangulation.Simplex 2) : D.T ≅ D.T :=
    if a F = point c then asIso (lineWeight D (lineExponent t f F) : D.T ⟶ D.T) else Iso.refl _
  refine arrow_snd_map (φ := fun i => φ ((point c).face i)) (fun i => ?_) (fun top => ?_) g hg
  · dsimp only [φ]
    split_ifs
    exacts [rfl, (lineWeight_zero D).symm]
  · refine Eq.trans ?_ ((congrArg (List.map fun F => (⟨D.T, D.T,
      if top then φ F else (φ F).symm⟩ : IsoGraph (𝟭 C))) (hG.legs c top).1).trans List.map_map)
    rw [List.map_map]
    refine List.map_congr_left fun b hb => ?_
    refine (if_pos ((hG.legs c top).2 b hb)).trans ((hA top b hb).trans ?_)
    dsimp only [φ, Function.comp]
    split_ifs <;> rfl

end FurtherNotions.DualGraph

end
