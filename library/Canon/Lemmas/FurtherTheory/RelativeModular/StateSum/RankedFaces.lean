/-
The chosen vectors at the faces of a complex with ranked vertices.
-/
import Canon.Lemmas.FurtherTheory.RelativeModular.StateSum.ComplexLabelling
import Canon.Lemmas.FurtherTheory.RelativeModular.StateSum.RankedLocality
import Canon.Lemmas.FurtherTheory.RelativeModular.StateSum.RankedSides

/-!
# The ranked vectors at the faces

With the higher end of every edge as its tail, the labelled graph of each tetrahedron of a complex
is ranked by its listing by rank. At a face one side splits and the other merges, at matched first
edges, so the chosen vectors of the two sides are dual; and they span on each side, as the chosen
bases do.

## Main definitions

* `SpineCalculus.TetComplex.rankedVertexFamily`: the chosen vectors of a tetrahedron.

## Main results

* `SpineCalculus.TetComplex.vertexPairing_rankedVertexFamily`: they are dual across a face.
* `SpineCalculus.TetComplex.exists_eq_sum_rankedVertexFamily`: they span.
* `SpineCalculus.TetComplex.modifiedSixJ_rankedVertexFamily`: the symbol of a tetrahedron.
-/

open CategoryTheory MonoidalCategory StringDiagram TuraevViro
open scoped Classical

universe w₁ w v u

namespace SpineCalculus

open PivotalCategoryB RelativeModular TensorCat TetrahedralLabelling

section Combinatorics

/-- Across an odd gluing that keeps the order of the places of a side, the chosen first edges are
matched and the two sides play opposite roles. -/
theorem partnerFirstEdge_placeTau {ρ₀ ρ₁ g : Equiv.Perm (Fin 4)} (hg : Equiv.Perm.sign g = -1)
    {p₀ p₁ : Fin 4} (hp : g (ρ₀ p₀) = ρ₁ p₁)
    (hv : ∀ q, g (ρ₀ (p₀.succAbove q)) = ρ₁ (p₁.succAbove q)) :
    isSplitPlace ρ₁ p₁ = !isSplitPlace ρ₀ p₀ ∧
      partnerFirstEdge g hg (placeTau ρ₀ p₀) = placeTau ρ₁ p₁ := by
  have hsm : g * (ρ₀ * splitPlaces p₀) * Equiv.swap 1 2 = ρ₁ * mergePlaces p₁ :=
    Equiv.ext fun i => by
      fin_cases i <;> simp [splitPlaces, mergePlaces, Equiv.swap_apply_def, hp, hv]
  have hms : g * (ρ₀ * mergePlaces p₀) * Equiv.swap 1 2 = ρ₁ * splitPlaces p₁ :=
    Equiv.ext fun i => by
      fin_cases i <;> simp [splitPlaces, mergePlaces, Equiv.swap_apply_def, hp, hv]
  have heven := Equiv.Perm.mem_alternatingGroup.1 (placeTau ρ₀ p₀).2
  have hpartner : Equiv.Perm.sign (g * (placeTau ρ₀ p₀).1 * Equiv.swap 1 2) = 1 := by
    simp [hg, heven]
  have hsplit : isSplitPlace ρ₁ p₁ = !isSplitPlace ρ₀ p₀ := by
    cases h₀ : isSplitPlace ρ₀ p₀
    · rw [show (placeTau ρ₀ p₀).1 = ρ₀ * mergePlaces p₀ by simp [placeTau, placePerm, h₀], hms]
        at hpartner
      rcases Int.units_eq_one_or (Equiv.Perm.sign ρ₁) with h | h <;>
        fin_cases p₁ <;> simp_all [isSplitPlace, sign_places]
    · rw [show (placeTau ρ₀ p₀).1 = ρ₀ * splitPlaces p₀ by simp [placeTau, placePerm, h₀], hsm]
        at hpartner
      rcases Int.units_eq_one_or (Equiv.Perm.sign ρ₁) with h | h <;>
        fin_cases p₁ <;> simp_all [isSplitPlace, sign_places]
  refine ⟨hsplit, Subtype.ext ?_⟩
  change g * placePerm ρ₀ p₀ * Equiv.swap 1 2 = placePerm ρ₁ p₁
  cases h₀ : isSplitPlace ρ₀ p₀
  · simp only [placePerm, hsplit, h₀, Bool.not_false, cond_true, cond_false]
    exact hms
  · simp only [placePerm, hsplit, h₀, Bool.not_true, cond_true, cond_false]
    exact hsm

end Combinatorics

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [MonoidalPreadditive C]
  [MonoidalLinear k C] {G : Type w₁} [AddCommGroup G]
  {𝒞 : G → ObjectProperty C} {X : Set G} {d b : C → k}

omit [PivotalCategoryB C] [MonoidalPreadditive C] [MonoidalLinear k C] [MonoidalCategory C]
  [RightRigidCategory C] in
/-- An expansion carried back along an equality of objects. -/
theorem eq_sum_of_comp_eqToHom {ι : Type*} {W Y Z : C} (h : Y = Z) (v : W ⟶ Y) (u : ι → (W ⟶ Z))
    (x : ι → k) (s : Finset ι) (hx : v ≫ eqToHom h = ∑ i ∈ s, x i • u i) :
    v = ∑ i ∈ s, x i • (u i ≫ eqToHom h.symm) := by
  subst h
  simpa using hx

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The theta pairing read along equal lists of ends. -/
theorem thetaPairing_congr_ends (I₀ : ObjectProperty C) (d : C → k) {e₁ e₂ e₃ f₁ f₂ f₃ : C × Bool}
    (h : [e₁, e₂, e₃] = [f₁, f₂, f₃]) (x : 𝟙_ C ⟶ rowObj (endRow id [e₁, e₂, e₃]))
    (y : 𝟙_ C ⟶ rowObj (endRow id [flipEnd e₃, flipEnd e₂, flipEnd e₁]))
    (h' : [flipEnd e₃, flipEnd e₂, flipEnd e₁] = [flipEnd f₃, flipEnd f₂, flipEnd f₁]) :
    thetaPairing k I₀ d (x ≫ eqToHom (congrArg (fun l => rowObj (endRow id l)) h))
        (y ≫ eqToHom (congrArg (fun l => rowObj (endRow id l)) h')) =
      thetaPairing k I₀ d x y := by
  simp only [List.cons.injEq, and_true] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  simp

section Expand

variable (hC : IsAmbidextrousSpherical k 𝒞 X d) {U A B : C}

/-- The chosen vectors span the vectors of a splitting side. -/
theorem exists_eq_sum_intoVector (h : HasBases hC U (A ⊗ B))
    (v : 𝟙_ C ⟶ rowObj (endRow id [(A, true), (B, true), (U, false)])) :
    ∃ c : ℕ → k, v = ∑ i ∈ Finset.range (baseCard hC U (A ⊗ B)), c i • intoVector hC U A B i := by
  let s := LinearEquiv.ofBijective
    (splitLastLinearMap (k := k) (A := A) (B := B) (D := (Uᘁ : C)) U) (bijective_splitLast U)
  refine ⟨fun i => hC.isTrivalentAmbidextrous.value h.1 (s v ≫ baseOut hC U (A ⊗ B) i),
    s.injective ?_⟩
  simp only [map_sum, map_smul]
  rw [sum_range_baseCard h]
  refine ((chosenBases hC U (A ⊗ B) h).expand_into (s v)).trans
    (Finset.sum_congr rfl fun i _ => ?_)
  rw [baseOut_eq h, ← baseInto_eq h]
  exact congrArg _ (splitLast_intoVector hC U A B i).symm

/-- The chosen vectors span the vectors of a merging side. -/
theorem exists_eq_sum_outVector (h : HasBases hC U (A ⊗ B))
    (v : 𝟙_ C ⟶ rowObj (endRow id [(U, true), (B, false), (A, false)])) :
    ∃ c : ℕ → k, v = ∑ i ∈ Finset.range (baseCard hC U (A ⊗ B)), c i • outVector hC U A B i := by
  let m := LinearEquiv.ofBijective
    (mergeVertexLinearMap (k := k) (A := A) (B := B) (Z := U) (Aᘁ : C) (Bᘁ : C))
    (bijective_mergeVertex _ _)
  refine ⟨fun i => hC.isTrivalentAmbidextrous.value h.1 (baseInto hC U (A ⊗ B) i ≫ m v),
    m.injective ?_⟩
  simp only [map_sum, map_smul]
  rw [sum_range_baseCard h]
  refine ((chosenBases hC U (A ⊗ B) h).expand_out (m v)).trans
    (Finset.sum_congr rfl fun i _ => ?_)
  rw [baseInto_eq h, ← baseOut_eq h]
  exact congrArg _ (mergeVertex_outVector hC U A B i).symm

end Expand

section Glue

/-- The chosen vector of a splitting side read at equal colours. -/
theorem intoVector_congr (hC : IsAmbidextrousSpherical k 𝒞 X d) {U U' A A' B B' : C} (hU : U = U')
    (hA : A = A') (hB : B = B') (r : ℕ) :
    intoVector hC U A B r =
      intoVector hC U' A' B' r ≫ eqToHom (by rw [hU, hA, hB]) := by
  subst hU hA hB
  simp

/-- The chosen vector of a merging side read at equal colours. -/
theorem outVector_congr (hC : IsAmbidextrousSpherical k 𝒞 X d) {U U' A A' B B' : C} (hU : U = U')
    (hA : A = A') (hB : B = B') (r : ℕ) :
    outVector hC U A B r =
      outVector hC U' A' B' r ≫ eqToHom (by rw [hU, hA, hB]) := by
  subst hU hA hB
  simp

variable (hC : IsAmbidextrousSpherical k 𝒞 X d) {ρ₀ ρ₁ g : Equiv.Perm (Fin 4)}
  {L₀ L₁ : TetrahedralLabelling C} {ℓ₀ ℓ₁ : Fin 4 → Fin 4 → C}

open IsRankedLabelling in
/-- The chosen vectors at the two sides of a gluing that keeps the order of the places and the
labels are dual. -/
theorem vertexPairing_rankedVectors (hg : Equiv.Perm.sign g = -1)
    (hL₀ : IsRankedLabelling ρ₀ ℓ₀ L₀) (hL₁ : IsRankedLabelling ρ₁ ℓ₁ L₁) {p₀ p₁ : Fin 4}
    (hp : g (ρ₀ p₀) = ρ₁ p₁) (hv : ∀ q, g (ρ₀ (p₀.succAbove q)) = ρ₁ (p₁.succAbove q))
    (hlabel : ∀ q q', q ≠ q' → placeLabel ρ₁ ℓ₁ (p₁.succAbove q) (p₁.succAbove q') =
      placeLabel ρ₀ ℓ₀ (p₀.succAbove q) (p₀.succAbove q'))
    {a : Fin 4} (ha : ρ₀ p₀ = a)
    (hflip : ∀ b (h : a ≠ b), L₁.edgeEnd (g a) (g b) (g.injective.ne h) =
      flipEnd (L₀.edgeEnd a b h))
    (hgen : ∀ b (h : a ≠ b), IsGenericSimple k 𝒞 X (L₀.edgeEnd a b h).1)
    {U A B : C} (hU : placeLabel ρ₀ ℓ₀ (p₀.succAbove 0) (p₀.succAbove 2) = U)
    (hA : placeLabel ρ₀ ℓ₀ (p₀.succAbove 0) (p₀.succAbove 1) = A)
    (hB : placeLabel ρ₀ ℓ₀ (p₀.succAbove 1) (p₀.succAbove 2) = B)
    (hbases : HasBases hC U (A ⊗ B)) (hA' : IsGenericSimple k 𝒞 X A)
    (hB' : IsGenericSimple k 𝒞 X B) (r r' : Fin 4 → ℕ)
    (hr : r a < baseCard hC U (A ⊗ B)) (hr' : r' (g a) < baseCard hC U (A ⊗ B))
    (τ : alternatingGroup (Fin 4)) (hτ : τ.1 0 = a) :
    vertexPairing (IsGenericSimple k 𝒞 X) d hg hflip (rankedVectors hC hL₀ r)
        (rankedVectors hC hL₁ r') τ hτ =
      if r a = r' (g a) then 1 else 0 := by
  subst ha hU hA hB
  rw [vertexPairing_eq_of_apply_zero_eq _ _ hC.isTrivalentAmbidextrous hgen
    (isSymmetrized_rankedVectors hC hL₀ r) (isSymmetrized_rankedVectors hC hL₁ r')
    (placeTau ρ₀ p₀) τ (placeTau_zero ρ₀ p₀) hτ]
  obtain ⟨hsplit, hpartner⟩ := partnerFirstEdge_placeTau hg hp hv
  rw [hp] at hr' ⊢
  unfold vertexPairing
  rw [rankedVectors_placeTau,
    L₁.vector_congr hpartner (rankedVectors hC hL₁ r'), rankedVectors_placeTau]
  cases h₀ : isSplitPlace ρ₀ p₀
  · rw [placeVector, placeVector, dif_neg (by simp [h₀]), dif_pos (by simp [hsplit, h₀]),
      intoVector_congr hC (hlabel 0 2 (by decide)) (hlabel 0 1 (by decide))
        (hlabel 1 2 (by decide))]
    simp only [Category.assoc, eqToHom_trans]
    exact (thetaPairing_congr_ends _ d (hL₀.ends_merge h₀).symm _ _
      (congrArg (fun l => (List.map flipEnd l).reverse) (hL₀.ends_merge h₀).symm)).trans
      (thetaPairing_outVector hbases hr hr')
  · rw [placeVector, placeVector, dif_pos (by simp [h₀]), dif_neg (by simp [hsplit, h₀]),
      outVector_congr hC (hlabel 0 2 (by decide)) (hlabel 0 1 (by decide)) (hlabel 1 2 (by decide))]
    simp only [Category.assoc, eqToHom_trans]
    exact (thetaPairing_congr_ends _ d (hL₀.ends_split h₀).symm _ _
      (congrArg (fun l => (List.map flipEnd l).reverse) (hL₀.ends_split h₀).symm)).trans
      (thetaPairing_intoVector hbases hA' hB' hr hr')

/-- The chosen vectors at a side span the vectors at its first edge. -/
theorem exists_eq_sum_placeVector (hL₀ : IsRankedLabelling ρ₀ ℓ₀ L₀) (p : Fin 4)
    {U A B : C} (hU : IsRankedLabelling.placeLabel ρ₀ ℓ₀ (p.succAbove 0) (p.succAbove 2) = U)
    (hA : IsRankedLabelling.placeLabel ρ₀ ℓ₀ (p.succAbove 0) (p.succAbove 1) = A)
    (hB : IsRankedLabelling.placeLabel ρ₀ ℓ₀ (p.succAbove 1) (p.succAbove 2) = B)
    (hbases : HasBases hC U (A ⊗ B)) (v : L₀.multiplicitySpace (placeTau ρ₀ p)) :
    ∃ x : ℕ → k, v = ∑ i ∈ Finset.range (baseCard hC U (A ⊗ B)),
      x i • placeVector hC hL₀ p i := by
  subst hU hA hB
  by_cases hs : isSplitPlace ρ₀ p = true
  · obtain ⟨x, hx⟩ := exists_eq_sum_intoVector hC hbases
      (v ≫ eqToHom (congrArg (fun l => rowObj (endRow id l)) (hL₀.ends_split hs)))
    refine ⟨x, (eq_sum_of_comp_eqToHom _ _ _ x _ hx).trans (Finset.sum_congr rfl fun i _ => ?_)⟩
    rw [placeVector, dif_pos hs]
  · obtain ⟨x, hx⟩ := exists_eq_sum_outVector hC hbases
      (v ≫ eqToHom (congrArg (fun l => rowObj (endRow id l))
        (hL₀.ends_merge (Bool.eq_false_iff.2 hs))))
    refine ⟨x, (eq_sum_of_comp_eqToHom _ _ _ x _ hx).trans (Finset.sum_congr rfl fun i _ => ?_)⟩
    rw [placeVector, dif_neg hs]

end Glue

namespace TetComplex

variable (K : TetComplex) (rk : K.Vertex ↪ ℕ)

omit [Category.{v} C] in
/-- With the higher ends as tails the labelled graphs are ranked by the listings by rank. -/
theorem isRankedLabelling_labelling (c : K.Edge → C) (t : K.Tet) :
    IsRankedLabelling (K.rankOrder rk t) (fun x y => c (K.edge t x y))
      (K.labelling (K.topEnd rk) (K.topEnd_mem rk) c t) := by
  refine ⟨fun x y _ => congrArg c (K.edge_symm t x y), fun a b h => ?_⟩
  refine Prod.ext rfl (decide_eq_decide.2 ?_)
  obtain ⟨-, -, hxy⟩ := oppositeEdge_ne a b h
  generalize (oppositeEdge a b).1 = x, (oppositeEdge a b).2 = y at hxy ⊢
  have hm := K.strictMono_rankOrder rk t
  have hlt : ∀ {x y}, (K.rankOrder rk t).symm x < (K.rankOrder rk t).symm y →
      rk (K.vertex t x) < rk (K.vertex t y) := fun {x y} h => by simpa using hm h
  have he := K.ends_edge t x y hxy
  constructor
  · intro hv
    rcases lt_trichotomy ((K.rankOrder rk t).symm y) ((K.rankOrder rk t).symm x) with h' | h' | h'
    · exact h'
    · exact absurd ((K.rankOrder rk t).symm.injective h').symm hxy
    · rw [K.topEnd_eq rk he (hlt h').le] at hv
      exact absurd (K.vertex_injective t hv) hxy
  · exact fun h' => (K.topEnd_eq rk (he.trans Sym2.eq_swap) (hlt h').le).symm

variable (hC : IsAmbidextrousSpherical k 𝒞 X d) (c : K.Edge → C)

/-- The chosen vectors of a tetrahedron, one number at each of its sides. -/
noncomputable def rankedVertexFamily (t : K.Tet) (r : Fin 4 → ℕ) :
    ∀ τ, (K.labelling (K.topEnd rk) (K.topEnd_mem rk) c t).multiplicitySpace τ :=
  rankedVectors hC (K.isRankedLabelling_labelling rk c t) r

/-- They are symmetrised. -/
theorem isSymmetrized_rankedVertexFamily (t : K.Tet) (r : Fin 4 → ℕ) :
    (K.labelling (K.topEnd rk) (K.topEnd_mem rk) c t).IsSymmetrized
      (K.rankedVertexFamily rk hC c t r) :=
  isSymmetrized_rankedVectors hC _ r

variable {A : RepresentativeSystem k 𝒞 X} {Φ : K.Colouring G}

/-- The colours of a tetrahedron in a state are generic simple. -/
theorem isGenericSimple_label {hb : IsStateSumWeight k 𝒞 X b} [DecidableEq C]
    (hc : c ∈ K.rankedStates rk (symbolSystem hC hb A) Φ) (e : K.Edge) :
    IsGenericSimple k 𝒞 X (c e) :=
  isGenericSimple_of_mem (A := A) (Fintype.mem_piFinset.1 hc e)

/-- In a state every side has chosen bases. -/
theorem hasBases_side {hb : IsStateSumWeight k 𝒞 X b} [DecidableEq C] (hΦ : Φ.IsAdmissible X)
    (hc : c ∈ K.rankedStates rk (symbolSystem hC hb A) Φ) (t : K.Tet) {x y z : Fin 4}
    (hxy : rk (K.vertex t x) < rk (K.vertex t y)) (hyz : rk (K.vertex t y) < rk (K.vertex t z)) :
    HasBases hC (c (K.edge t x z)) (c (K.edge t x y) ⊗ c (K.edge t y z)) := by
  have hne : ∀ {x y}, rk (K.vertex t x) < rk (K.vertex t y) → x ≠ y := fun h he => by
    subst he
    exact lt_irrefl _ h
  have hmem : ∀ {x y}, rk (K.vertex t x) < rk (K.vertex t y) →
      c (K.edge t x y) ∈ degreeLabels A (Φ.value (K.edge t x y) (K.vertex t y)) := fun {x y} h => by
    have := Fintype.mem_piFinset.1 hc (K.edge t x y)
    rwa [K.topEnd_eq rk (K.ends_edge t x y (hne h)) h.le] at this
  have hadd : Φ.value (K.edge t x y) (K.vertex t y) + Φ.value (K.edge t y z) (K.vertex t z) =
      Φ.value (K.edge t x z) (K.vertex t z) := by
    have h := Φ.value_add t z y x (hne hyz).symm (hne hxy).symm (hne (hxy.trans hyz)).symm
    rw [K.edge_symm t x z, K.edge_symm t y z, K.edge_symm t x y] at h
    rw [h, add_comm]
  refine hasBases_of_mem hC A ?_ (K.isGenericSimple_label rk hC c hc _) (hmem hxy) (hmem hyz)
  rw [hadd]
  exact hΦ _ _ (by rw [K.ends_edge t x z (hne (hxy.trans hyz))]; exact Sym2.mem_mk_right _ _)

/-- The chosen vectors on the two sides of a face are dual. -/
theorem vertexPairing_rankedVertexFamily {hb : IsStateSumWeight k 𝒞 X b} [DecidableEq C]
    (hΦ : Φ.IsAdmissible X) (hc : c ∈ K.rankedStates rk (symbolSystem hC hb A) Φ) (f : K.Face)
    (r r' : Fin 4 → ℕ)
    (hr : r (K.side (f, false)).2 < K.faceMult rk (symbolSystem hC hb A) c f)
    (hr' : r' (K.side (f, true)).2 < K.faceMult rk (symbolSystem hC hb A) c f)
    (τ : alternatingGroup (Fin 4)) (hτ : τ.1 0 = (K.side (f, false)).2) :
    vertexPairing (IsGenericSimple k 𝒞 X) d (K.sign_perm f)
        (K.isCoherent_labelling (K.topEnd rk) (K.topEnd_mem rk) c f)
        (K.rankedVertexFamily rk hC c (K.side (f, false)).1 r)
        (K.rankedVertexFamily rk hC c (K.side (f, true)).1 r') τ hτ =
      if r (K.side (f, false)).2 = r' (K.side (f, true)).2 then 1 else 0 := by
  have hmono := K.strictMono_sideVertex rk (K.side (f, false)).1 (K.side (f, false)).2
  have hne := K.sideVertex_ne rk (K.side (f, false)).1 (K.side (f, false)).2
  have hsv : ∀ q, K.perm f (K.sideVertex rk (K.side (f, false)).1 (K.side (f, false)).2 q) =
      K.sideVertex rk (K.side (f, true)).1 (K.side (f, true)).2 q := fun q => by
    refine (congrFun (K.sideVertex_eq rk (v := fun q => K.perm f
      (K.sideVertex rk (K.side (f, false)).1 (K.side (f, false)).2 q)) (fun q => ?_)
      fun q q' hq => ?_) q).symm
    · rw [← K.perm_apex]
      exact (K.perm f).injective.ne (hne q)
    · change rk _ < rk _
      rw [K.vertex_perm f _ (hne q), K.vertex_perm f _ (hne q')]
      exact hmono hq
  refine (vertexPairing_rankedVectors hC (K.sign_perm f)
    (K.isRankedLabelling_labelling rk c _) (K.isRankedLabelling_labelling rk c _)
    (p₀ := (K.rankOrder rk (K.side (f, false)).1).symm (K.side (f, false)).2)
    (p₁ := (K.rankOrder rk (K.side (f, true)).1).symm (K.side (f, true)).2)
    (by simp [K.perm_apex]) hsv (fun q q' h => ?_) (Equiv.apply_symm_apply _ _) _
    (fun _ _ => K.isGenericSimple_label rk hC c hc _) rfl rfl rfl
    (K.hasBases_side rk hC c hΦ hc _ (hmono (show (0 : Fin 3) < 1 by decide))
      (hmono (show (1 : Fin 3) < 2 by decide)))
    (K.isGenericSimple_label rk hC c hc _) (K.isGenericSimple_label rk hC c hc _) r r' hr
    ((K.perm_apex f).symm ▸ hr') τ hτ).trans ?_
  · change c (K.edge _ (K.sideVertex rk _ _ q) (K.sideVertex rk _ _ q')) =
      c (K.edge _ (K.sideVertex rk _ _ q) (K.sideVertex rk _ _ q'))
    rw [← hsv, ← hsv]
    exact congrArg c (K.edge_perm f _ _ ((K.rankOrder rk _).injective.ne
      (Fin.succAbove_right_injective.ne h)) (hne q) (hne q'))
  · rw [K.perm_apex]

/-- The chosen vectors span the symmetrised vectors on a side. -/
theorem exists_eq_sum_rankedVertexFamily {hb : IsStateSumWeight k 𝒞 X b} [DecidableEq C]
    (hΦ : Φ.IsAdmissible X) (hc : c ∈ K.rankedStates rk (symbolSystem hC hb A) Φ) (t : K.Tet)
    (a : Fin 4) {z : ∀ τ, (K.labelling (K.topEnd rk) (K.topEnd_mem rk) c t).multiplicitySpace τ}
    (hz : (K.labelling (K.topEnd rk) (K.topEnd_mem rk) c t).IsSymmetrized z) :
    ∃ x : ℕ → k, ∀ τ, τ.1 0 = a → z τ =
      ∑ i ∈ Finset.range (K.sideMult rk (symbolSystem hC hb A) c t a),
        x i • K.rankedVertexFamily rk hC c t (fun _ => i) τ := by
  obtain ⟨x, hx⟩ := exists_eq_sum_placeVector hC (K.isRankedLabelling_labelling rk c t)
    ((K.rankOrder rk t).symm a) rfl rfl rfl
    (K.hasBases_side rk hC c hΦ hc t
      (K.strictMono_sideVertex rk t a (show (0 : Fin 3) < 1 by decide))
      (K.strictMono_sideVertex rk t a (show (1 : Fin 3) < 2 by decide)))
    (z (placeTau (K.rankOrder rk t) ((K.rankOrder rk t).symm a)))
  have hτa : (placeTau (K.rankOrder rk t) ((K.rankOrder rk t).symm a)).1 0 = a := by
    rw [placeTau_zero, Equiv.apply_symm_apply]
  refine ⟨x, fun τ hτ => ?_⟩
  rw [hz.eq_carry (k := k) _ τ (hτ.trans hτa.symm), hx, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, (K.isSymmetrized_rankedVertexFamily rk hC c t fun _ => i).eq_carry
    (k := k) _ τ (hτ.trans hτa.symm)]
  exact congrArg (fun v => x i • (TetrahedralLabelling.carry _ _ _ _) v)
    (rankedVectors_placeTau hC _ (fun _ => i) _).symm

/-- The modified 6j-symbol at the chosen vectors is the scalar symbol of the tetrahedron. -/
theorem modifiedSixJ_rankedVertexFamily {hb : IsStateSumWeight k 𝒞 X b} [DecidableEq C]
    (hc : c ∈ K.rankedStates rk (symbolSystem hC hb A) Φ) (r : K.Face → ℕ) (t : K.Tet) :
    (K.labelling (K.topEnd rk) (K.topEnd_mem rk) c t).modifiedSixJ k (IsGenericSimple k 𝒞 X) d
        (K.rankedVertexFamily rk hC c t fun a => r (K.faceOf t a)) =
      K.tetSymbol rk (symbolSystem hC hb A) c r t :=
  modifiedSixJ_rankedVectors hC (K.isRankedLabelling_labelling rk c t)
    (fun _ _ _ => K.isGenericSimple_label rk hC c hc _) _

end TetComplex

end SpineCalculus
