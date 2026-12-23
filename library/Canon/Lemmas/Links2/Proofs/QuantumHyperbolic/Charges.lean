/-
The listings and the charges of the cyclic state sum, compared with branchings and integral charges.
-/
import Canon.Lemmas.TuraevViro.EdgeClasses
import Canon.QuantumHyperbolic.StateSum.Proofs.Cyclic.StateSumBridge

/-!
# Branchings and charges of the cyclic state sum

The proofs about quantum hyperbolic invariants work with the complex of tetrahedra of a
triangulation, with listings of the vertices of its tetrahedra and with charges modulo `N`. The
listings are the branchings of the triangulation. For odd `N` the charges modulo `N` are the
residues of the integral charges: by the part of Neumann's theorem that the library proves, two
charges modulo `N` differ by values on the edges, and such a difference lifts to even integers.

## Main statements

* `Published2.Links.QuantumHyperbolic.isListing_iff`: listings and branchings.
* `Published2.Links.QuantumHyperbolic.isChargeMod_iff`: charges modulo `N` and integral charges.
-/

noncomputable section

open Finset SpineCalculus QuantumHyperbolic TuraevViro Dilogarithm
open scoped Classical Manifold

universe u

namespace Published2.Links.QuantumHyperbolic

section Triangulation

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) 1 M] {L : Set M} {H : HTriangulation M L}
  {o : Manifold.Orientation (𝓡 3) M} {π : H.tri.Tet → Equiv.Perm (Fin 4)}

/-- Listings of the vertices of the tetrahedra of the complex of a triangulation are branchings of
the triangulation: the listing `ℓ` of positions gives a vertex its place. -/
theorem isListing_iff (hπ : H.tri.IsPositiveNumbering o π) (ℓ : H.tri.Tet → Equiv.Perm (Fin 4)) :
    (toTetComplex H hπ).IsListing ℓ ↔ IsBranching H.tri fun t => (π t * ℓ t)⁻¹ := by
  refine forall_congr' fun f => (π (H.tri.side (f, false)).1).forall_congr fun b =>
    (π (H.tri.side (f, false)).1).forall_congr fun c =>
      imp_congr (not_congr (Equiv.eq_symm_apply _)) <|
        imp_congr (not_congr (Equiv.eq_symm_apply _)) <| iff_congr Iff.rfl ?_
  have key : ∀ d, (ℓ (H.tri.side (f, false)).1).symm d =
      (π (H.tri.side (f, false)).1 * ℓ (H.tri.side (f, false)).1)⁻¹
        (π (H.tri.side (f, false)).1 d) := fun d =>
    congrArg (ℓ (H.tri.side (f, false)).1).symm
      ((π (H.tri.side (f, false)).1).symm_apply_apply d).symm
  rw [← key, ← key]
  rfl

end Triangulation

section Types

/-- A sum over the edges of a tetrahedron, as three pairs of opposite edges. -/
theorem sum_tetEdge {A : Type*} [AddCommMonoid A] (F : TetEdge → A) (σ : Equiv.Perm (Fin 4)) :
    ∑ s, F s = F ⟨{σ 0, σ 1}, card_pair (σ.injective.ne (by decide))⟩ +
        F ⟨{σ 2, σ 3}, card_pair (σ.injective.ne (by decide))⟩ +
      (F ⟨{σ 1, σ 2}, card_pair (σ.injective.ne (by decide))⟩ +
        F ⟨{σ 0, σ 3}, card_pair (σ.injective.ne (by decide))⟩) +
      (F ⟨{σ 0, σ 2}, card_pair (σ.injective.ne (by decide))⟩ +
        F ⟨{σ 1, σ 3}, card_pair (σ.injective.ne (by decide))⟩) := by
  have h : ∀ a b h, TetEdge.map σ (.mk' a b h) =
      ⟨{σ a, σ b}, card_pair (σ.injective.ne h)⟩ := fun a b h =>
    Subtype.ext (by simp [TetEdge.map, TetEdge.mk'])
  rw [← Equiv.sum_comp (TetEdge.map σ), univ_tetEdge]
  repeat rw [sum_insert (by decide)]
  rw [sum_singleton]
  simp only [h]
  abel

/-- The change of charges modulo `N` by values on the edges is the residue of the integral change
by their representatives. -/
theorem cast_edgeVector {K : TetComplex} (ℓ : K.Tet → Equiv.Perm (Fin 4)) {N : ℕ} [NeZero N]
    (l : K.Edge → ZMod N) (t : K.Tet) (i : Fin 3) :
    ZMod.castHom (dvd_zero N) (ZMod N) (K.edgeVector ℓ 0 (fun E => ((l E).val : ZMod 0)) t i) =
      K.edgeVector ℓ N l t i := by
  have h : ZMod.castHom (dvd_zero N) (ZMod N) (K.listSign ℓ 0 t) = K.listSign ℓ N t := by
    simp only [TetComplex.listSign, orient]
    split_ifs <;> simp
  have h0 : ∀ x : ZMod N, ZMod.castHom (dvd_zero N) (ZMod N) (x.val : ZMod 0) = x := fun x => by
    rw [map_natCast, ZMod.natCast_zmod_val]
  simp only [TetComplex.edgeVector, TetComplex.typeValue, map_mul, map_sub, map_add, h, map_ofNat,
    h0]

/-- A value on the edges that is alike on opposite edges is given by its three types. -/
theorem eq_typeCharge {K : TetComplex} (ℓ : K.Tet → Equiv.Perm (Fin 4)) {A : Type*}
    {c : K.Tet → Fin 4 → Fin 4 → A} (hsymm : ∀ t a b, a ≠ b → c t b a = c t a b)
    (hopp : ∀ (t : K.Tet) (τ : Equiv.Perm (Fin 4)), c t (τ 0) (τ 1) = c t (τ 2) (τ 3)) (t : K.Tet)
    {i j : Fin 4} (h : i ≠ j) :
    c t i j = K.typeCharge ℓ c t (pairIndex ((ℓ t).symm i) ((ℓ t).symm j)) := by
  obtain ⟨p, rfl⟩ := (ℓ t).surjective i
  obtain ⟨q, rfl⟩ := (ℓ t).surjective j
  have hpq : p ≠ q := fun e => h (e ▸ rfl)
  have h23 : c t (ℓ t 2) (ℓ t 3) = c t (ℓ t 0) (ℓ t 1) := (hopp t (ℓ t)).symm
  have h03 : c t (ℓ t 0) (ℓ t 3) = c t (ℓ t 1) (ℓ t 2) := by
    simpa [Equiv.trans_apply, Equiv.swap_apply_def] using
      hopp t (((Equiv.swap 2 3).trans (Equiv.swap 1 3)).trans (ℓ t))
  have h13 : c t (ℓ t 1) (ℓ t 3) = c t (ℓ t 0) (ℓ t 2) := by
    simpa [Equiv.trans_apply, Equiv.swap_apply_def] using
      (hopp t ((Equiv.swap 1 2).trans (ℓ t))).symm
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  have key : ∀ p q : Fin 4, p < q → c t (ℓ t p) (ℓ t q) = K.typeCharge ℓ c t (pairIndex p q) := by
    intro p q hpq
    fin_cases p <;> fin_cases q <;> simp [TetComplex.typeCharge, pairIndex, h23, h03, h13] at hpq ⊢
  rcases lt_or_gt_of_ne hpq with hlt | hlt
  · exact key p q hlt
  · rw [hsymm t _ _ h.symm, key q p hlt]
    exact congrArg _ ((show ∀ p q : Fin 4, pairIndex q p = pairIndex p q by decide) p q)

/-- Values on the types whose pairing with the edges vanishes do not change a pairing. -/
theorem edgePairing_congr {K : TetComplex} {ℓ : K.Tet → Equiv.Perm (Fin 4)}
    {a b v : K.Tet → Fin 3 → ℤ} {F : K.Edge → ℤ} (h : ∀ t i, a t i = b t i + v t i)
    (hv : K.edgePairing ℓ v F = 0) : K.edgePairing ℓ a F = K.edgePairing ℓ b F := by
  rw [← add_zero (K.edgePairing ℓ b F), ← hv]
  simp only [TetComplex.edgePairing, h, add_smul, sum_add_distrib]

/-- The pair of opposite edges to which an edge of a tetrahedron belongs: `01|23`, `12|03`,
`02|13`. -/
def edgeType (s : TetEdge) : Fin 3 :=
  if s.1 = {0, 1} ∨ s.1 = {2, 3} then 0 else if s.1 = {1, 2} ∨ s.1 = {0, 3} then 1 else 2

/-- The pair of opposite edges to which the image of an edge belongs. -/
theorem edgeType_map (σ : Equiv.Perm (Fin 4)) {a b : Fin 4} (h : a ≠ b) :
    edgeType (.map σ ⟨{a, b}, card_pair h⟩) = pairIndex (σ a) (σ b) := by
  have key : ∀ a b : Fin 4, ∀ h : a ≠ b, edgeType ⟨{a, b}, card_pair h⟩ = pairIndex a b := by
    unfold edgeType
    decide
  rw [← key (σ a) (σ b) (σ.injective.ne h)]
  exact congrArg _ (Subtype.ext (by simp [TetEdge.map]))

/-- Opposite edges belong to the same pair. -/
theorem edgeType_eq_of_disjoint (σ : Equiv.Perm (Fin 4)) {s s' : TetEdge} (h : Disjoint s.1 s'.1) :
    edgeType (.map σ s) = edgeType (.map σ s') := by
  have key : ∀ s s' : TetEdge, Disjoint s.1 s'.1 → edgeType s = edgeType s' := by
    unfold edgeType
    decide
  exact key _ _ ((disjoint_image σ.injective).2 h)

/-- The three edges at a vertex belong to the three pairs. -/
theorem sum_edgeType {A : Type*} [AddCommMonoid A] (σ : Equiv.Perm (Fin 4)) (g : Fin 3 → A)
    (a : Fin 4) :
    ∑ s ∈ univ.filter (fun s : TetEdge => a ∈ s.1), g (edgeType (.map σ s)) = g 0 + g 1 + g 2 := by
  have h := fun p q (hpq : p ≠ q) => edgeType_map σ (σ.symm.injective.ne hpq)
  rw [sum_filter, sum_tetEdge _ σ.symm]
  simp only [h 0 1 (by decide), h 2 3 (by decide), h 1 2 (by decide), h 0 3 (by decide),
    h 0 2 (by decide), h 1 3 (by decide), mem_insert, mem_singleton, Equiv.eq_symm_apply,
    Equiv.apply_symm_apply]
  generalize σ a = p
  fin_cases p <;> simp [pairIndex]

end Types

section Charges

variable {W : Type u} [TopologicalSpace W] [T2Space W] {L : Set W} {x₀ : W}
  {ρ : FundamentalGroup W x₀ →* PSL2} (T : DTriangulation W L ρ) (hL : IsTameLink L)
  {M : Type} [TopologicalSpace M] (e : W ≃ₜ M)
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M]
  {o : Manifold.Orientation (𝓡 3) M}
  {π : (modelHTriangulation T hL e).tri.Tet → Equiv.Perm (Fin 4)}
  (hπ : (modelHTriangulation T hL e).tri.IsPositiveNumbering o π)

/-- The residues of an integral charge are a charge modulo `N`. -/
theorem isChargeMod_of_isIntegralCharge {N : ℕ} {c : T.tri.Tet → Fin 4 → Fin 4 → ZMod N}
    {d : T.tri.Tet → TetEdge → ℤ} (hd : IsIntegralCharge T.tri T.H d)
    (h : ∀ t i j (h : i ≠ j), c t i j = d t ⟨{π t i, π t j}, card_pair ((π t).injective.ne h)⟩) :
    (toTetComplex _ hπ).IsChargeMod N c := by
  let T' : DTriangulation W L ρ := { T with charge := d, isIntegralCharge := hd }
  have h' := isChargeMod_chargeResidue T' hL e (π := π) (hπ := hπ) (N := N)
  have hc : ∀ t i j, i ≠ j → c t i j = chargeResidue hL e T' π N t i j := fun t i j hij =>
    (h t i j hij).trans (congrArg Int.cast
      (chargeBetween_eq (H := modelHTriangulation T' hL e) (π := π) d t hij).symm)
  refine ⟨fun t a b hab => ?_, fun t τ => ?_, fun E => ?_⟩
  · rw [hc t a b hab, hc t b a hab.symm]
    exact h'.1 t a b hab
  · have h4 := fun i j (hij : i ≠ j) => hc t (τ i) (τ j) (τ.injective.ne hij)
    rw [h4 0 1 (by decide), h4 2 3 (by decide), h4 0 2 (by decide), h4 0 3 (by decide)]
    exact h'.2.1 t τ
  · refine Eq.trans (sum_congr rfl fun x hx => ?_) (h'.2.2 E)
    exact hc x.1 x.2.1 x.2.2 (mem_filter.1 hx).2.1.ne

/-- The total of a charge at an edge, as a pairing. -/
theorem sum_edge_eq (d : T.tri.Tet → TetEdge → ℤ)
    (hd : ∀ t (s s' : TetEdge), Disjoint s.1 s'.1 → d t s = d t s') (E : T.tri.Edge) :
    ∑ x ∈ univ.filter (fun x : T.tri.Tet × TetEdge => T.tri.edge x.1 x.2 = E), d x.1 x.2 =
      (toTetComplex _ hπ).edgePairing (branchListing T π)
        (fun t => ![d t (T.orderedEdge t 0 1 (by decide)), d t (T.orderedEdge t 1 2 (by decide)),
          d t (T.orderedEdge t 0 2 (by decide))]) (fun x => if x = E then (1 : ℤ) else 0) := by
  rw [sum_filter, Fintype.sum_prod_type]
  refine sum_congr rfl fun t _ => ?_
  have hedge : ∀ p q (h : p ≠ q), (toTetComplex _ hπ).listEdge (branchListing T π) t p q =
      T.tri.edge t (T.orderedEdge t p q h) := fun p q h =>
    (listEdge_branchListing T hL e t p q).trans (edgeOf_eq ((T.rank t).symm.injective.ne h))
  have hopp : ∀ p q r s (h : p ≠ q) (h' : r ≠ s), p ≠ r → p ≠ s → q ≠ r → q ≠ s →
      d t (T.orderedEdge t r s h') = d t (T.orderedEdge t p q h) := fun p q r s h h' h1 h2 h3 h4 =>
    hd t _ _ (by simp [DTriangulation.orderedEdge, DTriangulation.vertex, h1, h2, h3, h4])
  have key : ∀ (x y : ℤ) (P Q : Prop), y = x → (if P then x else 0) + (if Q then y else 0) =
      x • ((if P then (1 : ℤ) else 0) + if Q then (1 : ℤ) else 0) := fun x y P Q h => by
    subst h; split_ifs <;> simp [mul_two]
  let F : T.tri.Edge → ℤ := fun x => if x = E then 1 else 0
  refine (sum_tetEdge _ (T.rank t).symm).trans <| Eq.trans ?_ (Fin.sum_univ_three _).symm
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
  · exact (key _ _ _ _ (hopp 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide))).trans (congrArg _ (congrArg₂ (· + ·) (congrArg F (hedge 0 1 (by decide)).symm)
        (congrArg F (hedge 2 3 (by decide)).symm)))
  · exact (key _ _ _ _ (hopp 1 2 0 3 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide))).trans (congrArg _ (congrArg₂ (· + ·) (congrArg F (hedge 1 2 (by decide)).symm)
        (congrArg F (hedge 0 3 (by decide)).symm)))
  · exact (key _ _ _ _ (hopp 0 2 1 3 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide))).trans (congrArg _ (congrArg₂ (· + ·) (congrArg F (hedge 0 2 (by decide)).symm)
        (congrArg F (hedge 1 3 (by decide)).symm)))

/-- Even values on the pairs of opposite edges, with sum zero in every tetrahedron and total zero at
every edge, change an integral charge to another one. -/
theorem isIntegralCharge_add {v : T.tri.Tet → Fin 3 → ℤ} (h0 : ∀ t, v t 0 + v t 1 + v t 2 = 0)
    (h2 : ∀ t i, Even (v t i))
    (hE : ∀ E, (toTetComplex _ hπ).edgePairing (branchListing T π) v
      (fun x => if x = E then (1 : ℤ) else 0) = 0) :
    IsIntegralCharge T.tri T.H fun t s => T.charge t s + v t (edgeType (.map (T.rank t) s)) := by
  have hopp : ∀ t (s s' : TetEdge), Disjoint s.1 s'.1 →
      T.charge t s + v t (edgeType (.map (T.rank t) s)) =
        T.charge t s' + v t (edgeType (.map (T.rank t) s')) := fun t s s' h => by
    rw [T.isIntegralCharge.1 t s s' h, edgeType_eq_of_disjoint _ h]
  refine ⟨hopp, fun t a => ?_, fun E => ?_, fun m _ tet enter leave s h h' => ?_⟩
  · rw [sum_add_distrib, T.isIntegralCharge.2.1, sum_edgeType, h0, add_zero]
  · rw [← T.isIntegralCharge.2.2.1 E]
    refine (sum_edge_eq T hL e hπ _ hopp E).trans <| Eq.trans ?_
      (sum_edge_eq T hL e hπ T.charge T.isIntegralCharge.1 E).symm
    refine edgePairing_congr (fun t i => ?_) (hE E)
    have h := fun p q (hpq : p ≠ q) => edgeType_map (T.rank t) ((T.rank t).symm.injective.ne hpq)
    simp only [Equiv.apply_symm_apply] at h
    fin_cases i
    · exact congrArg (fun k => T.charge t (T.orderedEdge t 0 1 (by decide)) + v t k)
        (h 0 1 (by decide))
    · exact congrArg (fun k => T.charge t (T.orderedEdge t 1 2 (by decide)) + v t k)
        (h 1 2 (by decide))
    · exact congrArg (fun k => T.charge t (T.orderedEdge t 0 2 (by decide)) + v t k)
        (h 0 2 (by decide))
  · rw [sum_add_distrib]
    exact (T.isIntegralCharge.2.2.2 m tet enter leave s h h').add (even_sum _ fun i _ => h2 _ _)

/-- For odd `N` a charge modulo `N` is the residue of an integral charge. -/
theorem exists_isIntegralCharge {N : ℕ} [NeZero N] (hN : Odd N)
    {c : T.tri.Tet → Fin 4 → Fin 4 → ZMod N} (hc : (toTetComplex _ hπ).IsChargeMod N c) :
    ∃ d, IsIntegralCharge T.tri T.H d ∧ ∀ t i j (h : i ≠ j),
      c t i j = d t ⟨{π t i, π t j}, card_pair ((π t).injective.ne h)⟩ := by
  let K := toTetComplex _ hπ
  let ℓ : K.Tet → Equiv.Perm (Fin 4) := branchListing T π
  have hℓ : K.IsListing ℓ := isListing_branchListing T hL e
  let c₀ : K.Tet → Fin 4 → Fin 4 → ZMod N := chargeResidue hL e T π N
  have hc₀ : K.IsChargeMod N c₀ := isChargeMod_chargeResidue T hL e
  -- the difference of the two charges is an edge vector
  obtain ⟨l, hl⟩ := TetComplex.exists_edgeVector_eq hN hℓ (hasConnectedStars_toTetComplex hπ)
    (exists_vertex_toTetComplex hπ) (card_edge_toTetComplex hπ (c := T.charge) T.isIntegralCharge)
    (K.typeCharge ℓ c - K.typeCharge ℓ c₀)
    (fun t => by
      simp only [Pi.sub_apply]
      linear_combination hc.sum_typeCharge (ℓ := ℓ) t - hc₀.sum_typeCharge (ℓ := ℓ) t)
    (fun l => by
      have h : K.edgePairing ℓ (K.typeCharge ℓ c) l = K.edgePairing ℓ (K.typeCharge ℓ c₀) l := by
        rw [TetComplex.edgePairing_eq_sum, TetComplex.edgePairing_eq_sum (c := K.typeCharge ℓ c₀)]
        exact sum_congr rfl fun E _ => by rw [hc.edgePairing_single, hc₀.edgePairing_single]
      simp only [TetComplex.edgePairing] at h ⊢
      simp only [Pi.sub_apply, sub_smul, sum_sub_distrib, h, sub_self])
  -- the same vector with integral values
  let v : T.tri.Tet → Fin 3 → ℤ := K.edgeVector ℓ 0 fun E => ((l E).val : ZMod 0)
  have hv0 : ∀ t, v t 0 + v t 1 + v t 2 = 0 := fun t => by
    have h : ∀ s x y z : ℤ, 2 * s * (z - y) + 2 * s * (x - z) + 2 * s * (y - x) = 0 := by
      intros; ring
    exact h _ _ _ _
  have hv2 : ∀ t i, Even (v t i) := fun t i =>
    (even_two_mul (_ : ℤ)).mul_right _
  have hvE : ∀ E, K.edgePairing ℓ v (fun x => if x = E then (1 : ℤ) else 0) = 0 := fun E =>
    TetComplex.edgePairing_edgeVector hℓ (N := 0) _ _
  have hvc : ∀ t i, (v t i : ZMod N) = K.typeCharge ℓ c t i - K.typeCharge ℓ c₀ t i := fun t i =>
    (cast_edgeVector ℓ l t i).trans (congrFun (congrFun hl t) i)
  refine ⟨_, isIntegralCharge_add T hL e hπ hv0 hv2 hvE, fun t i j h => ?_⟩
  have h1 := eq_typeCharge ℓ hc.1 (fun t τ => (hc.2.1 t τ).1) t h
  have h2 := eq_typeCharge ℓ hc₀.1 (fun t τ => (hc₀.2.1 t τ).1) t h
  have h3 : c₀ t i j = T.charge t ⟨{π t i, π t j}, card_pair ((π t).injective.ne h)⟩ :=
    congrArg Int.cast (chargeBetween_eq (H := modelHTriangulation T hL e) (π := π) T.charge t h)
  have h4 : edgeType (.map (T.rank t) ⟨{π t i, π t j}, card_pair ((π t).injective.ne h)⟩) =
      pairIndex ((ℓ t).symm i) ((ℓ t).symm j) := edgeType_map _ ((π t).injective.ne h)
  rw [Int.cast_add, ← h3, h4, hvc, h1, h2]
  ring

/-- For odd `N` the charges modulo `N` of the complex of a D-triangulation are the residues of the
integral charges of the D-triangulation. -/
theorem isChargeMod_iff {N : ℕ} [NeZero N] (hN : Odd N)
    (c : T.tri.Tet → Fin 4 → Fin 4 → ZMod N) :
    (toTetComplex _ hπ).IsChargeMod N c ↔
      ∃ d, IsIntegralCharge T.tri T.H d ∧ ∀ t i j (h : i ≠ j),
        c t i j = d t ⟨{π t i, π t j}, card_pair ((π t).injective.ne h)⟩ :=
  ⟨exists_isIntegralCharge T hL e hπ hN, fun ⟨_, hd, h⟩ =>
    isChargeMod_of_isIntegralCharge T hL e hπ hd h⟩

end Charges

end Published2.Links.QuantumHyperbolic
