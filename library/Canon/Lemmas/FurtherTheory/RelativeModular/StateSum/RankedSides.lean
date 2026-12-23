/-
The vectors of a tetrahedron whose vertices are ranked.
-/
import Canon.Lemmas.FurtherTheory.RelativeModular.StateSum.RankedTetrahedron

/-!
# The sides of a ranked tetrahedron

A permutation `ρ` lists the vertices of a positively listed tetrahedron by rank and its edges are
directed from the higher to the lower end. Each side then carries a splitting or a merging vertex:
for the side opposite to `ρ p` it splits when the parity of `p` differs from that of `ρ`. The first
edge at that vertex of the graph is chosen so that the ends are those of the chosen basis vectors,
and with these vectors the modified 6j-symbol is the scalar symbol.

## Main definitions

* `SpineCalculus.IsRankedLabelling`: the labelling of a ranked tetrahedron.
* `SpineCalculus.placeTau`, `SpineCalculus.placeVector`: the vector at a side.
* `SpineCalculus.rankedVectors`: the symmetrised family of the four vectors.

## Main results

* `SpineCalculus.modifiedSixJ_rankedVectors`: the symbol at the ranked vectors.
-/

open CategoryTheory MonoidalCategory StringDiagram TuraevViro

universe w₁ w v u

namespace SpineCalculus

open PivotalCategoryB RelativeModular TensorCat TetrahedralLabelling

section Combinatorics

/-- Whether the side opposite to the vertex in place `p` carries a splitting vertex. -/
def isSplitPlace (ρ : Equiv.Perm (Fin 4)) (p : Fin 4) : Bool :=
  if Equiv.Perm.sign ρ = 1 then decide (p = 1 ∨ p = 3) else decide (p = 0 ∨ p = 2)

/-- The places `p, s₂, s₁, s₀` of the first edge at a splitting vertex, `s` the other places. -/
noncomputable def splitPlaces (p : Fin 4) : Equiv.Perm (Fin 4) :=
  Equiv.ofBijective ![p, p.succAbove 2, p.succAbove 1, p.succAbove 0]
    (by revert p; decide +kernel)

/-- The places `p, s₁, s₂, s₀` of the first edge at a merging vertex. -/
noncomputable def mergePlaces (p : Fin 4) : Equiv.Perm (Fin 4) :=
  Equiv.ofBijective ![p, p.succAbove 1, p.succAbove 2, p.succAbove 0]
    (by revert p; decide +kernel)

/-- The vertices of the first edge at the side opposite to the vertex in place `p`, with the
splitting or merging order of its places. -/
noncomputable def placePerm (ρ : Equiv.Perm (Fin 4)) (p : Fin 4) : Equiv.Perm (Fin 4) :=
  ρ * bif isSplitPlace ρ p then splitPlaces p else mergePlaces p

/-- The sign of the orders of the places, by the parity of the place. -/
theorem sign_places (p : Fin 4) :
    Equiv.Perm.sign (splitPlaces p) = (if p = 1 ∨ p = 3 then 1 else -1) ∧
      Equiv.Perm.sign (mergePlaces p) = (if p = 1 ∨ p = 3 then -1 else 1) := by
  have h : ∀ (e : Equiv.Perm (Fin 4)) (f : Fin 4 → Fin 4), (∀ i, e i = f i) →
      ∀ g : Equiv.Perm (Fin 4), (∀ i, g i = f i) → Equiv.Perm.sign e = Equiv.Perm.sign g :=
    fun e f he g hg => congrArg _ (Equiv.ext fun i => (he i).trans (hg i).symm)
  fin_cases p
  · exact ⟨(h _ _ (fun _ => rfl) (Equiv.swap 1 3) (by decide)).trans (by decide),
      (h _ _ (fun _ => rfl) (Equiv.swap 1 2 * Equiv.swap 2 3) (by decide)).trans (by decide)⟩
  · exact ⟨(h _ _ (fun _ => rfl) (Equiv.swap 0 1 * Equiv.swap 1 3) (by decide)).trans (by decide),
      (h _ _ (fun _ => rfl) (Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3) (by decide)).trans
        (by decide)⟩
  · exact ⟨(h _ _ (fun _ => rfl) (Equiv.swap 0 2 * Equiv.swap 2 1 * Equiv.swap 1 3)
        (by decide)).trans (by decide),
      (h _ _ (fun _ => rfl) (Equiv.swap 0 2 * Equiv.swap 2 3) (by decide)).trans (by decide)⟩
  · exact ⟨(h _ _ (fun _ => rfl) (Equiv.swap 0 3 * Equiv.swap 1 2) (by decide)).trans (by decide),
      (h _ _ (fun _ => rfl) (Equiv.swap 0 3) (by decide)).trans (by decide)⟩

/-- The first edge at the side opposite to the vertex in place `p`. -/
noncomputable def placeTau (ρ : Equiv.Perm (Fin 4)) (p : Fin 4) : alternatingGroup (Fin 4) :=
  ⟨placePerm ρ p, Equiv.Perm.mem_alternatingGroup.2 (by
    rcases Int.units_eq_one_or (Equiv.Perm.sign ρ) with hρ | hρ <;>
      fin_cases p <;> simp [placePerm, isSplitPlace, hρ, sign_places])⟩

/-- It is at the side opposite to that vertex. -/
theorem placeTau_zero (ρ : Equiv.Perm (Fin 4)) (p : Fin 4) : (placeTau ρ p).1 0 = ρ p := by
  cases hs : isSplitPlace ρ p <;> simp [placeTau, placePerm, hs, splitPlaces, mergePlaces]

/-- An even permutation carries the common edge of two faces to that of their images. -/
theorem oppositeEdge_apply (τ : alternatingGroup (Fin 4)) (a b : Fin 4) (h : a ≠ b) :
    oppositeEdge (τ.1 a) (τ.1 b) = (τ.1 (oppositeEdge a b).1, τ.1 (oppositeEdge a b).2) := by
  revert h
  revert τ a b
  decide +kernel

end Combinatorics

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [MonoidalPreadditive C]
  [MonoidalLinear k C] {G : Type w₁} [AddCommGroup G]
  {𝒞 : G → ObjectProperty C} {X : Set G} {d : C → k}

omit [Preadditive C] [Linear k C] [MonoidalCategory C] [RightRigidCategory C] in
/-- A vector carried along an equality of ends and back. -/
theorem comp_eqToHom_eqToHom {W Y Z Z' : C} (f : W ⟶ Y) (h : Y = Z) (h' : Z = Z') (h'' : Z' = Y) :
    ((f ≫ eqToHom h) ≫ eqToHom h') ≫ eqToHom h'' = f := by
  simp

omit [Category.{v} C] in
/-- Two labellings with the same ends are equal. -/
theorem tetrahedralLabelling_ext {L L' : TetrahedralLabelling C}
    (h : ∀ a b hab, L.edgeEnd a b hab = L'.edgeEnd a b hab) : L = L' := by
  obtain ⟨e, he⟩ := L
  obtain ⟨e', he'⟩ := L'
  obtain rfl : e = e' := funext fun a => funext fun b => funext fun hab => h a b hab
  rfl

/-- The labelling of a positively listed tetrahedron ranked by `ρ`, with the colours `ℓ` of its
edges directed from the higher end to the lower. -/
structure IsRankedLabelling (ρ : Equiv.Perm (Fin 4)) (ℓ : Fin 4 → Fin 4 → C)
    (L : TetrahedralLabelling C) : Prop where
  /-- The colours do not depend on the order of the ends. -/
  symm : ∀ x y, x ≠ y → ℓ y x = ℓ x y
  /-- The ends of the graph. -/
  edgeEnd_eq : ∀ a b h, L.edgeEnd a b h = (ℓ (oppositeEdge a b).1 (oppositeEdge a b).2,
    decide (ρ.symm (oppositeEdge a b).2 < ρ.symm (oppositeEdge a b).1))

namespace IsRankedLabelling

variable {ρ : Equiv.Perm (Fin 4)} {ℓ : Fin 4 → Fin 4 → C} {L : TetrahedralLabelling C}

/-- The colour of the edge between the vertices in two places. -/
abbrev placeLabel (ρ : Equiv.Perm (Fin 4)) (ℓ : Fin 4 → Fin 4 → C) (p q : Fin 4) : C :=
  ℓ (ρ p) (ρ q)

omit [Category.{v} C] in
/-- An end in terms of an even permutation. -/
theorem edgeEnd_tau (hL : IsRankedLabelling ρ ℓ L) (π : Equiv.Perm (Fin 4))
    (τ : alternatingGroup (Fin 4)) (hτ : τ.1 = ρ * π) (a b : Fin 4) (h : a ≠ b) :
    L.edgeEnd (τ.1 a) (τ.1 b) (τ.1.injective.ne h) =
      (placeLabel ρ ℓ (π (oppositeEdge a b).1) (π (oppositeEdge a b).2),
        decide (π (oppositeEdge a b).2 < π (oppositeEdge a b).1)) := by
  rw [hL.edgeEnd_eq]
  simp only [oppositeEdge_apply τ a b h]
  rw [hτ]
  simp [placeLabel]

omit [Category.{v} C] in
/-- The ends at a splitting side. -/
theorem ends_split (hL : IsRankedLabelling ρ ℓ L) {p : Fin 4} (hs : isSplitPlace ρ p = true) :
    L.ends (placeTau ρ p) = [(placeLabel ρ ℓ (p.succAbove 0) (p.succAbove 1), true),
      (placeLabel ρ ℓ (p.succAbove 1) (p.succAbove 2), true),
      (placeLabel ρ ℓ (p.succAbove 0) (p.succAbove 2), false)] := by
  have hτ : (placeTau ρ p).1 = ρ * splitPlaces p := by simp [placeTau, placePerm, hs]
  simp only [TetrahedralLabelling.ends]
  rw [hL.edgeEnd_tau _ _ hτ 0 1 (by decide), hL.edgeEnd_tau _ _ hτ 0 3 (by decide),
    hL.edgeEnd_tau _ _ hτ 0 2 (by decide)]
  have hc : ∀ x y : Fin 4, x ≠ y → placeLabel ρ ℓ y x = placeLabel ρ ℓ x y :=
    fun x y h => hL.symm _ _ (ρ.injective.ne h)
  fin_cases p <;> simp [oppositeEdge, splitPlaces, Fin.succAbove, hc]

omit [Category.{v} C] in
/-- The ends at a merging side. -/
theorem ends_merge (hL : IsRankedLabelling ρ ℓ L) {p : Fin 4} (hs : isSplitPlace ρ p = false) :
    L.ends (placeTau ρ p) = [(placeLabel ρ ℓ (p.succAbove 0) (p.succAbove 2), true),
      (placeLabel ρ ℓ (p.succAbove 1) (p.succAbove 2), false),
      (placeLabel ρ ℓ (p.succAbove 0) (p.succAbove 1), false)] := by
  have hτ : (placeTau ρ p).1 = ρ * mergePlaces p := by simp [placeTau, placePerm, hs]
  simp only [TetrahedralLabelling.ends]
  rw [hL.edgeEnd_tau _ _ hτ 0 1 (by decide), hL.edgeEnd_tau _ _ hτ 0 3 (by decide),
    hL.edgeEnd_tau _ _ hτ 0 2 (by decide)]
  have hc : ∀ x y : Fin 4, x ≠ y → placeLabel ρ ℓ y x = placeLabel ρ ℓ x y :=
    fun x y h => hL.symm _ _ (ρ.injective.ne h)
  fin_cases p <;> simp [oppositeEdge, mergePlaces, Fin.succAbove, hc]

end IsRankedLabelling

section Vectors

variable (hC : IsAmbidextrousSpherical k 𝒞 X d) {ρ : Equiv.Perm (Fin 4)} {ℓ : Fin 4 → Fin 4 → C}
  {L : TetrahedralLabelling C} (hL : IsRankedLabelling ρ ℓ L)

/-- The chosen basis vector of a given number at the side opposite to the vertex in place `p`. -/
noncomputable def placeVector (p : Fin 4) (r : ℕ) : L.multiplicitySpace (placeTau ρ p) :=
  let U := IsRankedLabelling.placeLabel ρ ℓ (p.succAbove 0) (p.succAbove 2)
  let A := IsRankedLabelling.placeLabel ρ ℓ (p.succAbove 0) (p.succAbove 1)
  let B := IsRankedLabelling.placeLabel ρ ℓ (p.succAbove 1) (p.succAbove 2)
  if hs : isSplitPlace ρ p = true then
    intoVector hC U A B r ≫
      eqToHom (congrArg (fun l => rowObj (endRow id l)) (hL.ends_split hs).symm)
  else
    outVector hC U A B r ≫ eqToHom (congrArg (fun l => rowObj (endRow id l))
      (hL.ends_merge (Bool.eq_false_iff.2 hs)).symm)

/-- The symmetrised family of the vectors at the four sides, `r a` the number at the side opposite
to the vertex `a`. -/
noncomputable def rankedVectors (r : Fin 4 → ℕ) (τ : alternatingGroup (Fin 4)) :
    L.multiplicitySpace τ :=
  L.carry (k := k) (placeTau ρ (ρ.symm (τ.1 0))) τ
    (by rw [placeTau_zero, Equiv.apply_symm_apply]) (placeVector hC hL _ (r (τ.1 0)))

/-- The family at any first edge of the side opposite to the vertex in place `p`. -/
theorem rankedVectors_apply (r : Fin 4 → ℕ) {τ : alternatingGroup (Fin 4)} {p : Fin 4}
    (h : τ.1 0 = ρ p) : rankedVectors hC hL r τ =
      L.carry (k := k) (placeTau ρ p) τ (h.trans (placeTau_zero ρ p).symm)
        (placeVector hC hL p (r (ρ p))) := by
  have hp : ρ.symm (τ.1 0) = p := by rw [h, Equiv.symm_apply_apply]
  subst hp
  simp only [rankedVectors, Equiv.apply_symm_apply]

/-- The ranked vectors are symmetrised. -/
theorem isSymmetrized_rankedVectors (r : Fin 4 → ℕ) :
    L.IsSymmetrized (rankedVectors hC hL r) := fun τ => by
  have h : τ.1 0 = ρ (ρ.symm (τ.1 0)) := (Equiv.apply_symm_apply _ _).symm
  rw [rankedVectors_apply hC hL r ((turn_mul_apply_zero τ).trans h),
    rankedVectors_apply hC hL r h]
  exact L.carry_turn _ _ _ _ _

/-- The value at the chosen first edge. -/
theorem rankedVectors_placeTau (r : Fin 4 → ℕ) (p : Fin 4) :
    rankedVectors hC hL r (placeTau ρ p) = placeVector hC hL p (r (ρ p)) := by
  rw [rankedVectors_apply hC hL r (placeTau_zero ρ p), L.carry_self]

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The symbol and symmetrised vectors carried along an equality of labellings. -/
theorem modifiedSixJ_congr {L L' : TetrahedralLabelling C} (h : L = L') {I₀ : ObjectProperty C}
    (x : ∀ τ, L.multiplicitySpace τ) (hx : L.IsSymmetrized x) :
    ∃ x' : ∀ τ, L'.multiplicitySpace τ, L'.IsSymmetrized x' ∧
      (∀ τ, x' τ = x τ ≫ eqToHom (by rw [h])) ∧
        L'.modifiedSixJ k I₀ d x' = L.modifiedSixJ k I₀ d x := by
  subst h
  exact ⟨x, hx, fun τ => (Category.comp_id _).symm, rfl⟩

include hC hL in
/-- The modified 6j-symbol at the ranked vectors is the scalar symbol. -/
theorem modifiedSixJ_rankedVectors
    (hI : ∀ x y, x ≠ y → IsGenericSimple k 𝒞 X (ℓ x y)) (r : Fin 4 → ℕ) :
    L.modifiedSixJ k (IsGenericSimple k 𝒞 X) d (rankedVectors hC hL r) =
      categorySixJ hC (decide (Equiv.Perm.sign ρ = 1))
        (ℓ (ρ 0) (ρ 1)) (ℓ (ρ 1) (ρ 2)) (ℓ (ρ 0) (ρ 2)) (ℓ (ρ 2) (ρ 3)) (ℓ (ρ 0) (ρ 3))
        (ℓ (ρ 1) (ρ 3)) (r (ρ 1)) (r (ρ 3)) (r (ρ 0)) (r (ρ 2)) := by
  have hgen : ∀ a b h, IsGenericSimple k 𝒞 X (L.edgeEnd a b h).1 := fun a b h => by
    rw [hL.edgeEnd_eq]
    refine hI _ _ ?_
    revert a b
    decide +kernel
  have hx := isSymmetrized_rankedVectors hC hL r
  have key : ∀ σ : alternatingGroup (Fin 4),
      L.modifiedSixJ k (IsGenericSimple k 𝒞 X) d (rankedVectors hC hL r) =
        (L.relabel σ).modifiedSixJ k (IsGenericSimple k 𝒞 X) d
          fun τ => rankedVectors hC hL r (σ * τ) := fun σ =>
    (hC.isTrivalentAmbidextrous.isRelabelInvariant σ L hgen _ hx).symm
  have hval : ∀ {τ : alternatingGroup (Fin 4)} {p : Fin 4} (h : τ = placeTau ρ p),
      rankedVectors hC hL r τ = placeVector hC hL p (r (ρ p)) ≫
        eqToHom (by rw [h]) := by
    rintro τ p rfl
    rw [rankedVectors_placeTau]
    simp
  have hc : ∀ x y : Fin 4, x ≠ y → ℓ (ρ y) (ρ x) = ℓ (ρ x) (ρ y) :=
    fun x y h => hL.symm _ _ (ρ.injective.ne h)
  rcases Int.units_eq_one_or (Equiv.Perm.sign ρ) with hρ | hρ
  · -- a positive tetrahedron
    let π : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 1 3
    let σ : alternatingGroup (Fin 4) := ⟨ρ * π, Equiv.Perm.mem_alternatingGroup.2 (by
      rw [map_mul, hρ, one_mul]; decide)⟩
    have hLσ : L.relabel σ = posLabelling (ℓ (ρ 0) (ρ 1)) (ℓ (ρ 1) (ρ 2)) (ℓ (ρ 0) (ρ 2))
        (ℓ (ρ 2) (ρ 3)) (ℓ (ρ 0) (ρ 3)) (ℓ (ρ 1) (ρ 3)) := by
      refine tetrahedralLabelling_ext fun a b hab => ?_
      refine (hL.edgeEnd_tau π σ rfl a b hab).trans ?_
      fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab |
        simp [posLabelling, oppositeEdge, π, Equiv.swap_apply_def, hc]
    obtain ⟨x', hx', hxv, he⟩ :=
      modifiedSixJ_congr (k := k) (d := d) (I₀ := IsGenericSimple k 𝒞 X) hLσ
      (fun τ => rankedVectors hC hL r (σ * τ)) fun τ => hx (σ * τ)
    rw [key σ, ← he]
    have h₀ : σ * frame 0 = placeTau ρ 1 := Subtype.ext (Equiv.ext fun i => by
      simp only [σ, π, placeTau, placePerm, isSplitPlace, hρ]
      fin_cases i <;> simp [frame, splitPlaces, Equiv.swap_apply_def, Fin.succAbove])
    have h₁ : σ * frame 1 = placeTau ρ 3 := Subtype.ext (Equiv.ext fun i => by
      simp only [σ, π, placeTau, placePerm, isSplitPlace, hρ]
      fin_cases i <;> simp [frame, splitPlaces, Equiv.swap_apply_def, Fin.succAbove])
    have h₃ : σ * (frame 3 * turn * turn) = placeTau ρ 0 := Subtype.ext (Equiv.ext fun i => by
      simp only [σ, π, placeTau, placePerm, isSplitPlace, hρ]
      fin_cases i <;> simp [frame, turn, mergePlaces, Equiv.swap_apply_def, Fin.succAbove])
    have h₂ : σ * frame 2 = placeTau ρ 2 := Subtype.ext (Equiv.ext fun i => by
      simp only [σ, π, placeTau, placePerm, isSplitPlace, hρ]
      fin_cases i <;> simp [frame, mergePlaces, Equiv.swap_apply_def, Fin.succAbove])
    rw [hρ, show (decide ((1 : ℤˣ) = 1)) = true from rfl]
    refine modifiedSixJ_posLabelling _ _ _ _ _ _ hC _ _ _ _ x' (hLσ ▸ hgen _ _ _) hx' ?_ ?_ ?_ ?_
    · rw [hxv, hval h₀, placeVector, dif_pos (by simp [isSplitPlace, hρ])]
      exact comp_eqToHom_eqToHom _ _ _ _
    · rw [hxv, hval h₁, placeVector, dif_pos (by simp [isSplitPlace, hρ])]
      exact comp_eqToHom_eqToHom _ _ _ _
    · rw [hxv, hval h₃, placeVector, dif_neg (by simp [isSplitPlace, hρ])]
      exact comp_eqToHom_eqToHom _ _ _ _
    · rw [hxv, hval h₂, placeVector, dif_neg (by simp [isSplitPlace, hρ])]
      exact comp_eqToHom_eqToHom _ _ _ _
  · -- a negative tetrahedron
    let π : Equiv.Perm (Fin 4) := Equiv.swap 1 3
    let σ : alternatingGroup (Fin 4) := ⟨ρ * π, Equiv.Perm.mem_alternatingGroup.2 (by
      rw [map_mul, hρ]; decide)⟩
    have hLσ : L.relabel σ = negLabelling (ℓ (ρ 0) (ρ 1)) (ℓ (ρ 1) (ρ 2)) (ℓ (ρ 0) (ρ 2))
        (ℓ (ρ 2) (ρ 3)) (ℓ (ρ 0) (ρ 3)) (ℓ (ρ 1) (ρ 3)) := by
      refine tetrahedralLabelling_ext fun a b hab => ?_
      refine (hL.edgeEnd_tau π σ rfl a b hab).trans ?_
      fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab |
        simp [negLabelling, oppositeEdge, π, Equiv.swap_apply_def, hc]
    obtain ⟨x', hx', hxv, he⟩ :=
      modifiedSixJ_congr (k := k) (d := d) (I₀ := IsGenericSimple k 𝒞 X) hLσ
      (fun τ => rankedVectors hC hL r (σ * τ)) fun τ => hx (σ * τ)
    rw [key σ, ← he]
    have h₁ : σ * (frame 3 * turn * turn) = placeTau ρ 1 := Subtype.ext (Equiv.ext fun i => by
      simp only [σ, π, placeTau, placePerm, isSplitPlace, hρ]
      fin_cases i <;> simp [frame, turn, mergePlaces, Equiv.swap_apply_def, Fin.succAbove])
    have h₂ : σ * (frame 1 * turn) = placeTau ρ 3 := Subtype.ext (Equiv.ext fun i => by
      simp only [σ, π, placeTau, placePerm, isSplitPlace, hρ]
      fin_cases i <;> simp [frame, turn, mergePlaces, Equiv.swap_apply_def, Fin.succAbove])
    have h₃ : σ * frame 0 = placeTau ρ 0 := Subtype.ext (Equiv.ext fun i => by
      simp only [σ, π, placeTau, placePerm, isSplitPlace, hρ]
      fin_cases i <;> simp [frame, splitPlaces, Equiv.swap_apply_def, Fin.succAbove])
    have h₄ : σ * (frame 2 * turn * turn) = placeTau ρ 2 := Subtype.ext (Equiv.ext fun i => by
      simp only [σ, π, placeTau, placePerm, isSplitPlace, hρ]
      fin_cases i <;> simp [frame, turn, splitPlaces, Equiv.swap_apply_def, Fin.succAbove])
    rw [hρ, show (decide ((-1 : ℤˣ) = 1)) = false from rfl]
    refine modifiedSixJ_negLabelling _ _ _ _ _ _ hC _ _ _ _ x' (fun a b h => ?_) hx' ?_ ?_ ?_ ?_
    · rw [← hLσ]
      exact hgen _ _ _
    · rw [hxv, hval h₁, placeVector, dif_neg (by simp [isSplitPlace, hρ])]
      exact comp_eqToHom_eqToHom _ _ _ _
    · rw [hxv, hval h₂, placeVector, dif_neg (by simp [isSplitPlace, hρ])]
      exact comp_eqToHom_eqToHom _ _ _ _
    · rw [hxv, hval h₃, placeVector, dif_pos (by simp [isSplitPlace, hρ])]
      exact comp_eqToHom_eqToHom _ _ _ _
    · rw [hxv, hval h₄, placeVector, dif_pos (by simp [isSplitPlace, hρ])]
      exact comp_eqToHom_eqToHom _ _ _ _

end Vectors

end SpineCalculus
