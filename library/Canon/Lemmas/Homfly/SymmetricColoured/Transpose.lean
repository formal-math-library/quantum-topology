/-
Symmetric colours at `a = q ^ (-N)` and the columns of `sl_N`.
-/
import Canon.Lemmas.Homfly.SymmetricColoured.ValueFormula
import Canon.Lemmas.Homfly.SymmetricColoured.ColumnReading
import Canon.Lemmas.QuantumInvariant.Relabel

/-!
# Rows at `a = q ^ (-N)` are columns at `a = q ^ N`

For a diagram with one row the element of Aiston and Morton of the column at `s` is that of the
row at `-s⁻¹`.  So the automorphism `q ↦ -q⁻¹` of `ℚ(a, q)` takes the value of the row to that of
the column, and for even `N` the value of the row of `r ≤ N` cells at `a = u ^ (-N)`, `q = u`,
`u = -t ^ (-N)`, is the invariant of `sl_N` of the column.  The symmetry of the Dynkin diagram
exchanges the columns of `r` and `N - r` cells, so the reduced values of `S^r` and `S^(N - r)`
agree there.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main results

* `Homfly.SymColour.specialises_row_of_column`: the transposition;
* `Homfly.SymColour.isLinkValue_column_reflect`: the reflection of the columns;
* `Homfly.SymColour.exists_specialises_reflect`: `S^r` and `S^(N - r)`.
-/

noncomputable section

open MvPolynomial QuantumGroup QuantumInvariant Braid
open HeckeAlgebraB.ContentRep (Admissible)
open scoped Manifold

namespace Homfly.SymColour

/-- The cells of `S^r` are in the first row. -/
theorem fst_eq_zero_of_mem {r : ℕ} {c : ℕ × ℕ} (hc : c ∈ symmetricColour r) : c.1 = 0 := by
  obtain ⟨h, -⟩ := YoungDiagram.mem_ofRowLens.1 hc
  simpa using h

/-- The sum over the rows of a column is one. -/
theorem rowSum_column {R : Type*} [CommRing R] {μ : YoungDiagram} (hμ : ∀ c ∈ μ, c.1 = 0)
    (c : R) {n : ℕ} (h : μ.transpose.cells.card = n) : rowSum c μ.transpose h = 1 := by
  classical
  rw [rowSum, Finset.sum_eq_single (1 : Equiv.Perm (Fin n))]
  · have hinv : Garside.Perm.invCount (1 : Equiv.Perm (Fin n)) = 0 := by
      refine Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun x _ hx => ?_)
      exact absurd hx.1 (not_lt.2 hx.2.le)
    rw [hinv, pow_zero, show Hecke.positivePermBraid (1 : Equiv.Perm (Fin n)) = 1 from ?_,
      MonoidAlgebra.one_def]
    exact positivePermBraid_one' n
  · intro π hπ hne
    refine absurd (Equiv.ext fun a => (μ.transpose.readingEquiv h).injective (Subtype.ext ?_)) hne
    have h1 := (Finset.mem_filter.1 hπ).2 a
    have hcell : ∀ x, (ofLex (μ.transpose.readingEquiv h x : ℕ ×ₗ ℕ)).2 = 0 := fun x => by
      have h2 := (μ.transpose.readingEquiv h x).2
      have h3 : (ofLex (μ.transpose.readingEquiv h x : ℕ ×ₗ ℕ)) ∈ μ.transpose := by simpa using h2
      exact hμ _ (YoungDiagram.mem_transpose.1 h3)
    exact ofLex.injective (Prod.ext h1 ((hcell _).trans (hcell _).symm))
  · exact fun h1 => absurd (Finset.mem_filter.2 ⟨Finset.mem_univ _, one_mem _⟩) h1

/-- **The element of a column is that of the row at `-s⁻¹`.** -/
theorem aistonMortonAt_column {K : Type*} [Field K] {μ : YoungDiagram} (hμ : ∀ c ∈ μ, c.1 = 0)
    (x s : Kˣ) {n : ℕ} (h : μ.cells.card = n) (h' : μ.transpose.cells.card = n) :
    aistonMortonAt x s μ.transpose h' = aistonMortonAt x (-s⁻¹) μ h := by
  have e : ∀ (c : K) (ν : YoungDiagram) (hν : ν.cells.card = n), ν = μ →
      rowSum c ν hν = rowSum c μ h := by rintro c ν hν rfl; rfl
  rw [aistonMortonAt, aistonMortonAt, transposeReading_row hμ, transposeReading_column hμ,
    rowSum_column hμ, rowSum_column hμ, e _ _ _ (YoungDiagram.transpose_transpose μ),
    positivePermBraid_one', inv_one, ← MonoidAlgebra.one_def]
  simp only [one_mul, mul_one]
  congr 1
  simp [mul_comm]

/-- The automorphism `a ↦ a`, `q ↦ -q⁻¹`, as a map of the polynomials. -/
def flipPoly : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] AQField :=
  aeval ![(AQField.a : AQField), -((AQField.q⁻¹ : AQFieldˣ) : AQField)]

/-- The specialisation of the flipped variables. -/
theorem specialises_flip {L : Type*} [Field L] [Algebra ℚ L] (u : Lˣ) {g : ℤ} (hg : Even g)
    (i : Fin 2) :
    Specialises (powHom u g) (flipPoly (X i)) (powHom (-u⁻¹) (-g) (X i)) := by
  rw [flipPoly, aeval_X, show powHom (-u⁻¹) (-g) (X i) =
    ![(((-u⁻¹) ^ (-g) : Lˣ) : L), ((-u⁻¹ : Lˣ) : L)] i from aeval_X _ _]
  fin_cases i
  · have e : (-u⁻¹) ^ (-g) = u ^ g := by rw [hg.neg.neg_zpow, inv_zpow', neg_neg]
    simpa [e] using specialises_a u g
  · simpa using ((specialises_q u g).inv u.ne_zero).neg

/-- The flipped polynomials are nonzero. -/
theorem flipPoly_injective : Function.Injective flipPoly := by
  rw [injective_iff_map_eq_zero]
  intro p hp
  by_contra hne
  obtain ⟨B, hB⟩ := exists_bound_powHom_ne_zero (L := RatFunc ℚ) hne
  set t : (RatFunc ℚ)ˣ := Units.mk0 RatFunc.X RatFunc.X_ne_zero
  set w : (RatFunc ℚ)ˣ := -t⁻¹
  have hg : Even ((2 * (B + 1) : ℕ) : ℤ) := ⟨(B + 1 : ℕ), by push_cast; ring⟩
  have hp' : ∀ q : MvPolynomial (Fin 2) ℚ,
      Specialises (powHom t ((2 * (B + 1) : ℕ) : ℤ)) (flipPoly q)
        (powHom w (-((2 * (B + 1) : ℕ) : ℤ)) q) := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C c =>
      have e1 : flipPoly (C c) = algebraMap (MvPolynomial (Fin 2) ℚ) AQField (C c) := by
        rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, ← IsScalarTower.algebraMap_apply]
      have e2 : powHom w (-((2 * (B + 1) : ℕ) : ℤ)) (C c) =
          powHom t ((2 * (B + 1) : ℕ) : ℤ) (C c) := by
        rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, AlgHom.commutes]
      rw [e1, e2]
      exact Specialises.algebraMap _
    | add p q hp hq => simpa only [map_add] using hp.add hq
    | mul_X p i hp => simpa only [map_mul] using hp.mul (specialises_flip t hg i)
  refine hB w _ ?_ (by simp only [Int.natAbs_neg, Int.natAbs_natCast]; omega)
    ((hp' p).unique (by rw [hp]; exact Specialises.zero))
  have ht : Transcendental ℚ ((t⁻¹ : (RatFunc ℚ)ˣ) : RatFunc ℚ) := fun h =>
    transcendental_t.2 (by simpa [t] using h.inv)
  intro h
  exact ht (by simpa [w] using h.neg)

/-- The automorphism `a ↦ a`, `q ↦ -q⁻¹` of `ℚ(a, q)`. -/
def flipQ : AQField →+* AQField :=
  IsFractionRing.lift (A := MvPolynomial (Fin 2) ℚ) (g := flipPoly.toRingHom) flipPoly_injective

/-- Its values on polynomials. -/
theorem flipQ_algebraMap (p : MvPolynomial (Fin 2) ℚ) :
    flipQ (algebraMap (MvPolynomial (Fin 2) ℚ) AQField p) = flipPoly p :=
  IsFractionRing.lift_algebraMap _ p

/-- The image of `a`. -/
theorem flipQ_a : flipQ (AQField.a : AQField) = AQField.a := by
  show flipQ (algebraMap (MvPolynomial (Fin 2) ℚ) AQField (X 0)) = _
  rw [flipQ_algebraMap, flipPoly, aeval_X]
  rfl

/-- The image of `q`. -/
theorem flipQ_q : flipQ (AQField.q : AQField) = -((AQField.q⁻¹ : AQFieldˣ) : AQField) := by
  show flipQ (algebraMap (MvPolynomial (Fin 2) ℚ) AQField (X 1)) = _
  rw [flipQ_algebraMap, flipPoly, aeval_X]
  rfl

/-- It is an involution. -/
theorem flipQ_flipQ (x : AQField) : flipQ (flipQ x) = x := by
  have h : flipQ.comp flipQ = RingHom.id AQField := by
    refine IsLocalization.ringHom_ext (nonZeroDivisors (MvPolynomial (Fin 2) ℚ))
      (MvPolynomial.ringHom_ext (fun c => ?_) fun i => ?_)
    · exact DFunLike.congr_fun (RingHom.ext_rat
        (((flipQ.comp flipQ).comp (algebraMap (MvPolynomial (Fin 2) ℚ) AQField)).comp C)
        (((RingHom.id AQField).comp (algebraMap (MvPolynomial (Fin 2) ℚ) AQField)).comp C)) c
    · simp only [RingHom.comp_apply, RingHom.id_apply]
      fin_cases i
      · show flipQ (flipQ (AQField.a : AQField)) = (AQField.a : AQField)
        rw [flipQ_a, flipQ_a]
      · show flipQ (flipQ (AQField.q : AQField)) = (AQField.q : AQField)
        rw [flipQ_q, map_neg, map_units_inv flipQ, flipQ_q, Units.val_inv_eq_inv_val,
          inv_neg, inv_inv, neg_neg]
  exact DFunLike.congr_fun h x

/-- The value of the flipped element. -/
theorem specialises_of_flipQ {L : Type*} [Field L] [Algebra ℚ L] {u : Lˣ} {g : ℤ} (hg : Even g)
    {x : AQField} {y : L} (h : Specialises (powHom u g) (flipQ x) y) :
    Specialises (powHom (-u⁻¹) (-g)) x y := by
  rw [← flipQ_flipQ x]
  refine Specialises.of_map flipQ (fun i => ?_) h
  rw [flipQ_algebraMap]
  have := specialises_flip (-u⁻¹) hg.neg i
  simpa using this

/-- Traces of cables depend on `s` only through `s - s⁻¹`. -/
theorem cableTrace_congr {F : Type*} [Field F] (x v s s' : Fˣ)
    (hz : (s' : F) - (s' : F)⁻¹ = (s : F) - (s : F)⁻¹) {k n : ℕ}
    (u : List (Fin (k - 1) × Bool)) (j : Fin k) (a : MonoidAlgebra F (BraidGroup n)) :
    cableTrace x v s' u j a = cableTrace x v s u j a := by
  rw [cableTrace, cableTrace]
  generalize cableElt u j a = b
  let _ : Invertible (1 : F) := invertibleOne
  have aux : ∀ (z z' : F), z' = z → ∀ (N : ℕ) (β : BraidGroup N),
      HeckeAlgebraB.Induced.family (z' / (1 - (v : F) ^ 2)) N (HeckeAlgebraB.braidHom z' 1 N β) =
        HeckeAlgebraB.Induced.family (z / (1 - (v : F) ^ 2)) N (HeckeAlgebraB.braidHom z 1 N β) := by
    rintro z z' rfl N β
    rfl
  induction b using MonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [map_add, hf, hg]
  | single β c =>
    rw [braidSkeinClass_single, braidSkeinClass_single, map_smul, map_smul,
      skeinTrace_ofBraid x v s' (HeckeAlgebraB.IsOcneanuTrace.mk (HeckeAlgebraB.Induced.family_one _)
        (HeckeAlgebraB.Induced.family_incl _) (HeckeAlgebraB.Induced.family_comm _)
        (HeckeAlgebraB.Induced.family_mid _)),
      skeinTrace_ofBraid x v s (HeckeAlgebraB.IsOcneanuTrace.mk (HeckeAlgebraB.Induced.family_one _)
        (HeckeAlgebraB.Induced.family_incl _) (HeckeAlgebraB.Induced.family_comm _)
        (HeckeAlgebraB.Induced.family_mid _)),
      circleValue, circleValue, aux _ _ hz, hz]

/-- The element of the column at `s` as the image of that of the row. -/
theorem aistonMortonAt_column_flip {r : ℕ} :
    MonoidAlgebra.mapRingHom _ flipQ (aistonMortonSum 1 AQField.q (symmetricColour r)) =
      aistonMortonAt 1 AQField.q (symmetricColour r).transpose
        (YoungDiagram.card_cells_transpose _) := by
  rw [mapRingHom_aistonMortonSum, ← aistonMortonAt_self,
    aistonMortonAt_column (fun c hc => fst_eq_zero_of_mem hc) 1 AQField.q rfl, map_one]
  congr 2
  exact Units.ext flipQ_q

/-- Quasi-idempotence of combinations of braids under `flipQ`. -/
theorem mul_self_flip {n : ℕ} {b : MonoidAlgebra AQField (BraidGroup n)} {α : AQField}
    (h : braidSkeinClass ((1 : AQFieldˣ) : AQField)⁻¹
          ((AQField.q : AQField) - (AQField.q : AQField)⁻¹) n b *
        braidSkeinClass ((1 : AQFieldˣ) : AQField)⁻¹
          ((AQField.q : AQField) - (AQField.q : AQField)⁻¹) n b =
      α • braidSkeinClass ((1 : AQFieldˣ) : AQField)⁻¹
          ((AQField.q : AQField) - (AQField.q : AQField)⁻¹) n b) :
    braidSkeinClass ((1 : AQFieldˣ) : AQField)⁻¹
          ((AQField.q : AQField) - (AQField.q : AQField)⁻¹) n
          (MonoidAlgebra.mapRingHom _ flipQ b) *
        braidSkeinClass ((1 : AQFieldˣ) : AQField)⁻¹
          ((AQField.q : AQField) - (AQField.q : AQField)⁻¹) n
          (MonoidAlgebra.mapRingHom _ flipQ b) =
      flipQ α • braidSkeinClass ((1 : AQFieldˣ) : AQField)⁻¹
          ((AQField.q : AQField) - (AQField.q : AQField)⁻¹) n
          (MonoidAlgebra.mapRingHom _ flipQ b) := by
  have hz : flipQ ((AQField.q : AQField) - (AQField.q : AQField)⁻¹) =
      (AQField.q : AQField) - (AQField.q : AQField)⁻¹ := by
    rw [map_sub, map_inv₀, flipQ_q, Units.val_inv_eq_inv_val, inv_neg, inv_inv]
    ring
  generalize (AQField.q : AQField) - (AQField.q : AQField)⁻¹ = z at h hz ⊢
  rw [← Units.val_inv_eq_inv_val] at h ⊢
  have hp : ParamMap flipQ (1 : AQFieldˣ) AQField.a⁻¹ z (1 : AQFieldˣ) AQField.a⁻¹ z :=
    ⟨map_one flipQ, by rw [map_units_inv flipQ, flipQ_a, Units.val_inv_eq_inv_val], hz⟩
  simp only [← mkAlgHom_eq_skeinClass] at h ⊢
  have e := congrArg (SkeinAlgebra.mapCoeff hp n) h
  rw [map_mul, SkeinAlgebra.mapCoeff_smul] at e
  have hm := SkeinAlgebra.mapCoeff_mk hp b
  exact (congrArg₂ (· * ·) hm hm).symm.trans (e.trans (congrArg (flipQ α • ·) hm))

/-- The same law for two presentations of one diagram. -/
theorem mul_self_of_at {μ : YoungDiagram} {n : ℕ} (h : μ.cells.card = n) {α : AQField}
    (hα : braidSkeinClass ((1 : AQFieldˣ) : AQField)⁻¹
          ((AQField.q : AQField) - (AQField.q : AQField)⁻¹) n (aistonMortonAt 1 AQField.q μ h) *
        braidSkeinClass ((1 : AQFieldˣ) : AQField)⁻¹
          ((AQField.q : AQField) - (AQField.q : AQField)⁻¹) n (aistonMortonAt 1 AQField.q μ h) =
      α • braidSkeinClass ((1 : AQFieldˣ) : AQField)⁻¹
          ((AQField.q : AQField) - (AQField.q : AQField)⁻¹) n (aistonMortonAt 1 AQField.q μ h)) :
    braidSkeinClass ((1 : AQFieldˣ) : AQField)⁻¹
          ((AQField.q : AQField) - (AQField.q : AQField)⁻¹) _ (aistonMortonSum 1 AQField.q μ) *
        braidSkeinClass ((1 : AQFieldˣ) : AQField)⁻¹
          ((AQField.q : AQField) - (AQField.q : AQField)⁻¹) _ (aistonMortonSum 1 AQField.q μ) =
      α • braidSkeinClass ((1 : AQFieldˣ) : AQField)⁻¹
          ((AQField.q : AQField) - (AQField.q : AQField)⁻¹) _ (aistonMortonSum 1 AQField.q μ) := by
  subst h
  exact hα

/-- The same trace for two presentations of one diagram. -/
theorem cableTrace_at {μ : YoungDiagram} {n : ℕ} (h : μ.cells.card = n) {k : ℕ}
    (u : List (Fin (k - 1) × Bool)) (j : Fin k) :
    cableTrace 1 AQField.a⁻¹ AQField.q u j (aistonMortonAt 1 AQField.q μ h) =
      cableTrace 1 AQField.a⁻¹ AQField.q u j (aistonMortonSum 1 AQField.q μ) := by
  subst h
  rfl

/-- **A row at `a = q ^ (-N)` is the column of `sl_N`.** -/
theorem specialises_row_of_column {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    {L' : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1} (hL : L'.toLink = K)
    (hsl : L'.IsSelfLinkingNumber 0) {r : ℕ} {y : AQField}
    (hy : IsSatelliteValue 1 AQField.a⁻¹ AQField.q L' (symmetricColour r) y) {n : ℕ}
    (hn : Even ((n + 1 : ℕ) : ℤ)) (hr : r ≤ n + 1) {y₀ : RatFunc ℚ}
    (hy₀ : IsLinkValue (CartanDatum.typeA n) (Units.mk0 RatFunc.X RatFunc.X_ne_zero)
      ⟨K.toSphere, fun _ => 0⟩ (fun _ i => if (i : ℕ) + 1 = r then 1 else 0) y₀) :
    Specialises (powHom (-((Units.mk0 RatFunc.X RatFunc.X_ne_zero) ^ (n + 1))⁻¹)
      (-((n + 1 : ℕ) : ℤ))) y y₀ := by
  obtain ⟨k, w, e, -, hfc, hcyc, hwr⟩ :=
    exists_word_of_framing_eq_zero ⟨K.toSphere, fun _ => 0⟩ rfl
  obtain ⟨j, α, -, hα, rfl⟩ := exists_eq_cableValue hL hsl hfc hy
  set μ := symmetricColour r with hμdef
  have hcard := YoungDiagram.card_cells_transpose μ
  -- the scalar and the trace of the column
  have hα' := mul_self_of_at hcard (aistonMortonAt_column_flip (r := r) ▸ mul_self_flip hα)
  have hz := sub_inv_ne_zero_of_transcendental transcendental_q
  have htr : flipQ (cableTrace 1 AQField.a⁻¹ AQField.q w j (aistonMortonSum 1 AQField.q μ)) =
      cableTrace 1 AQField.a⁻¹ AQField.q w j (aistonMortonSum 1 AQField.q μ.transpose) := by
    rw [map_cableTrace 1 AQField.a⁻¹ AQField.q flipQ hz inv_a_sq_ne_one, hμdef,
      aistonMortonAt_column_flip, map_one,
      show Units.map (flipQ : AQField →* AQField) AQField.a⁻¹ = AQField.a⁻¹ by
        rw [map_inv, show Units.map (flipQ : AQField →* AQField) AQField.a = AQField.a from
          Units.ext flipQ_a]]
    refine (cableTrace_congr _ _ AQField.q _ ?_ w j _).trans (cableTrace_at hcard w j)
    simp [flipQ_q, Units.val_inv_eq_inv_val, inv_neg]
    ring
  have hrow : ∀ i : ℕ, μ.transpose.rowLen i = if i < r then 1 else 0 := fun i => by
    rw [YoungDiagram.rowLen_transpose]
    have hiff : (0, i) ∈ μ ↔ i < r := by
      rw [YoungDiagram.mem_iff_lt_rowLen, rowLen_symmetricColour, if_pos rfl]
    have h1 : μ.colLen i ≤ 1 := by
      by_contra hc
      have hmem : (1, i) ∈ μ := YoungDiagram.mem_iff_lt_colLen.2 (by omega)
      simpa using fst_eq_zero_of_mem hmem
    rw [YoungDiagram.mem_iff_lt_colLen] at hiff
    split_ifs with hi
    · have := hiff.2 hi
      omega
    · have := mt hiff.1 hi
      omega
  have hwt : (fun i : Fin n => (μ.transpose.rowLen i : ℤ) - μ.transpose.rowLen ((i : ℕ) + 1)) =
      fun i : Fin n => if (i : ℕ) + 1 = r then 1 else 0 := by
    funext i
    simp only [hrow]
    split_ifs <;> omega
  have hcol : μ.transpose.colLen 0 ≤ n + 1 := by
    rw [YoungDiagram.colLen_transpose, rowLen_symmetricColour, if_pos rfl]
    exact hr
  have h := specialises_cableValue hfc hcyc hwr j hα' hcol rfl (by rwa [hwt])
  rw [← htr, ← map_inv₀, ← map_mul] at h
  exact specialises_of_flipQ hn h

/-- **The reflection of the diagram of type `A` exchanges the columns.** -/
theorem isLinkValue_column_reflect {L : Knot.IntFramedLink (𝓡 3)
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {K : Type*} [Field K] {s : Kˣ}
    {n r r' : ℕ} (hr : r + r' = n + 1) {y : K}
    (hy : IsLinkValue (CartanDatum.typeA n) s L (fun _ i => if (i : ℕ) + 1 = r then 1 else 0) y) :
    IsLinkValue (CartanDatum.typeA n) s L (fun _ i => if (i : ℕ) + 1 = r' then 1 else 0) y := by
  have h : CartanDatum.IsRelabelled (CartanDatum.typeA n) (CartanDatum.typeA n) Fin.revPerm :=
    ⟨fun i j => by
      show CartanMatrix.A n i j = CartanMatrix.A n (Fin.rev i) (Fin.rev j)
      have hi := i.isLt
      have hj := j.isLt
      simp only [CartanMatrix.A, Matrix.of_apply, Fin.ext_iff, Fin.val_rev]
      split_ifs <;> omega, fun _ => rfl⟩
  obtain ⟨hs, k, w, e, hfc, N, ρ, col, hρ, hcol, w₀, hw₀, rfl⟩ := hy
  have hwt : ((fun i : Fin n => if (i : ℕ) + 1 = r then (1 : ℤ) else 0) ∘ Fin.revPerm) =
      fun i : Fin n => if (i : ℕ) + 1 = r' then (1 : ℤ) else 0 := by
    funext i
    have := i.isLt
    simp only [Function.comp_apply, Fin.revPerm_apply, Fin.val_rev]
    split_ifs <;> omega
  refine ⟨hs, k, w, e, hfc, N, h.relabelModule ρ, fun a => col a ∘ Fin.revPerm,
    h.isHighestWeightSum ρ hρ, fun c => ?_, w₀.map Fin.revPerm.symm,
    (h.isLongestWord_iff _).2 (by simpa [Function.comp_def] using hw₀), ?_⟩
  · obtain ⟨a, ha⟩ := hcol c
    exact ⟨a, by rw [← hwt]; exact congrArg (· ∘ Fin.revPerm) ha⟩
  · rw [h.braiding_eq, List.map_map, Equiv.self_comp_symm, List.map_id, h.braidValue_eq]
    refine congrArg _ (funext fun c => funext fun μ => if_congr ?_ rfl rfl)
    simp only [← hwt]
    exact exists_congr fun c' => and_congr_right fun _ =>
      (Fin.revPerm.surjective.injective_comp_right.eq_iff).symm

/-- The value of the unknot at `a = q ^ g` is not zero if no factor vanishes there. -/
theorem specialises_unknotValue {L : Type*} [Field L] [Algebra ℚ L] (u : Lˣ)
    (hu : ¬ IsOfFinOrder u) {g : ℤ} {r : ℕ} (hg : ∀ i < r, g + (i : ℤ) ≠ 0) :
    ∃ z, z ≠ 0 ∧ Specialises (powHom u g) (symmetricUnknotValue r) z := by
  have hne : ∀ m : ℤ, m ≠ 0 → ((u ^ m : Lˣ) : L) - ((u ^ (-m) : Lˣ) : L) ≠ 0 := fun m hm => by
    rw [sub_ne_zero]
    intro h
    refine hu (isOfFinOrder_iff_zpow_eq_one.2 ⟨m + m, by omega, ?_⟩)
    rw [zpow_add]
    nth_rewrite 1 [Units.ext h]
    rw [← zpow_add, neg_add_cancel, zpow_zero]
  refine ⟨∏ i ∈ Finset.range r, (((u ^ (g + i) : Lˣ) : L) -
      ((u ^ (-(g + i)) : Lˣ) : L)) /
      (((u ^ ((i : ℤ) + 1) : Lˣ) : L) - ((u ^ (-((i : ℤ) + 1)) : Lˣ) : L)),
    Finset.prod_ne_zero_iff.2 fun i hi => div_ne_zero (hne _ ?_) (hne _ (by omega)),
    Specialises.prod _ fun i _ => ((?_ : Specialises _ _ _).sub ?_).div
      ((?_ : Specialises _ _ _).sub ?_) (hne _ (by omega))⟩
  · exact hg i (Finset.mem_range.1 hi)
  · rw [show AQField.a * AQField.q ^ i = AQField.a ^ (1 : ℤ) * AQField.q ^ ((i : ℤ)) by
      rw [zpow_one, zpow_natCast]]
    simpa using specialises_zpow_mul u g 1 i
  · rw [show (AQField.a * AQField.q ^ i)⁻¹ = AQField.a ^ (-1 : ℤ) * AQField.q ^ (-(i : ℤ)) by
      rw [mul_inv, zpow_neg, zpow_neg, zpow_one, zpow_natCast]]
    have h := specialises_zpow_mul u g (-1) (-(i : ℤ))
    rwa [show g * -1 + -(i : ℤ) = -(g + i) by ring] at h
  · rw [show AQField.q ^ (i + 1) = AQField.a ^ (0 : ℤ) * AQField.q ^ ((i : ℤ) + 1) by
      rw [zpow_zero, one_mul, ← zpow_natCast]; push_cast; ring_nf]
    have h := specialises_zpow_mul u g 0 ((i : ℤ) + 1)
    rwa [mul_zero, zero_add] at h
  · rw [show (AQField.q ^ (i + 1))⁻¹ = AQField.a ^ (0 : ℤ) * AQField.q ^ (-((i : ℤ) + 1)) by
      rw [zpow_zero, one_mul, zpow_neg, ← zpow_natCast]; push_cast; ring_nf]
    have h := specialises_zpow_mul u g 0 (-((i : ℤ) + 1))
    rwa [mul_zero, zero_add] at h

/-- The parameter `-t ^ (-N)`. -/
def negInvPow (N : ℕ) : (RatFunc ℚ)ˣ :=
  -((Units.mk0 RatFunc.X RatFunc.X_ne_zero) ^ N)⁻¹

/-- It is transcendental. -/
theorem transcendental_negInvPow {N : ℕ} (hN : 0 < N) :
    Transcendental ℚ (negInvPow N : RatFunc ℚ) := fun h =>
  transcendental_t.2.pow hN (by simpa [negInvPow] using h.neg.inv)

/-- It is not a root of unity. -/
theorem not_isOfFinOrder_negInvPow {N : ℕ} (hN : 0 < N) : ¬ IsOfFinOrder (negInvPow N) := by
  intro h
  obtain ⟨m, hm, h1⟩ := isOfFinOrder_iff_pow_eq_one.1 h
  exact transcendental_negInvPow hN ⟨Polynomial.X ^ m - 1, Polynomial.X_pow_sub_C_ne_zero hm 1, by
    rw [map_sub, map_pow, Polynomial.aeval_X, map_one, ← Units.val_pow_eq_pow_val, h1,
      Units.val_one, sub_self]⟩

/-- **The reduced values of `S^r` and `S^(N - r)` agree at `a = q ^ (-N)`.** -/
theorem exists_specialises_reflect {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    {P : ℕ → AQField} (hP : IsReducedSymmetricColouredHomfly K P) (r : ℕ) :
    ∃ B : ℕ, ∀ N : ℕ, B < N → Even N → ∃ y,
      Specialises (powHom (negInvPow N) (-(N : ℤ))) (P r) y ∧
        Specialises (powHom (negInvPow N) (-(N : ℤ))) (P (N - r)) y := by
  refine ⟨r, fun N hN heven => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  have heven' : Even ((n + 1 : ℕ) : ℤ) := by exact_mod_cast heven
  have hu := not_isOfFinOrder_negInvPow (Nat.succ_pos n)
  -- the value of a column
  have key : ∀ (K' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) (x : ℕ → AQField),
      IsSymmetricColouredHomfly K' x → ∀ j, j ≤ n + 1 → ∀ y₀,
        IsLinkValue (CartanDatum.typeA n) (Units.mk0 RatFunc.X RatFunc.X_ne_zero)
          ⟨K'.toSphere, fun _ => 0⟩ (fun _ i => if (i : ℕ) + 1 = j then 1 else 0) y₀ →
        Specialises (powHom (negInvPow (n + 1)) (-((n + 1 : ℕ) : ℤ))) (x j) y₀ := by
    intro K' x hx j hj y₀ hy₀
    obtain ⟨L', hL, hsl, hy⟩ := hx j
    exact specialises_row_of_column hL (hsl 0 L' rfl rfl) hy heven' hj hy₀
  have hdom : (CartanDatum.typeA n).IsDominant
      fun i : Fin n => if (i : ℕ) + 1 = r then (1 : ℤ) else 0 := fun i => by
    simp only
    split_ifs <;> omega
  obtain ⟨y₀, hy₀⟩ := exists_isLinkValue (CartanDatum.typeA n)
    (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) (CartanDatum.isFiniteType_typeA n)
    (not_isOfFinOrder_of_transcendental _ transcendental_t.1) ⟨K.toSphere, fun _ => 0⟩
    (fun _ i => if (i : ℕ) + 1 = r then (1 : ℤ) else 0) fun _ => hdom
  obtain ⟨z₀, hz₀⟩ := exists_isLinkValue (CartanDatum.typeA n)
    (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) (CartanDatum.isFiniteType_typeA n)
    (not_isOfFinOrder_of_transcendental _ transcendental_t.1) ⟨Knot.unknot.toSphere, fun _ => 0⟩
    (fun _ i => if (i : ℕ) + 1 = r then (1 : ℤ) else 0) fun _ => hdom
  have hy₁ := isLinkValue_column_reflect (r' := n + 1 - r) (by omega) hy₀
  have hz₁ := isLinkValue_column_reflect (r' := n + 1 - r) (by omega) hz₀
  have hU : IsSymmetricColouredHomfly Knot.unknot symmetricUnknotValue :=
    isSymmetricColouredHomfly_unknot
  have huse : ∀ j, j ≤ n + 1 → ∀ y y', Specialises (powHom (negInvPow (n + 1))
      (-((n + 1 : ℕ) : ℤ))) (P j * symmetricUnknotValue j) y →
      Specialises (powHom (negInvPow (n + 1)) (-((n + 1 : ℕ) : ℤ))) (symmetricUnknotValue j) y' →
      Specialises (powHom (negInvPow (n + 1)) (-((n + 1 : ℕ) : ℤ))) (P j) (y / y') := by
    intro j hj y y' h h'
    obtain ⟨z, hz, hz'⟩ := specialises_unknotValue (negInvPow (n + 1)) hu
      (g := -((n + 1 : ℕ) : ℤ)) (r := j) (fun i hi => by omega)
    have he := h'.unique hz'
    subst he
    have := h.div h' hz
    rwa [mul_div_cancel_right₀ _ (h'.ne_zero hz)] at this
  exact ⟨y₀ / z₀, huse r (by omega) _ _ (key K _ hP r (by omega) _ hy₀)
      (key _ _ hU r (by omega) _ hz₀),
    huse _ (Nat.sub_le _ _) _ _ (key K _ hP _ (Nat.sub_le _ _) _ hy₁)
      (key _ _ hU _ (Nat.sub_le _ _) _ hz₁)⟩

end Homfly.SymColour
