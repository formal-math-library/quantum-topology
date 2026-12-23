import Canon.Lemmas.GeometricCanonicalBasis.FlagChart
import Canon.Lemmas.GeometricCanonicalBasis.SequenceRepresentable

/-!
# Families of exact sequences of representations

* `RepSequence.existsUnique`: a family of exact sequences of representations of a graph is the same
  as a family of representations on the middle with an exact sequence of bundles that it stabilises.
-/

universe u

open CategoryTheory AlgebraicGeometry

namespace ComparisonTheorems.GeometricCanonicalBasis

section Factor

open Matrix in
/-- In a split exact sequence a vector that goes to zero comes from the left. -/
theorem mul_mul_eq_of_splitting {R l m n r : Type*} [CommRing R] [Fintype l] [Fintype m] [Fintype n]
    [DecidableEq l] [DecidableEq m] [DecidableEq n]
    (h : Fintype.card n = Fintype.card l + Fintype.card m) {A : Matrix n m R} {B : Matrix n l R}
    {P : Matrix l n R} {C : Matrix m n R} (hPA : P * A = 0) (hPB : P * B = 1) (hCA : C * A = 1)
    {M : Matrix n r R} (hM : P * M = 0) : A * (C * M) = M := by
  have h₁ : P.fromRows (C - C * B * P) * B.fromCols A = 1 := by
    rw [fromRows_mul_fromCols, hPB, hPA, Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_assoc, hPB,
      Matrix.mul_one, sub_self, Matrix.mul_assoc (C * B), hPA, Matrix.mul_zero, hCA, sub_zero,
      fromBlocks_one]
  have h₂ := (mul_eq_one_comm_of_card_eq _ _ R (by rw [Fintype.card_sum, h])).1 h₁
  rw [fromCols_mul_fromRows] at h₂
  have h₃ := congrArg (· * M) h₂
  simpa [Matrix.add_mul, Matrix.mul_assoc, Matrix.sub_mul, hM] using h₃

variable {S : Scheme.{u}}

/-- A matrix of functions and its restriction to an open set have the same germs at the points of
this set. -/
theorem restrictMatrix_germ {m n : Type*} (A : Matrix m n Γ(S, ⊤)) {U : S.Opens} (s : S)
    (hs : s ∈ U) : (restrictMatrix A U).map (S.presheaf.germ U s hs) =
      A.map (S.presheaf.germ ⊤ s trivial) :=
  Matrix.ext fun _ _ => TopCat.Presheaf.germ_res_apply S.presheaf _ s hs _

/-- In a family of exact sequences of vector spaces, a homomorphism to the middle whose composition
with the second map is zero factors through the first map, in one way. -/
theorem existsUnique_mul_eq {l m n r : Type*} [Fintype l] [Fintype m] [Fintype n]
    (h : Fintype.card n = Fintype.card l + Fintype.card m) {A : Matrix n m Γ(S, ⊤)}
    {P : Matrix l n Γ(S, ⊤)} (hPA : P * A = 0)
    (hA : ∀ s, Function.Injective (A.map (S.evaluation ⊤ s trivial)).mulVec)
    (hP : ∀ s, Function.Surjective (P.map (S.evaluation ⊤ s trivial)).mulVec)
    {M : Matrix n r Γ(S, ⊤)} (hM : P * M = 0) : ∃! N : Matrix m r Γ(S, ⊤), A * N = M := by
  classical
  have key (s : S) : ∃ U : S.Opens, s ∈ U ∧ ∃ C : Matrix m n Γ(S, U), C * restrictMatrix A U = 1 ∧
      restrictMatrix A U * (C * restrictMatrix M U) = restrictMatrix M U := by
    obtain ⟨U₁, h₁, B, hB⟩ := exists_opens_right_inverse P s (hP s)
    obtain ⟨U₂, h₂, C, hC⟩ := exists_opens_left_inverse A s (hA s)
    let j₁ : U₁ ⊓ U₂ ⟶ U₁ := homOfLE inf_le_left
    let j₂ : U₁ ⊓ U₂ ⟶ U₂ := homOfLE inf_le_right
    have hC' : C.map (S.presheaf.map j₂.op) * restrictMatrix A (U₁ ⊓ U₂) = 1 := by
      rw [← restrictMatrix_map _ j₂, ← Matrix.map_mul, hC,
        Matrix.map_one _ (map_zero _) (map_one _)]
    refine ⟨U₁ ⊓ U₂, ⟨h₁, h₂⟩, C.map (S.presheaf.map j₂.op), hC', mul_mul_eq_of_splitting h
      (P := restrictMatrix P (U₁ ⊓ U₂)) (B := B.map (S.presheaf.map j₁.op)) ?_ ?_ hC' ?_⟩
    · unfold restrictMatrix
      rw [← Matrix.map_mul, hPA, Matrix.map_zero _ (map_zero _)]
    · rw [← restrictMatrix_map _ j₁, ← Matrix.map_mul, hB,
        Matrix.map_one _ (map_zero _) (map_one _)]
    · unfold restrictMatrix
      rw [← Matrix.map_mul, hM, Matrix.map_zero _ (map_zero _)]
  choose U hU C hC hCM using key
  have uniq (s t : S) (ht : t ∈ U s) {N N' : Matrix m r (S.presheaf.stalk t)}
      (h : A.map (S.presheaf.germ ⊤ t trivial) * N = A.map (S.presheaf.germ ⊤ t trivial) * N') :
      N = N' := by
    have e := congrArg (fun X : Matrix _ _ _ => X.map (S.presheaf.germ (U s) t ht)) (hC s)
    simp only [Matrix.map_mul, restrictMatrix_germ, Matrix.map_one _ (map_zero _) (map_one _)] at e
    rw [← Matrix.one_mul N, ← Matrix.one_mul N', ← e, Matrix.mul_assoc, h, Matrix.mul_assoc]
  have hloc (s t : S) (ht : t ∈ U s) : A.map (S.presheaf.germ ⊤ t trivial) *
      (C s * restrictMatrix M (U s)).map (S.presheaf.germ (U s) t ht) =
        M.map (S.presheaf.germ ⊤ t trivial) := by
    have e := congrArg (fun X : Matrix _ _ _ => X.map (S.presheaf.germ (U s) t ht)) (hCM s)
    simpa only [Matrix.map_mul, restrictMatrix_germ] using e
  have glue (a : m) (b : r) := exists_section_of_germ
    (fun t => S.presheaf.germ (U t) t (hU t) ((C t * restrictMatrix M (U t)) a b))
    fun s => ⟨U s, hU s, (C s * restrictMatrix M (U s)) a b, fun t ht =>
      congrFun (congrFun (uniq s t ht ((hloc s t ht).trans (hloc t t (hU t)).symm)) a) b⟩
  choose N hN using glue
  have hN' (t : S) : (Matrix.of N).map (S.presheaf.germ ⊤ t trivial) =
      (C t * restrictMatrix M (U t)).map (S.presheaf.germ (U t) t (hU t)) :=
    Matrix.ext fun a b => hN a b t
  refine ⟨.of N, Matrix.ext fun a b => section_ext fun t => ?_, fun N' h' => Matrix.ext fun a b =>
    section_ext fun t => ?_⟩
  · have e := hloc t t (hU t)
    rw [← hN', ← Matrix.map_mul] at e
    exact congrFun (congrFun e a) b
  · refine congrFun (congrFun (uniq t t (hU t) (N := N'.map (S.presheaf.germ ⊤ t trivial))
      (N' := (Matrix.of N).map (S.presheaf.germ ⊤ t trivial)) ?_) a) b
    rw [hN', hloc, ← Matrix.map_mul, show A * N' = M from h']

/-- In a family of exact sequences of vector spaces, a homomorphism from the middle whose
composition with the first map is zero factors through the second map, in one way. -/
theorem existsUnique_eq_mul {l m n r : Type*} [Fintype l] [Fintype m] [Fintype n]
    (h : Fintype.card n = Fintype.card l + Fintype.card m) {A : Matrix n m Γ(S, ⊤)}
    {P : Matrix l n Γ(S, ⊤)} (hPA : P * A = 0)
    (hA : ∀ s, Function.Injective (A.map (S.evaluation ⊤ s trivial)).mulVec)
    (hP : ∀ s, Function.Surjective (P.map (S.evaluation ⊤ s trivial)).mulVec)
    {M : Matrix r n Γ(S, ⊤)} (hM : M * A = 0) : ∃! N : Matrix r l Γ(S, ⊤), N * P = M := by
  classical
  obtain ⟨N, hN, hN'⟩ := existsUnique_mul_eq (A := P.transpose) (P := A.transpose)
    (M := M.transpose) (h.trans (add_comm _ _))
    (by rw [← Matrix.transpose_mul, hPA, Matrix.transpose_zero])
    (fun s => (surjective_mulVec_iff _).1 (hP s)) (fun s => (surjective_mulVec_iff _).2 (hA s))
    (by rw [← Matrix.transpose_mul, hM, Matrix.transpose_zero])
  refine ⟨N.transpose, ?_, fun N' h' => ?_⟩
  · exact Matrix.transpose_injective ((Matrix.transpose_mul _ _).trans hN)
  · exact Matrix.transpose_injective (hN' N'.transpose
      ((Matrix.transpose_mul _ _).symm.trans (congrArg Matrix.transpose h')))

end Factor

namespace RepSequence

variable {I Ω : Type u} {out inn : Ω → I} {k : Type u} [Field k] {t w : I → ℕ} {S S' : Scheme.{u}}

/-- The family of representations with given matrices of functions as coordinates has these
matrices. -/
theorem pointMatrix_homOfVector {d : I → ℕ} (f : S ⟶ Spec (.of k))
    (A : ∀ h : Ω, Matrix (Fin (d (inn h))) (Fin (d (out h))) Γ(S, ⊤)) (h : Ω) :
    pointMatrix (d := d) (AffineSpace.homOfVector f fun p => A p.1 p.2.1 p.2.2) h = A h :=
  Matrix.ext fun _ _ => AffineSpace.homOfVector_appTop_coord _ _ _

/-- A family of representations with an exact sequence of bundles that it stabilises induces
representations on both ends of the sequence. -/
theorem existsUnique (x : S ⟶ repSpace out inn k (t + w))
    (inc : ∀ i, Matrix (Fin ((t + w) i)) (Fin (w i)) Γ(S, ⊤))
    (proj : ∀ i, Matrix (Fin (t i)) (Fin ((t + w) i)) Γ(S, ⊤)) (h₀ : ∀ i, proj i * inc i = 0)
    (h₁ : ∀ i s, Function.Injective ((inc i).map (S.evaluation ⊤ s trivial)).mulVec)
    (h₂ : ∀ i s, Function.Surjective ((proj i).map (S.evaluation ⊤ s trivial)).mulVec)
    (hx : ∀ h, proj (inn h) * pointMatrix x h * inc (out h) = 0) :
    ∃! q : RepSequence out inn k t w S, q.mid = x ∧ q.inc = inc ∧ q.proj = proj := by
  have key₁ (h : Ω) := existsUnique_mul_eq (by simp only [Fintype.card_fin]; rfl) (h₀ (inn h))
    (h₁ (inn h)) (h₂ (inn h)) ((Matrix.mul_assoc _ _ _).symm.trans (hx h))
  have key₂ (h : Ω) := existsUnique_eq_mul (by simp only [Fintype.card_fin]; rfl) (h₀ (out h))
    (h₁ (out h)) (h₂ (out h)) (hx h)
  choose A hA hA' using key₁
  choose B hB hB' using key₂
  let f : S ⟶ Spec (.of k) := x ≫ repSpace out inn k _ ↘ Spec (.of k)
  have hs (h : Ω) := pointMatrix_homOfVector f A h
  have hq (h : Ω) := pointMatrix_homOfVector f B h
  refine ⟨⟨AffineSpace.homOfVector f fun p => A p.1 p.2.1 p.2.2, x,
    AffineSpace.homOfVector f fun p => B p.1 p.2.1 p.2.2, inc, proj,
    AffineSpace.homOfVector_over _ _, AffineSpace.homOfVector_over _ _, fun h => ?_, fun h => ?_,
    h₀, h₁, h₂⟩, ⟨rfl, rfl, rfl⟩, ?_⟩
  · exact (hA h).symm.trans (congrArg (inc (inn h) * ·) (hs h).symm)
  · exact (hB h).symm.trans (congrArg (· * proj (out h)) (hq h).symm)
  · rintro q ⟨rfl, rfl, rfl⟩
    refine RepSequence.ext ?_ rfl ?_ rfl rfl
    · refine hom_repSpace_ext (q.sub_over.trans (AffineSpace.homOfVector_over _ _).symm) fun h => ?_
      exact (hA' h _ (q.mid_mul_inc h).symm).trans (hs h).symm
    · refine hom_repSpace_ext (q.quot_over.trans (AffineSpace.homOfVector_over _ _).symm)
        fun h => ?_
      exact (hB' h _ (q.proj_mul_mid h).symm).trans (hq h).symm

end RepSequence

end ComparisonTheorems.GeometricCanonicalBasis
