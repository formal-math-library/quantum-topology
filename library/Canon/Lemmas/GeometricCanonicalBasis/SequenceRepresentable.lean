import Canon.Lemmas.GeometricCanonicalBasis.FlagMorphisms
import Canon.Lemmas.GeometricCanonicalBasis.LocusRepresentable
import Canon.FurtherNotions.GeometricCanonicalBasis.ExactSequence

/-!
# The functor of exact sequences of representations is representable

The entries of its five families of matrices make an exact sequence of representations a point of an
affine space, subject to polynomial equations and to the open condition that the first homomorphism
is injective and the second one surjective.
-/

universe u

open CategoryTheory AlgebraicGeometry

namespace ComparisonTheorems.GeometricCanonicalBasis

variable {I Ω : Type u} (out inn : Ω → I) (k : Type u) [Field k]

/-- The index set of the entries of the five families of matrices of an exact sequence. -/
abbrev SequenceIndex (t w : I → ℕ) : Type u :=
  (Σ h : Ω, Fin (w (inn h)) × Fin (w (out h))) ⊕
    (Σ h : Ω, Fin ((t + w) (inn h)) × Fin ((t + w) (out h))) ⊕
      (Σ h : Ω, Fin (t (inn h)) × Fin (t (out h))) ⊕
        (Σ i : I, Fin ((t + w) i) × Fin (w i)) ⊕ (Σ i : I, Fin (t i) × Fin ((t + w) i))

section Representable

variable {out inn k} {t w : I → ℕ} {S S' : Scheme.{u}}

/-- The entries of the matrices of an exact sequence. -/
noncomputable def RepSequence.entries (q : RepSequence out inn k t w S) :
    SequenceIndex out inn t w → Γ(S, ⊤) :=
  Sum.elim (fun p => pointMatrix q.sub p.1 p.2.1 p.2.2) <|
    Sum.elim (fun p => pointMatrix q.mid p.1 p.2.1 p.2.2) <|
      Sum.elim (fun p => pointMatrix q.quot p.1 p.2.1 p.2.2) <|
        Sum.elim (fun p => q.inc p.1 p.2.1 p.2.2) fun p => q.proj p.1 p.2.1 p.2.2

/-- The entries are compatible with inverse images. -/
theorem RepSequence.pullback_entries (f : S' ⟶ S) (q : RepSequence out inn k t w S) :
    (q.pullback f).entries = f.appTop ∘ q.entries := by
  ext p
  rcases p with p | p | p | p | p
  · exact congrFun (congrFun (pointMatrix_comp f q.sub p.1) p.2.1) p.2.2
  · exact congrFun (congrFun (pointMatrix_comp f q.mid p.1) p.2.1) p.2.2
  · exact congrFun (congrFun (pointMatrix_comp f q.quot p.1) p.2.1) p.2.2
  · rfl
  · rfl

/-- The morphism to an affine space given by the entries of the matrices of an exact sequence. -/
noncomputable def RepSequence.toAffineSpace (q : RepSequence out inn k t w S) :
    S ⟶ 𝔸(SequenceIndex out inn t w; Spec (.of k)) :=
  AffineSpace.homOfVector (q.mid ≫ repSpace out inn k (t + w) ↘ Spec (.of k)) q.entries

/-- The point of the affine space is compatible with inverse images. -/
theorem RepSequence.pullback_toAffineSpace (f : S' ⟶ S) (q : RepSequence out inn k t w S) :
    (q.pullback f).toAffineSpace = f ≫ q.toAffineSpace := by
  unfold toAffineSpace
  rw [AffineSpace.comp_homOfVector, pullback_entries, pullback_mid, Category.assoc]

/-- An exact sequence is determined by its point of the affine space. -/
theorem RepSequence.toAffineSpace_injective :
    Function.Injective (toAffineSpace : RepSequence out inn k t w S → _) := by
  intro q q' h
  have h0 := congrArg (· ≫ 𝔸(SequenceIndex out inn t w; Spec (.of k)) ↘ Spec (.of k)) h
  have h1 := fun p => congrArg (fun x => x.appTop (AffineSpace.coord _ p)) h
  simp only [toAffineSpace, AffineSpace.homOfVector_over,
    AffineSpace.homOfVector_appTop_coord] at h0 h1
  have hs (h) : pointMatrix q.sub h = pointMatrix q'.sub h :=
    Matrix.ext fun a b => h1 (.inl ⟨h, a, b⟩)
  have hm (h) : pointMatrix q.mid h = pointMatrix q'.mid h :=
    Matrix.ext fun a b => h1 (.inr (.inl ⟨h, a, b⟩))
  have hq (h) : pointMatrix q.quot h = pointMatrix q'.quot h :=
    Matrix.ext fun a b => h1 (.inr (.inr (.inl ⟨h, a, b⟩)))
  ext1
  · exact hom_repSpace_ext (by rw [q.sub_over, q'.sub_over, h0]) hs
  · exact hom_repSpace_ext h0 hm
  · exact hom_repSpace_ext (by rw [q.quot_over, q'.quot_over, h0]) hq
  · exact funext fun i => Matrix.ext fun a b => h1 (.inr (.inr (.inr (.inl ⟨i, a, b⟩))))
  · exact funext fun i => Matrix.ext fun a b => h1 (.inr (.inr (.inr (.inr ⟨i, a, b⟩))))

end Representable

/-- The points of the affine space that come from exact sequences are given by equations and an open
condition. -/
theorem RepSequence.exists_locus [Finite I] (t w : I → ℕ) :
    ∃ (s : Set Γ(𝔸(SequenceIndex out inn t w; Spec (.of k)), ⊤))
      (U : 𝔸(SequenceIndex out inn t w; Spec (.of k)).Opens), ∀ (S : Scheme.{u}) (x : S ⟶ _),
        (∃ q : RepSequence out inn k t w S, q.toAffineSpace = x) ↔
          (∀ f ∈ s, x.appTop f = 0) ∧ ∀ p, x p ∈ U := by
  let X := 𝔸(SequenceIndex out inn t w; Spec (.of k))
  let sub : X ⟶ repSpace out inn k w :=
    AffineSpace.homOfVector (X ↘ Spec (.of k)) fun p => AffineSpace.coord _ (.inl p)
  let mid : X ⟶ repSpace out inn k (t + w) :=
    AffineSpace.homOfVector (X ↘ Spec (.of k)) fun p => AffineSpace.coord _ (.inr (.inl p))
  let quot : X ⟶ repSpace out inn k t :=
    AffineSpace.homOfVector (X ↘ Spec (.of k)) fun p => AffineSpace.coord _ (.inr (.inr (.inl p)))
  let inc (i : I) : Matrix (Fin ((t + w) i)) (Fin (w i)) Γ(X, ⊤) :=
    .of fun a b => AffineSpace.coord _ (.inr (.inr (.inr (.inl ⟨i, a, b⟩))))
  let proj (i : I) : Matrix (Fin (t i)) (Fin ((t + w) i)) Γ(X, ⊤) :=
    .of fun a b => AffineSpace.coord _ (.inr (.inr (.inr (.inr ⟨i, a, b⟩))))
  let s : Set Γ(X, ⊤) :=
    {f | (∃ h a b, f = (pointMatrix mid h * inc (out h) - inc (inn h) * pointMatrix sub h) a b) ∨
      (∃ h a b, f = (proj (inn h) * pointMatrix mid h - pointMatrix quot h * proj (out h)) a b) ∨
      ∃ i a b, f = (proj i * inc i) a b}
  let U : X.Opens := ⟨⋂ i,
    {x | Function.Injective ((inc i).map (X.evaluation ⊤ x trivial)).mulVec} ∩
      {x | Function.Surjective ((proj i).map (X.evaluation ⊤ x trivial)).mulVec},
    isOpen_iInter_of_finite fun i =>
      (isOpen_setOf_injective_mulVec (inc i)).inter (isOpen_setOf_surjective_mulVec (proj i))⟩
  refine ⟨s, U, fun S x => ⟨?_, fun ⟨hs, hU⟩ => ?_⟩⟩
  · rintro ⟨q, rfl⟩
    have h0 : q.toAffineSpace ≫ X ↘ Spec (.of k) =
      q.mid ≫ repSpace out inn k (t + w) ↘ Spec (.of k) := AffineSpace.homOfVector_over _ _
    have h1 (p) : q.toAffineSpace.appTop (AffineSpace.coord _ p) = q.entries p :=
      AffineSpace.homOfVector_appTop_coord _ _ p
    have hsub : q.toAffineSpace ≫ sub = q.sub := by
      rw [AffineSpace.comp_homOfVector, h0, ← q.sub_over]
      exact AffineSpace.hom_ext (AffineSpace.homOfVector_over _ _) fun p =>
        (AffineSpace.homOfVector_appTop_coord _ _ p).trans (h1 _)
    have hmid : q.toAffineSpace ≫ mid = q.mid := by
      rw [AffineSpace.comp_homOfVector, h0]
      exact AffineSpace.hom_ext (AffineSpace.homOfVector_over _ _) fun p =>
        (AffineSpace.homOfVector_appTop_coord _ _ p).trans (h1 _)
    have hquot : q.toAffineSpace ≫ quot = q.quot := by
      rw [AffineSpace.comp_homOfVector, h0, ← q.quot_over]
      exact AffineSpace.hom_ext (AffineSpace.homOfVector_over _ _) fun p =>
        (AffineSpace.homOfVector_appTop_coord _ _ p).trans (h1 _)
    have hinc (i) : (inc i).map q.toAffineSpace.appTop = q.inc i :=
      Matrix.ext fun a b => h1 _
    have hproj (i) : (proj i).map q.toAffineSpace.appTop = q.proj i :=
      Matrix.ext fun a b => h1 _
    refine ⟨?_, fun p => Set.mem_iInter.2 fun i => ⟨?_, ?_⟩⟩
    · rintro _ (⟨h, a, b, rfl⟩ | ⟨h, a, b, rfl⟩ | ⟨i, a, b, rfl⟩)
      · refine (map_sub _ _ _).trans (sub_eq_zero.2 ?_)
        have e := q.mid_mul_inc h
        rw [← hmid, ← hsub, pointMatrix_comp, pointMatrix_comp, ← hinc, ← hinc, ← Matrix.map_mul,
          ← Matrix.map_mul] at e
        exact congrFun (congrFun e a) b
      · refine (map_sub _ _ _).trans (sub_eq_zero.2 ?_)
        have e := q.proj_mul_mid h
        rw [← hmid, ← hquot, pointMatrix_comp, pointMatrix_comp, ← hproj, ← hproj, ← Matrix.map_mul,
          ← Matrix.map_mul] at e
        exact congrFun (congrFun e a) b
      · have e := q.proj_mul_inc i
        rw [← hproj, ← hinc, ← Matrix.map_mul] at e
        exact congrFun (congrFun e a) b
    · have e := q.injective i p
      rw [← hinc, map_appTop_evaluation] at e
      exact (injective_mulVec_map_iff _ _).1 e
    · have e := q.surjective i p
      rw [← hproj, map_appTop_evaluation] at e
      exact (surjective_mulVec_map_iff _ _).1 e
  · refine ⟨⟨x ≫ sub, x ≫ mid, x ≫ quot, fun i => (inc i).map x.appTop,
      fun i => (proj i).map x.appTop, ?_, ?_, fun h => ?_, fun h => ?_, fun i => ?_, fun i p => ?_,
      fun i p => ?_⟩, ?_⟩
    · simp [sub, mid]
    · simp [quot, mid]
    · rw [pointMatrix_comp, pointMatrix_comp, ← Matrix.map_mul, ← Matrix.map_mul]
      refine Matrix.ext fun a b => sub_eq_zero.1 ?_
      exact (map_sub _ _ _).symm.trans (hs _ (.inl ⟨h, a, b, rfl⟩))
    · rw [pointMatrix_comp, pointMatrix_comp, ← Matrix.map_mul, ← Matrix.map_mul]
      refine Matrix.ext fun a b => sub_eq_zero.1 ?_
      exact (map_sub _ _ _).symm.trans (hs _ (.inr (.inl ⟨h, a, b, rfl⟩)))
    · rw [← Matrix.map_mul]
      exact Matrix.ext fun a b => hs _ (.inr (.inr ⟨i, a, b, rfl⟩))
    · rw [map_appTop_evaluation]
      exact (injective_mulVec_map_iff _ _).2 (Set.mem_iInter.1 (hU p) i).1
    · rw [map_appTop_evaluation]
      exact (surjective_mulVec_map_iff _ _).2 (Set.mem_iInter.1 (hU p) i).2
    · refine AffineSpace.hom_ext ((AffineSpace.homOfVector_over _ _).trans ?_) fun p =>
        (AffineSpace.homOfVector_appTop_coord _ _ p).trans ?_
      · exact (Category.assoc _ _ _).trans (congrArg (x ≫ ·) (AffineSpace.homOfVector_over _ _))
      · rcases p with p | p | p | p | p
        · exact (congrFun (congrFun (pointMatrix_comp x sub p.1) p.2.1) p.2.2).trans
            (congrArg x.appTop (AffineSpace.homOfVector_appTop_coord _ _ p))
        · exact (congrFun (congrFun (pointMatrix_comp x mid p.1) p.2.1) p.2.2).trans
            (congrArg x.appTop (AffineSpace.homOfVector_appTop_coord _ _ p))
        · exact (congrFun (congrFun (pointMatrix_comp x quot p.1) p.2.1) p.2.2).trans
            (congrArg x.appTop (AffineSpace.homOfVector_appTop_coord _ _ p))
        · rfl
        · rfl

instance [Finite I] (t w : I → ℕ) : (repSequenceFunctor out inn k t w).IsRepresentable := by
  obtain ⟨s, U, h⟩ := RepSequence.exists_locus out inn k t w
  exact isRepresentable_of_locus s U
    { app := fun S => ↾fun q => q.toAffineSpace
      naturality := fun S S' f => ConcreteCategory.hom_ext _ _ fun q =>
        RepSequence.pullback_toAffineSpace f.unop q }
    (fun S => RepSequence.toAffineSpace_injective) h

end ComparisonTheorems.GeometricCanonicalBasis
