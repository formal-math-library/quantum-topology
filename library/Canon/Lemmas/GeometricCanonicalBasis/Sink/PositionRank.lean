import Canon.Lemmas.GeometricCanonicalBasis.AdaptedMatrix
import Canon.Lemmas.GeometricCanonicalBasis.FibreRank
import Canon.Lemmas.GeometricCanonicalBasis.Sink.PositionSpan

/-!
# The position of a flag with respect to the image of a matrix

For a partial flag `V` in the trivial bundle of rank `n` on `T`, and a matrix `X` of functions with
`n` rows, the dimension of the sum of a step of `V` with the image of `X` is a function on the
points of `T`. It is lower semicontinuous and compatible with morphisms.
-/

universe u

open CategoryTheory AlgebraicGeometry Module

namespace ComparisonTheorems.GeometricCanonicalBasis

/-- A homomorphism of rings is compatible with sums of submodules. -/
theorem span_comp_image_sup {R S κ : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (M N : Submodule R (κ → R)) :
    Submodule.span S ((φ ∘ ·) '' ((M ⊔ N : Submodule R (κ → R)) : Set (κ → R))) =
      Submodule.span S ((φ ∘ ·) '' (M : Set (κ → R))) ⊔
        Submodule.span S ((φ ∘ ·) '' (N : Set (κ → R))) := by
  rw [← Submodule.span_union, ← Set.image_union, ← span_comp_image_span φ
    ((M : Set (κ → R)) ∪ N), Submodule.span_union, Submodule.span_eq, Submodule.span_eq]

/-- The dimension of a subspace does not change when the field is enlarged. -/
theorem finrank_span_comp {K L κ : Type*} [Field K] [Field L] [Finite κ] (φ : K →+* L)
    (W : Submodule K (κ → K)) :
    finrank L (Submodule.span L ((φ ∘ ·) '' (W : Set (κ → K)))) = finrank K W := by
  have := Fintype.ofFinite κ
  let b := finBasis K W
  let M : Matrix κ (Fin (finrank K W)) K := .of fun a i => (b i : κ → K) a
  have hM : LinearIndependent K M.col := b.linearIndependent.map' W.subtype W.ker_subtype
  have hW : Submodule.span K (Set.range M.col) = W := by
    have := congrArg (Submodule.map W.subtype) b.span_eq
    rwa [Submodule.map_span, ← Set.range_comp, Submodule.map_top, Submodule.range_subtype] at this
  have hL : LinearIndependent L (M.map φ).col := by
    rw [← Matrix.mulVec_injective_iff, injective_mulVec_map_iff, Matrix.mulVec_injective_iff]
    exact hM
  rw [← hW, span_comp_image_span, ← Set.range_comp]
  exact (finrank_span_eq_card hL).trans (finrank_span_eq_card hM).symm

variable {m n : ℕ} {μ : Fin m → ℕ} {N : Type*} {T T' : Scheme.{u}}

/-- The step of a flag with any number; the steps after the last one are zero. -/
noncomputable def BundleFlag.step (V : BundleFlag n μ T) (t : T) (r : ℕ) :
    Submodule (T.presheaf.stalk t) (Fin n → T.presheaf.stalk t) :=
  V.sub t ⟨min r m, Nat.lt_succ_of_le (min_le_right r m)⟩

/-- Up to the number `m`, these are the given steps of the flag. -/
theorem BundleFlag.step_val (V : BundleFlag n μ T) (t : T) (r : Fin (m + 1)) :
    V.step t r = V.sub t r :=
  congrArg (V.sub t) (Fin.ext (min_eq_left (Nat.le_of_lt_succ r.2)))

/-- A family of vectors that spans the given steps of a flag spans the steps with any number. -/
theorem BundleFlag.step_eq_flagStep {V : BundleFlag n μ T} {t : T}
    {b : (Σ r, Fin (μ r)) → Fin n → T.presheaf.stalk t}
    (h : ∀ r : Fin (m + 1), V.sub t r = flagStep level b r) (r : ℕ) :
    V.step t r = flagStep level b r := by
  refine (h _).trans ?_
  change flagStep level b (min r m) = _
  rcases le_total r m with hr | hr
  · rw [min_eq_left hr]
  · rw [min_eq_right hr, flagStep_eq_bot _ hr, flagStep_eq_bot _ le_rfl]

/-- The columns of an adapted matrix span the steps of the flag. -/
theorem BundleFlag.IsAdapted.step {V : BundleFlag n μ T}
    {G : Matrix (Fin n) (Σ r, Fin (μ r)) Γ(T, ⊤)} {G' : Matrix (Σ r, Fin (μ r)) (Fin n) Γ(T, ⊤)}
    (h : V.IsAdapted G G') (t : T) (r : ℕ) :
    V.step t r = flagStep level (fun j a => T.presheaf.germ ⊤ t trivial (G a j)) r :=
  V.step_eq_flagStep (h.sub t) r

/-- Near every point a flag has an adapted basis. -/
theorem BundleFlag.exists_isAdapted (V : BundleFlag n μ T) (t : T) :
    ∃ (U : T.Opens) (_ : t ∈ U) (G : Matrix (Fin n) (Σ r, Fin (μ r)) Γ(U, ⊤))
      (G' : Matrix (Σ r, Fin (μ r)) (Fin n) Γ(U, ⊤)), (V.pullback U.ι).IsAdapted G G' := by
  obtain ⟨U, ht, G, G', h⟩ := GeometricCanonicalBasis.exists_isAdapted (I := PUnit)
    (d := fun _ => n) (ν := fun r _ => μ r) (fun _ => V) t
  exact ⟨U, ht, G .unit, G' .unit, h .unit⟩

/-- The stalk of the image of a matrix of functions. -/
noncomputable def columnSpan (X : Matrix (Fin n) N Γ(T, ⊤)) (t : T) :
    Submodule (T.presheaf.stalk t) (Fin n → T.presheaf.stalk t) :=
  Submodule.span _ (Set.range fun l a => T.presheaf.germ ⊤ t trivial (X a l))

/-- The image of a matrix of functions is compatible with morphisms. -/
theorem columnSpan_map (f : T' ⟶ T) (X : Matrix (Fin n) N Γ(T, ⊤)) (t : T') :
    columnSpan (X.map f.appTop) t =
      Submodule.span _ ((f.stalkMap t ∘ ·) '' (columnSpan X (f t) : Set (Fin n → _))) := by
  refine Eq.trans ?_ (span_comp_image_span (f.stalkMap t).hom _).symm
  rw [← Set.range_comp, columnSpan]
  congr 2
  ext l a
  exact (Scheme.Hom.germ_stalkMap_apply f ⊤ t trivial _).symm

/-- The dimension of the fibre of a submodule at a point. -/
noncomputable def fibreRank {t : T}
    (M : Submodule (T.presheaf.stalk t) (Fin n → T.presheaf.stalk t)) : ℕ :=
  finrank (T.residueField t) (Submodule.span (T.residueField t)
    ((T.residue t ∘ ·) '' (M : Set (Fin n → T.presheaf.stalk t))))

/-- The dimension of the fibre does not change under pull-backs. -/
theorem fibreRank_span_stalkMap (f : T' ⟶ T) (t : T')
    (M : Submodule (T.presheaf.stalk (f t)) (Fin n → T.presheaf.stalk (f t))) :
    fibreRank (Submodule.span (T'.presheaf.stalk t)
      ((f.stalkMap t ∘ ·) '' (M : Set (Fin n → T.presheaf.stalk (f t))))) = fibreRank M := by
  refine Eq.trans ?_ (finrank_span_comp (f.residueFieldMap t).hom _)
  have h₁ := span_comp_image_span (T'.residue t).hom
    ((f.stalkMap t ∘ ·) '' (M : Set (Fin n → T.presheaf.stalk (f t))))
  have h₂ := span_comp_image_span (f.residueFieldMap t).hom
    ((T.residue (f t) ∘ ·) '' (M : Set (Fin n → T.presheaf.stalk (f t))))
  refine (congrArg (fun W : Submodule _ _ => finrank _ W) h₁).trans
    (Eq.trans ?_ (congrArg (fun W : Submodule _ _ => finrank _ W) h₂).symm)
  rw [Set.image_image, Set.image_image]
  congr! 4 with v

/-- The dimension of the sum of a step of a flag and the image of a matrix at a point. -/
noncomputable def BundleFlag.joinRank (V : BundleFlag n μ T) (X : Matrix (Fin n) N Γ(T, ⊤))
    (r : ℕ) (t : T) : ℕ :=
  fibreRank (V.step t r ⊔ columnSpan X t)

/-- The dimension of the sum is compatible with pull-backs. -/
theorem BundleFlag.joinRank_pullback (V : BundleFlag n μ T) (X : Matrix (Fin n) N Γ(T, ⊤))
    (f : T' ⟶ T) (r : ℕ) (t : T') :
    (V.pullback f).joinRank (X.map f.appTop) r t = V.joinRank X r (f t) := by
  rw [joinRank, columnSpan_map]
  refine Eq.trans ?_ (fibreRank_span_stalkMap f t _)
  congr 1
  exact (span_comp_image_sup (f.stalkMap t).hom _ _).symm

/-- The points at which the image of a matrix has dimension at least `c` form an open set. -/
theorem isOpen_setOf_le_fibreRank [Finite N] (X : Matrix (Fin n) N Γ(T, ⊤)) (c : ℕ) :
    IsOpen {t | c ≤ fibreRank (columnSpan X t)} := by
  have key (t : T) : c ≤ fibreRank (columnSpan X t) ↔ ∃ g : Fin c → N, Function.Injective
      ((X.submatrix id g).map (T.evaluation ⊤ t trivial)).mulVec := by
    have h : Submodule.span (T.residueField t) ((T.residue t ∘ ·) ''
        (columnSpan X t : Set (Fin n → T.presheaf.stalk t))) =
          Submodule.span (T.residueField t)
            (Set.range (X.map (T.evaluation ⊤ t trivial)).col) := by
      refine (span_comp_image_span (T.residue t).hom _).trans ?_
      rw [← Set.range_comp]
      rfl
    rw [fibreRank, h, le_finrank_span_range_iff]
    exact exists_congr fun g => Matrix.mulVec_injective_iff.symm
  simp only [key, Set.ofPred_exists]
  exact isOpen_iUnion fun g => isOpen_setOf_injective_mulVec _

/-- The dimension of the sum of a step of a flag and the image of a matrix is lower
semicontinuous. -/
theorem BundleFlag.isOpen_setOf_le_joinRank [Finite N] (V : BundleFlag n μ T)
    (X : Matrix (Fin n) N Γ(T, ⊤)) (r c : ℕ) : IsOpen {t | c ≤ V.joinRank X r t} := by
  refine isOpen_iff_forall_mem_open.2 fun t ht => ?_
  obtain ⟨U, htU, G, G', h⟩ := V.exists_isAdapted t
  let Y := (G.submatrix id (Subtype.val : {j // r ≤ level j} → _)).fromCols (X.map U.ι.appTop)
  have hY (s : U.toScheme) : fibreRank (columnSpan Y s) = V.joinRank X r (U.ι s) := by
    rw [← joinRank_pullback, joinRank, h.step, columnSpan, columnSpan, flagStep,
      ← Submodule.span_union, Set.image_eq_range]
    congr 2
    ext v
    simp [Y]
  refine ⟨U.ι '' {s | c ≤ fibreRank (columnSpan Y s)}, ?_,
    U.ι.isOpenEmbedding.isOpenMap _ (isOpen_setOf_le_fibreRank Y c), ⟨t, htU⟩, ?_, rfl⟩
  · rintro _ ⟨s, hs, rfl⟩
    exact (show c ≤ _ from hs).trans_eq (hY s)
  · exact (show c ≤ _ from ht).trans_eq (hY ⟨t, htU⟩).symm

/-- At a point an adapted basis is a basis over the residue field, and it computes the dimension of
the sum of a step of the flag and the image of a matrix. -/
theorem BundleFlag.IsAdapted.exists_basis_residueField {V : BundleFlag n μ T}
    {G : Matrix (Fin n) (Σ r, Fin (μ r)) Γ(T, ⊤)} {G' : Matrix (Σ r, Fin (μ r)) (Fin n) Γ(T, ⊤)}
    (h : V.IsAdapted G G') (X : Matrix (Fin n) N Γ(T, ⊤)) (t : T) :
    ∃ b : Basis (Σ r, Fin (μ r)) (T.residueField t) (Fin n → T.residueField t),
      (∀ v j, b.repr v j = (G'.map (T.evaluation ⊤ t trivial)).mulVec v j) ∧
      ∀ r, V.joinRank X r t = finrank (T.residueField t)
        ↥(Submodule.span (T.residueField t) (b '' {j | r ≤ level j}) ⊔ Submodule.span
          (T.residueField t) (Set.range (X.map (T.evaluation ⊤ t trivial)).col)) := by
  let φ := (T.evaluation ⊤ t trivial).hom
  have h₁ : G.map φ * G'.map φ = 1 := by
    rw [← Matrix.map_mul, h.mul_inv, Matrix.map_one φ (map_zero _) (map_one _)]
  have h₂ : G'.map φ * G.map φ = 1 := by
    rw [← Matrix.map_mul, h.inv_mul, Matrix.map_one φ (map_zero _) (map_one _)]
  let b : Basis (Σ r, Fin (μ r)) (T.residueField t) (Fin n → T.residueField t) :=
    .ofEquivFun (Matrix.toLin'OfInv h₁ h₂)
  have hb : ⇑b = fun j a => φ (G a j) := by
    ext j a
    rw [Basis.coe_ofEquivFun]
    simp [Matrix.toLin'OfInv]
  refine ⟨b, fun v j => ?_, fun r => ?_⟩
  · simp [b, Matrix.toLin'OfInv, φ]
  · refine congrArg (fun W : Submodule _ _ => finrank _ W)
      ((span_comp_image_sup (T.residue t).hom _ _).trans (congrArg₂ _ ?_ ?_))
    · rw [h.step]
      refine (flagStep_comp (T.residue t).hom level _ r).trans ?_
      rw [hb]
      rfl
    · refine (span_comp_image_span (T.residue t).hom _).trans ?_
      rw [← Set.range_comp]
      rfl

/-- At every point some members of an adapted basis are a basis modulo the image of a matrix,
compatible with the flag. -/
theorem BundleFlag.exists_finset_joinRank (V : BundleFlag n μ T) (X : Matrix (Fin n) N Γ(T, ⊤))
    (t : T) : ∃ P : Finset (Σ r, Fin (μ r)), ∀ r,
      V.joinRank X r t + (P.filter (level · < r)).card = n := by
  obtain ⟨U, htU, G, G', h⟩ := V.exists_isAdapted t
  let s : U.toScheme := ⟨t, htU⟩
  obtain ⟨b, -, hb⟩ := h.exists_basis_residueField (X.map U.ι.appTop) s
  obtain ⟨P, -, hP⟩ := exists_finset_finrank_sup b (Submodule.span _
    (Set.range ((X.map U.ι.appTop).map (U.toScheme.evaluation ⊤ s trivial)).col)) level
  refine ⟨P, fun r => ?_⟩
  have := hP r
  rw [← hb, joinRank_pullback, ← finrank_eq_card_basis b, finrank_fin_fun] at this
  exact this

end ComparisonTheorems.GeometricCanonicalBasis
