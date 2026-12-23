import Canon.Lemmas.GeometricCanonicalBasis.FlagMorphisms
import Canon.Lemmas.GeometricCanonicalBasis.Sink.PositionExists

/-!
# The image of a representation at a sink

For a sink `i` of a graph and a family of representations, the sum of the images of the arrows into
`i`, together with everything at the other vertices, is the image of a matrix of functions.
-/

universe u

open CategoryTheory AlgebraicGeometry Module

namespace ComparisonTheorems.GeometricCanonicalBasis

variable {I Ω : Type u} {out inn : Ω → I} {k : Type u} [Field k] {d : I → ℕ} {T T' : Scheme.{u}}

/-- The columns of the matrices of the arrows into the vertex `j` and, for `j ≠ i`, the unit
vectors. -/
noncomputable def sinkMatrix (i : I) (x : T ⟶ repSpace out inn k d) (j : I) :
    Matrix (Fin (d j)) ((Σ h : {h // inn h = j}, Fin (d (out h))) ⊕ {_b : Fin (d j) // j ≠ i})
      Γ(T, ⊤) :=
  .of fun a => Sum.elim
    (fun p => pointMatrix x p.1 (Fin.cast (congrArg d p.1.2.symm) a) p.2)
    fun b => if a = b.1 then 1 else 0

/-- The matrix is compatible with a change of the base. -/
theorem sinkMatrix_comp (i : I) (f : T' ⟶ T) (x : T ⟶ repSpace out inn k d) (j : I) :
    sinkMatrix i (f ≫ x) j = (sinkMatrix i x j).map f.appTop := by
  ext a (p | b)
  · exact congrFun (congrFun (pointMatrix_comp f x p.1) _) _
  · change (if a = b.1 then 1 else 0) = f.appTop (if a = b.1 then 1 else 0)
    split_ifs <;> simp

variable {i : I} {x : T ⟶ repSpace out inn k d} {t : T}

/-- Over every ring the values of the arrow `h` lie in the span of the columns. -/
theorem mulVec_mem_span_sinkMatrix {R : Type*} [CommRing R] (φ : Γ(T, ⊤) →+* R) (h : Ω)
    (v : Fin (d (out h)) → R) : ((pointMatrix x h).map φ).mulVec v ∈
      Submodule.span R (Set.range ((sinkMatrix i x (inn h)).map φ).col) := by
  have e : ((pointMatrix x h).map φ).mulVec v =
      ∑ b, v b • ((sinkMatrix i x (inn h)).map φ).col (.inl ⟨⟨h, rfl⟩, b⟩) := by
    ext a
    rw [Matrix.mulVec, dotProduct, Finset.sum_apply]
    exact Finset.sum_congr rfl fun b _ => mul_comm _ _
  rw [e]
  exact sum_mem fun b _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)

/-- At a point the values of the arrow `h` lie in the image of the matrix. -/
theorem mulVec_mem_columnSpan_sinkMatrix (h : Ω) (v : Fin (d (out h)) → T.presheaf.stalk t) :
    ((pointMatrix x h).map (T.presheaf.germ ⊤ t trivial)).mulVec v ∈
      columnSpan (sinkMatrix i x (inn h)) t :=
  mulVec_mem_span_sinkMatrix (T.presheaf.germ ⊤ t trivial).hom h v

/-- At the vertices other than `i` the image of the matrix is the whole module. -/
theorem columnSpan_sinkMatrix_of_ne {j : I} (hj : j ≠ i) :
    columnSpan (sinkMatrix i x j) t = ⊤ := by
  rw [eq_top_iff, ← (Pi.basisFun (T.presheaf.stalk t) (Fin (d j))).span_eq, columnSpan]
  refine Submodule.span_mono ?_
  rintro _ ⟨b, rfl⟩
  refine ⟨.inr ⟨b, hj⟩, ?_⟩
  ext a
  simp [sinkMatrix, Pi.single_apply, apply_ite]

/-- Submodules contain the images of the matrices if they contain the values of all arrows and are
the whole modules at the vertices other than `i`. -/
theorem columnSpan_sinkMatrix_le {M : ∀ j, Submodule (T.presheaf.stalk t) (Fin (d j) → _)}
    (h₁ : ∀ h v, ((pointMatrix x h).map (T.presheaf.germ ⊤ t trivial)).mulVec v ∈ M (inn h))
    (h₂ : ∀ j ≠ i, M j = ⊤) (j : I) : columnSpan (sinkMatrix i x j) t ≤ M j := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨⟨⟨h, rfl⟩, b⟩ | ⟨b, hb⟩, rfl⟩
  · have := h₁ h (Pi.single b 1)
    rw [Matrix.mulVec_single_one] at this
    exact this
  · rw [h₂ j hb]
    trivial

end ComparisonTheorems.GeometricCanonicalBasis
