import Canon.Lemmas.GeometricCanonicalBasis.Sink.ClosedStratum
import Canon.Lemmas.GeometricCanonicalBasis.Sink.Locus
import Canon.Lemmas.GeometricCanonicalBasis.Sink.PositionDimension
import Canon.Lemmas.GeometricCanonicalBasis.Sink.PositionMatrix

/-!
# The strata at a sink and the rank

A representation has a stable flag that begins with `n` times the sink `i` if and only if the sum of
the images of the arrows into `i` has codimension at least `n`.
-/

universe u

open CategoryTheory AlgebraicGeometry Module

namespace ComparisonTheorems.GeometricCanonicalBasis

/-- A subspace lies in subspaces of every larger dimension. -/
theorem exists_le_finrank_eq {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {G : Submodule K V} {c : ℕ} (hG : finrank K G ≤ c)
    (hc : c ≤ finrank K V) : ∃ F, G ≤ F ∧ finrank K F = c := by
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hc
  induction j generalizing c with
  | zero => exact ⟨⊤, le_top, (finrank_top K V).trans hj⟩
  | succ j ih =>
    obtain ⟨F, hF, hF'⟩ := ih (c := c + 1) (by omega) (by omega) (by omega)
    have hne : G ≠ F := by
      rintro rfl
      omega
    obtain ⟨H, hH, hH'⟩ := exists_hyperplane (lt_of_le_of_ne hF hne)
    exact ⟨H, hH, by omega⟩

variable {I Ω : Type u} {out inn : Ω → I} {k : Type u} [Field k] {m : ℕ} {d : I → ℕ}
  {w : Fin m → I → ℕ} {i : I} {a : Fin m → ℕ} {T T' : Scheme.{u}}

/-- At the sink the first `m` blocks have the sizes `a r`. -/
theorem sinkType_castAdd_self (r : Fin m) : sinkType i a w (Fin.castAdd m r) i = a r := by
  simp [sinkType]

/-- At the other vertices the first `m` blocks are empty. -/
theorem sinkType_castAdd_of_ne (r : Fin m) {j : I} (hj : j ≠ i) :
    sinkType i a w (Fin.castAdd m r) j = 0 := by
  simp [sinkType, hj]

/-- The two blocks with the same number have together the size of the given block. -/
theorem sinkType_add (ha : ∀ r, a r ≤ w r i) (r : Fin m) (j : I) :
    sinkType i a w (Fin.castAdd m r) j + sinkType i a w (Fin.natAdd m r) j = w r j := by
  rcases eq_or_ne j i with rfl | hj
  · simp [sinkType, -Fin.natAdd_eq_addNat, ha]
  · simp [sinkType, -Fin.natAdd_eq_addNat, hj]

/-- The dimension of the image of a representation at a point is compatible with a change of the
base. -/
theorem fibreRank_columnSpan_comp (f : T' ⟶ T) (x : T ⟶ repSpace out inn k d) (j : I) (t : T') :
    fibreRank (columnSpan (sinkMatrix i (f ≫ x) j) t) =
      fibreRank (columnSpan (sinkMatrix i x j) (f t)) := by
  rw [sinkMatrix_comp, columnSpan_map]
  exact fibreRank_span_stalkMap f t _

/-- Over a field the dimension of the image of a matrix at the only point is that of the image of
the matrix. -/
theorem fibreRank_columnSpan_spec {K : Type u} [Field K] {n : ℕ} {N : Type*}
    (X : Matrix (Fin n) N Γ(Spec (.of K), ⊤)) (t : Spec (.of K)) : fibreRank (columnSpan X t) =
      finrank K (Submodule.span K (Set.range (X.map (Scheme.ΓSpecIso (.of K)).hom).col)) := by
  let φ : K →+* (Spec (.of K)).residueField t :=
    ((Spec (.of K)).residue t).hom.comp (fieldToStalk K t)
  refine Eq.trans (congrArg (fun W : Submodule _ _ => finrank _ W) ?_) (finrank_span_comp φ _)
  refine (span_comp_image_span ((Spec (.of K)).residue t).hom _).trans
    (Eq.trans ?_ (span_comp_image_span φ _).symm)
  rw [← Set.range_comp, ← Set.range_comp]
  congr 2
  ext l a
  simp [φ, fieldToStalk]

/-- A representation has a stable flag that begins with `n` times the sink `i` if and only if its
image at `i` has codimension at least `n`. -/
theorem mem_sinkLocus_iff [Finite I] [Finite Ω] (hi : ∀ h, out h ≠ i) {n : ℕ}
    (x : T ⟶ repSpace out inn k d) (t : T) : x t ∈ sinkLocus out inn k d i n ↔
      n + fibreRank (columnSpan (sinkMatrix i x i) t) ≤ d i := by
  have hx := fibreRank_columnSpan_comp (i := i) x (𝟙 _) i t
  rw [Category.comp_id] at hx
  rw [hx]
  generalize x t = e
  classical
  let ν : Fin 2 → I → ℕ := ![Pi.single i n, d - Pi.single i n]
  constructor
  · rintro ⟨y, rfl⟩
    have hM {j : I} (hj : j ≠ i) : (flagPoint (𝟙 (flagScheme out inn k d ν)) j).step y 1 = ⊤ :=
      BundleFlag.step_eq_top _ _ fun s hs => by
        obtain rfl : s = 0 := Fin.ext (Nat.lt_one_iff.1 hs)
        exact Pi.single_eq_of_ne hj _
    have h₁ := (flagPoint (𝟙 (flagScheme out inn k d ν)) i).fibreRank_step y 1
    have h₂ := fibreRank_mono (columnSpan_sinkMatrix_le (x := 𝟙 _ ≫ flagMap out inn k d ν)
      (M := fun j => (flagPoint (𝟙 (flagScheme out inn k d ν)) j).step y 1) (fun h v =>
        isStableFlag_flagPoint (𝟙 (flagScheme out inn k d ν)) y _ h v
          ((hM (hi h)).ge trivial)) (fun j hj => hM hj) i)
    have h₃ := fibreRank_columnSpan_comp (i := i) (flagMap out inn k d ν) (𝟙 _) i y
    rw [Category.comp_id] at h₃
    rw [Category.id_comp, h₃] at h₂
    simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, zero_lt_one, lt_irrefl, if_true,
      if_false, add_zero] at h₁
    have h₄ : ν 0 i = n := by simp [ν]
    change n + fibreRank (columnSpan (sinkMatrix i (𝟙 _) i) (flagMap out inn k d ν y)) ≤ d i
    omega
  · intro h
    let K := (repSpace out inn k d).residueField e
    let p : Spec (.of K) ⟶ repSpace out inn k d := (repSpace out inn k d).fromSpecResidueField e
    let s : Spec (.of K) := (default : PrimeSpectrum K)
    have hs : p s = e := (repSpace out inn k d).fromSpecResidueField_apply e s
    let G (j : I) := Submodule.span K
      (Set.range ((sinkMatrix i p j).map (Scheme.ΓSpecIso (.of K)).hom).col)
    have hG : finrank K (G i) =
        fibreRank (columnSpan (sinkMatrix i (𝟙 (repSpace out inn k d)) i) e) := by
      have := fibreRank_columnSpan_comp (i := i) p (𝟙 _) i s
      rw [Category.comp_id, hs] at this
      exact (fibreRank_columnSpan_spec _ s).symm.trans this
    obtain ⟨H, hGH, hH⟩ := exists_le_finrank_eq (G := G i) (c := d i - n) (by omega)
      (by rw [finrank_fin_fun]; omega)
    let F : ∀ j, Submodule K (Fin (d j) → K) := Function.update (fun _ => ⊤) i H
    have hF : F i = H := Function.update_self ..
    have hF' (j : I) (h : j ≠ i) : F j = ⊤ := Function.update_of_ne h ..
    have key : p s ∈ Set.range (flagMap out inn k d ν) := by
      refine mem_range_flagMap F (fun j => ?_) (fun j => ?_) (fun h v _ => ?_) s
      · rcases eq_or_ne j i with rfl | hj
        · simp [ν]
          omega
        · simp [ν, hj]
      · rcases eq_or_ne j i with rfl | hj
        · rw [hF, hH]
          simp [ν]
        · rw [hF' j hj, finrank_top, finrank_fin_fun]
          simp [ν, hj]
      · suffices h' : G (inn h) ≤ F (inn h) from
          h' (mulVec_mem_span_sinkMatrix (Scheme.ΓSpecIso (.of K)).hom.hom h v)
        rcases eq_or_ne (inn h) i with h' | h'
        · rw [h', hF]
          exact hGH
        · rw [hF' _ h']
          exact le_top
    exact hs ▸ key

/-- The closed strata at a sink decrease. -/
theorem sinkLocus_antitone [Finite I] [Finite Ω] (hi : ∀ h, out h ≠ i) :
    Antitone (sinkLocus out inn k d i) := fun _ _ h e he =>
  (mem_sinkLocus_iff hi (𝟙 _) e).2
    ((Nat.add_le_add_right h _).trans ((mem_sinkLocus_iff hi (𝟙 _) e).1 he))

end ComparisonTheorems.GeometricCanonicalBasis
