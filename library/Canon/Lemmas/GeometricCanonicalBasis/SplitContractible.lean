import Canon.Lemmas.GeometricCanonicalBasis.FlagForget
import Canon.Lemmas.GeometricCanonicalBasis.IsContractible
import Canon.Lemmas.GeometricCanonicalBasis.SplitSummands

/-!
# Decompositions of a flag are contractible

The scheme of the representations with a decomposition into lines, such that every line is taken to
the sum of itself and the later ones, maps to the scheme of stable flags. Locally on the target this
morphism is contractible: in adapted bases a decomposition can be deformed into the one by blocks.
-/

universe u

open CategoryTheory AlgebraicGeometry

namespace ComparisonTheorems.GeometricCanonicalBasis

/-- A block triangular matrix maps each summand of a splitting into the sum of the summands from the
same number on. -/
theorem SplitsBlocks.stable {R J J' : Type*} [CommRing R] [Fintype J] [DecidableEq J] [Fintype J']
    [DecidableEq J'] {m : ℕ} {ρ : J → ℕ} {ρ' : J' → ℕ} {e : Fin m → Matrix J J R}
    {e' : Fin m → Matrix J' J' R} (h : SplitsBlocks ρ e) (h' : SplitsBlocks ρ' e')
    {X : Matrix J' J R} (hX : ∀ p q, ρ' p < ρ q → X p q = 0) (r : Fin m) :
    (∑ s with r ≤ s, e' s) * X * e r = X * e r := by
  conv_rhs => rw [← Matrix.one_mul X, ← h'.complete.complete,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (r ≤ ·), Matrix.add_mul, Matrix.add_mul]
  rw [left_eq_add, Matrix.sum_mul, Matrix.sum_mul]
  refine Finset.sum_eq_zero fun s hs => ?_
  have hs' : s < r := not_le.1 (Finset.mem_filter.1 hs).2
  ext p q
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun v _ => ?_
  rw [Matrix.mul_apply, Finset.sum_mul]
  refine Finset.sum_eq_zero fun u _ => ?_
  by_cases hu : s < ρ' u
  · rw [h'.eq_zero s p u (.inr hu), zero_mul, zero_mul]
  by_cases hv : ρ v < r
  · rw [h.eq_zero r v q (.inl hv), mul_zero]
  · rw [hX u v (by have : (s : ℕ) < r := hs'; omega), mul_zero, zero_mul]

/-- The degeneration of a matrix with respect to the basis `G`, whose inverse is `G'`. -/
def degenerate {R J K : Type*} [CommRing R] [Fintype J] [Fintype K] (ρ : J → ℕ) (G : Matrix K J R)
    (G' : Matrix J K R) (t : R) (F : Matrix K K R) : Matrix K K R :=
  G * scaleMatrix ρ t (G' * F * G) * G'

/-- Degenerations commute with ring homomorphisms. -/
theorem map_degenerate {R S J K : Type*} [CommRing R] [CommRing S] [Fintype J] [Fintype K]
    (φ : R →+* S) {ρ : J → ℕ} {G : Matrix K J R} {G' : Matrix J K R} {t : R} {F : Matrix K K R} :
    (degenerate ρ G G' t F).map φ = degenerate ρ (G.map φ) (G'.map φ) (φ t) (F.map φ) := by
  rw [degenerate, Matrix.map_mul, Matrix.map_mul, map_scaleMatrix, Matrix.map_mul, Matrix.map_mul,
    degenerate]

variable {I Ω : Type u} [Finite I] {out inn : Ω → I} {k : Type u} [Field k] {N n : ℕ}
  {w : Fin n → I} {ν : Fin (n + 1) → I → ℕ}
  {a : splitScheme out inn k N w (fun _ r s => r ≤ s) ⟶ flagScheme out inn k (fun _ => N) ν}

/-- In adapted bases every decomposition that splits the blocks gives a morphism to the scheme of
the decompositions into lines. -/
theorem exists_comp_eq_of_splitsBlocks (h₀ : ∀ r i, w r ≠ i → ν r.succ i = 0)
    (ha : a ≫ flagMap out inn k (fun _ => N) ν = splitMap out inn k N w _)
    (ha' : ∀ i, (flagPoint a i).IsSplitBy (vertexSummands w (splitLine out inn k N w _) i))
    {T : Scheme.{u}} {y : T ⟶ flagScheme out inn k (fun _ => N) ν}
    {G : ∀ i, Matrix (Fin N) (Σ r, Fin (ν r i)) Γ(T, ⊤)}
    {G' : ∀ i, Matrix (Σ r, Fin (ν r i)) (Fin N) Γ(T, ⊤)}
    (hG : ∀ i, (flagPoint y i).IsAdapted (G i) (G' i))
    {e : ∀ i, Fin (n + 1) → Matrix (Σ r, Fin (ν r i)) (Σ r, Fin (ν r i)) Γ(T, ⊤)}
    (he : ∀ i, SplitsBlocks level (e i)) (hl : ∀ r, IsLine (e (w r) r.succ)) :
    ∃ z : T ⟶ splitScheme out inn k N w fun _ r s => r ≤ s, z ≫ a = y ∧
      ∀ r, (splitLine out inn k N w _ r).map z.appTop = G (w r) * e (w r) r.succ * G' (w r) := by
  let F (i : I) (s : Fin (n + 1)) := G i * e i s * G' i
  have hF (i : I) : CompleteOrthogonalIdempotents (F i) :=
    completeOrthogonalIdempotents_conj (he i).complete (hG i).inv_mul (hG i).mul_inv
  have hF₀ (q : Fin n) (i : I) (hq : w q ≠ i) : F i q.succ = 0 := by
    have : e i q.succ = 0 := (he i).eq_zero_of_forall_ne _ fun ⟨r, j⟩ hj => by
      obtain rfl : r = q.succ := Fin.ext hj
      exact (Fin.cast (h₀ q i hq) j).elim0
    simp only [F, this, Matrix.mul_zero, Matrix.zero_mul]
  have hs : IsLineSplitting (N := N) out inn w (fun _ r s => r ≤ s)
      (pointMatrix (y ≫ flagMap out inn k (fun _ => N) ν)) fun q => F (w q) q.succ := by
    refine isSplitting_of_complete hF hF₀ (fun q => (hl q).of_mul_eq ?_) fun b r => ?_
    · rw [Matrix.mul_assoc, (hG _).inv_mul, Matrix.mul_one]
    · have hX := ((hG _).mapsTo_iff (hG _)).1
        (isStableFlag_iff_mapsTo.1 (isStableFlag_flagPoint y) b)
      have := congrArg (G (inn b) * · * G' (out b)) ((he (out b)).stable (he (inn b)) hX r)
      have e₁ : ∑ s with r ≤ s, F (inn b) s =
          G (inn b) * (∑ s with r ≤ s, e (inn b) s) * G' (inn b) := by
        rw [Matrix.mul_sum, Matrix.sum_mul]
      rw [e₁]
      simp only [F, Matrix.mul_assoc] at this ⊢
      rwa [← Matrix.mul_assoc (G _) (G' _), (hG _).mul_inv, Matrix.one_mul] at this
  obtain ⟨z, ⟨hz, hz'⟩, -⟩ := existsUnique_hom_splitScheme hs
  refine ⟨z, hom_flagScheme_ext ?_ fun i => BundleFlag.ext (funext₂ fun t r => ?_), hz'⟩
  · rw [Category.assoc, ha, hz]
  · have h₁ := (ha' i).pullback z t r
    have h₂ := ((hG i).isSplitBy_iff (hF i)).2 (by
      convert he i with s
      simp only [F, Matrix.mul_assoc]
      rw [(hG i).inv_mul, Matrix.mul_one, ← Matrix.mul_assoc, (hG i).inv_mul, Matrix.one_mul]) t r
    rw [← flagPoint_comp] at h₁
    rw [h₁, h₂]
    congr 1
    funext s
    refine congrArg (Matrix.map · _) ((map_vertexSummands z.appTop.hom i s).trans (congrFun
      (vertexSummands_eq (hF i).complete (fun q => hF₀ q i) fun q hq => ?_) s))
    subst hq
    exact hz' q

omit [Finite I] in
/-- Morphisms to the scheme of decompositions into lines are equal when their representations and
their lines are. -/
theorem hom_splitScheme_ext {ρ : Ω → Fin n → Fin n → Prop} {T : Scheme.{u}}
    {z z' : T ⟶ splitScheme out inn k N w ρ}
    (h : z ≫ splitMap out inn k N w ρ = z' ≫ splitMap out inn k N w ρ)
    (h' : ∀ r, (splitLine out inn k N w ρ r).map z.appTop =
      (splitLine out inn k N w ρ r).map z'.appTop) : z = z' := by
  have hs := (isSplitting_splitLine out inn k N w ρ).map z'.appTop.hom
  have e : (fun h => (pointMatrix (splitMap out inn k N w ρ) h).map z'.appTop.hom) =
      pointMatrix (z' ≫ splitMap out inn k N w ρ) := (funext fun a => pointMatrix_comp _ _ a).symm
  exact (existsUnique_hom_splitScheme (e ▸ hs)).unique ⟨h, h'⟩ ⟨rfl, fun _ => rfl⟩

omit [Finite I] in
/-- The projection to a block with one member is a line. -/
theorem isLine_blockProjection {R : Type*} [CommRing R] {r : Fin (n + 1)} {i : I} (h : ν r i = 1) :
    IsLine (blockProjection level r : Matrix (Σ s, Fin (ν s i)) (Σ s, Fin (ν s i)) R) := by
  let c : Σ s, Fin (ν s i) := ⟨r, Fin.cast h.symm 0⟩
  have hc (j : Σ s, Fin (ν s i)) : level j = r ↔ j = c := by
    refine ⟨fun hj => ?_, fun hj => hj ▸ rfl⟩
    obtain ⟨s, j⟩ := j
    obtain rfl : s = r := Fin.ext hj
    exact congrArg (Sigma.mk s) (Fin.ext (by have := j.2; have := (Fin.cast h.symm 0).2; omega))
  have e : (blockProjection level r : Matrix (Σ s, Fin (ν s i)) (Σ s, Fin (ν s i)) R) =
      Matrix.single c c 1 := by
    rw [blockProjection, ← Matrix.diagonal_single]
    congr 1
    ext j
    simp [hc, Pi.single_apply]
  rw [e]
  refine ⟨fun a a' b b' => ?_, Matrix.trace_single_eq_same c 1⟩
  simp only [Matrix.single_apply]
  grind

/-- The scheme of the decompositions into lines is, locally on the scheme of flags, contractible. -/
theorem exists_isContractible_morphismRestrict (h₁ : ∀ r, ν r.succ (w r) = 1)
    (h₀ : ∀ r i, w r ≠ i → ν r.succ i = 0)
    (ha : a ≫ flagMap out inn k (fun _ => N) ν = splitMap out inn k N w _)
    (ha' : ∀ i, (flagPoint a i).IsSplitBy (vertexSummands w (splitLine out inn k N w _) i))
    (p : flagScheme out inn k (fun _ => N) ν) :
    ∃ V : (flagScheme out inn k (fun _ => N) ν).Opens, p ∈ V ∧
      AdicComplex.IsContractible (a ∣_ V) := by
  obtain ⟨V, hp, G, G', hG⟩ := exists_isAdapted (flagPoint (𝟙 _)) p
  simp only [← flagPoint_comp, Category.comp_id] at hG
  have hG' {T : Scheme.{u}} (y : T ⟶ V) (i : I) : (flagPoint (y ≫ V.ι) i).IsAdapted
      ((G i).map y.appTop) ((G' i).map y.appTop) := by
    rw [flagPoint_comp]
    exact (hG i).pullback y
  have hB {T : Scheme.{u}} {y : T ⟶ V} {z : T ⟶ splitScheme out inn k N w _}
      (hz : z ≫ a = y ≫ V.ι) (i : I) : SplitsBlocks level fun s => (G' i).map y.appTop *
        (vertexSummands w (splitLine out inn k N w _) i s).map z.appTop * (G i).map y.appTop := by
    refine ((hG' y i).isSplitBy_iff (((isSplitting_splitLine out inn k N w _).complete i).map
      (z.appTop.hom.mapMatrix (m := Fin N)))).1 ?_
    rw [← hz, flagPoint_comp]
    exact (ha' i).pullback z
  obtain ⟨z₀, hz₀, hz₀'⟩ := exists_comp_eq_of_splitsBlocks h₀ ha ha' hG
    (fun i => splitsBlocks_blockProjection fun j => j.1.2) fun r => isLine_blockProjection (h₁ r)
  let b := a ∣_ V
  let ι := (a ⁻¹ᵁ V).ι
  have hb : ι ≫ a = b ≫ V.ι := (morphismRestrict_ι a V).symm
  let π := 𝔸(PUnit.{u + 1}; a ⁻¹ᵁ V) ↘ (a ⁻¹ᵁ V).toScheme
  have hπ : (π ≫ ι) ≫ a = (π ≫ b) ≫ V.ι := by rw [Category.assoc, hb, Category.assoc]
  obtain ⟨z₁, hz₁, hz₁'⟩ := exists_comp_eq_of_splitsBlocks h₀ ha ha' (hG' (π ≫ b))
    (fun i => (hB hπ i).scale (AffineSpace.coord _ PUnit.unit)) fun r => by
      refine IsLine.scale (IsLine.of_mul_eq ?_ ?_) ((hB hπ (w r)).eq_zero r.succ)
      · rw [vertexSummands_succ]
        exact ((isSplitting_splitLine out inn k N w _).isLine r).map (π ≫ ι).appTop.hom
      · rw [Matrix.mul_assoc, (hG' (π ≫ b) _).mul_inv, Matrix.mul_one]
  have key (t : Γ(a ⁻¹ᵁ V, ⊤)) (r : Fin n) : (splitLine out inn k N w _ r).map
      (AffineSpace.homOfVector (𝟙 _) (fun _ => t) ≫ z₁).appTop = degenerate level
        ((G (w r)).map b.appTop) ((G' (w r)).map b.appTop) t
          ((splitLine out inn k N w _ r).map ι.appTop) := by
    let σ := AffineSpace.homOfVector (n := PUnit.{u + 1}) (𝟙 (a ⁻¹ᵁ V).toScheme) fun _ => t
    have hσ {U : Scheme.{u}} (g : (a ⁻¹ᵁ V).toScheme ⟶ U) {J K : Type} (M : Matrix J K Γ(U, ⊤)) :
        (M.map (π ≫ g).appTop).map σ.appTop.hom = M.map g.appTop := by
      have : σ ≫ π ≫ g = g := by rw [AffineSpace.homOfVector_over_assoc, Category.id_comp]
      conv_rhs => rw [← this]
      rfl
    refine (congrArg (fun M : Matrix _ _ _ => M.map σ.appTop.hom) (hz₁' r)).trans ?_
    refine (map_degenerate σ.appTop.hom).trans ?_
    rw [hσ, hσ, hσ, vertexSummands_succ]
    exact congrArg (degenerate level _ _ · _) (AffineSpace.homOfVector_appTop_coord _ _ _)
  have hext {z : (a ⁻¹ᵁ V).toScheme ⟶ splitScheme out inn k N w _} (t : Γ(a ⁻¹ᵁ V, ⊤))
      (hz : z ≫ a = b ≫ V.ι) (hz' : ∀ r, (splitLine out inn k N w _ r).map z.appTop =
        degenerate level ((G (w r)).map b.appTop) ((G' (w r)).map b.appTop) t
          ((splitLine out inn k N w _ r).map ι.appTop)) :
      AffineSpace.homOfVector (𝟙 _) (fun _ => t) ≫ z₁ = z := by
    refine hom_splitScheme_ext ?_ fun r => (key t r).trans (hz' r).symm
    rw [← ha, Category.assoc, reassoc_of% hz₁, AffineSpace.homOfVector_over_assoc,
      reassoc_of% hz]
    simp
  have sq := isPullback_morphismRestrict a V
  refine ⟨V, hp, sq.lift (𝟙 _) z₀ (by rw [Category.id_comp, hz₀]), sq.lift (π ≫ b) z₁ hz₁.symm,
    sq.lift_fst _ _ _, sq.lift_fst _ _ _, sq.hom_ext ?_ ?_, sq.hom_ext ?_ ?_⟩
  · rw [Category.assoc, sq.lift_fst, AffineSpace.homOfVector_over_assoc]
  · rw [Category.assoc, sq.lift_snd, Category.id_comp]
    refine hext 1 hb fun r => ?_
    simp only [degenerate, scaleMatrix_one, Matrix.mul_assoc]
    rw [(hG' b _).mul_inv, Matrix.mul_one, ← Matrix.mul_assoc, (hG' b _).mul_inv, Matrix.one_mul]
  · rw [Category.assoc, sq.lift_fst, AffineSpace.homOfVector_over_assoc, Category.assoc,
      sq.lift_fst, Category.comp_id, Category.id_comp]
  · rw [Category.assoc, sq.lift_snd, Category.assoc, sq.lift_snd]
    refine hext 0 (by rw [Category.assoc, hz₀]) fun r => ?_
    have h₂ := (hB hb (w r)).scaleMatrix_zero r.succ
    rw [vertexSummands_succ] at h₂
    rw [degenerate, h₂]
    refine (congrArg (fun M : Matrix _ _ _ => M.map b.appTop.hom) (hz₀' r)).trans ?_
    rw [Matrix.map_mul, Matrix.map_mul, map_blockProjection]

open Classical in
/-- The scheme of the representations with a decomposition into lines has the homotopy type of the
scheme of stable flags whose subquotients, after a first one, are these lines. -/
theorem exists_isContractible {d : I → ℕ} (hd : ∑ r, Pi.single (w r) 1 = d) (hN : ∀ i, d i ≤ N) :
    ∃ a : splitScheme out inn k N w (fun _ r s => r ≤ s) ⟶ flagScheme out inn k (fun _ => N)
        (Fin.cons (fun i => N - d i) fun r => Pi.single (w r) 1 : Fin (n + 1) → I → ℕ),
      a ≫ flagMap out inn k _ _ = splitMap out inn k N w _ ∧
        (∀ i, (flagPoint a i).IsSplitBy (vertexSummands w (splitLine out inn k N w _) i)) ∧
          ∀ p, ∃ V : Scheme.Opens _, p ∈ V ∧ AdicComplex.IsContractible (a ∣_ V) := by
  have h₁ (r : Fin n) : (Fin.cons (fun i => N - d i) fun r => Pi.single (w r) 1 :
      Fin (n + 1) → I → ℕ) r.succ (w r) = 1 := by simp
  have h₀ (r : Fin n) (i : I) (h : w r ≠ i) : (Fin.cons (fun i => N - d i) fun r =>
      Pi.single (w r) 1 : Fin (n + 1) → I → ℕ) r.succ i = 0 := by
    simp [Pi.single_eq_of_ne (Ne.symm h)]
  obtain ⟨a, ha, ha'⟩ := exists_hom_flagScheme_of_isSplitting (fun i => by
    rw [Fin.sum_univ_succ]
    have := congrFun hd i
    rw [Finset.sum_apply] at this
    simp only [Fin.cons_zero, Fin.cons_succ, this]
    exact Nat.sub_add_cancel (hN i)) h₁ h₀ (isSplitting_splitLine out inn k N w _)
  exact ⟨a, ha, ha', exists_isContractible_morphismRestrict h₁ h₀ ha ha'⟩

end ComparisonTheorems.GeometricCanonicalBasis
