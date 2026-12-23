import Canon.Lemmas.GeometricCanonicalBasis.PairPaving

/-!
# Pairs of stable flags with a common step

The pairs of stable flags of which one given step is the same form a closed subscheme of the scheme
of all pairs. It is a union of cells, so it is paved by affine spaces (`exists_stepPaving`).
-/

universe u

open CategoryTheory Opposite AlgebraicGeometry Limits Matrix

namespace ComparisonTheorems.GeometricCanonicalBasis

section Cell

variable {J κ R : Type*} [Fintype J] [DecidableEq J] [LinearOrder κ] [Finite κ] [CommRing R]
  {ρ : J → ℕ} {σ : J ≃ κ} {u : Matrix J J R} {w : κ → ℕ} {r r' : ℕ}

/-- The steps of the flag of the unit vectors. -/
theorem mem_flagStep_single (w : κ → ℕ) (r : ℕ) (v : κ → R) :
    v ∈ flagStep w (fun b => Pi.single b 1) r ↔ ∀ b, w b < r → v b = 0 := by
  have := Fintype.ofFinite κ
  constructor
  · intro hv b hb
    obtain ⟨x, rfl⟩ := (mem_flagStep_iff ..).1 hv
    rw [Finset.sum_apply]
    refine Finset.sum_eq_zero fun c _ => ?_
    have : b ≠ c := fun h => (h ▸ hb).not_ge c.2
    simp [this]
  · intro hv
    rw [← Finset.univ_sum_single v]
    refine Submodule.sum_mem _ fun b _ => ?_
    by_cases hb : w b < r
    · rw [hv b hb, Pi.single_zero]
      exact zero_mem _
    · have := Submodule.smul_mem _ (v b) (mem_flagStep w (fun b => (Pi.single b 1 : κ → R))
        (not_lt.1 hb))
      simpa [← Pi.single_smul] using this

/-- A step of a flag in a cell is a step of the flag of the unit vectors if and only if the places
of the two are the same. -/
theorem IsCellMatrix.flagStep_eq_iff [Nontrivial R] (hu : IsCellMatrix ρ σ u) (hw : Monotone w) :
    flagStep ρ (chartVector σ u) r = flagStep w (fun b => Pi.single b 1) r' ↔
      ∀ j, r ≤ ρ j ↔ r' ≤ w (σ j) := by
  constructor
  · intro h j
    constructor
    · intro hj
      by_contra hlt
      have := (mem_flagStep_single w r' _).1 (h.le (mem_flagStep ρ _ hj)) _ (not_le.1 hlt)
      rw [chartVector, σ.symm_apply_apply, hu _ _ fun h => lt_irrefl _ h.1, Matrix.one_apply_eq]
        at this
      exact one_ne_zero this
    · intro hj
      by_contra hlt
      obtain ⟨x, hx⟩ := (mem_flagStep_iff ..).1 (h.ge (mem_flagStep w _ hj))
      have hx0 : x = 0 := by
        refine Matrix.mulVec_injective_of_isUnit (hu.isBlockUnipotent.isUnit_minor σ r) ?_
        ext i
        have hi := congrFun hx (σ i)
        have hij : (i : J) ≠ j := fun h => hlt (h ▸ i.2)
        rw [Pi.single_eq_of_ne (σ.injective.ne hij)] at hi
        simpa [Matrix.mulVec, dotProduct, mul_comm] using hi
      have := congrFun hx (σ j)
      simp [hx0] at this
  · intro h
    have h₁ : flagStep ρ (chartVector σ 1) r =
        flagStep w (fun b => (Pi.single b 1 : κ → R)) r' := by
      have hσ (j : J) : chartVector σ (1 : Matrix J J R) j = Pi.single (σ j) 1 := by
        ext b
        simp [chartVector, Matrix.one_apply, Pi.single_apply, σ.symm_apply_eq]
      rw [flagStep, flagStep]
      congr 1
      ext v
      constructor
      · rintro ⟨j, hj, rfl⟩
        exact ⟨σ j, (h j).1 hj, (hσ j).symm⟩
      · rintro ⟨b, hb, rfl⟩
        exact ⟨σ.symm b, (h _).2 (by simpa using hb), by simp [hσ]⟩
    rw [← h₁]
    refine ((isUnit_minor_of_flagStep_le ?_ (hu.isBlockUnipotent.isUnit_minor σ r)).2).symm
    rw [h₁]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨j, hj, rfl⟩
    refine (mem_flagStep_single ..).2 fun b hb => ?_
    have hlt := hw.reflect_lt (hb.trans_le ((h j).1 hj))
    rw [chartVector, hu _ _ fun h => ?_, Matrix.one_apply_ne fun h => ?_]
    · exact hlt.ne (σ.symm_apply_eq.1 h)
    · exact hlt.not_gt (by simpa using h.2)

end Cell

section Pair

variable {I Ω : Type u} {out inn : Ω → I} {k : Type u} [Field k] {m m' : ℕ} {d : I → ℕ}
  {ν : Fin m → I → ℕ} {ν' : Fin m' → I → ℕ} {T : Scheme.{u}}
  {e σ' : ∀ i, (Σ r, Fin (ν' r i)) ≃ Fin (d i)} {σ : ∀ i, (Σ r, Fin (ν r i)) ≃ Fin (d i)}
  {c' : ChartIndex out inn ν' → Γ(T, ⊤)} {c : ChartIndex out inn ν → Γ(T, ⊤)}
  {x : T ⟶ repSpace out inn k d} {V' : ∀ i, BundleFlag (d i) (fun r => ν' r i) T}
  {V : ∀ i, BundleFlag (d i) (fun r => ν r i) T}

/-- An adapted basis takes the flag of the unit vectors to the given flag. -/
theorem IsChartPoint.sub_eq_map (h : IsChartPoint σ' c' x V')
    (e : ∀ i, (Σ r, Fin (ν' r i)) ≃ Fin (d i)) (i : I) (t : T) (r : Fin (m' + 1)) :
    (V' i).sub t r = (flagStep (fun b => level ((e i).symm b)) (fun b => Pi.single b 1) r).map
      (stalkLin (coordFrame σ' e c' i).1 t) := by
  have hb (b : Fin (d i)) : stalkLin (coordFrame σ' e c' i).1 t (Pi.single b 1) =
      chartVector (σ' i) ((flagMatrix c' i).map (T.presheaf.germ ⊤ t trivial)) ((e i).symm b) := by
    ext a
    simp [stalkLin, coordFrame, chartMatrix, chartVector]
  rw [h.sub, flagStep, flagStep, Submodule.map_span, Set.image_image]
  congr 1
  ext v
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact ⟨e i j, by simpa using hj, by simp [hb]⟩
  · rintro ⟨b, hb', rfl⟩
    exact ⟨(e i).symm b, hb', (hb b).symm⟩

/-- In a cell of pairs of flags a step of the first flag agrees with one of the second flag if and
only if the places of the two are the same. -/
theorem IsPairPoint.sub_eq_iff (h : IsPairPoint e σ' σ c' c x V' V) {i : I}
    (he : Monotone fun b => level ((e i).symm b)) (hc : IsCellMatrix level (σ i) (flagMatrix c i))
    (t : T) (r : Fin (m + 1)) (r' : Fin (m' + 1)) : (V i).sub t r = (V' i).sub t r' ↔
      ∀ j, (r : ℕ) ≤ level j ↔ (r' : ℕ) ≤ level ((e i).symm (σ i j)) := by
  rw [← (hc.map (T.presheaf.germ ⊤ t trivial).hom).flagStep_eq_iff he, h.snd.sub_eq_map e]
  have hV : (V i).sub t r = (flagStep level (chartVector (σ i)
      ((flagMatrix c i).map (T.presheaf.germ ⊤ t trivial))) r).map
        (stalkLin (coordFrame σ' e c' i).1 t) := by
    rw [← h.fst.sub i t r]
    have := (V i).act_mul (coordFrame σ' e c' i) (coordFrame σ' e c' i)⁻¹
    rw [mul_inv_cancel, BundleFlag.act_one] at this
    exact congrArg (fun W => W.sub t r) this
  rw [hV]
  refine (Submodule.map_injective_of_injective ?_).eq_iff
  refine Function.LeftInverse.injective (g := stalkLin (coordFrame σ' e c' i)⁻¹.1 t) fun v => ?_
  rw [← LinearMap.comp_apply, ← stalkLin_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one,
    stalkLin_one, LinearMap.id_apply]

end Pair

/-- The places of a pair of flags where the step `r` of the flag of type `ν` and the step `r'` of the
flag of type `ν'` agree (`IsPairPoint.sub_eq_iff`). -/
def HasCommonStep {I : Type u} {m m' : ℕ} {d : I → ℕ} {ν : Fin m → I → ℕ} {ν' : Fin m' → I → ℕ}
    (e : ∀ i, (Σ r, Fin (ν' r i)) ≃ Fin (d i)) (r r' : ℕ)
    (p : FlagPlacement d ν' × FlagPlacement d ν) : Prop :=
  ∀ i j, r ≤ level j ↔ r' ≤ level ((e i).symm (p.2.equiv i j))

section Paving

variable {I Ω : Type u} [Finite I] {out inn : Ω → I} {k : Type u} [Field k] {m m' : ℕ} {d : I → ℕ}
  {ν : Fin m → I → ℕ} {ν' : Fin m' → I → ℕ} {Y Z : Scheme.{u}} {q : flagScheme out inn k d ν ⟶ Y}
  {q' : flagScheme out inn k d ν' ⟶ Y} {a : Z ⟶ flagScheme out inn k d ν}
  {a' : Z ⟶ flagScheme out inn k d ν'}

/-- **The scheme of pairs of stable flags with a common step is paved by affine spaces.** The cells
are those of the scheme of all pairs where the places of the two steps are the same. -/
theorem exists_stepPaving (hZ : IsPullback a a' q q') {r r' : ℕ} {hr : r < m + 1}
    {hr' : r' < m' + 1} (hq : ∀ ⦃T : Scheme.{u}⦄ (f : T ⟶ flagScheme out inn k d ν)
      (f' : T ⟶ flagScheme out inn k d ν'), f ≫ q = f' ≫ q' ↔
        f ≫ flagMap out inn k d ν = f' ≫ flagMap out inn k d ν' ∧
          ∀ i t, (flagPoint f i).sub t ⟨r, hr⟩ = (flagPoint f' i).sub t ⟨r', hr'⟩)
    {e : ∀ i, (Σ r, Fin (ν' r i)) ≃ Fin (d i)} (he : ∀ i, Monotone fun b => level ((e i).symm b)) :
    ∃ ψ : ∀ p : {p : FlagPlacement d ν' × FlagPlacement d ν // HasCommonStep e r r' p},
        𝔸(CellIndex out inn e p.1.1.equiv p.1.2.equiv; Spec (.of k)) ⟶ Z, IsPaving ψ ∧
      ∀ p, ((ψ p ≫ a') ≫ flagMap out inn k d ν') ≫ (repSpace out inn k d ↘ Spec (.of k)) =
          (𝔸(CellIndex out inn e p.1.1.equiv p.1.2.equiv; Spec (.of k)) ↘ Spec (.of k)) ∧
        HasCoord a a' e p.1.1.equiv p.1.2.equiv (ψ p) (cellCoord' (AffineSpace.coord _))
          (cellCoord (AffineSpace.coord _)) := by
  obtain ⟨ψ, hψ, h⟩ := exists_pairPaving
    (IsPullback.of_hasPullback (flagMap out inn k d ν) (flagMap out inn k d ν')) he
  let j : Z ⟶ pullback (flagMap out inn k d ν) (flagMap out inn k d ν') :=
    pullback.lift a a' ((hq a a').1 hZ.w).1
  have hj₁ : j ≫ pullback.fst _ _ = a := pullback.lift_fst _ _ _
  have hj₂ : j ≫ pullback.snd _ _ = a' := pullback.lift_snd _ _ _
  have : Mono j := ⟨fun f g h => by
    refine hZ.hom_ext ?_ ?_
    · rw [← hj₁, ← Category.assoc, h, Category.assoc]
    · rw [← hj₂, ← Category.assoc, h, Category.assoc]⟩
  have hS (p) (hp : HasCommonStep e r r' p) : ∃ g, g ≫ j = ψ p := by
    refine ⟨hZ.lift (ψ p ≫ pullback.fst _ _) (ψ p ≫ pullback.snd _ _)
      ((hq _ _).2 ⟨?_, fun i t => ?_⟩), pullback.hom_ext ?_ ?_⟩
    · rw [Category.assoc, pullback.condition, Category.assoc]
    · exact ((h p).2.sub_eq_iff (he i) (isCellMatrix_cellCoord _ i) t ⟨r, hr⟩
        ⟨r', hr'⟩).2 (hp i)
    · rw [Category.assoc, hj₁, hZ.lift_fst]
    · rw [Category.assoc, hj₂, hZ.lift_snd]
  have hS' (p) (z : Z) (hz : j z ∈ Set.range (ψ p)) : HasCommonStep e r r' p := by
    obtain ⟨y, hy⟩ := hz
    obtain ⟨t, -, -⟩ := Scheme.Pullback.exists_preimage_pullback z y hy.symm
    have hp := (h p).2.comp (pullback.snd j (ψ p))
    rw [← pullback.condition, HasCoord] at hp
    simp only [Category.assoc, hj₁, hj₂] at hp
    refine fun i => (hp.sub_eq_iff (he i) ?_ t ⟨r, hr⟩ ⟨r', hr'⟩).1 (((hq _ _).1 ?_).2 i t)
    · exact (congrArg (IsCellMatrix level _) (flagMatrix_comp _ _ i)).mpr
        ((isCellMatrix_cellCoord _ i).map (pullback.snd j (ψ p)).appTop.hom)
    · rw [Category.assoc, hZ.w, Category.assoc]
  obtain ⟨ψ', hψ', h'⟩ := hψ.exists_of_mono j hS hS'
  refine ⟨ψ', h', fun p => ?_⟩
  have := h p
  rw [← hψ'] at this
  simpa only [HasCoord, Category.assoc, hj₁, hj₂] using this

end Paving

end ComparisonTheorems.GeometricCanonicalBasis
