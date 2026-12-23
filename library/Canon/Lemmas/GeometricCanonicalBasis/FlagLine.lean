import Canon.Lemmas.GeometricCanonicalBasis.FlagMorphisms
import Canon.Lemmas.GeometricCanonicalBasis.FlagProper
import Canon.Lemmas.GeometricCanonicalBasis.ProjectiveLinePoints
import Canon.Lemmas.GeometricCanonicalBasis.FlagCoarsening

/-!
# Lines in a plane

The scheme of the flags with two quotients of rank one is a projective line.
-/

universe u

open CategoryTheory Opposite AlgebraicGeometry Limits

namespace ComparisonTheorems.GeometricCanonicalBasis

section Algebra

variable {R : Type*} [CommRing R] {κ : Type*} {p q : κ}

/-- Two vectors with a coordinate one each span the same line if and only if their other coordinates
are inverse to each other. -/
theorem span_singleton_eq_iff (hpq : p ≠ q) (h : ∀ x, x = p ∨ x = q) {v w : κ → R}
    (hv : v q = 1) (hw : w p = 1) :
    Submodule.span R {v} = Submodule.span R {w} ↔ v p * w q = 1 := by
  constructor
  · intro h
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (h.le (Submodule.mem_span_singleton_self v))
    have h₁ := congrFun hc p
    have h₂ := congrFun hc q
    simp only [Pi.smul_apply, smul_eq_mul, hw, mul_one, hv] at h₁ h₂
    rw [← h₁, h₂]
  · intro hvw
    have e₁ : v = v p • w := funext fun x => by
      obtain rfl | rfl := h x
      · simp [hw]
      · simp [hv, hvw]
    have e₂ : w = w q • v := funext fun x => by
      obtain rfl | rfl := h x
      · simp [hw, mul_comm, hvw]
      · simp [hv]
    refine le_antisymm ((Submodule.span_singleton_le_iff_mem _ _).2 ?_)
      ((Submodule.span_singleton_le_iff_mem _ _).2 ?_)
    · exact Submodule.mem_span_singleton.2 ⟨_, e₁.symm⟩
    · exact Submodule.mem_span_singleton.2 ⟨_, e₂.symm⟩

end Algebra

variable {I Ω : Type u} [Finite I] {out inn : Ω → I} {k : Type u} [Field k] {m : ℕ} {d : I → ℕ}
  {ν : Fin m → I → ℕ}

/-- The open charts of the variety of representations with a stable flag. -/
theorem exists_flagCharts : ∃ φ : (∀ i, (Σ r, Fin (ν r i)) ≃ Fin (d i)) →
    (𝔸(ChartIndex out inn ν; Spec (.of k)) ⟶ flagScheme out inn k d ν),
      (∀ σ, IsOpenImmersion (φ σ) ∧
        φ σ ≫ flagMap out inn k d ν ≫ (repSpace out inn k d ↘ Spec (.of k)) =
          (𝔸(ChartIndex out inn ν; Spec (.of k)) ↘ Spec (.of k)) ∧
        IsChartPoint σ (AffineSpace.coord _) (φ σ ≫ flagMap out inn k d ν) (flagPoint (φ σ))) ∧
      ∀ x : flagScheme out inn k d ν, ∃ σ, x ∈ Set.range (φ σ) := by
  obtain ⟨ξ, hξ, cover⟩ := exists_isOpenChart (out := out) (inn := inn) (k := k) (d := d) (ν := ν)
  let E := flagFamilyRepresentableBy out inn k d ν
  have hφ (σ) : E.homEquiv (E.homEquiv.symm (ξ σ)) = ξ σ := Equiv.apply_symm_apply _ _
  refine ⟨fun σ => E.homEquiv.symm (ξ σ), fun σ => ⟨(hξ σ).1.isOpenImmersion E, ?_, ?_⟩,
    fun x => ?_⟩
  · rw [← Category.assoc, comp_flagMap, hφ, (hξ σ).2.2]
  · have := (hξ σ).2.1
    rw [← hφ] at this
    rwa [comp_flagMap]
  · obtain ⟨σ, U, hx, b, hb⟩ := cover _ (E.homEquiv (𝟙 _)) x
    have : b ≫ E.homEquiv.symm (ξ σ) = U.ι := E.homEquiv.injective (by
      rw [E.homEquiv_comp, hφ, hb, ← E.homEquiv_comp, Category.comp_id])
    exact ⟨σ, b ⟨x, hx⟩, congrArg (fun f : U.toScheme ⟶ _ => f ⟨x, hx⟩) this⟩

omit [Finite I] in
/-- If every arrow has a zero space at one of its ends, the space of representations is a point. -/
theorem isIso_repSpace_over (h : ∀ a, d (inn a) = 0 ∨ d (out a) = 0) :
    IsIso (repSpace out inn k d ↘ Spec (.of k)) :=
  ⟨AffineSpace.homOfVector (𝟙 _) 0, AffineSpace.hom_ext (by
    rw [Category.assoc, AffineSpace.homOfVector_over, Category.comp_id, Category.id_comp])
    fun x => (h x.1).elim (fun h => (h ▸ x.2.1).elim0) fun h => (h ▸ x.2.2).elim0,
    AffineSpace.homOfVector_over _ _⟩

section Line

variable [IsEmpty Ω] {e : I → ℕ} {i : I}

/-- The scheme of the flags with two quotients of rank one at the vertex `i` is a projective
line. -/
theorem nonempty_projectiveLine_flagMap (he : e i = 1) (he' : ∀ j, j ≠ i → e j = 0) :
    Nonempty (ProjectiveLine (flagMap out inn k (e + e) ![e, e])) := by
  classical
  let J (j : I) := Σ r : Fin 2, Fin (![e, e] r j)
  let q₀ : J i := ⟨0, ⟨0, he.ge⟩⟩
  let q₁ : J i := ⟨1, ⟨0, he.ge⟩⟩
  have hq : q₀ ≠ q₁ := fun h => absurd (congrArg Sigma.fst h) Fin.zero_ne_one
  have hJ (q : J i) : q = q₀ ∨ q = q₁ := by
    obtain ⟨r, x⟩ := q
    fin_cases r
    · exact .inl (Sigma.ext rfl (heq_of_eq (Fin.ext (Nat.lt_one_iff.1 (x.2.trans_eq he)))))
    · exact .inr (Sigma.ext rfl (heq_of_eq (Fin.ext (Nat.lt_one_iff.1 (x.2.trans_eq he)))))
  have hJ' (j : I) (hj : j ≠ i) : IsEmpty (J j) := ⟨fun ⟨r, x⟩ => by
    fin_cases r
    · exact absurd (x.2.trans_eq (he' j hj)) (Nat.not_lt_zero _)
    · exact absurd (x.2.trans_eq (he' j hj)) (Nat.not_lt_zero _)⟩
  have σ (j : I) : J j ≃ Fin ((e + e) j) := Fintype.equivOfCardEq (by simp [J])
  let σ' : ∀ j : I, J j ≃ Fin ((e + e) j) :=
    Function.update σ i ((Equiv.swap q₀ q₁).trans (σ i))
  have hσ' : σ' i = (Equiv.swap q₀ q₁).trans (σ i) := Function.update_self ..
  have agree (α β : J i ≃ Fin ((e + e) i)) (h : α q₀ = β q₀) : α = β := Equiv.ext fun q => by
    obtain rfl | rfl := hJ q
    · exact h
    · obtain h' | h' := hJ (β.symm (α q₁))
      · exact absurd (α.injective (h.trans ((congrArg β h').symm.trans (β.apply_symm_apply _)))) hq
      · exact (β.apply_symm_apply _).symm.trans (congrArg β h')
  have hσ (τ : ∀ j : I, J j ≃ Fin ((e + e) j)) : τ = σ ∨ τ = σ' := by
    have key (β : ∀ j : I, J j ≃ Fin ((e + e) j)) (h : τ i q₀ = β i q₀) : τ = β := by
      funext j
      by_cases hj : j = i
      · subst hj
        exact agree _ _ h
      · exact Equiv.ext fun q => (hJ' j hj).elim q
    obtain h | h := hJ ((σ i).symm (τ i q₀))
    · exact .inl (key σ ((σ i).symm_apply_eq.1 h))
    · refine .inr (key σ' (((σ i).symm_apply_eq.1 h).trans ?_))
      rw [hσ', Equiv.trans_apply, Equiv.swap_apply_left]
  obtain ⟨φ, hφ, cover⟩ := exists_flagCharts (out := out) (inn := inn) (k := k) (d := e + e)
    (ν := ![e, e])
  -- the index of the only coordinate
  let c₀ : ChartIndex out inn ![e, e] := .inl ⟨i, (q₀, q₁), Nat.zero_lt_one⟩
  have hc (c : ChartIndex out inn ![e, e]) : c = c₀ := by
    obtain ⟨j, ⟨p, q⟩, hpq⟩ | ⟨a, -⟩ := c
    · by_cases hj : j = i
      · subst hj
        obtain rfl | rfl := hJ p
        · obtain rfl | rfl := hJ q
          · exact absurd hpq (lt_irrefl _)
          · rfl
        · obtain rfl | rfl := hJ q
          · exact absurd hpq (Nat.not_lt_zero _)
          · exact absurd hpq (lt_irrefl _)
      · exact ((hJ' j hj).false p).elim
    · exact (IsEmpty.false a).elim
  let S := repSpace out inn k (e + e)
  let s : S ⟶ Spec (.of k) := S ↘ Spec (.of k)
  have hs : IsIso s := isIso_repSpace_over isEmptyElim
  let A := 𝔸(ChartIndex out inn ![e, e]; Spec (.of k))
  let u : 𝔸(PUnit.{u + 1}; S) ⟶ A := AffineSpace.homOfVector ((𝔸(PUnit.{u + 1}; S) ↘ S) ≫ s)
    fun _ => AffineSpace.coord S PUnit.unit
  have hu {T : Scheme.{u}} (t : T ⟶ S) (a : Γ(T, ⊤)) :
      affinePoint t a ≫ u = AffineSpace.homOfVector (t ≫ s) fun _ => a := by
    rw [AffineSpace.comp_homOfVector, ← Category.assoc, AffineSpace.homOfVector_over]
    exact congrArg _ (funext fun _ => affinePoint_appTop t a)
  have hu' : IsIso u := by
    refine ⟨affinePoint ((A ↘ Spec (.of k)) ≫ inv s) (AffineSpace.coord _ c₀), ?_, ?_⟩
    · rw [comp_affinePoint, ← affinePoint_coord, ← Category.assoc, AffineSpace.homOfVector_over,
        Category.assoc, IsIso.hom_inv_id, Category.comp_id, AffineSpace.homOfVector_appTop_coord]
    · rw [hu, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
      refine AffineSpace.hom_ext (by rw [AffineSpace.homOfVector_over, Category.id_comp])
        fun c => ?_
      rw [AffineSpace.homOfVector_appTop_coord, hc c, Scheme.Hom.id_appTop]
      rfl
  have hpt (τ : ∀ j : I, J j ≃ Fin ((e + e) j)) {T : Scheme.{u}} (t : T ⟶ S) (a : Γ(T, ⊤)) :
      IsChartPoint τ (fun _ => a) ((affinePoint t a ≫ u ≫ φ τ) ≫ flagMap out inn k _ _)
        (flagPoint (affinePoint t a ≫ u ≫ φ τ)) := by
    have := (hφ τ).2.2.pullback (affinePoint t a ≫ u)
    simp only [← flagPoint_comp] at this
    convert this using 1
    · ext c
      exact ((congrArg (fun f : T ⟶ A => f.appTop (AffineSpace.coord _ c)) (hu t a)).trans
        (AffineSpace.homOfVector_appTop_coord (t ≫ s) (fun _ => a) c)).symm
    · simp only [Category.assoc]
    · simp only [Category.assoc]
  have hcomp (τ : ∀ j : I, J j ≃ Fin ((e + e) j)) :
      (u ≫ φ τ) ≫ flagMap out inn k (e + e) ![e, e] = 𝔸(PUnit.{u + 1}; S) ↘ S := by
    rw [← cancel_mono s, Category.assoc, Category.assoc]
    exact (congrArg (u ≫ ·) (hφ τ).2.1).trans (AffineSpace.homOfVector_over _ _)
  -- the line at the vertex `i`
  have hsub (τ : ∀ j : I, J j ≃ Fin ((e + e) j)) {T : Scheme.{u}} (t : T ⟶ S) (a : Γ(T, ⊤))
      (s : T) : ∃ v : Fin ((e + e) i) → T.presheaf.stalk s,
        v (τ i q₀) = T.presheaf.germ ⊤ s trivial a ∧ v (τ i q₁) = 1 ∧
        (flagPoint (affinePoint t a ≫ u ≫ φ τ) i).sub s 1 = Submodule.span _ {v} := by
    refine ⟨chartVector (τ i) ((flagMatrix (out := out) (inn := inn) (ν := ![e, e])
      (fun _ => a) i).map (T.presheaf.germ ⊤ s trivial)) q₁, ?_, ?_, ?_⟩
    · simp [chartVector, flagMatrix, level, q₀, q₁]
    · simp [chartVector, flagMatrix, level, q₁]
    · rw [(hpt τ t a).sub i s 1, flagStep]
      congr 1
      rw [← Set.image_singleton]
      congr 1
      ext q
      obtain rfl | rfl := hJ q
      · exact iff_of_false (Nat.not_succ_le_zero 0) hq
      · exact iff_of_true (le_refl 1) rfl
  have heq {T : Scheme.{u}} (t : T ⟶ S) (a b : Γ(T, ⊤)) :
      affinePoint t a ≫ u ≫ φ σ = affinePoint t b ≫ u ≫ φ σ' ↔ a * b = 1 := by
    have key (s : T) : (flagPoint (affinePoint t a ≫ u ≫ φ σ) i).sub s 1 =
        (flagPoint (affinePoint t b ≫ u ≫ φ σ') i).sub s 1 ↔
          T.presheaf.germ ⊤ s trivial (a * b) = T.presheaf.germ ⊤ s trivial 1 := by
      obtain ⟨v, hv₀, hv₁, hv⟩ := hsub σ t a s
      obtain ⟨w, hw₀, hw₁, hw⟩ := hsub σ' t b s
      rw [hσ', Equiv.trans_apply, Equiv.swap_apply_left] at hw₀
      rw [hσ', Equiv.trans_apply, Equiv.swap_apply_right] at hw₁
      rw [hv, hw, span_singleton_eq_iff (fun h => hq ((σ i).injective h)) (fun x => ?_) hv₁ hw₁,
        hv₀, hw₀, map_mul, map_one]
      simpa only [← Equiv.symm_apply_eq] using hJ ((σ i).symm x)
    refine ⟨fun h => section_ext fun s => (key s).1 (by rw [h]), fun h => ?_⟩
    refine hom_flagScheme_ext ?_ fun j => BundleFlag.ext_two_step fun s => ?_
    · have comp (τ) (c : Γ(T, ⊤)) :
          (affinePoint t c ≫ u ≫ φ τ) ≫ flagMap out inn k (e + e) ![e, e] = t := by
        rw [Category.assoc, hcomp, AffineSpace.homOfVector_over]
      exact (comp σ a).trans (comp σ' b).symm
    · by_cases hj : j = i
      · subst hj
        exact (key s).2 (by rw [h])
      · have := hJ' j hj
        rw [(hpt σ t a).sub j s 1, (hpt σ' t b).sub j s 1, flagStep, flagStep,
          Set.eq_empty_of_isEmpty {q : J j | _}, Set.image_empty, Set.image_empty]
  refine ⟨{ z := u ≫ φ σ
            w := u ≫ φ σ'
            isOpenImmersion_z := ?_
            isOpenImmersion_w := ?_
            z_comp := hcomp σ
            w_comp := hcomp σ'
            range_union := ?_
            eq_iff := heq }⟩
  · have := (hφ σ).1
    infer_instance
  · have := (hφ σ').1
    infer_instance
  · refine Set.eq_univ_of_forall fun x => ?_
    obtain ⟨τ, hτ⟩ := cover x
    have hu'' : Function.Surjective u := u.surjective
    rw [← hu''.range_comp] at hτ
    obtain rfl | rfl := hσ τ
    · exact .inl hτ
    · exact .inr hτ

end Line

end ComparisonTheorems.GeometricCanonicalBasis
