import Canon.Lemmas.InfinityCat.SmallModel

/-!
# Small fillers in comma categories

If `C` and `D` have small fillers up to homotopy, so has the pullback `F / d` of the fat slice
over a vertex `d` of `D` along `F : C ⟶ D`: a filler is a filler in `C` together with an
extension, in `D`, of a map on the boundary of a prism, and homotopies of the former move the
latter.

## Main results

* `InfinityCat.HasSmallFillers.overObjects`: small fillers of `F / d`.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

/-- The comma category of a functor over an object has small fillers when source and target have
them. -/
theorem HasSmallFillers.overObjects {C D : SSet.{u}} [Quasicategory D]
    (hC : HasSmallFillers.{w} C) (hD : HasSmallFillers.{w} D) (F : C ⟶ D) (d : D _⦋0⦌) :
    HasSmallFillers.{w} (InfinityCat.overObjects F d) := by
  intro n σ
  let A : (Δ[n + 1] : SSet.{u}).Subcomplex := ∂Δ[n + 1]
  have hA : ∀ v : (Δ[n + 1] : SSet.{u}) _⦋0⦌, v ∈ A.obj (op ⦋0⦌) := fun v => by
    simp [A, boundary_obj_eq_univ]
  let U : (Δ[n + 1] ⊗ Δ[1] : SSet.{u}).Subcomplex :=
    A.unionProd (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex)
  have hU : ∀ z : (Δ[n + 1] ⊗ Δ[1] : SSet.{u}) _⦋0⦌, z ∈ U.obj (op ⦋0⦌) := fun z =>
    (Subcomplex.mem_unionProd_iff _ _ z).2 (Or.inr (hA z.1))
  obtain ⟨R, hR, hRσ, hRcov⟩ : HasSmallExtensions.{w} A (σ ≫ overObjects.base F d) := hC n _
  have hbd : ∀ r : R, ∃ a : (U : SSet.{u}) ⟶ D,
      ∀ H : Δ[n + 1] ⊗ Δ[1] ⟶ D, U.ι ≫ H = a ↔ (A.ι ▷ Δ[1]) ≫ H = overObjects.homotopy σ ∧
        ι₀ ≫ H = r.1 ≫ F ∧ ι₁ ≫ H = SSet.const d := by
    intro r
    obtain ⟨a, ha₀, ha₁, haσ⟩ := exists_glueEnds A (overObjects.homotopy σ) (r.1 ≫ F)
      (SSet.const d)
      (by rw [overObjects.ι₀_homotopy, ← Category.assoc, hRσ _ r.2])
      (by rw [overObjects.ι₁_homotopy, comp_const])
    have hend : ∀ e (b : (Δ[n + 1] : SSet.{u}).obj e) (i : Fin 2),
        ((b, endSimplex e i) : (Δ[n + 1] ⊗ Δ[1] : SSet.{u}).obj e) ∈ U.obj e := fun e b i =>
      (Subcomplex.mem_unionProd_iff _ _ _).2
        (Or.inl ((∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).map _ (by simp [boundary_obj_eq_univ])))
    refine ⟨a, fun H => ⟨fun hH => ⟨?_, ?_, ?_⟩, fun ⟨hσ, h₀, h₁⟩ => ?_⟩⟩
    · ext e ⟨b, t⟩
      exact (congrArg (fun φ => φ.app e
        ⟨(b.1, t), (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr b.2)⟩) hH).trans
        (haσ e _ b.2)
    · ext e b
      exact (congrArg (fun φ => φ.app e ⟨(b, endSimplex e 0), hend e b 0⟩) hH).trans (ha₀ e _ rfl)
    · ext e b
      exact (congrArg (fun φ => φ.app e ⟨(b, endSimplex e 1), hend e b 1⟩) hH).trans (ha₁ e _ rfl)
    · ext e ⟨⟨b, t⟩, hbt⟩
      rcases (Subcomplex.mem_unionProd_iff _ _ _).1 hbt with ht | hb
      · obtain ⟨i, rfl⟩ := exists_eq_endSimplex_of_mem_boundary ht
        obtain rfl | rfl : i = 0 ∨ i = 1 := (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) i
        · exact (congrArg (fun φ : Δ[n + 1] ⟶ D => φ.app e b) h₀).trans
            (ha₀ e ⟨(b, endSimplex e 0), hbt⟩ rfl).symm
        · exact (congrArg (fun φ : Δ[n + 1] ⟶ D => φ.app e b) h₁).trans
            (ha₁ e ⟨(b, endSimplex e 1), hbt⟩ rfl).symm
      · exact (congrArg (fun φ : (A : SSet.{u}) ⊗ Δ[1] ⟶ D => φ.app e (⟨b, hb⟩, t)) hσ).trans
          (haσ e ⟨(b, t), hbt⟩ hb).symm
  choose a ha using hbd
  have hext := fun r : R => hD.hasSmallExtensions U hU (a r)
  choose Q hQ hQa hQcov using hext
  let pair : (Σ r : R, Q r) → (Δ[n + 1] ⟶ InfinityCat.overObjects F d) := fun p =>
    overObjects.mk p.1.1 p.2.1 ((ha p.1 _).1 (hQa p.1 _ p.2.2)).2.1
      ((ha p.1 _).1 (hQa p.1 _ p.2.2)).2.2
  have hpairA : ∀ p, A.ι ≫ pair p = σ := fun p => overObjects.hom_ext
    (by rw [Category.assoc, overObjects.mk_base, hRσ _ p.1.2])
    (by rw [overObjects.homotopy_comp, overObjects.homotopy_mk,
      ((ha p.1 _).1 (hQa p.1 _ p.2.2)).1])
  have : ∀ r, Small.{w} (Q r) := hQ
  refine ⟨Set.range pair, small_range _, ?_, fun f hf => ?_⟩
  · rintro _ ⟨p, rfl⟩
    exact hpairA p
  change A.ι ≫ f = σ at hf
  let g := f ≫ overObjects.base F d
  obtain ⟨r, hr, K, K₀, K₁, KA⟩ := hRcov g (by rw [← Category.assoc, hf])
  have hKF : (A.ι ▷ Δ[1]) ≫ K ≫ F = fst (A : SSet.{u}) Δ[1] ≫ A.ι ≫ g ≫ F := by
    rw [← Category.assoc, KA]
    simp only [Category.assoc]
  obtain ⟨L, hLA, hL₀, hL₁, hLf⟩ := exists_square_zero A
    (fst _ _ ≫ overObjects.homotopy σ) (K ≫ F) (SSet.const d) (overObjects.homotopy f)
    (by rw [whiskerRight_fst_assoc, overObjects.ι₀_homotopy, hKF, ← hf]
        simp only [g, Category.assoc])
    (by rw [whiskerRight_fst_assoc, overObjects.ι₁_homotopy, comp_const, comp_const])
    (by rw [ι₀_fst_assoc, ← hf, overObjects.homotopy_comp])
    (by rw [overObjects.ι₀_homotopy, ← Category.assoc ι₀, K₀])
    (by rw [overObjects.ι₁_homotopy, comp_const])
    fun m b _ => ⟨_, homotopyTrace_of_rel hKF (hA _)⟩
  have hL' : U.ι ≫ ι₁ ≫ L = a ⟨r, hr⟩ := (ha ⟨r, hr⟩ _).2
    ⟨by rw [← ι₁_comp_assoc, hLA, ι₁_fst_assoc],
      by rw [← ι₁_comp_assoc, hL₀, ← Category.assoc, K₁],
      by rw [← ι₁_comp_assoc, hL₁, comp_const]⟩
  obtain ⟨q, hq, hrel⟩ := hQcov ⟨r, hr⟩ _ hL'
  obtain ⟨M, hMA, hM₀, hM₁⟩ := RelHomotopic.exists_change_end hU L (hrel.symm hU)
  let s : (Δ[n + 1] ⊗ Δ[1]) ⊗ Δ[1] ⟶ ((Δ[n + 1] ⊗ Δ[1]) ⊗ Δ[1] : SSet.{u}) :=
    lift (lift (fst _ _ ≫ fst _ _) (snd _ _)) (fst _ _ ≫ snd _ _)
  have hM : ∀ e (b : (Δ[n + 1] : SSet.{u}).obj e) (t u' : (Δ[1] : SSet.{u}).obj e),
      (b, t) ∈ U.obj e → M.app e ((b, t), u') = L.app e ((b, t), u') := fun e b t u' h =>
    congrArg (fun φ : (U : SSet.{u}) ⊗ Δ[1] ⟶ D => φ.app e (⟨(b, t), h⟩, u')) hMA
  have hend : ∀ e (b : (Δ[n + 1] : SSet.{u}).obj e) (i : Fin 2),
      ((b, endSimplex e i) : (Δ[n + 1] ⊗ Δ[1] : SSet.{u}).obj e) ∈ U.obj e := fun e b i =>
    (Subcomplex.mem_unionProd_iff _ _ _).2
      (Or.inl ((∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).map _ (by simp [boundary_obj_eq_univ])))
  have h₀ : ι₀ ≫ s ≫ M = K ≫ F := by
    ext e ⟨b, u'⟩
    exact (hM e b _ u' (hend e b 0)).trans
      (congrArg (fun φ : Δ[n + 1] ⊗ Δ[1] ⟶ D => φ.app e (b, u')) hL₀)
  have h₁ : ι₁ ≫ s ≫ M = SSet.const d := by
    ext e ⟨b, u'⟩
    exact (hM e b _ u' (hend e b 1)).trans
      (congrArg (fun φ : Δ[n + 1] ⊗ Δ[1] ⟶ D => φ.app e (b, u')) hL₁)
  refine ⟨pair ⟨⟨r, hr⟩, ⟨q, hq⟩⟩, ⟨_, rfl⟩, overObjects.mk K (s ≫ M) h₀ h₁,
    overObjects.hom_ext ?_ ?_, overObjects.hom_ext ?_ ?_, overObjects.hom_ext ?_ ?_⟩
  · rw [Category.assoc, overObjects.mk_base, K₀]
  · rw [overObjects.homotopy_comp, overObjects.homotopy_mk, ← hLf, ← hM₀]
    rfl
  · rw [Category.assoc, overObjects.mk_base, overObjects.mk_base, K₁]
  · rw [overObjects.homotopy_comp, overObjects.homotopy_mk, overObjects.homotopy_mk]
    refine Eq.trans ?_ hM₁
    rfl
  · rw [Category.assoc, overObjects.mk_base, KA]
    simp only [g, Category.assoc]
    rfl
  · rw [overObjects.homotopy_comp, overObjects.homotopy_mk, hf, overObjects.homotopy_comp]
    ext e ⟨⟨b, u'⟩, t⟩
    exact (hM e b.1 t u' ((Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr b.2))).trans
      (congrArg (fun φ => φ.app e ((b, t), u')) hLA)

end InfinityCat
