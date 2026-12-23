/-
Maps which are put together from an embedding and a map with a turned frame.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.PartOn
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.CarriedField
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.ExtendTurn

/-!
# Maps on two parts

A piece is covered by two parts.  A map which preserves the frame on one of them and turns it on the
other one, but not where they meet, respects complex structures if it does so on both parts.

## Main results

* `FurtherProofs.PropertyP.Piece.IsPartOn.isEmbedding`
* `FurtherProofs.PropertyP.Piece.isPartOn_range`
* `FurtherProofs.PropertyP.Piece.carriesField_of_cover`
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold TopologicalSpace

noncomputable section

namespace FurtherProofs.PropertyP.Piece

variable {G : Type} [Group G] {q : G → ℍ[ℝ]} {A B X Y : Piece G q}

/-- Where a map preserves the frame, it is an embedding. -/
theorem IsPartOn.isEmbedding {k : X → Y} {U : Opens X} (hk : IsPartOn k U)
    (hU : ∀ (g : G), ∀ x ∈ U, g • x ∈ U)
    (h : ∀ x ∈ U, ∀ i, mfderiv (𝓡 4) (𝓡 4) k x (X.frame i x) = Y.frame i (k x)) :
    IsEmbedding (X := X.restrict U hU) (Y := Y) fun x : U => k x where
  injective x y hxy := Subtype.ext (hk.injOn x.2 y.2 hxy)
  contMDiff x := (hk.contMDiffAt x.2).comp x (contMDiff_subtype_val x)
  map_smul g x := hk.map_smul g x.2
  mfderiv_frame i x := (congrArg (fun B => B (X.frame i (Subtype.val (p := (· ∈ U)) x)))
    (mfderiv_restrict ((hk.contMDiffAt x.2).mdifferentiableAt (by simp)))).trans (h x.1 x.2 i)

/-- A map is an embedding on the image of a part if it is one of the part. -/
theorem isPartOn_range {l : A → X} (hl : IsPart l) {F : X → Y} (hF : IsPart (F ∘ l)) :
    IsPartOn F (range l) := by
  rcases isEmpty_or_nonempty A with hA | hA
  · rw [range_eq_empty]
    exact ⟨isOpen_empty, fun _ _ h => h.elim, fun _ h => h.elim, fun _ h => h.elim,
      fun _ _ h => h.elim, fun h => h.elim⟩
  obtain ⟨s, hs, hs1⟩ := (isPartOn_univ.2 hl).exists_inverse
  rw [image_univ] at hs
  refine ((isPartOn_univ.2 hF).comp hs (mapsTo_univ _ _)).congr ?_
  rintro _ ⟨x, rfl⟩
  exact congrArg (F ∘ l) (hs1 x trivial).symm

/-- A change of the frame is restricted to a part. -/
theorem IsEmbedding.exists_comp {e : A → X} (he : IsEmbedding e) (T : SpinTurn X) :
    ∃ S : SpinTurn A, (∀ x, S.left x = T.left (e x)) ∧ (∀ x, T.IsReflAt (e x) → S.IsReflAt x) ∧
      ∀ {F : X → Y}, ContMDiff (𝓡 4) (𝓡 4) ∞ F → T.IsTurn F → S.IsTurn (F ∘ e) := by
  refine ⟨T.comp he.contMDiff he.map_smul (.refl A), fun x => one_mul _, fun x hx => ?_,
    fun hF hT => hT.comp (fun i x => ?_) hF he.contMDiff he.map_smul⟩
  · simp [SpinTurn.IsReflAt, SpinTurn.comp, SpinTurn.refl, hx.1, hx.2.1, hx.2.2]
  · simp [he.mfderiv_frame, Matrix.one_apply]

/-- Maps with a turned frame are composed with embeddings. -/
theorem IsEmbedding.isTurn_comp {j : X → Y} (hj : IsEmbedding j) {f : A → X}
    (hf : ContMDiff (𝓡 4) (𝓡 4) ∞ f) {T : SpinTurn A} (hT : T.IsTurn f) : T.IsTurn (j ∘ f) :=
  fun i a => by
    rw [mfderiv_comp_apply a ((hj.contMDiff _).mdifferentiableAt (by simp))
      ((hf a).mdifferentiableAt (by simp)), hT, map_sum]
    exact Finset.sum_congr rfl fun k _ => (_root_.map_smul _ _ _).trans
      (congrArg (T.matrix a i k • ·) (hj.mfderiv_frame k (f a)))

/-- Maps with a turned frame into an open subset. -/
theorem isTurn_codRestrict {f : A → X} (hf : ContMDiff (𝓡 4) (𝓡 4) ∞ f) {T : SpinTurn A}
    (hT : T.IsTurn f) (U : Opens X) (hU : ∀ (g : G), ∀ x ∈ U, g • x ∈ U) (hfU : ∀ a, f a ∈ U) :
    T.IsTurn (Y := X.restrict U hU) fun a => (⟨f a, hfU a⟩ : U) := fun i a => by
  have h := mfderiv_comp_apply a (I := 𝓡 4) (I' := 𝓡 4) (I'' := 𝓡 4)
    (g := (Subtype.val : U → X)) (f := fun a => (⟨f a, hfU a⟩ : U))
    (contMDiff_subtype_val.mdifferentiableAt (n := ∞) (by simp))
    (((ContMDiff.subtypeVal_comp_iff U _).1 hf).mdifferentiableAt (n := ∞) (by simp)) (A.frame i a)
  rw [mfderiv_opens_subtype_val] at h
  exact h.symm.trans (hT i a)

/-- The map `F` preserves the frame on one part, and on the other one it turns the frame by `T`, but
not where both parts meet. -/
theorem carriesField_of_cover {l : A → X} {r : B → X} {F : X → Y} (hl : IsEmbedding l)
    (hr : IsEmbedding r) (hlr : ∀ x, x ∈ range l ∨ x ∈ range r) (hF : ContMDiff (𝓡 4) (𝓡 4) ∞ F)
    (hFl : ∀ i x, mfderiv (𝓡 4) (𝓡 4) (F ∘ l) x (A.frame i x) = Y.frame i (F (l x)))
    {T : SpinTurn B} (hT : T.IsTurn (F ∘ r)) (hTl : ∀ x, r x ∈ range l → T.IsReflAt x)
    {s : X → ℍ[ℝ]} {t : Y → ℍ[ℝ]} (hsl : ∀ x, t (F (l x)) = s (l x))
    (hsr : ∀ x, t (F (r x)) = star (T.left x) * s (r x) * T.left x) : CarriesField F s t := by
  have hK : r '' {x | r x ∉ range l} = (range l)ᶜ := by
    ext x
    refine ⟨?_, fun hx => ?_⟩
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · obtain ⟨y, rfl⟩ := (hlr x).resolve_left hx
      exact ⟨y, hx, rfl⟩
  obtain ⟨S, hS, hSK⟩ := hr.isPart.exists_extend T (K := {x | r x ∉ range l})
    (hK ▸ hl.isOpenEmbedding.isOpen_range.isClosed_compl) fun x hx => hTl x (not_not.1 hx)
  have hSl (x : A) : S.IsReflAt (l x) := hSK _ fun h => (hK ▸ h) ⟨x, rfl⟩
  have h1 {Z : Piece G q} {e : Z → X} (he : IsEmbedding e) (i) (z : Z) :
      (mfderiv (𝓡 4) (𝓡 4) F (e z) (X.frame i (e z)) : EuclideanSpace ℝ (Fin 4)) =
        mfderiv (𝓡 4) (𝓡 4) (F ∘ e) z (Z.frame i z) := by
    rw [← he.mfderiv_frame, mfderiv_comp_apply z ((hF _).mdifferentiableAt (by simp))
      ((he.contMDiff z).mdifferentiableAt (by simp))]
  refine ⟨S, fun i x => ?_, fun x => ?_⟩
  · rcases hlr x with ⟨x, rfl⟩ | ⟨x, rfl⟩
    · refine (h1 hl i x).trans ((hFl i x).trans ?_)
      rw [(hSl x).matrix_eq_one]
      simp [Matrix.one_apply]
    · exact (h1 hr i x).trans ((hT i x).trans (by rw [(hS x).2]; rfl))
  · rcases hlr x with ⟨x, rfl⟩ | ⟨x, rfl⟩
    · rw [(hSl x).1, star_one, one_mul, mul_one, hsl]
    · rw [(hS x).1, hsr]

end FurtherProofs.PropertyP.Piece
