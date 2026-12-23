import Canon.Lemmas.FurtherNotions.FredholmK.OneBundle.Double

/-!
# Universal bundles

A twisted Hilbert bundle with separable fibre is universal if every other one is a summand.  There
is a universal bundle, and any two of them are equivalent.

## Main definitions

* `FurtherNotions.TwistedHilbertBundle.IsUniversal`: the universal bundles.

## Main results

* `FurtherNotions.TwistedHilbertBundle.isUniversal_copies_double`: there is one.
* `FurtherNotions.TwistedHilbertBundle.IsUniversal.nonempty_iso_prod`: it absorbs every other bundle.
* `FurtherNotions.TwistedHilbertBundle.IsUniversal.nonempty_iso`: any two are equivalent.
-/

noncomputable section

open KTheory TopologicalSpace
open scoped InnerProductSpace

namespace FurtherNotions

open HilbertSum

lemma Copies.norm_mapC {V V' : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [NormedAddCommGroup V'] [InnerProductSpace ℂ V'] {A : V →L[ℂ] V'} (hA : ∀ v, ‖A v‖ = ‖v‖)
    (f : Copies ℕ V) : ‖mapC A f‖ = ‖f‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
  exact (hasSum_norm_sq (mapC A f)).unique ((hasSum_norm_sq f).congr_fun fun n => by simp [hA])

namespace TwistedHilbertBundle

variable {τ : EquivariantTwist} {H H' H₁ H₂ K : TwistedHilbertBundle τ}

namespace Splitting

variable (S : H.Splitting H₁ H₂)

/-- A decomposition of a bundle as an equivalence with a sum. -/
def iso : H.Iso (H₁.prod H₂) where
  toFun := ⟨fun x => HilbertSum.pair (S.fst x) (S.snd x),
    continuous_pair S.fst.continuous S.snd.continuous⟩
  norm_map x v := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← S.norm_sq x]
    exact norm_sq_pair _ _ _
  surjective x v := by
    obtain ⟨w, h₁, h₂⟩ := S.surjective x (WithLp.fst v) (WithLp.snd v)
    exact ⟨w, sum_ext h₁ h₂⟩
  map_op e x v := sum_ext (S.fst_op e x v) (S.snd_op e x v)
  map_grading x v := sum_ext (S.fst_grading x v) (S.snd_grading x v)

end Splitting

/-- A bundle with separable fibre that contains every other one. -/
structure IsUniversal (H : TwistedHilbertBundle τ) : Prop where
  /-- The fibre is separable. -/
  separableSpace : SeparableSpace H.fiber
  /-- Every bundle with separable fibre is a summand. -/
  exists_iso : ∀ K : TwistedHilbertBundle τ, SeparableSpace K.fiber →
    ∃ K' : TwistedHilbertBundle τ, Nonempty (H.Iso (K.prod K'))

/-- A universal bundle absorbs every other one. -/
lemma IsUniversal.nonempty_iso_prod (hH : H.IsUniversal) (hK : SeparableSpace K.fiber) :
    Nonempty (H.Iso (K.prod H)) := by
  obtain ⟨K', ⟨f⟩⟩ := hH.exists_iso K.copies inferInstance
  exact ⟨f.trans (((K.copiesSplitting.iso.splitting K').iso.trans
    (K.assocSplitting K.copies K').iso).trans
      ((K.commSplitting _).iso.trans ((f.symm.splitting K).iso.trans (H.commSplitting K).iso)))⟩

/-- **Universal bundles are equivalent.** -/
theorem IsUniversal.nonempty_iso (hH : H.IsUniversal) (hH' : H'.IsUniversal) :
    Nonempty (H.Iso H') := by
  obtain ⟨f⟩ := hH.nonempty_iso_prod hH'.separableSpace
  obtain ⟨g⟩ := hH'.nonempty_iso_prod hH.separableSpace
  exact ⟨f.trans ((H'.commSplitting H).iso.trans g.symm)⟩

/-- An isometric family of even maps to infinitely many copies embeds the complement of zero. -/
lemma complement_zero {W : TwistedHilbertBundle τ} {κ : C(τ.space, K.fiber →L[ℂ] W.copies.fiber)}
    (hκ : K.IsEven W.copies κ) (hκ₁ : ∀ x v, ‖κ x v‖ = ‖v‖) :
    Complement (B := .trivial τ) 0 κ where
  isEven_left := ⟨fun _ _ _ => (map_zero _).symm, fun _ _ => (map_zero _).symm⟩
  isEven_right := hκ
  adj_apply _ _ := Subsingleton.elim _ _
  apply_apply _ _ := map_zero _
  add_eq x v := (zero_add _).trans
    (DFunLike.congr_fun ((ContinuousLinearMap.norm_map_iff_adjoint_comp_self _).1 (hκ₁ x)) v)

variable (H) in
/-- Zero is a summand. -/
def trivialSplitting : H.Splitting (.trivial τ) H where
  fst := 0
  snd := .const _ (.id ℂ _)
  norm_sq _ v := by
    show ‖(0 : (trivial τ).fiber)‖ ^ 2 + ‖v‖ ^ 2 = _
    simp
  surjective _ _ v := ⟨v, Subsingleton.elim _ _, rfl⟩
  fst_op _ _ _ := (map_zero _).symm
  snd_op _ _ _ := rfl
  fst_grading _ _ := (map_zero _).symm
  snd_grading _ _ := rfl

variable (τ) in
/-- **There is a universal bundle.** -/
theorem isUniversal_copies_double [Fintype (τ.sym ⧸ τ.kernel)] [DecidableEq (τ.sym ⧸ τ.kernel)] :
    (double τ).copies.IsUniversal where
  separableSpace := inferInstance
  exists_iso K hK := by
    obtain ⟨f, hf⟩ := exists_hasSum_norm_inner_sq K.fiber
    have h₁ := K.isEven_embed hf
    let ι : (induced τ).copies.fiber →L[ℂ] (double τ).copies.fiber :=
      Copies.mapC (inl (induced τ).fiber (induced τ).opposite.fiber)
    have hκ : K.IsEven (double τ).copies ⟨fun x => ι ∘L K.embed hf x,
        continuous_const.clm_comp (K.embed hf).continuous⟩ :=
      ⟨fun e x v => (congrArg ι (h₁.map_op e x v)).trans
        (Copies.ext fun _ => (map_inl ((induced τ).op e x) ((induced τ).opposite.op e x) _).symm),
      fun x v => (congrArg ι (h₁.map_grading x v)).trans (Copies.ext fun _ =>
        (mapC_inl ((induced τ).grading x) ((induced τ).opposite.grading x) _).symm)⟩
    have hκ₁ (x v) : ‖ι (K.embed hf x v)‖ = ‖v‖ :=
      (Copies.norm_mapC norm_inl _).trans (K.norm_embed hf x v)
    exact ⟨_, ⟨(trivialSplitting _).iso.trans (complement_zero hκ hκ₁).splitting.iso.symm⟩⟩

end TwistedHilbertBundle

end FurtherNotions
