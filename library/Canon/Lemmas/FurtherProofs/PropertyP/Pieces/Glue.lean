/-
Two pieces are glued along a common open part.
-/
import Canon.Lemmas.Manifold.LocalDiffeomorphAt
import Canon.Lemmas.Manifold.OpenGluingDesc
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.Piece

/-!
# Gluing pieces

Let `P` be a piece which is embedded in two others, `L` and `R`.  If a part of `P` is closed in
`L` and the rest of it lies in a closed part of `R`, there is a piece which is the union of `L`
and `R` and in which they meet in `P`.  For a neck `P = N × (-1, 1)` one half is closed in `L` and
the other half in `R`.

## Main results

* `FurtherProofs.PropertyP.Piece.exists_glue`.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter Function

noncomputable section

namespace FurtherProofs.PropertyP

section Push

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M X : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]

/-- A field which comes from a smooth field along a local diffeomorphism is smooth. -/
theorem contMDiffAt_of_mfderiv_eq {f : M → X} (hf : IsLocalDiffeomorph I I ∞ f)
    {v : (x : M) → TangentSpace I x} {w : (y : X) → TangentSpace I y}
    (hv : ContMDiff I I.tangent ∞ fun x => (⟨x, v x⟩ : TangentBundle I M))
    (h : ∀ x, mfderiv I I f x (v x) = w (f x)) (x : M) :
    ContMDiffAt I I.tangent ∞ (fun y => (⟨y, w y⟩ : TangentBundle I X)) (f x) := by
  have hl := hf x
  have h2 : ContMDiffAt I I.tangent ∞ (fun y => tangentMap I I f
      (⟨hl.localInverse y, v (hl.localInverse y)⟩ : TangentBundle I M)) (f x) :=
    ((hf.contMDiff.contMDiff_tangentMap (m := ∞) (by simp)) _).comp (f x)
      ((hv _).comp (f x) hl.localInverse_contMDiffAt)
  refine h2.congr_of_eventuallyEq ?_
  filter_upwards [hl.localInverse_eventuallyEq_right] with y hy
  have hy' : f (hl.localInverse y) = y := hy
  show (⟨y, w y⟩ : TangentBundle I X) = ⟨f (hl.localInverse y), mfderiv I I f _ (v _)⟩
  rw [h, hy']

/-- An injective linear map carries independent vectors to independent vectors. -/
theorem linearIndependent_of_map {V W ι : Type*} [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] [AddCommGroup W] [Module ℝ W] [TopologicalSpace W] (A : V →L[ℝ] W)
    (hA : Injective A) {v : ι → V} {w : ι → W} (hv : LinearIndependent ℝ v)
    (h : ∀ i, A (v i) = w i) : LinearIndependent ℝ w := by
  have h1 : w = A.toLinearMap ∘ v := funext fun i => (h i).symm
  rw [h1]
  exact hv.map' _ (LinearMap.ker_eq_bot.2 hA)

/-- A surjective linear map carries generating vectors to generating vectors. -/
theorem top_le_span_range_map {V W ι : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    [AddCommGroup W] [Module ℝ W] [TopologicalSpace W] (A : V →L[ℝ] W) (hA : Surjective A)
    {v : ι → V} {w : ι → W} (hv : ⊤ ≤ Submodule.span ℝ (range v)) (h : ∀ i, A (v i) = w i) :
    ⊤ ≤ Submodule.span ℝ (range w) := by
  have h1 : range w = A.toLinearMap '' range v := by
    rw [← range_comp]
    exact congrArg range (funext fun i => (h i).symm)
  rw [h1, ← Submodule.map_span, top_le_iff.1 hv, Submodule.map_top, LinearMap.range_eq_top.2 hA]

end Push

namespace Piece

variable {G : Type} [Group G] {q : G → ℍ[ℝ]} {P L R : Piece G q}

/-- The union of two pieces which are glued by a map that preserves everything is a piece. -/
theorem exists_of_openGluing (D : OpenGluing L R) (hD : D.IsSmooth (𝓡 4) ∞) [T2Space D.Space]
    (hU : ∀ (g : G), ∀ x ∈ D.U, g • x ∈ D.U) (hσ : ∀ (g : G), ∀ x ∈ D.U, D.σ (g • x) = g • D.σ x)
    (he : ∀ i, ∀ x ∈ D.U, mfderiv (𝓡 4) (𝓡 4) D.σ x (L.frame i x) = R.frame i (D.σ x)) :
    ∃ (X : Piece G q) (l : L → X) (r : R → X), IsEmbedding l ∧ IsEmbedding r ∧
      (∀ x y, l x = r y ↔ x ∈ D.U ∧ D.σ x = y) ∧ ∀ z, z ∈ range l ∨ z ∈ range r := by
  have hM : IsManifold (𝓡 4) ∞ D.Space := OpenGluing.isManifold hD
  have hl := OpenGluing.isLocalDiffeomorphAt_inl hD
  have hr := OpenGluing.isLocalDiffeomorphAt_inr hD
  -- the action
  have h1 : ∀ g : G, ∀ x ∈ D.U, D.inl (g • x) = D.inr (g • D.σ x) := fun g x hx => by
    rw [← hσ g x hx, D.inr_σ (hU g x hx)]
  let act : G → D.Space → D.Space := fun g => D.desc (fun x => D.inl (g • x)) fun y => D.inr (g • y)
  have hactl : ∀ g x, act g (D.inl x) = D.inl (g • x) := fun g x => rfl
  have hactr : ∀ g y, act g (D.inr y) = D.inr (g • y) := fun g => D.desc_inr (h1 g)
  have hcases : ∀ {C : D.Space → Prop}, (∀ x, C (D.inl x)) → (∀ y, C (D.inr y)) → ∀ z, C z :=
    fun hx hy z => by
      obtain ⟨x | y, rfl⟩ := D.surjective_proj z
      exacts [hx x, hy y]
  let _ : MulAction G D.Space :=
    { smul := act
      one_smul := hcases (fun x => by show act 1 _ = _; rw [hactl, one_smul])
        fun y => by show act 1 _ = _; rw [hactr, one_smul]
      mul_smul := fun g h => hcases
        (fun x => by show act _ _ = act g (act h _); rw [hactl, hactl, hactl, mul_smul])
        fun y => by show act _ _ = act g (act h _); rw [hactr, hactr, hactr, mul_smul] }
  have hsmul : ∀ g : G, ContMDiff (𝓡 4) (𝓡 4) ∞ fun z : D.Space => g • z := fun g =>
    OpenGluing.contMDiff_desc hD (h1 g)
      (fun x => (hl _).contMDiffAt.comp x (L.isTwist.contMDiff_smul g x))
      fun y => (hr _).contMDiffAt.comp y (R.isTwist.contMDiff_smul g y)
  -- the frame
  let fl : Fin 4 → L → EuclideanSpace ℝ (Fin 4) := fun i x =>
    mfderiv (𝓡 4) (𝓡 4) D.inl x (L.frame i x)
  let fr : Fin 4 → R → EuclideanSpace ℝ (Fin 4) := fun i y =>
    mfderiv (𝓡 4) (𝓡 4) D.inr y (R.frame i y)
  have h2 : ∀ i, ∀ x ∈ D.U, fl i x = fr i (D.σ x) := fun i x hx => by
    have h3 : D.inl =ᶠ[𝓝 x] D.inr ∘ D.σ := (D.inr_σ_eventuallyEq hx).mono fun z hz => hz.symm
    have h4 := mfderiv_comp_apply x ((hr (D.σ x)).mdifferentiableAt (by simp))
      ((hD.1 x hx).mdifferentiableAt (by simp)) (L.frame i x)
    rw [he i x hx] at h4
    exact (DFunLike.congr_fun h3.mfderiv_eq (L.frame i x)).trans h4
  let f : Fin 4 → (z : D.Space) → TangentSpace (𝓡 4) z := fun i => D.desc (fl i) (fr i)
  have hfl : ∀ i x, mfderiv (𝓡 4) (𝓡 4) D.inl x (L.frame i x) = f i (D.inl x) := fun i x => rfl
  have hfr : ∀ i y, mfderiv (𝓡 4) (𝓡 4) D.inr y (R.frame i y) = f i (D.inr y) := fun i y =>
    (D.desc_inr (h2 i) y).symm
  have hli : ∀ z, LinearIndependent ℝ fun i => f i z := hcases
    (fun x => linearIndependent_of_map _ ((hl x).bijective_mfderiv (by simp)).1
      (L.isLocalFrameOn.linearIndependent (mem_univ x)) fun i => hfl i x)
    fun y => linearIndependent_of_map _ ((hr y).bijective_mfderiv (by simp)).1
      (R.isLocalFrameOn.linearIndependent (mem_univ y)) fun i => hfr i y
  have hgen : ∀ z, ⊤ ≤ Submodule.span ℝ (range fun i => f i z) := hcases
    (fun x => top_le_span_range_map _ ((hl x).bijective_mfderiv (by simp)).2
      (L.isLocalFrameOn.generating (mem_univ x)) fun i => hfl i x)
    fun y => top_le_span_range_map _ ((hr y).bijective_mfderiv (by simp)).2
      (R.isLocalFrameOn.generating (mem_univ y)) fun i => hfr i y
  have hf : IsLocalFrameOn (𝓡 4) (EuclideanSpace ℝ (Fin 4)) ∞ f univ :=
    ⟨fun {z} _ => hli z, fun {z} _ => hgen z, fun i => contMDiffOn_univ.2 (hcases
      (fun x => contMDiffAt_of_mfderiv_eq hl
        (contMDiffOn_univ.1 (L.isLocalFrameOn.contMDiffOn i)) (hfl i) x)
      fun y => contMDiffAt_of_mfderiv_eq hr
        (contMDiffOn_univ.1 (R.isLocalFrameOn.contMDiffOn i)) (hfr i) y)⟩
  have key : ∀ {N : Piece G q} {h : N → D.Space}, (∀ x, IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ h x) →
      (∀ (g : G) x, h (g • x) = g • h x) →
      (∀ i x, mfderiv (𝓡 4) (𝓡 4) h x (N.frame i x) = f i (h x)) → ∀ (g : G) i x,
        mfderiv (𝓡 4) (𝓡 4) (fun z : D.Space => g • z) (h x) (f i (h x)) = f i (g • h x) := by
    intro N h hh hg hf g i x
    have h3 : (fun z : D.Space => g • z) ∘ h = h ∘ fun x => g • x := funext fun x => (hg g x).symm
    have h4 := mfderiv_comp_apply x ((hsmul g (h x)).mdifferentiableAt (by simp))
      ((hh x).mdifferentiableAt (by simp)) (N.frame i x)
    have h5 := mfderiv_comp_apply x ((hh (g • x)).mdifferentiableAt (by simp))
      ((N.isTwist.contMDiff_smul g x).mdifferentiableAt (by simp)) (N.frame i x)
    rw [hf] at h4
    rw [N.isTwist.mfderiv_smul, hf] at h5
    have h6 : ∀ F F' : N → D.Space, F = F' → ∀ v, (mfderiv (𝓡 4) (𝓡 4) F x v :
        EuclideanSpace ℝ (Fin 4)) = mfderiv (𝓡 4) (𝓡 4) F' x v := by
      rintro F _ rfl v
      rfl
    exact h4.symm.trans ((h6 _ _ h3 _).trans (h5.trans
      (congrArg (fun z => (f i z : EuclideanSpace ℝ (Fin 4))) (hg g x))))
  have htw : IsTwist f q :=
    { contMDiff_smul := hsmul
      eq_one_of_smul_eq := fun g => hcases
        (fun x h => L.isTwist.eq_one_of_smul_eq g x (D.inl_injective h))
        fun y h => R.isTwist.eq_one_of_smul_eq g y (D.inr_injective ((hactr g y).symm.trans h))
      mfderiv_smul := fun g i => hcases (key hl (fun _ _ => rfl) hfl g i)
        (key hr (fun g y => (hactr g y).symm) hfr g i)
      norm_eq_one := L.isTwist.norm_eq_one
      mul := L.isTwist.mul }
  have hsig : SigmaCompactSpace D.Space := by
    rw [← isSigmaCompact_univ_iff, ← D.surjective_proj.range_eq]
    exact isSigmaCompact_range D.continuous_proj
  refine ⟨{ carrier := D.Space, frame := f, isLocalFrameOn := hf, isTwist := htw }, D.inl, D.inr,
    ⟨D.inl_injective, fun x => (hl x).contMDiffAt, fun _ _ => rfl, hfl⟩,
    ⟨D.inr_injective, fun y => (hr y).contMDiffAt, fun g y => (hactr g y).symm, hfr⟩,
    fun x y => D.inl_eq_inr_iff, hcases (fun x => Or.inl ⟨x, rfl⟩) fun y => Or.inr ⟨y, rfl⟩⟩

variable {j : P → L} {k : P → R}

/-- **Gluing**: pieces with a common part `P`, divided into a part which is closed in the first
and one which is closed in the second, have a union in which they meet in `P`. -/
theorem exists_glue (hj : IsEmbedding j) (hk : IsEmbedding k) {t : P → ℝ}
    (hL : IsClosed (j '' {p | 0 ≤ t p})) (hR : IsClosed (k '' {p | t p ≤ 0})) :
    ∃ (X : Piece G q) (l : L → X) (r : R → X), IsEmbedding l ∧ IsEmbedding r ∧
      (∀ p, l (j p) = r (k p)) ∧ (∀ x y, l x = r y → ∃ p, j p = x ∧ k p = y) ∧
        ∀ z, z ∈ range l ∨ z ∈ range r := by
  classical
  rcases isEmpty_or_nonempty L with hLe | hLn
  · exact ⟨R, fun x => hLe.elim x, id, ⟨fun x => hLe.elim x, fun x => hLe.elim x,
      fun _ x => hLe.elim x, fun _ x => hLe.elim x⟩, IsEmbedding.id, fun p => hLe.elim (j p),
      fun x => hLe.elim x, fun z => Or.inr ⟨z, rfl⟩⟩
  rcases isEmpty_or_nonempty R with hRe | hRn
  · exact ⟨L, id, fun x => hRe.elim x, IsEmbedding.id, ⟨fun x => hRe.elim x, fun x => hRe.elim x,
      fun _ x => hRe.elim x, fun _ x => hRe.elim x⟩, fun p => hRe.elim (k p),
      fun _ x => hRe.elim x, fun z => Or.inl ⟨z, rfl⟩⟩
  let σ : L → R := fun x => if h : ∃ p, j p = x then k h.choose else Classical.arbitrary R
  have hσ : ∀ p, σ (j p) = k p := fun p => by
    have h : ∃ p', j p' = j p := ⟨p, rfl⟩
    show (if h : ∃ p', j p' = j p then k h.choose else _) = _
    rw [dif_pos h, hj.injective h.choose_spec]
  obtain ⟨D, hDU, hDV, hDσ, hD⟩ := OpenGluing.exists_of_isLocalDiffeomorphAt (I := 𝓡 4) (n := ∞)
    ⟨range j, hj.isOpenEmbedding.isOpen_range⟩ σ (by
      rintro _ ⟨p, rfl⟩ _ ⟨p', rfl⟩ h
      rw [hσ, hσ] at h
      rw [hk.injective h]) (by
      rintro _ ⟨p, rfl⟩
      exact isLocalDiffeomorphAt_of_eventually_comp_eq (hj.isLocalDiffeomorph p)
        (hk.isLocalDiffeomorph p) (Eventually.of_forall hσ))
  have hU : ∀ {C : L → Prop}, (∀ p, C (j p)) → ∀ x ∈ D.U, C x := fun h x hx => by
    rw [hDU] at hx
    obtain ⟨p, rfl⟩ := hx
    exact h p
  have hjU : ∀ p, j p ∈ D.U := fun p => by
    rw [hDU]
    exact ⟨p, rfl⟩
  have hσ' : ∀ p, D.σ (j p) = k p := fun p => by rw [hDσ, hσ]
  have hT : T2Space D.Space := by
    refine D.t2Space fun x y hx hy => ⟨(j '' {p | 0 ≤ t p})ᶜ, (k '' {p | t p ≤ 0})ᶜ,
      hL.isOpen_compl, hR.isOpen_compl, ?_, ?_, ?_⟩
    · rintro ⟨p, -, rfl⟩
      exact hx (hjU p)
    · rintro ⟨p, -, rfl⟩
      rw [← hσ'] at hy
      exact hy (D.σ_mem _ (hjU p))
    · intro x' hx' hx'U hy'
      revert hx' hy'
      refine hU (C := fun x' => x' ∈ (j '' {p | 0 ≤ t p})ᶜ → D.σ x' ∉ (k '' {p | t p ≤ 0})ᶜ)
        (fun p hp hp' => ?_) x' hx'U
      rw [hσ'] at hp'
      rcases le_total 0 (t p) with h | h
      · exact hp ⟨p, h, rfl⟩
      · exact hp' ⟨p, h, rfl⟩
  have he : ∀ i p, mfderiv (𝓡 4) (𝓡 4) D.σ (j p) (L.frame i (j p)) = R.frame i (D.σ (j p)) := by
    intro i p
    have h1 : ∀ F F' : P → R, F = F' → ∀ v, (mfderiv (𝓡 4) (𝓡 4) F p v :
        EuclideanSpace ℝ (Fin 4)) = mfderiv (𝓡 4) (𝓡 4) F' p v := by
      rintro F _ rfl v
      rfl
    have h2 := mfderiv_comp_apply p ((hD.1 _ (hjU p)).mdifferentiableAt (by simp))
      ((hj.contMDiff p).mdifferentiableAt (by simp)) (P.frame i p)
    rw [hj.mfderiv_frame] at h2
    exact h2.symm.trans ((h1 _ _ (funext hσ') _).trans ((hk.mfderiv_frame i p).trans
      (congrArg (fun y => (R.frame i y : EuclideanSpace ℝ (Fin 4))) (hσ' p).symm)))
  obtain ⟨X, l, r, hl, hr, hlr, hX⟩ := exists_of_openGluing D hD
    (fun g => hU fun p => by rw [← hj.map_smul]; exact hjU _)
    (fun g => hU fun p => by rw [← hj.map_smul, hσ', hσ', hk.map_smul]) fun i => hU (he i)
  refine ⟨X, l, r, hl, hr, fun p => (hlr _ _).2 ⟨hjU p, hσ' p⟩, fun x y h => ?_, hX⟩
  obtain ⟨hx, rfl⟩ := (hlr x y).1 h
  exact hU (C := fun x => ∃ p, j p = x ∧ k p = D.σ x) (fun p => ⟨p, rfl, (hσ' p).symm⟩) x hx

end Piece

end FurtherProofs.PropertyP
