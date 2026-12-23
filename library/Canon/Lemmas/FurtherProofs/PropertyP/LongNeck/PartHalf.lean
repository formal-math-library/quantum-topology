/-
Halves from pieces with torus ends and a neck.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.PartOn
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.LaterHalf
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.CarriedField
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.FilledSpace
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.PartTurn

/-!
# A piece with a neck is a half

The ends of a piece `Z` are torus ends and the neck of a half `R`.  Then `Z` is a half with the same
neck, but for the frame and the complex structure.  They need to belong on the neck to the same spin
structure only, and to be homotopic.

## Main results

* `FurtherProofs.PropertyP.TwistedHalf.exists_half_of_isPartOn`
* `FurtherProofs.PropertyP.TwistedHalf.exists_half_of_carriesField`: the hypotheses on the neck
  are about the quaternionic structure that the half carries.
-/

open scoped Manifold ContDiff Quaternion Topology Matrix NNReal
open Set Manifold Filter TopologicalSpace

noncomputable section

namespace FurtherProofs.PropertyP

section Product

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H M']
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {G : Type*} [Group G] [MulAction G N] [MulAction G M] [MulAction G M']
  {f : Fin 3 → (y : N) → TangentSpace J y} {e : Fin 4 → (x : M) → TangentSpace I x}
  {e' : Fin 4 → (x : M') → TangentSpace I x} {τ : M → ℝ} {τ' : M' → ℝ}
  {A : N → Matrix (Fin 4) (Fin 4) ℝ} {j : OpenPartialHomeomorph (ℝ × N) M}
  {i : OpenPartialHomeomorph M M'}

/-- An end is carried along by an identification. -/
theorem IsProductEnd.trans (h : IsProductEnd G f e τ A j) (hi : IsFrameIdentification e e' i)
    (hs : ∀ x, 0 < τ x → x ∈ i.source ∧ τ' (i x) = τ x)
    (ht : ∀ y, 0 < τ' y → ∃ x, 0 < τ x ∧ i x = y)
    (hG : ∀ (g : G) x, 0 < τ x → i (g • x) = g • i x) :
    IsProductEnd G f e' τ' A (j.trans i) := by
  have h1 : ∀ p : ℝ × N, 0 < p.1 → 0 < τ (j p) := fun p hp => hp.trans_eq (h.height p hp).symm
  have h2 : (j.trans i).source = Ioi 0 ×ˢ univ := by
    rw [OpenPartialHomeomorph.trans_source, h.source_eq]
    exact inter_eq_left.2 fun p hp => (hs _ (h1 p hp.1)).1
  refine ⟨h2, ?_, ?_, ?_, h.contMDiff_turn, h.turn_mem, fun p k hp => ?_, fun p hp => ?_,
    fun g t y ht => ?_⟩
  · ext y
    refine ⟨fun hy => ?_, fun hy => ?_⟩
    · have h3 := (j.trans i).map_target hy
      rw [h2] at h3
      have h4 := (hs _ (h1 _ h3.1)).2
      have h5 : i (j ((j.trans i).symm y)) = y := (j.trans i).right_inv hy
      rw [h5] at h4
      exact (h1 _ h3.1).trans_eq h4.symm
    · obtain ⟨x, hx, rfl⟩ := ht y hy
      have h3 : x ∈ j.target := h.target_eq.superset hx
      have h4 : j.symm x ∈ (j.trans i).source := by
        rw [h2, ← h.source_eq]
        exact j.map_target h3
      have h5 := (j.trans i).map_source h4
      rwa [OpenPartialHomeomorph.coe_trans, Function.comp_apply, j.right_inv h3] at h5
  · exact hi.contMDiffOn.comp (h.contMDiffOn.mono fun p hp => hp.1) fun p hp => hp.2
  · exact h.contMDiffOn_symm.comp (hi.contMDiffOn_symm.mono fun y hy => hy.1) fun y hy => hy.2
  · have h3 := (hs _ (h1 p hp)).1
    refine (mfderiv_comp_apply p (hi.mdifferentiableAt h3) ((h.contMDiffOn.contMDiffAt
      (j.open_source.mem_nhds (h.mem_source hp))).mdifferentiableAt (by simp)) _).trans ?_
    rw [h.mfderiv_eq p k hp, map_sum]
    exact Finset.sum_congr rfl fun l _ => by
      rw [map_smul, hi.mfderiv_eq _ h3]
      rfl
  · exact (hs _ (h1 p hp)).2.trans (h.height p hp)
  · exact (congrArg i (h.smul g t y ht)).trans (hG g _ (h1 (t, y) ht))

end Product

/-- Where the frames correspond, an embedding of an open subset is an identification. -/
theorem Piece.IsPartOn.exists_identification {G : Type} [Group G] {q : G → ℍ[ℝ]} {X Y : Piece G q}
    [Nonempty X] {φ : X → Y} {U O : Set X} (hφ : IsPartOn φ U) (hO : IsOpen O) (hOU : O ⊆ U)
    (h : ∀ x ∈ O, ∀ i, mfderiv (𝓡 4) (𝓡 4) φ x (X.frame i x) = Y.frame i (φ x)) :
    ∃ j : OpenPartialHomeomorph X Y, ⇑j = φ ∧ j.source = O ∧
      IsFrameIdentification X.frame Y.frame j := by
  obtain ⟨j, h1, -, h2, h3, h4⟩ := exists_openPartialHomeomorph_of_injOn hO (hφ.injOn.mono hOU)
    fun x hx => hφ.isLocalDiffeomorphAt (hOU hx)
  refine ⟨j, h2, h1, h3, h4, fun x hx i => ?_⟩
  rw [h2]
  exact h x (h1.subset hx) i

/-- The torus ends after a change of the frame which does not depend on the time far out. -/
theorem SpinTurn.exists_isTorusTime {G : Type} [Group G] {q : G → ℍ[ℝ]} {X : Piece G q}
    (S : SpinTurn X) {κ : Type*} {τ : X → ℝ} {Φ : κ → TorusEnd X.frame G} (h : IsTorusTime τ Φ)
    {c : ℝ} (hc : 0 ≤ c) (hSp : ∀ x, c < τ x → ∀ t, S.path (t, x) = 1)
    (hSt : ∀ k t t' y, c < t → c < t' →
      S.left ((Φ k).toFun (t, y)) = S.left ((Φ k).toFun (t', y)) ∧
      S.right ((Φ k).toFun (t, y)) = S.right ((Φ k).toFun (t', y))) :
    ∃ Ψ : κ → TorusEnd S.target.frame G,
      IsTorusTime (M := S.target) (fun x : X => lateTime (τ x - c)) Ψ ∧
      (∀ k t y, (Ψ k).toFun (t, y) = (Φ k).toFun (t + (c + 2), y)) ∧
      ∀ k, (Ψ k).length = (Φ k).length := by
  have hτk : ∀ k t y, 0 < t → τ ((Φ k).toFun (t + (c + 2), y)) = t + (c + 2) := fun k t y ht =>
    h.height k _ y (by linarith)
  have hSm : ∀ x, c < τ x → S.matrix x = pairTurn (S.left x) (S.right x) := fun x hx => by
    rw [SpinTurn.matrix, hSp x hx, one_mul]
  have hSk : ∀ k t y, 0 < t → S.matrix ((Φ k).toFun (t + (c + 2), y)) =
      S.matrix ((Φ k).toFun (1 + (c + 2), y)) := fun k t y ht => by
    have h1 := hSt k (t + (c + 2)) (1 + (c + 2)) y (by linarith) (by linarith)
    rw [hSm _ (by rw [hτk k t y ht]; linarith), hSm _ (by rw [hτk k 1 y one_pos]; linarith), h1.1,
      h1.2]
  refine ⟨fun k => ((Φ k).after (c := c + 2) (by linarith)).turnedMap (N := S.target)
    (j := (id : X → X)) contMDiff_id Function.injective_id (fun _ _ => rfl)
    (A := fun y => S.matrix ((Φ k).toFun (1 + (c + 2), y))) (fun i j => by
      have h1 : ContMDiff 𝓘(ℝ, Fin 3 → ℝ) (𝓡 4) ∞ fun y => (Φ k).toFun (1 + (c + 2), y) :=
        (Φ k).contMDiffOn_toFun.comp_contMDiff (contDiff_prodMk_right _).contMDiff fun _ =>
          show 0 < 1 + (c + 2) by linarith
      exact contMDiff_iff_contDiff.1 ((S.contMDiff_matrix i j).comp h1)) (fun y => by
      rw [hSm _ (by rw [hτk k 1 y one_pos]; linarith)]
      exact pairTurn_mem (S.norm_left _) (S.norm_right _)) fun t y i ht =>
      (S.isTurn_target i ((Φ k).toFun (t + (c + 2), y))).trans (by rw [hSk k t y ht]; rfl),
    ⟨contDiff_lateTime.comp_contMDiff (h.contMDiff.sub contMDiff_const), fun g x =>
      congrArg (fun s => lateTime (s - c)) (h.smul g x), fun k t y ht => ?_, fun x hx => ?_,
      fun k l t x y ht hkl => h.disjoint k l (t + (c + 2)) x y (by linarith) hkl⟩, fun _ _ _ => rfl,
    fun _ => rfl⟩
  · show lateTime (τ ((Φ k).toFun (t + (c + 2), y)) - c) = t
    rw [hτk k t y ht, lateTime_of_ge (by linarith)]
    ring
  · have h1 := lateTime_pos_iff.1 hx
    obtain ⟨k, y, hy⟩ := h.exists_eq x (by linarith)
    refine ⟨k, y, ?_⟩
    show (Φ k).toFun (lateTime (τ x - c) + (c + 2), y) = x
    rw [lateTime_of_ge h1.le, show τ x - c - 2 + (c + 2) = τ x by ring, hy]

namespace TwistedHalf

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [MulAction (Fin 2 → ℤˣ) N]
  {f : Fin 3 → (y : N) → TangentSpace J y} {A : N → Matrix (Fin 4) (Fin 4) ℝ} {c : N → ℍ[ℝ]}

/-- **A piece with torus ends and a neck is a half.**  The map `φ` embeds the neck of the half `R`
after the time `a` as the other end of the piece, with its frame and its complex structure. -/
theorem exists_half_of_isPartOn [Nonempty N] (R : TwistedHalf f A c)
    {Z : Piece (Fin 2 → ℤˣ) pairTwist} {a : ℝ} (ha : 0 ≤ a) {φ : R.toPiece → Z}
    (hφ : Piece.IsPartOn φ {x | a < R.neckTime x})
    (hφf : ∀ x, a < R.neckTime x → ∀ k, mfderiv (𝓡 4) (𝓡 4) φ x (R.toPiece.frame k x) =
      Z.frame k (φ x)) {w : Z → ℍ[ℝ]} (hw : Piece.IsField w)
    (hφw : ∀ x, a < R.neckTime x → w (φ x) = R.complexField x) {t : Z → ℝ} {n : ℕ}
    {Φ : Fin n → TorusEnd Z.frame (Fin 2 → ℤˣ)} (h : IsTorusTime t Φ)
    (hwt : ∃ C r, ∀ x, r < t x → (∀ i, ‖frameDeriv Z.frame i w x‖ ≤ C) ∧
      leftCommutator Z.isLocalFrameOn w x = 0) {b : ℝ≥0} (hab : a < b)
    (hφb : IsClosed (φ '' {x | b ≤ R.neckTime x})) (hφt : ∀ x, a < R.neckTime x → t (φ x) = -1)
    (hc : ∀ r, IsCompact {z | t z ≤ r ∧ z ∉ φ '' {x | b < R.neckTime x}}) :
    ∃ (R' : TwistedHalf f A c) (ι : R'.toPiece → Z), R'.card = n ∧ Piece.IsEmbedding ι ∧
      Function.Surjective ι ∧ (∀ x, R'.complexField x = w (ι x)) ∧ (∀ x, R'.time x = t (ι x)) ∧
      (∀ t y, 0 < t → ι (R'.neck (t, y)) = φ ((R.later b).neck (t, y))) ∧
      ∀ k, ∃ l, (R'.ends k).length = (Φ l).length ∧
        ∀ p, ι ((R'.ends k).toFun p) = (Φ l).toFun p := by
  have hσ := R.isNeckTimeFunction.contMDiff
  have hσc : Continuous R.neckTime := hσ.continuous
  have hσG := R.isNeckTimeFunction.smul
  have hb : (0 : ℝ) < b := ha.trans_lt hab
  have : Nonempty R.toPiece := ⟨R.neck (1, Classical.arbitrary N)⟩
  obtain ⟨i, rfl, his, hi⟩ := hφ.exists_identification hφ.isOpen subset_rfl hφf
  -- the time of the neck
  let V : Opens R.toPiece := ⟨{x | a < R.neckTime x}, hφ.isOpen⟩
  have hψ : Piece.IsPart (X := R.toPiece.restrict V fun g _ => hφ.smul_mem g) (Y := Z)
      fun x : V => i x := hφ.isPart_restrict
  let ν : Z → ℝ := Function.extend (fun x : V => i x) (fun x : V => lateTime (R.neckTime x - b))
    fun _ => -1
  have hν : ∀ x, a < R.neckTime x → ν (i x) = (R.later b).neckTime x := fun x hx =>
    hψ.injective.extend_apply _ _ ⟨x, hx⟩
  have hν' : ∀ z ∉ i '' {x | b < R.neckTime x}, ν z = -1 := fun z hz => by
    by_cases h1 : ∃ x : V, i x = z
    · obtain ⟨x, rfl⟩ := h1
      exact (hν x x.2).trans (lateTime_of_nonpos (sub_nonpos.2 (not_lt.1 fun h1 =>
        hz ⟨x, h1, rfl⟩)))
    · exact Function.extend_apply' _ _ _ h1
  have hVb : (fun x : V => i x) '' {x | b ≤ R.neckTime x} = i '' {x | b ≤ R.neckTime x} :=
    Set.ext fun z => ⟨fun ⟨x, hx, hxz⟩ => ⟨x, hx, hxz⟩, fun ⟨x, hx, hxz⟩ =>
      ⟨⟨x, hab.trans_le hx⟩, hx, hxz⟩⟩
  have hνs : ContMDiff (𝓡 4) 𝓘(ℝ) ∞ ν := hψ.contMDiff_extend_of_isClosed
    (contDiff_lateTime.comp_contMDiff ((hσ.comp contMDiff_subtype_val).sub contMDiff_const))
    contMDiff_const (K := {x : V | b ≤ R.neckTime x}) (hVb.symm ▸ hφb) fun x hx =>
      lateTime_of_nonpos (sub_nonpos.2 (not_le.1 hx).le)
  have hνG : ∀ (g : Fin 2 → ℤˣ) z, ν (g • z) = ν z := fun g z => by
    by_cases h1 : z ∈ i '' {x | a < R.neckTime x}
    · obtain ⟨x, hx, rfl⟩ := h1
      rw [← hφ.map_smul g hx, hν x hx, hν _ (hφ.smul_mem g hx)]
      exact (R.later b).isNeckTimeFunction.smul g x
    · rw [hν' z fun ⟨x, hx, hxz⟩ => h1 ⟨x, hab.trans hx, hxz⟩, hν' _ fun ⟨x, hx, hxz⟩ =>
        h1 ⟨g⁻¹ • x, hφ.smul_mem _ (hab.trans hx), by
          rw [hφ.map_smul _ (hab.trans hx), hxz, inv_smul_smul]⟩]
  have hνn : IsNeckTimeFunction (Fin 2 → ℤˣ) Z.frame ν := ⟨hνs, hνG, fun k z => by
    by_cases h1 : z ∈ i '' {x | a < R.neckTime x}
    · obtain ⟨x, hx, rfl⟩ := h1
      rw [← frameDeriv_eq_of_identification hi i.open_source subset_rfl hνs (fun y hy =>
        (hν y (his.subset hy)).symm) (his.superset hx) k]
      exact (R.later b).isNeckTimeFunction.abs_frameDeriv_le k x
    · have h2 : ν =ᶠ[𝓝 z] fun _ => -1 := by
        filter_upwards [hφb.isOpen_compl.mem_nhds fun ⟨x, hx, hxz⟩ =>
          h1 ⟨x, hab.trans_le hx, hxz⟩] with y hy
        exact hν' y fun ⟨x, hx, hxy⟩ => hy ⟨x, (show b < R.neckTime x from hx).le, hxy⟩
      have h3 : frameDeriv Z.frame k ν z = 0 := by
        rw [frameDeriv, h2.mfderiv_eq, mfderiv_const]
        rfl
      rw [h3, abs_zero]
      exact zero_le_one⟩
  have hpos : ∀ x, 0 < (R.later b).neckTime x → b + 2 < R.neckTime x := fun x hx => by
    linarith [lateTime_pos_iff.1 hx]
  have hνpos : ∀ z, 0 < ν z → ∃ x, 0 < (R.later b).neckTime x ∧ i x = z := fun z hz => by
    by_contra! h1
    by_cases h2 : z ∈ i '' {x | b < R.neckTime x}
    · obtain ⟨x, hx, rfl⟩ := h2
      exact h1 x (hz.trans_eq (hν x (hab.trans hx))) rfl
    · rw [hν' z h2] at hz
      linarith
  have hslab : ∀ ρ : ℝ, IsCompact (i '' {x | b ≤ R.neckTime x ∧ R.neckTime x ≤ ρ}) := fun ρ => by
    refine ((R.isCompact_le (max ρ 0)).of_isClosed_subset ((isClosed_le continuous_const hσc).inter
      (isClosed_le hσc continuous_const)) fun x hx => ⟨?_, hx.2.trans (le_max_left _ _)⟩
        ).image_of_continuousOn (hφ.contMDiffOn.continuousOn.mono fun x hx => hab.trans_le hx.1)
    rw [R.time_eq_of_neckTime x (hb.trans_le hx.1)]
    linarith [le_max_right ρ 0]
  obtain ⟨C, r, hr⟩ := hwt
  refine ⟨{
    toPiece := Z
    time := t
    card := n
    ends := Φ
    neckTime := ν
    neck := (R.later b).neck.trans i
    complexField := w
    isProductEnd := (R.later b).isProductEnd.trans hi (fun x hx => by
        have h1 : a < R.neckTime x := by linarith [hpos x hx]
        exact ⟨his.superset h1, hν x h1⟩) hνpos fun g x hx =>
          hφ.map_smul g (by linarith [hpos x hx] : a < R.neckTime x)
    isNeckTimeFunction := hνn
    contMDiff_time := h.contMDiff
    time_smul := h.smul
    time_toFun := h.height
    exists_toFun_eq := h.exists_eq
    eq_of_toFun_eq := h.disjoint
    time_eq_of_neckTime := fun z hz => by
      obtain ⟨x, hx, rfl⟩ := hνpos z hz
      exact hφt x (by linarith [hpos x hx])
    neckTime_eq_of_time := fun z hz => hν' z fun ⟨x, hx, hxz⟩ => by
      rw [← hxz, hφt x (hab.trans hx)] at hz
      linarith
    isCompact_le := fun ρ => ((hc ρ).union (hslab (|ρ| + 3 + b))).of_isClosed_subset
      ((isClosed_le h.contMDiff.continuous continuous_const).inter
        (isClosed_le hνs.continuous continuous_const)) fun z hz => by
      by_cases h1 : z ∈ i '' {x | b < R.neckTime x}
      · obtain ⟨x, hx, rfl⟩ := h1
        have h1 := (hν x (hab.trans hx)).symm.trans_le hz.2
        have h2 := (lateTime_lt_iff (by positivity)).1 (h1.trans_lt ((le_abs_self ρ).trans_lt
          (lt_add_one _)))
        exact .inr ⟨x, ⟨(show b < R.neckTime x from hx).le, by linarith⟩, rfl⟩
      · exact .inl ⟨hz.1, h1⟩
    contMDiff_complexField := hw.contMDiff
    complexField_mul_self := hw.mul_self
    complexField_smul := hw.smul
    complexField_neck := fun t y ht => by
      have h1 := hpos _ (ht.trans_eq ((R.later b).isProductEnd.height (t, y) ht).symm)
      exact (hφw ((R.later b).neck (t, y)) (by linarith)).trans
        ((R.later b).complexField_neck t y ht)
    exists_bound := by
      obtain ⟨B, hB⟩ := R.exists_bound
      choose D hD using fun k => (hc r).exists_bound_of_continuousOn (contMDiff_frameDeriv
        (contMDiffOn_univ.1 (Z.isLocalFrameOn.contMDiffOn k)) hw.contMDiff).continuous.continuousOn
      refine ⟨max (max B C) (∑ k, |D k|), fun k z => ?_⟩
      by_cases h1 : z ∈ i '' {x | b < R.neckTime x}
      · obtain ⟨x, hx, rfl⟩ := h1
        have h1 : a < R.neckTime x := hab.trans hx
        rw [← frameDeriv_eq_of_identification hi i.open_source subset_rfl hw.contMDiff
          (fun y hy => (hφw y (his.subset hy)).symm) (his.superset h1) k]
        exact (hB k x).trans ((le_max_left _ _).trans (le_max_left _ _))
      · rcases le_or_gt (t z) r with h2 | h2
        · exact (hD k z ⟨h2, h1⟩).trans ((le_abs_self _).trans ((Finset.single_le_sum
            (f := fun k => |D k|) (fun _ _ => abs_nonneg _) (Finset.mem_univ k)).trans
              (le_max_right _ _)))
        · exact ((hr z h2).1 k).trans ((le_max_right _ _).trans (le_max_left _ _))
    exists_leftCommutator_eq_zero := ⟨r, fun x hx => (hr x hx).2⟩ }, id, rfl, .id,
      Function.surjective_id, fun _ => rfl, fun _ => rfl, fun _ _ _ => rfl,
      fun k => ⟨k, rfl, fun _ => rfl⟩⟩

/-- **A piece with torus ends and a neck is a half** after a change of the frame and of the complex
structure if the neck of the half `R` has the same spin structure and, up to a homotopy, the same
complex structure. -/
theorem exists_half_of_carriesField [Nonempty N] (R : TwistedHalf f A c)
    {Z : Piece (Fin 2 → ℤˣ) pairTwist} {φ : R.toPiece → Z}
    (hφ : Piece.IsPartOn φ {x | 0 < R.neckTime x}) {w : Z → ℍ[ℝ]}
    (hφw : Piece.CarriesField
      (X := R.toPiece.restrict ⟨{x | 0 < R.neckTime x}, hφ.isOpen⟩ fun g _ => hφ.smul_mem g)
      (fun x : (⟨{x | 0 < R.neckTime x}, hφ.isOpen⟩ : Opens R.toPiece) => φ x)
      (fun x : (⟨{x | 0 < R.neckTime x}, hφ.isOpen⟩ : Opens R.toPiece) => R.complexField x) w)
    {t : Z → ℝ} {n : ℕ} {Φ : Fin n → TorusEnd Z.frame (Fin 2 → ℤˣ)} (h : IsTorusTime t Φ)
    (hw : Piece.IsEndField w t) {a : ℝ} (ha : 0 < a) {b : ℝ≥0} (hab : a < b)
    (hφa : IsClosed (φ '' {x | a ≤ R.neckTime x})) (hφt : ∀ x, a ≤ R.neckTime x → t (φ x) ≤ 0)
    (hc : ∀ r, IsCompact {z | t z ≤ r ∧ z ∉ φ '' {x | b < R.neckTime x}})
    (hj : ∀ z ∉ φ '' {x | a ≤ R.neckTime x}, ∀ r, ∃ y, r < t y ∧
      JoinedIn (φ '' {x | a ≤ R.neckTime x})ᶜ z y) :
    ∃ (R' : TwistedHalf f A c) (ι : R'.toPiece → Z) (r : ℝ), R'.card = n ∧ Piece.IsPart ι ∧
      Function.Surjective ι ∧ Piece.CarriesField ι R'.complexField w ∧ 0 ≤ r ∧
      (∀ x, R'.time x = lateTime (t (ι x) - r)) ∧
      (∀ t y, 0 < t → ι (R'.neck (t, y)) = φ ((R.later b).neck (t, y))) ∧
      ∀ k, ∃ l, (R'.ends k).length = (Φ l).length ∧
        ∀ t y, ι ((R'.ends k).toFun (t, y)) = (Φ l).toFun (t + (r + 2), y) := by
  have hσ := R.isNeckTimeFunction.contMDiff
  have hσc : Continuous R.neckTime := hσ.continuous
  have hσG := R.isNeckTimeFunction.smul
  have hb : (0 : ℝ) < b := ha.trans hab
  set V : Opens R.toPiece := ⟨{x | 0 < R.neckTime x}, hφ.isOpen⟩
  have hV : ∀ (g : Fin 2 → ℤˣ), ∀ x ∈ V, g • x ∈ V := fun g _ => hφ.smul_mem g
  have hψ : Piece.IsPart (X := R.toPiece.restrict V hV) (Y := Z) fun x : V => φ x :=
    hφ.isPart_restrict
  have hψ' : ∀ {ρ : ℝ}, 0 < ρ →
      (fun x : V => φ x) '' {x | ρ ≤ R.neckTime x} = φ '' {x | ρ ≤ R.neckTime x} := fun {ρ} hρ => by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hρ.trans_le hx⟩, hx, rfl⟩
  obtain ⟨T, hT, hTw⟩ := hφw
  have hslab : ∀ ρ : ℝ, IsCompact {x : R.toPiece | a ≤ R.neckTime x ∧ R.neckTime x ≤ ρ} := fun ρ =>
    (R.isCompact_le (max ρ 0)).of_isClosed_subset ((isClosed_le continuous_const hσc).inter
      (isClosed_le hσc continuous_const)) fun x hx => ⟨by
        rw [R.time_eq_of_neckTime x (ha.trans_le hx.1)]
        linarith [le_max_right ρ 0], hx.2.trans (le_max_left _ _)⟩
  have hcl : ∀ ρ, a ≤ ρ → IsClosed (φ '' {x | ρ ≤ R.neckTime x}) := fun ρ hρ => by
    have h1 := (hφ.mono (V := {x | 0 < R.neckTime x ∧ R.neckTime x < ρ})
      ((isOpen_lt continuous_const hσc).inter (isOpen_lt hσc continuous_const))
      (fun g x hx => by simpa only [mem_ofPred, hσG] using hx) fun x hx => hx.1).isOpen_image
    convert hφa.inter h1.isClosed_compl using 1
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨⟨x, hρ.trans hx, rfl⟩, ?_⟩
      rintro ⟨y, hy, hyx⟩
      obtain rfl := hφ.injOn hy.1 (ha.trans_le (hρ.trans hx)) hyx
      exact hy.2.not_ge hx
    · rintro ⟨⟨x, hx, rfl⟩, hx'⟩
      exact ⟨x, not_lt.1 fun h1 => hx' ⟨x, ⟨ha.trans_le hx, h1⟩, rfl⟩, rfl⟩
  -- the frame of the neck is continued
  obtain ⟨b', hab', hbb'⟩ := exists_between hab
  have hK : (fun x : V => φ x) '' {x | a ≤ R.neckTime x ∧ R.neckTime x ≤ b} ⊆
      φ '' {x | a ≤ R.neckTime x} := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨x, hx.1, rfl⟩
  have hCK : IsOpen ({x : V | a ≤ R.neckTime x} \
      {x : V | a ≤ R.neckTime x ∧ R.neckTime x ≤ b}) := by
    convert (isOpen_lt continuous_const hσc).preimage (continuous_subtype_val (p := (· ∈ V)))
      using 1
    ext x
    exact ⟨fun hx => not_le.1 fun h1 => hx.2 ⟨hx.1, h1⟩, fun hx => ⟨(hab.trans hx).le,
      fun h1 => h1.2.not_gt hx⟩⟩
  obtain ⟨S, r, hST, hSp, hSt⟩ := hψ.exists_turn T h (C := {x : V | a ≤ R.neckTime x})
    (K := {x : V | a ≤ R.neckTime x ∧ R.neckTime x ≤ b}) ((hψ' ha).symm ▸ hφa)
    (fun g x hx => hx.trans_eq (hσG g x.1).symm) ⟨0, by
      rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact hφt x.1 hx⟩ (by
      refine Topology.IsInducing.subtypeVal.isCompact_iff.2 ?_
      convert hslab b using 1
      ext x
      refine ⟨?_, fun hx => ⟨⟨x, ha.trans_le hx.1⟩, hx, rfl⟩⟩
      rintro ⟨x, hx, rfl⟩
      exact hx) (fun g x hx => ⟨hx.1.trans_eq (hσG g x.1).symm, (hσG g x.1).trans_le hx.2⟩)
    (fun x hx => hx.1) hCK (fun z hz ρ => by
      obtain ⟨y, hy, hzy⟩ := hj z (fun ⟨x, hx, hxz⟩ => hz ⟨⟨x, ha.trans_le hx⟩, hx, hxz⟩) ρ
      exact ⟨y, hy, hzy.mono (compl_subset_compl.2 hK)⟩)
    (χ := fun x : V => Real.smoothTransition ((R.neckTime x - a) / (b' - a)))
    (Real.smoothTransition.contDiff.comp_contMDiff (((hσ.comp contMDiff_subtype_val).sub
      contMDiff_const).div_const _)) (fun g x =>
      congrArg (fun s => Real.smoothTransition ((s - a) / (b' - a))) (hσG g x.1))
    fun x hx => Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.2 (not_le.1 hx).le) (sub_pos.2 hab').le)
  set r₀ : ℝ := max r 0
  have hr₀ : 0 ≤ r₀ := le_max_right _ _
  have hrr : r ≤ r₀ := le_max_left _ _
  have hb0 : ∀ x, b' < R.neckTime x → x ∈ V := fun x hx => (ha.trans hab').trans hx
  have hSφ : ∀ x (hx : b' < R.neckTime x), (S.matrix (φ x))⁻¹ = T.matrix ⟨x, hb0 x hx⟩ ∧
      S.left (φ x) = star (T.left ⟨x, hb0 x hx⟩) := fun x hx =>
    (hST ⟨x, hb0 x hx⟩ (Real.smoothTransition.one_of_one_le ((one_le_div (sub_pos.2 hab')).2
      (sub_le_sub_right hx.le a)))).imp_left fun h1 => (congrArg (·⁻¹) h1).trans
        (Matrix.nonsing_inv_nonsing_inv _ (T.det_matrix_ne_zero _).isUnit)
  have hι : Piece.IsPart (X := Z) (Y := S.target) (id : Z → Z) :=
    S.isTurn_target.isPart Function.injective_id contMDiff_id fun _ _ => rfl
  have hφV : Piece.IsPartOn φ {x | b' < R.neckTime x} := hφ.mono (isOpen_lt continuous_const hσc)
    (fun g x hx => lt_of_lt_of_eq hx (hσG g x).symm) hb0
  let J' (z : Z) : ℍ[ℝ] := star (S.left z) * w z * S.left z
  have hJ : ContMDiff (𝓡 4) 𝓘(ℝ, ℍ[ℝ]) ∞ J' :=
    contDiff_mul.comp_contMDiff ((contDiff_mul.comp_contMDiff
      ((conjugation.contDiff.comp_contMDiff S.contMDiff_left).prodMk_space
        hw.contMDiff)).prodMk_space S.contMDiff_left)
  have hJG : ∀ (g : Fin 2 → ℤˣ) (x : Z), J' (g • x) = J' x := fun g x => by
    simp only [J', S.left_smul, hw.smul]
  obtain ⟨C, r', hr'⟩ := hw.exists_far h hι S.isTurn_target (fun x hx => hSp x (hrr.trans_lt hx))
    hr₀ (fun k t t' y ht ht' => hSt k t t' y (hrr.trans_lt ht) (hrr.trans_lt ht')) (J := J') hJ
    fun x => rfl
  obtain ⟨Ψ, hΨ, hΨΦ, hΨl⟩ := S.exists_isTorusTime h hr₀ (fun x hx => hSp x (hrr.trans_lt hx))
    fun k t t' y ht ht' => hSt k t t' y (hrr.trans_lt ht) (hrr.trans_lt ht')
  have hφc : IsOpen (φ '' {x | b < R.neckTime x}) := (hφ.mono (isOpen_lt continuous_const hσc)
    (fun g x hx => lt_of_lt_of_eq hx (hσG g x).symm) fun x hx => hb.trans hx).isOpen_image
  obtain ⟨R', ι, h1, h2, h3, h4, h5, h6, h7⟩ := R.exists_half_of_isPartOn (Z := S.target)
    (ha.trans hab').le ((Piece.isPartOn_univ.2 hι).comp hφV fun _ _ => trivial) (fun x hx k => by
      refine ((congrArg (fun B => B (R.toPiece.frame k x)) (Piece.mfderiv_restrict (U := V)
        (x := ⟨x, hb0 x hx⟩) ((hφ.contMDiffAt (hb0 x hx)).mdifferentiableAt (by simp)))).symm.trans
          (hT k ⟨x, hb0 x hx⟩)).trans ?_
      show _ = ∑ j, (S.matrix (φ x))⁻¹ k j • Z.frame j (φ x)
      rw [(hSφ x hx).1]) (w := J') ⟨hJ, fun x => conj_mul_self (S.norm_left x) (hw.mul_self x),
        hJG⟩ (fun x hx => by
      have h1 := self_mul_star_of_norm_eq_one (T.norm_left ⟨x, hb0 x hx⟩)
      have h2 : w (φ x) = star (T.left ⟨x, hb0 x hx⟩) * R.complexField x * T.left ⟨x, hb0 x hx⟩ :=
        hTw ⟨x, hb0 x hx⟩
      show star (S.left (φ x)) * w (φ x) * S.left (φ x) = _
      rw [(hSφ x hx).2, star_star, h2, ← mul_assoc, ← mul_assoc, h1, one_mul, mul_assoc, h1,
        mul_one]) hΨ ⟨C, max r' 0, fun x hx => hr' x (by
      have h1 : 2 < t x - r₀ := lateTime_pos_iff.1 ((le_max_right r' 0).trans_lt hx)
      have h2 : max r' 0 < t x - r₀ - 2 := hx.trans_eq (lateTime_of_ge h1.le)
      linarith [le_max_left r' 0])⟩ hbb' (hcl b hab.le) (fun x hx =>
      show lateTime (t (φ x) - r₀) = -1 from lateTime_of_nonpos (by
        linarith [hφt x (hab'.trans hx).le])) fun ρ => (hc (|ρ| + 3 + r₀)).of_isClosed_subset
        ((isClosed_le (contDiff_lateTime.continuous.comp (h.contMDiff.continuous.sub
          continuous_const)) continuous_const).inter hφc.isClosed_compl) fun x hx => ⟨by
      have h1 := (lateTime_lt_iff (by positivity)).1 (hx.1.trans_lt ((le_abs_self ρ).trans_lt
        (lt_add_one _)))
      linarith, hx.2⟩
  have hg : Piece.IsPart (X := S.target) (Y := Z) (id : Z → Z) :=
    (S.isTurn_target.symm (g := (id : Z → Z)) contMDiff_id (fun _ _ => rfl) contMDiff_id
      (fun _ => rfl) fun _ => rfl).isPart Function.injective_id contMDiff_id fun _ _ => rfl
  have hgw : Piece.CarriesField (X := S.target) (Y := Z) (id : Z → Z) J' w :=
    Piece.CarriesField.symm (X := Z) (Y := S.target) ⟨S, S.isTurn_target, fun _ => rfl⟩ hι hg
      (fun _ => rfl) fun _ => rfl
  refine ⟨R', ι, r₀, h1, hg.comp h2.isPart, h3, hgw.comp (h2.carriesField fun x => (h4 x).symm) hg
    h2.isPart, hr₀, h5, h6, fun k => ?_⟩
  obtain ⟨l, hl, hl'⟩ := h7 k
  exact ⟨l, hl.trans (hΨl l), fun t y => (hl' (t, y)).trans (hΨΦ l t y)⟩

end TwistedHalf

end FurtherProofs.PropertyP
