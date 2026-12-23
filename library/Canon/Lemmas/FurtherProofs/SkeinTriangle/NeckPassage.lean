/-
A neck which lies before a bordism or after it.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.HomologyMaps
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.NestedNecks
import Canon.Lemmas.FurtherProofs.SkeinTriangle.NeckProduct

/-!
# A neck before and after a bordism

A bordism contains a neck `J`.  It is cut in two ways: after `J`, and what follows is the bordism
`Y`, and before `J`, and what precedes is `Y` again.  Then the maps which count the solutions
outside `J` commute with the map of `Y`, up to one sign.

## Main result

* `FurtherProofs.SkeinTriangle.exists_apply_outsideMatrix`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Function

noncomputable section

namespace FurtherProofs.SkeinTriangle

open InstantonKnot.Join (earlyEnd isCut_of_level lateEnd)
open Orbifold OrbifoldSpace SliceType

variable {N N' J : FloerSlice}

/-- Homotopic matrices. -/
private theorem homologyMap_eq {A A' : Matrix N.Generator N'.Generator ℤ} {e : ℤˣ}
    (hA : N.differential * A = A * N'.differential)
    (h : ∃ k : Matrix N.Generator N'.Generator ℤ,
      A' - e • A = N.differential * k + k * N'.differential) :
    N.differential * A' = A' * N'.differential ∧
      FloerSlice.homologyMap A' = (e : ℤ) • FloerSlice.homologyMap A := by
  obtain ⟨k, hk⟩ := h
  have h1 : A' = e • A + (N.differential * k + k * N'.differential) := eq_add_of_sub_eq' hk
  have h2 : N.differential * A' = A' * N'.differential := by
    rw [h1, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, hA, Matrix.mul_add,
      Matrix.add_mul, ← Matrix.mul_assoc, N.differential_mul_self, Matrix.zero_mul,
      Matrix.mul_assoc k, N'.differential_mul_self, Matrix.mul_zero, zero_add, add_zero,
      Matrix.mul_assoc]
  exact ⟨h2, FloerSlice.homologyMap_eq_smul hA h2 h1⟩

variable {R : Bordism (Sum.elim (fun _ : Unit => N) fun _ : Unit => J)
    (Sum.elim (fun _ : Unit => N) noSlice)} {r r' b}
  {R' : Bordism (Sum.elim (fun _ : Unit => N') fun _ : Unit => J)
    (Sum.elim (fun _ : Unit => N') noSlice)} {q q' b'}
  {X Y : Bordism (fun _ : Unit => N) fun _ : Unit => N'}
  {d : OpenPartialHomeomorph (ℝ × J.Space) X.Space} {n : ℝ × J.Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
  {ψ φ φ' : X.Space → ℝ} {c : OpenPartialHomeomorph (ℝ × N.Space) X.Space}
  {c' : OpenPartialHomeomorph (ℝ × N'.Space) X.Space}

/-- **A neck before and after a bordism.** -/
theorem exists_apply_outsideMatrix (hJ : J.IsEven) (hd : IsLevelNeck X.bundle J d n ψ)
    (hc : IsLevelNeck X.bundle N c (fun _ => .refl ℝ ℍ[ℝ]) φ)
    (hc' : IsLevelNeck X.bundle N' c' (fun _ => .refl ℝ ℍ[ℝ]) φ')
    (hψ : ∀ x, ψ x < 1 → φ x ≤ -1 ∧ 1 ≤ φ' x)
    (hin : ∀ p, p.1 < 0 → φ (X.incoming () p) ≤ -1 ∧ φ' (X.incoming () p) ≤ -1)
    (hout : ∀ p, 0 < p.1 → 1 ≤ φ (X.outgoing () p) ∧ 1 ≤ φ' (X.outgoing () p)) {a S}
    (hR : R.IsPart X.bundle ({x | 0 < ψ x} ∩ {x | φ x < 0})
      (Sum.rec (fun _ => X.incoming ()) fun _ => earlyEnd d)
      (Sum.rec (fun _ => lateEnd c) fun k => k.elim)
      (Sum.rec (fun _ _ => .refl ℝ ℍ[ℝ]) fun _ p => n ((1 - p.1)⁻¹, p.2))
      (Sum.rec (fun _ _ => .refl ℝ ℍ[ℝ]) fun k => k.elim) a S) {a₁ S₁}
    (hY : Y.IsPart X.bundle {x | 0 < φ x} (fun _ => earlyEnd c) (fun _ => X.outgoing ())
      (fun _ _ => .refl ℝ ℍ[ℝ]) (fun _ _ => .refl ℝ ℍ[ℝ]) a₁ S₁) {a₂ S₂}
    (hY' : Y.IsPart X.bundle {x | φ' x < 0} (fun _ => X.incoming ()) (fun _ => lateEnd c')
      (fun _ _ => .refl ℝ ℍ[ℝ]) (fun _ _ => .refl ℝ ℍ[ℝ]) a₂ S₂) {a' S'}
    (hR' : R'.IsPart X.bundle ({x | 0 < ψ x} ∩ {x | 0 < φ' x})
      (Sum.rec (fun _ => earlyEnd c') fun _ => earlyEnd d)
      (Sum.rec (fun _ => X.outgoing ()) fun k => k.elim)
      (Sum.rec (fun _ _ => .refl ℝ ℍ[ℝ]) fun _ p => n ((1 - p.1)⁻¹, p.2))
      (Sum.rec (fun _ _ => .refl ℝ ℍ[ℝ]) fun k => k.elim) a' S')
    (hb : R.IsCount r r' b) (hb' : R'.IsCount q q' b') {m} (hm : Y.IsMap m) :
    ∃ e : ℤˣ, ∀ θ x, m (FloerSlice.homologyMap (outsideMatrix b θ) x) =
      e • FloerSlice.homologyMap (outsideMatrix b' θ) (m x) := by
  obtain ⟨v, s, hv, rfl⟩ := hm
  have hφψ (x) (hx : -1 < φ x) : 1 ≤ ψ x := not_lt.1 fun h1 => (hψ x h1).1.not_gt hx
  have hφψ' (x) (hx : φ' x < 1) : 1 ≤ ψ x := not_lt.1 fun h1 => (hψ x h1).2.not_gt hx
  have : Nonempty (datum N).Slice := inferInstanceAs (Nonempty N.Space)
  have : Nonempty (datum N').Slice := inferInstanceAs (Nonempty N'.Space)
  obtain ⟨W, _, _, hW⟩ := (hd.isMarkedCut
    (fun p hp => hφψ' _ ((hin p hp).2.trans_lt (by norm_num)))
    fun p hp => hφψ _ (lt_of_lt_of_le (by norm_num) (hout p hp).1)).exists_isExactPart
  have hearly {t : ℝ} (ht : t < 0) : (1 - t)⁻¹ ∈ Ioo (-1 : ℝ) 1 := by
    have h1 := inv_lt_one_of_one_lt₀ (show 1 < 1 - t by linarith)
    have h2 := inv_pos.2 (show 0 < 1 - t by linarith)
    constructor <;> linarith
  have hdψ (p : ℝ × J.Space) (hp : p.1 < 0) :=
    hψ _ ((hd.apply_neck _ p.2 (hearly hp)).trans_lt (hearly hp).2)
  -- the cut after the neck
  obtain ⟨W₁, _, _, hW₁⟩ := hW.exists_reindex
    (P := Sum.elim (Sum.elim (fun _ : Unit => N) fun _ : Unit => J) noSlice)
    (P' := Sum.elim noSlice fun _ : Unit => N') (.sumEmpty _ _) (.sumComm _ _)
    (g := Sum.rec (Sum.rec (fun _ => X.incoming ()) fun _ => earlyEnd d) fun k => k.elim)
    (g' := Sum.rec (fun k => k.elim) fun _ => X.outgoing ())
    (l := Sum.rec (Sum.rec (fun _ _ => .refl ℝ ℍ[ℝ]) fun _ p => n ((1 - p.1)⁻¹, p.2))
      fun k => k.elim)
    (l' := Sum.rec (fun k => k.elim) fun _ _ => .refl ℝ ℍ[ℝ])
    (Sum.rec (Sum.rec (fun _ => rfl) fun _ => rfl) fun k => k.elim)
    (Sum.rec (fun k => k.elim) fun _ => rfl)
    (Sum.rec (Sum.rec (fun _ => .rfl) fun _ => .rfl) fun k => k.elim)
    (Sum.rec (fun k => k.elim) fun _ => .rfl)
    (Sum.rec (Sum.rec (fun _ => .rfl) fun _ => .rfl) fun k => k.elim)
    (Sum.rec (fun k => k.elim) fun _ => .rfl)
  obtain ⟨X₁, L₁, R₁, _, _, _, _, _, _, _, _, _, _, hX₁, hX₁p, hL₁, hR₁⟩ :=
    hW₁.exists_isComposite_of_level hc.toIsMark hc.source_eq (φ := φ) (r := 0) (ε := 1)
      (fun x hx => one_pos.trans_le (hφψ x (hc.mem_Ioo hx).1)) hc.continuous one_pos
      (fun t ht y => (hc.apply_neck t y ht).trans (by ring))
      (fun x hx => hc.mem_target x (by rw [hx]; norm_num))
      (Sum.rec (fun _ p hp => (hin p hp).1.trans_eq (zero_sub 1).symm)
        fun _ p hp => (hdψ p hp).1.trans_eq (zero_sub 1).symm) (fun k => k.elim) (fun k => k.elim)
      fun _ p hp => (zero_add 1).trans_le (hout p hp).1
  have hU₁ : {x | 0 < ψ x} ∩ {x | 0 < φ x} = {x | 0 < φ x} :=
    inter_eq_right.2 fun x (hx : 0 < φ x) => one_pos.trans_le (hφψ x (by linarith))
  obtain ⟨b₁, c₁, hb₁, hc₁, hbc₁⟩ := hL₁.exists_isCount hR (Equiv.sumEmpty _ _).symm
    (Equiv.sumComm _ _) (Sum.rec (fun _ => rfl) fun _ => rfl)
    (Sum.rec (fun _ => rfl) fun k => k.elim)
    (Sum.rec (fun _ => .rfl) fun _ => .rfl) (Sum.rec (fun _ => .rfl) fun k => k.elim)
    (Sum.rec (fun _ => .rfl) fun _ => .rfl) (Sum.rec (fun _ => .rfl) fun k => k.elim) hb
  obtain ⟨v₁, w₁, hv₁, hw₁, hvw₁⟩ := (hU₁ ▸ hR₁).exists_isCount hY (Equiv.emptySum _ _).symm
    (Equiv.sumEmpty _ _).symm (fun _ => rfl) (fun _ => rfl) (fun _ => .rfl) (fun _ => .rfl)
    (fun _ => .rfl) (fun _ => .rfl) hv
  -- the cut before the neck
  obtain ⟨W₂, _, _, hW₂⟩ := hW.exists_reindex
    (P := Sum.elim (fun _ : Unit => N) fun _ : Unit => J)
    (P' := Sum.elim noSlice fun _ : Unit => N') (.refl _) (.sumComm _ _)
    (g := Sum.rec (fun _ => X.incoming ()) fun _ => earlyEnd d)
    (g' := Sum.rec (fun k => k.elim) fun _ => X.outgoing ())
    (l := Sum.rec (fun _ _ => .refl ℝ ℍ[ℝ]) fun _ p => n ((1 - p.1)⁻¹, p.2))
    (l' := Sum.rec (fun k => k.elim) fun _ _ => .refl ℝ ℍ[ℝ])
    (Sum.rec (fun _ => rfl) fun _ => rfl) (Sum.rec (fun k => k.elim) fun _ => rfl)
    (Sum.rec (fun _ => .rfl) fun _ => .rfl) (Sum.rec (fun k => k.elim) fun _ => .rfl)
    (Sum.rec (fun _ => .rfl) fun _ => .rfl) (Sum.rec (fun k => k.elim) fun _ => .rfl)
  obtain ⟨X₂, L₂, R₂, _, _, _, _, _, _, _, _, _, _, hX₂, hX₂p, hL₂, hR₂⟩ :=
    hW₂.exists_isComposite_of_level hc'.toIsMark hc'.source_eq (φ := φ') (r := 0) (ε := 1)
      (fun x hx => one_pos.trans_le (hφψ' x (hc'.mem_Ioo hx).2)) hc'.continuous one_pos
      (fun t ht y => (hc'.apply_neck t y ht).trans (by ring))
      (fun x hx => hc'.mem_target x (by rw [hx]; norm_num))
      (fun _ p hp => (hin p hp).2.trans_eq (zero_sub 1).symm)
      (fun _ p hp => (zero_add 1).trans_le (hdψ p hp).2) (fun k => k.elim)
      fun _ p hp => (zero_add 1).trans_le (hout p hp).2
  have hU₂ : {x | 0 < ψ x} ∩ {x | φ' x < 0} = {x | φ' x < 0} :=
    inter_eq_right.2 fun x (hx : φ' x < 0) => one_pos.trans_le (hφψ' x (by linarith))
  obtain ⟨b₂, c₂, hb₂, hc₂, hbc₂⟩ := hR₂.exists_isCount hR' (Equiv.sumComm _ _) (.refl _)
    (Sum.rec (fun _ => rfl) fun _ => rfl) (Sum.rec (fun _ => rfl) fun k => k.elim)
    (Sum.rec (fun _ => .rfl) fun _ => .rfl) (Sum.rec (fun _ => .rfl) fun k => k.elim)
    (Sum.rec (fun _ => .rfl) fun _ => .rfl) (Sum.rec (fun _ => .rfl) fun k => k.elim) hb'
  obtain ⟨v₂, w₂, hv₂, hw₂, hvw₂⟩ := (hU₂ ▸ hL₂).exists_isCount hY' (Equiv.sumEmpty _ _).symm
    (Equiv.emptySum _ _).symm (fun _ => rfl) (fun _ => rfl) (fun _ => .rfl) (fun _ => .rfl)
    (fun _ => .rfl) (fun _ => .rfl) hv
  -- the same numbers
  obtain ⟨t, ht⟩ := Countable.exists_injective_nat (Unit ⊕ Unit)
  obtain ⟨t', ht'⟩ := Countable.exists_injective_nat (Empty ⊕ Unit)
  have : Subsingleton (Empty ⊕ Unit) := (Equiv.emptySum Empty Unit).subsingleton
  obtain ⟨e₂, hC₂⟩ := hX₂.exists_isCount_of_isEven ht ht' (by
      rintro (i | i) (j | j) hij
      exacts [(hij rfl).elim, .inr hJ, .inl hJ, .inl hJ]) Subsingleton.pairwise
    (.inr ⟨isEmptyElim, fun _ => hJ⟩) hw₂ hc₂
  obtain ⟨D', D, hD', hD, hDD⟩ := hX₁p.exists_isCount hX₂p (Equiv.sumEmpty _ _).symm (.refl _)
    (Sum.rec (fun _ => rfl) fun _ => rfl) (Sum.rec (fun k => k.elim) fun _ => rfl)
    (Sum.rec (fun _ => .rfl) fun _ => .rfl) (Sum.rec (fun k => k.elim) fun _ => .rfl)
    (Sum.rec (fun _ => .rfl) fun _ => .rfl) (Sum.rec (fun k => k.elim) fun _ => .rfl) hC₂
  obtain ⟨e₁, hC₁⟩ := hX₁.exists_isCount_of_isEven hD.1 hD.2.1 (by
      rintro ((i | i) | i) ((j | j) | j) hij
      exacts [(hij rfl).elim, .inr hJ, j.elim, .inl hJ, .inl hJ, j.elim, i.elim, i.elim, i.elim])
    Subsingleton.pairwise (.inr ⟨isEmptyElim, isEmptyElim⟩) hc₁ hw₁
  have hN' (k : Empty ⊕ Unit) (hk : k ≠ .inr ()) :
      (Sum.elim noSlice (fun _ : Unit => N') k).IsEven := (hk (Subsingleton.elim _ _)).elim
  obtain ⟨e₃, he₃⟩ := hD'.exists_frozen (i := .inl ()) (k := .inr ())
    (Sum.rec (fun _ hj => (hj rfl).elim) fun _ _ => hJ) hN'
  obtain ⟨e₄, he₄⟩ := (X₁.isIsomorphism_refl.isHomotopic hC₁ hD).exists_frozen
    (i := .inl (.inl ())) (k := .inr ())
    (Sum.rec (Sum.rec (fun _ hj => (hj rfl).elim) fun _ _ => hJ) fun k => k.elim) hN'
  obtain ⟨e₅, he₅⟩ := exists_outsideMatrix hJ hb₁
  obtain ⟨e₆, he₆⟩ := exists_outsideMatrix hJ hb₂
  obtain ⟨e₇, k₇, hk₇⟩ := hv₁.exists_matrix
  obtain ⟨e₈, k₈, hk₈⟩ := hv₂.exists_matrix
  refine ⟨e₄ * e₁ * (e₇ * e₅) * (e₃ * e₂ * (e₆ * e₈)), fun θ x => ?_⟩
  obtain ⟨h1, h1'⟩ := homologyMap_eq (differential_mul_outsideMatrix hJ hb θ)
    ((he₅ θ).imp fun k hk => hk.symm)
  obtain ⟨h2, h2'⟩ := homologyMap_eq (differential_mul_outsideMatrix hJ hb' θ)
    ((he₆ θ).imp fun k hk => hk.symm)
  obtain ⟨h3, h3'⟩ := homologyMap_eq hv.matrix_mul ⟨k₇, sub_eq_of_eq_add' hk₇⟩
  obtain ⟨h4, h4'⟩ := homologyMap_eq hv.matrix_mul ⟨k₈, sub_eq_of_eq_add' hk₈⟩
  have h5 := he₃ (fun x => Sum.rec (fun _ => x) fun _ => θ)
    (fun y => Sum.rec isEmptyElim fun _ => y)
    (fun x s => funext (Sum.rec (fun _ => update_self _ _ _)
      fun _ => update_of_ne Sum.inr_ne_inl _ _))
    fun x s => funext (Sum.rec (fun k => k.elim) fun _ => update_self _ _ _)
  have h6 := he₄ (fun x => Sum.rec (Sum.rec (fun _ => x) fun _ => θ) isEmptyElim)
    (fun y => Sum.rec isEmptyElim fun _ => y)
    (fun x s => funext (Sum.rec (Sum.rec (fun _ => update_self _ _ _)
      fun _ => update_of_ne (by simp) _ _) fun k => k.elim))
    fun x s => funext (Sum.rec (fun k => k.elim) fun _ => update_self _ _ _)
  obtain ⟨-, h7⟩ := homologyMap_eq (A := v₂.matrix * outsideMatrix b₂ θ) (e := e₃ * e₂)
    (by rw [← Matrix.mul_assoc, h4, Matrix.mul_assoc, h2, Matrix.mul_assoc])
    (h5.imp fun k hk => Eq.trans (by
      rw [mul_smul]
      exact congrArg₂ (fun a b => a - e₃ • b) rfl
        (Matrix.ext fun x y => congrArg ((e₂ : ℤ) * ·) (Finset.sum_congr rfl fun s _ =>
          congrArg₂ (· * ·) (hvw₂ _ _ _ _ (fun _ => .rfl) fun _ => .rfl)
            (hbc₂ _ _ _ _ (Sum.rec (fun _ => .rfl) fun _ => .rfl)
              (Sum.rec (fun _ => .rfl) fun k => k.elim))))) hk)
  obtain ⟨-, h8⟩ := homologyMap_eq (A := outsideMatrix b₁ θ * v₁.matrix) (e := e₄ * e₁)
    (by rw [← Matrix.mul_assoc, h1, Matrix.mul_assoc, h3, Matrix.mul_assoc])
    (h6.imp fun k hk => Eq.trans (by
      rw [mul_smul]
      exact congrArg₂ (fun a b => a - e₄ • b) rfl
        (Matrix.ext fun x y => congrArg ((e₁ : ℤ) * ·) (Finset.sum_congr rfl fun s _ =>
          congrArg₂ (· * ·) (hbc₁ _ _ _ _ (Sum.rec (fun _ => .rfl) fun _ => .rfl)
            (Sum.rec (fun _ => .rfl) fun k => k.elim))
            (hvw₁ _ _ _ _ (fun _ => .rfl) fun _ => .rfl)))) hk)
  have h9 := congrArg FloerSlice.homologyMap (Matrix.ext fun x y => (hDD
    (Sum.rec (Sum.rec (fun _ => x) fun _ => θ) isEmptyElim) (Sum.rec isEmptyElim fun _ => y)
    (Sum.rec (fun _ => x) fun _ => θ) (Sum.rec isEmptyElim fun _ => y)
    (Sum.rec (fun _ => .rfl) fun _ => .rfl) (Sum.rec (fun k => k.elim) fun _ => .rfl)))
  rw [FloerSlice.homologyMap_mul h4 h2, h4', h2'] at h7
  rw [FloerSlice.homologyMap_mul h1 h3, h1', h3'] at h8
  have h10 : ((e₃ * e₂ : ℤˣ) : ℤ) • (e₆ : ℤ) • FloerSlice.homologyMap (outsideMatrix b' θ)
      ((e₈ : ℤ) • FloerSlice.homologyMap v.matrix x) = ((e₄ * e₁ : ℤˣ) : ℤ) • (e₇ : ℤ) •
        FloerSlice.homologyMap v.matrix ((e₅ : ℤ) •
          FloerSlice.homologyMap (outsideMatrix b θ) x) :=
    DFunLike.congr_fun (h7.symm.trans (Eq.trans h9 h8)) x
  simp only [map_zsmul, smul_smul, ← Units.val_mul] at h10
  show (s : ℤ) • _ = _ • FloerSlice.homologyMap _ ((s : ℤ) • _)
  rw [map_zsmul, smul_comm _ (s : ℤ), mul_smul, Units.smul_def (_ * _) (FloerSlice.homologyMap _ _),
    h10, ← Units.smul_def (_ * _), smul_smul, Int.units_mul_self, one_smul]

end FurtherProofs.SkeinTriangle
