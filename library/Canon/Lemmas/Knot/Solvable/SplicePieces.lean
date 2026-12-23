/-
The two pieces of a spliced surgery.
-/
import Canon.Lemmas.Knot.Solvable.CapSurgery

/-!
# The pieces of a spliced surgery

If a tube agrees with a capped tube where the latter is off its side `σ`, the complement of the
open solid torus of the cap embeds into its surgery.  Two opposite caps give two pieces that cover
the surgery and meet in the dividing torus, with the same parameters.

## Main results

* `Knot.CappedTube.IsCapped.exists_pieceMap`: the embedding of a piece.
* `Knot.CappedTube.exists_splice`: two opposite pieces splice to the surgery.
-/

open Set Metric Real Topology Manifold3
open scoped Manifold ComplexConjugate

noncomputable section

namespace Knot.CappedTube

open SphereTube

variable {K L L₁ L₂ : Link (𝓡 3) Sphere₃ 1} {T : Tube K} {T' : Tube L} {T₁ : Tube L₁} {T₂ : Tube L₂}
  {σ ε c : ℝ}

/-- Off the cap the two tubes have the same exterior. -/
theorem IsCapped.mem_exterior_iff_of_agree (hT : IsCapped σ ε c T')
    (hagree : ∀ t (w : ℂ), σ * cos t ≤ 0 → T 0 (t, w) = T' 0 (t, w))
    (hoff : ∀ t (w : ℂ), 0 < σ * cos t → 0 < σ * (T 0 (t, w)).1 0) {x : Sphere₃}
    (hx : σ * x.1 0 ≤ 0) : x ∈ T'.exterior ↔ x ∈ T.exterior := by
  simp only [Tube.exterior, mem_compl_iff]
  refine not_congr ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨i, ⟨t, w⟩, hw, rfl⟩ := mem_iUnion.1 h
    obtain rfl : i = 0 := Subsingleton.elim _ _
    exact mem_iUnion.2 ⟨0, (t, w), hw, hagree t w ((hT.nonpos_iff t w).1 hx)⟩
  · obtain ⟨i, ⟨t, w⟩, hw, rfl⟩ := mem_iUnion.1 h
    obtain rfl : i = 0 := Subsingleton.elim _ _
    exact mem_iUnion.2 ⟨0, (t, w), hw,
      (hagree t w (not_lt.1 fun ht => (hoff t w ht).not_ge hx)).symm⟩

/-- The exterior part and the torus part of a piece. -/
abbrev PieceSource (T' : Tube L) (σ : ℝ) : Type :=
  {x : T'.exterior // σ * x.1.1 0 ≤ 0} ⊕
    {p : closedBall (0 : ℂ) 1 × Circle // σ * (p.1 : ℂ).re ≤ 0}

instance : CompactSpace (PieceSource T' σ) :=
  haveI : CompactSpace T'.exterior :=
    isCompact_iff_compactSpace.1 T'.isOpen_openTube.isClosed_compl.isCompact
  haveI : CompactSpace {x : T'.exterior // σ * x.1.1 0 ≤ 0} :=
    (isClosed_le (continuous_const.mul ((PiLp.continuous_apply 2 _ 0).comp
      (continuous_subtype_val.comp continuous_subtype_val))) continuous_const)
        |>.isClosedEmbedding_subtypeVal.compactSpace
  haveI : CompactSpace {p : closedBall (0 : ℂ) 1 × Circle // σ * (p.1 : ℂ).re ≤ 0} :=
    (isClosed_le (continuous_const.mul (Complex.continuous_re.comp (continuous_subtype_val.comp
      continuous_fst))) continuous_const).isClosedEmbedding_subtypeVal.compactSpace
  inferInstance

/-- **A piece embeds into the surgery along a tube that agrees with it there.** -/
theorem IsCapped.exists_pieceMap (hT : IsCapped σ ε c T')
    (hagree : ∀ t (w : ℂ), σ * cos t ≤ 0 → T 0 (t, w) = T' 0 (t, w))
    (hoff : ∀ t (w : ℂ), 0 < σ * cos t → 0 < σ * (T 0 (t, w)).1 0) :
    ∃ a : C(↥(hT.solidTorus '' {u | ‖u.2‖ < 1})ᶜ, T.ZeroSurgerySpace), IsClosedEmbedding a ∧
      (∀ x : T'.exterior, ∀ hx, ∀ h : (x : Sphere₃) ∈ T.exterior,
        a ⟨T'.toSurgery x, hx⟩ = T.toSurgery ⟨x, h⟩) ∧
      ∀ p, ∀ hp, a ⟨T'.newTorus p, hp⟩ = T.newTorus p := by
  set P := (hT.solidTorus '' {u | ‖u.2‖ < 1})ᶜ
  have hP : IsClosed P :=
    (hT.isOpenEmbedding_solidTorus.isOpenMap _
      (isOpen_lt continuous_snd.norm continuous_const)).isClosed_compl
  have : CompactSpace P := isCompact_iff_compactSpace.1 hP.isCompact
  have hmem : ∀ x : {x : T'.exterior // σ * x.1.1 0 ≤ 0}, (x.1 : Sphere₃) ∈ T.exterior := fun x =>
    (hT.mem_exterior_iff_of_agree hagree hoff x.2).1 x.1.2
  set proj : C(PieceSource T' σ, P) :=
    ⟨Sum.elim (fun x => ⟨T'.toSurgery x.1, (hT.toSurgery_notMem_image_iff x.1).2 x.2⟩)
      fun p => ⟨T'.newTorus p.1, (hT.newTorus_notMem_image_iff p.1).2 p.2⟩,
      continuous_sumElim.2 ⟨(T'.toSurgery.continuous.comp continuous_subtype_val).subtype_mk _,
        (T'.newTorus.continuous.comp continuous_subtype_val).subtype_mk _⟩⟩
  set g : C(PieceSource T' σ, T.ZeroSurgerySpace) :=
    ⟨Sum.elim (fun x => T.toSurgery ⟨x.1, hmem x⟩) fun p => T.newTorus p.1,
      continuous_sumElim.2 ⟨T.toSurgery.continuous.comp
        ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk hmem),
        T.newTorus.continuous.comp continuous_subtype_val⟩⟩
  have hmixed : ∀ x p, proj (Sum.inl x) = proj (Sum.inr p) ↔ g (Sum.inl x) = g (Sum.inr p) := by
    rintro x ⟨p, hp⟩
    rw [Subtype.ext_iff]
    show T'.toSurgery x.1 = T'.newTorus p ↔ T.toSurgery ⟨x.1, hmem x⟩ = T.newTorus p
    rw [T'.toSurgery_eq_newTorus_iff, T.toSurgery_eq_newTorus_iff]
    constructor <;> rintro ⟨t, hx, hpt⟩ <;> refine ⟨t, hx.trans ?_, hpt⟩ <;>
      rw [hpt, Complex.exp_ofReal_mul_I_re] at hp
    · exact (hagree t _ hp).symm
    · exact hagree t _ hp
  have key : ∀ u v, proj u = proj v ↔ g u = g v := by
    rintro (x | p) (y | q)
    · rw [Subtype.ext_iff]
      show T'.toSurgery x.1 = T'.toSurgery y.1 ↔
        T.toSurgery ⟨x.1, hmem x⟩ = T.toSurgery ⟨y.1, hmem y⟩
      rw [T'.isClosedEmbedding_toSurgery.injective.eq_iff,
        T.isClosedEmbedding_toSurgery.injective.eq_iff]
      simp only [Subtype.ext_iff]
    · exact hmixed x q
    · rw [eq_comm, hmixed y p, eq_comm]
    · rw [Subtype.ext_iff]
      exact T'.isClosedEmbedding_newTorus.injective.eq_iff.trans
        T.isClosedEmbedding_newTorus.injective.eq_iff.symm
  have hsurj : Function.Surjective proj := by
    rintro ⟨m, hm⟩
    obtain ⟨x, rfl⟩ | ⟨p, rfl⟩ := T'.surgery_cases m
    · exact ⟨Sum.inl ⟨x, (hT.toSurgery_notMem_image_iff x).1 hm⟩, rfl⟩
    · exact ⟨Sum.inr ⟨p, (hT.newTorus_notMem_image_iff p).1 hm⟩, rfl⟩
  have hq : IsQuotientMap proj := proj.continuous.isClosedMap.isQuotientMap proj.continuous hsurj
  have hfac : Function.FactorsThrough g proj := fun u v h => (key u v).1 h
  set a := hq.lift g hfac
  have ha : ∀ u, a (proj u) = g u := fun u => DFunLike.congr_fun (hq.lift_comp g hfac) u
  refine ⟨a, a.continuous.isClosedEmbedding fun m n hmn => ?_, fun x hx h => ?_, fun p hp => ?_⟩
  · obtain ⟨u, rfl⟩ := hsurj m
    obtain ⟨v, rfl⟩ := hsurj n
    rw [ha, ha] at hmn
    exact (key u v).2 hmn
  · exact ha (Sum.inl ⟨x, (hT.toSurgery_notMem_image_iff x).1 hx⟩)
  · exact ha (Sum.inr ⟨p, (hT.newTorus_notMem_image_iff p).1 hp⟩)

/-- **Two opposite pieces splice to the surgery.** -/
theorem exists_splice (hT₁ : IsCapped 1 ε c T₁) (hT₂ : IsCapped (-1) ε c T₂)
    (h₁ : ∀ t (w : ℂ), cos t ≤ 0 → T 0 (t, w) = T₁ 0 (t, w))
    (h₂ : ∀ t (w : ℂ), 0 ≤ cos t → T 0 (t, w) = T₂ 0 (t, w)) :
    ∃ (a₁ : C(↥(hT₁.solidTorus '' {u | ‖u.2‖ < 1})ᶜ, T.ZeroSurgerySpace))
      (a₂ : C(↥(hT₂.solidTorus '' {u | ‖u.2‖ < 1})ᶜ, T.ZeroSurgerySpace)),
      IsClosedEmbedding a₁ ∧ IsClosedEmbedding a₂ ∧ range a₁ ∪ range a₂ = univ ∧
      ∀ x y, a₁ x = a₂ y ↔
        ∃ u, ‖u.2‖ = 1 ∧ hT₁.solidTorus u = x.1 ∧ hT₂.solidTorus u = y.1 := by
  have hoff₁ : ∀ t (w : ℂ), 0 < 1 * cos t → 0 < 1 * (T 0 (t, w)).1 0 := fun t w ht => by
    rw [one_mul] at ht ⊢
    rw [h₂ t w ht.le]
    simpa using hT₂.far t w (by linarith)
  have hoff₂ : ∀ t (w : ℂ), 0 < -1 * cos t → 0 < -1 * (T 0 (t, w)).1 0 := fun t w ht => by
    rw [h₁ t w (by linarith)]
    have := hT₁.far t w (by linarith)
    linarith
  have hag₁ : ∀ t (w : ℂ), 1 * cos t ≤ 0 → T 0 (t, w) = T₁ 0 (t, w) := fun t w ht =>
    h₁ t w (by linarith)
  have hag₂ : ∀ t (w : ℂ), -1 * cos t ≤ 0 → T 0 (t, w) = T₂ 0 (t, w) := fun t w ht =>
    h₂ t w (by linarith)
  obtain ⟨a₁, ha₁, he₁, hn₁⟩ := hT₁.exists_pieceMap hag₁ hoff₁
  obtain ⟨a₂, ha₂, he₂, hn₂⟩ := hT₂.exists_pieceMap hag₂ hoff₂
  refine ⟨a₁, a₂, ha₁, ha₂, eq_univ_of_forall fun m => ?_, fun x y => ⟨fun hxy => ?_, ?_⟩⟩
  · obtain ⟨⟨x, hx⟩, rfl⟩ | ⟨p, rfl⟩ := T.surgery_cases m
    · rcases le_total (x.1 0) 0 with h | h
      · exact Or.inl ⟨⟨T₁.toSurgery ⟨x, (hT₁.mem_exterior_iff_of_agree hag₁ hoff₁
          (by linarith)).2 hx⟩, (hT₁.toSurgery_notMem_image_iff _).2 (by simpa using h)⟩,
          he₁ _ _ hx⟩
      · exact Or.inr ⟨⟨T₂.toSurgery ⟨x, (hT₂.mem_exterior_iff_of_agree hag₂ hoff₂
          (by linarith)).2 hx⟩, (hT₂.toSurgery_notMem_image_iff _).2 (by simpa using h)⟩,
          he₂ _ _ hx⟩
    · rcases le_total (p.1 : ℂ).re 0 with h | h
      · exact Or.inl ⟨⟨_, (hT₁.newTorus_notMem_image_iff p).2 (by linarith)⟩, hn₁ _ _⟩
      · exact Or.inr ⟨⟨_, (hT₂.newTorus_notMem_image_iff p).2 (by linarith)⟩, hn₂ _ _⟩
  · have torus : ∀ q : closedBall (0 : ℂ) 1 × Circle, (q.1 : ℂ).re = 0 →
        ∃ u, ‖u.2‖ = 1 ∧ hT₁.solidTorus u = T₁.newTorus q ∧
          hT₂.solidTorus u = T₂.newTorus q := fun q hq => by
      have hc : (conj (q.1 : ℂ)).re = 0 := by rw [Complex.conj_re, hq]
      have hy : ‖-cayley (conj (q.1 : ℂ))‖ = 1 := by
        rw [norm_neg, norm_cayley_of_re_eq_zero hc]
      have hre : (-cayley (conj (q.1 : ℂ))).re ≤ 0 := by
        rw [Complex.neg_re, neg_nonpos]
        exact re_cayley_nonneg_of_norm_le (by
          rw [Complex.norm_conj]; exact mem_closedBall_zero_iff.1 q.1.2)
      obtain ⟨p₁, e₁, f₁, g₁⟩ := hT₁.solidTorus_of_re_nonpos q.2 hy hre
      obtain ⟨p₂, e₂, f₂, g₂⟩ := hT₂.solidTorus_of_re_nonpos q.2 hy hre
      rw [neg_neg, cayley_cayley (one_add_ne_zero_of_re_nonneg hc.ge), Complex.conj_conj]
        at e₁ e₂
      obtain rfl : p₁ = q := Prod.ext (Subtype.ext e₁) f₁
      obtain rfl : p₂ = p₁ := Prod.ext (Subtype.ext e₂) f₂
      exact ⟨_, hy, g₁, g₂⟩
    obtain ⟨m, hm⟩ := x
    obtain ⟨n, hn⟩ := y
    obtain ⟨x₁, rfl⟩ | ⟨p, rfl⟩ := T₁.surgery_cases m <;>
      obtain ⟨x₂, rfl⟩ | ⟨q, rfl⟩ := T₂.surgery_cases n
    · have hs := (hT₁.toSurgery_notMem_image_iff x₁).1 hm
      have hs' := (hT₂.toSurgery_notMem_image_iff x₂).1 hn
      rw [he₁ x₁ _ ((hT₁.mem_exterior_iff_of_agree hag₁ hoff₁ hs).1 x₁.2),
        he₂ x₂ _ ((hT₂.mem_exterior_iff_of_agree hag₂ hoff₂ hs').1 x₂.2)] at hxy
      have he : (x₁ : Sphere₃) = x₂ :=
        congrArg Subtype.val (T.isClosedEmbedding_toSurgery.injective hxy)
      have h0 : x₁.1.1 0 = 0 := by
        rw [← he] at hs'
        linarith
      have hgap : -hT₁.gap < 1 * x₁.1.1 0 := by linarith [hT₁.isGap_gap.pos]
      have hw0 := hT₁.wCoord_ne_zero hT₁.isGap_gap hgap x₁.2
      have hext := (hT₁.mem_exterior_iff_of_gap hT₁.isGap_gap hgap).1 x₁.2
      obtain ⟨φ, hφ⟩ := exists_eq_linkPoint hw0
      have hR := radius_pos hT₁.eps_pos
      have hn0 : 0 < ‖wCoord x₁.1.1‖ := norm_pos_iff.2 hw0
      set ζ := ‖wCoord x₁.1.1‖⁻¹ • zCoord x₁.1.1 with hζ
      set v := (radius ε)⁻¹ • ζ with hv
      have hvre : v.re = 0 := by
        rw [hv, hζ, smul_smul, Complex.smul_re, show (zCoord x₁.1.1).re = x₁.1.1 0 from rfl, h0,
          smul_zero]
      have hvn : ‖v‖ ≤ 1 := by
        rw [hv, hζ, smul_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity),
          ← mul_inv, inv_mul_le_one₀ (by positivity)]
        exact hext
      have hy := norm_cayley_of_re_eq_zero hvre
      have hre := re_cayley_nonneg_of_norm_le hvn
      obtain ⟨y₁, e₁, g₁⟩ := hT₁.solidTorus_of_re_nonneg φ hy hre
      obtain ⟨y₂, e₂, g₂⟩ := hT₂.solidTorus_of_re_nonneg φ hy hre
      rw [cayley_cayley (one_add_ne_zero_of_re_nonneg hvre.ge), hv, smul_inv_smul₀ hR.ne', ← hφ]
        at e₁ e₂
      obtain rfl : y₁ = x₁ := Subtype.ext e₁
      obtain rfl : y₂ = x₂ := Subtype.ext (e₂.trans he)
      exact ⟨_, hy, g₁, g₂⟩
    · have hs := (hT₁.toSurgery_notMem_image_iff x₁).1 hm
      have hq := (hT₂.newTorus_notMem_image_iff q).1 hn
      rw [he₁ x₁ _ ((hT₁.mem_exterior_iff_of_agree hag₁ hoff₁ hs).1 x₁.2), hn₂] at hxy
      obtain ⟨t, hx, hqt⟩ := T.toSurgery_eq_newTorus_iff.1 hxy
      rw [hqt, Complex.exp_ofReal_mul_I_re] at hq
      change (x₁ : Sphere₃) = _ at hx
      rw [h₂ t _ (by linarith)] at hx
      rw [hx] at hs
      have h0 : cos t = 0 := by
        have := (hT₂.nonneg_iff t (q.2 : ℂ)).1 (by linarith)
        linarith
      obtain ⟨u, hu, g₁, g₂⟩ := torus q (by rw [hqt, Complex.exp_ofReal_mul_I_re, h0])
      refine ⟨u, hu, g₁.trans (T₁.toSurgery_eq_newTorus_iff.2 ⟨t, ?_, hqt⟩).symm, g₂⟩
      rw [hx, ← h₂ t _ h0.ge, h₁ t _ h0.le]
    · have hp := (hT₁.newTorus_notMem_image_iff p).1 hm
      have hs := (hT₂.toSurgery_notMem_image_iff x₂).1 hn
      rw [hn₁, he₂ x₂ _ ((hT₂.mem_exterior_iff_of_agree hag₂ hoff₂ hs).1 x₂.2)] at hxy
      obtain ⟨t, hx, hpt⟩ := T.toSurgery_eq_newTorus_iff.1 hxy.symm
      rw [hpt, Complex.exp_ofReal_mul_I_re] at hp
      change (x₂ : Sphere₃) = _ at hx
      rw [h₁ t _ (by linarith)] at hx
      rw [hx] at hs
      have h0 : cos t = 0 := by
        have := (hT₁.nonneg_iff t (p.2 : ℂ)).1 (by linarith)
        linarith
      obtain ⟨u, hu, g₁, g₂⟩ := torus p (by rw [hpt, Complex.exp_ofReal_mul_I_re, h0])
      refine ⟨u, hu, g₁, g₂.trans (T₂.toSurgery_eq_newTorus_iff.2 ⟨t, ?_, hpt⟩).symm⟩
      rw [hx, ← h₁ t _ h0.le, h₂ t _ h0.ge]
    · rw [hn₁, hn₂] at hxy
      obtain rfl := T.isClosedEmbedding_newTorus.injective hxy
      exact torus p (by
        linarith [(hT₁.newTorus_notMem_image_iff p).1 hm, (hT₂.newTorus_notMem_image_iff p).1 hn])
  · rintro ⟨⟨φ, y₀⟩, hy, e, e'⟩
    obtain ⟨m, hm⟩ := x
    obtain ⟨n, hn⟩ := y
    rcases le_total 0 y₀.re with h | h
    · obtain ⟨x₁, f₁, g₁⟩ := hT₁.solidTorus_of_re_nonneg φ hy h
      obtain ⟨x₂, f₂, g₂⟩ := hT₂.solidTorus_of_re_nonneg φ hy h
      obtain rfl : T₁.toSurgery x₁ = m := g₁.symm.trans e
      obtain rfl : T₂.toSurgery x₂ = n := g₂.symm.trans e'
      have hs := (hT₁.toSurgery_notMem_image_iff x₁).1 hm
      have hmem := (hT₁.mem_exterior_iff_of_agree hag₁ hoff₁ hs).1 x₁.2
      rw [he₁ x₁ _ hmem, he₂ x₂ _ (by rw [f₂, ← f₁]; exact hmem)]
      exact congrArg T.toSurgery (Subtype.ext (f₁.trans f₂.symm))
    · obtain ⟨p, f₁, k₁, g₁⟩ := hT₁.solidTorus_of_re_nonpos φ hy h
      obtain ⟨q, f₂, k₂, g₂⟩ := hT₂.solidTorus_of_re_nonpos φ hy h
      obtain rfl : T₁.newTorus p = m := g₁.symm.trans e
      obtain rfl : T₂.newTorus q = n := g₂.symm.trans e'
      rw [hn₁, hn₂, Prod.ext (Subtype.ext (f₁.trans f₂.symm)) (k₁.trans k₂.symm)]

end Knot.CappedTube
