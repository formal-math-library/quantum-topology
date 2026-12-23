/-
Closed oriented surfaces in four-space as link cobordisms between empty links.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Isotopy.Extension
import Canon.Lemmas.Knot.Cobordism.Charts

/-!
# Closed surfaces in four-space

A link cobordism from the empty link to itself is a closed oriented surface in the open slab
`ℝ³ × (0, 1)`, and isotopies of link cobordisms are stationary outside this slab.  Nothing is lost
against closed oriented surfaces in the whole space `ℝ³ × ℝ = ℝ⁴` up to smooth ambient isotopy.

## Main results

* `Knot.LinkCobordism.isotopicB_iff_exists_ambient`: two link cobordisms between empty links are
  isotopic exactly when a smooth ambient isotopy of four-space carries the first surface to the
  second one, with orientations.
* `Knot.LinkCobordism.exists_ambient_of_isCompact`: every closed oriented surface in four-space is
  carried by a smooth ambient isotopy to a link cobordism between empty links.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Knot

/-- Four-space, as the product of space and the line of heights. -/
private abbrev Q : Type := EuclideanSpace ℝ (Fin 3) × ℝ

/-- The parametrizations of a surface that are positive for a pair of forms depend only on the
values of the parametrization on its domain. -/
theorem IsPositiveChart.congr {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Set E}
    {c : E → (E →L[ℝ] ℝ) × (E →L[ℝ] ℝ)} {V : Set (ℝ × ℝ)} {φ ξ : ℝ × ℝ → E}
    (h : IsPositiveChart S c V φ) (hξ : EqOn ξ φ V) : IsPositiveChart S c V ξ := by
  refine ⟨h.isOpen, h.contDiffOn.congr hξ, fun x hx y hy hxy => h.injOn hx hy ?_,
    fun V' hV' hV'o => ?_, fun q hq => ?_⟩
  · rw [← hξ hx, ← hξ hy, hxy]
  · rw [image_congr fun x hx => hξ (hV' hx)]
    exact h.exists_isOpen_image hV' hV'o
  · rw [(hξ.eventuallyEq_of_mem (h.isOpen.mem_nhds hq)).fderiv_eq, hξ hq]
    exact h.wedge_pos hq

/-- A smooth increasing map of the line onto the open unit interval. -/
private def squash (t : ℝ) : ℝ := 1 / 2 + Real.arctan t / Real.pi

private theorem squash_mem (t : ℝ) : 0 < squash t ∧ squash t < 1 := by
  have h1 := Real.neg_pi_div_two_lt_arctan t
  have h2 := Real.arctan_lt_pi_div_two t
  have hπ := Real.pi_pos
  have h3 : -(1 / 2) < Real.arctan t / Real.pi := by
    rw [lt_div_iff₀ hπ]
    linarith
  have h4 : Real.arctan t / Real.pi < 1 / 2 := by
    rw [div_lt_iff₀ hπ]
    linarith
  unfold squash
  constructor <;> linarith

/-- The passage from the identity of four-space to a map onto the open slab. -/
private def squeeze (s : ℝ) (p : Q) : Q := (p.1, (1 - s) * p.2 + s * squash p.2)

private theorem contDiff_squeeze : ContDiff ℝ ∞ fun q : ℝ × Q => squeeze q.1 q.2 := by
  have h : ContDiff ℝ ∞ squash := contDiff_const.add (Real.contDiff_arctan.div_const _)
  unfold squeeze
  exact (contDiff_fst.comp contDiff_snd).prodMk
    (((contDiff_const.sub contDiff_fst).mul (contDiff_snd.comp contDiff_snd)).add
      (contDiff_fst.mul (h.comp (contDiff_snd.comp contDiff_snd))))

private theorem squeeze_zero (p : Q) : squeeze 0 p = p := by
  simp [squeeze]

private theorem squeeze_one_mem (p : Q) : 0 < (squeeze 1 p).2 ∧ (squeeze 1 p).2 < 1 := by
  have h := squash_mem p.2
  simpa [squeeze] using h

private theorem squeeze_mem {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {p : Q} (hp : 0 < p.2 ∧ p.2 < 1) :
    0 < (squeeze s p).2 ∧ (squeeze s p).2 < 1 := by
  have h := squash_mem p.2
  show 0 < (1 - s) * p.2 + s * squash p.2 ∧ (1 - s) * p.2 + s * squash p.2 < 1
  constructor
  · rcases hs.1.eq_or_lt with h0 | h0
    · rw [← h0]
      simpa using hp.1
    · nlinarith [mul_pos h0 h.1, mul_nonneg (sub_nonneg.2 hs.2) hp.1.le]
  · rcases hs.1.eq_or_lt with h0 | h0
    · rw [← h0]
      simpa using hp.2
    · nlinarith [mul_pos h0 (sub_pos.2 h.2), mul_nonneg (sub_nonneg.2 hs.2) (sub_pos.2 hp.2).le]

private theorem hasDerivAt_level (s t : ℝ) : HasDerivAt (fun t => (1 - s) * t + s * squash t)
    ((1 - s) + s * (1 / (1 + t ^ 2) / Real.pi)) t := by
  have h := ((hasDerivAt_id t).const_mul (1 - s)).add
    ((((Real.hasDerivAt_arctan t).div_const Real.pi).const_add (1 / 2)).const_mul s)
  exact h.congr_deriv (by simp)

private theorem level_pos {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (t : ℝ) :
    0 < (1 - s) + s * (1 / (1 + t ^ 2) / Real.pi) := by
  have h : 0 < 1 / (1 + t ^ 2) / Real.pi := by positivity
  rcases hs.1.eq_or_lt with h0 | h0
  · rw [← h0]
    simp
  · nlinarith [mul_pos h0 h, hs.2]

private theorem injective_squeeze {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : Injective (squeeze s) := by
  have hmono : StrictMono fun t => (1 - s) * t + s * squash t :=
    strictMono_of_deriv_pos fun t => by
      rw [(hasDerivAt_level s t).deriv]
      exact level_pos hs t
  intro p q h
  exact Prod.ext (congrArg Prod.fst h :) (hmono.injective (congrArg Prod.snd h :))

private theorem injective_fderiv_squeeze {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (p : Q) :
    Injective (fderiv ℝ (squeeze s) p) := by
  have h : HasFDerivAt (squeeze s) ((ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 3)) ℝ).prod
      (((1 - s) + s * (1 / (1 + p.2 ^ 2) / Real.pi)) •
        ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 3)) ℝ)) p :=
    hasFDerivAt_fst.prodMk ((hasDerivAt_level s p.2).comp_hasFDerivAt p hasFDerivAt_snd)
  rw [h.fderiv, injective_iff_map_eq_zero]
  intro v hv
  have h1 : v.1 = 0 := congrArg Prod.fst hv
  have h2 : ((1 - s) + s * (1 / (1 + p.2 ^ 2) / Real.pi)) * v.2 = 0 := congrArg Prod.snd hv
  exact Prod.ext h1 ((mul_eq_zero.1 h2).resolve_left (level_pos hs _).ne')

namespace LinkCobordism

variable {L₀ L₁ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 0}

/-- A link cobordism between empty links lies in the open slab. -/
theorem height_mem_of_empty (S : LinkCobordism L₀ L₁) {p : EuclideanSpace ℝ (Fin 3) × ℝ}
    (hp : p ∈ S.carrier) : 0 < p.2 ∧ p.2 < 1 := by
  obtain ⟨ε, hε, h₀⟩ := S.bottom'
  obtain ⟨δ, hδ, h₁⟩ := S.top'
  constructor
  · by_contra h
    have := ((h₀ p.2 ((not_lt.1 h).trans_lt hε)).1 p.1).1 hp
    obtain ⟨i, -⟩ := mem_iUnion.1 this
    exact i.elim0
  · by_contra h
    have := ((h₁ p.2 (by linarith [not_lt.1 h])).1 p.1).1 hp
    obtain ⟨i, -⟩ := mem_iUnion.1 this
    exact i.elim0

/-- A link cobordism between empty links is a compact surface. -/
theorem isCompact_carrier_of_empty (S : LinkCobordism L₀ L₁) : IsCompact S.carrier := by
  have h : S.carrier ⊆ {p | 0 ≤ p.2 ∧ p.2 ≤ 1} := fun p hp =>
    ⟨(S.height_mem_of_empty hp).1.le, (S.height_mem_of_empty hp).2.le⟩
  exact inter_eq_left.2 h ▸ S.isCompact'

/-- A smooth family of maps of four-space, each of them injective with injective derivatives, is
followed on a compact set by diffeomorphisms that are stationary outside the open slab, as long as
the points of the set stay in the slab. -/
private theorem exists_follow {F : ℝ → Q → Q} (hF : ContDiff ℝ ∞ fun q : ℝ × Q => F q.1 q.2)
    {K : Set Q} (hK : IsCompact K) (hinj : ∀ t ∈ Icc (0 : ℝ) 1, Injective (F t))
    (himm : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, Injective (fderiv ℝ (F t) x))
    (hmem : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ K, 0 < (F t x).2 ∧ (F t x).2 < 1) :
    ∃ Φ : ℝ → Q ≃ₘ⟮𝓘(ℝ, Q), 𝓘(ℝ, Q)⟯ Q, (ContDiff ℝ ∞ fun q : ℝ × Q => Φ q.1 q.2) ∧
      (∀ p, Φ 0 p = p) ∧ (∀ u p, p.2 ≤ 0 ∨ 1 ≤ p.2 → Φ u p = p) ∧
      ∀ x ∈ K, Φ 1 (F 0 x) = F 1 x := by
  have hW : IsOpen {p : Q | 0 < p.2 ∧ p.2 < 1} :=
    (isOpen_lt continuous_const continuous_snd).inter (isOpen_lt continuous_snd continuous_const)
  obtain ⟨Φ, σ, h₁, -, h₃, ⟨C, -, hCW, hfix⟩, -, -, hσ1, -, hΦ⟩ :=
    HandleCalculus.Isotopy.exists_isotopy_of_family (M := Q) (X := Q) (I' := 𝓘(ℝ, Q))
      (F := fun q => F q.1 q.2) isOpen_univ
      (hF.contMDiff.comp (contMDiff_fst.prodMk_space contMDiff_snd)).contMDiffOn hK
      (subset_univ _) (fun t ht => (hinj t ht).injOn)
      (fun t ht x _ => by
        rw [mfderiv_eq_fderiv]
        exact himm t ht x)
      hW hmem
  refine ⟨Φ, ?_, h₃, fun u p hp => hfix u p fun h => ?_, fun x hx => by rw [hΦ 1 x hx, hσ1]⟩
  · have := h₁
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at this
    exact this.contDiff
  · have := hCW h
    rcases hp with hp | hp
    · exact hp.not_gt this.1
    · exact hp.not_gt this.2

/-- **Closed surfaces in four-space up to ambient isotopy.** Two link cobordisms between empty
links, that is, two closed oriented surfaces in `ℝ³ × (0, 1)`, are isotopic as link cobordisms
exactly when a smooth ambient isotopy of the whole four-space carries the first surface to the
second one, with its orientation. -/
theorem isotopicB_iff_exists_ambient (S S' : LinkCobordism L₀ L₁) : S.IsotopicB S' ↔
    ∃ ψ : ℝ → (EuclideanSpace ℝ (Fin 3) × ℝ) ≃ₘ⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × ℝ),
        𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × ℝ)⟯ (EuclideanSpace ℝ (Fin 3) × ℝ),
      ContDiff ℝ ∞ (fun p : ℝ × (EuclideanSpace ℝ (Fin 3) × ℝ) => ψ p.1 p.2) ∧
        (∀ p, ψ 0 p = p) ∧ ψ 1 '' S.carrier = S'.carrier ∧
        ∀ V φ, IsPositiveChart S.carrier S.coframe V φ →
          IsPositiveChart S'.carrier S'.coframe V (ψ 1 ∘ φ) := by
  constructor
  · rintro ⟨ψ, h₁, h₂, -, h₄, h₅⟩
    exact ⟨ψ, h₁, h₂, h₄, h₅⟩
  rintro ⟨ψ, h₁, h₂, h₄, h₅⟩
  have hψ : ∀ u x, Injective (fderiv ℝ (ψ u) x) := fun u x => by
    have := ((ψ u).mfderivToContinuousLinearEquiv (by simp) x).injective
    rwa [← mfderiv_eq_fderiv]
  have hone : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hsq : ContDiff ℝ ∞ (squeeze 1) := contDiff_squeeze.comp (contDiff_const.prodMk contDiff_id)
  obtain ⟨Φ₁, a₁, b₁, c₁, d₁⟩ := exists_follow contDiff_squeeze S.isCompact_carrier_of_empty
    (fun t ht => injective_squeeze ht) (fun t ht x => injective_fderiv_squeeze ht x)
    fun t ht x hx => squeeze_mem ht (S.height_mem_of_empty hx)
  obtain ⟨Φ₂, a₂, b₂, c₂, d₂⟩ := exists_follow (F := fun u p => squeeze 1 (ψ u p)) (hsq.comp h₁)
    S.isCompact_carrier_of_empty
    (fun t _ => (injective_squeeze hone).comp (ψ t).injective)
    (fun t _ x => by
      have := fderiv_comp x (hsq.differentiable (by simp) (ψ t x))
        ((ψ t).contMDiff.contDiff.differentiable (by simp) x)
      rw [show (fun p => squeeze 1 (ψ t p)) = squeeze 1 ∘ ψ t from rfl, this]
      exact (injective_fderiv_squeeze hone _).comp (hψ t x))
    fun t _ x _ => squeeze_one_mem _
  have hback : ContDiff ℝ ∞ fun q : ℝ × Q => squeeze (1 - q.1) q.2 :=
    contDiff_squeeze.comp ((contDiff_const.sub contDiff_fst).prodMk contDiff_snd)
  obtain ⟨Φ₃, a₃, b₃, c₃, d₃⟩ := exists_follow (F := fun s => squeeze (1 - s)) hback
    S'.isCompact_carrier_of_empty
    (fun t ht => injective_squeeze ⟨sub_nonneg.2 ht.2, sub_le_self _ ht.1⟩)
    (fun t ht x => injective_fderiv_squeeze ⟨sub_nonneg.2 ht.2, sub_le_self _ ht.1⟩ x)
    fun t ht x hx => squeeze_mem ⟨sub_nonneg.2 ht.2, sub_le_self _ ht.1⟩ (S'.height_mem_of_empty hx)
  have key : EqOn (fun p => Φ₃ 1 (Φ₂ 1 (Φ₁ 1 p))) (ψ 1) S.carrier := fun p hp => by
    have e₁ : Φ₁ 1 p = squeeze 1 p := by
      have := d₁ p hp
      rwa [squeeze_zero] at this
    have e₂ : Φ₂ 1 (squeeze 1 p) = squeeze 1 (ψ 1 p) := by
      have := d₂ p hp
      rwa [h₂] at this
    have e₃ : Φ₃ 1 (squeeze 1 (ψ 1 p)) = ψ 1 p := by
      have := d₃ (ψ 1 p) (h₄ ▸ mem_image_of_mem _ hp)
      rwa [sub_zero, sub_self, squeeze_zero] at this
    show Φ₃ 1 (Φ₂ 1 (Φ₁ 1 p)) = ψ 1 p
    rw [e₁, e₂, e₃]
  refine ⟨fun u => ((Φ₁ u).trans (Φ₂ u)).trans (Φ₃ u), ?_, fun p => ?_, fun u p hp => ?_, ?_,
    fun V φ hφ => ?_⟩
  · exact a₃.comp (contDiff_fst.prodMk (a₂.comp (contDiff_fst.prodMk a₁)))
  · show Φ₃ 0 (Φ₂ 0 (Φ₁ 0 p)) = p
    rw [b₁, b₂, b₃]
  · show Φ₃ u (Φ₂ u (Φ₁ u p)) = p
    rw [c₁ u p hp, c₂ u p hp, c₃ u p hp]
  · rw [← h₄]
    exact image_congr key
  · exact (h₅ V φ hφ).congr fun q hq => key (hφ.mapsTo hq)

/-- The heights are contracted and lifted. -/
private def contract (a u : ℝ) : Q ≃ₘ⟮𝓘(ℝ, Q), 𝓘(ℝ, Q)⟯ Q where
  toFun p := (p.1, Real.exp (u * a) * p.2 + u / 2)
  invFun p := (p.1, Real.exp (-(u * a)) * (p.2 - u / 2))
  left_inv p := Prod.ext rfl (by
    show Real.exp (-(u * a)) * (Real.exp (u * a) * p.2 + u / 2 - u / 2) = p.2
    rw [add_sub_cancel_right, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul])
  right_inv p := Prod.ext rfl (by
    show Real.exp (u * a) * (Real.exp (-(u * a)) * (p.2 - u / 2)) + u / 2 = p.2
    rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul, sub_add_cancel])
  contMDiff_toFun := ContDiff.contMDiff
    (contDiff_fst.prodMk ((contDiff_const.mul contDiff_snd).add contDiff_const))
  contMDiff_invFun := ContDiff.contMDiff
    (contDiff_fst.prodMk (contDiff_const.mul (contDiff_snd.sub contDiff_const)))

/-- **Every closed surface in four-space is a link cobordism between empty links.** Let a compact
subset of `ℝ³ × ℝ` be a smooth surface oriented by a pair of fields of linear forms.  Then a smooth
ambient isotopy carries it, with its orientation, to the surface of a link cobordism from the empty
link to itself. -/
theorem exists_ambient_of_isCompact
    (L₀ L₁ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 0)
    {F : Set (EuclideanSpace ℝ (Fin 3) × ℝ)} (hF : IsCompact F)
    {c : EuclideanSpace ℝ (Fin 3) × ℝ →
      ((EuclideanSpace ℝ (Fin 3) × ℝ) →L[ℝ] ℝ) × ((EuclideanSpace ℝ (Fin 3) × ℝ) →L[ℝ] ℝ)}
    (hc : ∀ p ∈ F, ∃ V φ, IsPositiveChart F c V φ ∧ p ∈ φ '' V) :
    ∃ (S : LinkCobordism L₀ L₁)
      (ψ : ℝ → (EuclideanSpace ℝ (Fin 3) × ℝ) ≃ₘ⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × ℝ),
        𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × ℝ)⟯ (EuclideanSpace ℝ (Fin 3) × ℝ)),
      ContDiff ℝ ∞ (fun p : ℝ × (EuclideanSpace ℝ (Fin 3) × ℝ) => ψ p.1 p.2) ∧
        (∀ p, ψ 0 p = p) ∧ ψ 1 '' F = S.carrier ∧
        ∀ V φ, IsPositiveChart F c V φ → IsPositiveChart S.carrier S.coframe V (ψ 1 ∘ φ) := by
  -- all heights are less than `R`
  obtain ⟨R, hR, hFR⟩ : ∃ R : ℝ, 0 < R ∧ ∀ p ∈ F, |p.2| < R := by
    obtain ⟨R, hR⟩ := (hF.image continuous_snd).isBounded.exists_norm_le
    exact ⟨|R| + 1, by positivity, fun p hp =>
      ((hR _ (mem_image_of_mem _ hp)).trans (le_abs_self R)).trans_lt (lt_add_one _)⟩
  set a := Real.log (1 / (4 * R)) with ha
  have hexp : Real.exp (1 * a) = 1 / (4 * R) := by
    rw [one_mul, ha, Real.exp_log (by positivity)]
  have hsmooth : ContDiff ℝ ∞ fun p : ℝ × Q => contract a p.1 p.2 :=
    (contDiff_fst.comp contDiff_snd).prodMk (((Real.contDiff_exp.comp
      (contDiff_fst.mul contDiff_const)).mul (contDiff_snd.comp contDiff_snd)).add
        (contDiff_fst.div_const _))
  have hheight : ∀ p ∈ contract a 1 '' F, 1 / 4 < p.2 ∧ p.2 < 3 / 4 := by
    rintro _ ⟨p, hp, rfl⟩
    have h := abs_lt.1 (hFR p hp)
    show 1 / 4 < Real.exp (1 * a) * p.2 + 1 / 2 ∧ Real.exp (1 * a) * p.2 + 1 / 2 < 3 / 4
    have h1 : -(1 / 4) < 1 / (4 * R) * p.2 := by
      rw [one_div_mul_eq_div, lt_div_iff₀ (by positivity)]
      linarith
    have h2 : 1 / (4 * R) * p.2 < 1 / 4 := by
      rw [one_div_mul_eq_div, div_lt_iff₀ (by positivity)]
      linarith
    rw [hexp]
    constructor <;> linarith
  -- the derivative of the inverse
  let A : Q →L[ℝ] Q := (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 3)) ℝ).prod
    (Real.exp (-(1 * a)) • ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 3)) ℝ)
  have hA : ∀ p v, A (fderiv ℝ (contract a 1) p v) = v := fun p v => by
    have h : HasFDerivAt (contract a 1)
        ((ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 3)) ℝ).prod
          (Real.exp (1 * a) • ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 3)) ℝ)) p :=
      hasFDerivAt_fst.prodMk ((hasFDerivAt_snd.const_mul _).add_const _)
    rw [h.fderiv]
    refine Prod.ext rfl ?_
    show Real.exp (-(1 * a)) * (Real.exp (1 * a) * v.2) = v.2
    rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  let c' : Q → (Q →L[ℝ] ℝ) × (Q →L[ℝ] ℝ) := fun p =>
    ((c ((contract a 1).symm p)).1.comp A, (c ((contract a 1).symm p)).2.comp A)
  have hchart : ∀ V φ, IsPositiveChart F c V φ →
      IsPositiveChart (contract a 1 '' F) c' V (contract a 1 ∘ φ) := fun V φ hφ =>
    hφ.comp_homeomorph (contract a 1).toHomeomorph (contract a 1).contMDiff.contDiff fun q hq => by
      have h := hφ.wedge_pos hq
      simpa [wedge, c', hA] using h
  refine ⟨⟨contract a 1 '' F, c', ?_, ?_, ⟨1 / 4, by norm_num, fun t ht => ⟨fun x => ?_, ?_⟩⟩,
    ⟨1 / 4, by norm_num, fun t ht => ⟨fun x => ?_, ?_⟩⟩⟩, contract a, hsmooth, fun p => ?_, rfl,
    hchart⟩
  · rintro _ ⟨p, hp, rfl⟩
    obtain ⟨V, φ, hφ, q, hq, rfl⟩ := hc p hp
    exact ⟨V, _, hchart V φ hφ, q, hq, rfl⟩
  · have h : contract a 1 '' F ⊆ {p | 0 ≤ p.2 ∧ p.2 ≤ 1} := fun p hp =>
      ⟨by linarith [(hheight p hp).1], by linarith [(hheight p hp).2]⟩
    exact (inter_eq_left.2 h).symm ▸ hF.image (contract a 1).continuous
  · exact iff_of_false (fun h => ht.not_gt (hheight _ h).1) fun h => (mem_iUnion.1 h).choose.elim0
  · exact fun i => i.elim0
  · exact iff_of_false (fun h => absurd (hheight _ h).2 (by linarith : ¬t < 3 / 4))
      fun h => (mem_iUnion.1 h).choose.elim0
  · exact fun i => i.elim0
  · show (p.1, Real.exp (0 * a) * p.2 + 0 / 2) = p
    simp

end LinkCobordism

end Knot
